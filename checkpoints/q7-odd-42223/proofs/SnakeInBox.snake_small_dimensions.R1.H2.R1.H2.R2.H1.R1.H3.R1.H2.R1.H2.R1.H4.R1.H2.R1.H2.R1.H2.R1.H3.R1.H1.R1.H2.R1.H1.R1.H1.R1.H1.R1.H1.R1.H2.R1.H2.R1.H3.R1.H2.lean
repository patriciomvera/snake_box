import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2296181 : Store4 := (node (node (node (node (node (lf 155653) (lf 1450033) (lf 119311441764505) (lf 3293455)) (node (lf 3422724115) (lf 1531963) (lf 139103053652125) (lf 3211631)) (node (lf 18143888187405) (lf 12953460897) (lf 8389533805) (lf 123156845821996)) (node (lf 123705863938193) (lf 13758931085) (lf 68727664902236) (lf 16913129596))) (node (node (lf 40133852274697) (lf 62126769446929) (lf 9150593986187843240136) (lf 3260711)) (node (lf 5704425477) (lf 139100906021037) (lf 105785658223678075989245982) (lf 13892780056)) (node (lf 2214846487) (lf 14228750533) (lf 1957999) (lf 136351925076026)) (node (lf 303109) (lf 62128917192781) (lf 140203706269886) (lf 15033221216))) (node (node (lf 112710479126669) (lf 106114751733905) (lf 68725987057755) (lf 3342661)) (node (lf 117658348617879) (lf 69823216705567) (lf 15101272225) (lf 13892812828)) (node (lf 14966579351) (lf 110514274869385) (lf 62129722499121) (lf 1695811)) (node (lf 1044936280432255112) (lf 5839151123) (lf 16980385985) (lf 1044936280432255112))) (node (node (lf 3288473613) (lf 1556664) (lf 105181121517887267174711324) (lf 3293523)) (node (lf 7969714099905612644488) (lf 140200551866527) (lf 132506789159081) (lf 116559507521576)) (node (lf 53328528744465) (lf 1794253) (lf 2039929) (lf 136352864600136)) (node (lf 129754184654988) (lf 120960574849172) (lf 3260675) (lf 129754184654988)))) (node (node (node (lf 1409359877) (lf 35737416622121) (lf 119311441666201) (lf 3326229)) (node (lf 1220629) (lf 549473243359494170) (lf 9298167940976408625308) (lf 3342703)) (node (lf 414348759850450956) (lf 680003) (lf 68727060930605) (lf 138550008840236)) (node (lf 123708011454617) (lf 8707854109071898083468) (lf 8389492828) (lf 123159530176596))) (node (node (lf 9740205143287027277828) (lf 97318524526761) (lf 8255152219) (lf 3309867)) (node (lf 14228324501) (lf 139101174472861) (lf 140202699612319) (lf 10201382936)) (node (lf 6375596059) (lf 12027736546106405347394) (lf 62129856897071) (lf 109964048269376)) (node (lf 1384489) (lf 101553310987325458780586000) (lf 17114833089) (lf 139653010145376))) (node (node (lf 385041) (lf 7084346957107568115856) (lf 68725718605853) (lf 3342663)) (node (lf 13745371906056) (lf 106115691405487) (lf 884772) (lf 10469818396)) (node (lf 35736342749213) (lf 114912455598217) (lf 62129655382064) (lf 835651)) (node (lf 1417261) (lf 46734814781461) (lf 16175079617) (lf 1417261))) (node (node (lf 5435957257) (lf 1556630) (lf 139103053766869) (lf 3244381)) (node (lf 7969822190145161560200) (lf 1581121) (lf 7449976939) (lf 131952670539816)) (node (lf 87046200935750735069642768) (lf 5436448837) (lf 136904768684216) (lf 14228774996)) (node (lf 1433647) (lf 51682885648454) (lf 3350935) (lf 1433647)))) (node (node (node (lf 4630683653) (lf 26941055115281) (lf 123709622493337) (lf 3326231)) (node (lf 46731190509587) (lf 104466222637210) (lf 53332690034719) (lf 85772107743256)) (node (lf 121508719730843) (lf 5704851525) (lf 68726792233005) (lf 109963645616186)) (node (lf 3020234789) (lf 778319) (lf 2089087) (lf 138552693194836))) (node (node (lf 110512261177481) (lf 132503030849705) (lf 6376087579) (lf 3309873)) (node (lf 47830433718291) (lf 1135012671898615964) (lf 53332690051153) (lf 139648178307096)) (node (lf 10805829787) (lf 44535120453701) (lf 110620845065368920025317422) (lf 117660629778496)) (node (lf 26391030841380) (lf 123709085524113) (lf 17114734817) (lf 17046683750))) (node (node (lf 1433745) (lf 3422855189) (lf 68725987057741) (lf 3260747)) (node (lf 84122774184073) (lf 12953575583) (lf 7248314404) (lf 139648446742556)) (node (lf 53330676293663) (lf 8560262138234951729288) (lf 16175177937) (lf 17046683715)) (node (lf 59926672416805) (lf 46734747664404) (lf 1144052859925168320) (lf 59926672416805))) (node (node (lf 2951695242168969035784) (lf 12416524441) (lf 139103322218709) (lf 3244383)) (node (lf 102815008792731) (lf 35738289045536) (lf 7449960491) (lf 102266124582956)) (node (lf 123705863954589) (lf 6241755205) (lf 8389615675) (lf 15034081376)) (node (lf 7449485359) (lf 122060287959238) (lf 3293449) (lf 7449485359)))) (node (node (node (lf 22541666164741) (lf 62125695672337) (lf 136904298930377) (lf 3244321)) (node (lf 1677893637) (lf 106115557187757) (lf 69825364451415) (lf 105563317338136)) (node (lf 8117414157133615939724) (lf 97926090784102505085681668) (lf 132507057627309) (lf 117660227125306)) (node (lf 2751766533) (lf 1827023) (lf 69827176546366) (lf 131955757547606))) (node (node (lf 1155085) (lf 132503030833321) (lf 14967070875) (lf 3326271)) (node (lf 1252047977422446610) (lf 69823350956091) (lf 53332622934096) (lf 105563585773596)) (node (lf 10671579287) (lf 40136872591368) (lf 1974385) (lf 136352327729216)) (node (lf 101166882300040) (lf 5839167571) (lf 16980582625) (lf 138555109113976))) (node (node (lf 113261375897744) (lf 3355738132) (lf 68725718556701) (lf 3211601)) (node (lf 119309428007061) (lf 12819325103) (lf 6912786470) (lf 11274838056)) (node (lf 35736342732817) (lf 876611) (lf 1007699) (lf 117661166649416)) (node (lf 130304007577741) (lf 120960776315076) (lf 3187075) (lf 130304007577741))) (node (node (lf 11879587985) (lf 136902151184553) (lf 139103322218653) (lf 3178861)) (node (lf 119857371906203) (lf 12953575585) (lf 62129722712109) (lf 11543371820)) (node (lf 88521223381137) (lf 14027432133) (lf 8255266875) (lf 16107823216)) (node (lf 7449468967) (lf 122060220711062) (lf 3162383) (lf 7449468967))))) (node (node (node (node (lf 548869) (lf 26941189365801) (lf 136904298930391) (lf 3326223)) (node (lf 5570207763) (lf 67624193450011) (lf 9298167940976811344076) (lf 3244399)) (node (lf 144131132739452940) (lf 7121298999747529801888) (lf 7584194637) (lf 11543560236)) (node (lf 123708011454621) (lf 15906611405) (lf 8389607532) (lf 17046683727))) (node (node (lf 40134926016521) (lf 91880723694654925561987088) (lf 1794139) (lf 3309863)) (node (lf 83418980732527781374738436) (lf 139100906021021) (lf 140202833862875) (lf 116558433779736)) (node (lf 4228128799) (lf 1630279) (lf 62129856929895) (lf 138550948364346)) (node (lf 56628003282983) (lf 62128917192777) (lf 17114833145) (lf 131956428636256))) (node (node (lf 112711552966797) (lf 132504104607913) (lf 53332555816989) (lf 3211591)) (node (lf 1253401) (lf 11732417495893935505438) (lf 8302034753247350751392) (lf 116558702215196)) (node (lf 14966841503) (lf 114912455614601) (lf 62129789829200) (lf 14227767363)) (node (lf 1044936280432255112) (lf 102157552558725185994768402) (lf 16712081633) (lf 1044936280432255112))) (node (node (lf 5435957261) (lf 12752191638) (lf 123709890978005) (lf 3342675)) (node (lf 7969822190145161576596) (lf 17114325167) (lf 136904835670185) (lf 117659019165736)) (node (lf 53330676293657) (lf 1794255) (lf 16712016089) (lf 138551887888456)) (node (lf 1062952877965025420) (lf 1761367) (lf 3285391) (lf 1062952877965025420)))) (node (node (node (lf 2483101701) (lf 62125695688745) (lf 136903762043033) (lf 3211543)) (node (lf 1677893651) (lf 549473243359428634) (lf 1826911) (lf 3252619)) (node (lf 88521223397517) (lf 1613893) (lf 8389501005) (lf 139649520484396)) (node (lf 123708011454609) (lf 1695823) (lf 16980484317) (lf 14227914836))) (node (node (lf 9740205152083120300036) (lf 106114751783085) (lf 6241869851) (lf 3178801)) (node (lf 14228357269) (lf 139100905906333) (lf 9371954918371161129118) (lf 131951596797976)) (node (lf 4228112407) (lf 13826064583) (lf 69826572574767) (lf 12885549120)) (node (lf 26940786663461) (lf 101553901283135817486237712) (lf 17114800369) (lf 16107044966))) (node (node (lf 385055) (lf 483379) (lf 53332555767885) (lf 3162443)) (node (lf 17593863946248) (lf 106115691405471) (lf 7248314404) (lf 131951865233436)) (node (lf 53328528793629) (lf 128107668906121) (lf 16175194345) (lf 16107044931)) (node (lf 26941055131685) (lf 51132995510293) (lf 1144052860462170336) (lf 26941055131685))) (node (node (lf 3288604689) (lf 12953526441) (lf 121510733455517) (lf 3277149)) (node (lf 1269787) (lf 35738356162593) (lf 8255283307) (lf 136350717116456)) (node (lf 87046201075363972919820304) (lf 6241787981) (lf 8523849851) (lf 14362001487)) (node (lf 3288719403) (lf 51682885648406) (lf 3178761) (lf 3288719403)))) (node (node (node (lf 4630814725) (lf 62125695672361) (lf 136903762026697) (lf 3244315)) (node (lf 5704425491) (lf 104466222637210) (lf 69825498701911) (lf 92369177608216)) (node (lf 6936696433977169445004) (lf 4899512325) (lf 110016824881924623630434348) (lf 12482895930)) (node (lf 3020234789) (lf 909391) (lf 69827243663455) (lf 139652204838996))) (node (node (lf 110512261243017) (lf 132504104607919) (lf 4501428942933745877018) (lf 3326257)) (node (lf 47830836387863) (lf 1564735) (lf 53332690051105) (lf 92369446043676)) (node (lf 10805829783) (lf 40136939708425) (lf 110621361578709332567638062) (lf 123158187999296)) (node (lf 22542538801160) (lf 132505178546321) (lf 17114734785) (lf 136355548954736))) (node (node (lf 1695889) (lf 409636) (lf 53332555702301) (lf 3293515)) (node (lf 101715094462613) (lf 17114341567) (lf 61029808136231) (lf 94569274638376)) (node (lf 18143888220177) (lf 8560262142083443769480) (lf 16175177905) (lf 13422420040)) (node (lf 216197523944275980) (lf 414377900465750036) (lf 1144050660901912768) (lf 216197523944275980))) (node (node (lf 10805715085) (lf 16711622825) (lf 123709890928797) (lf 3277151)) (node (lf 120407194837147) (lf 35738289045536) (lf 1941613) (lf 105564659515436)) (node (lf 106113677910169) (lf 7315497029) (lf 8523833451) (lf 835663)) (node (lf 4228243499) (lf 999917878962077846) (lf 3326217) (lf 4228243499)))) (node (node (node (lf 40133852209157) (lf 35737416572945) (lf 123709622395033) (lf 3277089)) (node (lf 5704458261) (lf 106115557187741) (lf 69825364418591) (lf 10201096216)) (node (lf 8117414155484147122316) (lf 117111747322053) (lf 139104127393965) (lf 123157785346106)) (node (lf 3020201989) (lf 1958095) (lf 69827176415294) (lf 136353804124246))) (node (node (lf 9887797112474236461060) (lf 106114751766673) (lf 122060556427418) (lf 3350935)) (node (lf 10671562903) (lf 69823350956079) (lf 53332622934048) (lf 10469531676)) (node (lf 12819095707) (lf 43985364631560) (lf 62129856946257) (lf 138551351017536)) (node (lf 127555698294953) (lf 6107603027) (lf 16980582593) (lf 139654620758136))) (node (node (lf 1187857) (lf 294932) (lf 68725718491165) (lf 3244369)) (node (lf 101715631349897) (lf 12819325087) (lf 60480052314150) (lf 109962437656616)) (node (lf 53328528777233) (lf 876635) (lf 1007667) (lf 123158724870216)) (node (lf 130304812884109) (lf 990910679573102740) (lf 3195139) (lf 130304812884109))) (node (node (lf 7674638256168252833928) (lf 136902151184537) (lf 139103053717709) (lf 3195245)) (node (lf 119859250970779) (lf 12953559217) (lf 8389501035) (lf 13892943916)) (node (lf 106113677893785) (lf 15906513101) (lf 8255135803) (lf 16643981391)) (node (lf 7449600047) (lf 123709622509781) (lf 3211535) (lf 7449600047))))) (node (node (node (node (lf 141841429315588) (lf 35737416622125) (lf 123709622509721) (lf 3178773)) (node (lf 3422740499) (lf 279255615845777434) (lf 9298167940976811344028) (lf 3285391)) (node (lf 414348759850500116) (lf 565315) (lf 7584194605) (lf 131952938975276)) (node (lf 106113677861009) (lf 14832738445) (lf 8389607516) (lf 17047347326))) (node (node (lf 40134926082057) (lf 91882494582086001678942224) (lf 6376104027) (lf 3326247)) (node (lf 117108525703317) (lf 106115557073053) (lf 140202833862871) (lf 117657945423896)) (node (lf 6375612447) (lf 56630687899719) (lf 69826572574827) (lf 139650460008506)) (node (lf 161631296618535) (lf 53331750363153) (lf 17114833137) (lf 136354475212896))) (node (node (lf 112161729937549) (lf 132503030800529) (lf 68725718605909) (lf 3227975)) (node (lf 144128933447761928) (lf 11732696719070832476190) (lf 7315431461) (lf 117658213859356)) (node (lf 8191210140627843104918) (lf 119310502125705) (lf 62129789829168) (lf 14362001475)) (node (lf 1342130966160048171) (lf 1744981) (lf 16712081601) (lf 1342130966160048171))) (node (node (lf 2214731785) (lf 1507478) (lf 139103322218715) (lf 3178845)) (node (lf 7969822186296669536392) (lf 17114325151) (lf 136355549880520) (lf 123156577386536)) (node (lf 53330676293649) (lf 14631420108) (lf 16712016057) (lf 139651399532616)) (node (lf 129754989961356) (lf 52232641470487) (lf 3293443) (lf 129754989961356)))) (node (node (node (lf 4630585349) (lf 62126769446959) (lf 123709622493385) (lf 3227927)) (node (lf 46730922074131) (lf 549471593488007194) (lf 53332690034775) (lf 3187075)) (node (lf 86322065875085) (lf 46734412161093) (lf 8389500973) (lf 105565599039546)) (node (lf 8265006124671624773776) (lf 663631) (lf 16980484285) (lf 131955623329876))) (node (node (lf 92919001391241) (lf 132503030849709) (lf 6376087635) (lf 3244337)) (node (lf 1237015) (lf 1135012671898730668) (lf 9371954918370892693662) (lf 136349643374616)) (node (lf 6375596055) (lf 14362984647) (lf 69826438324327) (lf 13893107776)) (node (lf 26940786663433) (lf 132506252353741) (lf 17114800353) (lf 16643981414))) (node (node (lf 1216014783430770704) (lf 417811) (lf 68725987057749) (lf 3195211)) (node (lf 17593863929864) (lf 140200686117051) (lf 557092) (lf 136349911810076)) (node (lf 35736342749209) (lf 7969930299079227113608) (lf 16175194321) (lf 16643981379)) (node (lf 59926403964965) (lf 50583239802948) (lf 1144052860462170304) (lf 59926403964965))) (node (node (lf 5436088337) (lf 12953526425) (lf 139103053766813) (lf 3342685)) (node (lf 10404368998033204142098) (lf 4362584112) (lf 7315742763) (lf 138549740404776)) (node (lf 88521357631641) (lf 7315529805) (lf 8389615723) (lf 14362992726)) (node (lf 3288719399) (lf 47834259308566) (lf 3211529) (lf 3288719399)))) (node (node (node (lf 1122313) (lf 35737416605713) (lf 119311307448473) (lf 3277083)) (node (lf 1946361877) (lf 12617998490) (lf 53332690001951) (lf 94568200896536)) (node (lf 8117288054694580748428) (lf 5704884293) (lf 139104396091597) (lf 13893058618)) (node (lf 2751766533) (lf 1712335) (lf 69826438225983) (lf 123159664394326))) (node (node (lf 109961364504713) (lf 106114751766697) (lf 14967087323) (lf 3244351)) (node (lf 47830836371475) (lf 35738356244527) (lf 53332689952801) (lf 94568469331996)) (node (lf 12819112095) (lf 44535120437257) (lf 140203907735727) (lf 12885737536)) (node (lf 26391030841352) (lf 132506252353681) (lf 17114603713) (lf 138554572243056))) (node (node (lf 1695903) (lf 409620) (lf 68725987057693) (lf 3342667)) (node (lf 119307280507029) (lf 140200686117039) (lf 7382818886) (lf 102265856147496)) (node (lf 35736342732825) (lf 8560262142083443753096) (lf 16175145137) (lf 13893173320)) (node (lf 486415151055323172) (lf 50583239688212) (lf 1135043461647171776) (lf 486415151055323172))) (node (node (lf 10805715081) (lf 16711622809) (lf 139103322218701) (lf 3318163)) (node (lf 120409073885339) (lf 4362469408) (lf 7584194667) (lf 11543273516)) (node (lf 123705863954585) (lf 7315628109) (lf 8523833435) (lf 1695846)) (node (lf 7449468971) (lf 122060287959190) (lf 3178765) (lf 7449468971)))) (node (node (node (lf 40134925950981) (lf 62126769446953) (lf 136904298930329) (lf 3211559)) (node (lf 1946329093) (lf 139101174472891) (lf 105784551419033653416149022) (lf 109961363914776)) (node (lf 8117414157133615890572) (lf 13691846853) (lf 138554573168844) (lf 12483084346)) (node (lf 368677) (lf 1712209) (lf 69826371108926) (lf 138552827412566))) (node (node (lf 9887797121270329483268) (lf 132504104607917) (lf 1810525) (lf 3178821)) (node (lf 14429659287) (lf 69823350956063) (lf 53332622835744) (lf 109961632350236)) (node (lf 14966579355) (lf 43985364615176) (lf 62129856946225) (lf 139650862661696)) (node (lf 127555161366664) (lf 5704933395) (lf 16980517089) (lf 139654889193596))) (node (node (lf 1140957193) (lf 12819308695) (lf 105180088500219139439820828) (lf 3227987)) (node (lf 119309428072601) (lf 17114325179) (lf 136905372803273) (lf 11274936360)) (node (lf 53330676293661) (lf 12175328519692063703106) (lf 679987) (lf 13422608456)) (node (lf 103365905588364) (lf 120960776315028) (lf 3227907) (lf 103365905588364))) (node (node (lf 1543675923) (lf 136901614182553) (lf 121510330736797) (lf 3244397)) (node (lf 1286173) (lf 12953526449) (lf 7315742765) (lf 116559775957036)) (node (lf 123705863938201) (lf 14832738501) (lf 2072701) (lf 16644694136)) (node (lf 12819243183) (lf 119311441764553) (lf 3244303) (lf 12819243183))))) (node (node (node (node (lf 872488965) (lf 62125695688749) (lf 136903762043081) (lf 3227925)) (node (lf 5570224147) (lf 549473243359494186) (lf 9298154428528259072156) (lf 3309935)) (node (lf 414348759850500108) (lf 581699) (lf 68727060930637) (lf 136350985551916)) (node (lf 123705863905425) (lf 15906480269) (lf 68727664902236) (lf 117661971955796))) (node (node (lf 9740061028098951421956) (lf 91882494649641645491191824) (lf 6241869907) (lf 3195179)) (node (lf 10470228117) (lf 139101174472877) (lf 140202699612375) (lf 123155503644696)) (node (lf 4228112411) (lf 12027664488512367419458) (lf 69826572574823) (lf 12885450816)) (node (lf 161635054764071) (lf 62128917192721) (lf 17114833121) (lf 138553498501216))) (node (node (lf 253969) (lf 132504104607889) (lf 51133398294557) (lf 3260743)) (node (lf 17593863946260) (lf 12953575611) (lf 884804) (lf 123155772080156)) (node (lf 1318945) (lf 128106595147913) (lf 62129789599792) (lf 15033172035)) (node (lf 1342130966965370923) (lf 51132995624981) (lf 16711950529) (lf 1342130966965370923))) (node (node (lf 3288473609) (lf 12752191638) (lf 123709890977949) (lf 3195229)) (node (lf 7969822190145161576584) (lf 9371810785588751483038) (lf 131957033337000) (lf 11275124776)) (node (lf 87045020344130017658339344) (lf 1679437) (lf 16711884985) (lf 14227767375)) (node (lf 1062952877965025420) (lf 47834326425623) (lf 3326211) (lf 1062952877965025420)))) (node (node (node (lf 2483200005) (lf 35737416605737) (lf 136904298930389) (lf 3277079)) (node (lf 1946329107) (lf 12752224443) (lf 69825498701915) (lf 3219847)) (node (lf 121506572230797) (lf 5167980613) (lf 7315497005) (lf 12482797626)) (node (lf 8265006124671624741008) (lf 647239) (lf 139104060407996) (lf 136353669906516))) (node (node (lf 110511187435657) (lf 106114751783081) (lf 8255168603) (lf 3260721)) (node (lf 17044108140563) (lf 1135012671898730652) (lf 1843297) (lf 138548666662936)) (node (lf 6375858207) (lf 1646665) (lf 69826438291503) (lf 116561118134336)) (node (lf 26940786647049) (lf 132506252353737) (lf 17114800321) (lf 16912449638))) (node (node (lf 1302673) (lf 3959840787) (lf 53332555767837) (lf 3244363)) (node (lf 88520954929301) (lf 12953575599) (lf 7248314404) (lf 138548935098396)) (node (lf 53328528793625) (lf 8560226109437932765320) (lf 16175177961) (lf 16912449603)) (node (lf 26941055082509) (lf 50583239802900) (lf 1144052860462039232) (lf 26941055082509))) (node (node (lf 5436219409) (lf 16711688377) (lf 123709890928845) (lf 3211615)) (node (lf 10404369013426501148690) (lf 4362584096) (lf 8255299691) (lf 139649252048936)) (node (lf 106113677910173) (lf 5436448781) (lf 8389615707) (lf 15033172047)) (node (lf 4228259887) (lf 51682885550102) (lf 3227913) (lf 4228259887)))) (node (node (node (lf 22541129293829) (lf 62126769446957) (lf 136903762026649) (lf 3178785)) (node (lf 46731190542357) (lf 12752216218) (lf 69825498701855) (lf 102264782405656)) (node (lf 8117414157133615939732) (lf 5704818693) (lf 139104396091565) (lf 116560715481146)) (node (lf 335909) (lf 1695943) (lf 69827176546398) (lf 14362132566))) (node (node (lf 109962438246537) (lf 97318390276241) (lf 14832853147) (lf 3277119)) (node (lf 1252017190694215698) (lf 35738356244511) (lf 53332555735073) (lf 102265050841116)) (node (lf 14966595743) (lf 43985364631620) (lf 131957436039342) (lf 131954281152576)) (node (lf 26391030824968) (lf 8855446076609906966728) (lf 16980582641) (lf 139654083887216))) (node (node (lf 1695919) (lf 3355738132) (lf 68725718556749) (lf 3178833)) (node (lf 119307280507017) (lf 140200686117023) (lf 7382818854) (lf 105564391079976)) (node (lf 53328528777241) (lf 745549) (lf 8892402629997261095088) (lf 116561655005256)) (node (lf 486415151055273996) (lf 121510330671253) (lf 3162371) (lf 486415151055273996))) (node (node (lf 11879456905) (lf 106115288604825) (lf 123709890863261) (lf 3342687)) (node (lf 120409073901723) (lf 12953575601) (lf 68727060930667) (lf 109962706092076)) (node (lf 123708011454623) (lf 7315496973) (lf 8523833403) (lf 16107044943)) (node (lf 4228243495) (lf 118761685827734) (lf 3244301) (lf 4228243495)))) (node (node (node (lf 22541666230281) (lf 62125695639569) (lf 136903761928345) (lf 3227943)) (node (lf 5704491029) (lf 103916399599773) (lf 105785658228184424664121374) (lf 10201194520)) (node (lf 2214846491) (lf 14228717765) (lf 131957301805228) (lf 131953878499386)) (node (lf 3020201989) (lf 53331750395977) (lf 17114587327) (lf 139652339056726))) (node (node (lf 95118293082253) (lf 132503030833297) (lf 53332555817045) (lf 3227973)) (node (lf 14429708439) (lf 69823216705583) (lf 53332488618016) (lf 10469629980)) (node (lf 12819095703) (lf 119310502125765) (lf 62129856716849) (lf 13422362691)) (node (lf 127555698237576) (lf 6107619411) (lf 16980517057) (lf 127555698237576))) (node (node (lf 2214731789) (lf 12752191638) (lf 105181121531399715726917660) (lf 3277139)) (node (lf 6789122479188201341064) (lf 140200551866543) (lf 136905372803241) (lf 13892911144)) (node (lf 35736342700049) (lf 1695949) (lf 8187953202) (lf 131954818023496)) (node (lf 129754989985965) (lf 118761551593620) (lf 3252619) (lf 129754989985965))) (node (node (lf 1812111379) (lf 1116998273120665752) (lf 139103053717661) (lf 3309933)) (node (lf 18143888236565) (lf 12953526433) (lf 68726792478765) (lf 117659287601196)) (node (lf 106113677893777) (lf 15906480325) (lf 68727732019293) (lf 16912449615)) (node (lf 16040583343) (lf 136903762043093) (lf 3260687) (lf 16040583343))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ea3dfc21705d9 0xd923e0c443091a 0xe223e1c46d0902 0xa7c0f1431f863e) (w 0x17e4346862a8f8b 0x1f1e2b885828c57 0xd742ee868b0c9d 0x1f2e18a87c9800a)) (q (w 0x17723e6c24b04a5 0x1f3e00285df8bbe 0x1342ed868f0bf5 0xb40e147d1800a) (w 0x1f5601681b88fa7 0x9523ebc16305dd 0x65c12947d98496 0xf423eec24b0fb7))) (q (q (w 0x67412947df8616 0x1f8e01f807a8fc3 0x12ea3f2c19104a5 0x17a430147e788aa) (w 0x1fa63248603809a 0xa423f5c03f03cd 0x1a342f547ed81e2 0x1fbe026802b0bf2)) (q (w 0x16123f8c18700b1 0x119c1b247f388b2 0x11fc2c7446788ee 0x1fde0aa82f48feb) (w 0x9823fcc0ad04c5 0x2b413247fb8566 0x113c0ae84ba8ffb 0x200620b85688fff)))) (q (q (q (w 0xf7a401c47107b9 0x4fc06048058616 0x1932403c26104ca 0x1341ae85fb0d1e) (w 0x202e1ff88069013 0x1882406c3e3100d 0x10243cd46218d0a 0x90c0e0480f883e)) (q (w 0x204e2d387329023 0x205620f84150f1d 0x6e240bc3af06a5 0x1a3c3134819846a) (w 0x1bcc12187048c4f 0x8d411c87369037 0x113c1ea481b9036 0x207e1dc83d0903b))) (q (q (w 0xd4c1a883790641 0xde6271856886a3 0x8bc02c4821883e 0x7f409a8058845f) (w 0xb2e1658058826b 0x6e2411c71500b1 0x9c413248258452 0x20a62098568904f)) (q (w 0x160a415c5710b09 0x20be2b5882d8a1a 0x191e30786850c8d 0x10243c4881f0f29) (w 0x9cc2b448318836 0x70a41ac4131067 0x5f407348378472 0xb7413148398836))))) (q (q (q (q (w 0x20f6163825e9077 0x97a41fc4e10381 0x11fc1ee48418566 0x75c27681c69087) (w 0xb6412f41c783a6 0xb7e16f828e89db 0x162055c3c50155 0x4c414a48458452)) (q (w 0x2126249859a908f 0x1952164c2c90595 0xb2e308835d0bd2 0x98a2f4c4151061) (w 0x294421461185b6 0x51607881449063 0xd94425c0f50529 0x213e16c828e909b))) (q (q (w 0x214614a80f100b2 0x150a429c64d06b9 0xb6c14848558a4e 0x216602c885781e2) (w 0x165a42dc55b0b09 0x5f4399485d8a5a 0x16f43c4485f82f6 0x156c2cd48618f1a)) (q (w 0x21962bb828690c7 0x219e12a855d07a1 0x1a419b48698136 0xee41f5486b8672) (w 0x4f421c84aa90db 0x21c627484c690df 0x1682439c56b0b05 0x152243ac2910872)))) (q (q (q (w 0x176a43bc221074e 0x124c2ce48798d1e 0x192c1ae487b8a4e 0x14541b245d98bb2) (w 0x91c11980588c97 0x8c611880588467 0x1812123c14705dd 0x1405185d70d1a)) (q (w 0x21f603c80588c0b 0x18da43fc5010b05 0xb14440c5ff0d0a 0x10dc07c4883809a) (w 0x221e1638290910b 0xf82444c09b04b5 0x2f4132488b88d2 0x1fc60ba87f0911b))) (q (q (w 0x322447c24b0fc9 0x4e407d4891804a 0x225602181e69127 0x178e1ae85e30ca1) (w 0x26c1e846518cd6 0x2f41388262912f 0x226e01280cc9133 0xf5244ec0bd04c5)) (q (w 0xc4440f489f8622 0x228e28284c89143 0x27c452c44f113d 0x22a60b180c6914f) (w 0xfda455c31109a1 0x940db48ad817a 0xd72458c21d115f 0xe8c25f48b38c9e)))))) (q (q (q (q (q (w 0x22de2dc87a8916b 0xbd245cc3b9079d 0x146c44a48bb82ba 0x195c34685f8917b) (w 0x79245fc3ab009a 0x4f407d48c18086 0x230e10782f4827b 0x132462c32509a9)) (q (w 0x85c17a45fb8bf6 0x18ae315804c918f 0x8ac02c42238446 0xc9426c48c98476) (w 0x233624583f89197 0x95c467c55d079d 0x234e18884c691a3 0xf3a46ac559079d))) (q (q (w 0x156c2c348d7889a 0x236e04d80cc91b3 0xfe246ec2b304d1 0xcea1a2c3f5068a) (w 0x11a421d48df874a 0x238e279858e91c3 0x1742472c197036d 0x19541ae48e789ba)) (q (w 0x23a622a85848cab 0x233c12a48eb8ae2 0xcda476c09f119f 0xcc1aa48ef864a) (w 0x17ba478c41f09c6 0x2b41f645ef8d16 0x18fe345863e91e7 0x175e34685d70009)))) (q (q (q (w 0x23d601f81790239 0xfa247bc56b0b35 0x96247cc3bf091a 0xc40e042598496) (w 0x122c1fa48fb848a 0x23fe42d825491fb 0x982480c56b0b09 0xd84242490385a6)) (q (w 0x216c3f244858912 0x241642d82528913 0xfb2133c0bb04cd 0x15641e649078772) (w 0xa6c14849098b0a 0x24360ce84c89217 0x10f4487c19d1209 0x244e016807a9223))) (q (q (w 0x245617182e500b1 0x22e2117c241045d 0x119c3594917813e 0x246e25283f09233) (w 0x16246cc8d904a5 0xfc2167c2d1059e 0x624242491d886a 0x2234371491f82f6)) (q (w 0x138401988109243 0x248e21e89009023 0xf321e4c3c90999 0x119c35b49258772) (w 0x1f8e1d987e2924f 0x1c6c39284930e31 0xd7c1b184829253 0x24b621b82909257))))) (q (q (q (q (w 0x17fa1c2c38503c5 0x220402645ff8d0a 0x24be00a80e09103 0x24c61af8363090d) (w 0x1c72499c09f0fb1 0xb243f649358a4e 0x8ec11582a500b2 0x17e434686168fdb)) (q (w 0x24de02681670c2f 0x24e625c833107d1 0x202230bc6170099 0x1f2249dc49b0932) (w 0xf3c0ca83bd0776 0xb74147493d91a2 0x1c324a0c29f127f 0x10f44a089439056))) (q (q (w 0x1f1601f87c4928b 0x251e16c82db00b2 0x251c49688950905 0xa7c2be83c51256) (w 0x1cf42b5858109e6 0x21624a2c43d128a 0x24ac4a2823f045a 0xa7c39b857d078a)) (q (w 0x251601f81dc90b3 0x21644a14947853e 0x14042c04859887a 0x15ac42c843d1293) (w 0x214242cc9410e7a 0x21644a14941853e 0xe0c44a4859887a 0xa94163892d0906)))) (q (q (q (w 0x2342241c57d078a 0x251416749438136 0xa942be83c51256 0x252e04d88fe928b) (w 0x1a5a4a6c4e10375 0x13dc49e494f9056 0x16044a9c50712a3 0x253a4aac8d70ab2)) (q (w 0x26c12a494f9296 0x2566136894e92af 0x10f4241894504c2 0x65c349448390b2) (w 0x24ac1528850928b 0x214611d857d078a 0x253e4ac8267129d 0x253a4acc26d04cd))) (q (q (w 0x10f402c82cf10a2 0x8ac2be83c51256 0x120e42c84830476 0x20e2428c56b0b01) (w 0x3a242cc033017a 0x1cb4233492b8066 0x1c54493494f8906 0x94c04d8944924f)) (q (w 0x24043c2495b8fb2 0x26c4a9885092bb 0x1de43c286a10dbe 0x208a4a9c38b0e82) (w 0x208e16382d11056 0x25724afc0bd07e5 0x253c233843d0b6a 0x13cc0ef44678906))))))) (q (q (q (q (q (q (w 0x253e13882608907 0x9a24aec09f11fd 0x257435c4961817a 0x23fa4b1c43d08ce) (w 0x1c924b2c09f087a 0xb1c41589679202 0x1b424b4c43d05a6 0xe0c1c2496b92ba)) (q (w 0xf1414c892d090e 0x1ada1c2c9690afa 0xe144b4c82b12ba 0x9b41314385887a) (w 0x9b4133805892db 0x10f411d88231262 0xf142be83850456 0x26c4a8885092df))) (q (q (w 0x1afc36589190d22 0x24c4242843d0d76 0x10f4476857d078a 0x24642da896a9233) (w 0x208c496848706ce 0xa6421e823d046a 0xe14115823b12de 0x8ae2be83c5090a)) (q (w 0x25a211dc0bf04c5 0x10f423389630456 0xe1641586f08457 0x5bc02c4467858e) (w 0xc0c14d8384890b 0x15f41e2891f04da 0xfc21c2c43d08ce 0x252c34a44878916)))) (q (q (q (w 0x9821c2c43d070a 0x10f4233838505fa 0xbf44b286b485fb 0x8ae488822b0de6) (w 0xbf631786850c35 0xe1620d83af0985 0x14c4326868f0d01 0xec4261446786ba)) (q (w 0x142ef86128c37 0x1f8a076c0ed0bbf 0xa7c0ef462f805e 0x1f8e07a82928c9b) (w 0x782411c29f051d 0x1620f0c58309e6 0x2572116c23f045a 0x246635c891188b2))) (q (q (w 0xb6416d894700b1 0x24643968823123f 0x24c616c8260925b 0xa224a3c44d1055) (w 0x954044811501d6 0xacc386803f0496 0x7862b881e092a3 0x15c44aec24b0abd)) (q (w 0xf1e1258255078e 0x259638689639056 0x1164415492d925a 0x25a64a3885f0d72) (w 0xb7416d822d0b99 0x24b439685610afa 0xf1e1e3890092d7 0x254639689511229))))) (q (q (q (q (w 0x254438683c70e79 0x25ac38685710456 0x24644b288231232 0x25a44a0870c92a3) (w 0x24b44a880790e5a 0x4d603c813492cb 0x1c324b4c0791281 0x26c4b4896b8fb2)) (q (w 0x24b439689650d32 0x234248cc91912a2 0x65c455492d889a 0x16024a8c6d50e22) (w 0x122c2d04965889a 0x20ac428872492d3 0x1f1c4a8496f889a 0x172c2a8862f1226))) (q (q (w 0x13cc16985610afa 0xb3c01f82c703ce 0x2464152826d0606 0x15442e4851c8aa3) (w 0x46407d836103ce 0xb1c16882cf007e 0x8ac2be826d0606 0xce228ec919054a)) (q (w 0x115c1ae45518622 0x25c6261877092a3 0xb1c3c283c70e29 0x1474136830305a6) (w 0xc0a28ec919054a 0x13141ea4973858e 0x26c226896f125a 0x124b7c6970e36)))) (q (q (q (w 0x120c4b245db8bb6 0x208a4bac8d70ab2 0x25ba411c919058e 0xb4c167803f03c2) (w 0x786152826b0606 0x26c496c1971259 0x25be34b871b0daa 0x1f64226809b0d4d)) (q (w 0x24640f0896f1056 0x4720f0c8230a3a 0xa94167803f0152 0x25de04d87d892df) (w 0xb0a4bcc7250d62 0x4bc10f88819102 0x157a4bdc5970a8a 0x654002897d877a))) (q (q (w 0x6ca4bfc5dd04ae 0x140d380190026 0x25fc2ae824d112e 0x69e04d85dd0c3e) (w 0x24f22eec44512a1 0x17741ea858106e6 0x149c0d3868b0c9e 0x26c2b585250a56)) (q (w 0x1514105897a834f 0x6543e749518b32 0x193c4bfc24d12f7 0x17762ee825504b6) (w 0x13dc2ee85071279 0x26c327c1a712a2 0x1c4c34b871f0daa 0x256a49ec56b0e1e)))))) (q (q (q (q (q (w 0x17244bc893d0496 0xc0c13581e10b6a 0x8ac28e882312de 0x78648c82a5078a) (w 0x69c4a884f70bb9 0x1dc42e4877912a6 0x16843c2856b12ea 0xb1c181826b0dbe)) (q (w 0xe6c48c82a50502 0x26c3a0838b0732 0x69e28e81e10d42 0xf1c3c282d30b41) (w 0xe6c1cc81a70e2a 0x25520d3c91903c2 0x21e430541e1889a 0x17fc026422b800a))) (q (q (w 0xa6413689728a3b 0x78436545dd9232 0x1aec2da85b30d8e 0x24b436341e18d7e) (w 0x17fe348809b0b92 0x1aec2ff864f0d95 0x15ac348809b0d7e 0x1acc04d81e10da2)) (q (w 0x177414081a70d22 0xa64163830304d6 0x1b1a0f0c9111232 0xf1c22686d10b6a) (w 0xf1e48886b71056 0x135a2eec8d50b09 0x7841e345ff8a4e 0x25c20d3c919034e)))) (q (q (q (w 0x21ba0f0c399072a 0xe6425643c78732 0x12ae1cc84aa895b 0xeda29bc39b0a6d) (w 0xb742d043b7872a 0xea61c683a88c9f 0x127a18cc3050631 0xe4424e449f8722)) (q (w 0x12861c884a0893b 0xeaa298c3930a61 0xe4c29943ab871a 0xf0e18483c28a67) (w 0x242a411c4e111f5 0xe4c233486f858e 0x179e2f3800488cf 0x122f0c5e10009))) (q (q (w 0x17f402640058bca 0x17e62fc804c8bcb 0xd72026c6010099 0x197c1e1435d8ca6) (w 0x180633183c28bfb 0xf0a329c65d0785 0x1a342fc43c38cc2 0x197634786668bf3)) (q (w 0x176a32fc68f0cf5 0x1a3c42945db8d1e 0x191634586448cc3 0x1832303c68b0c0d) (w 0x1a2c30f460d8d16 0x194e34586528c3f 0x17c22f0c6850bc1 0x19d400245f18cea))))) (q (q (q (q (w 0x13633a804c800b 0xf0a1aec67506b9 0x18ec2f943c38cea 0x182631d86088be7) (w 0x18ca312c63b0c49 0x18ec31c46338c76 0x179e31d85e68c73 0xca2193c307064d)) (q (w 0xe3c1934329860e 0xca61c78328864f 0xcb2195c3970655 0x142c459432d872e) (w 0x65c359463b8f9e 0x199e28086e88cc7 0x221a33ac48f0f91 0x9343e740f781ee))) (q (q (w 0x1a1607a886e8cf7 0x1a2e01783b300f5 0x1a3611a82770605 0x9b418182671191) (w 0x6e2347c2c70532 0xb6402c802d046e 0x214e13282610176 0x19da422c2371089)) (q (w 0x109424e806b0c06 0xbbc1768585024a 0x2022437c56b11ee 0x1f4243cc20d09ee) (w 0x6da47dc7470ede 0x13cc264490b8326 0x24b610b85489233 0x1522451c1931145)))) (q (q (q (w 0x64c264493d8426 0x16ec2dc873292a3 0x255610782ec92a7 0x256e00286290389) (w 0x1cf24b7c3a11011 0xf3a4b8c5bb0b46 0x192c3824975877a 0x640d949798df6)) (q (w 0x260e0b080cc9303 0x125c4044985803e 0xe408e4987891e 0x262618884cc8073) (w 0x19824c5c5270b31 0x1ff4436498d8a4a 0x263e10e82ec8ffb 0xae417649918572))) (q (q (w 0x10fc22586549327 0x265e18584cc932b 0x21224ccc5771315 0x12ac1f8499b8aee) (w 0xe8c2a3499d817e 0x58c0aa86c6933f 0x15dc15c88489343 0xeac2ec86569347)) (q (w 0xaec15e85e4934b 0x26a60c8825a934f 0x157a4d5c67b04ad 0x65c12b49ad8772) (w 0x26c6125809b135f 0x1c7a4cec99d07ed 0x65c26449b38fb2 0x1f424dbc4f3136b)))))))) (q (q (q (q (q (q (q (w 0xd924dcc0b30162 0x2b413449bb8e5a 0x26fe28b858e937b 0x16724e0c2c10b35) (w 0xf3a4e1c547096a 0x13224e2c3bb087e 0x149c2cb49c789ea 0x1abc4d887909393)) (q (w 0xacc2cc49cb8e46 0xeac25e49cd84c2 0x27460d084cc939f 0x166a4e9c2b91331) (w 0x25dc34949d58572 0x140c45949d78dc2 0x275e4eb86d493b3 0x19824edc6df06c9))) (q (q (w 0x27764e384cd062a 0x15dc15f852b0b31 0x15141d0898c93bf 0x125c4e0498d8a92) (w 0x14942cb49e18aee 0x2796184855e93c7 0x279e1c983910b2d 0x166a0b5c61702d5)) (q (w 0x27024f4c123024a 0x2e24e0c577025a 0xee41de89eb8456 0x10fc247843293db) (w 0x124c05c44338776 0xeec21283ce93df 0x53409680c693e3 0x27a44e080c693e7)))) (q (q (q (w 0x92c4d749c18aee 0x16a42df87b693eb 0x1cf42d2873693ef 0xad417649f793ee) (w 0xadc17749f98412 0xbd24fec14d13f7 0x28060b189ff843a 0x280e184830507a1)) (q (w 0x1e8a502c9f10939 0x1872503c5c10b7e 0x117a504c0130bb6 0xee440f83cf06e2) (w 0x14743328673093a 0x117a24ec9f10bf2 0xf42505c5e30cd6 0x12e2506c3cf06e2))) (q (q (w 0x12f2507c3a10896 0xbca508c38d0722 0xe4c2a34a13843a 0x16943d14a15871a) (w 0x16f43d44a178b4e 0x1cf250cca170f6e 0x17043d448139026 0xeac25f4a1b8b52)) (q (w 0x287e05c80ca943b 0x6ca510c43f0975 0xae44aa4a23804a 0x282e5068a0a944b) (w 0x25f24f8c9f1079e 0x574177424f849e 0x289e125828892fb 0x15244c683a70bf5))))) (q (q (q (q (w 0x28a60ad84be931b 0x96a515c7cf134d 0x28be04d8a2d832e 0x934518c1951455) (w 0x28d609580c69467 0x19ec4594a37829e 0x28ee4db858e9473 0x28f6109821d0de5)) (q (w 0xd9251fc16305e9 0x145c28d8a418ef2 0x7c0a980cc9487 0x26ec28a873682a7) (w 0x84610881b6948b 0x1a5c125894504a5 0x28043c64a47945e 0x169c2d2872f0f12))) (q (q (w 0x1da41b24a498b52 0x1cbc15386fc9497 0x29243c98991111e 0x293e15c87d6949b) (w 0x1e3443085bf0e5e 0x28ec5248793149a 0x291e52386a30e2e 0xf42524c78106c9)) (q (w 0x19542f383bd011a 0x293628184f5098a 0x2be04680af018d 0x272a1c4c0430711) (w 0xf2c50e49cb948e 0x131a50ec3150622 0x6640db4a478906 0xddc01d4a518032)))) (q (q (q (w 0x294e0ea837783a6 0x179252ac9bd0195 0x1fac1674a5782be 0x296611082f48fd7) (w 0x275a52dc52309a9 0x2243ef49d79396 0x1be437a88088fbf 0x297e501880894bb)) (q (w 0xf32530c57110fd 0x12e2531c309060a 0x1172532c38d0722 0x8ec46446518ca2) (w 0x14942cc4a678606 0x29ae15c859894d3 0x86c536c15f05e9 0x12e40a784a094df))) (q (q (w 0x196433783ab097e 0x22e44c2889f0cc2 0x19641d5489f938a 0x29ce18b87c894e3) (w 0x160a53ac35d0cfd 0xae447b4a7789f6 0x8244fe87d094f3 0xbd404580990436)) (q (w 0x29ee125816304aa 0x15c453ec4f70b05 0x29ac274887294ff 0x29fc3c685b10f26) (w 0x1d0c2b88a7b0f12 0x124c3004a7b8ece 0x2642cb855f0bce 0x21cc3ec84e90116)))))) (q (q (q (q (q (w 0x17242d987890f26 0x29ec3978a7d0f1a 0x92c3a1857106b6 0xa240f981c48c03) (w 0x18a4459842b051a 0x2641ba80050f9e 0x1f6441585830116 0x18041258571111e)) (q (w 0x275c4bb87430ece 0x27a410d8808838b 0x29ac17782ed09d2 0x1aac2d886b10572) (w 0xdd422286a714c2 0x27e42c18585089a 0x1a6434f869b0ae2 0x18a622689008c03))) (q (q (w 0x17242d986a70d62 0x1332535ca610d56 0xc0a53dc3170332 0x29ac30047eb8fd6) (w 0x7164eb81c50d46 0x534300c1fb1011 0xbb42b6856f08ae 0x29bc2c1858905ea)) (q (w 0x1c4c387821d0a8a 0x1c6a535c70d0d2e 0x1624392844d0b62 0x275c535871f10e6) (w 0xbb2535c1c50e2e 0xbba53ec2090576 0x29f4404814d057a 0x111438d85b10e4a)))) (q (q (q (w 0x29bc389870f089a 0x58c50e889e94ff 0x16c4330871b0cb2 0x161448487250ade) (w 0x142c38f8a7f1202 0x1c4c387850109f6 0x83c51f489f94de 0x1c5c44f89d6943b)) (q (w 0x29ac0e2870d0d2e 0x11342da871a913f 0x140443985890e4a 0x1c6c314872494d7) (w 0x1c7c2e485b314ff 0x1c5c4eb889f14d6 0x8f40d341c5838a 0x275e0f88466913f))) (q (q (w 0xadc177811f0511 0x48409684ba823f 0x2a06171826894d7 0x1612541c3bd07a1) (w 0x11408e4a85889a 0x2a1e22c8900808b 0x2a262a281ab09ad 0x1612545c09b079d)) (q (w 0x14344a84a8d888a 0x19540cc85e6951f 0x271418688089523 0x124c2cb4a9387aa) (w 0x2a5e2808588952b 0x246a4a4c56b1291 0xf043e4491b8822 0x13f44a84a99877e))))) (q (q (q (q (w 0x2a6e04a825492a3 0xc9a54ec31d07b1 0x13d43e447e98fd2 0x13540d187e8953f) (w 0x65c26647e989ae 0x1d8c551c3111543 0x2a9e0ca87d0954b 0x8c2434c31110d1)) (q (w 0x2c12b4231848a 0x2aae0d082569553 0xfc2556c643064d 0x51c0744aaf87fe) (w 0x5441774ab18112 0xf741be831c9567 0x149c2d18724956b 0x31a55bc21d133e))) (q (q (w 0x1dc01a4ab982ae 0x15a40dd81bf0826 0x2af619287189577 0x31a55fc2730da9) (w 0x58c17947f98ff2 0x2b0e28285449583 0x2b161f585591091 0x165a4b7c3a712dd)) (q (w 0x11a41ee4ac78aea 0x2b2e10081b89593 0x1c742a383a70fd1 0x124c10e8713065e) (w 0x267c3884acd892e 0x1c9438d859d159a 0x15d44044acd843a 0x1c9449a8acc959f)))) (q (q (q (w 0x16dc38f85a30b72 0x151a566c5bb0e1a 0x2b4638883a30a4e 0x2b4e1d1850310a9) (w 0x262c2ce8573130d 0x10f41ec4ad58a4e 0x8345698ad495af 0x1c743888ad10442)) (q (w 0x1c4c56686d509c6 0x1c9438f871b0e1e 0x16ec38685b70ad2 0x39a566c5a30b72) (w 0xc4c33d4ad1815a 0x2b363fd8acc95a7 0x151a4ecc4f513b1 0x24d61d18221126a))) (q (q (w 0x14944c3844b097d 0xbca56cc3a30a56 0x70a56dc2bb041a 0xcf42a380150402) (w 0xe8c38e8ab70daa 0x58c2b1893515b2 0x16ec386840b0d2e 0x101c38883ff0e2e)) (q (w 0x168c3928acd1252 0x16e438d85b70e3e 0x1c5c18887130e1e 0x24a420383ff0e22) (w 0x24d656685b90b46 0x1c5c55bc3b907d1 0x2b6620384130e32 0x269c56ec52b0b39))))))) (q (q (q (q (q (q (w 0x191632486450c06 0xaec567c573159d 0xca4293887b152a 0x2b6443680b30c8a) (w 0xe841d3870f0e26 0x104c38b841f0d2e 0xe8c38884070e32 0x149454a4645897a)) (q (w 0x10fc25c4ad98ae6 0x2b7615d8adc95bf 0x17ec56c8adf0cc1 0x1c5c1d18a0f15ba) (w 0x102c20b87110e32 0x58c0b28697083e 0x1c4c49a864502a2 0x1c9438f871b0e1e))) (q (q (w 0x16ec38685b70b46 0xea322cacd0b72 0x167201dc5f90bea 0x1a5a49ac2610566) (w 0x2afa566c71b147e 0x2afe38f8acd043a 0x26344b783750971 0x14ac29285751012)) (q (w 0x1674424815102ca 0x9d455f4acd85e6 0x19142db85bb0e1a 0xe8c25e46458b72) (w 0x252422a86b6957f 0xcac1a380e702f6 0x16bc38d83f70e4a 0x9bc32287230b8e)))) (q (q (q (w 0x26d436a4ad98816 0x131a56ec50109c6 0x14044394adf8616 0x124c24a888295c3) (w 0x13be277855e95c7 0xf72572c0110c09 0x167c1304ae78112 0xfd42cf826295d3)) (q (w 0x149c4624aeb817a 0x1914439872295db 0x1c8c2d687250a02 0xcac4564aef8c8a) (w 0x2bce19583f695e3 0x1ada57ac52709a9 0x10f422a83dd014a 0x15ac54287171202))) (q (q (w 0x191439185ab0e4a 0x14043914af78e36 0xc2c4774af98c8a 0x115435b80a507b6) (w 0x1c8c57c8589087a 0xcda57cc3a30c8a 0xc9457c87170622 0x14044da4af98746)) (q (w 0x1c4257ec6d515f7 0x19143918af915ba 0x1c7c13a85690e36 0x2b7638e871915ee) (w 0x2f42e28ad90e3d 0x14e457585d095b3 0x15a456e8ad90c8a 0x13745794ad984ea))))) (q (q (q (q (w 0x2b7405e8ad90e3e 0xcea56cc2750ad2 0x1f405b4add864a 0x2bce294854695d7) (w 0x16ac57bca970e3d 0x105c38b844d14fe 0x1914391871b15b2 0x170c577871e94ff)) (q (w 0x98253fca7f15b3 0x262c38e4af98aca 0x1c8c2b58af90566 0x14044694af98c8a) (w 0xfc42458abe95ff 0x2c0627187110656 0x2c04581c9ff0da9 0x1c942d6871b02c6))) (q (q (w 0x29fc34b856315f2 0x15a41398b0295f3 0x234c38b4b0182c6 0x2c0420383ff0e22) (w 0x1a5c2808aef0e36 0x2be4322872314fe 0x2be6203837895df 0x1c8c386826f15fa)) (q (w 0x140442a4afd8c8a 0x2bf438883a30e3a 0x16bc39285c70e36 0x1c8c38c8aef0e1a) (w 0x10f42c24aef8c8a 0x1c5c516808907ba 0x15a413986d5150a 0x1c6c38c840709ba)))) (q (q (q (w 0x16ac392856b0b86 0x19143918aef0e3e 0xdf4235836495fb 0x2541ee83df0d6e) (w 0x2a1438b87150112 0x33438d87250ad6 0x9cc2b386d5004a 0x58c32287230b56)) (q (w 0x29fc34b85c30e36 0x2bbc38f85c50e1a 0x20221becafd0e22 0x2b40654b03873e) (w 0x1b541fb8025160b 0x1c642b484df0656 0x1a5c2e1871b02c6 0x1c7c2e2870d14fe))) (q (q (w 0xdf457e871115de 0xffc542871686fb 0x170c38d871906fa 0x1c7c2d587250ad6) (w 0x2034322872315de 0xe8c42a437d94fe 0x2bbe139837c901b 0x259a57ec273100d)) (q (w 0x259e32287230b56 0x1c342b285671601 0x29fc34b837d04de 0x29fe5738a2c8acb) (w 0x259c21e844d0e2e 0xdf42b385650e3e 0x19143918aef0daa 0x15961dc88d686fb)))))) (q (q (q (q (q (w 0x191612d897f04a9 0x259e29585251011 0x88410680b31105 0x2bbe2b6858292ff) (w 0x2c0610688791012 0x20a2577c4f715dd 0xc2c1f04b0789c6 0xaec15e88089613)) (q (w 0xdf456c871a9617 0x2b6612685da86fb 0x1342586c1970361 0x13ec45944d1832e) (w 0x19ec0458254961f 0x2c462fd85e50bb6 0x94c589c0990cf5 0x10f41ee4b1584b6))) (q (q (w 0x2c6604a825a962f 0x202258dc32b155d 0x37a58ec495091a 0x59417a4b1f828e) (w 0x2022591c21b1643 0x51c1814b2582ca 0x11044594b278566 0x2ca62c2858306ea)) (q (w 0x1104595c56f0b09 0x2cbe27d87c8965b 0x1982598c43d1611 0x127a599c44108a2) (w 0xc941f7449f8cde 0x8842838878966b 0x2cde271832a90f3 0x2ce62b684ff0b05)))) (q (q (q (w 0x69259dc3ff0ad1 0x2cfe2ed8b3d8c3a 0x12f25a0c0f30875 0x15225a1c06900ca) (w 0x2252034c06700d2 0x1c543e148958472 0x12160bf8484968b 0x2d1e24085150b1d)) (q (w 0x2d260cb819d0449 0x176c5a5c08f04a9 0x135a5a6c1a10cf6 0x2d2a5a7c1f103da) (w 0x17943e78b518cf6 0xbbc0a48159169e 0x2d56188886696a7 0x19c19e4b57813e))) (q (q (w 0x131c29e8b4900de 0x42421580ee867b 0x11c0ac80610206 0x42421588b296b3) (w 0xf40a485230206 0xc3c5ac85fb1692 0x188c0d284d7067a 0x176c2fb86130c5a)) (q (w 0x954126867b000a 0x2d3c0d0819d032e 0x136448d8abc867b 0x1c9455f81a50e36) (w 0x5245a982bd025e 0x1c3c38985fb1692 0x2d5c38b81a1032e 0x1004456491b969e))))) (q (q (q (q (w 0xc945adc719157b 0x246c03780670676 0x176c34b86310c46 0xcf40478095000a) (w 0x1c5c0d0870f0e26 0x23c3e7400596ae 0x69430f85e4867b 0xc9426a84d903f6)) (q (w 0x1a5c20888ad0e32 0xbb40a4815502b2 0x22ec38d871305ea 0xcac5ab8717000a) (w 0x1638881970e3a 0x10f4238885b0e45 0x1a5c318c41107b6 0x27c04a830b0e2e))) (q (q (w 0x94c12d84cd0112 0x246e00288bb0e36 0x12ec037812f0bc9 0xf825abc1ef097e) (w 0x5741778b57087a 0x1a5c38986310e36 0x27418587cf0e2e 0x934044809f012a)) (q (w 0x1c3c129825b099a 0x96a002c91b000a 0x2d761ee891b8112 0xc62318c30b0c61) (w 0x13342648b5f86e6 0x2742eb863d078a 0x1c3c129825b049a 0x3925b0c005065e)))) (q (q (q (w 0x39a5b1c0e90266 0x220a5b2c2710176 0x19c5884b6780ce 0x57404a8a37019a) (w 0x9c40dc4b6983de 0xcc0ae82f50402 0xbbc17a8b690d2e 0x14387871302ba)) (q (w 0x2d840cb86d50342 0x21143f88b6496d3 0x1c5413881b90452 0xbb25b5c033081a) (w 0x4ac0624b5396a6 0x17b45ac802b1622 0x19ec5a785db0c26 0x55412a82f5049a))) (q (q (w 0x2d4c5b58697012a 0x1c3c3898b690e36 0x1b540d08005065e 0x2d840ce86f1032e) (w 0x113c4764b598e3a 0x2da6159894e96c3 0x33417a80670055 0x17b45b4869702aa)) (q (w 0x93436a8b530bb6 0x96c12a81970342 0x14197870f0e26 0x2d6438b871d013e) (w 0x1c8c5708724800b 0x17242e085b50e3e 0x24125a9c0050e1a 0x18f418c490588aa))))))))) (q (q (q (q (q (q (q (q (w 0x27c468463d8bae 0x2741b9863c96b3 0x96c26484cd011e 0x65c197870f16b2) (w 0x1c5c20a8b5c96b3 0x65c5ac843d089e 0x24e25accb530e36 0x123c25c448d891a)) (q (w 0x19ec45989398886 0x13244e3809d0a06 0x1c7c1d1825304b6 0x16a42df871b0e4a) (w 0x1c3438787130b82 0x2d643888197000a 0x1334044863096d7 0x241438d825304b6))) (q (q (w 0x2a8c38b8b6b0e46 0x1b540cb8b590e22 0x25451686d48c63 0x160a318c6310d2e) (w 0x2dae1298b598ab6 0x2c3a5b6c19d0a1a 0x1f3c2c1844908b6 0x23c04e855b10b6)) (q (w 0x2caa5b7c25b04a6 0x25447f4b2b8892 0x16cc3924b7188aa 0x1c6c22a85850ad6) (w 0x2bdc002870d16a6 0x2bde5a9871b08aa 0x24322efc5df01dd 0xcc2724b738a0a)))) (q (q (q (w 0xfca5bac1bb0372 0x1c6424580bd0802 0xfce1d18add0972 0xfcc5bbc5bf0e3d) (w 0x5401987110656 0xcac2468b5a87e7 0x18f43e7832f1166 0x13f42ae824d013a)) (q (w 0x1334129825b06e6 0x1c3c389819d0992 0x2d4c38d88ed0e2e 0x206640c86f0891b) (w 0x2bdc39183f3091a 0x1c6c13b88ed0e2e 0x14386863116a6 0x10c42ef43f38e3a))) (q (q (w 0x12ec12681a114d6 0x2a6c12d80c7020a 0xfcc34b809502ae 0xfce5a9871b0e1e) (w 0x3340ce80151031 0x2540ab826b04b6 0x1c6c31880050e1a 0x224584443196a6)) (q (w 0x8d42df8b74891b 0x1c8c1be819d0de2 0x14386827715ee 0xa9c2c745df8c62) (w 0x1c342828b768c63 0x206657b8723000a 0x1bc206ac0d504c9 0x132427988190c62))))) (q (q (q (q (w 0x1c8c1f9843d0bbe 0x1c34218869715ee 0xe8c25c4005800a 0x110c24784ba87e7) (w 0x29341dd83d08863 0x15b453b45df898a 0x93404582568c63 0x23542c04819832e)) (q (w 0x192e3be864a949b 0x2a72098c13110f9 0xd9243ec3fb08e2 0x15ac4744a778d82) (w 0x6ec03b81be95ef 0x2d4e3fd898a80ef 0x200a5adc8410b35 0x6c066480387f6))) (q (q (w 0x4e4060401b8132 0xa1c0f587d08273 0xf4a5bac16505d6 0x1e321e9c309060a) (w 0x2de63978b778b8a 0x2dee39985c50f45 0x2df62d785c50f6d 0x13225bfc4970b35)) (q (w 0x254c3d34b818a02 0x1cbc2dd879092a7 0x170c2e387369707 0x1cf42d58736970b) (w 0x16dc39d4b7d96fa 0x16ec3da4b878e6e 0x1c0a5c3cb870b8a 0x1bf25c4c735042e)))) (q (q (q (w 0x24d25c5c72f042e 0x1c2a49ac4930a4e 0x1e325c6c7090b46 0x1eda5c7c7910b6e) (w 0x1e8a5c8c7b50b46 0x9825c9c7a70b6e 0x15ac4c54b9585ba 0xaec2978598972f)) (q (w 0x2e6e3fd8b969733 0x98a5cec2c704c1 0xb8c1304b9f8272 0x2ad655a83de9743) (w 0x15a25d1cadf07bd 0x57425f4ba59016 0xc744454ba788aa 0x67415586f29753))) (q (q (w 0x2eb62b585969757 0x2ebe132813f04c1 0xfa25d8c035037d 0x2ece24988490ab2) (w 0x2ed618783130f91 0x12f25dbc6311651 0x59425f4bb9874a 0x1dc5d84bbb874a)) (q (w 0x2ec624584b880ef 0x2a72452c0971149 0x2abc4ce8361086a 0x2ef61ff832b133b) (w 0x8ee167823b00b1 0x12f25dfc0c3100d 0x13cc56f4487890e 0xc0c14e85ca9783)))))) (q (q (q (q (q (w 0x1fae15287ea9787 0x28a4a5c44d1295 0x1e141b24bc5801e 0x274618989d0978f) (w 0x2f2612a809d0bb5 0x18125e5c3a3066d 0x5942f240098012 0xbb417a82b5179b)) (q (w 0x43e08781e2979f 0xd92390c37d0e41 0x1c541b24bd18efa 0x204e50d881297a7) (w 0x25e250dcb8516f5 0x15d421949799486 0x2a6e1258a9a8867 0x22525bdc56f1519))) (q (q (w 0x82c57948958a32 0x214e138885297ab 0x2a624e5c1a91395 0xc1431e4a998612) (w 0x2f5e1358b9c8c7b 0x24ea4c3c391130d 0x284554493b8722 0x2c761c88b1c9553)) (q (w 0x259a4b7c38d12dd 0xe4457149678726 0x2ed61828bb495c7 0x27c25abca1116ad) (w 0xe4424e49f18722 0xf4e1e98a92893b 0x1f22549c2211601 0x124c5664b01860a)))) (q (q (q (w 0x19d61c88674959b 0x237a4f6c30913d9 0x9ac4814bd98042 0x27c650189f09207) (w 0x10ea33ac9e50ce9 0x14645244bdb81ea 0x2f7e14f829097bb 0x5a203ac0750379)) (q (w 0x137441446178c2e 0x94c5898bb697c3 0x11442c44b1384b6 0x94a5f2c50b17c7) (w 0x2e25f3c1970ab6 0x9625f4c51d0c1e 0x1343434beb833a 0x58400f80ca8d0f))) (q (q (w 0x166c0fd859697db 0x2fc60cd867a97df 0xa3412981cd0b05 0xb3414741cd8496) (w 0x236046897497e7 0x26c55585df04ad 0x2fd614f884a8bbf 0x269c5fbc09d0cf5)) (q (w 0x96c129821b17f3 0x1bba5fdc2f505de 0x237a5fec6e915da 0x16c43d948df8046) (w 0xf625ffc7bb0f4a 0x2302600c31b08fa 0x230614f831d06fe 0xf64601c47d06c9))))) (q (q (q (q (w 0xd92460cbf51182 0x30165fa88c11802 0x1b6c3718bfd0dcd 0x301e28d836497fb) (w 0x1cf4604caed0e69 0x162605c7370e52 0x10c1b24c0d8276 0x2b043984c0f97ea)) (q (w 0x462608c7950d4a 0x300e5fa829f1806 0x2122602c3ff1809 0xbb46054c138ad6) (w 0x301414f893f1822 0x8b43f682010566 0x303c09a8c030276 0x247e14f828f123e))) (q (q (w 0x4ec607822d03b9 0x301614f828f052a 0x247e48f84171181 0x230648f840f1181) (w 0x1ba43778b970dcd 0x1bb45c086e8923f 0x1ecc28087b89823 0x305e0cb86e8982b)) (q (w 0xacc0cb82ed0dad 0x306e0cb86ea9833 0x4d40fe8c0d1805 0x303c14f81dd046e) (w 0x13cc60c84c89807 0x303c10087ed03ca 0xa7c0ee8c03053e 0x21140ee4c03981e)))) (q (q (q (w 0xa7c601828e981b 0x303c3f681dc9807 0x215c6064c19853e 0x8ac5754c1d8dda) (w 0x792115c0a10126 0xbca0f2c29f181e 0x26c35649c39386 0x298c04985da983f)) (q (w 0x308e13a888c9843 0x3072612c2b3051d 0x79460384f3136a 0x79614f8bf5181e) (w 0xd9260ec26f1739 0x8b448f4bf597ea 0x15f44da8c10923f 0x7740cb891e9823))) (q (q (w 0x2e5c39b491f853e 0x80417687350e7a 0x247c60884f303c6 0x24fc0f28c19053e) (w 0xa7c6078857181a 0x8b428c81e2923f 0x78c612891e83c7 0xa7c6078bf510ae)) (q (w 0x247e226858883c7 0x2fd65d7893100b1 0x1e040f18b730e11 0x303e1398260981b) (w 0x98416e8b730e15 0x168c3c24c1184e6 0x30640f18c109833 0xa8c4264c11981a))))))) (q (q (q (q (q (q (w 0x1bfc57686f6909b 0x2dcc3804c2796e6 0x1d740ce88aa9853 0x1bda455c7030f16) (w 0x151410b8b8b11a6 0x22ae17488ab0a4e 0x4740c7813500e9 0x22ac27188f10152)) (q (w 0x105c55d407585d2 0x1d41ec85670ac6 0xdec147829501e2 0x163c279838706fe) (w 0x78c15184810b72 0x158c03b4075909a 0x9cc1f88c2315f2 0x1dc49a876c80ef))) (q (q (w 0x1dc41cb839904e6 0x304403a87750b72 0x2dcc3794075981a 0x1cb203bc5bb03c6) (w 0x303403a80770b76 0x11fc545876880eb 0x115453b4077887a 0xd7c0c4817b0ee2)) (q (w 0x9cc0dd437b86c6 0x83c0c881d4870f 0x2136279890c83ab 0x85440448ab8df6) (w 0x2f4c327878491e3 0xd7c1cd85710ad6 0x160c545c3630732 0xcf44594abb89e6)))) (q (q (q (w 0x290c55d8bdc867b 0x22ae3bc88ab06c6 0xe1e11c84df070d 0x12ea55dc2b905dd) (w 0x2c9e2498849164e 0xe5c1cc80bd07f1 0x2c9c1bd830297bb 0xdee2b588490566)) (q (w 0xa6c37d888f0e29 0x240422a8a77054a 0x1e045ee876d06f6 0x15542d985bf0f0a) (w 0x1dc4136836306be 0xdee3bc85c90ef2 0x1de2608c5c90ef1 0x114451c4c2b8b7e))) (q (q (w 0x12243f28b390882 0x6ca244c7410716 0x12cc4804c2d83da 0x16cc3c287d117de) (w 0x32c0a7808b0132 0x1e04545889117da 0x2b43aa80251856 0xe641f883f907fa)) (q (w 0x1de43a083970716 0xbe43fc4bed8e5a 0x1e040d3814705fe 0x1cb43bc823d0b7e) (w 0x26a437d42f98136 0x2fb43b4809b05f2 0xdec3508c110ee2 0x26412d42f98e5a))))) (q (q (q (q (w 0x220217fc1910912 0xe2c4c287d9146e 0x2fb61c588808913 0x19643ba852d0cc1) (w 0x110422880250756 0x2cc25d84bd0196 0x1d041c58bed029e 0x25ec0db46598926)) (q (w 0xb0c25e863500de 0x1964023801f02c2 0x2ca232cc4930e82 0x21cc12984e912f6) (w 0x122404586590496 0x2a2c6098bad17de 0x1e1424985bf0f02 0x1dc417c876d0b66))) (q (q (w 0xe2c1bd86a11822 0x1df439687790e82 0x157c041863a85f3 0x2edc31885830cf6) (w 0x11043a0838b13a2 0x12262b5890106f7 0xe2c5db867b04a9 0xa640ef46598e82)) (q (w 0x2db43ec86fb17a6 0x1cb41b1835f0912 0x16fc3c287710f02 0x90c3aa85b30b92) (w 0x1cb417c86df09c2 0x180a17cc8ab0ef2 0xacc176448982ca 0x30462d8877897db)))) (q (q (q (w 0x19ea615ca8b0b09 0x94c12d84cd0022 0x1d041c58bb7032e 0xdec32c4c2f8ee2) (w 0x1b7c270875513a2 0x1de43b88c2b185e 0x13ec328437b9516 0x13ec19e86508cb3)) (q (w 0xf141ba87410716 0xae43268bd2985f 0x2cac2128a7711ee 0x22ac1b1835f185e) (w 0x21cc3bc8555095e 0x2cba617cc110f0a 0x30bc3b48093088a 0x21cc1ba87410716))) (q (q (w 0x2c3a597cc110f0a 0x29da587c7410716 0x19ec5878b2b0c9a 0x2cbc3ec825517a6) (w 0x22ac3a0836306be 0x21cc1ba87790aaa 0xfc2587cc110f0a 0x2cbe1cb839907f6)) (q (w 0x264066800b04b5 0x51c0be86a1185f 0x14c40af86869863 0x1a843aa83250036) (w 0x130c208840d07d2 0xaf4597876d1862 0x23dc5f785970ed2 0x2cac212844514ee)))))) (q (q (q (q (q (w 0xe641af835b084e 0x10f41c58363072a 0x27432c4c318ad6 0x30c40d0825b0142) (w 0x1e144398375161e 0x30ac1bd84af1822 0xdee17c87410716 0x1bea00ec01d036d)) (q (w 0x2c821bdc37b16da 0x166c32cc9a7042a 0x1e1433d88b3091e 0x143c27e864f0022) (w 0x156c2648bd3099a 0x674129825b0f9a 0xd8c1cc835f0736 0x2c3e3b887410716))) (q (q (w 0x304601485ef0bc9 0x2c3e17c8b0f0df5 0xbb4177807f16e9 0xae42bb8289001e) (w 0x92c4f087cd0fb2 0x30c63a0838b1857 0x77a619c06f1011 0x2f4c2aa82a11156)) (q (w 0x1dc42d287851862 0x1e041b1835f0ef2 0xbe61bd82f9161e 0x1e0417c85bd0ef1) (w 0x22ec53b42f986f6 0xd7c4c98bd30546 0x1e14396820106c6 0x3094176437b8ee2)))) (q (q (q (w 0x155c1bd82010aab 0x16942df872d0b7a 0x1de41cd83951156 0x2c3e0d181b486f7) (w 0x1c521bdc2f906f5 0x1cb4100837b1326 0x155c2df85a50f0a 0x22ac3bc83950736)) (q (w 0x2943b4437b85f2 0x23fc22a844d14ee 0x1e041b1835f0112 0x10f408b49938ee2) (w 0x5740758a770b0a 0x1c5417a81cd028e 0x1cb42e786fb0c9e 0xd7c1cd82430472))) (q (q (w 0x1dc410083630732 0x112618c7811516 0x14c1af82490602 0x3ec08b404580ae) (w 0x173c17a864f028e 0x29dc022823d0e5a 0xe6c2c2843d08aa 0xd8c02a839906be)) (q (w 0x1e0454587710402 0xfaa022c9931862 0x25ec2598aeb0106 0x94c2c2876d0c1a) (w 0x1da40a88abd179e 0x2a1417a82550dbe 0x1c54156824b0472 0xbec39685cf0c9e))))) (q (q (q (q (w 0xe641cd8a8b008a 0x8043a083970716 0x155c3b880c30f02 0xe54455877905f2) (w 0x257a022c37b0736 0x130a02ac3970732 0x240417a843d028e 0x80402bc3950732)) (q (w 0x9263c087850e5a 0xbb4156c59509a9 0x1dd41dc832507d2 0x155c2d887850402) (w 0x22ac3bc85c90e5a 0x1db43aa839b072a 0x1044202841b0ed2 0x1142e485b10492))) (q (q (w 0x22ac3bc82f90aae 0x1161bd839b072a 0x165c1f483250a61 0x109c212876d0eaa) (w 0x1174597840d06b6 0x1982124c4af0ed2 0x1a24124844509f6 0x27a430185fb0cda)) (q (w 0x21cc537837502aa 0x15c48082f514fa 0x1a8410087410716 0x15ac2e4872d008a) (w 0xdec3c085b10f0a 0xbe42ab82390dbe 0x22ac3bc83950736 0x19b4344824885f7)))) (q (q (q (w 0x14444048603088a 0xbb44398b390576 0xbd40aa815f029a 0xbec37d80571202) (w 0x16c439687850ad6 0x8043a0838b0b92 0x22ac3bc82f90aae 0xdec3c0839b072a)) (q (w 0x28fa02bc0450d42 0x28fc39642498402 0x1dc43508201047a 0x90c17f86de85f7) (w 0xbec37d82490e5a 0xbe42ab80570ee2 0xe6c1ca88ab0ef2 0x114350837b0f02))) (q (q (w 0x86c58a89a6808b 0xe2c0b187d705ea 0x2d7202bc1970e82 0x2b41f74249887a) (w 0xbee124858485f3 0x1da402b86a1082e 0x170c3b881971546 0x1143bc85ab0f0a)) (q (w 0x20a4314876880af 0x1e1402b875509ba 0x1de42e185ab0ee2 0x15e36f8a8b008a) (w 0x124c17fc32507d1 0x16dc3c043018772 0x15e022877900ae 0x155c10087fb05d9)))))))) (q (q (q (q (q (q (q (w 0xe541cd805709be 0x15e02288ab0ef2 0x1de402b85c50e59 0x65c5894057808a) (w 0x1e042b587410716 0x1dc42d587850b6e 0xdee02287790b86 0x1376022827300ad)) (q (w 0xdee26e837b0dbd 0x15c1bd82750d41 0x15e4c78045808a 0x2dba1bdcc1d0e41) (w 0x102c4af44dd832e 0xa3a336c3970732 0xaac2c747798546 0x13cc28087811053))) (q (q (w 0x58c55f48ab808a 0x264e2ac89c892bf 0x30c61cc839b0b41 0x2fe261acaed0ee9) (w 0xbd412d87e502b2 0xa8453b86fb0322 0x8743a0838b0546 0xd7c15c8bd3008a)) (q (w 0x2fdc12d4bf986c6 0x2f4c5fc828e97ef 0xacc61887850572 0x1e041b1835f00ae) (w 0x2f4e249886c80af 0x2fe6136817b0605 0xb1c61bc29d051d 0x15c39687811873)))) (q (q (q (w 0x65c45584c89877 0x25ec4c285e49157 0x1da41de89430136 0x22ac21e847f00ee) (w 0x1bec2e0877113c2 0xd7c54d888f14ee 0x1e043a0838b06c6 0x1c544ef80570e5a)) (q (w 0x16a43c280451876 0x1de3c080570e5a 0x15c39685c10f01 0xe9c0ad84bc9157) (w 0x277c4f085fb0926 0x1da455e85db0eda 0xe2c04f808f013a 0x1f640228741072e))) (q (q (w 0x30ec38a88ab0ee2 0x15c39685a90f0a 0x22ae03b86a10f02 0x15406f8409006d) (w 0x47201bc053017a 0x1da423f858f03b2 0x266c1598303135a 0x22437d80370eda)) (q (w 0x1dc412589f5111e 0x22ac53b85c102f6 0x15dc03b86a104da 0xd8c1af85a90f0a) (w 0x15c39687810352 0x1bea01bcc3b0e2a 0x1c5401b82a7111e 0x15c39687811876))))) (q (q (q (q (w 0x14e163828e806f 0x156283845b0b11 0x11202bcb2b0679 0xdc03bca8b10fe) (w 0x7662838588806f 0x1b7a19ec44110f1 0x14044b24363806e 0x1b7e5ee86a08a0f)) (q (w 0x179a43cc235034d 0x322455c08b0132 0x9ac13049658666 0x1a32545c363130b) (w 0x21ec3ba4bdd82f6 0x26643ba4c3b8ee2 0x2a2c15982c70e2a 0xe9c5144c3d808a))) (q (q (w 0x30f416987849453 0x5443e84a8b9516 0x83411087410716 0x15dc1444c3d808a) (w 0x169c0758785187f 0x30f43b88479022e 0x1e0417682ef028e 0x1e1261ec6c100ee)) (q (w 0x310e15c8c419862 0x27c0498c3d0566 0x92c3ec800f0112 0x30f6545872d0f9a) (w 0x1c52622c16514b1 0x311e3b48c3d184a 0x1f3c2f289e90f09 0x4c110820d0c9e)))) (q (q (q (w 0xbb4177855b049a 0xe641cd825504b6 0x1cb402287410716 0x1c541e88c499516) (w 0x30ea625c3b9187a 0x1d54019834d0836 0xe6c32787850622 0x1141cb83950732)) (q (w 0x1a8461e871506c6 0xe56625830b0136 0x1bec1768201148d 0x11462383950f7e) (w 0xe563b48a8b0e5a 0x156c2cc853d098d 0x1cb417682551892 0xe6432787851516))) (q (q (w 0x1b7a1cbc0450736 0x30f438a83970136 0x30941ca876d0ed2 0xe563b48c3d0e2a) (w 0x564126819b0fa1 0x27c17a825504b6 0xa8c37d86c1042e 0xaec15e87150542)) (q (w 0x1143a0838b0572 0xacc62080770f02 0x1c5449986c0872f 0x1efc37d82a10556) (w 0x1e043b48395072e 0x2a2c396804500ee 0x104423881e0872b 0x5540ae86a10ee2)))))) (q (q (q (q (q (w 0x1dc3c082ef028e 0xf6c019831c872f 0x1b7e1b1835f01d2 0x10543e8c31d07c1) (w 0xd7c13880a50dbe 0xe5c360847f06c6 0x51c1ca80770f02 0xd7e545872d05de)) (q (w 0x169c3c28c350089 0x2cbc206876d0eaa 0x1a840b1877103c2 0x11fc177814706be) (w 0x2a2c39683970d82 0xd7e1ca80770f02 0x1e140228c350ea9 0x1db41cd83990c9e))) (q (q (w 0x2941ee4397965e 0xae41cb87148733 0xe6e61885d2872f 0xe6a36fc3251795) (w 0x2a2c02285610a72 0x1e121cdc35f0566 0x1e041cd83970b4e 0xe54545872d00ee)) (q (w 0x310c396439786be 0x291e1af82b31516 0x694110861f134d 0x1dd429384d70a8a) (w 0xe2c2d387850576 0x11403b8781006e 0xde1af8a8b0e5a 0x231a1c5c4150d41)))) (q (q (q (w 0xdc1cd478582c6 0xe2c0f0403789e6 0xbd40a3815d02aa 0xa8436086fb042e) (w 0x11401b858f0546 0x2a2c39680770f02 0xe541cb8a470e2a 0x786150828e806f)) (q (w 0x57417a82170df6 0x11fc23886c10ee2 0xacc5238715006e 0x1dc3c0839506be) (w 0xde0228a8b0e5a 0xd7e03b8c190f01 0x83427a8503130d 0x2afc2a385430442))) (q (q (w 0x1d0427187550746 0x58c1af804506c6 0xe56150858e8717 0x85c279843d0df6) (w 0xe8c2a38543097e 0xe5e03b8781008a 0x15cc2ba812b12dd 0x2a5443d886d097a)) (q (w 0x1db43b48adb0926 0xe5c3aa8407160e 0x1dc40b1838b0ad2 0xd8c3a086a10b72) (w 0x1cb429380770f02 0x1145238715183a 0x1de01b877d06be 0xd8c57688210ea9))))) (q (q (q (q (w 0x19b43b6835f008a 0x9cc01b877d00ee 0x1dd401b877d06c6 0x1160d284d6806f) (w 0x1eca03bc311112d 0xd7e3dc8707137e 0x11fc234847b14ed 0x11f42358a4886c7)) (q (w 0x12f21c5c7910d9e 0x1ee21b5c4bb06d6 0xe5e3c786cd08fe 0x179a1cdc0ad1079) (w 0x9cc583466d8116 0x11a423d8bd08d43 0x1bee04d88a88d83 0x133c38ac30b07b5))) (q (q (w 0x1d0649f870a8e5b 0x44c08e843701f5 0x78e01b81e2886f 0xb2202cc03700b1) (w 0xdc4a042c9806e 0x1da601b87f08eab 0x8b2119c0370465 0xdc48a422d806e)) (q (w 0x4d601b81348edb 0x1a3a167c037059d 0xdc1b2468f806e 0x1dc601b87ec86cb) (w 0x21123bac03710a5 0xdc464477d806e 0x1fb601b8a668f03 0x1212118c0370461)))) (q (q (q (w 0xdc11d4485806e 0x4c601b81308477 0x7923f8c0371805 0xdc3f541e5806e) (w 0x211601b88c08fd7 0x301a429c0371809 0xdc11748a9806e 0x230601b8bf4845f)) (q (w 0xc7201bc0370f85 0xbba3e1c3d90a36 0x78c39048c796ae 0x245633b84a09193) (w 0x25060ce81970da5 0x13224b7c47b06c9 0x11ec4dd49bf9282 0x1e4c2d18790948f))) (q (q (w 0x168c2d687a694cf 0x2a2c45b87bc9517 0x2a2e0f78b10916f 0xcac574cae9155d) (w 0x78c3794b2f960e 0x2fd609580ca9797 0x2eda601c5a50f65 0x16c43da4c058f9e)) (q (w 0xff46004c078b4e 0x306615182909803 0x222a60acc150b05 0xd8c1c54c318616) (w 0x3d41b24c35878a 0x30f62d287ae9877 0xcfe1ee833f07c1 0xce2620c87f0f45))))))) (q (q (q (q (q (q (w 0x12045e84c43802a 0x12042c7446d88da 0x23d43aa4c478a36 0x312e0f186969893) (w 0x275a626c6910d2a 0x237417649d789d2 0xfdc59b8832989f 0x314e20e8c51817a)) (q (w 0x3a24cfc21d133d 0xbc02c4c5582f2 0x2dd60a88b7498af 0x22b262ac02f18a9) (w 0x1db44a74c598816 0x312614f8c4898b7 0x18ba464c8c90e0d 0x2f3a317c23f02f2))) (q (q (w 0x1fc3024c5d8436 0x31860bc805898bf 0x1b32631c02d00b1 0x14645e8446d88da) (w 0x2f441e4c658e0e 0x6140b9805898cf 0x25ec18688b282e7 0x31ae01f843698d3)) (q (w 0x2022636c17901c1 0x5443004c6f988a 0x263c622899f15de 0xa94367499f93fe) (w 0x1fc5ba4c718e12 0x31d60ce870098e7 0x31de19c886b004d 0x45a63cc2711119)))) (q (q (q (w 0x24c5ba4c7b806e 0x1c1c447872096eb 0x18a43dc82ab0546 0x12b45ed864a98fb) (w 0x11fc2e988570b1e 0x32060ae88c298ff 0x8741afc6c106bd 0x1e3a641c7b905ea)) (q (w 0x19ec1294c7d98fa 0xaf40b285e5190b 0x83c53e82ed05ea 0x2b44364c878322) (w 0xbb415982631913 0x165a645c20f0926 0x1b82646cbef08ce 0x124c3ff4c8f8c52))) (q (q (w 0x1b8c37086b31923 0x1d6464886bc9927 0x325631487629923 0x17ea64bc1510975) (w 0x12cc0ca8c999842 0x321c3784c9b82ca 0x326264ec70f0e26 0x279c2cd81650966)) (q (w 0xae455d89e10fb2 0x29ec53e8c9d0aee 0xa1c0e582ec9933 0x92c2bb82b90f9a) (w 0x72e64c86d50da6 0x3266385888f0e49 0xaac15181cb0dde 0x313e1078c4e8397))))) (q (q (q (q (w 0x1f64176819516e9 0x15dc15c8abb0f9a 0x145c2e94b758496 0x83c2aa4c9f8b1e) (w 0x276c07a88e08aab 0x12b42c785d30a2a 0x1456370840108fe 0xa24176819518e5)) (q (w 0xae455d87cd0fb2 0x1d0c38b824b0aee 0x268c37848e18ece 0x7464e4c738dfe) (w 0x223c10781910e22 0x3276470840118e6 0x23843704c999932 0x1e744d1872291c3))) (q (q (w 0x2aec25988f69943 0x10f464f4ca38572 0x1afc5ba86b6994b 0x2d8436886b30d76) (w 0x1b144d186b6994f 0x1ad405e8c4e9953 0xf145b084210d66 0x2fdc1294cab8ac2)) (q (w 0x32b631486ce97ef 0x267c2334caf96c2 0x267e220845109d2 0x1d12658c24d016d) (w 0x2ada659c3071766 0x21412a4cb58926 0x2aca042caeb016e 0x191c0424ab3857a)))) (q (q (q (w 0x124c65a886d0652 0x13a463784668c8f 0x1b12637c44108a2 0x191e5598b610c8e) (w 0x12ec1b5843f0cc1 0xbb40358616996f 0x2d2e1268b4a9973 0x179265dc97b17ed)) (q (w 0x269a65ec14902b2 0xbd41778cbf8436 0x2d2c65d8cc1997a 0x6543024cc38d8e) (w 0x15741e0825504a6 0x15ac2ba8460998b 0x183c32e851d17de 0x2baa663c0850c16))) (q (q (w 0x9545e483eb0c16 0x2f265a5855b0ab2 0x1792664c15b1771 0x2d2c65d8bc917de) (w 0x317e0078c5e9997 0x31ca666c44f122d 0x1bb2667cca1105e 0x57435a4c8f991e)) (q (w 0x334617682ef041e 0x334e3ce8bd30f21 0x32760e582ab1939 0x1b0a66ac3c707f1) (w 0x329c38b4cd7994e 0x329e66b897d0572 0x3d408e804106c9 0xb6402c8c7b006e)))))) (q (q (q (q (q (w 0x10613482a310ae 0xfe61fc83c718f5 0x10241958041193a 0xa52020c0dd01b2) (w 0x32ac3614c7b99aa 0x1bf264ec4090802 0x32740ae88c31956 0x1046538c7b0542)) (q (w 0x106204832b0802 0x2d8435981cb07f1 0xcac20080410dc2 0x99406e80d90812) (w 0x59430689a68083 0x22e443684bb15d6 0x37653282bd0926 0x2b320e5c5550df9))) (q (q (w 0x255437f43f9843a 0x12f410d89a494cb 0x14724d2c2f306d6 0x1674177852f02ca) (w 0x85417a4c7b9566 0x183432c8c7a993b 0x31ee55980850c1e 0x2baa0e5c2a30395)) (q (w 0x2b3c28e8a0d0c1e 0x5440b28a7d1957 0xe3c43683f9134a 0x124c1dc85730aea) (w 0x32cc53288491766 0x31ec1f54cd58396 0x124c66cc3b919af 0x1b7437086e30da6)))) (q (q (q (w 0x9a41598cd50dce 0x108419780c303c6 0x1c5a66dc0410ac2 0x1c4c494871919b2) (w 0x326a66cca250e3a 0x2aec3ec859b1732 0x1c642bb87cd13c2 0x326e3b587870f2e)) (q (w 0x33760a881651955 0x149c297886d134a 0x1c5c2ac85730aea 0x21242ce871d0e26) (w 0x32cc64d84931346 0xcbc06188dd19bf 0x1b8a670c5610842 0x3384671c6d51346))) (q (q (w 0x119a66dc04119b6 0xdac4d28209064a 0x45a233c38f05e6 0x15d423381471876) (w 0x21245d9859d0ae6 0xa8c6598a650926 0x14e428b8b47184a 0x294151858f0ba6)) (q (w 0xaac64f49a588fe 0x3262670c47f1877 0x10541e28561134a 0x124c63d83ee99cb) (w 0x1b6c37186d3064a 0x338467286e70dba 0x15840618cdb082a 0x2d843c34cdb8082))))) (q (q (q (q (w 0x31ec35a4ce78d8a 0x21b41c78b610d92 0x33a66738493196a 0x33a43618c810df9) (w 0x14bc66e846699d3 0x21242ce85730aea 0xc1c1dc849310f6 0xa846128cdd871e)) (q (w 0x32d4323849310da 0x191e6748ce7194e 0xbd4559821b1995 0x1b0c3b3874302ba) (w 0xcbc67384930c8e 0x1bfa675c5610842 0x332a676c6c51902 0x1bdc37c8cef9992))) (q (q (w 0x33c624986f50d6a 0x6dc12686bb0011 0x6443f288bb04b6 0xaf46768cf1041e) (w 0x32ec65f4cf199a2 0x5745a588bb05de 0x32fe3b587450d8a 0x1b24679c3250d79)) (q (w 0xfe4233815d19eb 0x16742b98575071e 0x124c65988491766 0xc9466283e887f3) (w 0x1b2435d86bd1967 0xfba67bc4930186 0x332c3068307016e 0x22ec508821b134e)))) (q (q (w 0x30c67b815d1696 0x32fc24983f9057a 0x33ac67bc3c5082a 0x33ae66d80410186) (w 0x1f041b5852d0c01 0x33244628ab305de 0x57424984150db6 0x1b6435986e31926)) (w 0x336c67586e70dba 0x418082 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,12482723869),(4,25389877308238927444983817),(13,40134322102277),(14,328789163828871173),(27,16980353181),(28,8117414157133615890445),(29,193141617416327579002919297028),(32,2832539043191498768981453624906793415007281217),(34,1324118770499043368),(38,1824000733125787664),(41,12953551035),(42,68727060668445),(43,309517049233599241754111025156),(44,11678236816),(52,62129654865929),(58,9187320814756944642161),(59,46734747705369),(66,152834129723415),(70,50583239335955),(85,10470203477),(87,382823562593116179),(106,119309360898197),(110,314466089824205014045609680920),(118,27203266046670269887692804),(123,986394433884217503),(135,71334777664917199509495963),(143,549474892626935839),(152,97318457319579),(154,12819243169),(156,117658147291287),(158,122610177753243),(162,67102393593621030745907350),(169,184663529318678545),(181,237708063957665923211175624720),(185,106114550341785),(211,53199119357137855168815168),(226,8117522257819062173737),(227,90067113599800497725014028),(229,626461739846698983465796771881),(230,563017027590397978),(234,486424496904159273),(236,68727060791373),(240,139100973129901),(241,12550774941),(242,102815948316796),(264,202684525636100104),(273,193137990749621265949394190352),(277,3136243746600315445269),(278,132503030833310),(279,106114751733918),(280,132503030800542),(281,132504104607902),(285,968380035106193552),(291,10805059646),(292,118761550749732),(295,67075914031123),(300,3959717908),(307,104465953972377),(342,572013783900799039),(356,106115691405456),(357,10293760624173689438274),(359,12953575568),(367,140200350539951),(380,83019436843078),(381,972894625889992740),(382,2498849),(383,463922444504809545),(384,4685936918815998386249),(396,11953868503918762827780),(399,71334740879533037481164940),(403,179226167279687),(404,179227241021511),(405,1638599),(406,1753287),(414,20771479616324771599664160810929102878),(415,990909029500379284),(418,999917328266346633),(424,8560262144282467025032),(430,14942340130748496445506),(431,626472621138378246415778185260),(433,139103053717532),(434,1786060),(437,53332622811168),(443,5435955659215982118030952747892740),(444,1121515067961442473),(445,136902150651962),(446,16711630906),(450,72846082666534654119772313),(451,136905372311721),(452,71334740861516989100040349),(453,1135028610454421532),(458,1139540462862295213),(459,9150580424255361155100),(460,990910679572783257),(461,106115422945303),(468,12396644407632368042000),(469,12396716465226405969936),(475,1080987069898653896),(481,14942268070955837972498),(483,139653010940059),(484,46734814511125),(489,17614238565688349308204211445759639568),(505,508960090515800137),(508,4340930878349964497696928437878825),(536,572010485097168925),(537,572010485097603098),(539,56826376431345803499569292),(563,10231749296970681247706307921892605183819195424800),(566,1139547059998621724),(577,103365905588333),(578,106114550341789),(579,7969961822620572319776),(580,123616244075262640916799518),(582,120960573808661),(590,2515256504055474295104290727034896),(591,14462814860124271362078),(592,12913288357382577635358),(597,1144037465621479582),(598,1144037465621446814),(616,7248314409),(622,562992838804316189),(630,102816686661782),(631,61030076661810),(643,563017031214702677),(650,190088477691846891286709405136919175246914203645804584),(654,1805986334616305680),(664,13503521126143666995246),(665,13503584177088541573166),(667,16108085422),(680,46734143701000),(682,846779538645295145),(690,563003285574426644),(747,213859440934916),(748,14352044320389790793794),(749,216058464190468),(750,68725651447828),(751,34156176177170196577271833),(752,220456510701572),(753,14794766178158820032578),(754,1783468336479453200),(755,224854557212676),(756,8006792235634129403924),(759,3252489),(760,3318025),(761,3350793),(764,1751943139087859728),(765,1765453937969971216),(766,14757800630218742456338),(767,69826572509222),(769,1842015131635269648),(770,25389877308238927444983812),(771,3252501),(772,3350805),(774,3252503),(776,102816686530710),(779,237708063293524588113074257936),(781,68010268698602296885641361),(783,3252519),(784,3285287),(786,3350823),(787,3219755),(788,69827377766485),(789,1373640770388738064),(791,8892235962171398496401),(792,1024107),(793,3350833),(796,3350847),(797,309517956961044677848062902276),(798,3099395317541934088196),(799,3252549),(802,218257487634452),(803,23204159828212631984353615075724591632697254027288),(805,9335169526511678734456),(806,1062952328209211549),(807,140203706269883),(808,2150173130585465956269840052797468),(809,14647120165776485146642),(810,15053020595190753755202),(812,119688342051735059693035565),(814,3219805),(815,3219821),(816,14499618272979467206722),(817,92369446019100),(819,1080956277935153192),(822,1842008533156143108),(826,2576168109073461092650098480005124),(829,218257487716356),(834,120409476784285),(835,1652863947285708816),(837,72845197015620544632070284),(838,58337681405925716353351833),(839,869297544030847129),(848,136903493492905),(864,1139547059999383672),(879,4169428084752130842692),(893,436895897461399574),(906,990910679572709445),(912,12483231802),(918,8117540287059636092964),(928,846779545826607148),(938,102815948316816),(948,123706736386201),(950,17114325136),(952,869297544299389085),(954,102815948415129),(956,139100973129885),(958,97318390276254),(960,106114751766686),(962,508960088569258009),(991,62126769553453),(992,436899197472735261),(993,76473302838226913200767149),(994,8707705472689861009553),(995,8389492795),(996,32039854985043497655091204),(997,262470492295739758674184388612),(998,483364),(999,218257487446020),(1000,990909029701714068),(1001,8560118009301034016913),(1002,828759099802067089),(1003,53330676531225),(1004,483348),(1005,409641),(1006,483369),(1007,108311895253074),(1008,409645),(1009,986392784616775837),(1010,3355811881),(1011,563003286043754525),(1012,272377941655830038213204099088),(1013,71333744629234673265148061),(1014,64986884103286065670234272),(1015,193140408490553001469529890820),(1016,117110539133085),(1017,68727664713757),(1018,1139540462392541341),(1019,35737349365785),(1020,855785086417838100),(1021,1507391),(1022,101161378701397),(1023,436900846606229533),(1024,1121523864859771033),(1025,1139534415213011092),(1026,118761551200325),(1027,14362804376),(1028,262470492037476332792386404368),(1029,1121515618522562712),(1030,4685981960860659884105),(1031,977391630326628438),(1032,8892235973168326844569),(1033,139096677417024),(1034,977391630326628436),(1035,72846340934460285912662152),(1036,2751668243),(1037,797230050293841964),(1038,436895897662758932),(1039,47834460618772),(1040,1121506820483260569),(1041,1085478023464296593),(1042,828758550314819720),(1043,11342651542),(1044,1139540462862180509),(1045,8389361723),(1046,8389607469),(1047,8523849773),(1048,1139529467276009625),(1049,136904768684201),(1050,1121523864859910313),(1051,8892375579808234807432),(1052,68009493773189175684808840),(1053,140200283406486),(1054,106115422945430),(1055,8892235968219987648648),(1056,12349259839),(1057,1139529467276009620),(1058,9187437925391700172957),(1059,103366643687583),(1060,572024229395619902),(1061,120409141239965),(1062,1941549),(1063,12617998511),(1064,69827377856604),(1065,132503701921949),(1066,572019282331623504),(1067,103366643671197),(1068,68010010358599277698326681),(1069,8389361715),(1070,572024230066839646),(1071,725165861937872960),(1072,1139527261474259028),(1073,69825297104947),(1074,571991241496346666),(1075,5704810516),(1076,5704851481),(1077,40136872591377),(1078,51682885672982),(1079,314474552452511761591590961198),(1080,7449960516),(1081,8523849836),(1082,9408911454712460968123),(1083,508966138030858257),(1084,477897147441575260404673323072),(1085,4685981958111478079550),(1086,9335065929424987324616),(1087,8389607537),(1088,23576414949485369178177552),(1089,38084041293694983142096912),(1090,121506639347867),(1091,106115490078874),(1092,5704548377),(1093,1139531116543770772),(1094,14429913241),(1095,3959791657),(1096,328785314464317460),(1097,119859250946199),(1098,8892253984817319059613),(1099,46734747664409),(1100,118210252054681),(1101,328785314934104084),(1102,118210252177561),(1103,596745435989643792530539192384),(1104,47834460659732),(1105,7583670313),(1106,436895897998303257),(1107,53332018798621),(1108,139104127500461),(1109,224854557270037),(1110,118761685827737),(1111,328789163828871193),(1112,4169292959168036372505),(1113,14610298737421724516418),(1114,508960090381426720),(1115,136897654390880),(1116,50583374045204),(1117,53330676416541),(1118,9334975842586549657757),(1119,277323052425806766474067689488),(1120,12550865040),(1121,35737148137504),(1122,60480052453449),(1123,14610258206123717173280),(1124,1116979027304202284),(1125,56630687899686),(1126,118210788769887),(1127,6174711828),(1128,50583239426068),(1129,7248453705),(1130,67626139820052),(1131,563003285440184340),(1132,68726725247012),(1133,46731391868936),(1134,1228863),(1135,436889300727308305),(1136,64079931385045329109483585),(1137,139102986403949),(1138,3221561352),(1139,76776087826066517561778368),(1140,68727664812061),(1141,68725986779165),(1142,6174711837),(1143,463918595744276548),(1144,17614096554156082120668578286475255838),(1145,83018967040070),(1146,66497856833785376866992273),(1147,69827377741886),(1148,53332421566534),(1149,67703387880463462759006212),(1150,118761685434463),(1151,8389361684),(1152,8523849820),(1153,17114341545),(1154,68725986590749),(1155,47834460635158),(1156,68725651447876),(1157,26391299301384),(1158,884781),(1159,8389361709),(1160,8389304349),(1161,62870636635070971071570060),(1162,15053110669932885622814),(1163,50583374045213),(1164,1941540),(1165,1220644),(1166,995415928669397190),(1167,68726725288021),(1168,828754700681265192),(1169,14832099453),(1170,50583374045252),(1171,1013431424675954716),(1172,9371954913421210411066),(1173,65289410679062857581273236),(1174,508966136890007597),(1175,7969714099905612644361),(1176,12550865071),(1177,5704736797),(1178,6788973838407111024727),(1179,193137990638882247014594314256),(1180,572010485097562141),(1181,314468810017979606455774724112),(1182,508966136889843753),(1183,17114300603),(1184,11544100901),(1185,50583239426073),(1186,92369177583640),(1187,68725986992187),(1188,69827377897564),(1189,68725986992153),(1190,1085478023464353961),(1191,12752068761),(1192,7181017129),(1193,1121519460839850048),(1194,35738289020969),(1195,5704663065),(1196,106115624067225),(1197,32038969397195177791209476),(1198,8187953211),(1199,4169401061504159588377),(1200,14429962393),(1201,8389304379),(1202,2693544428269966901268),(1203,314470926228473253214418092048),(1204,140203706007647),(1205,105565599039508),(1206,106115624018070),(1207,139103053758677),(1208,139104932053056),(1209,7121289991998519247008),(1210,50583239294995),(1211,5704736793),(1212,1139541012483276844),(1213,1787965338701570066),(1214,53330676531229),(1215,20937633061322780924492008588056928279),(1216,184668477859241989),(1217,436862909092601864),(1218,12953567401),(1219,314468810091802611547631894544),(1220,5704851492),(1221,572024230469492798),(1222,21103786612795120378638887582802755614),(1223,62126769553449),(1224,572019279445581865),(1225,572019281996005459),(1226,123314344747336099095494722),(1227,1613860),(1228,572019281995743291),(1229,572010484828979259),(1230,628948803854358431068067528902),(1231,1393947678391877331561289393754524133636816937),(1232,1008892082800304153),(1233,572010484829003835),(1234,190088477691846890788674847222772316419027531331018793),(1235,14610393306415957008400),(1236,3020234772),(1237,1787965338365886468),(1238,67076048461874),(1239,3355779092),(1240,46733203939353),(1241,131953878499348),(1242,884777),(1243,1941545),(1244,215425143324316050159313223684),(1245,119860459208768),(1246,1556503),(1247,11544100972),(1248,571989590349651988),(1249,38387564232374424342872112),(1250,53332421550100),(1251,7584178212),(1252,572024230469492830),(1253,8117522257817988202537),(1254,101163593580654),(1255,831929559901816484800003047440),(1256,598021),(1257,572019281995767867),(1258,572024229194113083),(1259,277332120513269112250800029745),(1260,14610330273065281896514),(1261,119860459012136),(1262,118781131146668675716104228),(1263,69826572148783),(1264,69825498406943),(1265,572024230469525598),(1266,8187830322),(1267,8523825231),(1268,69827175915551),(1269,3173137234747667398660),(1270,382851600072499204),(1271,84025030373112842538901522),(1272,307041169819196846699693965332),(1273,427877700808679444),(1274,3959758868),(1275,139096677548096),(1276,35738087710761),(1277,35738087587871),(1278,35738087579673),(1279,62126769381408),(1280,508960088569225241),(1281,5704802324),(1282,105784551419031454325391380),(1283,139101173842016),(1284,1328599827654942738),(1285,168797668211071234014984479319514989953044),(1286,46734747738132),(1287,508960090515742797),(1288,6510207008),(1289,508942496181854240),(1290,7583948848),(1291,140204712001632),(1292,139096677548128),(1293,136896714637376),(1294,436884901003075609),(1295,84023517447329088113098760),(1296,436900847009046560),(1297,328785315336847385),(1298,571992890763747369),(1299,67074370527258),(1300,508960090381066257),(1301,314460346467232061434548584452),(1302,335892),(1303,5704589337),(1304,2576059158259565047284467796951056),(1305,2576059158259565047289965623681040),(1306,283744370790965268),(1307,436883800551792660),(1308,32039854985043497655361540),(1309,139102986403881),(1310,864785694038827049),(1311,53330676416537),(1312,131956026736752),(1313,1139541012483776624),(1314,9335119974268373172288),(1315,9335047916675745185856),(1316,138553096503420),(1317,119860996178004),(1318,563009333223923732),(1319,572010483352559641),(1320,26391030734853),(1321,663550369827195340507324743684),(1322,104455752327176),(1323,119686534126683053747322905),(1324,62126769307665),(1325,62129588461638),(1326,425883413369146834369548369936),(1327,2150158272886700134573121592262672),(1328,8389533755),(1329,6174711875),(1330,7895981129966958395433),(1331,1121512863904530516),(1332,572024230469525566),(1333,53332488216599),(1334,35737349333009),(1335,35736879570961),(1336,14462751801481875750928),(1337,262470492295739762522676805650),(1338,13466600604851732316226),(1339,119860458913820),(1340,572025878461554747),(1341,5704589317),(1342,69823350825001),(1343,120960776314921),(1344,17114194070),(1345,46733807747091),(1346,68727664812117),(1347,69827377668125),(1348,4169459615997909868581),(1349,193138595729053410429142958084),(1350,68727664762965),(1351,8388976681),(1352,262470492037476332792050917394),(1353,2535581002109046274650048660119582),(1354,572024230268117079),(1355,8389533788),(1356,3911101602428973842436),(1357,3959660569),(1358,990910679573168328),(1359,279807395427845696596738195460),(1360,557097),(1361,5704851497),(1362,1135017065582338089),(1363,193138595101828086974625497104),(1364,46732599697413),(1365,3355607045),(1366,215510050996295),(1367,1121518367436087494),(1368,7969822186295729070101),(1369,69825498456095),(1370,118761551626388),(1371,51682885673030),(1372,436865108451442708),(1373,69823350923296),(1374,118211795796121),(1375,508960090515644448),(1376,436884902143983641),(1377,62129789337645),(1378,4685909895568966533142),(1379,69826371108955),(1380,1139531116745236628),(1381,101166412267569),(1382,2576145823432301850224070245204016),(1383,314473947325474125028840947728),(1384,7969822190145161461783),(1385,1787969188871553075),(1386,21103786600415719543054219866467057680),(1387,118761551593565),(1388,216058464460804),(1389,572019279445483552),(1390,463918595744276488),(1391,1613932),(1392,8523849841),(1393,29319956398876568391630864),(1394,25389988159842354766979090),(1395,120960776314901),(1396,9408960992110882373816),(1397,1252017190694215701),(1398,572019281995948105),(1399,8389533803),(1400,118761685844121),(1401,508963388110798895),(1402,69826572509254),(1403,69827377766429),(1404,1121514518205628585),(1405,8389533737),(1406,136903560339608),(1407,68727060734025),(1408,32039854985043497856417796),(1409,17614238560735380225243086713178538000),(1410,83015275585544),(1411,1121513418694000809),(1412,120960574455877),(1413,2576128490155799620174094575067152),(1414,3221561382),(1415,463897153052680200),(1416,23576488659885075778895876),(1417,37783433305403196078063641),(1418,218257487593497),(1419,118761551200349),(1420,2416156697),(1421,1121518367436087496),(1422,262472608284899501994368417808),(1423,6789090952341407989793),(1424,53330676416529),(1425,53330676359185),(1426,17614238560734473457059873699311919134),(1427,3914970574576625223016298763223127),(1428,119688268377364150849486914),(1429,8389353501),(1430,8389402715),(1431,9408960992110882259113),(1432,117107921231941),(1433,118781573940590636859768898),(1434,463922444504735766),(1435,136904835653801),(1436,8389484589),(1437,1121523864994226360),(1438,215507366379559),(1439,2435177405305369804804),(1440,999920078253449373),(1441,53332622319625),(1442,1139532214243139642),(1443,1139543210634739869),(1444,11216124826914795069456),(1445,237587),(1446,1788145110530433053),(1447,6912614447),(1448,1787965337896116228),(1449,828732158612742247),(1450,5704851476),(1451,14610258206123582955552),(1452,8389492787),(1453,828744803332079710),(1454,120960776314916),(1455,11953981098307493601284),(1456,6510256157),(1457,7969822189595405746312),(1458,7969754636151153696904),(1459,311984466277949303550399201289),(1460,11342651455),(1461,8389492772),(1462,1024045),(1463,562992838804275229),(1464,68725986533401),(1465,925741),(1466,314466089565910054171669127209),(1467,1121512868400726100),(1468,1121512862964678720),(1469,8389353557),(1470,136897654292544),(1471,572024229395415071),(1472,8389533732),(1473,1121512863769985088),(1474,136904298070080),(1475,136897520074816),(1476,864785694039261233),(1477,7822284272946888998961),(1478,1121490873671974956),(1479,1121512863770214484),(1480,1121528257067319408),(1481,1121519460839981152),(1482,17114292408),(1483,572025879736934462),(1484,572024229798092847),(1485,828732158814068839),(1486,12953542840),(1487,963874786211225752),(1488,17114267823),(1489,118761551200364),(1490,1121523864859771032),(1491,563003285104500765),(1492,9335038906727107461268),(1493,9334917296339873693733),(1494,69827377872990),(1495,1507487),(1496,122602056810576),(1497,572010484829044798),(1498,3911115110478741282834),(1499,14610384323408105685058),(1500,436900845800652817),(1501,436899746289295377),(1502,9372067508911399936200),(1503,14362804249),(1504,1941701),(1505,42208019498031710403140963465357033632),(1506,83418980773062377245679634),(1507,139652608131198),(1508,37177937332885157996371992),(1509,864793943328948268),(1510,119687235161515096099004446),(1511,119687235161515096971542558),(1512,136354073247864),(1513,572010484829167638),(1514,508963388110790697),(1515,12953542825),(1516,436889300727177233),(1517,999920078253678749),(1518,58337681405925716353327257),(1519,855786745148711066),(1520,1121528812662235320),(1521,68726725288013),(1522,8389402701),(1523,1007657),(1524,25994783020972103023345680),(1525,3959791636),(1526,12818325552),(1527,69827176415279),(1528,1787965339372724261),(1529,140200686092475),(1530,283744370790965256),(1531,218257487593501),(1532,7121298999746992775321),(1533,314460346467232049341128769565),(1534,9372026971016188461096),(1535,1116961984874414176),(1536,968391031631978653),(1537,1148557009844371568),(1538,37783433305403196077916164),(1539,140202833051760),(1540,7084121743585389912128),(1541,9372026963319069532224),(1542,1135009920971669617),(1543,16711663785),(1544,193140408490507962174721302532),(1545,572025878663061566),(1546,9298276037806986838136),(1547,131952670539813),(1548,1139515171880018074),(1549,136350717116453),(1550,16711688379),(1551,1116976278525354005),(1552,1769965236795908100),(1553,16711868569),(1554,12617998399),(1555,7896107278039685931111),(1556,123156845961312),(1557,4685909886771464249403),(1558,220702223016165384),(1559,2147688453),(1560,1139531116543377477),(1561,2150158271677774314969488809115678),(1562,121510330073116),(1563,139101174481083),(1564,16980123835),(1565,628950013665657792779689238685),(1566,140203906793574),(1567,571991241496346650),(1568,1080987064260837472),(1569,75321446023236),(1570,62128917061649),(1571,1139523418284466333),(1572,8117409660680814141588),(1573,779209057398898712),(1574,684579032150540312),(1575,82467734528041),(1576,1121515068900843673),(1577,1121520016703168665),(1578,65289410679056260041703569),(1579,905319193217540233),(1580,136903627686041),(1581,140199075192976),(1582,980477830443131674390406873105),(1583,25389877348773523517276181),(1584,783714856452989081),(1585,783719254499467401),(1586,9150670558376892497964),(1587,968380035307602073),(1588,17614096571487847391846150225606778898),(1589,465521676205209175934534582417),(1590,65287787225962336526409864),(1591,170159628709945963325352709194701951320094),(1592,9298028311789867204636),(1593,64684394312867042206162988),(1594,123156845821989),(1595,79791797634489647120973828),(1596,14429790361),(1597,2576121064631774397035053098139671),(1598,614082339527564586526974943273),(1599,345768926657632420371873826703587209879672),(1600,436884901003075613),(1601,5030565000986438692021568891330592),(1602,218257487593476),(1603,314466089307601593393108819972),(1604,83019436843093),(1605,455600321430852915840015507497),(1606,2576168110887181895000464695066690),(1607,9298113868638116913192),(1608,529898788861079650597635424321),(1609,529902416081390973136862191656),(1610,9298059802900586733640),(1611,436900847075991583),(1612,42207390644287308488311126364728598569),(1613,4340960597977850993932695071342633),(1614,35737148063761),(1615,628950013665657792779689361581),(1616,76170222679924543696150593),(1617,4686035998008203026491),(1618,628950013665657777386258014301),(1619,628937619888358240922796564545),(1620,64684394240809448168235036),(1621,172883881000479794574263644894565589245968),(1622,9297861644516982431772),(1623,1134992876527951957),(1624,1252028735968968727),(1625,2089320948200743663579875105800216),(1626,572010484829167686),(1627,973052910991620419142946406432),(1628,1947304460244021052208411274608664),(1629,1787965338701504530),(1630,14610172622886114959389),(1631,64683287305544142988779561),(1632,119688341966159518672166941),(1633,4543646026897168112553640526725161),(1634,26297236003457623461691416),(1635,172879062711259302843963736329430321258512),(1636,436900845800628241),(1637,21103401195013426063661323033929515024),(1638,53332153114653),(1639,76170222679949282909102145),(1640,6346382576228632084521),(1641,76170222797018134007783446),(1642,23112381108621666513092403552048879950097025409048),(1643,21103583761463496192629127645090914328),(1644,345764107516516054501080901669513209389080),(1646,172880558173891629044599021619355293253655),(1647,35561149218634555342233587629655662616),(1648,628950013665657788931398541469),(1649,64684394294852643696681000),(1650,1557204807059279220736275113925289990837733342863849693225),(1651,963886878959607894),(1652,4340960593747680671551804248760344),(1654,64683877731958890888175657),(1655,172879561192047559431192939634966128730136),(1656,35560905795065756241307303485800521752),(1657,7379400247656378327068),(1658,900805693220118556),(1659,4401812786710282592504779773583401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296181,get4 s2296181 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296181 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5c1558ca501b9 0x337c15c8c730e32 0x15842108cd9065e 0x11fc61d8c988c03) (w 0x30c30083c5082a 0x2a8c3b246018ac2 0x10042048c998f26 0x220a652c0410dde)) (q (w 0x6c40a881650346 0x223c4aa81911186 0x68c6084cdb841e 0x239458684cd001a) (w 0x8745098151032e 0x30c02d862f0f6e 0x2f32608c32f0f06 0xbbc049897b02a2))) (q (q (w 0x1c943ec87cd13f2 0x1c2c3a88c110eaa 0x2f1a5e6c78319b6 0x3d406c811d0902) (w 0x306412f8179007e 0x179206cc2ab0eaa 0xad4049897b18ba 0x1c943ec87cd056e)) (q (w 0x1e4c5e682b301b2 0x1d442b08ce10842 0x1bbc3d88cdb0e16 0x3660208ca50f06) (w 0x1d9424a812b1669 0x100420a85e50f3e 0xbbc3c9821b0412 0x2d845a58cbb05ea)))) (q (q (q (w 0x1ec406c86d102ba 0x1043a887830dde 0x36662786e48083 0x185c15c806b05d9) (w 0x92c55d89f9023e 0x36438044818aee 0x19430b40d983c6 0xaf4608c1b7179b)) (q (w 0x25540c888c314fa 0x36438d4c5d841e 0x1dbc06180fd0902 0x330206cc7a90dca) (w 0x32965a58cbb14fa 0x1b9406c8cc18d8e 0x1043d4876f0e8e 0xa8c6128cd48083))) (q (q (w 0x36466c8c7281b3 0x30c6728421065e 0x21b438b4c738ac2 0x337c15c87191252) (w 0x30c210832f03c6 0x26943004cd58ac2 0x335402080bd0ac2 0x10405e80ad18e6)) (q (w 0xa8c43685148c03 0x18043718ce30926 0x2ec05e80ad0ac2 0x1f7439245158082) (w 0x336c300c70b03c6 0x14543c186ef0f62 0xf1420a8cf08a2b 0x332a639c0c319d2))))) (q (q (q (q (w 0xc1c1c786c31566 0x339c24983ef10da 0xa84427805900b6 0x2b40618cf7194e) (w 0x2f428a8c730176 0x2cd436d4c738082 0x1b8c6498493082a 0x2f40568c730dce)) (q (w 0xfba639c5150082 0xc942f28cd5892a 0x82420a87651976 0x2d2c45d87930436) (w 0x1ec43cf86d116c2 0x31cc3a887830dde 0x10405e80ad0a2a 0x1c6c0f187008083))) (q (q (w 0x30c07e848118ba 0x3304240c6e50ede 0x14563b787470dca 0x1ca2020c0410f52) (w 0x1004204872f1546 0x18640b34c738dae 0x29ac575806d0c1a 0x59e45c84bb0972)) (q (w 0x22cc18b83cb1355 0x1cac0c88951099a 0x1ccc21f844b0e4e 0x22e62bb895c8c33) (w 0x1bcc0f1895d8e1a 0xee443681670c32 0x1cf424980fd0dae 0x2c0c19b41678e66)))) (q (q (q (w 0xf84424830b0256 0x237c296852f0ab2 0x23141f788f907d2 0x29423f8729064a) (w 0x124c0b3872f082a 0x1cac0618c730e62 0x1cf436b87350e4e 0x1ca2581c0410e66)) (q (w 0x1004204872f114e 0x2da453c6b90e66 0x2124095851d0c1e 0xfa429785590782) (w 0xc944628cc907de 0x333439784150e52 0x1ae445387310926 0x1cf439987351606))) (q (q (w 0x10606180410e56 0x10431484091549 0x24c6348252914f 0x156c2b6856f1212) (w 0x1d94542844d11fe 0x229c3a887830f7a 0x230a453c4090082 0x1bf2581cb39164a)) (q (w 0x11045818b2583c6 0x238453e8ab308a2 0x1e443b387431202 0x10420088a70f26) (w 0x31a60f18708914f 0x3284669849318f6 0x18a43d7879d0efe 0x2a42639c3c50186)))))) (q (q (q (q (q (w 0x1624049825306e6 0x156c2b6856f124a 0x1e7c542844d11fe 0x31cc3a887830f7a) (w 0x19843058084950b 0x11041f5852d1523 0x33145598a9508a2 0x1d0c2b589010926)) (q (w 0x1e2c3c887870ece 0x124c6628cd698e7 0x335e3ce874f0e12 0x1bdc659c4931965) (w 0x11042288b030dfe 0x124c1f44cd99202 0x337e18383090e8a 0x29f466f8cd919ad))) (q (q (w 0x746434cd79566 0x1d74381820f0322 0x1d8a00eccdf19ae 0x321e66f879d1966) (w 0x65c10d8b43036d 0x335e5d6852d1012 0x110466b87f11251 0x29f455984511946)) (q (w 0x3f40618c871202 0x267c5d64c8799be 0x124c439890114fa 0x321c3ae87970f5e) (w 0x31cc20a8cdf003a 0x7606180fd150a 0x1dac4cfc8c50ea5 0x105400e83930ee6)))) (q (q (q (w 0x2a1407e80c318e6 0x136a00ec041114e 0x8240d182ed03f6 0x1254042860f0a3a) (w 0xc941f483ed11be 0x1e4c66284150eca 0x1d443c187b10f3e 0x30c4538a85003a)) (q (w 0x21200ec04101fa 0x229e59484db8c1a 0x2a54192852d07de 0x105437186db0926) (w 0x15ac31486e10802 0x1b7436c86ed1566 0x30c00e86ef0dce 0x2bdc3c8401d8082))) (q (q (w 0x33bc3b14a858d86 0x1b22643c4930d9e 0x2404228844119ae 0x29f45598c8715ee) (w 0x267c3b94c878926 0x30c65f8c870726 0x2a1420a840119be 0x2bdc376499f995e)) (q (w 0x231a4cfc99f0d66 0x115445d8b4b1976 0x1bbc3de86d102ba 0x10400e899f0ea2) (w 0xbbc10d8616803b 0x12043d4499f85da 0x1e9c2b58b991986 0x1e843b787470dca))))) (q (q (q (q (w 0x76020801d0f52 0x12e44f4806d126d 0x1ca2240cbef0976 0x100420a87311966) (w 0x1cec57b86290e5e 0x1cf436b87330e6a 0x30c020801d0e4e 0x1060f186fe803b)) (q (w 0x1040f183010ded 0x32ce0f18702990f 0x1c1a592c4171649 0x102c05e81e3189e) (w 0x2f4466859a9987 0xae42bb84090656 0x233600e8cc30e42 0xa3c1598955190d))) (q (q (w 0x322c6594c878546 0x108413a8c870f2e 0x16dc3cc4c87878a 0x1e5a645c9a313a6) (w 0x321c1be8c8b1346 0x174a643c3c50842 0x1c1a317c7550c5e 0x18be20f862f0aaa)) (q (w 0x18bc645c9a30e41 0x321c20f880f18fa 0x18be466801d078a 0x203e3cd84170f0d) (w 0x31f61518c7f0841 0xa8c63e85551649 0x18bc4078c8b102a 0x1b2a2aac01d119a)))) (q (q (q (w 0x2d84366462f8b6e 0x2c965b086c4919b 0x124c3ff83010d91 0x31fe3ec872098fb) (w 0x107c6488c7d1649 0x1b0a466c8cd0816 0x320a592c6cd082e 0x322c2be87070542)) (q (w 0x1e3c200879b1902 0x2bb45c74c7d82ba 0x105c407878b0eae 0x20545928c7d0816) (w 0x15f400e8555119a 0x107c2db8bfc8aab 0x742aa86eb0816 0xe8c18888ee8aab))) (q (q (w 0x1e4c2db87b7119b 0x107c20b879f0eca 0x15543dd87b10816 0x18a43dc4555803a) (w 0x2c96314879c91df 0x1eba5c7c40b0602 0x2e3c64a4bfd8c52 0x23be477841f17fa)) (q (w 0x11442208b211011 0x83c4aa8901057a 0x1d343bd81e30e0e 0x1bac462852f0a5a) (w 0x2c863d684010f36 0xfa45c7c55d04a5 0x322a63ec4930322 0x1e6c57b86cd1642))))))) (q (q (q (q (q (q (w 0x1e3c3dc87610802 0x78c6454b21902a 0x2bdc3618c7d0dfa 0x1e2c3c88757064a) (w 0x102c20b880f0dc2 0x203e47788151642 0x32622b2c09f0ac9 0x1eec377841f082e)) (q (w 0x155600e8555101e 0x1d6c20b8aa30f11 0x1c82407c6e5083e 0x203c3d248158fba) (w 0x1cba2aac01d0aaa 0x105c39887290602 0x1ccc39a840b083e 0x742aa87390e7a))) (q (q (w 0x10602086c4803b 0x27522aac4b305dd 0x23be38e880f8aee 0x27561e28c790841) (w 0x135a590cb610d91 0x275400e4c7d8b26 0x3206413801c93ab 0x1384641c2310381)) (q (w 0x2c2a648c033190f 0x283c2ce85730aea 0x32443cc85271392 0x16c66f886d0ed6) (w 0x24c44078718992b 0x9c464a805910da 0x9c456589c2901f 0x32443cc87fb0a4e)))) (q (q (q (w 0x203c249803304e2 0x270e5e98796901f 0x2ec20480ad101e 0x275600e89d51902) (w 0x318264ac84f00b1 0x5e406f4c6182da 0x184402c4c99805a 0x2eca66cc4ed1987)) (q (w 0xb46614ce5864a 0x37a661c27109da 0x21041388cc3048e 0x14b432a4cc384e2) (w 0x2b3c30184310b2e 0x33a61b58a110d8a 0x9c40528c9919b1 0x33ae42082ee99b3))) (q (q (w 0x21744044cef82ba 0x217615d806f159e 0x174c2a9854f0385 0x154e23f82a30b1e) (w 0x15642bb83eb0e31 0x1c4459a871899e3 0x23bc678859b0572 0x124c3a28c2a99e3)) (q (w 0x33de67889290722 0x2acc17782bb19d1 0x1d64362815d1992 0x12f41b58c3299d3) (w 0x57415e852d05ea 0x33d42cd85971732 0xfbc2ac83bf071e 0x30ce66f8ce907d6))))) (q (q (q (q (w 0x269c12a809d0f9d 0xfac1778cc90aba 0x1e5c364815d1696 0x30cc3a487730eba) (w 0x1b1456588ba9867 0x33dc2a98c330926 0x321c3c645538842 0x124c1f585591392)) (q (w 0x154c20a87870f16 0x2b405e80bb01ae 0x275400e82711902 0x275616d80588aa7) (w 0x11044f3852d0595 0x15ac5d6808506ea 0x328455988731202 0xb2e67888ef19be))) (q (q (w 0x14b41928b290ec5 0x157454a89e707d2 0x330c04482550ab6 0x2acc67480850c1a) (w 0x1b22661c0c319be 0x30cc66187af15ee 0xb2e06182cb19b2 0x14b440481651771)) (q (w 0x2e6455984510882 0x1d642b58901175a 0x2f125dcc76b0f3a 0x2ca412982550c0e) (w 0xc942cb87630a5a 0x15742ac83c1071e 0x337c5dc83eb07de 0x2acc5f78c6e9773)))) (q (q (q (w 0x15ac4808bad10e6 0x337c5dc87730f5e 0xbba5dccc3301fa 0x154c2e74bc596d2) (w 0x173e2968a948aa7 0x162637c49307dd 0x29c425e4cc382da 0x29ac090844b196e)) (q (w 0x320a538c5731956 0x1c3439b84e10c22 0xcc138899b10f6 0x15645ad499b9082) (w 0x21b43984b5b87d2 0x105459a8728996f 0x2f43988cb70e5e 0x154c39a8c81015a))) (q (q (w 0x124c4468730966b 0x741388553166a 0x1d8c672879c8aa7 0x317c3ec4b3591ee) (w 0xae412587cd0512 0x3f466c871b0aee 0x317e1e287470186 0x156c5cc8b3f09b1)) (q (w 0x2d2c12d8253013a 0x326664c8cc2996f 0x1643df88230f45 0x1dd415982db0e02) (w 0x208e13884ed04be 0x1e8c661c2310371 0x1d6c19284d50a4e 0x81430b4ce58f2a)))))) (q (q (q (q (q (w 0x1fec17782ed00d6 0x9c406187750e02 0x33a607e87330ede 0xae455d8b991971) (w 0x3f4674871b0aee 0x32e6399876f0186 0x3bc17a80610205 0x1f3c47d8613197a)) (q (w 0x17a42ad80131732 0x2d2c3ec825504b6 0x126c65c86c7013e 0x10543c4886d0932) (w 0x2ec06b879519ca 0x9c441380ad017a 0x1d1c3b787a1003a 0x1e622a9c5530e66))) (q (q (w 0x8c402c8237184e 0x158c13081c103fa 0x2ec20f840b04e2 0x2b45e945e981ae) (w 0x1e3426f8c82984f 0x17a4613875715da 0x105c20f801d04e2 0x320406b80bb0aa6)) (q (w 0x17a44e1878a8bd3 0x2b42a984170816 0x2bb43d145e99902 0x24ec4e44c2789be) (w 0x32e605689069903 0x1d6c19284170f12 0x9942058795083e 0x9c42a985e90f42)))) (q (q (q (w 0x51c675440b803a 0xb9a2a9c27101be 0x9c43ba81b90452 0x1edc100883e8bd3) (w 0x17a438587bf05da 0x2ec13882610566 0x17a639e80330aa6 0x1eda672c77d0371)) (q (w 0x17a2675c4e116e6 0x9c41e2842101aa 0x356205801d18f2 0x10861e0807d07d9) (w 0x1f343ec80130c0a 0x336400a87250672 0x1d4406180fd0aa6 0x1b422f4c3250f26))) (q (q (w 0x9c42f48cd999de 0x6fc11884e48bd3 0x9c405d80d70372 0x336206bc793082a) (w 0x1d9406b85e9014a 0x9c406a8793082a 0x7463c879f0f62 0x356205873d0f52)) (q (w 0x209a06bc6810a65 0xc9420b87931972 0x1e7c06a841f0eca 0x7420587b118f2) (w 0x35655d8720803b 0x9a4205c2b305dd 0x7405e80e1028e 0x33641a388ac99b3))))) (q (q (q (q (w 0x22b266cc01d15e2 0x145c2ab4cef8646 0x255457a86f10e3e 0x18a43e686d50e46) (w 0xacc0fe81ff05b2 0xfdc62b834304d2 0x79a678c0bd003a 0xe7425e4cf98a2e)) (q (w 0x12ac1b0832106aa 0x51c0b683f50916 0x2bc405e83c501c2 0x2bd460b4321803a) (w 0x45408b81db0aae 0x25041e384ab086a 0x9a40fe81ff068a 0xfdc62b8cf10686))) (q (q (w 0x2bc419080db017a 0xb6c13440db803a 0x9a40a183f483b7 0x2f466c8cef01b6) (w 0xa840ee40db803a 0x1acc65388c30d6a 0xf143148b610d9e 0x51c0c6807900e6)) (q (w 0xfdc195834701c2 0x22b20a1c01d017a 0xf1465341fd803a 0x38409b83f483ff) (w 0x50c0fe832b068e 0x33c20a1c0bd003a 0xfdc19583230cc6 0x7f65b080bd003a)))) (q (q (q (w 0x1cc35a82a119f1 0x51c0c688c300f2 0x2bd436581fd01c2 0x2d840ff86cf0d66) (w 0x741fb83230c52 0x7fc0ed8143017a 0x2882039c0bd01b6 0x23745324079891e)) (q (w 0x50e551875881b7 0x2aec37f81e30e31 0x1c620edc1471186 0x3620fecc9b0572) (w 0x7f4061832f03c6 0x1b8c592814319ce 0x269a039c3c500e6 0x36615e821b09b6))) (q (q (w 0x124c43688dd19b9 0xbca0a1c0c3196a 0x51c53884bd00de 0x21ec2ce80e10a5e) (w 0x213c1598c571092 0x1b54155826910ae 0x50c36d86d30dda 0xee400e80c318f6)) (q (w 0x124c43683e319be 0xc941c786291346 0x20220a1c073196a 0x23945a18cab0b9e) (w 0x37406c844b087e 0xee466e82bd0576 0x124c43683e319be 0x1aca06cccb5071e)))))))) (q (q (q (q (q (q (q (w 0x32d43ff83250c8e 0x124c1f183c5195e 0x37603980c30286 0xee406e80ad07d5) (w 0x31b2039c0730926 0xb6c16c805918ae 0x50e47e859a81bb 0x17920ffc15d0815)) (q (w 0x7fc13443218436 0x1ca4180873083ff 0xc0600e80dd15e2 0xf3c39885590285) (w 0x1ae404f844f199a 0x9a400e82b30602 0x144c4da430180e6 0x112c21f85d90cf2))) (q (q (w 0x27242cb84810a5a 0x15f407e87270e56 0x18a439d434591fa 0x59c1a28730868f) (w 0x59e36b801d0186 0xd1c0b38b610d71 0xc043868577111e 0x1cc20b3c0730dae)) (q (w 0x59c05680bd17a6 0x250412b407380e6 0x78c0a181678ab6 0x1c22180c2690566) (w 0x36a1a2c1e31352 0x22400e830103c6 0x30c06c807301a6 0x233a055c0730156)))) (q (q (q (w 0x59c159859b0aaa 0x2d8435981e304d2 0x1cc06980890156 0x50c2ad89ae8157) (w 0x1b5406c81fd11ba 0x2ac04483c50fb2 0x1cc069801d0186 0x64430c88d08157)) (q (w 0x36e04481e30de6 0x50e227819711a1 0x1b5c04480db0d72 0x59c4fa870c82cf) (w 0x1cc04480ab0dae 0x20c40f181ca80e7 0x37413440ab803a 0x23f466b40dd95e2))) (q (q (w 0x24042c183750882 0x1c2437c86f50ad6 0x24ba0b3cab314fa 0x313c0b34301828e) (w 0xdd42208cd682cf 0x15ac48085830926 0x29f438486f90dfe 0x6da1a3ccdf1566)) (q (w 0x83c0c888c30602 0xc040b383468603 0x1cc055801d03c6 0x5744a08bfa8157) (w 0x59e35a86f90dea 0xcac62b824701c1 0x9a415982db07ee 0x59e0b382a1109e))))) (q (q (q (q (w 0xaf4665821b05e9 0x1be437a849302ba 0xd5667686b519a2 0x15d4233814701c1) (w 0x2ecc2ce8c570ae6 0xb6c1fc884910f6 0x9a41fcc4930566 0x213c00e8cbf19be)) (q (w 0x30c0b383550542 0x59e055801d0602 0x23dc177815d0d9d 0xfd424588dd08cf) (w 0x6545a88cba89b7 0x1dfc3a78bfb134e 0xbbc17a821b15ee 0x124c66b455582ba))) (q (q (w 0xdd422084db0d8a 0x1b3c2b585831202 0x2acc2aa86bb0d7e 0x74055816714fa) (w 0x96c12680088157 0x83c0c887e5036e 0x243f883468013 0x30c66f816798e6)) (q (w 0x22ca1a3c77901fa 0x32ec0ae84db86d6 0xf0454a852d198a 0xfac1c78559077e) (w 0x32fc66f849307de 0x33141f545cf815a 0x9741a385ce8c33 0x1cc06180ab017a)))) (q (q (q (w 0x78c00486fc8157 0x30c07e80a50e86 0x13641838a3084bb 0x279c45d821b0356) (w 0x96c12a855b049a 0x198a0d5c15d05de 0x974044825b03fe 0x1cc05580d3068f)) (q (w 0x78c41786d28157 0x191e03784bc8b9f 0x14b4404816505ea 0x11045cc8bad1566) (w 0x15ac249890108a2 0x210c2e786ec8fe3 0x1cc05586e1003a 0xc6c21a89da8b9f))) (q (q (w 0xcac19f83f507be 0x1f0442e433f87ee 0x2acc17784bd06d6 0x21760ae849305ea) (w 0x217437180bd067d 0x1b7400e85cf0d66 0x1cc05586e10db2 0x2940ff86b2867f)) (q (w 0x2ac370833f01a6 0x4dc07040ab80e6 0xf7c21a83410956 0xfdc19583f507ba) (w 0x1c3c42e871881a7 0x32a40ae8abb0e26 0x238441880d3026f 0x7fe0558073003a)))))) (q (q (q (q (q (w 0x4de4708831026d 0x1cc00e81ff017a 0x1fc438c41ff8156 0x24044f38ca30e1e) (w 0x34a19fcca10ad6 0x238419f80d3817a 0x1cc0ff833f803a 0x1435b41ff8156)) (q (w 0x238405287d90683 0x1cc05581ff0112 0x7fe1858aa08157 0xdcc31e443587b6) (w 0xa8c23f8a3a8b9f 0x22cc2298a6a91bb 0x15cc2ba8bc907d6 0x136a47ec4930ab2))) (q (q (w 0xb0c296814b0862 0x23f45f78849152a 0x124c5a58cbb0c6a 0x237646e84db8d72) (w 0x7406180d30e62 0x1cc39787270e56 0x23f614080ab0dae 0x12f41f783250755)) (q (w 0xb0c02389e90256 0x17642f186570c6e 0x120429684510882 0x304c54a8bef1392) (w 0x30c06987310926 0xa04393872b003a 0x1cec57b873b0ad6 0x1cc39788fd0587)))) (q (q (q (w 0x11fc41440738156 0x195e3ee870c8903 0x1ce05586d700e6 0x1cc414c0891459) (w 0x242a039c0ab0dae 0x79437f80ab841e 0x339c0ed80e9002a 0x22342be80c301b2)) (q (w 0x3942768c5683b7 0x21b419280ad0db6 0xa8c42b8493196a 0x22340ed86b30dc6) (w 0x72a0edc01d00e6 0x76c37086c303ca 0x1d0c42e41cb8afa 0x3f45b08ce70ece))) (q (q (w 0x1cc44681cb03b7 0x338c06c81fc8397 0x7f647080c3111a 0x1bb20e5c0730396) (w 0x23f63148b2501b2 0x76c47e8c730dc1 0x1cc0e580c3111a 0x78c4d486fe8397)) (q (w 0x22406180d9197e 0x23f60f186d281b3 0x1b8c249886d18f6 0x30c06c86dd1926) (w 0x366039888d0396 0x1b840ed825d0d85 0x1cc44681cb01b2 0x72e04487d881b3))))) (q (q (q (q (w 0x36606c807303f9 0x2b444683f904bd 0xd541f582a1109e 0x337c0618009198a) (w 0x264468cbf0926 0x240ae8a1110b9 0x26944468cbf19be 0x7444680d9078a)) (q (w 0x2174359400980e6 0x1b6442186e303b7 0x223406c80090dba 0x59a004c01d00e6) (w 0x337c07e83c50186 0x7f6056861882cf 0x1fc20b3c88d02cd 0x32fc2aa86cf0d7e))) (q (q (w 0x22340b3825d99be 0x1e7457b86c482cf 0x1b6436e87f086ab 0x59c37183f98dda) (w 0x1cc44680d90012 0x59e61282ee8013 0x5744d486ff0542 0x24be37186c50c33)) (q (w 0x124c06181fd068d 0x24bc1e28cdf0356 0x3640528073111a 0x76a0fec0090112) (w 0x24bc0fe86dd0db2 0x2940448073111a 0xfe20edc0d90012 0x76c446835504ba)))) (q (q (q (w 0x36400480a500e6 0x7406981368013 0xcfc00480d9078a 0x4de00480d9078a) (w 0x223465481ab19c5 0x1cc09b8089014a 0x1cc2004c00901b2 0x237206cc88d0ffa)) (q (w 0xa04393872b0186 0x1cc424980d90e5e 0x2436b8073111a 0x124c06c872f0586) (w 0x24039888d0e62 0x36600486d70cae 0x223209bc45511fd 0x333435c407380e6))) (q (q (w 0x29426d40db81b6 0x1cac06180db0e5e 0x1cc44b582810e4e 0x1b5c06c808900e6) (w 0x2d2c65d40098012 0x3660f1871a80e7 0x2600485150e65 0x36e3cb80bd01b9)) (q (w 0x36a06ec88d0f2d 0x243648009003a 0x32cc00e830081b7 0x26943c589c3015a) (w 0xfaa0d5c3e30012 0x2acc66284e9114e 0x1ebc2b58873175a 0x337c249877317fa))))))) (q (q (q (q (q (q (w 0x16c3aa41db87c6 0x30c0d581da83fb 0x2436480db0012 0x1d243b98ca481b7) (w 0x1d9c3a18ca48357 0x240d580da83b7 0x97658186fc81b7 0x1d243b98b750e39)) (q (w 0x238406d80090587 0x1afc615430181b6 0xc0219fc6b70d76 0x2dd2180c01d1062) (w 0x18a4391877f0e9e 0x1ebc53c871c868f 0xc0405e83f50916 0xfe606d8009003a))) (q (q (w 0xfaa161c2c311c1 0x1c646628b23198e 0x279c651870f1252 0xd1c2b5890108a2) (w 0xfe41808ca11566 0xc0606d80c3067e 0x1c4c38780730bc9 0x2acc53e82b90436)) (q (w 0xc040ae897d05ea 0x36e00486e701b6 0x9a415989550e05 0x15f400481e50603) (w 0x1e2c0048b21017a 0xfe600482c30012 0x2940d5c1ab0d91 0x36c00483f909b7)))) (q (q (q (w 0x78c056830087f3 0x1e2a180c78b1386 0xfe400483011642 0xc0606d800909b6) (w 0x1c3c0528ca51951 0x243ec82c30e26 0xc041fc80db0112 0xc065fe878a8587)) (q (w 0xd1604486290689 0x2acc1ba844104b9 0x21cc48081e314fa 0xd143a187670f22) (w 0x97465686c284bb 0x238212ec4db0aaa 0x15541a3833f014a 0x36c00482c304ba))) (q (q (w 0xfaa06dc0090dce 0x11a4523425d8256 0x2406d87348587 0x1c12004c0090f42) (w 0x25540f186ff126a 0xa8c14782b30b6e 0x268c3cc40db84ea 0xd161be833f9322)) (q (w 0x1b143c3809f0c31 0x1ffc49a86ca868f 0x76c36143f98926 0x16dc1a383f909b7) (w 0x9d42db834501b6 0xa3c1598acc81b7 0xdf43ff86c90546 0x1e5c4d1821d0926))))) (q (q (q (q (w 0x1d243b9878b0f56 0x242db8c2301b6 0x308c49a86e281b7 0x9d42db86e90dce) (w 0x2a9206dc00901b6 0x78c26d43478c52 0xd1c3c88a8f0dfa 0x1e1c2498b3487f3)) (q (w 0xdf415c83470f16 0x2406d8c2307f2 0x15a400480db11ce 0x323c00e800904ea) (w 0x139c40040db81b6 0x263a1a3c5b704ea 0xfe6150828f0566 0x16dc3cc8b730dfe))) (q (q (w 0x215c62a8c9489b7 0x6aa28ac0a50546 0xbba0d5c275126a 0x18660ae85558ff6) (w 0x145413a81ab0d96 0x9d41a385b709b6 0x36c61185b7068a 0x1ba20d5c01d0012)) (q (w 0x16dc61186e3126a 0x6ac373800904ea 0x2bdc54780408357 0x1061958abd0f3a) (w 0x1fec4aa8c130e11 0x24021a2c84504ea 0x65c36782498492 0x9d402083450c32)))) (q (q (q (w 0x1043ee837c8083 0x1acc21e83988083 0x1043768af71202 0x36c0d585d117c2) (w 0x1060048275003a 0x1cd444689350e61 0x2413a857d170e 0x22b439840db8082)) (q (w 0x163a0d5c32b1816 0xd1615082c38586 0x36c39d86290e5d 0x2a3c37943478082) (w 0x2bdc35c44db8e76 0x195e39d88530a2b 0x1ffe0528b171055 0x1ae217cc2f916b5))) (q (q (w 0x195c38687ff11d6 0x1cec1a385d109b6 0x7402086d701b6 0x1c6c1fc87008083) (w 0x15f45c9899116e6 0x10437287330012 0x214c3e6871a8013 0x2a3c3808cc1032e)) (q (w 0x1ccc3a3876f0ba2 0x10437280090f4e 0x1d1461587188013 0x2b440740418ed6) (w 0x1b140ae8bc481b7 0x2ecc4be8cf4868f 0x30cc05682630566 0x13321fcc2710926)))))) (q (q (q (q (q (w 0x195e18884db833a 0x1ffe3ac87870dfe 0xacc3ff84931589 0x39c05681e304c2) (w 0x215c02c802d02f2 0x1ffe13889310546 0x1c44407c32505f1 0x10424989a311de)) (q (w 0x22b441882710ffe 0x1ffe004801d0656 0x22b43ff83f9068d 0xfe6004801d0656) (w 0x1640bc80db01cd 0x10449882a310ae 0x9c401987970f0e 0x1e345b986fc8083))) (q (q (w 0x78c05684e110da 0x1640bc80e706a2 0xcc49882a310ae 0x1ff438b40db84e2) (w 0x10424989a301b6 0x31e4418832d04e2 0x10600483f9003a 0x321a06dcc790011)) (q (w 0x24d413286cb0176 0x124c17c838f10ba 0xcc1388cdf068e 0xd1c30c86c8868f) (w 0xfe402080db04e2 0x266c39440418012 0xd1e1388493101e 0x15641a8c9c90e6d)))) (q (q (q (w 0x2b405d83eb1922 0x124c4078729104e 0x1cd463c873104e2 0x2a12020c0410012) (w 0x2c943c343f9995e 0xfbc1c787f08c33 0x337c41380ad19a6 0xc0630c84930602)) (q (w 0x1644988ce5199d 0x29413880e902f2 0x33da30cc8270176 0xb401980591262) (w 0x209c05680bb0c32 0x24138801d0602 0x119a180c04101b6 0x22fa30cc2711082))) (q (q (w 0x12f41b5805b0a7e 0x3a40a3818d05ea 0xe3c12a8a950112 0xfbc197855d0ab2) (w 0x2b405d8c3307d6 0xaec15e82710c32 0x6361aa849308ce 0xcc16580ad1771)) (q (w 0x30c1aa8493031a 0x36c18083f9195e 0x36e0208009003a 0x2ec3948c9106a1) (w 0x1cc42498347101e 0x15ac004827118f2 0x10406d873b0e6a 0x1f64411871a8083))))) (q (q (q (q (w 0xcc0c6c0e50112 0x203c436875b015a 0xb6438d42cb84e2 0x5b43ec825f00b2) (w 0x394073808902f2 0x542a840e584e2 0xc941f680ad01ca 0x1043c483b90eb6)) (q (w 0x1c6a180c01d0012 0x3a467481471576 0xd1e399803304e2 0x22412d8ce518e9) (w 0x39405d8271068e 0x126c18080e58066 0x1e8439987890596 0x2463c80410f2a))) (q (q (w 0xc0600e8831003a 0x91e420824701cd 0x165412a8ab105dd 0x2b41f684d50aba) (w 0x91e4078325048e 0x4c26a852d0f91 0x5419c833b06d2 0x203c65b8499048e)) (q (w 0x6321a3cb4b064a 0xfaa0c6c03304e2 0x32442e943519326 0xd1c3ad818d0176) (w 0x6a400e8c790f2a 0x1d1c3b7800904e2 0xc0436387a10e66 0x1b428e43018082)))) (q (q (q (w 0xcec420860f05de 0x241c00a80ad010a 0x126c0618325048e 0xd54072875a86ab) (w 0x31e43ca82cb0936 0x9c400e84590d8e 0x2e64480876f0012 0x3962b587a10e66)) (q (w 0x91e1928c43048d 0x91c3ad8c911881 0x1e541ed80bb0616 0x9c463c80a518be) (w 0x240421e856b0f42 0xd1c55e8794848f 0x1d1c3b7875b0656 0x14043d142cb8f42))) (q (q (w 0xb2c0c680bb1922 0x3943c482470d8e 0x9c40d4801d10e6 0xc043d387330012) (w 0x2cdc2b440418082 0x209c05d8c8281cb 0x91e26f8836831b 0x9c43d08c270ad1)) (q (w 0x1d6a165cc510f2a 0x36c13882cb06f2 0x36e00e80090082 0x1bca165c3250aa1) (w 0x1ca44c4819d048e 0xde439782710356 0x137c0d5430184e2 0x6ae1388801160e))))))))) (q (q (q (q (q (q (q (q (w 0x1ca445682cb0e61 0xc0400a80330656 0x36c39a81ab0e5e 0x26004801d0082) (w 0x27ea020c1e30e49 0x176c2fd80db82a2 0x2c8c4fc81950126 0x78c39287cd0fb2)) (q (w 0x1c2c5b086d10ea2 0x1ea43c187b119b6 0x656004873d0dde 0xbd20d5c9f9154d) (w 0x1c2c67581c10402 0x1641928765104a 0x2b40a3817907da 0x9c42a980e916c6))) (q (q (w 0xc060ce825a8383 0x1f6439287750e16 0xee43d881c10112 0x2d843688c790f3e) (w 0x740ca873d0f52 0x7a428e41c18012 0x2bac071860f1932 0x12c41d283cf0112)) (q (w 0x241c19d8495015a 0xcc3b2832507d2 0x1e7c1dc81c1002a 0x7406187b118f2) (w 0x1b440ca82710f06 0x65600487a916c2 0x1c940f189a90e15 0x78c38541c18fb2)))) (q (q (q (w 0x240ca8792868f 0xd5610e88e4832b 0x5e428e81e900b1 0x214070860f02da) (w 0xfa41f68495015a 0x30c07e80a5198a 0x6541e28751003a 0x21600487a90f06)) (q (w 0x1254070c12b07dd 0xbbc03982090bca 0x214368815d05ea 0x2af43cf832511be) (w 0x1e0c3a887650656 0x1cf43d487b1032a 0x29406940858012 0xadc14b872481a7))) (q (q (w 0x86c10482b30bca 0x57417a82ef00e6 0xfd41e380d30da2 0x1ea43c18751017a) (w 0x93457240d38dde 0x133414bc25304b6 0x30c07e819706f3 0x240ca83c50ea2)) (q (w 0x114c24a89ce878f 0x8245ab865b0bca 0xbbc4ff80731646 0xf1c368815d05ea) (w 0x1d44042832f07f3 0x2439e87a90f06 0xfb403e8ae4810b 0x1ef421e8cc511fe))))) (q (q (q (q (w 0x3f40528ce107b6 0xf143a8801d0186 0x1e0c66d870b032a 0xc2c00487a90e7a) (w 0x179425880e088cf 0xbbc039820916ae 0x119c368815d05ea 0xc9446f83390676)) (q (w 0x1cf43d487830ea2 0x21400a83f90012 0x743d880d30f3e 0x1bbc0ca87830ea2) (w 0x216004873d0f52 0x2744069c24d0c09 0xf1c37740e184b6 0x5744ff43c78012))) (q (q (w 0x16dc26e87bc87f3 0x1e0c3a883f90f6e 0x2439e86d10f52 0x2404286ef078e) (w 0xf1e59985fa810b 0x954129800f0c09 0x2b41f6855d0782 0x1d4406183250bd2)) (q (w 0x154656582f488cf 0x1d9401980e9028e 0x1ec463c879f08ce 0x3f43d48271078a) (w 0x740ca8085014a 0x2d5a233c0090e7a 0x95421e809d0f9e 0x2b41f6855d07ba)))) (q (q (q (w 0x22ec1e287510bd2 0x57417783251696 0x1574479825e8aa7 0x154c138808904aa) (w 0x1e7c19282ef0566 0x5743b2832b157a 0xcc2a845538f62 0x1ea40ae82710aa6)) (q (w 0x65404284670da2 0x26004873d003a 0x191a00ec3110ded 0x1b430b408580d6) (w 0x119e0a88488832b 0x144a244c46912dd 0xf2c266455194ea 0x17a657087ae8aa7))) (q (q (w 0x25d209dc13b01f1 0x2b3c2cc46198126 0xdb42a8464792ce 0xa3c09d82948aa3) (w 0x1d3c2b589e48277 0xfce24983f28fe3 0x233c3fec0a11841 0x12cc567859a8fff)) (q (w 0x8542fd87ff0896 0x2acc17682ef040a 0xe4c1c8859c8fff 0x208e0498a828723) (w 0x952418c0a11555 0x125c64b48458126 0x14141d1892c90a7 0x229e26f85d090bb)))))) (q (q (q (q (q (w 0x2741b781cf0079 0x17d40778105020e 0x2fdc28e85f90c2a 0xdbe25f8b5700de) (w 0x17ec2f28b4d17ed 0xd842348a9c8bf3 0x2abc1fb81410956 0x2cea072c0e515f2)) (q (w 0xa8464f4615914e 0x22fe04f8616914f 0x185a46ec1490bf1 0xbbc03581f113d2) (w 0xbd4039832091bf 0x238630980ee8643 0x132a0f2c57d03c9 0x1a6a473c37106ea))) (q (q (w 0xc241828743112e 0x15d4247859a91df 0x24a64f78b4291e7 0x17b4305802b008e) (w 0x1dc44b83170bb6 0x1ffa03bc55d049a 0x79434a46598cb2 0x1ffc3e786588fff)) (q (w 0x94c12d824d0142 0x2434f8c2b0d2e 0x19640ce87fe8cb3 0x2434f8c2b0d2e) (w 0xbd40d780768cb3 0x236c4ab88890df6 0x196434841af82c6 0x19660048b61035e)))) (q (q (q (w 0x21430589ef0195 0x269c37dc5db00ce 0x96c58a824d0132 0x1bf23ffc16304a6) (w 0x2c420f2c19d03ca 0x24be06680670016 0x1ffc0f286c3012a 0x30ac17a82bb0e2e)) (q (w 0x1a8c3b381630fae 0x244778ab30cb2 0x269c0fe870083cb 0x117c2128863033a) (w 0x19a43b7857d01fa 0x33403389a683fb 0x7f44d082ef05ea 0x283444b80130cf6))) (q (q (w 0x95412d88cf0aba 0x1e2404d89770e36 0x794353876f0e8e 0x93442241e58012) (w 0x117e04d88ce83fb 0x6ba32cc6290d5d 0x6be32c894b0e9e 0x96c44b84c510e5)) (q (w 0x1e9c04d82550aba 0x79400481af0d4e 0x74432686fc835f 0x1f5c43987ff09e6) (w 0x30ac10087171566 0x1e440b182f5150a 0x1a8c3c487430ece 0x6be00481e5035e))))) (q (q (q (q (w 0xd920e8c51b0b1d 0x9cc57c41e5968e 0x112c1d084be8c9b 0x1ffe5ed8a428cb3) (w 0x892422c31507a9 0x78c1be462b8c56 0x25d6271883292df 0x1c044c9c1e30d8d)) (q (w 0xbba4cdc0fd0f7e 0x25dc38d49a59342 0x22224cdc9a51336 0x2c624d2c95717e2) (w 0x149c3c549c3833a 0x27be4258a4a939f 0x23fc12a84451471 0x1d5411f87c493f3))) (q (q (w 0x1d565cc862a847f 0x22544fdc7e306c9 0x2ce44fc4a0d853e 0x2c5453789a69443) (w 0x19ec329855e9463 0x23c659c88f08ca7 0x236c063800d13d5 0x212444b84970966)) (q (w 0x156c2ae824d10c6 0x26c393894304ae 0x28e618b867a801b 0x1cba521c8890d31) (w 0x2434c8733001a 0x1dc066400d835e 0x25dc3864077818e 0x2422f8698948f)))) (q (q (q (w 0x12cc0cb80769497 0x1c9c525825510c6 0x3439786990136 0x360d780090e66) (w 0x240d78a430e5d 0x290e28d89ba80ef 0x1b5a525c5390ba5 0x7dc26b407580ea)) (q (w 0x113c3bc86b894cb 0x34159869908be 0x6bc399872f0012 0x33449480c688bf) (w 0x176c30585fb02c2 0xafc16081a1049e 0x1cac22f870d0aee 0x1cbc34c809b0e4e))) (q (q (w 0x3400481af0e66 0x252c39d400d80ee 0x3400487330d32 0x1c82006c1af0e5e) (w 0x1c01d4077851e 0x117e47e86b2800f 0x235247ecbaf1985 0x78c34849299416)) (q (w 0x29c60f186cc9417 0x3253ac2730ff5 0x29e62c882e9078a 0x18aa541c15f0bf5) (w 0x8144784a8583e2 0x2ac611881ba954f 0x1352562c3b905fd 0x13840c64acb860e))))))) (q (q (q (q (q (q (w 0x138440b418d8066 0x164e2c984d4902f 0x2b3603780670675 0x139a3f9c7f30d95) (w 0x2ec62b44e78b86 0x106c3b480e301d2 0x139e273856895cb 0x157c483849b1961)) (q (w 0xbe22b4c3b905f2 0x18840d242f98b26 0x15a426c8b990c1e 0x85c5614569864a) (w 0x183e19688168b27 0x2ac2310c4051159 0x1f344b74ab189c2 0x329454786cb0e0a))) (q (q (w 0x2e6c3bb874b182e 0x2bc61e5825a92df 0x17a64b785e90f55 0x1d8c4b7c93115c9) (w 0x26441be88291312 0x17a435787b5032e 0x2b8437445e994f2 0x28bc2f48ae58dda)) (q (w 0x26c60b825a8bd3 0x27e657789f89607 0x267a2f4c5e915c9 0x267e53e82ef024a) (w 0x29bc4ab8a331111 0x9d458186aa9467 0x19ea581c5e915c2 0x28cc1764b218026)))) (q (q (q (w 0x1ed413a86af043a 0x2c0c376874f0efe 0xc1426345e98bd2 0x2c9629e82ec9607) (w 0x295a599c1e30d95 0x49430b4a57829a 0x2cd665986c88c2f 0x17a45a6c5c314f1)) (q (w 0xeb4021831e8bd3 0x16e42f4431f8a32 0x10644ba45e994f2 0x2d6e30f81a496a3) (w 0xbbc110820d11b9 0x78c36788dd85da 0x1dfc5b987090ff6 0x17a41398ae10e9e))) (q (q (w 0x2c4452b8a5896eb 0x5345414b9b8cf6 0x2ee62bb887e9507 0xdf45dc89d30f5d) (w 0x5f45684b7596ea 0xb2c3f983ed002a 0x1e643af83b9064a 0x9f43d58c5316a2)) (q (w 0x17a453c86ab083a 0x21a43af42cb8ad6 0xb2c2f48a7916a2 0x16e45a68b750f6a) (w 0x2f442042cb94f2 0x1fce446879c8bd3 0x210622b850b0b01 0x1b52434c1e30e3d))))) (q (q (q (q (w 0x267c2cd4ad188be 0x2d360ca8546933f 0x164416582e90b99 0x12bc62e8c6896eb) (w 0x329451986cf0efe 0x24a2519c77f0e9e 0x14ac24e49298ab2 0x24a224ec5990b36)) (q (w 0x160a494c5730aea 0x2c962b58599164a 0x2ee60af822105e5 0x135c0d28a0907a1) (w 0xee412a825b049a 0x23c4035862a9413 0xbb4177849b03e2 0x115c2b588f70b32))) (q (q (w 0x21ba478c901088a 0x12bc47882ed03e2 0x21be2b5859914f2 0x16542748a9110d9) (w 0x2a4613881c291e3 0x28aa5a6cb4d05e9 0x24c04f8b4d0442 0x29e42578a090142)) (q (w 0x28ae29382bd0576 0x88410688bf04a9 0xbb4177855b024a 0x12bc29385990b3a) (w 0x4c1e8412594f2 0x954444855d1736 0x55417743d18136 0x166c4f9849c917f)))) (q (q (q (w 0x1de4366449d9252 0x2fdc5908254969b 0x221421c861a9737 0x1da45b280f900b2) (w 0xcc150884f0522 0x186e5b9870681f3 0x8843b4c15905e9 0x6942ff86a8910b)) (q (w 0x329415d89a70c3e 0x2f16442869b0d3e 0xaec0cb86d90bf1 0x221404f825b057a) (w 0x27c12a855b13ce 0xc1c26c87489793 0x207c2ff879697a7 0x69404f8bd31736))) (q (q (w 0x6a415d89a70c3e 0x27c12a855b13ce 0xacc5e48899110a 0x93412a4bc5978a) (w 0xbd45e688e49793 0x1aca50ac21d142a 0xaec2578a150ef2 0x2dd41598bc5057a)) (q (w 0x28ec36a4a1594f2 0x317437882ab0572 0x1c4c35b86d508f2 0x2dd453c84af142a) (w 0x1a4250acbc50572 0x2dd4159894f0ef2 0x1c625e2ca15178a 0xacc44e871d1456)))))) (q (q (q (q (q (w 0x9c438787130352 0x28545e282b90d2e 0x285604f8a2c913b 0x166429e8b0311b9) (w 0xbb404f82550ab6 0xc72515c89d0722 0x9b463343818702 0x2f4e1558c46978b)) (q (w 0x1a0e2c1a90389 0xffc072400780ba 0x3961c6855080bb 0x2e6a0cac38d0329) (w 0x444087438d860a 0x4462b58928821f 0xdba2a8c3910c8d 0x15c40e6436f83de))) (q (q (w 0xbb40358616839b 0x14e4515461785de 0x185c2bb859a8c8f 0xa8c15086b49253) (w 0x22741c881249457 0x1efc59a81258a72 0x2cd629c8647113a 0x4941c889290e39)) (q (w 0x191c59a82ed041a 0x14e444e8a79095e 0xc5428184c6824b 0x227629c8b748c8f) (w 0x12bc44e857d0939 0x4945dc839114f2 0xc14266449d9406 0x24a64c786ea913b)))) (q (q (q (w 0x255c1e8855b13cd 0x49406183c511de 0x127259ac2bd0576 0x49459a809b117e) (w 0x1e7405e86ae824b 0x2cd628584c6893b 0x1a72344c6250d11 0x104c3528b9b95da)) (q (w 0x2b843554bf187fe 0x2bb43524bfb89be 0x2ff6355805d0d52 0x302e2e18ae10f19) (w 0x1aa2454c8a90b1d 0x2fc616586a317e2 0x10c08c81330181 0x98c09c836508fa))) (q (q (w 0x23da609c29f0fc6 0x2a3c34a8c130566 0x1a5c2498af70d22 0x1a9420786a70f9a) (w 0x251416586a307fe 0x16dc3574c138352 0x2fc65f886ab1826 0x2fc24fdc29f13f5)) (q (w 0x25145ae4bf18ace 0x1a8c4918c138352 0xae46254c218596 0x309e23583649847) (w 0x1a8a610cbf11841 0x1a42609c2cb1826 0x1a6c609847f194a 0x1abc16586a30d3e))))) (q (q (q (q (w 0x1a4a5f8cbf11842 0x1a8c1ff8bf115fa 0x2fec4194c138596 0x2fee6098bf10d26) (w 0x16e434e84df17f9 0x16444ba883304e6 0x1a4c6098bfb0d5e 0x2fc616586a317e2)) (q (w 0x1e4220ec41d0011 0x164400485b91816 0x2fee5f882cb05d2 0x10745708c1705f5) (w 0x170c2b5859105d2 0x2fec2c882e90012 0x1dd438242fb97e2 0x6925fecae1105e))) (q (q (w 0x1c52605c8cb1732 0x1c5612c84cd0112 0x2cac459861f1815 0x15ac439850b0c62) (w 0x224c1c081149817 0x294413842307b6 0x302c365865102fa 0x2404318850b087a)) (q (w 0x1d7c3cc8bfd10e6 0x12bc1e28b5118a6 0x6a4570874b0eee 0x164417480090b86) (w 0x4562c882e9083a 0x170c413cae10f55 0x2fc42c882e90012 0x2fc45fd82fb022a)))) (q (q (q (w 0x1c8c414896e822b 0x139c37687b51322 0x107413a85b90b86 0x2fc42c882e90012) (w 0x2bb43da42fb822a 0x16e43b1879d0f5e 0x242e18b5118a6 0x2fc417d859105d2)) (q (w 0x1f344644115822a 0x1d346528a8f0d9a 0xbee08a81970ef6 0x1ecc17d85bd0f71) (w 0x243c786eb024a 0x454356859105d2 0xc9417c856885f7 0x1d8420ec79b05f3))) (q (q (w 0xba4004841b080a 0x9c40d4878f0b22 0x101608a86ad05f6 0x1d8419588ad0839) (w 0xbec13881a90f1e 0x63420281150d5a 0x1ecc35682fb04e2 0x1eb408a878f024a)) (q (w 0xab4562418d822a 0x2ec0a242fb864a 0xcc44c860e828b 0x304417a44058836) (w 0x107615d82bd194a 0x139e08a8b690d59 0x2dba2b4c32b1579 0x4543dc877b0e9a)))))))) (q (q (q (q (q (q (w 0x8c43e980588c1f 0x8c613882db05b2 0x2423984110731 0x1ab430786cd0fa7) (w 0x4540c6859105d2 0x1da610d87688c1f 0x1dec3a6821d0839 0xba43568009095e)) (q (w 0x20a608a86eb0b22 0x20a4449c5bd0f65 0xba435680090c1e 0x24a2414c1150b22) (w 0x183c4498829022a 0x164417486ad0012 0x1dd43834829822a 0x45441486ad16e6))) (q (q (w 0x15dc4c587ac915b 0x45445688c98e42 0x22273c82909ce 0x139c3d948298b7a) (w 0x1ab42c882e91052 0x2d92273c60f022a 0x339430d460f82ea 0x2420882710c1e)) (q (w 0xcc0c6859105d2 0x1ee2307c1150d5a 0x2322414c11515c2 0x1f0c1ca87210572) (w 0x674383882908e2 0xba4004818d0822 0x139c08a86ad0b22 0x65c30786ea8f87)))) (q (q (q (w 0x183e27381150f86 0x1f0e08a8c1b09cd 0x1eb43cd8c0b0d99 0x1dec3a685690fa6) (w 0x1ab42c882e9031a 0x1f0c0d487610f72 0x8e40de418d822a 0x1bac383803309c2)) (q (w 0x139c3568197033a 0x63408a860f0f66 0x2430787b30b7a 0x164417481150d5a) (w 0xc3c28584d0822b 0x194421283e8831b 0x26d427d83251202 0x65c0c68b19171e))) (q (q (w 0xeb428c8388831b 0xba42e1800c8713 0xb2c570878d0b22 0xfa61068a56875b) (w 0xeb616583ad0f21 0x1daa273c50b1615 0x267228cc393118a 0xe041ed456987fe)) (q (w 0x1dae0cb8b188c1f 0x1b143e1c47316b9 0x1afc0c686c88fa7 0x1dac3e987c30d76) (w 0x103c2578197078a 0x1af23e9c3ad022a 0x65c08a8b190f86 0x1f0e1d6840f0fa6))))) (q (q (q (q (w 0x1dbc3ca818d0f41 0x65c518418d8e8e 0x1f4c28c87728fa7 0x4541e2818d19be) (w 0x4541e2818c8a33 0x63608a85190fae 0x1d4c39f8b130eb5 0xeb40cb87c3031a)) (q (w 0x1c120c6c56b022a 0x78c35945199666 0x20a62e185188f87 0x22b6570882f1632) (w 0x1352464c5c30f55 0x2b843cc49298726 0x170c3a5496f8b86 0xae44568720933b))) (q (q (w 0x1f3439048ad822a 0x22b445f88291463 0x22b608a8b81105e 0x2b842e18c0f0dd1) (w 0x93431d4b8f8566 0x95443986311656 0x2fee54c855e97e3 0x92c43986310a16)) (q (w 0x15ac45f88290e42 0x4540d08ae1033a 0x2b8446483251252 0x22b64b788ad171e) (w 0x22b42e18ae10ebd 0x15ac58948ad831a 0x232460786e49193 0x303c36c48c98566)))) (q (q (q (w 0x279c15988c912df 0x1b92464c1150ad6 0x232406187d715fa 0x303c37148c9822a) (w 0x2540664afd8566 0x283400a89a10d8e 0x1e8c3808273048e 0x332123c2b30dca)) (q (w 0x2c2c3e780210116 0x14b42288a0d9166 0x58c47c88c50b0a 0x15ac5708325048e) (w 0x11043188a0c848f 0x1e840b1858508a2 0x279a123c56b048e 0x25bc1234a0d8ad6))) (q (q (w 0xacc15c872115fa 0x1c02123c115141a 0x2b8437287a3070e 0x6740d082470fae) (w 0x2fea123c1151192 0x2edc31881a10cf6 0x1d6c2c284511626 0x91c3a9873f0eb2)) (q (w 0x6342b58115115a 0x9cc5df8114831b 0xe1e0cb8248848f 0x6845f8475387fe) (w 0x2541ff8249115b 0x232457088289193 0x20a61ff8249033a 0x1b72464cae11339)))))) (q (q (q (q (w 0xacc4648829181e 0x164415c8721177a 0x2c6a36ec753022a 0x1b742b5859b0916) (w 0x29fa0c6c3ad031a 0x2c643678473081e 0x31a236ec115032e 0x1c8436782f5041e)) (q (w 0x1e9c0b18abb1632 0x4541d681970dba 0x1fec45f46dd831a 0x2dcc38481e30d9e) (w 0x1d4e13985c30f6a 0x170c3d7898b0f69 0x4543a98a309053 0x1b3c46e87b48ea7))) (q (q (w 0x1d3c3bf81e30b86 0x1d4c0ce870914ea 0x1d4e0c686dd0dda 0x1c842bb82b91051) (w 0x201a3a9c18d0ea6 0x164417482730c2a 0x1b7437687530186 0x63608a83ad031a)) (q (w 0x2c544bd808b0c89 0x18561c083e0875b 0x2c6236ecadf07b1 0x1c1c5388095115a) (w 0x1d343bd87b9105e 0x1baa3a9c18d022a 0x1d4c390818d0fba 0x18ac0f885989053)))) (q (q (q (w 0x27f4176815f15c2 0x15ac41788ad9576 0x1c8441481a90572 0x4543bd87b90ea6) (w 0x13fc32a418d831a 0x1d4e22084ff8a22 0x275a3aac98b0ea9 0x21cc4808375084a)) (q (w 0xba42dc800c9053 0x4e413448c98b22 0x16e4363496f8522 0x275e2dc86e4933b) (w 0x26764eb876b1339 0x275e371876b0d89 0x18be3b5895f0c5d 0x18bc2db8abf0dd1))) (w 0x26740b189d70926 0x2c6435e462f8ef2 0x18bc36d81970ef2 0x62f8566))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,12482723869),(3,23576857594766550171230217),(4,139653010686105),(6,1144037464883069055),(13,40134322102277),(14,900814489178906668),(27,16980353181),(28,8117414157133615890445),(29,193141617416327579002919297028),(32,1144009423645032506),(34,1324118770499043368),(38,1824000733125787664),(41,12953551035),(42,68727060668445),(43,309517049233599241754111025156),(44,11678236816),(46,628950013702551278179738648745),(52,62129654865929),(57,218257487634461),(58,616552174903250295986323980328),(59,104466222088250),(60,572010485097603104),(66,53332622581777),(70,50583239335955),(85,35737148137480),(87,382823562593116179),(105,25389877411823918099111940),(106,837739357732872224),(107,14462814868921438257198),(108,1008901434823671866),(109,53330676506655),(110,101165338247254),(112,25390135733807589632475160),(114,307042983687591156904517713964),(118,27203266046670269887692804),(123,986394433884217503),(124,42041399443709638610753216544402276505),(135,8707858595077191606427),(136,314473947989597450677443067924),(138,69827041959960),(143,549474892626935839),(146,69826572361793),(152,97318457319579),(154,12819243169),(155,68725986533396),(156,117658147291287),(157,119859385426076),(158,122610177753243),(161,436895895850819604),(162,67102393593621030745907353),(169,184663529318678545),(179,103366642901024),(181,237708063957665923211175624720),(185,106114550341785),(198,1135017065783951425),(202,29017208250474767954706456),(211,53199119357137855168815168),(213,1582191376817237432470521801490448),(215,9371954912322101698625),(224,1144000625470939156),(226,990908478737547305),(227,90067113599800497725014028),(229,1220667),(230,68723436527642),(232,1139531665762648237),(234,486424496904159273),(236,68727060791373),(237,7821991490589376716829),(240,139100973129901),(241,12550774941),(242,1139543211507155101),(254,696339),(255,1613865),(264,202684525636100104),(273,193137990749621265949394190352),(277,3136243746600315445269),(278,132503030833310),(279,106114751733918),(280,8892375583657465028761),(281,132504104607902),(285,968380035106193552),(287,1085497265119142045),(291,9187442411944870346817),(292,972894626024235044),(295,67075914031123),(300,3959717908),(302,423386199232077855),(307,104465953972377),(331,3099363789043793100824),(342,572013783900799039),(353,9335115467919967354944),(356,106115691405456),(357,136897721180225),(359,12953575568),(367,140200350539951),(380,3732277834974935815987750188154904),(381,4685936913318305931327),(382,2498849),(383,463922444504809545),(384,368660),(396,11953868503918762827780),(399,596755109130428883659025391773),(400,193138595802826881972882882589),(403,179226167279687),(404,179227241021511),(405,1638599),(406,1753287),(414,20771479616324771599664160810929102878),(415,72543444955351781523021865),(416,12483526714),(418,76473265913200372505485376),(419,1144017120226426924),(424,4685981958111276752918),(426,62126769381384),(430,14942340130748496445506),(431,626472621138378246415778185260),(433,139103053717532),(434,1786060),(437,53332622811168),(439,1081711380995159271675553165912010959930761234),(443,5435955659215982118030952747892740),(444,378338654998986776),(445,136902150651962),(446,16711630906),(448,13423386765),(450,72846082666534654119772313),(451,972894626024235049),(452,72846082657519208192385181),(453,1135028610454421532),(454,218257688862740),(456,8523472958),(458,1139540462862295213),(459,9150580424255361155100),(460,990910679572783257),(461,106115422945303),(468,12396644407632368042000),(469,12396716465226405969936),(470,218257487634457),(475,1080987069898653896),(481,14942268070955837972498),(483,2535563673064669874981210394181648),(484,46734814511125),(488,279800141430152101808476241945),(489,17614238565688349308204211445759639568),(500,119687825457325455005982745),(505,4685981954812607651913),(508,508960088569225245),(514,8892344063957832900761),(517,12818325536),(526,21103441737546085845612083033516834840),(528,47833453600787),(536,572010485097168925),(537,572010485097603098),(538,990910679572709417),(539,56826376431345803499569292),(559,842265492248133660),(563,15089873544343584096289),(566,1139547059998621724),(576,1139540462392418461),(577,103365905588333),(578,106114550341789),(579,7969961822620572319776),(580,16980353237),(582,120960573808661),(590,1134990127547465752),(591,14462814860124271362078),(592,12913288357382577635358),(597,1144037465621479582),(598,1144037465621446814),(616,7248314409),(621,557101),(622,562992838804316189),(627,21104030004188964360348868416400515088),(630,102816686661782),(631,61030076661810),(639,123315045777652445849600045),(643,563017031214702677),(650,7084252355673715384384),(652,1080966722422669340),(654,1805986334616305680),(664,13503521126143666995246),(665,13503584177088541573166),(667,16108085422),(680,2576145821316275783483451752300560),(681,51132995239957),(682,12348563488),(690,563003285574426653),(692,76775977033002188277350598),(713,62129789476909),(743,4021768550024430632964),(747,213859440934916),(748,14352044320389790793794),(749,216058464190468),(750,68725651447828),(751,34156176177170196577271833),(752,220456510701572),(753,14794766178158820032578),(754,1783468336479453200),(755,224854557212676),(756,118209849270335),(759,3252489),(760,3318025),(761,3350793),(764,2877989338364877447184),(765,1765453937969971216),(766,14757800630218742456338),(767,69826572509222),(768,1144000625470963753),(769,1842015131635269648),(770,25389877308238927444983812),(771,3252501),(772,3350805),(774,3252503),(775,8117540287063126081677),(776,102816686530710),(778,990909029432852621),(779,237713202408993703785947955224),(780,6174711827),(781,136350985551985),(783,3252519),(784,123709488152729),(786,3350823),(787,3219755),(788,69827377766485),(789,277322144661395775844646109200),(791,42041886216588063751480908390618095641),(792,1024107),(793,3350833),(796,3350847),(797,309517956961044677848062902276),(798,3099395317541934088196),(799,3252549),(802,218257487634452),(803,7583998029),(805,9335169526511678734456),(806,136903627710633),(807,140203706269883),(808,2150173130585465956269840052797468),(809,982961266750891473479324024836),(810,15053020595190753755202),(811,5704851501),(812,508960089911697440),(814,3219805),(815,3219821),(816,14499618272979467206722),(817,92369446019100),(819,1080956277935153192),(822,1842008533156143108),(826,2576168109073461092650098480005124),(829,218257487716356),(834,120409476784285),(835,1652863947285708816),(836,3006759),(837,72845197015620544632070284),(838,58337681405925716353351833),(839,869297544030847129),(848,136903493492905),(864,1139547059999383672),(878,120960776314988),(879,4169428084752130842692),(893,21103461990239989402066277910735626244),(906,990910679571980324),(912,12483231802),(918,8117540287059636092964),(928,846779545826607148),(937,1010196855010560369844457848877),(938,172883715212053786876038842325896427454480),(948,35736879603729),(949,2751701017),(950,17114325136),(952,869297544299389085),(954,102815948415129),(956,139100973129885),(958,97318390276254),(960,106114751766686),(962,508960088569258009),(991,62126769553453),(992,436899197472735261),(993,842268249348702236),(994,8707705472689861009553),(995,8389492795),(996,32039854985043497655091204),(997,262470492295739758674184388612),(998,483364),(999,218257487446020),(1000,990909029701714068),(1001,38386272762113288749522969),(1002,828759099802067089),(1003,53330676531225),(1004,483348),(1005,409641),(1006,483369),(1007,108311895253074),(1008,409645),(1009,986392784616775837),(1010,3355811881),(1011,563003286043754525),(1012,272377941655830038213204099088),(1013,71333744629234673265148061),(1014,64986884103286065670234272),(1015,193140408490553001469529890820),(1016,138546988474418),(1017,1135008271435792470),(1018,1139540462392541341),(1019,35737349365785),(1020,855785086417838100),(1021,1507391),(1022,216060209569813),(1023,626469296924559849338568941680),(1024,1121523864859771033),(1025,1139534415213011092),(1026,118761551200325),(1027,14362804376),(1028,262470492037476332792386404368),(1029,1121515618522562712),(1030,4685981960860659884105),(1031,6788973832908948824137),(1032,8892235973168326844569),(1033,139096677417024),(1034,12483231785),(1035,72846082639502610793832584),(1036,2751668243),(1037,797230050293841964),(1038,436895897662758932),(1039,47834460618772),(1040,1121506820483260569),(1041,5704810515),(1042,828758550314819720),(1043,131949919182950),(1044,314474553042920175137133707313),(1045,8389361723),(1046,8389607469),(1047,8523849773),(1048,5704663045),(1049,136904768684201),(1050,1121523864859910313),(1051,8892375579808234807432),(1052,68009493773189175684808840),(1053,140200283406486),(1054,106115422945430),(1055,8892235968219987648648),(1056,68727664713805),(1057,1139529467276009620),(1058,50583239761940),(1059,103366643687583),(1060,572024229395619902),(1061,120409141239965),(1062,1941549),(1063,12617998511),(1064,69827377856604),(1065,572010485164548127),(1066,572019282331623504),(1067,103366643671197),(1068,68010010358599277698326681),(1069,8389361715),(1070,508960089106292781),(1071,725165861937872960),(1072,1139527261474259028),(1073,69825297104947),(1074,571991241496346666),(1075,5704810516),(1076,1080959028861730874),(1077,40136872591377),(1078,51682885672982),(1079,2576175538526642735929232391127080),(1080,7449960516),(1081,8523849836),(1082,9408911454712460968123),(1083,508966138030858257),(1084,477897147441575260404673323072),(1085,4685981958111478079550),(1086,9335065929424987324616),(1087,8389607537),(1088,23576414949485369178177552),(1089,38084041293694983142096912),(1090,62126769283089),(1091,106115490078874),(1092,5704548377),(1093,1139531116543770772),(1094,14429913241),(1095,3959791657),(1096,328785314464317460),(1097,1139547060267057264),(1098,8892253984817319059613),(1099,46734747664409),(1100,118210252054681),(1101,328785314934104084),(1102,548900),(1103,596745435989643792530539192384),(1104,47834460659732),(1105,7583670313),(1106,436895897998303257),(1107,628950013665657792779689353389),(1108,1139531666635063469),(1109,224854557270037),(1110,21104030036366941978622188030339121177),(1111,328789163828871193),(1112,4169292959168036372505),(1113,14610298737421724516418),(1114,508960090381426720),(1115,136897654390880),(1116,8523497531),(1117,53330676416541),(1118,9334975842586549657757),(1119,35738288889881),(1120,12550865040),(1121,35737148137504),(1122,60480052453449),(1123,14610258206123717173280),(1124,1139547609150513217),(1125,56630687899686),(1126,4169428084752130941001),(1127,6174711828),(1128,50583239426068),(1129,7248453705),(1130,67626139820052),(1131,563003285440184340),(1132,68726725247012),(1133,46731391868936),(1134,4169315477717539864605),(1135,21103969161908890805149674337024049176),(1136,14610226662232278917138),(1137,139102986403949),(1138,3221561352),(1139,6241755172),(1140,68727664812061),(1141,68725986779165),(1142,6174711837),(1143,14228324419),(1144,1416248423590164541026362654648761170543231000),(1145,69825498669118),(1146,66497856833785376866992273),(1147,69827377741886),(1148,53332421566534),(1149,67703387880463462759006212),(1150,132503500562568),(1151,8389361684),(1152,8523849820),(1153,17114341545),(1154,68725986590749),(1155,47834460635158),(1156,68725651447876),(1157,26391299301384),(1158,884781),(1159,8389361709),(1160,8389304349),(1161,62870636635070971071570060),(1162,15053110669932885622814),(1163,50583374045213),(1164,1941540),(1165,1220644),(1166,995415928669397190),(1167,68726725288021),(1168,828754700681265192),(1169,14832099453),(1170,50583374045252),(1171,1013431424675954716),(1172,6912860230),(1173,65289410679062857581273236),(1174,508966136890007597),(1175,1582191371981054520648941365829652),(1176,12550865071),(1177,5704736797),(1178,6788973838407111024727),(1179,193137990638882247014594314256),(1180,572010485097562141),(1181,314468810017979606455774724112),(1182,508966136889843753),(1183,17114300603),(1184,11544100901),(1185,50583239426073),(1186,92369177583640),(1187,68725986992187),(1188,69827377897564),(1189,68725986992153),(1190,1085478023464353961),(1191,12752068761),(1192,7181017129),(1193,1121519460839850048),(1194,35738289020969),(1195,5704663065),(1196,106115624067225),(1197,32038969397195177791209476),(1198,864793391560015936),(1199,4169401061504159588377),(1200,14429962393),(1201,8389304379),(1202,2693544428269966901268),(1203,314470926228473253214418092048),(1204,140203706007647),(1205,105565599039508),(1206,106115624018070),(1207,963874786479923352),(1208,139104932053056),(1209,7121289991998519247008),(1210,136903694819497),(1211,5704736793),(1212,1139541012483276844),(1213,1787965338701570066),(1214,53330676531229),(1215,20937633061322780924492008588056928279),(1216,184668477859241989),(1217,436862909092601864),(1218,12953567401),(1219,314468810091802611547631894544),(1220,5704851492),(1221,572024230469492798),(1222,21103786612795120378638887582802755614),(1223,62126769553449),(1224,572019279445581865),(1225,1008909132478808092),(1226,123314344747336099095494722),(1227,1613860),(1228,572019281995743291),(1229,67704015294972189976543257),(1231,2576168106050445432223038573871128),(1232,1008892082800304153),(1233,572010484829003835),(1234,1787975785739821081),(1235,14610393306415957008400),(1236,3020234772),(1237,1787965338365886468),(1238,67076048461874),(1239,3355779092),(1240,46733203939353),(1241,131953878499348),(1242,884777),(1243,1941545),(1244,215425143324316050159313223684),(1245,119860459208768),(1246,1556503),(1247,11544100972),(1248,571989590349651988),(1249,3020136473),(1250,53332421550100),(1251,7584178212),(1252,572024230469492830),(1253,8117522257817988202537),(1254,101163593580654),(1255,954832947575119956),(1256,598021),(1257,572019281995767867),(1258,105015911235728),(1260,14610330273065281896514),(1261,119860459012136),(1262,118781131146668675716104228),(1263,69826572148783),(1264,69825498406943),(1265,572024230469525598),(1266,8187830322),(1267,8523825231),(1268,69827175915551),(1269,3173137234747667398660),(1270,382851600072499204),(1271,7822338324943477121108),(1272,307041169819196846699693965332),(1273,427877700808679444),(1274,3959758868),(1275,139096677548096),(1276,309519165112046997086396383236),(1277,918838790138994845),(1278,35738087579673),(1279,62126769381408),(1280,508960088569225241),(1281,5704802324),(1282,105784551419031454325391380),(1283,139101173842016),(1284,272377941692755048259815538708),(1285,842268248274862104),(1287,508960090515742797),(1288,6510207008),(1289,508942496181854240),(1290,5704589341),(1291,140204712001632),(1292,139096677548128),(1293,136896714637376),(1294,436884901003075609),(1295,84023517447329088113098760),(1296,309510702373046264952017551364),(1297,328785315336847385),(1298,571992890763747369),(1299,67074370527258),(1300,508960090381066257),(1301,1139514622123278364),(1302,335892),(1303,5704589337),(1304,12483231780),(1305,5111724349659867466430135474315305),(1306,283744370790965268),(1307,436883800551792660),(1308,1787975785941319731),(1309,139102986403881),(1310,864785694038827049),(1311,53330676416537),(1312,131956026736752),(1313,9335119974268373672000),(1314,9335119974268373172288),(1315,864793388741296153),(1316,138553096503420),(1317,1144050659827908721),(1318,563009333223923732),(1319,572010483352559641),(1320,26391030734853),(1321,663550369827195340507324743684),(1322,104455752327176),(1323,14610172622886114959385),(1324,62126769307665),(1325,62129588461638),(1326,425883413369146834369548369936),(1327,2150158272886700134573121592262672),(1328,8389533755),(1329,6174711875),(1330,60480052256815),(1331,1121512863904530516),(1332,572024230469525566),(1333,53332488216599),(1334,35737349333009),(1335,35736879570961),(1337,262470492295739762522676805650),(1338,16711491647),(1339,119860458913820),(1340,123153825833025),(1341,5704589317),(1342,69823350825001),(1343,120960776314921),(1344,17114194070),(1345,14462598670296438546457),(1346,277332119369332263609373540368),(1347,69827377668125),(1348,4169459615997909868581),(1349,193138595729053410429142958084),(1350,68727664762965),(1351,8388976681),(1352,1044931881915850888),(1353,2535581002109046274650048660119582),(1354,572024230268117079),(1355,8389533788),(1356,3911101602428973842436),(1357,3959660569),(1358,990910679573168328),(1359,279807395427845696596738195460),(1360,557097),(1361,5704851497),(1362,1135017065582338089),(1363,2535524053240387856300673834786846),(1364,46732599697413),(1365,3355607045),(1366,215510050996295),(1367,1121518367436087494),(1368,1085478023464296606),(1369,69825498456095),(1370,118761551626388),(1371,51682885673030),(1372,436865108451442708),(1373,69823350923296),(1374,118211795796121),(1375,508960090515644448),(1376,436884902143983641),(1377,62129789337645),(1378,463922444504834121),(1379,69826371108955),(1380,1139531116745236628),(1381,7382818883),(1382,40136872435729),(1383,314473947325474125028840947728),(1384,756636626188566556),(1385,1787969188871553075),(1386,21103786600415719543054219866467057680),(1387,118761551593565),(1388,216058464460804),(1389,572019279445483552),(1390,463918595744276488),(1391,1613932),(1392,8523849841),(1393,29319956398876568391630864),(1394,1135039058768027688),(1395,120960776314901),(1396,9408960992110882373816),(1397,1252017190694215701),(1398,572019281995948105),(1399,8389533803),(1400,51132995510308),(1401,508963388110798895),(1402,69826572509254),(1403,69827377766429),(1404,1121514518205628585),(1405,8389533737),(1407,68727060734025),(1408,32039854985043497856417796),(1409,884803),(1410,83015275585544),(1411,1121513418694000809),(1412,120960574455877),(1413,2576128490155799620174094575067152),(1414,3221561382),(1415,463897153052680200),(1416,23576488659885075778895876),(1417,37783433305403196078063641),(1418,218257487593497),(1419,118761551200349),(1420,2416156697),(1422,262472608284899501994368417808),(1423,6789090952341407989793),(1424,1787966989646848037),(1425,53330676359185),(1426,572025879736623166),(1427,3914970574576625223016298763223127),(1428,119688268377364150849486914),(1429,8389353501),(1430,8389402715),(1431,9408960992110882259113),(1432,117107921231941),(1433,1080966726516867100),(1434,8389238852),(1435,136904835653801),(1436,8389484589),(1437,1121523864994226360),(1438,215507366379559),(1439,2435177405305369804804),(1440,999920078253449373),(1441,53332622319625),(1442,1139532214243139642),(1443,1139543210634739869),(1444,11216124826914795069456),(1445,237587),(1446,9335169498470775980060),(1447,6912614447),(1448,136904298799273),(1449,828732158612742247),(1450,5704851476),(1451,14610258206123582955552),(1452,8389492787),(1453,218256145448999),(1454,120960776314916),(1455,11953981098307493601284),(1456,6510256157),(1457,7969822189595405746312),(1458,7969754636151153696904),(1459,311984466277949303550399201289),(1460,11342651455),(1461,8389492772),(1462,1024045),(1463,562992838804275229),(1464,68725986533401),(1465,925741),(1466,1135039056016220225),(1467,1121512868400726100),(1468,1121512862964678720),(1469,8389353557),(1470,136897654292544),(1471,572024229395415071),(1472,8389533732),(1473,1121512863769985088),(1474,136904298070080),(1475,136897520074816),(1476,864785694039261233),(1477,7822284272946888998961),(1478,1121490873671974956),(1480,1121528257067319408),(1481,1121519460839981152),(1482,17114292408),(1483,572025879736934462),(1484,572024229798092847),(1485,60451899362949148434948120),(1486,12953542840),(1487,963874786211225752),(1488,17114267823),(1489,118761551200364),(1490,1121523864859771032),(1491,563003285104500765),(1492,9335038906727107461268),(1493,9334917296339873693733),(1494,69827377872990),(1495,1507487),(1496,122602056810576),(1497,572010484829044798),(1498,3911115110478741282834),(1499,14610384323408105685058),(1500,508942496181723153),(1501,436899746289295377),(1502,9372067508911399936200),(1504,1941701),(1505,42208019498031710403140963465357033632),(1506,118210453528729),(1507,139652608131198),(1508,163859),(1509,864793943328948268),(1510,237708063293524588113074257929),(1511,119687235161515096971542558),(1512,136354073247864),(1513,139101979648157),(1514,508963388110790697),(1515,12953542825),(1516,436889300727177233),(1517,999920078253678749),(1518,58337681405925716353327257),(1519,855786745148711066),(1520,1121528812662235320),(1521,68726725288013),(1522,8389402701),(1523,1007657),(1524,25994783020972103023345680),(1525,3959791636),(1526,12818325552),(1527,69827176415279),(1529,140200686092475),(1530,283744370790965256),(1531,218257487593501),(1532,7121298999746992775321),(1535,1116961984874414176),(1536,968391031631978653),(1537,1148557009844371568),(1538,37783433305403196077916164),(1539,140202833051760),(1540,7084121743585389912128),(1542,1135009920971669617),(1546,9298276037806986838136),(1547,131952670539813),(1548,1139515171880018074),(1550,16711688379),(1551,1116976278525354005),(1553,52291834660588823316520984),(1554,12617998399),(1555,121510330728605),(1556,123156845961312),(1557,4685909886771464249403),(1558,220702223016165384),(1559,2147688453),(1560,1139531116543377477),(1562,121510330073116),(1563,139101174481083),(1564,16980123835),(1565,628950013665657792779689238685),(1566,140203906793574),(1567,571991241496346650),(1568,1080987064260837472),(1570,62128917061649),(1572,8117409660680814141588),(1573,779209057398898712),(1574,684579032150540312),(1579,905319193217540233),(1580,136903627686041),(1581,140199075192976),(1584,95668317429913),(1585,783719254499467401),(1586,9150670558376892497964),(1588,1135009920971669548),(1589,465521676205209175934534582417),(1591,572010484829044758),(1592,9298028311789867204636),(1595,79791797634489647120973828),(1596,14429790361),(1598,572024779554152486),(1599,12483231764),(1600,21103969166863674199276522584559435792),(1602,218257487593476),(1604,83019436843093),(1605,6862760818549837193281),(1606,2576168110887181895000464695066690),(1614,35737148063761),(1615,628950013665657792779689361581),(1618,4685824311781407137821),(1625,102814874124332),(1626,572010484829167686),(1628,83018967064646),(1630,14610172622886114959389),(1636,436900845800628241),(1638,53332153114653),(1642,436896997308620822),(1647,117656267792451),(1650,828757450534666376),(1657,7379400247656378327068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296181 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16dc60b8b190d95 0x16442dc8bbc933b 0x29d431789d79192 0x176139805c8c5f) (w 0x1c82506c0951351 0x63408a82b90c5e 0x250458c86b28c5f 0xd56012835494e3)) (q (w 0x1b8c372849312bd 0x1ffa1aac35512bf 0x215c382858f095a 0x26744aa847f0546) (w 0xd562c883550dd2 0x1d6c256c21d1581 0x16e41aa86db0ebe 0x1e321aac5b71192))) (q (q (w 0x293c3d1475b8596 0x1ffc4c8895e8fff 0x3242bc5b70b72 0x1f7436d495f8b22) (w 0x4541aa872110ae 0x1d7a1aac62f031a 0x257a317c757024a 0x275c0c646db85d2)) (q (w 0x23240c6435586aa 0x2326123835490af 0x215c46485b900b9 0xd560c6859106aa) (w 0x1b3242bc1251125 0xa8415187071386 0x63408a83551127 0x1ecc57687ac9193)))) (q (q (q (w 0x1d840c6879b0b7a 0x6743e6495f86aa 0x1b341558707133b 0x4541aa818d1536) (w 0x67458c8b4c9387 0xd541598115031a 0x15f43d68aed06be 0x224c2c882e9001a)) (q (w 0xd543b0879b12be 0x1e921afc115031a 0xd7c17748938fae 0x257c3d2811502c6) (w 0x257c3d28c8b06aa 0x163a1afc3550f36 0xf6443e895f86fe 0x1c8243ec3fb08e2))) (q (q (w 0x32464c8c91386 0x1644174878f10ae 0x59a42bc355031a 0x215c43e87a502c6) (w 0x4540c6835f1192 0x22463f816786aa 0x63442b835f1006 0x59c39082b91126)) (q (w 0x1c220b3c11506aa 0x1c84367829f1146 0x1bb40cb89911632 0x1f4a0c6c11515c2) (w 0x14621aac74b0eee 0x20541aa88bf105e 0x170c0c687b50dd2 0x6360b38b51022a))))) (q (q (q (q (w 0xd5658c8b731455 0x1e420c6c5b90319 0x63436d435f8596 0x215e3e981149007) (w 0x1bd243ec76f0e8e 0x28c2464c6bb053e 0x22fc38086c7053e 0x1b9443e8197151e)) (q (w 0xa7c35f487d822a 0x2bdc4648b130df2 0x20b40cb8abb0e42 0x20b608a81630ad6) (w 0xa7c464caf70d65 0xae441787210da6 0x45443e882d0fae 0x1dac367482d831a))) (q (q (w 0x230c384829f10fb 0x58c55d8721022a 0x20b43d386ed022a 0x20d4401482d831a) (w 0x59c416880389c6 0x20d610b86e8905b 0x2c645b98a2b0e41 0x1b940cb8b931322)) (q (w 0x20b42be818d022a 0x1c1450686ca831b 0xa84151894106aa 0xd5419f872086ab) (w 0xa84369433f822a 0x1ba44d18b730e42 0x6342db833f0dc6 0xcfe0b38803105a)))) (q (q (q (w 0xa84151835514e1 0x293c3904355822a 0x16dc0c6811506aa 0xcfc2038975105a) (w 0x2b843ad418d82ce 0x92219fc35f0b86 0x10645728afb182e 0x9260b3833f0b86)) (q (w 0x2c643908c0d0d9d 0x1ed408a81971322 0xcfe12486ed0b86 0xcfc36d8413070d) (w 0x20bc22f435582ce 0x1b8c4d1872115ee 0xd5619f83550dca 0x2c641afc38b16b9))) (q (q (w 0xb2c3768197022a 0xd540b386db0826 0x1dbc652433f867e 0xbba1aacaf70e8e) (w 0xd5435d86bf0fa6 0xd5608a82491342 0x9241aa88c90dc9 0x65c6138b5c86ab)) (q (w 0xe2e2968598870f 0x59c6008407070d 0x1c843f189da870f 0x1b943eb82b30572) (w 0x6341aa8c01070e 0x59c19f82490db6 0x21f43764249822a 0xd7a1aac249022a)))))) (q (q (q (q (q (w 0x101c1aa80fd032e 0xcfc16587910dda 0xd92124c24902ce 0x16e412442cb8636) (w 0x1c821aac6db067f 0x30c15982b912de 0x11fc1ca435f822a 0x264458c87210d8e)) (q (w 0x26d40cb870109e6 0xe1e08a87a316e6 0x1ba2203c1150fae 0x1b9437186e710f6) (w 0x16dc0c6835f080e 0xd7e19f824906aa 0x1de15982b900ed 0x101e0538ac90275))) (q (q (w 0x30042c781e30a3d 0x1ffa203c40708fe 0xe1c2038721095a 0x104c0c680c300ee) (w 0x9241af85b706aa 0xcfe08a833f02ce 0x1dc20389990e41 0x1ba40b381150186)) (q (w 0x104c0c6833f0dce 0xd7c0b382490b6e 0x1934123807786aa 0x215a03bc16700ee) (w 0x63603b877b0e9a 0x934224867b11c1 0x95408481030342 0x554315806104b6)))) (q (q (q (w 0x20bc3668ae1012a 0x1dc08a874d0ef6 0x1b340aa818d05ea 0xaf415d872103c6) (w 0x1ee441787070572 0x2052084c077022a 0x1c1c45f86cd03c6 0x1dc08a87b9105e)) (q (w 0x22b4390418d8212 0x63445f86cd03c6 0x20bc383856b0212 0x1dc08a877b0f72) (w 0xba42de81ae8213 0x4943d981090b22 0x2b220c6c0770f1e 0x2c6408a41af814e))) (q (q (w 0x12f41b583aa848f 0x1c1c0ce82468493 0x1f6439081090542 0x91e03b8115012a) (w 0x1f643908c25117d 0x91e1238115012a 0x1dc2de8b730f65 0x72c564433f8212)) (q (w 0x78c5e9872117a2 0x59c206833f0e0e 0x63403b82470d9a 0xa8c06a41678212) (w 0x1e9408a81630212 0x102c3f140d580ee 0x1c842c785d30c96 0x164417480d51576))))) (q (q (q (q (w 0xf1412383970d9a 0x58c084857d031a 0x1dc0b387a5022a 0x356417879080ef) (w 0x42641786570ec5 0xc7c4fd411581aa 0x1abc34a8a870d22 0x45415c82b30d2e)) (q (w 0x22643a2411596ea 0x27440cb863b0db2 0x25843ac41679312 0x59e2b589e702ce) (w 0x179c0508a7b1411 0xbec39f865511e2 0x13320c6c1fd13ce 0x22842af824784a2))) (q (q (w 0xfb217dc3b90622 0x190c3058329016e 0x63417d873f0cc2 0x11140fe81670772) (w 0x21cc48089e71082 0xaec15e856b0c62 0xbe43d741678566 0x9c444c879d031b)) (q (w 0x59c3b18a330dda 0x226436a41678566 0x15ac17d8aa10e32 0x59c38887230622) (w 0x45615c82b3022a 0x65c65280e104a5 0xc94156880e81c3 0x22643c3878b02cf)))) (q (q (q (w 0x1d5c07086e104e2 0x45435187670e86 0x2a1c35741158566 0x1a545438a0a855b) (w 0x1abc15c8697105e 0xcc41b42fb8d46 0x1bb4107841c863f 0x1dfc3a7819d080a)) (q (w 0x2dd425782b3105e 0x250410d841c867f 0xaec15e8a5d0da6 0x2bc4550421b8dea) (w 0x86c3e18355832e 0x13ec4f38901088a 0x15ac25785830a16 0x86e54382b3080a))) (q (q (w 0x1b5438c827110b1 0x2404222835511e2 0x15ac2c1850b0b2e 0x1435b870f0e26) (w 0x1adc0be83850916 0xaf415c821b000a 0xd7e51986ec8437 0xcfc10d8723080a)) (q (w 0x86e5ba82b90566 0x65c0ed82971541 0x14043c684050dc2 0x1d0c3c8856b0b06) (w 0x45417d82b30436 0x2453c86a2822b 0x1e7210dc59105d2 0xc4437689251132))))))) (q (q (q (q (q (q (w 0xacc48087631466 0xbec10d8115087a 0x1014491835e852f 0x86c08a82b3052e) (w 0x249a14bcb7505f6 0x45415c8297000a 0x248c08a42978436 0x45614b87910436)) (q (w 0x86c09285bd0d55 0x1eaa17dc115052f 0x9c444c879905f2 0x18bc1888aa10dd2) (w 0xacc10d85bd024a 0x67407c8704867f 0x1ddc652825b0dd2 0x16f407e841b0e96))) (q (q (w 0x3e609282b3013e 0x49415987790d95 0xbec19f80f90b7a 0x1c7a07cc21b022a) (w 0x86c07c82fb8b7a 0x3e609281150572 0x2b3219fc8850bf1 0x5643c582f5064a)) (q (w 0x1b8444c85f90f0e 0x1d9c351875701c2 0x76c37040e18e86 0xcfc3c680e1080a) (w 0x1d9c15d82bd0436 0x3e415986a30e86 0x3843bc86c281c3 0xae408a80f90e2e)))) (q (q (q (w 0x267c43740e18566 0x86c257856b024a 0x1abc34f869b01c2 0x138411840f9855a) (w 0x1d3c65286ed080a 0x2d5454387630efe 0x1208acb75013e 0x3e410d81151266)) (q (w 0x8c61aa8900822b 0x25541188c690d9d 0x89417e8168855b 0xbbc0f8806b13d2) (w 0x20bc0b4c59905da 0x1d8a17ec1250ad6 0x2264202879d031a 0x636376827116ea))) (q (q (w 0x1c240e184e10211 0xed40168913007e 0x63416c82db00b2 0x1bb4138817d16ea) (w 0xbf436782ed0402 0x38410d84af055a 0x1c8a07cc11501f2 0x1662084c7dd0462)) (q (w 0xbf4391857711be 0x3e41c882ed0212 0x454070821b095e 0x1c7a084c29701f3) (w 0x32944aa81158a32 0x1eaa0c6c74b0fba 0x5240ce855b0eaa 0xbbc12d825502b2))))) (q (q (q (q (w 0x4941c8809f05da 0xbe431087988387 0x9c410d862f0656 0x27c2118c1250dd2) (w 0xee443681110716 0x2b405e80890f32 0x106c019883901d2 0x1d2c1c884af0462)) (q (w 0x1b2c0be86e904e2 0x70c3d5821b024a 0x4241c8857d031a 0x426070812501f2) (w 0x4220c6c09f04b5 0x3e607c821b0b7a 0x42626383750799 0x76a0e1c5bd0dd1))) (q (q (w 0x138418f41db81f2 0x2fdc1028cbc8463 0x1d9c0ce82ed05de 0x31f43c542978e86) (w 0x7b40f885990b3a 0xbbc0ac81490c56 0x1d9c3a188dd05da 0x3e407081db052e)) (q (w 0x1e442b5899e82b3 0x5643b380e1095e 0x21820edc0f90436 0x86c25782ed043a) (w 0x76e0ed80f901c2 0x5a206ac0f901a9 0x86c25780d5164a 0x15ac0ed815901c2)))) (q (q (q (w 0x167206ac0f90f22 0xbb41068617139e 0x86c3b380e1095e 0x12bc43080f902b2) (w 0x35607c821b01aa 0x386050819b04b5 0xe3443341598f9e 0x545824169813e)) (q (w 0x166c4f98a8483b7 0x28bc0e142978b32 0xbea0e1ca79024a 0x5a431642ad92ee) (w 0x33415d8067044a 0x55404b82ef05ea 0x16f45994169824a 0x29e409281c902d2))) (q (q (w 0x32720b4c1c30352 0x1c144d289a714ae 0xaec092874b0eee 0x70e0b48a790b7a) (w 0x1c144d282050bc9 0x5342de81250e96 0xe4417682ef00d6 0xab453c81690386)) (q (w 0x297a0b4ca79024a 0x12bc0888a8d0c62 0x280c15d82bd14f2 0x115c17a80cd00ce) (w 0x15ac3bf41c39202 0x26c0e142ad93ce 0x22220e1c169055a 0x207c2af82d99642)))))) (q (q (q (q (q (w 0x19cc2cb8a050772 0x297c52b851d09d2 0x70c0af809b1406 0x5a41568a79095e) (w 0x11142b582bb057a 0x70e439890108ae 0x236a17cc09b14bd 0x295c17a82fb80ce)) (q (w 0x219c00982d91622 0x1d3c04d888912ae 0x70c17ec169055a 0xbf454382bd0576) (w 0xbe20e1c2bd0576 0x111422b81f109d2 0x15ac48088730b32 0xbb40358169055a))) (q (q (w 0xbe60e182ef029a 0x8241028111052d 0xbe43a782fd0136 0xbbc0358155029a) (w 0x12bc09281c305da 0x4960b482ad14f2 0x1f220b4c45703b1 0x142c2c441c396f6)) (q (w 0x18c4404845703b3 0x14442c4429796f6 0xbe602382c4855b 0xab217ec1fb0a89) (w 0x148432742ad88ae 0xd7e0af8a58863f 0x160a1c2c1231469 0x156c4448867098a)))) (q (q (q (w 0x2f1a1c3c09b04aa 0xe2414f838b8fc6 0x27e451087b70e16 0x222443380130616) (w 0x10f422b84590da2 0x26c3a8878311fe 0xe26092894b0f52 0xe3636784770f4d)) (q (w 0x9a21c8c3250ec5 0x2f4c1b240c18182 0x12f429089688757 0xe9c25f43b58a8e) (w 0x101e5a2858e880b 0xf440f784c505f9 0x157444b8889070a 0x1dfc04d8c0704aa))) (q (q (w 0x236a205c3870e9e 0x92c0f7838516ce 0x58c20ec25505ea 0x26c092840b0f4e) (w 0x1072205c3870efe 0x31a20ec09b024a 0x1116159809b137a 0x24fa22fc5790abd)) (q (w 0x135c3d044778546 0x92c44181fb03ee 0x53404d876f04aa 0x494222816302be) (w 0xd92205c40b0b4e 0x58c20e436786ce 0x12b615186d0888b 0x49420587830889))))) (q (q (q (q (w 0x163c0aa84ac888b 0x92c21e841d0e4a 0x1ef43c18255119e 0x26c09283870816) (w 0x286417582fc895b 0xb64222841d14ae 0x1ef43c1825510ce 0x4942058751070e)) (q (w 0xb6625684f30136 0xbb41568b7b154d 0x5a45bd8a9285fb 0x102e17782ed029a) (w 0x29bc0a68209052d 0xf4214bc2ef05da 0xb64205441d841a 0x1116018834e8817))) (q (q (w 0x834177814d07a1 0xb642d887b505da 0x1e9a1e8c74f0efe 0xb641c383d10fae) (w 0xf4616c82ee870f 0xf42256c44b1089 0x1f5c50b451982c6 0x1f5c16c899a8a3f)) (q (w 0xb641c385a70a3e 0x147e0aa83d0870f 0xb641e8814d05f9 0x4941c387510f06) (w 0x13cc3e2805885fb 0xe242c181e905b6 0x57c38587250c56 0x92c100840b029a)))) (q (q (q (w 0xbb41e882fd0ab6 0x1e0c16c81a912ae 0x49428f86d10ea2 0xb6414b42db870e) (w 0x4941c387510f06 0x4941c382db0dde 0x53420e8a18852f 0x1e0c16c82ed07a2)) (q (w 0x146414b87bd0ea2 0x2d02092c125070e 0x6843e742978952 0x106020870a85b3) (w 0x95416dc08b0f9d 0x156c22888b305fb 0x15bc59c85830b12 0x2d6412a80990b06))) (q (q (w 0xbf633d82fc870f 0xe26459856f1651 0xf463838b6d0f71 0xf4448685051805) (w 0x1ddc1c343d18e0e 0x1e9a1c3c7b50e96 0x102e1e885ad16da 0x16ac2058785070d)) (q (w 0x14143da438787a2 0xf441c385ab0a1a 0x2cdc1398ae8870f 0x18940d284d88817) (w 0x14a4291830f0caa 0xc9447c8543098e 0x1bd4381840b0dfe 0x16b438083a30df2)))))))) (q (q (q (q (q (q (q (w 0x16ac3828b070dee 0x9cc5d286d304e6 0x4941e886d30dfa 0x1c1428083870186) (w 0xf441c387090b56 0xfba1c3c3d10b46 0x2cba1e8c0ad0916 0xb6a205c80704e6)) (q (w 0x15c460a42db8132 0x1ee436681e30e42 0x40c22d803c883b 0x175c09385f5020a) (w 0x884126800b1106 0x96c12a80c5041a 0x1d3401ec09505ea 0x72414087b90ef6))) (q (q (w 0xfec25283f5015a 0x1c84092878f0b22 0x31620e80950fb2 0x1f6401e897f05e9) (w 0x1d343dc81c9012a 0x1074062879b0ef6 0x164425785b117fe 0x19c4250403d870e)) (q (w 0x21425f860d084a 0x3012062c06f0172 0x1dec3ec80990116 0x1ee42b887a50e9a) (w 0xf436681e30e42 0xf942af4105870e 0x1e945b88104883b 0x1f6201ec7b9007a)))) (q (q (q (w 0xad452b810585b6 0x55436681e30e42 0xe1c3a6877b007a 0x1c8216dc2ef007b) (w 0x55436681e314c2 0x16442578bff05b6 0xf444987b9070e 0xb6e28d8bd0807b)) (q (w 0x31fc252c2a1127d 0xf841fe831c8a33 0x1b341cb8bd31086 0x15f428c8089012a) (w 0x21d228cc1250f1e 0x1b041ca82db0a6e 0x31fc16e82a1109e 0xe1c2d281250f1e))) (q (q (w 0x4e4540451f807a 0x63e0c78059022e 0x63c01f823703b9 0xaac2c782db052e) (w 0x22404a86cd072e 0x15f42d385190a3e 0xba406186eb007a 0x155201ec387024a)) (q (w 0x9cc2d6878902c6 0x63e01e81250dc2 0x2cec2458b37155d 0x30c139840a872f) (w 0x16220c7c03d031e 0x78c359840b88aa 0x16b437285ab0cce 0x63c376803d070e))))) (q (q (q (q (w 0x14662d5803c870f 0x15c428c887f0dd1 0x63c37683870e42 0x1f2201ec03d0b46) (w 0x12ec04c808b0882 0x58c097838506d6 0x17940828882870f 0x8143eb8b39070e)) (q (w 0x4160b182f5042a 0xe1e183830907d9 0x146617e819b1629 0x14ca28fc0830abd) (w 0x131a1c9c3930d0e 0x48c5fa453786e2 0x65c53d89aa8aab 0x1ef403b873a8beb))) (q (q (w 0x20d2310c2dd058e 0x139c2c1462f841e 0x139e2b587691656 0x1dc38385bb0de5) (w 0x166c15982908c97 0x118433585e30ae6 0x2f6c24584bb06d6 0x163c4bc842301ea)) (q (w 0x1bd461586f10546 0x3f40b1857d0df2 0xb12326c6fd08fe 0x147431b85850ae2) (w 0x58c25d812f1422 0x18de1ff88328a3b 0x1ca232bcb391651 0x7bc56746719812)))) (q (q (q (w 0x1662339c5970b3a 0x7d615f828703ea 0x254397847f0d71 0x49435846878136) (w 0x1812360c0770f26 0x1f6447581a10a3e 0x92c2b889470f9a 0x2edc28f87ce8db7)) (q (w 0x1be60478a0a8a3f 0x1be43e4863b17c5 0x9540d0851f0ade 0x1a54318869f04a6) (w 0x1a6c36d869716da 0x216c22a8a0a8a3f 0x1b6c34a86970a3e 0x147e353869b16da))) (q (q (w 0x1be62c484511165 0x223c34a47139672 0x166a3aac693054e 0x4a616082890252) (w 0x20a2160cc3106c9 0x166417688730a7a 0x1cb23adc56b11ee 0x196a396c25b0112)) (q (w 0x13ec2c047678c7e 0x20bc5c3477b8ada 0x26ea3bfcb7d0de6 0x1e6e1ee846b08fa) (w 0x1e6c3d2c08904a9 0x202a3cdc70d0496 0x78c004879b0ace 0x2e142d58b7d001a)))))) (q (q (q (q (q (w 0x2e1c28a877f0e6e 0x1cf228acb7d1436 0x168c0044567801a 0x1e6e3e6870c8eff) (w 0x1f0e01081610195 0x100e1ff84030acd 0x1f162dc85a30acd 0x2f613a80bd1075)) (q (w 0x25438682a30d71 0x1f4e129825b0496 0x100c3ffcc090e61 0x159c20987290a2a) (w 0x2c42201c4af0b22 0x290c3794803801e 0x13c403f895a9017 0x3c43282890b32))) (q (q (w 0x2ed459a44f183ea 0x20561e083bf1532 0x25b240fc55f13a2 0x4f2414c0bb05a2) (w 0x2dec459413d8872 0x1ce2156cb39055a 0x109c2af44398a2a 0x160c1ba8651105b)) (q (w 0x15c4125882b0c62 0x20d612589571067 0x2db43cdcbcb0f35 0x70a41bc1970e76) (w 0x22c5e441c383fa 0x12fc03781b69073 0x1452420c161003e 0xfa417648459146)))) (q (q (q (w 0x2c521f4c9a705de 0x20e41f4885785b2 0x19c17a485986be 0x5542fc8865819a) (w 0xb64589486f812a 0x21f62b58875976e 0x306415180f503c9 0x20e443e87af03cb)) (q (w 0x1eac15c871d0566 0xaec43786c910b2 0x224e3a48773057a 0x165c29888570d05) (w 0x18c42858651084a 0x1ebc2b588731202 0x21bc44987a10b7a 0x1dcc3a488590f56))) (q (q (w 0xaec15e8839024a 0xaec497825a90b3 0x25445f82f5057a 0x78c38e486f82aa) (w 0x216c0448b309127 0x65c129825b1542 0x142c03988b2915b 0x1dcc3a484590b12)) (q (w 0x1e2a464cb2b0c62 0x2f32464c8c9115a 0x6c40db812303ee 0x1d4c2c148df85da) (w 0xcbc3e847538b0a 0x16ec2dc877e8fa3 0x1c74612897c91c3 0x22405287d90d92))))) (q (q (q (q (w 0x24b4381851b0fa2 0x1b9a3e8c4f30746 0x13cc36e48f18eea 0x163c3e8875d082a) (w 0x316a36ec7ab0e6a 0x9823e8c2710faa 0x1f4411b876d8eda 0x65c373492384e2)) (q (w 0x1f3423b871c924f 0x87445d86c9124e 0x249e37387ab0f42 0x3e2464c8c90d91) (w 0x52c25d40f9824a 0x24be09783ea925b 0x24ce2b784410b01 0x4ac033800b1515))) (q (q (w 0x31c06682ef05ea 0x25824a3c25b02c6 0x1aa43ec871d05ba 0x1d243b98089128e) (w 0x78c0ce870292b7 0xc84571825c92c3 0x7bc3e886e71646 0x22ec0ae897d0402)) (q (w 0x256c3cb89610d92 0x157438e89470d52 0x22412a87d904b6 0x30f24adc7730e92) (w 0x1b9c0398b5708aa 0x25f40ae874916d2 0x1b9a4b4c6c91176 0x1f3410081970fa2)))) (q (q (q (w 0x7f43e7496f8e3a 0x1f643e6800f0e92 0x1ebc2b8855e92ff 0x25fc05185a50106) (w 0xbd40a88bcf0c0e 0x1f643e6800f12de 0x30c3b9871d0496 0x1c0a4b7c96901fa)) (q (w 0x216c21e8c4916da 0x25bc61e896104a6 0x30f24adc95b12d2 0x1dcc3a48cb3020a) (w 0x17924b0c6a90f62 0x3124b4c62b075a 0x19c06580c5883a 0x15c40828969010a))) (q (q (w 0x92c4fe85a50f5e 0x7bc36489610e3a 0x251c17782f5012a 0x256c35481631072) (w 0x14e43b987490f62 0x1aa442c87d6883b 0x12bc20e85910012 0x2c8c0d5441d85d2)) (q (w 0x195e28c86568357 0xf72146c24b0519 0xb1c5fc48598802 0x20bc381495b8536) (w 0xaa415287af12c3 0x212406e496f97f2 0x15dc4b7826b0566 0x256c2d9871d0f62))))))) (q (q (q (q (q (q (w 0x37620e87350486 0x23ac121c5bf0f5d 0x21c2475c41d0e6a 0xdac6378c8d0662) (w 0x52c09584bd0f82 0x212454a8bef1102 0x90a095c4931992 0x1e5c475812b0ad6)) (q (w 0x14e43b9874918f2 0x374364841d0e6a 0xcc41f40dd8eba 0x1cd413588108257) (w 0x16cc3d880dd083a 0x21d206ec41d0e6a 0x1ec4121c56b1072 0x1aa42df85b30f5e))) (q (q (w 0x1cd43b9874901ba 0x1f3444940dd883a 0x2db45b787030d92 0x1b9c0cb85bf0f5e) (w 0x1d2420e873501ba 0x28dc44140dd8ee6 0x22fc437835f041a 0x1eac3b9874905ea)) (q (w 0x1eaa1b5c15701ba 0x107622a80dd152e 0xa8414782c70db9 0x22406e81370f5e) (w 0x4de0f180a70d92 0x2ec067822f1785 0x2460e82c704be 0x26a43738271172a)))) (q (q (q (w 0x1c0c04480dd095e 0x30e439a40cf826e 0x1c0c06786a90f0a 0x33e06e87ab026e) (w 0x1ebc2848b5904a9 0x1eac09b8703019e 0x1c72067c08901ba 0x1dfa067c0cf0396)) (q (w 0x141c3d541378b76 0x16bc3d8856b01ba 0x49439a85bb0f5e 0x72e067878b0d52) (w 0x1b223bfc44d1291 0x11342ee481183c6 0x4dc3d780890bbb 0x2f143cb4137895e))) (q (q (w 0x1e2c09b81ca907f 0x8644c64137819e 0x12dc0fd85468397 0x1efc46781231106) (w 0x2e2417a8a79188a 0x1c0c25787730e6a 0x1c0a43ac0dd0f56 0x259a475c08917d6)) (q (w 0xf4e29283d30896 0x125c55f814712e5 0x864373827707a6 0x150c1008213040e) (w 0x27143b987490a92 0xe8c2ee87af053a 0x2afa4a4c0dd0f56 0x1aa41e9814f092e))))) (q (q (q (q (w 0x150c4a482070432 0x1dcc3a483a30a92 0x81e06e87ab138a 0x218c2b98aa90f91) (w 0x196406680af0b36 0x27140a78497146e 0x259c33985448433 0x72e02481ca87a7)) (q (w 0x233a1e9ca0f07a5 0x17924a4c5430962 0xf4c4a4852b134a 0x8664e282190396) (w 0x72c1e98493107d 0x1eac10c86a9138a 0x72e3a4877301ba 0x190c1948cb5107d))) (q (q (w 0x19842b989e2907f 0x72c24b8a0f107e 0x238c10382190d52 0x1ebc2d4829d0f62) (w 0x23ac38e88750bba 0x1dcc3a48703138a 0x1e2c06e87ab0112 0x113c49641cb819e)) (q (w 0x86616c88b2840f 0x125c38e82071021 0x33c3c581cb13c2 0xf4c15388e2840f) (w 0x12f422683a70f5e 0x72c3b987490976 0x16440068089138a 0x33c3c58207095e)))) (q (q (q (w 0x151a1e9c0dd0f56 0x165c33988d5096e 0xacc34644b792ce 0x78c38e85770b36) (w 0x56c36445dd854a 0x22cc2fa86e70bba 0x1aa44c6854709d2 0x1240b083a7010a)) (q (w 0x283c1e98147096e 0x27140e587730e92 0x1e2c04480dd0f56 0x33c2578591001a) (w 0xdcc4c643d3840e 0x166429589670446 0x1ebc153868d0566 0x1dcc3a486e710f2))) (q (q (w 0x29e40e480dd0f56 0x72c0ad89af095e 0x12bc2c8800d138a 0xf5446a8147040e) (w 0xf4c25983cf0aba 0x1e2c09b87ad0112 0xdcc5394137819e 0x1ac4c6854709d2)) (q (w 0x78c38e89df126e 0x1d2435481370d92 0x29e44e281cb0ee6 0x186425a8207095e) (w 0x2241e984b307aa 0x33c3c580dd0f56 0x12cc1e7855d12ae 0x33c3c5808907a6)))))) (q (q (q (q (q (w 0x56e16c89c6826f 0x133445983171355 0xf563b98749138e 0x177c4c680670445) (w 0x277c44686a9019a 0x9ac5eb871d0496 0x3743d587730e92 0x12bc53c8089138a)) (q (w 0x19641ea81970dce 0xf4c2498797026e 0x12bc2c8800d040e 0x1eac4e281cb0392) (w 0x33c3c5808901ba 0x33c63c80a8826f 0x4942d48734840f 0xf4c49186a887a7))) (q (q (w 0x1e5c1dc88d70f5e 0x1e2c0e58089040e 0x4de09b87b1019e 0x33c3c580890285) (w 0x1c72067c1370dce 0x33c36481e313ea 0x72c04481370dce 0x219c009825a819f)) (q (w 0xb43b641378142 0x4bc40441cb84e2 0xbac45a8abf0882 0xf1c4154207841a) (w 0x1c0a1e3c2b7056a 0x13cc282858f054e 0x1c0c15388a8896f 0x177625b84cb033a)))) (q (q (q (w 0x1f0416c89d9098d 0x1cd40ae8b4b099a 0xf6c564830b0bba 0x10743d787730e92) (w 0x177606e87ab019e 0x2afc10684950bf1 0x17d60ae88bb188a 0x52c4b386730a8d)) (q (w 0x124c22984bd1992 0x52e1d1893907e6 0x1cd40a585a90f61 0x177420a875d0bea) (w 0x21643cb87730e92 0x1eac067841d0f5e 0x2b7c445414b81ba 0x146c2eec36507e7))) (q (q (w 0x13242c7819d0e06 0xdac39a84b7053a 0x1aa404a8a9b0e3a 0x10743d787ab0296) (w 0x20220a5c0cf01ba 0x1e2a0adc5e502b6 0x29320a5c14b16c2 0x1eba1b5c44d0a02)) (q (w 0x1eac04d836b07a6 0x1c0a1b5c7b101ba 0x238c48643d39246 0x3742578926883b) (w 0x10741e944b78f62 0x1cd425b86a90f62 0x267438e436b86d6 0xdac15582a30e06))))) (q (q (q (q (w 0x1ec42d4814b0d92 0xf4e2268a9686d7 0x32cc1598c3f0e39 0x94438186e717ba) (w 0x1076075819d032e 0xf242a987cb0799 0x3ac219841d138e 0x284354817b022e)) (q (w 0x1dcc3a4809b0126 0x164400682a9019e 0x1b241e2836b095e 0x1eac1e987af0296) (w 0xc541ea40eb81ba 0x3743d589c5099a 0xcc20480e887ab 0xbea204c17b04ee))) (q (q (w 0x93c0ad898d02c2 0xbee2bb89df13c2 0xee435484090f2d 0x212c38e88b905f6) (w 0xc44262875d06ca 0x33c3d587730e92 0x1b9c11a88bd01ba 0xaa40ce8703032e)) (q (w 0xf142578591001a 0xbee0a586c90f5e 0xbec2638823153d 0x6844e287730e92) (w 0x1ebc1b580eb07aa 0x191c06e87ab07a6 0x1c0a075c0dd0f56 0x1eac27985050902)))) (q (q (q (w 0xbee0a586c901ba 0x224a1b5cb09098d 0x2db4381887f0ae2 0x3743d5814b0d92) (w 0x1ebc06e86dc87ab 0x1026075878b07aa 0x15540978abf0055 0x7bc2ed8b110bda)) (q (w 0x58c3eb8a3f1072 0x1cd443b84090d52 0x3743d587730e92 0x1c0c15581a1032e) (w 0x1ebc0a586c9033a 0x22f42ee440987aa 0x1b9c1558409046a 0x33c0ce81970e06))) (q (q (w 0x3ac3c5814b0d92 0x33e26483d50f5e 0x1ebc07582fb0f15 0x2daa067c0cf07aa) (w 0xb2414740eb832e 0xde01b86c88297 0x1eac067843d152d 0x122406740dd81ba)) (q (w 0x13c217dc0dd0f5e 0x23b401b43d58aee 0x3743d782fb0f16 0x5ca01bc0cf087a) (w 0xa9c34780cf909e 0xc0c133878081bb 0x209c3d8417384da 0x17042e485b50f5e))))))))) (q (q (q (q (q (q (q (q (w 0x102601b87a105f7 0x1e2c35481250e6a 0x12de15c83d4883b 0xacc0aa87790d91) (w 0x1aa410b87bf05ea 0xdc3d085bd0f56 0x212a2eec4090e6a 0xe5428d83650542)) (q (w 0x191e01b87a108e2 0x237456d82bd067d 0x1c0c32386c902aa 0x1aa43b987490bba) (w 0x16f43d585a70f62 0x102439a80370f42 0x1efc278433f883a 0x1f643e682b90aee))) (q (q (w 0x1eac19f871d0496 0x1d242d385bd0f62 0x102439a80370f42 0x95404a8832867f) (w 0xf1435487730e92 0x1ebc20e80370496 0x160c3d74409867e 0x112447f441d867e)) (q (w 0x20e412d81a10f92 0x112604a84fb0a16 0x143438181e30d92 0x1aa43b98749083a) (w 0x102438e833f0f5e 0x1b243f08cb2867f 0xcfc2ad8255012a 0xcfe204871d0d52)))) (q (q (q (w 0x1ebc204c8ad0dcd 0x1f6427887cc883b 0xae42bb824b0e92 0xdc2d387a089e3) (w 0x1c744ce84f10f62 0x3542d387b089e3 0xcfc06180370f42 0x16f45b987aa8bbb)) (q (w 0x23c2339c0370f42 0x1b242d387b1194a 0x1e843b987490c8e 0x19cc381833f006e) (w 0x1d6a278c5dd09e2 0x1ec427887af0e92 0x177614782b305ba 0x23c427888c90f5d))) (q (q (w 0x13c42ee82b1067e 0x17760f182b185d2 0x152409181fb0329 0x14243df82f50a8a) (w 0xcfc15880fd0186 0x1c0c1748b89006e 0x1eac27887af0bba 0x156c1aa8584832b)) (q (w 0x16c43d0435584a6 0x25820cac195006e 0xac40ca87b103c6 0x1e2a0cac4f10f5e) (w 0x1ebc0ca871d12c6 0x13c420e42b189e2 0x21fc3d5441d8562 0xcc63c832d102e))))) (q (q (q (q (w 0x65438e8571083a 0xac420884f10f5e 0x107619f80370f42 0x31e427d881f0f2d) (w 0x92c19f87730b06 0x1ebc0ca871d0ae2 0x102420e875d09e2 0x65627887af0562)) (q (w 0x1e840ca82fb0e69 0x2645554037806e 0x132400984c6832b 0xbee2a685a08563) (w 0x111219fc56b0cad 0x18ea1d9c4e10766 0x16142c481950ade 0x1026318883910b6))) (q (q (w 0x12ea20ec0951571 0xbb2222c49713d2 0x27f440182b5040a 0x13c6125825304aa) (w 0x20ac0e6842b09fd 0x29b20e6c5710b06 0x1cda215c4f1042a 0xf62278c71f00a6)) (q (w 0x4ea1bfc37f0706 0x904489413b83c6 0xe0e5eb871e8483 0x1aac03b803d0f6d) (w 0x158413c827d0e6e 0x1dc5c244ff8352 0x2cdc2b087b70ad2 0x2df2284c4ff1676)))) (q (q (q (w 0x1aac2848591031e 0x2cdc0d48561157a 0x254a0c7c4ff1676 0x14262b088b700ee) (w 0x1e9c53c84a50f51 0x31840278c6a894b 0x15361388ba118b6 0x15322eec0bb00b1)) (q (w 0x27c37286c70556 0x1c6c3ec87dd0112 0x1a9c5b98701094a 0x29e450c87a9024a) (w 0x2662252c7a70f12 0x9dc5e2871b0bd2 0xbdc133822e8bd3 0x37438d426784ee))) (q (q (w 0xee45b988b90e02 0xdc3c485e90f2a 0x1ccc3d38813140e 0x2e7438d45e9894a) (w 0x17a4353826b12ee 0x129439987890dca 0x1e9c61c871a8bd3 0x44a323c4a50e66)) (q (w 0x23d401f858b021e 0x217c0b982f7059e 0x26c04f86a70d8e 0xa9c0cb82570112) (w 0x191c125888f0e02 0x1e9c25287330bd2 0x24fc38d410f8f12 0xc2c44580890fb2)))))) (q (q (q (q (q (w 0x13cc28d8365098e 0xba42e9858d1852 0x7cc0e942f78f46 0x162e5b987a2894b) (w 0x163a2c6c2b511f5 0x52417745e98912 0x23ea323c2b70293 0x3c44282ed041a)) (q (w 0x23c323858d0c8e 0x1c6c3ec87cd001e 0x1b1c44285e90542 0x1e8c2c587010902) (w 0x43c28487a705ee 0x162e28b848085ef 0xba40048a9b0d4d 0xad45a782ec8b1b))) (q (q (w 0x1632339c6470bf2 0x162c363871b0b4a 0x162c24483948b17 0xc04380458b8a2e) (w 0x163635380950b16 0xba42c685a50011 0xc0424684cc8b1b 0x1634363847f033a)) (q (w 0x1e9c17b858b0e02 0xa8c3fa42f7821e 0x26dc15385e88b17 0x6ec1a584e48b1b) (w 0x2b7c1ec826b0372 0x163c27982350b7e 0x12242c686e5054e 0x1e9c08785090e66)))) (q (q (q (w 0x30a4503410f85ee 0x43c17b87330f4e 0xbde18a84c6821f 0x1622244c1a90079) (w 0x7ec299450988b2 0x1c045b6810e8b1b 0xc643b383a88bd3 0x11242c143a986d2)) (q (w 0x1b1c04a82550ab6 0x1126087876f0e8e 0x20e420483710c79 0x4945c081a1098e) (w 0x78c2f444098a02 0x1aa441a871a8d53 0x3f4087876f0e8e 0x310408744498892))) (q (q (w 0xba415781de8d53 0x17a411c810f0afa 0x43c2b8858309e6 0x258c41942af8e36) (w 0x1d1c15780fd0d93 0x1aa4087871b0ede 0x2e54087871b0ae2 0xba422486a70012)) (q (w 0xabe22486a704e2 0xb3a224c459152d 0x9ac18146a7807e 0xa9411a84828d53) (w 0x1f1c2f482af0e66 0x3662f480d9021e 0x120e5d0884700b1 0x1ea408784f310e5))))) (q (q (q (q (w 0x8d414c8bf303be 0xabe2f482af0e66 0x142c27d809d00ad 0x92c2b8858304aa) (w 0x1b1c087876f0e8e 0x15e157871b01b2 0x135445981f916b5 0x1faa06cca5b09b2)) (q (w 0x28464242af8a9e 0x29a2a7c64512f6 0xbbc113464581fa 0x27ac02580470aaa) (w 0x295c11346c78196 0x264a113c06b0c5a 0x1d1c3e6871b16de 0x65c2f4810f0ede))) (q (q (w 0x1ac202bc0570dca 0x90a087cb7115ee 0x1aec02b86910d7e 0x2402b810f0da2) (w 0x1e6c3188218821f 0x2404439844106ea 0x1a642b586571072 0x1cf439580570e4e)) (q (w 0x21ca121c009021e 0x1f5c48082bd067a 0x1040b18a1105ea 0x85c5778c45078e) (w 0x284417a87d7021e 0xcf602b824302c6 0x43c15b81050081 0x90c0b18a110fae)))) (q (q (q (w 0x92c06243c780ae 0x32c0f187250ae2 0x1c2c4b4808500ce 0xbd43eb81ef021e) (w 0x90c0b18a111072 0x4141e3833d00ae 0x15c12181631422 0xcfc37d8968818b)) (q (w 0x26419e80c5057a 0xbd43eb81ef128e 0x90c0b18a111072 0x78c37a40c580ae) (w 0x1d4445c870f16da 0x31608780c50612 0x11042288ab3154d 0x31428f41059202))) (q (q (w 0x66c32940c58012 0x2b3c2968bf7152a 0x1a5410a88090bca 0x7bc21e8453114e) (w 0x25f445d8ab306de 0x15840ae84311696 0x3143578a79006e 0x1a7c3588c2b0d2e)) (q (w 0x43e00480570d36 0x229c2c7884d0d29 0x43c348847f0546 0x1ac410d8c2b0d2e) (w 0x158434d86af0d3e 0x43e02b80c50012 0x28444a380991621 0x86e0b182f5042a))))))) (q (q (q (q (q (q (w 0x1932121c5950975 0x43c09285611496 0x11fc2b08c3b00ae 0x7943a5433d801a) (w 0xacc0f7821b0e1e 0x1e1455987d705ea 0x43c0b18abb067a 0x2d1c1c541e580ae)) (q (w 0xbbc39282b30546 0x28443c2842b0f6e 0x7943a8805702c6 0x30ec385433d821e) (w 0x7943c9847f067a 0x79608781250ac2 0x2aec19ecc690e45 0x15c08781630f7a))) (q (q (w 0x86a19fc0c503ca 0x2acc3eb82f503de 0x1ef43a7833f0437 0x43c0b180c503ca) (w 0x1d3c43741e580ae 0x58c10d433f8d9e 0x1ad41b188a68437 0x158443786b70436)) (q (w 0x28440f2833f1576 0x43c00680c502c6 0x19c5f4400d80ae 0x107404a83e3019a) (w 0x7bc00686bb19be 0x2acc3eb82f51072 0x15c08781631422 0x2544a3400d83ca)))) (q (q (q (w 0x79400686d10ea2 0x15c08781631422 0x43e1c28b7e801b 0x21245a18bef1101) (w 0x2c08789eb0926 0x954066825b0ab6 0x107454d809502ae 0x674379400b9072)) (q (w 0x96c125870d114e 0x1ae423f856104aa 0x1a6439e87270016 0x159c02b80090e56) (w 0x43e062800d0e76 0x13cc5228c31099d 0x1f4c2e987f50a72 0x2c35c856104a2))) (q (q (w 0x1cac34c873d0e4e 0x1cec2b380570012 0x43c04480c5001a 0x67464f86f2821f) (w 0x2c35c847f0ac2 0x1cec2b3872b0e4e 0x1cf40878253018a 0x2402b800d0d32)) (q (w 0x1ae408782531756 0x1cec393872b0016 0x3434c873d018a 0x159a006c00900ae) (w 0x100c0d740c5868a 0x163c4258a42821f 0x211403a41af88fe 0x14544ba867080eb))))) (q (q (q (q (w 0x79402e873083cb 0x1ce42b388450dae 0x1ca202ec73d001a 0x17420983ff0ffe) (w 0x1cf406286f300bb 0x159c00687390a2a 0x159c02e873c818b 0x17600687390a2a)) (q (w 0x15c02e810f1015 0x3439c873d0012 0x1bca02ec0c50ace 0x17415181af00ea) (w 0x3439c85150ace 0x2a6c34c405d8afa 0x104c33840758d72 0x1f62062c7310a2a))) (q (q (w 0x31623f80c515ce 0x3141ff87a51085 0x174390824b00ea 0x3439c80090ace) (w 0x14e42e8405d8e7a 0x17400687390a2a 0x1d657d87bc80bb 0x3352062c50d068d)) (q (w 0xc9428c85e50166 0x1e7a087c215040a 0x1bbc26f810f0c6e 0x1ac43c18057041e) (w 0x1ac402b8a3f0ea2 0xe7c22884be821f 0x1ac451f8056835f 0x3402e80770012)))) (q (q (q (w 0x110441c87c883cb 0x6bc3a887831776 0xbf4316433f82c6 0x2d3c3a8833f044a) (w 0x14e402b81970342 0x1eec2be85d1021e 0x1dc00486c10d62 0x18c40f2800d00ba)) (q (w 0x1b440628a30821f 0x1ac45b5805716e2 0x24006805d00ee 0xdd426340c5821e) (w 0x22d458e810f86e2 0x148c2a141e5957e 0x15a43cf81e509ea 0xcac35881630ea2))) (q (q (w 0x88402b83a3065e 0x1dc3dd86c1041a 0x15c358816305ea 0x1eec3de85b70f6e) (w 0x2400680c500ee 0x25d437740c580ba 0x1ac451f821d03cb 0x3143b2841300ae)) (q (w 0x1dc3dd80090d82 0x79217ec00d00ba 0x16dc3de841301d6 0x2436082fd0f6e) (w 0x1dc3dd80c50eca 0x1612075c00d00ba 0xeb42ad88b30882 0x9cc377819704a6)))))) (q (q (q (q (q (w 0x15c075850b09f6 0x2f843a886b10f06 0xbf43db85b70f7a 0x3143b280090d82) (w 0x3402e80770f76 0x365e98bc68013 0x2f7a004c009006d 0x18c437c405d81ea)) (q (w 0x3ae57d87b6818b 0x7963a587770cad 0x1bb217ecb8b0f19 0x155219fc7230fba) (w 0x2642f783458056 0x251c1c482071526 0x58c50882f50fae 0x81e622844108a2))) (q (q (w 0x15a1a3c38f1251 0x16ac004436f8b72 0xda1c5c5c30b8a 0x16e40044347868e) (w 0x15a1cfc5a30b76 0x16f400443ad8832 0x103402b40098b4a 0x100e2e08056878f)) (q (w 0x15a206c5ad00ad 0x103c02b41838306 0x10662da8056881f 0x15a215c5c700ad) (w 0x16f402b44318b4e 0x11c62388056899f 0x15a208c41100ad 0x11e402b45198b92)))) (q (q (q (w 0x6060c0805688f3 0x15a0bec17d00ad 0x16c402b447388e6 0x11d623a80568a3f) (w 0x15a237c46f00ad 0xebc02b44a38946 0xec61d88056875f 0x15a20dc41b00ad)) (q (w 0xfec02b44c18982 0x6260c4805687f7 0x15a231c46300ad 0x5dc02b446588ca) (w 0x5d60ba805682ef 0x15a0b8c17100ad 0x61c02b418b8316 0x15e2618056830f))) (q (q (w 0xeda255c4af0955 0x12bc2ea43b7895e 0x159e25785d28987 0x17422b4c4af0b95) (w 0x16fc00444af895e 0x169e2358bda8013 0x21e20c2c1850481 0x15dc094424185d2)) (q (w 0x7d62bb81f48253 0x227a1c7c38f17d1 0x11c41ee45ad85d2 0x16d61e280f88b63) (w 0x1bca2d8c4110b61 0xd322dbc695024a 0x124c4e4434d8762 0x16f62dd87c48b73))))) (q (q (q (q (w 0x1e3a2e0c2cf12d9 0xd1c3f745c3983e 0x17261a388828b8f 0x17922e5c3470c75) (w 0xd1c45945d1868e 0x1361a3804c8ba7 0x180a2eac3470bf5 0xd1c32a45e5868e)) (q (w 0x17ee1a386608bd3 0x17622f1c3470bc5 0xd1c1ae45d9868e 0x180e1a389dc86bb) (w 0x2c0231bc3470ca1 0xd1c404463b868e 0x19461a389a68c9b 0x26320b5c34702d5))) (q (q (w 0xd1c3f44655868e 0x19861a389b88caf 0xea338c3471531 0xd1c588403b868e) (w 0x1afe1a38b288d3f 0x2652360c34715a9 0xd1c5b746dd868e 0x1b9e1a38bb48dcb)) (q (w 0x2f3a37cc347176d 0xd1c11146fb868e 0x177e1a385de8447 0x30aa380c3471979) (w 0xd1c49b4703868e 0x1c761a388808e37 0x3292233c34708cd 0xd1c567472b868e)))) (q (q (q (w 0xc861a383208e67 0x18aa003c347000d 0xd1c2fc462b868e 0x185e1a386168bf3) (w 0x295a088c3470221 0xd1c5414735868e 0x1d261a38b0a8e8f 0x1f223aec34711b9)) (q (w 0xd1c2734767868e 0x1db61a3883489cf 0x27623b7c347103d 0xd1c1564773868e) (w 0x1c4e1a38712855b 0x20520e1c3470385 0xd1c4a34777868e 0x6ae1a381aa8ef3))) (q (q (w 0x56a2fac3470be9 0xd1c43e415b868e 0x7361a381cc8f07 0xfa23c2c34711bd) (w 0xd1c43743e9868e 0x1d4e1a387528f13 0x1022339c3470ce5 0xd1c3644409868e)) (q (w 0x3661a380d88d93 0x1372113c347044d 0xd1c10c44dd868e 0x4161a381048433) (w 0xe22005c3470015 0xd1c0624389868e 0x5ae032816a818b 0x174a1a3c7cf0ba1)))))))) (q (q (q (q (q (q (w 0x2f1a3c5c3190c7e 0x952237c46f08c6 0xb64126855f0106 0x161e2b885868f2b) (w 0x19921a9c3af06a5 0x162332c4610bb2 0x17a20bbc1770316 0x266401b418b8c62)) (q (w 0x67c18984cc8f2f 0x1e6e0c08058833f 0xa3414481f30ba9 0x157c04180ed0bb6) (w 0x1c0208fc24b023e 0x1f3a144cb990f9e 0x20e40f58735001e 0xbb417787cd0fb2))) (q (q (w 0x1742143c24b050e 0xa3616c873514b2 0x5e10f8017036d 0x123c4c385030ca9) (w 0xea42a441b7892e 0x86412945498996 0x162442d856d06e6 0x7f45bd85851212)) (q (w 0x5660fe81588cab 0x4e009801104b5 0xe4a06bc5fb01ad 0x4b40fc88710a76) (w 0x1354469886b066e 0xc4456289071196 0xcc5484337864a 0x2d2c10c453b89c2)))) (q (q (q (w 0x142c27d87a19656 0x1e843a886e48f47 0x1e863a884fb0a16 0x23c1b886e70c79) (w 0x95426385890a12 0x160c2ad856d0ade 0x13243d3c1a10a13 0x242b347a18f42)) (q (w 0x6660cc89808f53 0x2bca3d5c3150ecd 0x17642f547ad841a 0x36618780d88f5f) (w 0x94c2668ad30711 0x1ef21c4cb6b09f6 0x5ac06447b1873e 0x1b425c40c9818e))) (q (q (w 0x17c03184bc82d7 0xcc20a80e880bf 0x1f06274853080c7 0x1ae20b5c16b0975) (w 0x1dc438f47c5906e 0x24aa3b8c6cb0e0a 0x1e8c28447c98836 0x85410285d08a13)) (q (w 0x1c7c15087048f97 0x1f8a3e9c7d90602 0x153460b47e385ba 0xa043ec87cd0112) (w 0x1f3c3e586fa8fd3 0x11dc38f47eb81b6 0x2d8436587b7133a 0x1c7a23bc5b51432))))) (q (q (q (q (w 0x1c1415581e30fd2 0x28645b086cb08ee 0x49435585b50f6e 0x11dc4b187b488ef) (w 0x1ed44888b328fd3 0x1fa438f870508ee 0x1fbe22686548fd3 0x1fa40acc1590559)) (q (w 0xab63a584770f6a 0x1cc08084a50e01 0x255446181911352 0x4063a586e90c5e) (w 0x11de37281a10a11 0x11dc36586c910d1 0x12963a58b6d0e0a 0x5d60c3817500b1))) (q (q (w 0x13ec1c487950d7d 0xe262c284510b06 0x133218cc0130631 0x18fc22883190f2a) (w 0xab418cc6f90b0a 0x14263a584a50712 0x1b2c22a87a30b11 0x1c14129871f03c6)) (q (w 0x14245b6855b0ae2 0x2d5a252c74b094a 0x22ec4be808f05b2 0x25e2284c74b02ba) (w 0x1c1415587f507e6 0x15cc2bc82f88c5f 0x18b431a85e91692 0xb642f3844308a6)))) (q (q (q (w 0x25f4047850903de 0x1d2c31786cb1176 0x12943da82ad0f1a 0x95404482530342) (w 0x3ba17cc55b0fc2 0xd5c22981070506 0x2d24289804700c2 0xb64309862d0cfa)) (q (w 0x22ec4be808f03de 0x13ac24086cb02ba 0x95438282f909e6 0x1e343a587e104a6) (w 0x156c25287b5055a 0x25e43f1856680c3 0x1c14155871f0b16 0x2141f280ca81df))) (q (q (w 0xbd42f085fd00ce 0x58c41c855f023e 0xa043a5854d0d56 0x1fd44bc84230496) (w 0x1f6404487050556 0x158417486cb01de 0xab43c684a50f6a 0x1f343db86e90342)) (q (w 0x1b2c07787030fba 0x1e34174874b0ac2 0x3be25287b5055a 0x1aac3db87d10dd1) (w 0x1d2c54d87030fba 0x18407788bb0402 0x41c0f0871e820f 0x1c14077897d0566)))))) (q (q (q (q (q (w 0x18603084a50f6a 0x13243cc88cb16bd 0x190444c803709b6 0xacc2f386ab167e) (w 0x27404a88c303de 0x57445d897d0202 0xc040ce82ad0e96 0x3be03087e1049a)) (q (w 0x3bc36589190b15 0x1840ce899d0e3e 0x12943da82ad0f1a 0x1f6425b8a1880c3) (w 0x1843a5824b0f9a 0x305a077c4a50f6a 0xe5427984c90eea 0x1ed423880ef0e3e))) (q (q (w 0xab43c68705094a 0x1e24599410180c2 0x1ed4030874b1432 0x163a083c705094a) (w 0xae4143411f88e2 0x41c38f42818aee 0x3be08086ab01de 0xa8c3fa84f3121a)) (q (w 0xab43c684a50f6a 0x11c40ce872c8203 0x3bc156878d00c2 0x41e27984a50f6a) (w 0x81410a83850b91 0x2543c487f7117e 0x1e343a584110d56 0x1b2c0778061055a)))) (q (q (q (w 0x163a080c71f0202 0x11c408081070fa6 0x1e3425287b500c2 0x4042388ae7055a) (w 0x1ed403082ad0f1a 0x26740774101894a 0x14643d941018202 0xb4167894e820f)) (q (w 0x99e13882670372 0xa0e3e683d50fb1 0x1c443b2824b0572 0x1bdc11c87750fa2) (w 0x99c394873f16da 0x1f441228c5a855b 0xab40048762848b 0x13e43998c80855b))) (q (q (w 0xbd42a2836d00da 0x85c15d82bd0a8e 0x1c443ba86f70f7e 0x1d64293873f13a6) (w 0x1d7c133872918f2 0x13940df4217855a 0xab42b0827105f3 0x72e10b87650396)) (q (w 0x85e2bb82b9144d 0x2cfa156c4ed13a9 0x3e43c3435783f2 0x1f64156871886db) (w 0x39c071802d0112 0x97c15982ef028e 0x9c449842ad84e2 0x85c07f87d887cb))))) (q (q (w 0xf9463140ff9576 0xa2210bc27101d2 0x96c2ad824d0336 0x51c10b808904aa) (w 0x81415e85f8842f 0x85c17a82ef042a 0x1c643a287750dfe 0x1e7c15680bb01fe)) (w 0x85e1338731006e 0x104457b87a90f39 0xdb403b8561042e 0x85e13387310f3e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,12482723869),(3,2804112281281264459785),(4,2072817),(5,4685909880174259970073),(6,9372085520008555503742),(9,565253),(11,508929300297293829),(13,40134322102277),(14,900814489178906668),(27,102),(28,8117414157133615890445),(29,22971287808256118655918084),(30,1148483880039546905),(32,1144000625471078444),(34,1324118770499043368),(38,222654191878160),(41,12953551035),(42,68727060668445),(43,8191345279406278180960),(44,11678236816),(46,986392784549552285),(47,53332622319629),(48,1080930438539386945),(49,64382716314351885700243604),(52,62129654865929),(57,218257487634461),(58,1144052852273848361),(59,8523808833),(60,572010485097603104),(66,53332622581777),(70,50583239335955),(85,35737148137480),(87,382823562593116179),(94,1148554808607072409),(96,117660496150680),(98,14610384315711524388930),(100,237703832053142425012367704084),(103,869298094726193305),(105,25389877411823918099111940),(106,116556755902488),(107,311994743918519654298616873006),(108,279805582039093753356506120232),(109,53330676506655),(110,1139516821147590809),(112,5704622085),(114,307042983687591156904517713964),(117,1144046255204180009),(118,27203266046670269887692804),(119,1080930438539124780),(123,986394433884217503),(124,116556756066369),(127,69823350923293),(128,131949516423233),(130,38388006895668355785957421),(131,1116998818513944672),(132,46734747738180),(135,761933),(136,38387933104198906747781140),(138,1080925487112749084),(143,1139540462392541280),(146,5704785945),(148,69822948196383),(149,8892235968219987648665),(152,97318457319579),(154,12819243169),(155,696325),(156,117658147291287),(157,119859385426093),(158,14966800539),(161,436895895850819604),(162,67102393593621030745907353),(164,35738288906269),(165,106115490078864),(169,184663529318678545),(172,68725181530157),(173,279801652513639633353672114192),(179,6788973832908478947391),(180,68727060734029),(181,53332622934033),(184,88521357631584),(185,7121298999746791473305),(186,95668317397088),(187,106114550341728),(190,88521223381088),(192,88521223315552),(193,106113677893728),(194,7674714822310257369228),(195,88520954880096),(196,106113677860960),(197,1837537373484318786),(198,5704548381),(199,75264487676557078006407280),(202,3355648005),(204,22542538711045),(207,4899315717),(211,53199119357137855168815168),(213,240180317295729879214540963858),(215,563003284903239712),(219,2576145826152753955799652603641872),(224,1144000625470939156),(225,4612163446722234171396),(226,990908478737547305),(227,90067113599800497725014028),(229,7379458821941606801480),(230,1837537371873566765),(232,1139531665762648237),(234,486424496904159273),(236,8389361741),(237,83022322073625),(240,139100973129901),(241,12550774941),(242,72540161412396911570559001),(250,69822948196399),(254,696339),(255,1613865),(259,2535581006945450605944559987130393),(264,202684525636100104),(267,9371909852683710414877),(268,3911115109378759630866),(269,4685909880174327210009),(273,19344621101943065130811408),(275,119687788433222472697126937),(277,3136243746600315445269),(278,132503030833310),(279,106114751733918),(280,8892235968219786322073),(281,132504104607902),(285,968380035106193552),(287,1085497265119142045),(288,58337054131051667529867349),(289,4685972947613352714272),(290,140203907162265),(291,4563820565),(292,101553901355202207348424720),(295,67075914031123),(300,3959717908),(302,423386199232077855),(307,12953395353),(320,571993440922329113),(321,4685770266386452856876),(323,4501302827298826182681),(326,279794398552803499016664064018),(331,1148538865956675741),(343,596757525985817816202761994397),(344,884741),(352,1139527817404514373),(353,9335115467919967354944),(356,106115691405456),(357,119861063262405),(359,12953575568),(364,218257487601682),(365,9335169524311380041848),(367,140200350539951),(379,7248453709),(380,9150666034434018713736),(381,1148550411030503614),(382,8855392024066247000113),(383,463922444504809545),(384,368660),(396,4612235510913878786114),(399,140202632241263),(400,19949674307559088619503645),(403,179226167279687),(404,179227241021511),(405,1638599),(406,1753287),(411,567510183736680521),(414,1134993426082119724),(415,138550948724860),(416,12483526714),(418,653654103731903762788488708100),(419,2435177399806402363396),(422,65289410742128094764662880),(424,4685981958111276752918),(425,72846340893919642727284832),(426,68725181325348),(427,4095474443931776860164),(430,1824016129241743426),(431,62126769250321),(433,139103053717532),(434,1786060),(435,1785933),(437,120960574455916),(439,16980582496),(443,5435955659215982118030952747892740),(444,378338654998986776),(445,136902150651962),(446,16711630906),(447,130306625151181),(448,13423386765),(449,1080970024783315002),(450,34636696854548),(451,5839020054),(452,563017030140764226),(453,2040049),(454,9298154421375527026716),(455,25994524766555071089623056),(456,9298059801251721961543),(457,38085295888491165784457232),(458,1139540462862295213),(459,9187446939737579135071),(460,990910679572783257),(461,106115422945303),(463,2072825),(468,29017319088586640263872516),(469,139102852063389),(470,136903761928288),(471,132505178546272),(472,114912455172192),(473,8892235975917911220369),(474,77076031272140709093048352),(475,1080978823225868385),(481,14942268070955837972498),(483,119311307448416),(484,46734814511125),(488,122605680648262),(489,68727060832341),(490,314456719542172236214503251989),(500,14610393325657410183184),(505,1139531116543377516),(508,508960088569225245),(509,119311441764448),(513,16980123744),(514,508960090381090833),(515,9335115454175669100602),(516,4612194964772129087513),(517,68726725287965),(518,17114800224),(519,136903762026592),(520,119311307055200),(524,17114341472),(525,119310501748832),(526,53328260309014),(528,47833453600787),(533,16711688288),(536,17114832992),(537,572010485097603098),(538,990910679572709417),(539,56826376431345803499569292),(540,105561170247744),(546,572024229395660831),(548,68727060733981),(559,58829375496242),(561,121510733455456),(562,139103053766752),(563,1842025578270933025),(566,1139547059998621724),(567,1144035815682195552),(568,139103053717600),(569,121510330343520),(570,139103053652064),(571,8389148701),(572,139103053258848),(576,1139540462392418461),(577,9408686257138503524496),(578,106114550341789),(579,7969961822620572319776),(580,1148510821765619737),(582,120960573808661),(590,1134990127547465752),(591,14462814860124271362078),(592,12913288357382577635358),(593,140202699612256),(597,1144036915529629793),(598,53332018831380),(599,1144052859924906081),(608,14563942496),(609,1135043461646909537),(615,16980516960),(616,7248314409),(621,557101),(622,68723906256925),(627,314474552821356563926274613277),(631,61030076661810),(632,1080967272178647098),(639,1121528261027111024),(643,563017031214702677),(650,136902083477568),(652,16174817376),(654,2555893124389777437819011969785872),(655,17114734688),(664,13503521126143666995246),(665,13503584177088541573166),(667,7248519245),(669,1085478022927425689),(676,2292179709278443448086464869564420),(679,1787975785739788306),(680,2576145821316275783483451752300560),(681,51132995239957),(682,34636696854536),(690,563003285574426653),(691,1144050660901650529),(692,1144052860462170209),(707,68726725247035),(709,1139540462392533149),(710,13503584177088541573183),(713,62129789476909),(723,999919528095211677),(726,72844901854204564517888085),(728,1139527813981962336),(730,8523522113),(731,864785696656367660),(732,4686022496006085288023),(734,139104932757568),(736,106113140965520),(737,1117009266021957653),(739,21762362033678585266511876),(740,4648863265240255807504),(741,37782953730596273345675268),(743,4021768550024430632964),(744,217706389553168),(745,1783483732595408962),(746,215507366297616),(747,213859440934916),(748,1751958535203815490),(749,216058464190468),(750,95667780509840),(751,4169455099751415824409),(753,1806001730732261442),(754,224853215133712),(755,224854557212676),(756,1837526928123854914),(759,3252489),(760,3318025),(761,3350793),(762,34155733464316878023827485),(764,297262866187395088),(765,1769972933713297474),(767,69826572509222),(768,1144000625470963753),(769,14499649798177328480292),(770,25389877308238927444983812),(771,3252501),(772,3350805),(774,3252503),(775,8117540287063126081677),(776,102816686530710),(778,990909029432852621),(779,29017724844893168734535704),(780,6174711827),(781,136350985551985),(783,3252519),(784,1135012122008191096),(786,3350823),(787,3219755),(788,69827377766485),(789,33851730937318615227285520),(792,1024107),(793,3350833),(795,262472305979671137239836409884),(796,3350847),(797,3911115109378960801796),(798,3099395317541934088196),(802,10201767965),(803,35738087579677),(805,1139505272248533036),(806,32039854976030799500132368),(807,140203706269883),(808,1783495275789672464),(809,982961266750891473479324024836),(810,68725651447874),(811,33249260456030639596224528),(812,508960089911697440),(814,3219805),(815,3219821),(816,26296571754015242508697604),(817,92369446019100),(818,307041169708493863709141647388),(819,1080956277935153192),(822,1842008533156143108),(824,477429394827739140),(825,3800326552497661648912),(826,2576168109073461092650098480005124),(829,218257487716356),(834,120409476784285),(835,9335047902372093435925),(836,3006759),(837,72845197015620544632070284),(838,58337681405925716353351833),(839,869297544030847129),(847,2435177399806872125444),(848,136903493492905),(851,869299743054078093),(852,7121298999746992873632),(863,14610384323408709820482),(864,2576145825246059505520288742096912),(867,413801969112252809203878250478251374870532),(868,563002734409113628),(877,563003284164927512),(878,15053020599040051159106),(879,4169428084752130842692),(882,68723906215965),(883,477431043424034834),(892,1783494180103528514),(893,14610258191279907536926),(896,1783461189653897245),(897,572010483419717691),(905,119688268314308807794114605),(906,990910679571980324),(909,19344510362924130330935312),(910,2361467000100271407120),(912,12483231802),(917,571993440922181661),(921,38387933014116467497746448),(922,1783461189653897241),(928,846779545826607148),(931,1765446791144415257),(932,314468809833462620625153024016),(937,15053106181177134825517),(938,76471679385110445937877016),(941,4686036000755170156606),(942,508943046139166749),(947,3911115109378759475204),(948,35736879603729),(949,2751701017),(950,4612118400279458840601),(951,4612235515861882445874),(952,72542670417288912957702172),(953,1783487582161289282),(954,102815948415129),(955,4612163447822215618564),(956,436885452100935700),(957,8389484636),(958,97318390276254),(959,572025879736885333),(960,106114751766686),(961,4686035998006390759442),(962,237704134358433848958984093720),(965,262470492258837264976979705860),(970,218261245935653),(971,69826572173371),(973,783714856452989024),(976,139646433468445),(977,563009881234513949),(978,1220658),(979,68726724796445),(980,1144053410217590881),(981,32039855016564846755987460),(982,508963388110938159),(983,1193512181409873986),(984,139654687867004),(992,13503521126143868321838),(993,436889297707253777),(994,1135012663508934684),(995,8389492795),(996,60755311598650549368684640),(997,1783461189855322142),(998,483364),(999,218257487446020),(1000,140199545086105),(1002,828759099802067089),(1003,53330676531225),(1004,483348),(1005,409641),(1006,483369),(1007,108311895253074),(1008,409645),(1010,3355811881),(1011,563003286043754525),(1013,29318886388638901539586052),(1014,64986884103286065670234272),(1015,68725986992194),(1016,138546988474418),(1017,1135008271435792470),(1018,1139540462392541341),(1020,855785086417838100),(1021,1507391),(1022,216060209569813),(1023,7896071224502715490368),(1024,1121523864859771033),(1026,118761551200325),(1027,14362804376),(1029,9335119974268372779052),(1030,4685981960860659884105),(1031,6788973832908948824137),(1036,2751668243),(1037,797230050293841964),(1038,436895897662758932),(1040,1121506820483260569),(1042,828758550314819720),(1044,12953313433),(1045,8389361723),(1046,67076451164210),(1047,8523849773),(1048,5704663045),(1052,204819),(1053,140200283406486),(1054,106115422945430),(1056,3579082704007775592465),(1061,120409141239965),(1063,12617998511),(1064,69827377856604),(1065,572010485164548127),(1066,572019282331623504),(1067,218257487503378),(1069,8389361715),(1070,508960089106292781),(1072,1139527261474259028),(1073,69825297104947),(1074,292751569643012113),(1077,40136872591377),(1078,51682885672982),(1081,8523849836),(1085,4685981958111478079550),(1087,8389607537),(1090,62126769283089),(1091,106115490078874),(1092,5704548377),(1093,1139531116543770772),(1094,14429913241),(1095,3959791657),(1096,328785314464317460),(1098,8892253984817319059613),(1099,46734747664409),(1100,118210252054681),(1101,328785314934104084),(1102,548900),(1104,47834460659732),(1105,7583670313),(1106,436895897998303257),(1108,1139531666635063469),(1109,224854557270037),(1111,328789163828871193),(1112,4169292959168036372505),(1115,136897654390880),(1116,8523497531),(1117,53330676416541),(1118,9334975842586549657757),(1119,35738288889881),(1120,12550865040),(1121,35737148137504),(1122,60480052453449),(1123,14610258206123717173280),(1125,56630687899686),(1126,4169428084752130941001),(1127,6174711828),(1128,50583239426068),(1129,7248453705),(1130,67626139820052),(1132,68726725247012),(1133,46731391868936),(1136,16980582553),(1137,139102986403949),(1138,3221561352),(1139,6241755172),(1140,68727664812061),(1143,14228324419),(1145,69825498669118),(1147,69827377741886),(1148,53332421566534),(1150,132503500562568),(1152,8523849820),(1153,17114341545),(1154,68725986590749),(1155,47834460635158),(1156,68725651447876),(1157,26391299301384),(1158,884781),(1159,8389361709),(1160,8389304349),(1162,15053110669932885622814),(1163,50583374045213),(1165,1220644),(1166,995415928669397190),(1167,68726725288021),(1168,828754700681265192),(1169,140199343759513),(1170,50583374045252),(1175,391858251786084374),(1176,12550865071),(1177,68726725288027),(1178,6788973838407111024727),(1181,314468810017979606455774724112),(1182,508966136889843753),(1183,17114300603),(1184,11544100901),(1185,50583239426073),(1186,92369177583640),(1189,68725986992153),(1190,1085478023464353961),(1191,12752068761),(1192,7181017129),(1194,35738289020969),(1195,5704663065),(1196,106115624067225),(1197,869297544232149145),(1198,864793391560015936),(1199,1139531665762721980),(1201,8389304379),(1202,2693544428269966901268),(1203,314470926228473253214418092048),(1205,105565599039508),(1208,139104932053056),(1210,136903694819497),(1211,5704736793),(1213,1787965338701570066),(1214,53330676531229),(1217,436862909092601864),(1218,12953567401),(1219,314468810091802611547631894544),(1220,5704851492),(1221,572024230469492798),(1223,62126769553449),(1227,1613860),(1228,572019281995743291),(1230,483373),(1238,67076048461874),(1240,46733203939353),(1241,131953878499348),(1242,884777),(1243,1941545),(1245,119860459208768),(1247,11544100972),(1248,571989590349651988),(1250,53332421550100),(1251,7584178212),(1252,572024230469492830),(1253,8117522257817988202537),(1254,101163593580654),(1256,598021),(1257,572019281995767867),(1258,105015911235728),(1261,119860459012136),(1263,69826572148783),(1264,69825498406943),(1266,8187830322),(1268,69827175915551),(1269,3173137234747667398660),(1270,382851600072499204),(1271,7822338324943477121108),(1275,139096677548096),(1278,35738087579673),(1279,62126769381408),(1280,508960088569225241),(1281,5704802324),(1287,508960090515742797),(1289,508942496181854240),(1290,5704589341),(1292,139096677548128),(1293,136896714637376),(1294,436884901003075609),(1295,84023517447329088113098760),(1297,328785315336847385),(1298,571992890763747369),(1300,508960090381066257),(1301,1139514622123278364),(1302,335892),(1303,5704589337),(1304,12483231780),(1308,1787975785941319731),(1309,139102986403881),(1310,864785694038827049),(1311,53330676416537),(1312,131956026736752),(1315,864793388741296153),(1316,138553096503420),(1320,26391030734853),(1321,663550369827195340507324743684),(1322,104455752327176),(1325,62129588461638),(1328,8389533755),(1329,6174711875),(1330,60480052256815),(1331,1121512863904530516),(1332,572024230469525566),(1333,53332488216599),(1335,35736879570961),(1339,119860458913820),(1341,5704589317),(1342,69823350825001),(1343,120960776314921),(1347,69827377668125),(1348,4169459615997909868581),(1351,8388976681),(1354,572024230268117079),(1355,8389533788),(1357,3959660569),(1358,990910679573168328),(1360,557097),(1361,5704851497),(1362,1135017065582338089),(1366,215510050996295),(1367,1121518367436087494),(1368,1085478023464296606),(1369,69825498456095),(1370,118761551626388),(1371,51682885673030),(1375,508960090515644448),(1377,62129789337645),(1378,463922444504834121),(1379,69826371108955),(1380,1139531116745236628),(1381,7382818883),(1384,756636626188566556),(1387,118761551593565),(1388,216058464460804),(1390,463918595744276488),(1391,1613932),(1392,8523849841),(1397,1252017190694215701),(1398,572019281995948105),(1399,8389533803),(1402,69826572509254),(1403,69827377766429),(1404,1121514518205628585),(1405,8389533737),(1407,68727060734025),(1409,884803),(1411,1121513418694000809),(1414,3221561382),(1415,463897153052680200),(1419,118761551200349),(1420,2416156697),(1422,262472608284899501994368417808),(1423,6789090952341407989793),(1425,53330676359185),(1427,3914970574576625223016298763223127),(1429,8389353501),(1430,8389402715),(1435,136904835653801),(1436,8389484589),(1437,1121523864994226360),(1438,215507366379559),(1439,2435177405305369804804),(1441,53332622319625),(1444,11216124826914795069456),(1445,237587),(1447,6912614447),(1449,828732158612742247),(1451,14610258206123582955552),(1453,218256145448999),(1454,120960776314916),(1456,6510256157),(1457,7969822189595405746312),(1458,7969754636151153696904),(1461,8389492772),(1462,1024045),(1464,68725986533401),(1465,925741),(1466,1135039056016220225),(1467,1121512868400726100),(1468,1121512862964678720),(1469,8389353557),(1472,8389533732),(1473,1121512863769985088),(1475,136897520074816),(1478,1121490873671974956),(1480,1121528257067319408),(1482,17114292408),(1483,572025879736934462),(1484,572024229798092847),(1485,60451899362949148434948120),(1486,12953542840),(1487,963874786211225752),(1488,17114267823),(1489,118761551200364),(1491,563003285104500765),(1492,9335038906727107461268),(1494,69827377872990),(1495,1507487),(1496,122602056810576),(1497,572010484829044798),(1500,508942496181723153),(1501,436899746289295377),(1504,1941701),(1506,118210453528729),(1512,136354073247864),(1514,508963388110790697),(1515,12953542825),(1516,436889300727177233),(1522,8389402701),(1523,1007657),(1525,3959791636),(1526,12818325552),(1527,69827176415279),(1530,283744370790965256),(1535,1116961984874414176),(1547,131952670539813),(1550,16711688379),(1553,52291834660588823316520984),(1554,12617998399),(1558,220702223016165384),(1559,2147688453),(1562,121510330073116),(1563,139101174481083),(1570,62128917061649),(1572,8117409660680814141588),(1573,779209057398898712),(1574,684579032150540312),(1579,905319193217540233),(1580,136903627686041),(1581,140199075192976),(1584,95668317429913),(1586,9150670558376892497964),(1592,9298028311789867204636),(1595,79791797634489647120973828),(1596,14429790361),(1604,83019436843093),(1628,83018967064646),(1638,53332153114653),(1647,117656267792451),(1650,828757450534666376),(1657,7379400247656378327068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2296181 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0c2cd81f50c2d 0xa2612582b90aee 0x13243ce84f30b15 0x78c37f819d16da) (w 0x3543a282890e32 0x99c398879f0186 0x248c10bc2170d8a 0xab45b986fe855b)) (q (w 0x1e641228216855b 0xab663c8217855a 0x85a1b6cb1f0975 0x156c14542179132) (w 0xd4a0f5c1eb050a 0x127a142c0330836 0x2d4436428b8bf6 0xc8c65c40b5892a))) (q (q (w 0x315c0c3834d01ce 0x248c3dd418780b2 0x1bac133873900ee 0x1384142434d8c36) (w 0x1dc12287ba850b 0xd343d982670e72 0xf43dd42458dd6 0x1ce412286ad00ee)) (q (w 0x1bac1358bae848b 0x8be3758245045e 0x1eec2d98b810f65 0x1eea1a6c19d105e) (w 0xd4e15982d31332 0x6ea1f2c82b0e41 0x1b340bf8569055e 0x15f413583e508aa)))) (q (q (q (w 0xd4c3d942af8e0e 0xb1c390851906a7 0xb3c16982c7055e 0x8bc01b834d130a) (w 0x1c82117c6eb048a 0x1ee400482c706a6 0x91401b822f130a 0x1dc379422f8dd6)) (q (w 0x16ac2e282458e16 0x1dc244870a855f 0x10342158244869b 0xf4c37e42458e0e) (w 0x1c2c2d588010e0a 0x1c1c13e824500ee 0x99c37942458e12 0x1c2a122c24506a7))) (q (q (w 0x1c1c12285a30c96 0xd4e03b8352848b 0x1bcc0528ba70d69 0x1bf42808ba287cb) (w 0x2bfc37e83e515fe 0x10345c685630746 0x1bdc1a9870b0b5e 0x91426f84e30e0a)) (q (w 0xabc38342458e0e 0x1c243258b8c855f 0x11a41ec43538e0e 0x91457d86d287cb) (w 0x1a541a982af0e0a 0x114e57d8708848b 0x114c1a9c57d06a5 0x12962938036893f))))) (q (q (q (q (w 0x1c1c2d78ae10e15 0xd4c38482af0e0a 0xabc24f870486a7 0x1bcc122834d0da6) (w 0x111438d424586a6 0x15d403c8bef02d6 0x16943824079891e 0x9142b08566855f)) (q (w 0x11040c5434d8a72 0x9542c288ab08a2 0x1bd454d876c8317 0x1c242b8818b0de2) (w 0x62e378824b0dea 0xa341a9c0090e09 0x27f417787cd056a 0x1bd40b182550116))) (q (q (w 0x62c378824b0de6 0x1a7c07681ea893f 0x15ec17782ed02be 0x22c04c88bf050e) (w 0x3b64fe824b04aa 0xae40f5c4310e15 0x1bcc37a849f01da 0xa220c5c18b0de2)) (q (w 0x1bcc37886f501fa 0x127c07f86b4893f 0x1bc437984310e16 0x12de15a85f8893f) (w 0x51c63082ef0d6a 0x2e8402d802d01d2 0x1bcc37886f518b6 0x17d415744df84e2)))) (q (q (q (w 0xabe37986f50d6a 0x1084271c325006d 0xf1415780fd0c0a 0x1c2c1258255001e) (w 0x127c3e686f50e06 0x1bcc3788695055a 0x1bdc20a84de855f 0x92c12a8089055e)) (q (w 0x36c37a87030e16 0x1bcc34a849f0de2 0x1c12157c6d30316 0x2242808b631562) (w 0xcc20a82550b06 0x1bc42b882710496 0x137e3d186e4893f 0x1bd41c486c90b06))) (q (q (w 0x1bda275c6f10ae2 0xabc38484eb093e 0x62e369818b0d2a 0x15e42f483150211) (w 0x7f42f3855f0af6 0x92c1dc88310dea 0x62c37e85b7055a 0xd5a084c6d30de2)) (q (w 0x232c19288c50842 0x954129800f006e 0x62e36982ad0dea 0xabe46583571189) (w 0x62c12689d1006e 0x62e36982ad0dea 0x1b4c1388b950211 0x93400985ce86af)))))) (q (q (q (q (q (w 0x127e12984cd0992 0x1b415d8b5b0ca1 0x80417a82ed0a8e 0x1c142ff85270372) (w 0xd5c38581bf09c2 0x1bdc01982710de6 0x62e01b86d30316 0x6921abc839167d)) (q (w 0x13ae26a84d903f2 0x6940fb81ed05d9 0x7ec0f882ec89db 0x13cc1d7855689f3) (w 0xbd443987830402 0x148427c87350a66 0x176c30e84ed09ae 0xcbc204849f0342))) (q (q (w 0x20e442b86830c62 0xacc0338a54875f 0x1cd417a82ef044a 0x18b40c586950de6) (w 0x13841d78036844b 0x1bcc37a84090e0a 0x62c2db86950da6 0x58c0f543af865e)) (q (w 0x7ae17682f50576 0x7ae0f5820d06a5 0x6844f580670cc1 0x31c066838505ea) (w 0x5545a588bf04b6 0xd4e37a86b5012a 0x176c17785ed0689 0xd7c14681a1029a)))) (q (q (q (w 0x150a1a2c8390992 0x149c26382b10752 0x15842c88567006e 0xcbc2798c251772) (w 0x2438282a30b16 0x1a5412281eb06a6 0x16dc37e81090de6 0x1d041d787090316)) (q (w 0x1c240f583530546 0x1a5408486f3075e 0xc7c2a143a98316 0x58c55f83a30916) (w 0xcc42a1431f8862 0xdc2938af5098e 0x24382831f0e16 0x7ac1a9858b09e6))) (q (q (w 0x1bdc2db86fd0212 0x62c34a86f30752 0x6c03386c68213 0x1cd432882ff05ea) (w 0x165c5f788f70a62 0x142c22e8425084e 0x2b8443989010f06 0x18b431884770ad6)) (q (w 0x20e442b86830cd2 0x13e4299401b8dea 0x2d3c0fb82ec83d7 0x89401b831f89ae) (w 0x215c341863103d6 0x1c2400d86f51072 0x16dc1d486f70212 0x6e379818b0d2a))))) (q (q (q (q (w 0x14042b786e7098d 0x18c441c801b10fe 0xea437b81090e12 0x152200dc18b0d2a) (w 0x2e542c5834d09e6 0x294458c801f0d6a 0x28f4458845311ca 0x9fc3ee86f1032e)) (q (w 0x158400d81a90186 0x1bcc09286fd048a 0x1a7c5fa82ee8213 0x22bc33d8209044e) (w 0x127c1298013004a 0x4940848aa114de 0x6c37981970dea 0x1c242d2870a8213))) (q (q (w 0x93430284dd0e56 0x2a84129825b0026 0x1c1437981970dea 0x62c00e84cc8317) (w 0x42400d8197065e 0x1c24515893e803b 0x2a8412d83cb0caa 0xf140c680d50e16)) (q (w 0x1f7437881970dea 0x127c084801b0de6 0x7600d8197003a 0x19ec0fb86510b91) (w 0x263c009812300ca 0x2c3455089ff04a6 0x1f7400e8a3d11ca 0x6c37986f5032e)))) (q (q (q (w 0xf8200ec5b30037 0x2bbc2e940658f4a 0x6a084cb2b00e6 0x16a422941239206) (w 0x62e36987050036 0x62a02ac0550211 0x261400d401d803a 0x76091801c8213)) (q (w 0x6c3e68c370de1 0x88a091c1091282 0x2f5c4df418b80de 0x1c2428087c70de2) (w 0x1c2a091c01b0246 0x89a0c6c01d10e6 0x32c04c808b0f9e 0x68c13480ad1122))) (q (q (w 0x1a5401288af0366 0x6ce00d86f5178a 0x1b9a112c32f093d 0x1ddc12682ff0932) (w 0x6cc4e886ff0ede 0x15ac26682250dee 0x1f3437886d309f6 0x48c385818d1282)) (q (w 0x4260848037003a 0x1c1408480090e11 0x1bd414141098246 0xacc16386f10496) (w 0x424385801b0247 0x48c385401d803a 0x42600d826105a6 0xbc0c387df01d1))))))) (q (q (q (q (q (q (w 0x48e1dc841b00a2 0x26c1358a2d0da5 0x42400d826d0d2a 0x62c2a1401b803a) (w 0x15bc2e9401d8a8a 0x142c2f441098ada 0xe220c3c77b0b02 0x2b7c032418b8ae2)) (q (w 0x6360b2840480cb 0x174a0d9c501098d 0x94c4808795105a 0x15ac43984fb0a16) (w 0xa0e2ef88d2848b 0x1fd4279890d0035 0xa8c4ce870c869b 0xd3600d834d0552))) (q (q (w 0x1cbc2df8b730f19 0x1e321a6c34d0036 0x15dc54a43538b7e 0x1cda1d7c5270753) (w 0x5c43cd43cb96e6 0x156c0cd825282e3 0x101638985830f9e 0x1dc5c885ab0f61)) (q (w 0x12442fd4409970e 0x261c29983930d02 0x114e26c84d503f2 0x13ac63b85f10c45) (w 0x12460fb81a488bb 0xbb4276c1fb14c9 0x142621f83cc89f3 0x11841788bbb0e91)))) (q (q (q (w 0x1a0433584670a66 0xbc62fd85e30bd2 0xfb4298c12d05fd 0x2cfc31183c1009a) (w 0xc9426a81f909d6 0x11841218bb28783 0x1a0433584670a66 0x90e2fd85e30bd2)) (q (w 0xf022a4c1f91679 0x152432e84611776 0x135447c88cb0626 0xc14188830f064a) (w 0x2174121895109b6 0x136c1878311060a 0xc9426a81f911f2 0x187c27542439196))) (q (q (w 0x2a3c28680c50a93 0xc1419288f90486 0x18c406b40c589b6 0x35e286882f1266) (w 0x14cc23088530c99 0xbc4340866b042a 0xbba121c5fb0bc6 0xcc425e82f1825e)) (q (w 0x1c22a6c15109d6 0x8540b283a51686 0x153425085d500be 0x13aa02fc61d0cde) (w 0x128425c80718662 0x17942e886770c3e 0x12ea2a6cbbb0a5a 0x11842a6815105e2))))) (q (q (q (q (w 0x14b4062805f0cba 0xc4418780d70486 0x17e42e84db060a 0x35e0a881650ba9) (w 0x4bc038c0710979 0x153621284bc8487 0x14ca1d2cbbb074a 0x1c2299c6830ca2)) (q (w 0x187c12183930b2a 0x1c61d2835b0a66 0x90e26d885d05de 0xbac15c819d038d) (w 0x189c24785750b36 0x59406b83930076 0x17c1ad824302a2 0x217426d830f0626))) (q (q (w 0x189c51281c680bf 0x54406b83930076 0x8c19a8453097a 0x83c0d8890b09a6) (w 0x217402f819312a2 0x136c189830f060a 0xee2478ac68047 0x17e21784290971)) (q (w 0x71e21684270971 0x12e40a884671229 0x15b42b98461097e 0x17e32e805f0bf6) (w 0x135419980ab0089 0xc02022c4db0046 0x71e0e383c30106 0x157a1c9c54d097d)))) (q (q (q (w 0x11431181c715b2 0xc3c188830500be 0x135419880c50626 0x2ac59e84db0046) (w 0x8c26a84d70666 0x81427c402389b6 0xcc426a40238046 0x17e45d8022808b)) (q (w 0x90c25e85950941 0x136446584d70662 0x8c0ae88c309b6 0x85410285e50cee) (w 0x57446181a500be 0x8542e8861f0046 0x112055c05f040a 0x17ea022c39300e2))) (q (q (w 0x1874040808309de 0x73c0d28b3f0206 0x17ec340858c80e3 0x135403884c909fa) (w 0x49c25e833109b2 0x1140558ab3025e 0xc4c187830510ba 0x8c0ae88c309b6)) (q (w 0x8c4be805f040a 0x1a8c1fd86a48047 0xf1407c8336808b 0xefc059864c80bf) (w 0x1c619282ff07de 0xc241c385310099 0x7e427583c10c46 0x232c0c9832509aa)))))) (q (q (q (q (q (w 0x67c266832510d6 0x157c21782fe809b 0x1b40654083877e 0x1c92036c0210676) (w 0x1ac4055cbd71536 0xfca059c2670b52 0xd34240800d09e6 0x9544ab80890f26)) (q (w 0x2f5c392824b05d2 0x2cc36882670d62 0x2a6c00240b38b52 0xb3c0188ce4818b) (w 0x6c135898505a2 0x15842df84e5133a 0x267400d82350376 0x2984367410384d6))) (q (q (w 0xa9c00d41038206 0x29842dd86ce824f 0xd2081c1030d9a 0xa6400d41c78696) (w 0x8f611e801a839f 0x90e5f7816b0ba9 0x29da12ec49504b9 0xe3214cca4908f2)) (q (w 0x1a4a14cc29908ea 0x2cdc59d42a7807a 0xcde13388068663 0xcee3db80770a29) (w 0xe9c24984970cad 0x2ab21a5c5270746 0x1ccc26a85fb04ba 0x165c0d185590ae6)))) (q (q (q (w 0xec1a585ff0b3a 0x149c1d183a70742 0x131c18583e48697 0x7442798365071b) (w 0x6a1d2c471023e 0x6a1dfc2a116e6 0x2e6c022413b8276 0x6c1df83a5078e)) (q (w 0x149c4e985930d2e 0x3541e284cf0d56 0x3fc1444045806e 0x11441786ae8513) (w 0x1abc26f8872877f 0x1d6a1e1c69b008a 0xaee2b58b990576 0x1a4461186170b35))) (q (q (w 0x15ac34d82bb0786 0x11435783bf0036 0x1d4c23382f4808b 0x41615d856b020a) (w 0x12cc3a484e91759 0x114417682f502ca 0xbac259859a877f 0xbac61182ee85d7)) (q (w 0x1a44082801b077e 0x23a4596858510e6 0x4162b580450d36 0x15842c882e90f51) (w 0x1141dfc07705d7 0x35a082c1050d5e 0x78c00d43c38bb6 0x1a443648c4a87cb))))) (q (q (q (q (w 0x1a6c5b6801b08ee 0x67424f43ef8d5e 0x1a5a214c02307e7 0x191c25b442d8f9a) (w 0x1ac40228698885f 0x17e2022c4310806 0x1aaa229c69b0442 0x7bc15b84530b4a)) (q (w 0x1140ae82f505de 0x1ac2229c1050d62 0x13cc03244678b4a 0x1aac5b9801b0902) (w 0x114c348847f08ce 0x1742032c24b020a 0x36c229c6fb041a 0x1aac16c8479988a))) (q (q (w 0x95404987cd0b4a 0x11434d80650d46 0x19612581050d62 0x6a233c10508cd) (w 0x119c3558b7303c2 0x1ac4032869705ba 0x88c0db4065820a 0x166c2cc805b0a4a)) (q (w 0x26744c282b3059e 0x6a434d89e113be 0x16a43588577008a 0x19434c8bd70d2e) (w 0x6dc00486aa836f 0x786672801a836f 0x88e14e87550d2d 0x239214ec5051279)))) (q (q (q (w 0x17b401485d5185a 0x1a64111805288cf 0x2b0a032c42d00ca 0x251403242138426) (w 0x41434c4065836e 0x88e38d8658836f 0x1362216ccf30d89 0x15cc53444a1860e)) (q (w 0x4403f87ce896f 0x2714284816b0ba2 0x165c2958433088a 0x1fe1dd848f0aea) (w 0x1b520b5c2ad0dad 0xeee15686e3178a 0x6a219c2ad1241 0x182405141dd83ba))) (q (q (w 0x136613386aa89a7 0x63e27f8af9031d 0x2ddc0c784ff066d 0x15845eb872112ee) (w 0x1dc5c8418f89b2 0xcde0c787370ac2 0xee422683110799 0x10343cc83370ebe)) (q (w 0x31642b0818f0676 0x122435588210656 0x63c19d84ff0e6e 0x105c55a43378ac2) (w 0x1aac41083370f1a 0x13fc2b0833b0912 0x6a19bc18f0e6e 0x3443908ce517d6)))))))) (q (q (q (q (q (q (q (w 0x2241328baf172a 0x122435584ff066e 0x63c39b85610676 0xcde1338736831f) (w 0x1eca19dc2410035 0xcdc26cc18f0202 0x137e0808736866f 0x19b2272c18f0f66)) (q (w 0x94c3ec81cd0336 0x73613584e48337 0x1ecc080859113ed 0x18c410c44f9831e) (w 0x20ac596883908a2 0x1d2c1f2871f0f9a 0x1c7a27fc3370d56 0x7340f285710906))) (q (q (w 0x60c27c87b502fe 0x63c3d981010e6e 0xa6c1f283370d56 0x63c3d981010e6e) (w 0x15c40f284fe8907 0x1cdc0c184830e3e 0x1ecc27c87b50202 0x79619b86ab031e)) (q (w 0x206c15282d30605 0xba40f281cd0036 0x1d2c125819a83cb 0x1ed40f283370d56) (w 0xa6c029419b8b52 0x66c241c71f03cb 0x66e0c787b309be 0x60c12081590035)))) (q (q (q (w 0x66c2be874b0ad2 0x1c7a120c18f0f66 0x26ca0f2c1e5133a 0x78e0f2801b03c6) (w 0xa9418186a70239 0x796174801b1036 0x1e3423981cd133a 0x15f42b481830482)) (q (w 0x78c044818f0336 0x71c0dd41e38906 0x16c24283dd104a 0xb6423f85d103ca) (w 0x7d412980890f1a 0x1d2c12a883912ee 0x6c4f0824b039a 0x78c3da899d1036))) (q (q (w 0xcdc355819b0f6e 0x1ed4201838305d2 0x63c3d984df03c6 0x66c54d86ca8337) (w 0x1c7c27282670d56 0x13645eb87368337 0x1f3c084419b8336 0x7c10841bb8a22)) (q (w 0x71e62b834e803f 0x6a0e6c29f0035 0x8e400d41e3854a 0x84611b801a83cb) (w 0x6a11bc2a10035 0x79c00d42398a2e 0x77e0ef801a83cf 0x6a120c51b0035))))) (q (q (q (q (w 0x8d400d40438086 0xa7e155801a846b 0x6a114c2290035 0x8b400d403f807e) (w 0x69e0d3801a845b 0x6a150c68f0035 0x1e0400d42a58eea 0xcde346801a8557)) (q (w 0x6a1a7c7ed0035 0x312400d4383912a 0x1206240801a88ff 0x6a11fc23f0035) (w 0xeac00d4395872a 0xb6e16d801a8757 0x6a241c8a90035 0x5cc00d4485917a))) (q (q (w 0x13662d6801a82e7 0x6a06ec0dd0035 0x72417e44e58efa 0x36006801a85fb) (w 0x6a02ec05d0035 0x8c400d41d183a2 0x13e6412801a8463 0x6a0e4c1c90699)) (q (w 0x16ec3b1401b874a 0x8443e8434d8e52 0x2441e7421198b6 0x29bc1c74091877a) (w 0xd5c17780cb0aaa 0x135426b87470666 0x127c0f588c5063e 0x11dc2ed86830c0a)))) (q (q (q (w 0x4c040867b0386 0x96c129850b060a 0x20631884c9099a 0x7ae2c6849109ad) (w 0xbbc5a7806b1691 0x7ae0f5806b85da 0x176c31686830c3a 0x65c0d0824d0cf6)) (q (w 0xcce0cd86e8863f 0xe3e34e81250ead 0xe9635781250f21 0x1ef202ec2b300b9) (w 0x2f9408443bd8012 0x20e442b83cf8df2 0x14263b6804089ff 0xb2c1e3846f07b1))) (q (q (w 0x1bbc0f281bc87b3 0x3340cb819d002a 0x174392401584b6 0x1cf43b682ef16da) (w 0x5404a86d10a32 0x561de83d90ea2 0x13843778197093d 0x561e28015065e)) (q (w 0x3341c280210c55 0x1ef202ec1ef1136 0x25436880090a12 0xf663a8853900ba) (w 0xbbc1ec8b6d0779 0x5600a876505ea 0x541dec5190e79 0x1e4c09283bc802b)))))) (q (q (q (q (q (w 0x6ec35f4015802a 0x6ee2028b390f9e 0x1f3422884fb0431 0xf9439287c71056) (w 0x30bc59687510376 0x1ef45b886d11072 0xf9200ac0150012 0x1d443b6872516da)) (q (w 0x146439e81550da2 0x6ee00487bd002a 0xf9416c87cd0e49 0x1d4441c8b6d079e) (w 0x55c36880090f7a 0x1f6a00ac0150376 0x161461a415790b6 0x2fbc38e41bb887a))) (q (q (w 0x90a1dec8f3091e 0x19ec22285fb0cea 0x176c12143d98ba6 0xf6622283d9091e) (w 0x1ada202c5b90d89 0x1b2c237c10317ae 0x168c36745098716 0x14461c586cb15fe)) (q (w 0x1b0c28888210d79 0x1dc36884890d22 0x144628486b90ac2 0x1b3c2808ad70b11) (w 0x140420b84c70616 0x122434885a30d9e 0x1ae403b85110da2 0xe2c36585610a12)))) (q (q (q (w 0x122403b86d08a13 0x9f413c86910d72 0x1b3a284c5610a12 0x1acc1c586cb15f6) (w 0x1ae2284c57d0a12 0x16ec2d186d100ee 0x142628486cf0ac2 0x140c36085550c99)) (q (w 0x215410f81ad09ea 0xd2c01d81a30a8e 0x1aca0d6c5270bfe 0x374348451197ae) (w 0x1aec28888a3035a 0x145e20185a90da2 0x29ec3e7877310a9 0x15dc359824f0696))) (q (q (w 0xec28b86b70206 0x16a420186d10a4e 0xd7433f41038d76 0x16fc365424f8a26) (w 0x258c36741038206 0x14c35b434b8206 0xd2c35b81cf0696 0x40c36786bb02b2)) (q (w 0x4dc27b81c28207 0x147c365434b88ae 0x1b4422686bb0696 0x40c35c83c501f2) (w 0x13de27287d48697 0xd2e35d834b0ca9 0x4b422b856d0515 0x241c2c4858316f6))))) (q (q (q (q (w 0x1aec35e8cf3158a 0x1ae41e280f90696 0x13c091412d8206 0xab462d8175025a) (w 0x25ec35982711262 0x115c2ad810904a6 0x1f1c2c485830d6e 0x3e448f86d103fa)) (q (w 0x1a441e286bb0696 0x13e08186b9024a 0x1b3a091c12300b1 0x3e4368804f0862) (w 0x4b608186b9078a 0x296c18687af004d 0x33cc36f8add11f2 0x1a4435d86b3055a))) (q (q (w 0xe8c08186b9024a 0x2f541e140278d7a 0x31141d1802713fe 0x1aec35e80090d96) (w 0x4dc0fe804f0d9e 0x9e08186b9025a 0x27fc0da81a301ad 0x82458741b5843a)) (q (w 0xbbc09782488517 0x6d414580d70baa 0x176c32d85eb0052 0x49459187cf0bae) (w 0x7bc12e85d4836b 0x1b2a124c2f505de 0x2ec02c83b30f5a 0x2494044830b01be)))) (q (q (q (w 0x21b425984b5119e 0x54406b80b703d2 0x9c43058249028e 0xf8c19683b90066) (w 0xcbc0da86b3055a 0x7f40968137004e 0x1ae409286910d76 0x169436540278206)) (q (w 0x4dc2ed8027188a 0x1b3c35d81fd025a 0xf1407c86d1009e 0x9e01b81030d72) (w 0x13e2be84650531 0x37e2bd87ab0999 0x174a081c1890541 0x2dec0b48aef0a9e))) (q (q (w 0xa04144412d83fa 0x6d615a828c82d3 0x2192124ccf307d9 0x194415d828b8e6a) (w 0x93416c862d00d6 0x18c42ad887f063e 0x1ae435d825b04aa 0xa141244299806e)) (q (w 0xa6434880b7042e 0x13ac15982bd0646 0x1afc305861d00d6 0x176c365831f0c5a) (w 0x65c0d0887f05b2 0x156c2ae824d0cc6 0x1aec12a825b0c62 0x10b2035c6b9006e))))))) (q (q (q (q (q (q (w 0x6c57a83fb078e 0x142401b86d10ace 0x6e36580270d86 0x1b3c0048237127e) (w 0x2243ec86b700d6 0x85e00486ce816f 0x10540198b6303c1 0x9c41568cf3050b)) (q (w 0x1f3c27588390d22 0x11e4359800f0c3e 0x1adc3ee87d90f9a 0x1b0c05b80370d76) (w 0x1ae410b86cb004e 0x8dc49f87a8801f 0x3e3678509001e 0x6e11b84310035))) (q (q (w 0x1adc0b484310da1 0x1b3c10b800f0036 0x1b12007c6b90d76 0xc2c17f83db07f6) (w 0x157c12884cd093e 0x161421e8425084e 0xdc01386c30ade 0x7ac040401b80d6)) (q (w 0x55c31286330d02 0x18dc2f485fb1202 0x9c35d85010a16 0x6c35c8631006e) (w 0x18da0abc0b7001e 0xa66263858906e2 0x9c35d801b02ae 0x6e0078631016e)))) (q (q (q (w 0xcbc20082490d89 0x1e2c2ac807d07b6 0x131c2c182d90616 0x1b0c35d84c90562) (w 0x18c40358037004e 0x55e3ca849e80d7 0x10f4035857f0712 0x2f9459683cf004e)) (q (w 0x1ae35d84ff0d22 0x94c280819703d5 0x1ac480885b0b12 0x17a42fd86330d02) (w 0xf3c5968be50c3e 0x2dc00786310036 0x3e01b86b90d76 0x3c28685a50d9d))) (q (q (w 0x6e00785050d96 0x6e00d890d001d 0x1b2a035c429006d 0x20bc3678b730012) (w 0x3e00d86d1001e 0x16fc367401b8b66 0x15c43ca83ce816f 0x92c12241eb8f9a)) (q (w 0x1aec00d86d10493 0x1b0a05bc00f016e 0x85c2b580270376 0xf8200dc01b0da2) (w 0x9b400d81ff014e 0x2e7400780270d86 0x144400780b70d6e 0x6e00780b70d6e))))) (q (q (q (q (w 0x6c365846f001d 0x6c5c086ca804f 0x1012053c0270cc6 0x100c2bb8037111a) (w 0x3742d486b70da2 0x1b3c00d86cb04da 0xda05bc00f014e 0x6c36586bb035a)) (q (w 0x2dc34880270d66 0x2de201800e804f 0x2dc2d480270da1 0x2dcc00780a70d9e) (w 0x12007c01b0d96 0x60c007401b8fba 0x29e04f89c4804f 0x1ac408f80dd0f51))) (q (q (w 0x13cc04f80950f26 0x6c264825b046e 0x1ef42b088a3032e 0x243db40b78f42) (w 0x2de3d087bd016e 0x1d43dd857d0f61 0x2dc3dd838b0f6e 0x1ef41c580ea816f)) (q (w 0x54075411f92e2 0x11cc208843481d7 0x1eda0c1c1c10112 0x1d440ac812d09b2) (w 0x8cc05d8610825b 0x1edc3ee872512b6 0x15a20ddc26d001e 0x1e4c0c181bb0a72)))) (q (q (q (w 0x3ac358817b025a 0x3ae3dd800f0afa 0x1802096c34f173d 0x1c920c1c3c50392) (w 0x1e4c45183e51362 0x3c00487b70306 0x1cf408f80eb0f7a 0x10da0c1c6b1016e)) (q (w 0x5cc16782d1007e 0x92c0cb82570112 0x5ec15483e50e4a 0x1edc0c188a30e7a) (w 0x47c07587bd0012 0x3ae05b800f0e7a 0x3840d881f70785 0x6444c782f503fa))) (q (q (w 0x70c302411f841e 0x1324009824d0a16 0x1334318825b04a6 0x1edc00487bd032e) (w 0xbd2009c0c30ea2 0x23843d481838f0a 0x1d40cb821d0186 0x2dc075801305d2)) (q (w 0x1c94425800c8027 0x3c03a829f0fba 0x1eda03ac0150f6e 0x1ac403a80151146) (w 0x3a009c0b70026 0xa943924075812a 0x4c15286ee816f 0x38c01685dc81d7)))))) (q (q (q (q (q (w 0x1b22016c17501d2 0x38e3de87510f42 0x3a0d8c473001d 0x1e845b681bb87ca) (w 0x38e3de80e30e4a 0x4c20e0cba90019 0x121408e811b0452 0xa7c23881c10086)) (q (w 0x1f64020411b833a 0x1060ce811b0112 0xe140f786610171 0xd7c45f82f5018e) (w 0x254055873d02aa 0x4c00a83330dde 0x1d4441c85db0c16 0x34279838c8157))) (q (q (w 0x1e4c02083c70902 0x3c201873d024a 0x4c07186ef0156 0x1c92006c1a1033a) (w 0x92c2798471072a 0x94c2648b730f26 0x5419980e31112 0x2dcc50c40418026)) (q (w 0x2d9409140ab81c6 0x10205cc41b0066 0x2ac075400d801a 0x17e02f80368083) (w 0x3c0be87c90eca 0x2242d88793013e 0x1cf402087250fb2 0x1ac41338271055a)))) (q (q (q (w 0x38c00986ef001a 0x4c05986ee801b 0x1062b0800d0f52 0x4c02087b1045d) (w 0x298439240418afa 0xccc02087bd17ae 0x1bbc13386b1002a 0x2bbc10340ab8026)) (q (w 0xd7c17a81ef0a3a 0x540b187d70666 0x1ef400680130ea2 0x56055873d0082) (w 0x1d4436d8b6d016d 0x1ac402087bd001a 0x3600986ef002a 0x4e0b0806911b5))) (q (q (w 0x3a00ac0690b8d 0x294007404183c6 0x2961988aae80d3 0x10f422a8399001d) (w 0x2de2055c00d1202 0x158403b80ab15f6 0x99c05586e1001a 0x2ae2be838b095e)) (q (w 0x2ce2b080771435 0x2de276812f0039 0x2cc071cae10019 0x1e32055c00d0156) (w 0x105c059c38b15f6 0x99c37040eb8156 0x105c39780eb0237 0x342b080770156))))) (q (q (q (q (w 0x1e7457c87628157 0x48e470873a81d7 0x1e7460e83a90e41 0x9ec2dd888d0856) (w 0x48c0558561001a 0x342b080770156 0x158403b8b870a4e 0x2ae01b80ab001a)) (q (w 0x23e04e808f0ecd 0x48e3b18aed0f39 0x3a098c42b0e75 0x99c39d416182fa) (w 0x1dc071813082fb 0x1fca071c00d0ac2 0x9ec2bb824b135a 0x2ac2b080770e76))) (q (q (w 0x1dc39d837b001a 0x38c3bf800d0ac2 0x16f2071c0ab001a 0xf142b0813180ee) (w 0x38e00680e30156 0x1ed20e0c24113b5 0xe2c39b85bb0c52 0x38c2b080771436)) (q (w 0xda055c00d0156 0xcca026c311009a 0x78e37580e38716 0x1b5a103c0770e71) (w 0x1a6c0ac42178f8a 0x147c00641598d5e 0x119423a89ba8453 0x9ee27e84c88483)))) (q (q (q (w 0xac618a83170c75 0xabc1e080b100d9 0x2ffa036c3251196 0xe2c29c8519040e) (w 0xabe23183dc8163 0x3a186c3a50e75 0x1f743b8431188d6 0x1a1451843319222)) (q (w 0xd2e0cb8af7001e 0x1fa08ec11d001d 0x724007407f887e 0x1c5a0e4c0950136) (w 0x20b431b434f87ca 0x18c42c285830a16 0x15bc2e5829886bf 0x3f4092819506be))) (q (q (w 0xda07ec6311072 0x21fc3188591063e 0xa2c32842998ab6 0xa6400682bb11ee) (w 0x94442b85cb084a 0x216c31888390342 0x27aa145c55b0b06 0x19c24f80cb00da)) (q (w 0x1a0c39a87c105ea 0x20e409288570d3e 0x1b615d825b0132 0xaf40368a6f0d3d) (w 0x21fc15d88f70b2e 0x1b612d80990b06 0x10940368081006d 0xa2c12d80950c6e))))))))) (q (q (q (q (q (q (q (q (w 0x216c43f85830a16 0x1b631881250ab6 0x1b412a80fd00e9 0xd9425185a680db) (w 0x1b6438781cd0706 0x65c0068571001e 0x94c3f889e5012a 0x23bc5b6857d04aa)) (q (w 0xc140d9874b0186 0xc14123407580da 0x32e11f800e8103 0xe140f780670c55) (w 0x55445f82f5019a 0x20412d81970196 0x92c2c1870f09e6 0x6cc3a580750ab6))) (q (q (w 0x1b65b6806d060a 0xd0c243407589fe 0x13842ab81bd073a 0x2a8429084f30db2) (w 0xff401b8acb098e 0x1a240d24081860a 0x2b2c2508aa10b1a 0x337c01b8359060a)) (q (w 0x27942bf851c8197 0x133426382510fe2 0x20439f805d10d6 0x8040f78b6d0196) (w 0x1b43eb816305ea 0xc143a181b30e96 0x1760928075060e 0x92c4f2406d8afa)))) (q (q (q (w 0x1d0c14340758ae2 0x20606a82b90aee 0x133c26f84a50a8d 0x32e3c8807705d2) (w 0x32e0658a3f01a9 0xba417e821b099d 0x3f606a87910e86 0xfa441c82d904b5)) (q (w 0x8dc24289ee834b 0x1e4404087170402 0x3c04a81a4837b 0x1ea44308221037a) (w 0x1e442c8874305d2 0x32c06a80770ac2 0x1e42065c0cb01fa 0x2041a740fd877e))) (q (q (w 0xbd403781a48103 0x1d0c06a8155012a 0x3f426784df0196 0x3c03b82e90f22) (w 0x2dcc26f40818102 0xba43c880fd099e 0x352040c08100ee 0x32040c08100da)) (q (w 0x27f40da40cb85ba 0x58c17788390f9a 0x343a187170862 0x309206ac7910102) (w 0x1d740dd40fd846e 0x137c06a874301fa 0x1e442d2879105d2 0x356040800d00da))))) (q (q (q (q (w 0xa9c57d8a01116d 0x1e3c1c584890f1a 0x20400680c301aa 0x3f613e882081ab) (w 0x2bec370827d04c1 0x2041c5878d14ce 0x13da0d2c6a30f1e 0x9f40d28c5b05ca)) (q (w 0x1a8c5338afb0dc2 0x1e34040800d01aa 0x320d2c78f0716 0x35435180810422) (w 0x1b843ee834e81ab 0x94a0dec0d5036b 0x1e42069c25b01a6 0x1d0c0cb86e50b4a))) (q (q (w 0x6f40078081001a 0x1e420dec0d50dc2 0x137c06a86e115f6 0x86e17481a5037a) (w 0x3410d88bb0861 0x6f426f821d0102 0x35437082e9034a 0x2040da800e8103)) (q (w 0x3565b9808181aa 0x2042678b6d0f21 0x10a417480d509be 0x1e32040c0370102) (w 0x2043c7838b01aa 0x3560e6800e8103 0x242442d84c504a5 0x2040d2c44d123e)))) (q (q (q (w 0x6f616f800c836b 0x8c41dc839107d9 0x9c4156822b006e 0x1bb4092874f0d5e) (w 0x1d3c0d587eb0437 0x1f3417484df0b4a 0x1f6409b81fd01b6 0x8ae04080f9001a)) (q (w 0x7f43a787cf08f1 0x8fe1158081026e 0x298c36c84b313fd 0xe1a123c4790f9e) (w 0x11e430687cf15d6 0x4940328247055a 0x4dc0fe80db0fb2 0x8ae040822b047e))) (q (q (w 0x11fa11fc5b50019 0x298c3878089087a 0xacc1da42479406 0xa1e10e8a1304a3) (w 0x150a128c25105e5 0x56c27a824d09de 0x9441068221163a 0x1b5415683b9092a)) (q (w 0x12cc258893f050e 0x91c14f843f0896 0x3c11f812500ca 0x1f3a128c08116c2) (w 0x8342e88287826e 0x14845f685a08517 0x12fc0a8828b0a8e 0x2d8400782470916)))))) (q (q (q (q (q (w 0x101a145c619031a 0x7ec2a284f307ca 0xbc41a3820d05e6 0x18640c682471062) (w 0xa7c128828b096a 0x4940328b61001e 0x2040da822b047e 0x19ec46382f48533)) (q (w 0xa642ae83cd062e 0x194123828b096a 0x2d84007823f024a 0x6d411582510102) (w 0x2426f425196e6 0x94617482510517 0x1d8c1858323038d 0x51401184db09aa))) (q (q (w 0x148429a854b18c2 0xb7432782fb006e 0x1abc2458b61001e 0x3e4391800d024a) (w 0x3c1f2822b0102 0x8ac391808116c2 0x158417482510986 0x322441d4023836a)) (q (w 0x1bb40a2c271055a 0x7f43f58723023e 0x1d3c09286af01c2 0x11e40fe8286823f) (w 0x2d8400783e50e46 0x2dd4006811f0e9e 0x6d401182e909be 0x7f40d5411f8102)))) (q (q (q (w 0x1d3c39187cd01b6 0x2045b081ba8357 0x1f6406d821a838f 0x2040e387230356) (w 0x75208fc11f036a 0x17dc2e881f306ee 0x644591867b02a2 0x1f944aa88c3041e)) (q (w 0x1fac39181450dda 0x38407c81fd001a 0x494357874f023e 0x8c0408b61036a) (w 0x35c0f98a52823f 0x1f2c17a82ed02ca 0x94c33d85db0bee 0x3845b0819d028b))) (q (q (w 0xe40e940e183fa 0x51c38781f30546 0x223c0c88b230b92 0x1b644aa88c3041e) (w 0x2adc044843d055a 0x3841838a0314c6 0x1942c88b61001e 0xc0201cc125047e)) (q (w 0x54425d819d0aa6 0x1b5201cc0810072 0x150426440e187ca 0x12f41dc825d05e6) (w 0x29ec014419182a2 0xab4070821d11ca 0x227430185ed0322 0x11c09280650f9a))))) (q (q (q (q (w 0x169426f8abf087e 0x8fc5b0800f0976 0x54404082e90072 0x6ae0cb80e08323) (w 0x190c29f84d70651 0x9742ed8b3f05e6 0xab41dc8ab7016a 0x91c0d581970342)) (q (w 0x137c55f819101b6 0x12c0a884bd0b4a 0x1945b0800f05d2 0xe40408125047e) (w 0x8fc10880648097 0x2d601c8081024a 0x11e43e781970db1 0x6ac26f81fd026e))) (q (q (w 0x8fc17480b50b4a 0x2d8400780230072 0x271205ac11f0102 0x17cc30186dd0ffa) (w 0x2d0c53d802908ce 0x271c092821d11ca 0x133451c85d28053 0xdb20c8c9c504ae)) (q (w 0xcc0c880890aa6 0x21b4056883b0e22 0xa40708271055a 0x137c50789c71312) (w 0x91c02582e90b4a 0x8fc09280650f9a 0x2045b0800f0072 0x8e08f8023016a)))) (q (q (q (w 0x1ab2014c4310019 0x20409280450046 0x12e23d81d08073 0xd0205ac23706ca) (w 0xe2c35540e19536 0x28043d941ab8d5a 0x386070800e838f 0x2d61d580b500ca)) (q (w 0x16942d181c70861 0x71e03b800d007a 0xe5407041d180ca 0x11c14640e18902) (w 0x20e416c83e90092 0x12657a8036808f 0x342648b03008d 0x38411c80ef09e6))) (q (q (w 0x74405a846900ca 0x74e0b18430808f 0x4bc2188abf0689 0xbbc17a820d051a) (w 0x20e42648b03032e 0x38411c80ef09e6 0x74405a81d308d2 0x122023c065008e)) (q (w 0x17e42e4862b060e 0x3341c2819700ce 0x7bc125825b0602 0x55404a88bf04aa) (w 0x204061804680cf 0x19c17a40b5824a 0xcf4007406782aa 0x1b405a833c819b))))))) (q (q (q (q (q (q (w 0x3be03380e1801e 0x11c036874f0501 0x204061800d01de 0x147c08040ef824a) (w 0x1f3407682b5051a 0x1d3c12a808b13fa 0x92c07780b500da 0x2d4033800f067a)) (q (w 0xd9c23040ed80da 0x19a45ab806f0726 0x36c3e682d90d3e 0x7bc41c812501c2) (w 0x2640b182f505de 0x2d4036874f0ef2 0x122c29a85a080df 0x18402d808500b2))) (q (q (w 0x36c3e6828d0d3e 0xbbc0f782b31072 0x1de404c816305ea 0x212a042c06d0e9e) (w 0xa5c0428723039a 0x1b4076806f08d6 0x19c00781250102 0x136a037c0ef016a)) (q (w 0x17ac01584bd066a 0x5142eb8555025e 0x83c10a819d00ce 0x58c41c82ef05ea) (w 0xae03783010132 0x1b401580090e9d 0xae0378b730202 0x8143e58661125d)))) (q (q (q (w 0x19441144085842a 0x157404282f502be 0x133c3a787e10cf6 0x1b45b981010056) (w 0x21603783010132 0xbb4177814d0f95 0x1d3c3f0867b010a 0x2dcc080802b099e)) (q (w 0x1bc180809900da 0xfec4cb83da810b 0x67403680850f3a 0x3c092808108e6) (w 0x40401584cf00ce 0x1bc180808916e6 0x65c1eb8b5c8057 0x28040928081081e))) (q (q (w 0xe2c3da800d007a 0x19e01587b900ee 0x1b609282cb0101 0xabc03688b10ec5) (w 0x204207819700ce 0x3401e8a01024a 0x1ee403b838b0f6a 0xf7c04040678056)) (q (w 0x103c033891b024a 0xe2c3da8a01032e 0xf409280810f72 0xf60158077001a) (w 0x3a033cafb0f65 0xe2c3af406d82e2 0xf602e803c80df 0x71a02ec06f0ec1))))) (q (q (q (q (w 0x19ca015c03d0056 0x8dc0078341110a 0x204397403d853e 0x2161c5818e80df) (w 0x20204cc5af0155 0x2045c140b581f2 0x3860cd8c168103 0x2aa076c12718e1)) (q (w 0x103405540bd817a 0x3be1c58c648157 0x166207cc02b0d0d 0xc143c541018ad6) (w 0xb6138802c828b 0x10ca005c02b0015 0x1114121414d84da 0x57e1fe83f482ab))) (q (q (w 0x320b1c5a30019 0x169400641718b52 0x71e2d9800c831f 0x320e6c59f0019) (w 0xb3400641d185a6 0x756253800c83a7 0x320f9c2e30019 0xb5c006420585aa)) (q (w 0x856170800c8423 0x3210dc4a90019 0x1064006422b881a 0x362d0800c847f) (w 0x1732121c5910955 0x164417342478b22 0xa062c8856884a3 0x3a143c5910acd)))) (q (q (q (w 0x3c4007410b8216 0x3ce079800e81e3 0x3a086c10d001d 0x11f400740f581ea) (w 0x10e021800e851b 0x3a14bc2a9001d 0x5ec00742998536 0x5e60bc800e82f7)) (q (w 0x3a0bfc17f001d 0x5bc007403f807e 0x5b60b6800e82df 0x3a0c0c181001d) (w 0x45c007429b853e 0x46608c800e822f 0x25d2007c113001d 0x3d409d4113875a))) (q (q (w 0xfc03d413b81aa 0xc60c080310762 0x16203dc94b0d31 0x32c147418182f2) (w 0x1cec07e807a853f 0x1cea03dc113073e 0x145457f81138b7a 0x1ee03d8729078a)) (q (w 0x1b5a151c98b006d 0x44a03dc07b136a 0x14541e2807b0a02 0x44e0f9826080f7) (w 0x28612d80a10ecd 0x90a153c0d5053d 0x1b5a0a0c3f70282 0x1454350824395f6)))))) (q (q (q (q (q (w 0xaa639d807b00de 0x1352157c37f1539 0x1ca419285150a52 0x1bc1ff87310826) (w 0x2c7403842b580f6 0xc3c291832517b2 0xe8c28084c70a86 0x105c34c8727056a)) (q (w 0x1454207839f0e76 0xffc39884130e52 0x1c601b807b00de 0xad614683111375) (w 0x73412880d503b9 0xd45578051007e 0x7840688645100e 0x994130813f09ca))) (q (q (w 0x1ec037803584e6 0x1cec28a8b81033a 0x14045d1832b073e 0x1bc28a839f0e76) (w 0x982028c07100f6 0x3c414940718196 0x1cec028824280f7 0xe7c1548515073e)) (q (w 0x1a40d883da80a3 0x90e18883dc827f 0xe52128c3250671 0x2543e280f90392) (w 0x94c125870d04b6 0x257c18e40f9832e 0xaa601f811884e7 0x2ec5b2813504bd)))) (q (q (q (w 0x105401981e10372 0x2ec06881e0826b 0x34447e82f88177 0x144197827104ca) (w 0x6fc27083ca81a3 0x9c406887290066 0x1cdc267873a81a3 0x34405d82648373)) (q (w 0x6ec38640bb84e2 0x19140dd896a81a3 0x1620dfc0bb0112 0x4720f0c211040a) (w 0x8e414342058702 0x130408e42118b1e 0x9961f083dd0702 0x120a082c02b0209))) (q (q (w 0xae6034829b1592 0xa8a07fc0ff0009 0xacc04482550ab6 0x8dc241828f1592) (w 0x104423882b88547 0xaec15180fe8577 0x11c420884df16e6 0x6dc03b80b5099e)) (q (w 0x1dc17582e90056 0xa8e1fd82ae81ff 0xa22102c205027d 0x2302144c02b0e9e) (w 0xbb410082710faa 0x65c39583788403 0x80439142af8056 0xf1415786ed0512))))) (q (q (q (q (w 0x80601586af0e9e 0xf1424f819d0549 0x80401b81670577 0xabc37682ad04e2) (w 0xac35782890e46 0x2d41e280ff0e9e 0x2314297835681ff 0x1f0c28c41679196)) (q (w 0x17fc4f5869f0f6a 0x92c0fa812906ae 0x20e40b38bd70e46 0x1cec3a782670d5e) (w 0x4a64e881a901fe 0xfec013860f0239 0x4a401b41678362 0x92c5eb87228253))) (q (q (w 0x80613386ae83eb 0x9dc09582810f91 0x255c04f86af02f6 0x4ae04482350ac2) (w 0xacc16483d50e45 0x15844a6828084ef 0xa260ce82350ec6 0x474181803f04ed)) (q (w 0x1d3c14481b1004e 0x4ac3c88089046a 0x674076876304aa 0x3b401f814a8257) (w 0x254135812a81db 0x1cec12a817d0d5e 0x802095c73b03ea 0x4a4095849f1112)))) (q (q (q (w 0x1e72094c0ff0e76 0xe6c391412b8802 0x9ac3578a9b083a 0xab4376414b84ce) (w 0x97c1e8800c82fb 0xc9426a852104e2 0x3fc37682b302fa 0x3401586ae801b)) (q (w 0x142c29b8186801b 0x126c24c893b0bca 0x61e01f805882fb 0x85403dc0d500f5) (w 0x806065826283eb 0x5da10ac17f00b1 0x27a406341779262 0x10c08e40c78192))) (q (q (w 0x88c2a840c9851a 0xba415982cf00b6 0x98e14b80528447 0x1fe213bc2b30f2d) (w 0x1054139428d828e 0xa7a121c2431116 0x1ec1554273846e 0x10440348204852f)) (q (w 0x4f402b42058362 0x81407481170692 0x6c42088069027e 0x3a6020828e80af) (w 0x1aa202bc26d00ad 0x74c074413d846a 0x16406a81bc81d3 0x253a0b6c17902da)))))))) (q (q (q (q (q (q (w 0x1a4208802d03e6 0x7ce0e8898482f3 0xb1c0e781770279 0x19c375417784d6) (w 0x472033c0b10156 0x61e0fa81bd030e 0x6f60de81f500b1 0x70a0fac19706a9)) (q (w 0x16242c184570ada 0x199c36c8b810342 0x19c0fa822909be 0x8a40d984de8387) (w 0x1bc208813f0616 0x1ce2033c0670386 0x28643da405180a2 0x65c06181828387))) (q (q (w 0xa4376429f843a 0x2c414f81c2855f 0x1baa0e1c05100ce 0x19c0e186ed06de) (w 0xa7e014873a8387 0x137a0c1c21d0305 0x65c0c182bd8452 0x19c0e1829f0186)) (q (w 0xcca033c067055e 0x2bec0d5418396e6 0xa9c38641ab8056 0x31320e1c1970f9a) (w 0x7d418642a78f8e 0x7d61e28125008a 0xde2165c0450d5d 0xb360cb802b0d36)))) (q (q (q (w 0xac16541f583ea 0x19c0fa81c285a7 0xf2a0faca8f0387 0x70c0fa873b099e) (w 0x7d454782d283eb 0x1a4a0e1c0670386 0x19c0e186d70056 0x70e114873680cf)) (q (w 0x2d7202ac72700aa 0x90450a806f0822 0x7d602a873b032e 0x1cec0fa876b0089) (w 0x1eca022c06700aa 0x15657d80b10456 0x15602a8afb0579 0x1ee2058c45b03b1))) (q (q (w 0x76602a822b0052 0x2c3417a81f70e01 0x8743a7875d00e6 0x15403382bd0052) (w 0x11da022c1d9008a 0xabc02280670db2 0x1f1c0684045808a 0x114114819b0a02)) (q (w 0x19e0d4816a80ab 0x1ce28087a71701 0x15614f80550386 0xa40e1cb6d0e75) (w 0x7d628688d283b3 0x42202ac1d900a9 0x16242c182d908ae 0x4260fe8b030992))))) (q (q (q (q (w 0x8ba0dec0d50379 0x422055c1a90156 0x72c01b41098a02 0xab413880b883b3) (w 0xcc27c80b982ea 0x2e402f876282eb 0x9c415681090226 0x6f4272803080bf)) (q (w 0x1a5c065844900f6 0x140446987c7071e 0x8a40cd805f0596 0x11402a806f024a) (w 0x17e05580448063 0x9c408980b903b1 0x17e02f804503ea 0x44c02680b90ec5))) (q (q (w 0x11402f879d04e2 0xc4037804518f2 0x1bc092803102b2 0x8ba018c02900aa) (w 0x354102404d8352 0x10f43d283da80bf 0x21fc54b830b0ab6 0x117439f40ab8366)) (q (w 0x11dc1838003060a 0x426114819a8173 0xc420880450156 0x1d3c3fd875c8157) (w 0x2ac0bc810904e2 0xfbc02a80450062 0xa601480550056 0xa2018c8290555)))) (q (q (q (w 0x2d8410b4029847e 0x6ea022c02900de 0xe2c05e87990aca 0x8b401f868a80ab) (w 0x1ecc50a807b037a 0x1c8406581ab00aa 0x2a8c02e81970f9a 0x156226890f15f6)) (q (w 0x1ee413a862104c1 0xa402a830d067e 0xa4011804500de 0x199c2c44055808a) (w 0xa4376844d0716 0x174011822e80bb 0x114037802900aa 0xe2c4ff87b480ab))) (q (q (w 0x6d4014811f0f72 0x11402a81470052 0x1bb40da8028808b 0x11da022c0450dae) (w 0x85c39d80558e4e 0x1ee07a8bd080bb 0xc142f4845509a5 0x2cb4126885b0022)) (q (w 0x142c3ed825b099a 0x460cb8b6b09f6 0x2ae0228029078a 0x10f412e812b07b5) (w 0x25f41048b570642 0x224185815d1176 0x1334069855d0cf6 0x127c4e887db04b6)))))) (q (q (q (q (q (w 0x1d3c1e28029032e 0x2ac022805d0d5e 0x5b406489da80bb 0xa42055c0d500d2) (w 0x32c06a80ab01ea 0x2f636c81ea8157 0x2f436a8b6d0155 0x1a4c36c804508ee)) (q (w 0x116014805d0dda 0x1140148b71042d 0x1cea02ec0450056 0x11602e80450056) (w 0x61a02ec02b0dad 0x37c2af40ab82da 0xf2422f80930e4e 0x65c53d824b04ae))) (q (q (w 0xc2c26840bd81a2 0x163c279880b1116 0x2f4037836300d2 0x2f6022829b0d32) (w 0x2f4065c8a313ed 0x113c46840bd808a 0x8dc00d40d3813e 0x1bc4da84f30586)) (q (w 0x114014819701a6 0x2f602280cb017a 0x32e0b1818f0f65 0x15140fd860301ad) (w 0xb6c211898f05ea 0x1d3410e819709e6 0x163a06bc3c50046 0x8c0b180d708da)))) (q (q (q (w 0x32c014829b078a 0x2f41e28023008a 0x132a06bca150052 0x13cc03481970582) (w 0xa6c1b1804b0b1e 0xfe406540df808e 0xa2084c0450052 0x63c030411387f2)) (q (w 0x37c084811300c3 0x35c03780bd0052 0x1c47240d7808a 0x75c0a883a103f6) (w 0x255417a829d0426 0x32c0c9820f0a0a 0x2f406b80450052 0x1c5b98060800f))) (q (q (w 0x35c05e80450052 0x35c10780291176 0xac0284007817a 0x112c0c84061800e) (w 0x65c4a1809b138e 0x1c393806f017b 0xd8c51d40cb8052 0x2b410040d78536)) (q (w 0x158413f801b083a 0x11406580d70186 0x280403080070052 0x3e2030c0070052) (w 0x18401587370472 0x27da030c007008a 0x1c03088a3143a 0x1baa003c0450052))))) (q (q (w 0x186003804502c6 0x1c36b80230051 0x90c0e040ad80c2 0xa6c1b180690b1e) (w 0x9cc36a40cb8d26 0xbbc17a8221085e 0x32c014815d0db2 0x1c36b8045015a)) (q (w 0x2b40c78332815b 0x1b5a022c007008a 0xf1403540ad8046 0x18402280ad00d7) (w 0xac00386d70052 0x3c0070dae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,12482723869),(3,12886278270),(4,2072817),(5,572010483419422745),(6,76166901892162816131457064),(7,6936696432327499284508),(8,563003285372739608),(9,4169450602750133084177),(10,279807092532163871304199512068),(11,508929300297293829),(13,12482584605),(14,279807698323320320018641911838),(15,202684525636165649),(17,116556353511489),(19,106113677393948),(20,1032288),(21,532505),(22,7969777159096690180192),(24,106114751602732),(26,616558522243603303677815857196),(27,102),(28,1139547059394904129),(29,69826371133531),(30,76471531468848544682090540),(31,79724055724060),(32,106115556016156),(33,112709404557340),(35,1139527813914173484),(36,8523751494),(37,1139527817471950892),(38,16644382840),(39,139103052759068),(40,12885884992),(41,12953551035),(42,105561505398813),(43,527420794343181932181387477020),(44,11678236816),(46,105564390883353),(47,527422909926355672192596148252),(49,64382716314351885700243604),(50,16979787800),(51,864784047456043072),(52,117108257234972),(53,117104498450477),(54,95668316930076),(55,14228652116),(56,12550865022),(57,8389533725),(58,8389156923),(59,8523808833),(60,314466089824223028444051767320),(61,9150503897698661236764),(63,4685981954812540526658),(64,136903425753172),(65,463920795237294130),(66,16711491696),(70,50583239335955),(71,3911115109378759565333),(72,50583239368723),(76,16711688345),(80,32039855016568695046832146),(82,9187478466036428636329),(83,53332421550109),(85,544750443698860624209502371868),(87,382823562593116179),(88,8389238813),(89,1121512863837093929),(90,14228119617),(91,2292184664666079128317842287853608),(92,7379260636064775381016),(93,864784047456559168),(94,4169401056555887304729),(96,117660496150680),(98,12482486297),(99,2576168106049928837801889014923284),(100,64382863906313925277614108),(102,1134975279710961692),(103,869298094726193305),(104,864726316719898652),(105,53332018495517),(106,103916398542876),(107,1139527806666219548),(108,279805582039093753356506120232),(109,53330676506655),(110,1139516821147426860),(112,16107044901),(113,16711024680),(114,307042983687591156904517713964),(116,869297540875780124),(117,76171513943025593854115912),(118,7121285463106096824348),(119,1085497816954896428),(120,102815008776220),(121,120407194820636),(122,120409073868828),(123,986394433884217503),(126,136902687924377),(127,8523841601),(128,69827377872958),(129,869297542688145452),(130,10201587777),(131,1116998818513944672),(133,88521089064988),(134,85222151528476),(135,761933),(136,38387933104198906747781140),(138,1080925487112749084),(139,8117414157133414563868),(140,8117414157133414498332),(141,954869234142969896),(142,8117414157133011845148),(143,1135023662450876481),(145,76170222742974938479468647),(147,139101174472748),(148,1135000023353753721),(150,477902286077393003014421413932),(152,1139547609150513272),(154,7859218300091782864940),(155,696325),(156,117658147291287),(157,102814739431452),(158,7121298999746523037740),(159,7969952814325564178460),(160,67405658196827444154982497),(161,436895895850819604),(162,32039855012065095822385156),(164,35738288906269),(165,9298028300794751361053),(166,106113140441128),(169,184663529318678545),(170,14462819378017684144220),(171,1787996127913115714),(173,279801652513639633353672114192),(175,999917329072070806),(176,88520954478620),(177,16980582526),(179,532378599572174924786105581596),(180,69823418081339),(181,864775246866546728),(183,106113677910044),(184,16980123774),(185,7121298999745919000620),(186,60755311598646697252266028),(187,869297543761887276),(189,106113677860892),(190,2576175541549732124789639733428240),(191,106113677795356),(192,783714856452956188),(193,16106496040),(194,7674714822310257369228),(196,106113677860960),(197,563003284634746939),(198,508960090381361169),(199,16980516990),(200,32040113270985726980554772),(202,3355648005),(204,22542538711045),(205,16107511920),(207,4899315717),(210,8389402709),(211,53198639584163750323159084),(214,38387564200849227018215449),(215,563003284903239712),(216,121510329843740),(219,105563317854232),(220,864759305693036608),(221,12549718044),(222,842252303611559964),(223,864784047187427372),(225,138551350525997),(226,990908478737547305),(227,16174817406),(228,1139445893116928021),(229,7379458821941606801480),(230,14966841470),(231,106115557187628),(232,12953575550),(233,106115691405438),(234,122610245099646),(237,83022322073625),(238,103365905317932),(239,129754989985836),(240,106115691053182),(241,92367030714408),(242,132503030800428),(243,1062952877964754988),(245,68725986836539),(249,12953395326),(254,696339),(255,1613865),(259,136352327786616),(264,626472621396650713031063117868),(266,869290396399943708),(268,3911115109378759630866),(269,122610244640894),(273,2152281908490319315702606541165345761258602520),(274,13489569828),(275,119687788433222472697126937),(279,16643981352),(280,8892235968219517755436),(281,132504104607902),(282,106114751733804),(283,139100906020908),(285,968380035106193552),(286,132504104607788),(290,69827377512498),(291,1135043461646909567),(292,69827377512507),(295,307042983687591156904182169644),(296,463918595274473480),(300,3959717908),(302,436896998114189343),(305,139101174456348),(306,66498779292603294377836572),(307,12953395353),(313,139100771303468),(315,105011884204091),(317,7181017124),(320,1135043461646377057),(321,4169347006763289165849),(322,64382716314351885230440492),(323,1117024661869158497),(324,41874596827891371027791911066821787685),(325,139101106806896),(326,855785095074881556),(331,7121298999197303144476),(332,106115557187612),(333,139100904849436),(336,869297543158374444),(337,8744747601068144787552),(338,102815679848492),(339,5608373207737705922584),(340,66497856775236931906011164),(341,106114751643692),(342,11342651478),(344,477431044229341202),(346,995412628522663964),(348,76472675630912355271278620),(349,959369536309764168),(356,106115691405456),(357,83571205996568),(358,684593327211094044),(359,12953575568),(364,218257487601682),(379,7248453709),(383,463922444504809545),(392,121510733455388),(396,4612235510913878786114),(403,179226167279687),(405,1638599),(406,1753287),(408,594269556058489351434217553961),(409,16107044904),(411,58337681405923516726059052),(413,58336906516547439484903468),(421,66195809639139279408734249),(422,1121506266700120128),(424,4685981958111276752918),(425,1139527266910208084),(430,1824016129241743426),(433,139103053717532),(434,1786060),(437,120960574455916),(445,136902150651962),(446,16711630906),(450,34636696854548),(452,563017030140764226),(453,2040049),(454,1139531116745236588),(457,53332421509152),(458,1139540462862295084),(459,9187446939737579135071),(463,2072825),(471,4685981958111478079547),(475,1080978823225868385),(477,869278846493868072),(478,314473645795063049068214468624),(483,119311307448416),(484,46734814511125),(487,217711691702338),(489,68727060832341),(492,2576168109073461079139300671635460),(505,5637734445),(509,119311441764448),(513,16980123744),(516,136897520140400),(517,68726725287965),(520,119311307055200),(526,53328260309014),(528,47833453600787),(533,16711688288),(540,105561170247744),(546,572024229395660831),(553,119687825542893848597086224),(558,31132533395000822839050244),(559,58829375496242),(568,139103053717600),(571,8389148701),(582,120960573808661),(584,161632437469223),(590,1134990127547465752),(591,5637734436),(598,53332018831380),(603,69826572542014),(609,1135043461646909537),(620,72844901795638527639855148),(622,68723906256925),(625,5839069255),(626,97318121750572),(627,314474552821356563926274613277),(629,161635122069544),(630,6912729135),(632,1080967272178647098),(636,828758550046113836),(643,563017031214702677),(652,16174817376),(669,1085478022927425689),(676,218259970900008),(681,51132995239957),(682,34636696854536),(707,68726725247035),(728,1139527813981962336),(732,4686022496006085288023),(736,106113140965520),(737,1117009266021957653),(744,217706389553168),(745,1783483732595408962),(746,215507366297616),(748,1751958535203815490),(749,216058464190468),(751,4169455099751415824409),(754,224853215133712),(755,224854557212676),(756,1837526928123854914),(759,3252489),(765,1769972933713297474),(767,69826572509222),(771,3252501),(774,3252503),(778,990909029432852621),(779,29017724844893168734535704),(783,3252519),(784,1135012122008191096),(789,33851730937318615227285520),(792,1024107),(796,3350847),(798,3099395317541934088196),(802,10201767965),(806,32039854976030799500132368),(809,982961266750891473479324024836),(811,33249260456030639596224528),(815,3219821),(816,26296571754015242508697604),(818,307041169708493863709141647388),(824,477429394827739140),(825,3800326552497661648912),(826,2576168109073461092650098480005124),(829,218257487716356),(837,72845197015620544632070284),(847,2435177399806872125444),(879,4169428084752130842692),(883,477431043424034834),(906,990910679571980324),(909,19344510362924130330935312),(910,2361467000100271407120),(912,12483231802),(947,3911115109378759475204),(948,35736879603729),(953,1783487582161289282),(957,8389484636),(970,218261245935653),(982,508963388110938159),(995,8389492795),(998,483364),(999,218257487446020),(1004,483348),(1008,409645),(1010,3355811881),(1011,563003286043754525),(1015,68725986992194),(1023,7896071224502715490368),(1026,118761551200325),(1029,9335119974268372779052),(1030,4685981960860659884105),(1031,6788973832908948824137),(1036,2751668243),(1037,797230050293841964),(1038,436895897662758932),(1044,12953313433),(1045,8389361723),(1048,5704663045),(1054,106115422945430),(1056,3579082704007775592465),(1063,12617998511),(1064,69827377856604),(1066,572019282331623504),(1069,8389361715),(1073,69825297104947),(1077,40136872591377),(1081,8523849836),(1085,4685981958111478079550),(1091,106115490078874),(1092,5704548377),(1093,1139531116543770772),(1094,14429913241),(1095,3959791657),(1096,328785314464317460),(1099,46734747664409),(1101,328785314934104084),(1102,548900),(1104,47834460659732),(1105,7583670313),(1106,436895897998303257),(1111,328789163828871193),(1116,8523497531),(1117,53330676416541),(1122,60480052453449),(1125,56630687899686),(1126,4169428084752130941001),(1128,50583239426068),(1130,67626139820052),(1132,68726725247012),(1133,46731391868936),(1137,139102986403949),(1139,6241755172),(1143,14228324419),(1145,69825498669118),(1147,69827377741886),(1152,8523849820),(1154,68725986590749),(1160,8389304349),(1163,50583374045213),(1166,995415928669397190),(1176,12550865071),(1177,68726725288027),(1178,6788973838407111024727),(1185,50583239426073),(1192,7181017129),(1195,5704663065),(1196,106115624067225),(1198,864793391560015936),(1202,2693544428269966901268),(1203,314470926228473253214418092048),(1211,5704736793),(1214,53330676531229),(1217,436862909092601864),(1219,314468810091802611547631894544),(1220,5704851492),(1221,572024230469492798),(1242,884777),(1243,1941545),(1248,571989590349651988),(1251,7584178212),(1252,572024230469492830),(1253,8117522257817988202537),(1254,101163593580654),(1256,598021),(1258,105015911235728),(1261,119860459012136),(1263,69826572148783),(1264,69825498406943),(1269,3173137234747667398660),(1270,382851600072499204),(1275,139096677548096),(1281,5704802324),(1290,5704589341),(1295,84023517447329088113098760),(1297,328785315336847385),(1300,508960090381066257),(1303,5704589337),(1312,131956026736752),(1315,864793388741296153),(1320,26391030734853),(1328,8389533755),(1329,6174711875),(1333,53332488216599),(1341,5704589317),(1342,69823350825001),(1343,120960776314921),(1347,69827377668125),(1348,4169459615997909868581),(1354,572024230268117079),(1355,8389533788),(1358,990910679573168328),(1360,557097),(1362,1135017065582338089),(1368,1085478023464296606),(1380,1139531116745236628),(1384,756636626188566556),(1392,8523849841),(1403,69827377766429),(1404,1121514518205628585),(1405,8389533737),(1409,884803),(1411,1121513418694000809),(1419,118761551200349),(1422,262472608284899501994368417808),(1427,3914970574576625223016298763223127),(1429,8389353501),(1439,2435177405305369804804),(1447,6912614447),(1449,828732158612742247),(1453,218256145448999),(1457,7969822189595405746312),(1461,8389492772),(1462,1024045),(1464,68725986533401),(1465,925741),(1472,8389533732),(1475,136897520074816),(1483,572025879736934462),(1496,122602056810576),(1501,436899746289295377),(1504,1941701),(1506,118210453528729),(1512,136354073247864),(1515,12953542825),(1523,1007657),(1550,16711688379),(1570,62128917061649),(1574,684579032150540312),(1595,79791797634489647120973828),(1638,53332153114653),(1647,117656267792451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2296181 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x11639d87270fdd 0x18606a80690155 0x1cec39381eb0e19 0x2ac15a80608157) (w 0x15434c804500de 0x2dc40dd40458e76 0x2b62bf838880c3 0x11439d80610155)) (q (w 0xb6422940458052 0x1f1c390406181b6 0x140420585010376 0x158426140ab8052) (w 0x2ae01480ab0a72 0x13608f80850099 0xbd417781ef0589 0xab41f584b3092a))) (q (q (w 0x181c31c80a300fa 0x1f1c58185d30bd2 0x2dac0d084511266 0x160c2ad82550ab2) (w 0x102c1e285890c62 0x1f420582a680fb 0x31dc27182ac80fb 0xda051c1a90bde)) (q (w 0xf3c18380cb88ba 0x94c4e884c50146 0x32a051c1a910b6 0x2b41838003060a) (w 0xe03e81a90146 0x2eec0f7812f0c55 0x57445d897d0fce 0x62c626407d88aa)))) (q (q (q (w 0x6a4001869b00fa 0x15b40a284c68007 0x160c0d084510882 0x1f61e28b6b0b12) (w 0x1c44051c2710461 0x1cfa065c82b0376 0x32c2bf83190a76 0x1f603e83c503ca)) (q (w 0x66c23b80a30e7d 0x1f60cd800300fa 0xf3c3ca85711899 0x11dc1e2869b093e) (w 0x134001807d0d36 0x11400380290156 0x13607e87628007 0x954129842100c1))) (q (q (w 0x1c8a030c24b188a 0xc943a7806100e2 0xdc466804c80c3 0x1ee415680850052) (w 0x1bc00380030d5e 0x12e40c68b1c809b 0x148c1ed843d00e3 0x131c2a1830b061e)) (q (w 0x1c203ec3a30f5a 0x1f427a8503162e 0xd2038c3a30f5a 0x1c415683e3065a) (w 0xdc58384170ec6 0x21413e82ad009a 0x11400380290f72 0xd600186af0e9e))))) (q (q (q (q (w 0xa401a811f0089 0x2d8c27c8180806b 0x1d8c20a803300c6 0x9c4034803700c2) (w 0xaec3914033855a 0xdc622867300c2 0x1d3c13882ad0066 0x54431540338d5e)) (q (w 0xbbc17681f102ca 0x1d8a006c00d118a 0xab401b800d0462 0xd4019819b04e2) (w 0x6a401480030d5e 0x1140158045000e 0x1d9c3b982f68007 0x20c40fe825305b2))) (q (q (w 0x157c2bd845f0e4e 0x33340dd870d0496 0x6a434c816b0772 0x291a006c029000e) (w 0xc5c4f540338376 0x107440e808d14d6 0x26c019844f199a 0x36014800d0e4e)) (q (w 0xce34c8067000d 0x20c36f832501b1 0x1ca201ac1a90e4e 0x1c341258035050a) (w 0xdc05d827104e6 0x1c01486990066 0xce006806f0006 0x3cc08684e503b9)))) (q (q (q (w 0x86c0ea80c0806b 0x222c01a843b039a 0x13cc40584c70616 0x1c14d83630b1e) (w 0x30c001800d00de 0x9cc062400d8066 0x27dc0018033001a 0x13cc1b5400d8006)) (q (w 0x8c1b180690b1e 0xe2019c29b0052 0x58c1178033008e 0x3400180070352) (w 0x6a40b1822e8067 0xacc1478004806b 0x222c5e0858e8073 0x1f64044836508d2))) (q (q (w 0xbbc011804b0072 0xc1c2a4402382ba 0xadc01b803d0ba2 0x8840118237000a) (w 0x6a417a82ef041a 0xa4019803502ba 0x360068003000e 0xc006818f0335)) (q (w 0x365b98003800e 0x6a40068085045d 0x70c001400d800e 0x8c035811e8047) (w 0x63c0148003001a 0xc00381a90306 0x1e03480628007 0xa006c8290465)))))) (q (q (q (q (q (w 0x2db43da4023838e 0x2dcc001802302e2 0x1bac2dd86ec8047 0xd60e383328067) (w 0x96a01cc1710005 0x228c3da403d8392 0x11e1368002808b 0x12e3dc838b0f69)) (q (w 0x1040bd81d102e5 0x4f2026c0030046 0x1bb40e8826b051a 0x134357809b017a) (w 0x1d3c3c881c70f6a 0xc01480410072 0x65c06940618046 0xc0a586ec80c7))) (q (q (w 0xe43c880630052 0x1bb2030c02900c2 0x18e01c800303e6 0x1752033c24b0199) (w 0x68c10f8393029e 0x1d9c51188af0746 0x1ed44e3863d0bb6 0x13242668373038e)) (q (w 0x20640cb874f078a 0xdc3578067032a 0xc014804d00c6 0xe603080390046) (w 0x6c0e981cf051d 0x8c001803900c6 0xa41e980348073 0x1a4a026c0390006)))) (q (q (q (w 0x11e001804704d6 0x3241db803f0309 0xcdc034800703c2 0x1c5c0e98336800f) (w 0x10400340618dc2 0x1040308ad102f6 0x1e1998a6102f6 0x1c0748a610d2d)) (q (w 0x13402381c70666 0xe401180030052 0x11e071822e800f 0xc22a8a970069) (w 0x1e00380390052 0x1c7a026c50111b1 0x2e040e3817b0542 0x1a5a030c1970f9a))) (q (q (w 0x65c3e6806101d2 0xaaa030c197120a 0x14a031c30312b2 0x1840034067839e) (w 0xe401180030052 0x186137822e800f 0x1f34035c1c70229 0x2b4201ac035032e)) (q (w 0x8c01a8a6104d6 0xa4a038c0390006 0x2bec038407d8216 0xe40118003006a) (w 0x97c0ed84f8806b 0x51c0b7817f00b2 0x298402086d5027a 0x6f40bf812c80b3))))) (q (q (q (q (w 0xccc0e88059110e 0x1660e380410186 0x65c3e68b8100d5 0x8c001803500b2) (w 0xa2001c0070072 0x1c001803916e2 0x12c2df87b28007 0x102400180770872)) (q (w 0x2439d400796da 0xa600180ff0047 0x64201ac88900c9 0x23bc01a86af0136) (w 0xf14264850f09fa 0x4a43764035833a 0xccc00180290b7e 0x8c39b4007800e))) (q (q (w 0xc0a011c00301fe 0x1c8c14c82c7001a 0x36136817b0b7e 0x343da82630e3d) (w 0x218a006c88f0046 0x1f944c3869f0aaa 0x22bc012819f0406 0x16fc357801f07e6)) (q (w 0x26d42878951006a 0x67400184cd060a 0x11401e86aa803f 0x6740068023003e) (w 0x1ed2006c00301fe 0x6e400fc5190806 0x3fc003800d0047 0x552003cb6d0006)))) (q (q (q (w 0x23c2ed848f0886 0x934182850f013a 0x133413d84c90ab6 0xc0ce87e104b6) (w 0x2c0db4007800e 0x2c357400d8e4e 0x3fc011400b8e9e 0x1e5b680070006)) (q (w 0x142011cbd70d25 0x125c4e4402984ce 0x19242fd85e50ae6 0x2dcc00340358c86) (w 0xe605d85b0800f 0x1d8201ec3270091 0x2d40144045869a 0x14401980298006))) (q (q (w 0x1b82024c003016a 0x15ac01481e30a0e 0x1932014c0030092 0x4c400140498076) (w 0x2a5457c879c80b3 0x149c001857704f2 0x852035c7630006 0x24c441e813d0266)) (q (w 0x1ac390862100e3 0x1ae003804104f2 0x122010c0211305 0x12600189e113be) (w 0x24c409e817f0475 0x8402487210c42 0x150c091850309ea 0x104035832f0746))))))) (q (q (q (q (q (q (w 0x1d3c293805104f2 0x1c357809b0006 0x333445280ea8043 0x1643c886af0042) (w 0x2d402882790052 0xdc117800301c6 0xc05a80510066 0x140443980028043)) (q (w 0xce11780e30053 0x2409440498042 0x12600180490666 0x12437685bf0dad) (w 0x1261998003016a 0x247402cc14107e1 0x3fc28c81b880d7 0x3132041c3330006))) (q (q (w 0x146419940858492 0x11dc12480d0811b 0xac00180070e4e 0x20c0468003036e) (w 0x5f4402886a8057 0xc9440784d50a5a 0xc39384110ad6 0x2ec01681e9006e)) (q (w 0xab413884110e52 0x7e42ca8616805b 0x203c05c88cb118a 0xab406180030396) (w 0x20c016803704e2 0x38c001808d040e 0xccc13882310056 0x17a015c02b000e)))) (q (q (q (w 0x23402e402d82c2 0x1b5a02ec02b0d26 0x17e01583330a32 0x5a423b802d0da9) (w 0x17c02e86d9000e 0xb601580030106 0x86418d842313b5 0x4fc27d850b049a)) (q (w 0x11dc4398245093e 0x20c00186d9078a 0x17401683c7065e 0xb6014802b8056) (w 0x149c5cb80b71391 0xc280856b000e 0x8ba02fc03700bb 0x4a2041c0510856))) (q (q (w 0x1ffa04ec0030806 0xac00383950546 0x28e23887290006 0xa6c1328007037d) (w 0xb2c00380a3018a 0xb404e873b08e2 0x2b8407f40838106 0xac00180830147)) (q (w 0x1cea055c2670107 0xa400180ff0072 0xa601580830156 0x1ee2016c02d0139) (w 0xb411740398806 0x191409d402d8856 0x8dc4058ac9052a 0x20e23883c7072a))))) (q (q (q (q (w 0x163c279838d1015 0x1c04180c50536 0x1cec23881b7078e 0xa4016800301fe) (w 0x14e42be82468107 0xac04185610006 0x1dc0284083805a 0xc016808300ef)) (q (w 0x1c1388134805b 0x2b42014c029005a 0x1bb40158a6100e6 0xb601480070806) (w 0xa401680a30dad 0x27aa014c0030056 0x274410586610242 0x65c45788911136))) (q (q (w 0xac20187628057 0x227440c809502a6 0x9a2015c029032e 0x59c01f8139059e) (w 0x96c044811d022e 0xac0d88041004e 0xa40cb82cb000e 0x165c097871c8057)) (q (w 0x2944105853d0b32 0x1334281863d002e 0x1f3412b855b0992 0x65c17483c5012a) (w 0xcbc01480031032 0x6ec38a8722802f 0xf1c00b84030362 0xa40cb80070056)))) (q (q (q (w 0x19ec11340178596 0x288c44d89d103da 0x13341828007115e 0xae0cb8257032e) (w 0xa200bc017003d 0xc14047402d95f6 0x2c412d8b2b0c62 0x2902039c1971542)) (q (w 0x224064811701ea 0xa428c875f0056 0x9c00380410362 0xac28c871e8057) (w 0xac28c86aa8057 0x1cc0cb87cd005a 0x65c1128029002e 0x132200bc029078a))) (q (q (w 0xae00185271512 0x41a016c42b0071 0x40c00d40398856 0x5a041c00700e7) (w 0x1ce003802900e6 0x1040c481bb00ad 0x5e003801700e6 0x1c00d89b70729)) (q (w 0xdc279802a80af 0x11c402b80d68057 0x1c00180ff0e76 0x40202bc029002e) (w 0x522039c2bf0a5e 0x226001864d09ce 0x224047c3051541 0x13ec53e87691656)))))) (q (q (q (q (q (w 0xc02a88730162 0x15602b8029002e 0xc3c338849905fd 0x94429683130dce) (w 0xdc0128003118a 0xa40d88a7e804b 0x2064012405780aa 0xf1c39483fb0e62)) (q (w 0x5c00181b700ae 0x7fc09f40178052 0xa400b80258822 0xf14166401780aa) (w 0x94014801700aa 0x1d9a00bc02900aa 0x961c280af096e 0x13d44a184470ecd))) (q (q (w 0x26d40cb88190a06 0x7dc59f402994f6 0x255c2ad824d1316 0xc01485ff026e) (w 0x1c9c0db8a870372 0x5c0378003016a 0x245c01e4055806e 0x179c3b98649088e)) (q (w 0x93453d84c90f9e 0x65c4c481b904ae 0x1c9c037809f09ba 0xf60018017016a) (w 0x9c445081750e51 0x1b5c037800702d6 0x27c0018017016a 0x15400b806f007a)))) (q (q (q (w 0x15620186ec807b 0xcca02bc03d04ce 0x1c00184d915c2 0x15e01e818900ae) (w 0x15e02b80830079 0x1c37681770189 0x100c02b82cb007a 0x280c0144083807a)) (q (w 0x15c16580970106 0x7e488803d003e 0x11da014c4030079 0x5c01487910e86) (w 0x9dc391401f803e 0x104201813d02ee 0xc00f8027000e 0xcea014c08d00aa))) (q (q (w 0xa400f8027000e 0x46402189da807b 0xaac36a80f101ee 0x10f401e81a714c2) (w 0x5c05a850110a2 0x7c01380070082 0xcca01ec0030052 0x9c003803d09b2)) (q (w 0x52014c029003e 0x270441885df0506 0x7a4427870d0496 0x1c9c0a3806d11b6) (w 0x1c00f873b0536 0x2d4014809b0372 0x157a00ac003002e 0x270441880c713da))))) (q (q (q (q (w 0x1c9c088824b13be 0x2d4014809b003e 0x222201ec003002e 0x177c2ae8897098a) (w 0xaa44ea829080ab 0xf4386884f0276 0xa6c02781b9002a 0x2d4003801f0e76)) (q (w 0x560148003002e 0xab40dd83b912b9 0x2d436b80150596 0x7c0148003002e) (w 0x2d402f4015800e 0xf60018015002e 0x92438680d5109d 0xf440d81a700da))) (q (q (w 0x1b5c393801f000e 0x5400b80b50052 0xf242af40158006 0x15dc125802984ae) (w 0xc00a81970e46 0x28bc16582a10806 0x7c0138015000e 0x15e00a8afb007b)) (q (w 0x15c28c8331034d 0x5c05a8007007a 0x7c01380150006 0xa6c027858e807b) (w 0x1cec0158007003e 0x5c05a80150372 0x92200ac03d0006 0x2d400a870d0e4e)))) (q (q (q (w 0x6ec01e8003002e 0x1ba00ac01f000e 0xae00b80150806 0x1e443a182490e2d) (w 0x5c00a80030056 0x1c0bb806e807b 0x5400b86e1007a 0x13e02781c4807b)) (q (w 0x13c02bc2490f21 0x543a180030e2e 0x6ec01e801f002e 0x15a00fc01f000e) (w 0x543a180030056 0x40c38b402b802e 0x1bc003801f0056 0x14200ac017002a))) (q (q (w 0x5c05a8015005a 0x1404023401f8006 0x5400f84590b0e 0x19c00a87210036) (w 0x2d400a8051000e 0x1ea015c003002e 0xb608e81170086 0x5439089770d59)) (q (w 0x10f4054802c807b 0xac01380070082 0x2d400a8051007a 0xe2013c003002e) (w 0x8bc0138197009a 0x5c05a801500a2 0x144215801f0006 0xc00b80b5002a)))))))) (q (q (q (q (q (q (q (w 0xe453087b8803f 0x2d402887210806 0x40c00a8003002e 0xc00b80b500a2) (w 0x10ac00a8007003e 0x5c05a801500a2 0x2cc3c7401f8006 0x7c215878e804f)) (q (w 0x5c05a801500a2 0x5e0d280158006 0x7e167803f03cd 0x92c2bb81970051) (w 0x1ee400380dd0e42 0x1ab400180b500a2 0x541e280170042 0xae00380308053))) (q (q (w 0x1c82018c22300c5 0x170c468403984b2 0x8401480c3032e 0xf600a83c5002e) (w 0x6ec01e843d1395 0x5c01080070186 0xf60148015078a 0x5c01080970285)) (q (w 0x54014803d078a 0xc49a849c8053 0x170201ec017002a 0x107c01e80e7005e) (w 0x5c357817b04de 0x2d402880290b76 0x112017c003078a 0x840cb802f1312)))) (q (q (q (w 0xf1405a8017002a 0x142017c0370006 0xa400180b506f6 0xbc04d8259078a) (w 0xf1400b8021032e 0x307401c402f802a 0x65c00180b500a2 0x541e280170042)) (q (w 0x2e1c014802f013e 0xc1e280b50052 0xc540504021802e 0x227403f89c7099a) (w 0x95a014c0150006 0xa4017c24d0126 0x27840184029832e 0x1b6436a807f13be))) (q (q (w 0x9b40bd82670542 0x1040018029002a 0x1943574031800e 0xda018c0170062) (w 0x5ac152870d075e 0xa401886d7036e 0x541e280b5000e 0xeec01140318006)) (q (w 0x8c0b581b68047 0x28540ad89df000a 0x333425688d5088a 0xf1405a80a7013e) (w 0x113c5148a630122 0x8e00180150062 0x742a28b4f006d 0x1fc1e280b512ce))))) (q (q (q (q (w 0x5400380030052 0x8c0a780248053 0xc00a84ad00fe 0x4c26481a10052) (w 0x8c04d8055095a 0xf1406188ef002a 0x1a2c55240138046 0x9b418182cf007e)) (q (w 0x541e2804902f6 0x5c3da823d0082 0x1aba011c0070026 0x4c0248023145e) (w 0x8e00a83c5002e 0x16fc35580dd0e3d 0xac2012c0070026 0xf2403c83cd08be))) (q (q (w 0x92c01782570aa6 0xf1400980b501c2 0x942df8003002a 0x4c0248023145e) (w 0x285400a83c5002e 0xf1400b80130092 0x4c1454023802a 0x2d4011873b0042)) (q (w 0x4e00b8003078a 0x18541b184150571 0x1040bd8069023a 0x3ea00bc363000e) (w 0xfc08e800f0622 0x8f418182cf05a2 0x9c3c8400f8502 0x6bc4c340218026)))) (q (q (q (w 0x40447b871b0a5a 0x1a2c3ab807313c2 0xacc167805b007e 0x1584140823d0606) (w 0x1e4408d87170042 0x1041748013002a 0xa841368003006e 0x3a010c00702f6)) (q (w 0xa84010809900d2 0x54001817b04da 0x1aba007c0070082 0xc003800f010a) (w 0xacc0158302801f 0x1e3438b85771316 0x9b406e85bf002e 0x1c020801302f6))) (q (q (w 0xdc00780650006 0xb2403e81e6801f 0x1040b7817f0556 0x3241888bd0802f) (w 0x3b40ee4021805a 0x8e00382350082 0x21443bd850b07b1 0x9600180150ad6)) (q (w 0x9ac02082c700e1 0xacc0a3813c8053 0xc24788f30976 0x174a015c015000e) (w 0x4c27d80ad02ae 0x114422080030ad6 0x15ac2c1802d802a 0x1040ef402f8006)))))) (q (q (q (q (q (w 0x1c02e8333047a 0xba4017858109e6 0xbe01b80030ad6 0x60008019143d) (w 0x660cb802d0991 0x193452881ed0331 0x2104012850b077a 0x642c0877b088a)) (q (w 0xbc0cb88190f9a 0x15ac007801505d2 0x12442cc40198006 0x19a4296861f09ae) (w 0x109c08784610cca 0x1c8c2bb80371172 0x4c00186ed0052 0x2592012c019000e))) (q (q (w 0x22e426384eb010e 0x22c01b82570512 0x188c0aa85130cea 0x17641ae85fb0cf2) (w 0x9ac14085390aee 0x1c8c12581950ac2 0x1bb4012802b0052 0xc00a800f0032)) (q (w 0x4f2016c0070082 0x39425f8147003e 0x8d400a804109e6 0x2fc558401f800e) (w 0x12e43b1848b02be 0x7c2638369061e 0x1e740158539005a 0x1e4411a8025164e)))) (q (q (q (w 0xa439185770026 0x1c020826b0502 0x1bb400a85610006 0x14b44e6401f8032) (w 0x1c8c2bb8037003e 0x1c376826b0052 0x79a00fc0030032 0x9602080ed052e)) (q (w 0x92015c8b90005 0xacc0158723136e 0x1c00f88f3084e 0xae00180150032) (w 0x125c25980010ca5 0x13242748597152a 0x199433485730c1a 0x239c40c801308c2))) (q (q (w 0xac0018015032e 0x600c801f001e 0x195c2e889d10f9d 0x14b426b8a950346) (w 0xc5f38445049e 0x26d440c8015000e 0x144c32f81548057 0xac1ad8575091e)) (q (w 0x6b44da84cd06e6 0x65c0008841006e 0x1c0018019003e 0xcc000c00f002a) (w 0xa4c08681e68033 0x1043d98021047a 0xd2c07782c7002e 0x1c00a80030f66))))) (q (q (q (q (w 0x5c1c584f0802f 0x7e0098026802f 0x7c0038041002d 0x1f3457d872105d2) (w 0x5e0008019032e 0x9200cc9c9006d 0x123c00c401f8c42 0xdd427a86650aea)) (q (w 0x5c00180150096 0x165a00cc0010026 0xdc2938123072e 0x8c583837d0aee) (w 0xc13780130f22 0x844da86ec8043 0x5c3dc804b0032 0x2ec405240198002))) (q (q (w 0xdc3b181230746 0x9bc0098791160e 0x2d4a010c003002a 0x13cc00f837d0aee) (w 0x1ee4025800304de 0xdc0038001002e 0x8437681970992 0x5c3dc804b0032)) (q (w 0x16fc19940018002 0xe9c0f68034802f 0x21542a283270742 0x13542c784f3101a) (w 0x54293803b09ae 0x238c00e40198006 0xd441f3825d09da 0x135400c849310f6)))) (q (q (q (w 0x10417480370a4e 0x54000801706c6 0x95a00cc003000e 0x38412584cd091a) (w 0x6401b81ad09e2 0x10417483630b7e 0x540018001000e 0x2d6c3b94019801e)) (q (w 0x17fc293803b003a 0x1c5c4f089df006e 0x1c00b86e117ae 0x54001800105d2) (w 0xd4a00bc0130032 0x6400b8037035a 0x3c00980150006 0x1d438740018002))) (q (q (w 0x3e00080070052 0x1d3c0078aa10db1 0x1c3a007c001060a 0x131c27983951172) (w 0x1c001800f06c6 0x43a183050612 0x3fc39d40018026 0x2b418c400f8006)) (q (w 0x4c001856b1202 0x21cc000800f002a 0x5e000800f0006 0x5c14d83630421) (w 0x5400380030ac2 0x5e009800100de 0x1dc00b81050e4d 0x337a00cc0030002))))))) (q (q (q (q (w 0x4436c8271111a 0x1c9c07f80190186 0xc0008077002e 0x2a000c013002a) (w 0x4001801515ee 0x402980c48017 0x2c0328007024e 0x4600482868017)) (q (w 0x54001800b0019 0x44001400b8002 0x6c0a6400d802a 0x4600083e3178a) (w 0x6c0e780cf0541 0x40038af70dda 0x5e13380150006 0x1b8c2bb85b90665))) (q (q (w 0x37400d80050012 0x99c01b8011002e 0x540018001000e 0x11dc00740058016) (w 0x1584002800d0002 0x457b80fe800b 0x1b62004c0150006 0x22e43878bd7011e)) (q (w 0x1439383090006 0xd8454e40058012 0x48c1ff806b00b2 0xc3768b070656) (w 0xe7c57b80e3002a 0x541178061006e 0x1400180770002 0x2400d80008013)))) (q (q (w 0x5457b80028017 0x14c005400d8002 0x1dc00687b9024e 0x1e0038003000a) (w 0xc0028c1d00ed 0x1c00480010036 0x1e3c00680808003 0x280130002)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h3 h26 h28 h30 h44 h50 h52 h58 h59 h64 h81 h91 h105 h122 h123 h125 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2296181 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1182,Z2253,Z3388⟩,⟨(R u1 Z395 1),Z1447,Z2375,Z3820⟩,⟨Z663,(R u128 Z1652 128),(R u50 Z2764 50),Z4010⟩,⟨Z799,(R u101 Z1938 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4129⟩⟩,⟨⟨Z159,Z1202,Z2270,Z3503⟩,⟨(R u26 Z460 26),Z1535,Z2408,Z3950⟩,⟨(R u7 Z710 7),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2806,Z4062⟩,⟨(R u50 (R u26 Z884 26) 50),Z2025,(R (R Z3263 u123 123) u125 125),(R Z4148 u115 115)⟩⟩,⟨⟨Z288,Z1225,Z2332,Z3641⟩,⟨(R (R Z541 u67 67) u73 73),Z1569,(R u128 Z2480 128),Z3970⟩,⟨(R u71 Z749 71),Z1848,Z2875,Z4082⟩,⟨(R Z1021 u83 83),(R u57 Z2080 57),(R u128 Z3306 128),(R Z1021 u83 83)⟩⟩,⟨⟨(R u7 Z337 7),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2354,Z3704⟩,⟨Z594,Z1595,Z2692,Z3990⟩,⟨Z776,(R u101 Z1891 101),Z3052,Z4111⟩,⟨(R (R Z1125 u82 82) u85 85),(R (R Z2168 u105 105) u122 122),Z3323,(R (R Z1125 u82 82) u85 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1187,Z2258,Z3420⟩,⟨Z440,(R (R Z1470 u30 30) u157 157),Z2381,Z3825⟩,⟨(R (R Z678 u30 30) u142 142),(R u37 (R u1 Z1677 1) 37),Z2768,Z4015⟩,⟨Z803,Z1957,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4133⟩⟩,⟨⟨(R Z163 u3 3),Z1209,(R u37 Z2284 37),Z3524⟩,⟨(R (R (R Z490 u66 66) u73 73) u90 90),Z1542,Z2424,(R Z3955 u115 115)⟩,⟨(R u7 Z720 7),(R Z1788 u3 3),Z2813,Z4067⟩,⟨Z970,Z2033,(R u128 Z3294 128),Z4152⟩⟩,⟨⟨(R u7 Z305 7),Z1229,Z2339,Z3651⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1581,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R Z3975 u115 115)⟩,⟨Z761,Z1857,(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4093 u115 115)⟩,⟨Z1076,Z2126,(R u128 Z3310 128),Z1076⟩⟩,⟨⟨(R u7 Z341 7),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2361,Z3745⟩,⟨Z598,Z1606,(R u37 Z2703 37),Z3995⟩,⟨Z780,(R u37 Z1906 37),(R (R Z3102 u122 122) u123 123),Z4115⟩,⟨Z1129,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3328,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1194,Z2262,Z3430⟩,⟨Z447,(R (R Z1496 u89 89) u125 125),Z2386,Z3939⟩,⟨Z688,(R u50 Z1726 50),Z2773,Z4053⟩,⟨(R u26 Z875 26),(R u37 (R u7 Z1973 7) 37),Z3211,Z4138⟩⟩,⟨⟨Z186,Z1215,(R u37 Z2291 37),Z3550⟩,⟨Z497,(R Z1552 u90 90),Z2437,Z3959⟩,⟨(R u71 Z733 71),Z1819,Z2829,Z4071⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2055,(R u128 Z3298 128),(R Z4161 u115 115)⟩⟩,⟨⟨(R u71 Z321 71),(R u26 Z1296 26),Z2343,Z3666⟩,⟨Z574,(R u91 Z1585 91),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3979⟩,⟨Z768,Z1868,(R u128 Z2899 128),Z4101⟩,⟨Z1089,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 Z3314 128),Z1089⟩⟩,⟨⟨(R Z360 u136 136),(R u91 Z1428 91),Z2367,Z3753⟩,⟨Z628,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u37 Z2716 37),Z4001⟩,⟨Z788,(R u37 Z1910 37),(R u57 Z3112 57),Z4119⟩,⟨(R u7 Z1139 7),(R (R Z2217 u105 105) u123 123),Z3357,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨Z155,Z1198,Z2266,Z3471⟩,⟨(R u26 Z454 26),Z1528,Z2394,Z3945⟩,⟨Z702,Z1734,Z2795,Z4057⟩,⟨(R u50 Z880 50),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4143⟩⟩,⟨⟨Z247,Z1221,(R u101 Z2317 101),Z3612⟩,⟨(R (R Z519 u3 3) u27 27),Z1557,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3965⟩,⟨(R u71 Z742 71),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2859,Z4076⟩,⟨(R (R Z1017 u82 82) u83 83),(R u57 Z2067 57),(R u128 Z3302 128),Z4165⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2348,Z3690⟩,⟨Z588,(R u91 Z1590 91),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3985⟩,⟨Z772,(R u37 Z1883 37),(R u57 Z2924 57),Z4106⟩,⟨Z1118,(R (R Z2164 u105 105) u122 122),Z3318,Z1118⟩⟩,⟨⟨(R u71 Z368 71),Z1438,Z2371,Z3810⟩,⟨(R (R Z647 u69 69) u73 73),(R u128 Z1642 128),Z2757,Z4006⟩,⟨Z795,(R u101 Z1932 101),(R u57 Z3123 57),Z4125⟩,⟨(R u7 Z1148 7),(R (R Z2222 u105 105) u123 123),Z3382,(R u7 Z1148 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1183,Z2255,Z3390⟩,⟨(R u1 Z396 1),Z1463,Z2376,Z3821⟩,⟨(R (R Z673 u30 30) u142 142),Z1653,(R u50 Z2765 50),(R Z4012 u115 115)⟩,⟨Z800,(R u101 Z1939 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4130⟩⟩,⟨⟨Z160,Z1203,Z2276,Z3505⟩,⟨Z462,Z1536,Z2411,Z3951⟩,⟨(R u7 Z713 7),Z1765,Z2807,Z4063⟩,⟨Z924,Z2028,(R u128 Z3291 128),Z4149⟩⟩,⟨⟨Z293,Z1226,Z2333,Z3644⟩,⟨Z546,(R Z1574 u27 27),Z2483,Z3971⟩,⟨(R u71 Z751 71),Z1851,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4085⟩,⟨(R Z1022 u82 82),Z2086,(R u128 Z3307 128),(R Z1022 u82 82)⟩⟩,⟨⟨(R u7 Z338 7),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2356,Z3706⟩,⟨Z595,(R u91 Z1597 91),Z2693,Z3991⟩,⟨Z777,(R u101 Z1895 101),(R u128 Z3095 128),Z4112⟩,⟨(R Z1126 u85 85),Z2170,Z3324,(R Z1126 u85 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1189,Z2259,Z3424⟩,⟨(R u26 Z443 26),(R (R Z1471 u30 30) u157 157),Z2382,Z3854⟩,⟨Z680,Z1712,(R u50 Z2770 50),Z4016⟩,⟨Z804,Z1958,(R u128 Z3198 128),(R Z4135 u115 115)⟩⟩,⟨⟨(R Z164 u3 3),Z1210,(R u37 Z2285 37),Z3545⟩,⟨(R (R (R Z491 u66 66) u73 73) u90 90),Z1546,Z2432,Z3956⟩,⟨(R u7 Z722 7),(R (R (R Z1814 u67 67) u97 97) u115 115),Z2815,Z4068⟩,⟨Z971,Z2034,(R u128 Z3295 128),(R Z4158 u115 115)⟩⟩,⟨⟨(R u7 Z314 7),(R u57 (R u26 Z1242 26) 57),Z2340,Z3661⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1582,(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3976⟩,⟨Z762,Z1864,(R u128 Z2890 128),Z4095⟩,⟨Z1077,Z2135,(R u128 Z3311 128),Z1077⟩⟩,⟨⟨(R u7 Z342 7),(R u91 Z1425 91),Z2362,Z3746⟩,⟨Z599,Z1614,(R u37 Z2708 37),Z3996⟩,⟨Z782,(R u37 Z1907 37),(R u57 Z3106 57),Z4116⟩,⟨(R u7 Z1132 7),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3351,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1195,Z2263,Z3445⟩,⟨(R u26 Z450 26),(R (R Z1497 u85 85) u125 125),Z2388,Z3940⟩,⟨Z699,(R u50 Z1728 50),Z2777,Z4054⟩,⟨(R u50 Z877 50),(R u37 (R u7 Z1974 7) 37),Z3225,Z4139⟩⟩,⟨⟨Z187,Z1217,(R Z2299 u173 173),Z3551⟩,⟨Z500,Z1553,Z2439,Z3960⟩,⟨(R u71 Z736 71),Z1822,Z2830,Z4072⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2056,(R u128 Z3299 128),Z4162⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2344,Z3668⟩,⟨Z575,(R u91 Z1586 91),Z2613,Z3980⟩,⟨Z769,Z1869,(R u128 Z2900 128),Z4103⟩,⟨(R (R Z1097 u30 30) u150 150),(R (R Z2142 u58 58) u170 170),(R u128 Z3315 128),(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z362 71),(R u91 Z1429 91),Z2368,Z3754⟩,⟨Z629,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2753,Z4002⟩,⟨Z790,(R u37 Z1911 37),(R u57 Z3116 57),(R Z4122 u115 115)⟩,⟨(R u7 Z1143 7),(R Z2218 u105 105),Z3359,(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨Z156,Z1199,Z2267,Z3472⟩,⟨(R u26 Z456 26),Z1529,Z2401,Z3946⟩,⟨Z703,Z1749,Z2799,Z4058⟩,⟨(R u26 Z881 26),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4144⟩⟩,⟨⟨(R Z269 u5 5),Z1222,(R (R Z2325 u105 105) u125 125),Z3613⟩,⟨(R u91 Z525 91),Z1562,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3966⟩,⟨(R u71 Z745 71),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2862,Z4077⟩,⟨(R (R Z1018 u82 82) u83 83),(R u57 Z2070 57),(R u128 Z3303 128),Z4166⟩⟩,⟨⟨Z334,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2349,Z3691⟩,⟨Z589,(R u91 Z1591 91),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3987⟩,⟨Z773,(R u37 Z1885 37),(R u57 Z2925 57),Z4107⟩,⟨Z1122,(R Z2165 u105 105),Z3319,Z1122⟩⟩,⟨⟨Z386,Z1439,Z2372,Z3811⟩,⟨(R (R Z651 u69 69) u73 73),(R u128 Z1647 128),(R u50 Z2758 50),Z4007⟩,⟨Z796,(R u101 Z1934 101),(R u57 Z3124 57),Z4126⟩,⟨(R u7 Z1149 7),Z2250,Z3384,(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17),Z1184,Z2256,Z3412⟩,⟨(R u1 Z401 1),(R (R Z1468 u30 30) u157 157),Z2378,Z3823⟩,⟨(R (R Z675 u30 30) u142 142),(R u37 (R u1 Z1666 1) 37),(R u50 Z2766 50),Z4013⟩,⟨Z801,(R u101 Z1940 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4131⟩⟩,⟨⟨Z161,Z1205,(R u37 Z2278 37),Z3506⟩,⟨Z479,Z1540,Z2414,Z3952⟩,⟨(R u7 Z714 7),Z1773,Z2808,Z4064⟩,⟨(R (R (R Z938 u3 3) u17 17) u27 27),Z2029,(R u128 Z3292 128),Z4150⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1227,Z2335,Z3645⟩,⟨(R (R Z567 u28 28) u140 140),(R Z1579 u27 27),(R u50 Z2560 50),Z3972⟩,⟨Z754,Z1853,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4087⟩,⟨(R (R Z1046 u5 5) u17 17),Z2117,(R u128 Z3308 128),(R (R Z1046 u5 5) u17 17)⟩⟩,⟨⟨(R u7 Z339 7),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2358,Z3742⟩,⟨Z596,(R u91 Z1598 91),(R (R Z2694 u114 114) u115 115),Z3992⟩,⟨Z778,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u128 Z3096 128),Z4113⟩,⟨(R (R Z1127 u82 82) u85 85),Z2183,Z3325,(R (R Z1127 u82 82) u85 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1191,Z2260,Z3425⟩,⟨Z444,(R (R Z1472 u30 30) u157 157),Z2383,Z3866⟩,⟨Z683,Z1723,(R u50 Z2771 50),Z4050⟩,⟨Z808,(R u37 (R u7 Z1962 7) 37),(R u128 Z3199 128),Z4136⟩⟩,⟨⟨Z184,Z1212,(R u37 Z2287 37),Z3547⟩,⟨Z493,(R Z1548 u90 90),Z2433,Z3957⟩,⟨(R u7 Z723 7),(R (R (R Z1817 u67 67) u97 97) u115 115),Z2817,Z4069⟩,⟨Z976,Z2051,(R u128 Z3296 128),(R Z4159 u115 115)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u57 (R u26 Z1245 26) 57),Z2341,Z3663⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1583,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3977⟩,⟨Z764,Z1866,(R u128 Z2893 128),Z4097⟩,⟨Z1083,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 Z3312 128),Z1083⟩⟩,⟨⟨(R u7 Z343 7),(R u91 Z1426 91),Z2365,Z3749⟩,⟨(R Z621 u5 5),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u37 Z2710 37),Z3997⟩,⟨Z785,(R u37 Z1908 37),(R u57 Z3110 57),Z4117⟩,⟨(R u7 Z1135 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3352,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨Z141,Z1196,Z2264,Z3446⟩,⟨(R u26 Z452 26),(R (R (R Z1498 u85 85) u89 89) u125 125),Z2389,Z3941⟩,⟨Z700,(R u50 Z1729 50),Z2793,Z4055⟩,⟨(R u26 Z878 26),(R u101 (R u71 Z1988 71) 101),Z3231,Z4140⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1219,(R u101 Z2304 101),Z3609⟩,⟨Z506,Z1555,Z2444,Z3961⟩,⟨(R u71 Z739 71),Z1831,Z2841,(R Z4074 u115 115)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2057,(R u128 Z3300 128),Z4163⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2345,Z3670⟩,⟨Z576,Z1588,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3983⟩,⟨Z770,Z1870,(R u128 Z2903 128),Z4104⟩,⟨(R (R Z1098 u30 30) u150 150),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u128 Z3316 128),(R (R Z1098 u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z365 71),(R u91 Z1430 91),Z2369,Z3756⟩,⟨Z635,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u50 Z2754 50),Z4003⟩,⟨Z791,(R u37 Z1913 37),(R u57 Z3117 57),(R Z4123 u115 115)⟩,⟨(R u7 Z1145 7),(R (R Z2219 u105 105) u123 123),Z3372,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨Z157,Z1200,Z2268,Z3500⟩,⟨(R u26 Z457 26),Z1530,Z2404,Z3948⟩,⟨Z704,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z2800 u114 114) u117 117),(R Z4060 u115 115)⟩,⟨(R u50 (R u26 Z882 26) 50),Z2011,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4145⟩⟩,⟨⟨(R Z270 u5 5),Z1223,Z2329,Z3632⟩,⟨(R u91 Z529 91),Z1563,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3968⟩,⟨(R u71 Z746 71),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2863,Z4078⟩,⟨(R (R Z1019 u82 82) u83 83),(R u57 Z2074 57),(R u128 Z3304 128),Z4167⟩⟩,⟨⟨(R u7 Z335 7),(R u91 Z1373 91),Z2351,Z3701⟩,⟨Z591,(R u91 Z1592 91),Z2690,Z3988⟩,⟨Z774,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),(R Z4109 u115 115)⟩,⟨(R (R Z1123 u82 82) u85 85),(R (R Z2166 u105 105) u122 122),Z3321,(R (R Z1123 u82 82) u85 85)⟩⟩,⟨⟨(R u1 Z389 1),Z1440,Z2373,Z3813⟩,⟨Z652,(R u128 Z1650 128),(R u50 Z2760 50),Z4008⟩,⟨Z797,(R u101 Z1936 101),Z3158,Z4127⟩,⟨(R u71 Z1163 71),Z2251,Z3385,(R u71 Z1163 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1186,Z2257,Z3415⟩,⟨(R u1 Z402 1),(R (R Z1469 u30 30) u157 157),Z2380,Z3824⟩,⟨(R (R Z676 u30 30) u142 142),(R u37 (R u1 Z1672 1) 37),Z2767,Z4014⟩,⟨Z802,(R u101 Z1941 101),(R (R (R Z3183 u30 30) u58 58) u190 190),Z4132⟩⟩,⟨⟨(R Z162 u3 3),Z1206,(R u37 Z2281 37),Z3519⟩,⟨(R (R (R Z487 u66 66) u73 73) u90 90),Z1541,Z2420,Z3953⟩,⟨(R u7 Z719 7),(R Z1787 u3 3),Z2811,Z4065⟩,⟨(R (R (R Z943 u3 3) u17 17) u27 27),Z2031,(R u128 Z3293 128),Z4151⟩⟩,⟨⟨(R u7 Z304 7),Z1228,Z2336,Z3647⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u91 Z1580 91),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3973⟩,⟨Z758,Z1854,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4089⟩,⟨(R (R Z1049 u5 5) u17 17),Z2124,(R u128 Z3309 128),(R (R Z1049 u5 5) u17 17)⟩⟩,⟨⟨(R u7 Z340 7),(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2359,Z3743⟩,⟨Z597,Z1603,(R (R Z2696 u114 114) u115 115),(R Z3994 u115 115)⟩,⟨Z779,Z1905,(R u128 Z3097 128),Z4114⟩,⟨(R Z1128 u82 82),Z2185,Z3327,(R Z1128 u82 82)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1193,Z2261,Z3427⟩,⟨(R u26 Z446 26),(R (R (R Z1495 u85 85) u89 89) u125 125),Z2385,Z3868⟩,⟨Z687,(R u50 Z1724 50),(R u50 Z2772 50),Z4051⟩,⟨Z809,(R u37 (R u7 Z1971 7) 37),(R (R Z3209 u122 122) u125 125),Z4137⟩⟩,⟨⟨Z185,Z1213,(R u37 Z2290 37),Z3548⟩,⟨Z494,(R Z1549 u90 90),Z2435,Z3958⟩,⟨(R u7 Z725 7),Z1818,Z2824,Z4070⟩,⟨Z982,Z2054,(R u128 Z3297 128),(R Z4160 u115 115)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1254 57),Z2342,Z3665⟩,⟨Z573,(R u91 Z1584 91),(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3978⟩,⟨Z765,Z1867,(R u128 Z2896 128),Z4099⟩,⟨Z1088,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u128 Z3313 128),Z1088⟩⟩,⟨⟨(R u7 Z344 7),(R u91 Z1427 91),Z2366,Z3752⟩,⟨(R Z625 u5 5),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u37 Z2714 37),Z3998⟩,⟨Z787,(R u37 Z1909 37),(R u57 Z3111 57),Z4118⟩,⟨(R u7 Z1137 7),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3353,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨Z153,Z1197,Z2265,Z3469⟩,⟨Z453,(R (R (R Z1499 u85 85) u89 89) u125 125),Z2392,Z3944⟩,⟨Z701,(R u50 Z1732 50),Z2794,Z4056⟩,⟨(R u50 (R u26 Z879 26) 50),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4142 u115 115)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1220,(R u101 Z2311 101),Z3610⟩,⟨(R (R Z514 u3 3) u27 27),Z1556,Z2450,Z3964⟩,⟨(R u71 Z740 71),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z2855 u115 115) u117 117),Z4075⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2058,(R u128 Z3301 128),Z4164⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2346,Z3689⟩,⟨Z581,Z1589,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3984⟩,⟨Z771,(R u37 Z1875 37),Z2908,Z4105⟩,⟨(R (R Z1102 u30 30) u150 150),Z2161,Z3317,(R (R Z1102 u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z366 71),Z1437,Z2370,Z3757⟩,⟨Z641,(R u128 Z1641 128),Z2755,Z4005⟩,⟨Z794,(R u37 Z1915 37),(R u57 Z3118 57),Z4124⟩,⟨(R u7 Z1146 7),(R (R Z2220 u105 105) u123 123),Z3375,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨Z158,Z1201,Z2269,Z3501⟩,⟨(R u26 Z459 26),Z1534,Z2406,Z3949⟩,⟨(R u7 Z707 7),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z2802 u114 114) u117 117),Z4061⟩,⟨(R u50 Z883 50),Z2022,(R u128 Z3247 128),Z4146⟩⟩,⟨⟨Z287,Z1224,Z2330,Z3635⟩,⟨(R u91 Z538 91),Z1568,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3969⟩,⟨(R u71 Z748 71),Z1846,Z2869,Z4079⟩,⟨(R (R Z1020 u82 82) u83 83),(R u57 Z2076 57),(R u128 Z3305 128),(R (R Z1020 u82 82) u83 83)⟩⟩,⟨⟨(R u7 Z336 7),(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2353,Z3703⟩,⟨Z593,Z1594,Z2691,Z3989⟩,⟨Z775,(R u101 Z1889 101),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z4110⟩,⟨(R (R Z1124 u82 82) u85 85),(R (R Z2167 u105 105) u122 122),Z3322,(R (R Z1124 u82 82) u85 85)⟩⟩,⟨⟨(R u1 Z392 1),(R Z1446 u90 90),Z2374,Z3816⟩,⟨Z653,(R u128 Z1651 128),Z2762,Z4009⟩,⟨Z798,(R u101 Z1937 101),Z3166,Z4128⟩,⟨(R u71 Z1175 71),Z2252,Z3386,(R u71 Z1175 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
