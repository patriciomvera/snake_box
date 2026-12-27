import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2369279 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 16040452267) (lf 16040648871) (lf 141839281831940)) (node (lf 46730922074131) (lf 105565532881048) (lf 572024230804963390) (lf 46730922074131)) (node (lf 270233571774644236) (lf 5704884293) (lf 3219847) (lf 270233571774644236)) (node (lf 29140078338053) (lf 122609976631447) (lf 139654889193596) (lf 29140078338053))) (node (node (lf 11074117765) (lf 3691421747) (lf 16980484301) (lf 11074117765)) (node (lf 30238247673875) (lf 68723570810909) (lf 3195139) (lf 30238247673875)) (node (lf 10805829787) (lf 181426532859980) (lf 117658213859356) (lf 10805829787)) (node (lf 3288653861) (lf 14967070875) (lf 3288653861) (lf 3288653861))) (node (node (lf 9887797121270329483268) (lf 32988906012708) (lf 679987) (lf 9887797121270329483268)) (node (lf 963857191877664914) (lf 12953575607) (lf 3277079) (lf 963857191877664914)) (node (lf 53328528777233) (lf 53331750395921) (lf 116560312827956) (lf 53328528777233)) (node (lf 15771984035) (lf 1135030266031145164) (lf 15771984035) (lf 15771984035))) (node (node (lf 3288604689) (lf 531454995955236886) (lf 2023607) (lf 3288604689)) (node (lf 972878685320454294) (lf 35738356260897) (lf 3162443) (lf 972878685320454294)) (node (lf 123705863938193) (lf 1744981) (lf 1572928) (lf 123705863938193)) (node (lf 1062946280693907596) (lf 140202699579551) (lf 1062946280693907596) (lf 1062946280693907596)))) (node (node (node (lf 10872832132) (lf 3288719405) (lf 7449960491) (lf 10872832132)) (node (lf 15944596496389) (lf 12752142506) (lf 1153061708850118846) (lf 15944596496389)) (node (lf 10537361549) (lf 116561924366468) (lf 100065759117336) (lf 10537361549)) (node (lf 99517413499013) (lf 9076770979996205891734) (lf 99517413499013) (lf 99517413499013))) (node (node (lf 1122313) (lf 3691405331) (lf 1957999) (lf 1122313)) (node (lf 47832447049751) (lf 11658900734476825231388) (lf 3178765) (lf 47832447049751)) (node (lf 12819095707) (lf 15705260236) (lf 139648446742556) (lf 12819095707)) (node (lf 3221536804) (lf 16980336853) (lf 3221536804) (lf 3221536804))) (node (node (lf 112710479126669) (lf 101716973740197) (lf 16510501042) (lf 112710479126669)) (node (lf 13745439023113) (lf 106115691372719) (lf 3211559) (lf 13745439023113)) (node (lf 53330676293657) (lf 5839167571) (lf 138550545711156) (lf 53330676293657)) (node (lf 26941055082509) (lf 1135026967093543068) (lf 26941055082509) (lf 26941055082509))) (node (node (lf 10805715081) (lf 9076653869361651925158) (lf 8389615707) (lf 10805715081)) (node (lf 1270064574955216914) (lf 35738289045536) (lf 3342667) (lf 1270064574955216914)) (node (lf 1335331) (lf 5704810516) (lf 123159530176596) (lf 1335331)) (node (lf 3288719399) (lf 53332689952801) (lf 3288719399) (lf 3288719399)))) (node (node (node (lf 1409392645) (lf 35737416605713) (lf 130857723322538) (lf 1409392645)) (node (lf 46730922074117) (lf 35738221977645) (lf 141304359002305) (lf 46730922074117)) (node (lf 4228128799) (lf 5436399685) (lf 123155503644696) (lf 4228128799)) (node (lf 1368103) (lf 123709622509721) (lf 1368103) (lf 1368103))) (node (node (lf 1677860873) (lf 12148170899) (lf 17114718383) (lf 1677860873)) (node (lf 87421443301523) (lf 69823350956087) (lf 3244303) (lf 87421443301523)) (node (lf 35736342749213) (lf 7315496973) (lf 116559775957036) (lf 35736342749213)) (node (lf 1400875) (lf 15101239453) (lf 1400875) (lf 1400875))) (node (node (lf 148437157003280) (lf 12148162724) (lf 974903) (lf 148437157003280)) (node (lf 17593863946248) (lf 12819292335) (lf 3195197) (lf 17593863946248)) (node (lf 88521357631641) (lf 5839151123) (lf 117659958689846) (lf 88521357631641)) (node (lf 2213825486369090469900) (lf 69825498701911) (lf 2213825486369090469900) (lf 2213825486369090469900))) (node (node (lf 1204243) (lf 9076653868811560468630) (lf 8389607532) (lf 1204243)) (node (lf 10671579283) (lf 141300197630113) (lf 3342687) (lf 10671579283)) (node (lf 801734203301724323) (lf 118761551708356) (lf 123159664394326) (lf 801734203301724323)) (node (lf 4228243495) (lf 6510215200) (lf 4228243495) (lf 4228243495)))) (node (node (node (lf 4630814725) (lf 106114751766673) (lf 1639370194860736556) (lf 4630814725)) (node (lf 46732801122309) (lf 68723839311917) (lf 141304291655872) (lf 46732801122309)) (node (lf 4228112407) (lf 4698177544) (lf 98966515908636) (lf 4228112407)) (node (lf 100617059360931) (lf 549490837693284378) (lf 100617059360931) (lf 100617059360931))) (node (node (lf 9664798852) (lf 1466531) (lf 974899) (lf 9664798852)) (node (lf 118208171548823) (lf 69823216672799) (lf 3178773) (lf 118208171548823)) (node (lf 18143888220177) (lf 1941709) (lf 138550008840236) (lf 18143888220177)) (node (lf 129204227498147) (lf 16980287693) (lf 129204227498147) (lf 129204227498147))) (node (node (lf 1187857) (lf 34638307581975) (lf 2089207) (lf 1187857)) (node (lf 119309428072601) (lf 17114325151) (lf 3277119) (lf 119309428072601)) (node (lf 88521223381137) (lf 14698602707) (lf 139650191573046) (lf 88521223381137)) (node (lf 97318390292621) (lf 12913288357932669026334) (lf 97318390292621) (lf 97318390292621))) (node (node (lf 10403111059) (lf 106115288703129) (lf 17181941996) (lf 10403111059)) (node (lf 33537319477275) (lf 1153027620231053472) (lf 3309935) (lf 33537319477275)) (node (lf 29140078338083) (lf 531476438915268630) (lf 138553498501216) (lf 29140078338083)) (node (lf 12819243183) (lf 1613989) (lf 12819243183) (lf 12819243183))))) (node (node (node (node (lf 1204357) (lf 12819226791) (lf 135255903748262) (lf 1204357)) (node (lf 29139004465171) (lf 12819194011) (lf 572024230268092478) (lf 29139004465171)) (node (lf 270231922305826828) (lf 5704818693) (lf 85772107743256) (lf 270231922305826828)) (node (lf 99517413499043) (lf 9076798002144061571270) (lf 99517413499043) (lf 99517413499043))) (node (node (lf 13221601413) (lf 3557187619) (lf 16980484269) (lf 13221601413)) (node (lf 30238650343447) (lf 68723570745373) (lf 3227907) (lf 30238650343447)) (node (lf 12819112095) (lf 1794253) (lf 123155772080156) (lf 12819112095)) (node (lf 3288653833) (lf 14698569883) (lf 3288653833) (lf 3288653833))) (node (node (lf 86321394720901) (lf 32988906012692) (lf 2023635) (lf 86321394720901)) (node (lf 963870386419851410) (lf 12953575599) (lf 3195163) (lf 963870386419851410)) (node (lf 53330676293661) (lf 6510223377) (lf 117659824472116) (lf 53330676293661)) (node (lf 1053937981860438178) (lf 1008926177527169180) (lf 1053937981860438178) (lf 1053937981860438178))) (node (node (lf 5436088337) (lf 531458844581478422) (lf 16577650871) (lf 5436088337)) (node (lf 972878684850667656) (lf 35738221944865) (lf 3195211) (lf 972878684850667656)) (node (lf 123708011454621) (lf 5704925252) (lf 138551351017536) (lf 123708011454621)) (node (lf 1062944631225090188) (lf 1008928926708973726) (lf 1062944631225090188) (lf 1062944631225090188)))) (node (node (node (lf 1089541) (lf 35737416622125) (lf 16040960235) (lf 1089541)) (node (lf 29139004497941) (lf 12752142490) (lf 1153061708849987774) (lf 29139004497941)) (node (lf 87971467575436) (lf 1630279) (lf 105563317338136) (lf 87971467575436)) (node (lf 12148121765) (lf 9076798002144061472918) (lf 12148121765) (lf 12148121765))) (node (node (lf 1677795333) (lf 12282405043) (lf 201218077835310) (lf 1677795333)) (node (lf 10256632915856673923090) (lf 1564735) (lf 3195149) (lf 10256632915856673923090)) (node (lf 14966579355) (lf 5436448837) (lf 98967589650476) (lf 14966579355)) (node (lf 2550431752) (lf 14698586269) (lf 2550431752) (lf 2550431752))) (node (node (lf 95118293049477) (lf 101167217918116) (lf 2023543) (lf 95118293049477)) (node (lf 18143619751945) (lf 106115691372703) (lf 3227943) (lf 18143619751945)) (node (lf 53330676293649) (lf 6107603027) (lf 139650057355316) (lf 53330676293649)) (node (lf 59926672416805) (lf 1135030265628426396) (lf 59926672416805) (lf 59926672416805))) (node (node (lf 11879456905) (lf 9076653869361651925142) (lf 8523833451) (lf 11879456905)) (node (lf 10671595675) (lf 35738154827808) (lf 3211615) (lf 10671595675)) (node (lf 3615787041520735256611) (lf 14564368595) (lf 1736788) (lf 3615787041520735256611)) (node (lf 4228259887) (lf 6510329936) (lf 4228259887) (lf 4228259887)))) (node (node (node (lf 2483134469) (lf 4362477585) (lf 1941613) (lf 2483134469)) (node (lf 46732801155093) (lf 35738221977629) (lf 141304358772929) (lf 46732801155093)) (node (lf 6375612447) (lf 5436399625) (lf 1245208) (lf 6375612447)) (node (lf 3691307043) (lf 123709622493337) (lf 3691307043) (lf 3691307043))) (node (node (lf 139273) (lf 1499315) (lf 139654017663150) (lf 139273)) (node (lf 100615582834835) (lf 69823350956079) (lf 3260687) (lf 100615582834835)) (node (lf 35736342749209) (lf 1712333) (lf 117659287601196) (lf 35736342749209)) (node (lf 96218878664867) (lf 16980385997) (lf 96218878664867) (lf 96218878664867))) (node (node (lf 1302673) (lf 12349513892) (lf 8523800663) (lf 1302673)) (node (lf 17593863929864) (lf 12819292319) (lf 3277117) (lf 17593863929864)) (node (lf 106113677910173) (lf 14430150867) (lf 123157516910646) (lf 106113677910173)) (node (lf 3984766962290204688420) (lf 53332690001951) (lf 3984766962290204688420) (lf 3984766962290204688420))) (node (node (lf 1543675923) (lf 106115288719541) (lf 68727664902204) (lf 1543675923)) (node (lf 14698111123) (lf 869299194036617376) (lf 3309933) (lf 14698111123)) (node (lf 1351717) (lf 1761367) (lf 1753174) (lf 1351717)) (node (lf 7449468967) (lf 17248821471) (lf 7449468967) (lf 7449468967)))) (node (node (node (lf 2508919334607006007301) (lf 105564995961004) (lf 16980484331) (lf 2508919334607006007301)) (node (lf 83418980732527781374738436) (lf 68723839311901) (lf 141304157438144) (lf 83418980732527781374738436)) (node (lf 6375596055) (lf 5369282568) (lf 100066027552796) (lf 6375596055)) (node (lf 12282290339) (lf 1827035) (lf 12282290339) (lf 12282290339))) (node (node (lf 10201669764) (lf 1466515) (lf 1007699) (lf 10201669764)) (node (lf 118209782161559) (lf 11732417495893667069982) (lf 3195157) (lf 118209782161559)) (node (lf 35736342732825) (lf 1679501) (lf 139649520484396) (lf 35736342732825)) (node (lf 15772000427) (lf 14295867549) (lf 15772000427) (lf 15772000427))) (node (node (lf 2214731785) (lf 279253416822489110) (lf 17114783959) (lf 2214731785)) (node (lf 119309428007049) (lf 9371810785588483047582) (lf 3350935) (lf 119309428007049)) (node (lf 106113677893785) (lf 14430134419) (lf 116561118134336) (lf 106113677893785)) (node (lf 95119232770189) (lf 140202833862875) (lf 95119232770189) (lf 95119232770189))) (node (node (lf 14161240211) (lf 105565532897460) (lf 2089087) (lf 14161240211)) (node (lf 18143888187405) (lf 9445602264933327044768) (lf 3342703) (lf 18143888187405)) (node (lf 3557138469) (lf 122610110882003) (lf 139653010145376) (lf 3557138469)) (node (lf 16040468655) (lf 15839297700) (lf 16040468655) (lf 16040468655))))) (node (node (node (node (lf 1335429) (lf 16040583343) (lf 1925227) (lf 1335429)) (node (lf 46731190509587) (lf 12013887643) (lf 572022031244836926) (lf 46731190509587)) (node (lf 88521223397517) (lf 14295867589) (lf 94568200896536) (lf 88521223397517)) (node (lf 11611185315) (lf 8191327264458147414166) (lf 11611185315) (lf 11611185315))) (node (node (lf 13221798021) (lf 3557187603) (lf 15906480301) (lf 13221798021)) (node (lf 47832447000599) (lf 11658900736126696718380) (lf 3252619) (lf 47832447000599)) (node (lf 14966595743) (lf 1925325) (lf 1277980) (lf 14966595743)) (node (lf 3288637449) (lf 16980386011) (lf 3288637449) (lf 3288637449))) (node (node (lf 95117487743109) (lf 29140413874196) (lf 2023603) (lf 95117487743109)) (node (lf 1253401) (lf 12953575583) (lf 3277083) (lf 1253401)) (node (lf 35736342700049) (lf 123709085556881) (lf 123157382692916) (lf 35736342700049)) (node (lf 1417261) (lf 1135030266031145116) (lf 1417261) (lf 1417261))) (node (node (lf 5436219409) (lf 105015777091735) (lf 8523849851) (lf 5436219409)) (node (lf 972878685320454280) (lf 35738289143856) (lf 3244363) (lf 972878685320454280)) (node (lf 106113677861009) (lf 5704925204) (lf 139650862661696) (lf 106113677861009)) (node (lf 1062946280693858444) (lf 1144037465621479582) (lf 1062946280693858444) (lf 1062946280693858444)))) (node (node (node (lf 1409359877) (lf 4362477615) (lf 15906726059) (lf 1409359877)) (node (lf 46731190542357) (lf 12752076954) (lf 1148553160883421374) (lf 46731190542357)) (node (lf 1302559) (lf 21878194247) (lf 116558433779736) (lf 1302559)) (node (lf 11611185285) (lf 9076798001593970114710) (lf 11611185285) (lf 11611185285))) (node (node (lf 73733) (lf 1482931) (lf 17114718443) (lf 73733)) (node (lf 10256777031044749778962) (lf 35738356211759) (lf 3162383) (lf 10256777031044749778962)) (node (lf 14966579351) (lf 7315529805) (lf 100067101294636) (lf 14966579351)) (node (lf 3221536776) (lf 16980336797) (lf 3221536776) (lf 3221536776))) (node (node (lf 112711552966797) (lf 12349513906) (lf 1040503) (lf 112711552966797)) (node (lf 17593863946260) (lf 140200686117047) (lf 3178801) (lf 17593863946260)) (node (lf 87045020344130017658339344) (lf 5704933395) (lf 105565330604086) (lf 87045020344130017658339344)) (node (lf 59927477755949) (lf 1826911) (lf 59927477755949) (lf 59927477755949))) (node (node (lf 11879587985) (lf 9076626847213796245654) (lf 8523833435) (lf 11879587985)) (node (lf 10537361555) (lf 141300197744825) (lf 3277151) (lf 10537361555)) (node (lf 11476967587) (lf 14295916741) (lf 138552693194836) (lf 11476967587)) (node (lf 7449485359) (lf 6510329888) (lf 7449485359) (lf 7449485359)))) (node (node (node (lf 2483200005) (lf 11215908654132681342992) (lf 68726792478765) (lf 2483200005)) (node (lf 29139004465157) (lf 68723839311925) (lf 141304224555201) (lf 29139004465157)) (node (lf 2080595991) (lf 5436383241) (lf 138548666662936) (lf 2080595991)) (node (lf 3691372583) (lf 123159866687700) (lf 3691372583) (lf 3691372583))) (node (node (lf 204809) (lf 12282388643) (lf 1007735) (lf 204809)) (node (lf 118207768879251) (lf 69823350956063) (lf 3293455) (lf 118207768879251)) (node (lf 53328528793625) (lf 1679557) (lf 123156845821996) (lf 53328528793625)) (node (lf 11745468587) (lf 15101173917) (lf 11745468587) (lf 11745468587))) (node (node (lf 1433745) (lf 1499191) (lf 8523800631) (lf 1433745)) (node (lf 119307817394327) (lf 17114325175) (lf 3326269) (lf 119307817394327)) (node (lf 123705863954589) (lf 14698586323) (lf 1490998) (lf 123705863954589)) (node (lf 3984766960640735870988) (lf 69825498701855) (lf 3984766960640735870988) (lf 3984766960640735870988))) (node (node (lf 3422740499) (lf 101717107974297) (lf 8389607484) (lf 3422740499)) (node (lf 981871590655615122) (lf 1153027620231119024) (lf 3211631) (lf 981871590655615122)) (node (lf 3020202019) (lf 531476438915366982) (lf 138552827412566) (lf 3020202019)) (node (lf 7449600047) (lf 17248821465) (lf 7449600047) (lf 7449600047)))) (node (node (node (lf 11074084997) (lf 105564995944592) (lf 15906726061) (lf 11074084997)) (node (lf 83418980840614172431630340) (lf 33538661785629) (lf 3162371) (lf 83418980840614172431630340)) (node (lf 6375858207) (lf 5369266184) (lf 105563585773596) (lf 6375858207)) (node (lf 12282355879) (lf 1794259) (lf 12282355879) (lf 12282355879))) (node (node (lf 24740957888517) (lf 1482805) (lf 1007667) (lf 24740957888517)) (node (lf 118209782145171) (lf 11732696719620923834398) (lf 3211543) (lf 118209782145171)) (node (lf 53328528777241) (lf 1712209) (lf 100067638165556) (lf 53328528777241)) (node (lf 11745452195) (lf 16980287645) (lf 11745452195) (lf 11745452195))) (node (node (lf 3288473609) (lf 531458844581576742) (lf 17114783927) (lf 3288473609)) (node (lf 828750302635278472) (lf 1581121) (lf 3227975) (lf 828750302635278472)) (node (lf 123705863938201) (lf 14698569875) (lf 117660629778496) (lf 123705863938201)) (node (lf 130303739076749) (lf 140202833862871) (lf 130303739076749) (lf 130303739076749))) (node (node (lf 945853788618670227) (lf 101717040857240) (lf 572024230805094494) (lf 945853788618670227)) (node (lf 33537319477269) (lf 1153027619828400288) (lf 3252619) (lf 33537319477269)) (node (lf 3020201989) (lf 122610110881991) (lf 2064508) (lf 3020201989)) (node (lf 11745452199) (lf 1958087) (lf 11745452199) (lf 11745452199))))) (node (node (node (node (lf 1335443) (lf 1450033) (lf 7449976939) (lf 1335443)) (node (lf 46732801122323) (lf 104465551409306) (lf 1153061708850118878) (lf 46732801122323)) (node (lf 10805813403) (lf 14295801989) (lf 98966247473176) (lf 10805813403)) (node (lf 12148056227) (lf 9076798002144061571222) (lf 12148056227) (lf 12148056227))) (node (node (lf 882795696314450053) (lf 3691405347) (lf 139104127393965) (lf 882795696314450053)) (node (lf 47832446984211) (lf 11658900736126696718364) (lf 3350935) (lf 47832446984211)) (node (lf 10671579287) (lf 1925339) (lf 138548935098396) (lf 10671579287)) (node (lf 26390829498376) (lf 15101288605) (lf 26390829498376) (lf 26390829498376))) (node (node (lf 95118293082253) (lf 32988905898004) (lf 1728691) (lf 95118293082253)) (node (lf 18143619768341) (lf 17114341567) (lf 3178785) (lf 18143619768341)) (node (lf 53328528744465) (lf 1728595) (lf 1474612) (lf 53328528744465)) (node (lf 33538393350181) (lf 1135030266031079580) (lf 33538393350181) (lf 33538393350181))) (node (node (lf 9731940489) (lf 7010591510958326464662) (lf 8389615723) (lf 9731940489)) (node (lf 1269787) (lf 35738289143840) (lf 3293515) (lf 1269787)) (node (lf 123708011454617) (lf 46734747664404) (lf 117661971955796) (lf 123708011454617)) (node (lf 1433647) (lf 1843297) (lf 1433647) (lf 1433647)))) (node (node (node (lf 2483101701) (lf 4362477613) (lf 16040943787) (lf 2483101701)) (node (lf 29138736029701) (lf 11946770586) (lf 141304359002337) (lf 29138736029701)) (node (lf 2214846487) (lf 1753287) (lf 117657945423896) (lf 2214846487)) (node (lf 12148056197) (lf 119311441764505) (lf 12148056197) (lf 12148056197))) (node (node (lf 1677860873) (lf 12148170915) (lf 16040943791) (lf 1677860873)) (node (lf 10256777044239291965458) (lf 35738356211743) (lf 3211535) (lf 10256777044239291965458)) (node (lf 1318945) (lf 5436448781) (lf 105564659515436) (lf 1318945)) (node (lf 3221520392) (lf 16980386005) (lf 3221520392) (lf 3221520392))) (node (node (lf 918828891648401540) (lf 101167217918116) (lf 974935) (lf 918828891648401540)) (node (lf 13745371906056) (lf 140200686117039) (lf 3309873) (lf 13745371906056)) (node (lf 87046200935750735069642768) (lf 6107619411) (lf 116560447045686) (lf 87046200935750735069642768)) (node (lf 59927477723173) (lf 69825498701915) (lf 59927477723173) (lf 59927477723173))) (node (node (lf 7674638256168252833928) (lf 9076653869361651826838) (lf 2072701) (lf 7674638256168252833928)) (node (lf 14698127515) (lf 141300197695665) (lf 3318163) (lf 14698127515)) (node (lf 11476983971) (lf 14564368581) (lf 139652204838996) (lf 11476983971)) (node (lf 4228243499) (lf 53332622835744) (lf 4228243499) (lf 4228243499)))) (node (node (node (lf 4630683653) (lf 106114751783085) (lf 68726792233005) (lf 4630683653)) (node (lf 46732801187861) (lf 35738221912093) (lf 141304291885280) (lf 46732801187861)) (node (lf 6375596059) (lf 5369282628) (lf 94568469331996) (lf 6375596059)) (node (lf 1324087980348203042) (lf 123159866671256) (lf 1324087980348203042) (lf 1324087980348203042))) (node (node (lf 84122371432581) (lf 12282388627) (lf 974931) (lf 84122371432581)) (node (lf 100615985504407) (lf 69823216672815) (lf 3326223) (lf 100615985504407)) (node (lf 53330676293663) (lf 13758931085) (lf 1409068) (lf 53330676293663)) (node (lf 11611234467) (lf 16980385949) (lf 11611234467) (lf 11611234467))) (node (node (lf 11678236816) (lf 34638307680279) (lf 7986667575) (lf 11678236816)) (node (lf 119309428007063) (lf 17114325167) (lf 3244351) (lf 119309428007063)) (node (lf 106113677910169) (lf 14295916691) (lf 138550679928886) (lf 106113677910169)) (node (lf 97318390292645) (lf 12913153249393756520478) (lf 97318390292645) (lf 97318390292645))) (node (node (lf 3025491222364862709779) (lf 106115288719513) (lf 8389492796) (lf 3025491222364862709779)) (node (lf 1286173) (lf 1153027620231119008) (lf 3285391) (lf 1286173)) (node (lf 3557072931) (lf 531476438915366934) (lf 1835104) (lf 3557072931)) (node (lf 11879702695) (lf 1941701) (lf 11879702695) (lf 11879702695)))) (node (node (node (lf 13221568645) (lf 1466419) (lf 139104127639725) (lf 13221568645)) (node (lf 1237015) (lf 68723570810925) (lf 3187075) (lf 1237015)) (node (lf 3468267126628559306774) (lf 876621) (lf 116558702215196) (lf 3468267126628559306774)) (node (lf 100067236438178) (lf 1794203) (lf 100067236438178) (lf 100067236438178))) (node (node (lf 9887797112474236461060) (lf 33538661720085) (lf 811091) (lf 9887797112474236461060)) (node (lf 819742003801809042) (lf 11732696719070564040734) (lf 3227927) (lf 819742003801809042)) (node (lf 35736342732817) (lf 6510223437) (lf 105565196386356) (lf 35736342732817)) (node (lf 15772016811) (lf 16980222109) (lf 15772016811) (lf 15772016811))) (node (node (lf 5435957257) (lf 531458844581576726) (lf 2023639) (lf 5435957257)) (node (lf 972865490711134344) (lf 35738356260913) (lf 3342663) (lf 972865490711134344)) (node (lf 106113677893777) (lf 981902380739747986) (lf 123158187999296) (lf 106113677893777)) (node (lf 1062946280693907620) (lf 140202699612375) (lf 1062946280693907620) (lf 1062946280693907620))) (node (node (lf 29138736029715) (lf 105565532897432) (lf 572024230805094462) (lf 29138736029715)) (node (lf 270233571774644244) (lf 1613893) (lf 3187075) (lf 270233571774644244)) (node (lf 3557072901) (lf 122609976631495) (lf 2080894) (lf 3557072901)) (node (lf 12819226795) (lf 1630375) (lf 12819226795) (lf 12819226795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x160e1bb844104bd 0xf4e05483d3055e 0x15a2c2c16d0011 0x7820aac16102aa) (w 0x13f427245878506 0x162600083210946 0x128a2c5c2210485 0x12ba251c001094a)) (q (w 0x402884a10a02 0x16361ae8448894b 0x9022c7c14905cd 0x129c25b459182f6) (w 0x12de26f84a780a2 0xca226fc04703c9 0xfb22c9c3b5074e 0x117c224459587a2))) (q (q (w 0x16661ab84488b2f 0x9322cdc14307d9 0xd4c1c4459d8462 0x12bc28084e28b3f) (w 0x3d22d0c0510642 0xd5c03e45a38256 0x169e21184788b4b 0xa2a261c5010985)) (q (w 0xb2413345a9858e 0x48e09180568b57 0xb24137c44504dd 0xb1402b45ab8b56) (w 0xb3422e84888b5b 0x16c611082448b5f 0xe1a200c4010919 0x60c12545b388c6)))) (q (q (q (w 0x60e0c182508b6b 0x16de11d82390011 0x16e614882950a71 0x9aa2ddc2950a29) (w 0xb5413545bd8582 0x17061e884808b7f 0xa3a161c2c30b59 0x3ac02b45ad836e)) (q (w 0xf7422d848a8b87 0x15a2e3c48f0b8b 0x14d216bc2d705b2 0xa2216cc5790532) (w 0x138c19045c985a2 0x169607685a48b97 0x17222e1c1b50b85 0xb4c14545c9836a))) (q (q (w 0x173e02b85cd81d6 0x10f423a45d18b92 0x10e421e84808ba7 0x121421a84828bab) (w 0x90c22083668907 0x12161a4837686cf 0x175e09583a107c9 0x176602e805b05d1)) (q (w 0x12822edc46508e5 0x138419045dd8a02 0x7ec02b449f893e 0x2dc02b406d80da) (w 0x6340c2800883f7 0x127427f84b889c3 0x136204dc0010136 0xafc24ec4b309ee))))) (q (q (q (q (w 0x103419442bf80a2 0xa7c12044b98672 0x8cc160828a89b3 0x178604982468bbf) (w 0x78a2f1c12701e9 0xd406745e58376 0x17a618283fa8bcf 0x9122f5c20705e5)) (q (w 0xd406945ed8126 0x52406645ef827a 0x139627283208be3 0xbaa2f7c08d0bdd) (w 0x62c12845f3841e 0x17de1a483648beb 0x1f22fcc14305d5 0x12bc02845fb816a))) (q (q (w 0x86410b8056895f 0xb1407582868bfb 0x29422b825e850f 0x17fe2208364858b) (w 0x2842524601848a 0x88426c46038146 0x181e21d83648c0b 0xdc2304c09301a5)) (q (w 0x80c091460b888e 0xc6a091c26d04d6 0x884130460d8686 0x18460c882708c1f) (w 0xc82309c22d04a1 0x22c06944e989d2 0x17fe2ff82428c2b 0xcec1e04617812e)))) (q (q (q (w 0x12e230cc10b073a 0x33a1cec479073a 0x294067461b8142 0x18762328480819f) (w 0xe1a30fc40f0385 0x90a310c09f079a 0x27c1c346238ba6 0x189e23284748c4b)) (q (w 0xc8e1e583230789 0x16421e2c43508e9 0x9021e5c29f0ba6 0xc9c1e046298ba6) (w 0x11d421d83628c57 0x18be0bd82468c5b 0x15a318c2210b21 0xc8a164c2cb0592))) (q (q (w 0xa3a165c15b02ce 0x18ce02581090b6e 0xbe231ac34906c5 0xa8430b4637858e) (w 0x18ee04985028c73 0x1bc19d80470791 0x18f6023810a8793 0x18fe22784510aa1)) (q (w 0x16da320c39f0515 0xe7c320810b0096 0x42c2e181e08c87 0xc8c32183c10676) (w 0x170c19c83c08b87 0x11c22e1c3230c86 0x6d414646458826 0x170c083815300ae)))))) (q (q (q (q (q (w 0x13dc25946478646 0x127624e80508967 0x76408542bd857a 0x15c0ecc0eb051a) (w 0x192601480de89ef 0xe7c1e083390b0d 0x57c10c80470216 0xb0c23783610646)) (q (w 0x104c08481e08c97 0x11940dd8471051a 0xe2a084c57f0b26 0x18da1c2c3850886) (w 0xb0c0ec438b8926 0x85c0b181d980ae 0x161c08541638432 0x3b42704637808e))) (q (q (w 0x193e08581e50c9b 0x194625684ff098d 0x7820a6c051029a 0xdc19c8009036e) (w 0x42c19980ed0792 0x170c32180470782 0xd8419182cb0c96 0xbca1e4c56108de)) (q (w 0x192c323815f04fa 0x11bc1b08323047a 0x100a1e4c5610792 0x54c27b45c388be) (w 0x192c10c821700ae 0x11bc1b083230792 0xc441ba43238ac2 0x194402843c987d6)))) (q (q (q (w 0x190e19a83fa89ef 0x14da323c15f0c8d 0x42a191c3cb0646 0x10740f1464b8c9a) (w 0x6ec319864b0c9b 0x18e428e859302ba 0x10742c9415d8646 0x18de31b82c28c97)) (q (w 0x164c0dd863303c1 0x192c31b81088ca3 0xe2c23783610596 0x42623783610596) (w 0x11bc1b082cb03b1 0x4260848219042e 0x14920ecc45f070d 0x122a084c6390212))) (q (q (w 0x42419142cb88b2 0x1074328410982ba 0x19140f1415d8b26 0xd940b986330876) (w 0x14742c986010376 0xc8c28580930c72 0x58c0ae41098212 0xe2e31c852482c7)) (q (w 0x426191810902c6 0x14da0b1c4450511 0x1222084c3cb0212 0x58e205840d02c6) (w 0x193a191c0970b15 0x191c1e0833b0672 0xd8416082330c82 0x24c300463388de))))) (q (q (q (q (w 0x18de04982428c03 0x18ce2b086330211 0x12e40eb86430781 0xb2411982870c82) (w 0x864237836100ae 0x24c2fb4217842e 0x158410b8632850f 0x119423842178212)) (q (w 0x5760ae82168973 0x8cc319c1bb0511 0x42416980568c87 0x104c27081e28c8b) (w 0xa3c2b280ed0972 0x11c11981bb05aa 0x7e42c981090c8a 0x164c321821702ba))) (q (q (w 0x164a0aec109042e 0x85c0ae82c10c86 0xe6c24541098212 0x8cc230826a82bb) (w 0x14dc084838a83f3 0x140427a41098796 0x85e190842b09c6 0xe2e212841d0651)) (q (w 0xd8a0dcc1b902e1 0x6dc144439b85fe 0x13d6076828a89c7 0x159611082a10485) (w 0x1742200c40104e1 0x88412e45938466 0x191623084488ba3 0xaea250c4a10001)))) (q (q (q (w 0x1174246449d893a 0x42ee84bc8c8f 0x12ce25980508003 0x17761a480a506ed) (w 0x187a325c60708e9 0x8bc2da461f8402 0x191e16a86468b6b 0x17220c1c22f0305)) (q (w 0x107c2f245c98466 0xf4e22b83d28bcb 0x142258c4b100a1 0x12d402844ad895a) (w 0xc86273832080a3 0x12aa256c4ff0959 0x140425d44ab8a02 0x12ee28084d0896b))) (q (q (w 0x172a250c5010941 0x13f426e44d18a02 0x12fe27e84be89bb 0x142265c4fd0995) (w 0x13bc190405189de 0x135626d84d48643 0xca226dc4570bb9 0x3cc00444e78376)) (q (w 0x13bc11d828e89df 0x88412f44fd8012 0x140611c828e89ff 0x1f227ec39f09fa) (w 0x8ec1ab80b101e2 0x3c6222828a8163 0x172e11982d50511 0x128a277c4ef0515))))))) (q (q (q (q (q (q (w 0x177a2eec223044a 0x8ec27a464f81de 0x8ec319832889eb 0x17f405b81f88c67) (w 0x7e6160827705e6 0x13c2328c42d0821 0x1e406144f1894e 0x115412e40c3824e)) (q (w 0x12de25b830c8ca7 0x19560c981750355 0x180a181c30306d1 0x10aa32bc1950326) (w 0xd9232cc05109f2 0x28403b465b869a 0xd40d74077869a 0xf3c1ea85a08143))) (q (q (w 0x170622985c08cbb 0x197e1a1833f0cb9 0xba2330c08d06c9 0x4ec29146638292) (w 0x106c19446658292 0xad425846678842 0x27c13846698566 0x62c125466b8322)) (q (w 0xbb4138424b84e6 0xd2c1b242ed84da 0x132e26581968cdb 0xe5a337c14905d5) (w 0x44c240467187ce 0x196c25046738222 0x40574675895e 0xd361a4834d0003)))) (q (q (q (w 0x11ec33bc3e70931 0x4cc08d80cc8cf3 0x84c0a282e88cf7 0x19fe248857e8cfb) (w 0x17dc1eb46818ac2 0x13b633684b309da 0x34a336c4230a6d 0x123c2bb402b8056)) (q (w 0x9fa342c57f0d07 0x1a1e12882530456 0x8ac344c2730499 0x1a3601a81aa8d17) (w 0x1842347c14305cd 0x46406646118556 0xae415b84ae8d23 0xbe610382f88d27))) (q (q (w 0x121234ac02f035d 0x109c1944697889e 0xbc09c80d28d33 0x19ae33581ac8273) (w 0x14e234dc1f30359 0x19ac068469d841e 0x1a7e0a284b08cd7 0x195e12e865704bd)) (q (w 0x1a860ba81930351 0x342064c0c90355 0x1062051c1350146 0x85209ac32109e6) (w 0x5dc2504321899e 0x83415982e48833 0x6a40c88268899f 0x1a8e0f6821689e7))))) (q (q (q (q (w 0x6a2011c0230611 0xfb2352c1f303da 0x94a08dc10f0236 0x8c422446a784fe) (w 0x19a4172435d86ba 0x31c1f646a98bba 0x114c1e8836506ee 0x63c00440c78692)) (q (w 0x94c118822f0d57 0xf4423e46ad849a 0x8a425046af88a6 0x8dc00446b1844e) (w 0x6740fd46b3846a 0x9dc164826904d6 0x33431083ec83f7 0x16f611985bc8593))) (q (q (w 0x188611082b104bd 0x138a35ac16f0385 0x13d400484e38472 0x1ad60fe86b48d6f) (w 0xabc35cc13705cd 0x1af609e80cc8d77 0x38a35fc44106ed 0x1682360c371003e)) (q (w 0xfa361c46b08da 0x9c201fc4ad0952 0x8d423086c58336 0x1b2614c82e48d8f) (w 0x18da039c0730155 0x49424545d38ba6 0x177403f8242824b 0x1b2e25784b10942)))) (q (q (q (w 0x91c120808f0bb9 0x84c0a582ea8d9b 0xab40a585a08d9f 0x1b4617282eb0d76) (w 0x68612e81a10481 0xb92369c46908e9 0x1b5611081a18342 0x1b5e04080910941)) (q (w 0x2fa358c6b1095d 0x64c25240bf825a 0x105423946d9832a 0x5e436546db88ce) (w 0x17c02d83ee8d97 0xbd4092806c8dbb 0x1b6166845d05ee 0x496085833b009d))) (q (q (w 0x12c2041c0830485 0xfc41f68065023a 0x17415f42f583d6 0x1b7e149861680bb) (w 0xb3e21882cf0911 0x11ca0fdc46103f5 0x11641674431887a 0xa840458622859f)) (q (w 0x1b861e783ec8c47 0x14b2371c2210481 0x9e412646e582f6 0x7fc10181708dcf) (w 0x113415884808407 0x99e13782668dd3 0x158a137c22d0515 0x9b2375c2a10526)))))) (q (q (q (q (q (w 0x122a376c2350336 0x49c06043db87b6 0x49e1ea84808183 0x1232377c1ff0385) (w 0x1e406046f18c3e 0x3061af844880f3 0xdd2379c46508f9 0x1bd61e885c10876)) (q (w 0xfba18ec3430639 0x52c1f846f78686 0x106c23c43438686 0xb0411982688df3) (w 0x1bf621181e48df7 0xc9c27786ef051d 0x3cc11d80070006 0x1bc08380f481e7))) (q (q (w 0xc00e81d70516 0xa542e94045808a 0x38c034803883af 0x25420c403981c2) (w 0x1af2034c2430482 0x6ec14740e3814a 0x14dc20f86988833 0x174e1ad85fa89df)) (q (w 0x160a03bc22900ed 0x114c37a422988ae 0x86c02a821c88a7 0x1de040807680ab) (w 0x1882018c0310c19 0x13dc0a7421b88aa 0x5fc0bb84a2843b 0x13de01a80d088af)))) (q (q (q (w 0xa2a2c1c40d0511 0xeac19445fb81de 0x34234cc3bb0c43 0x11f2377c147005e) (w 0x9420fac48103ea 0xb1c14446f5830e 0x128426481968dff 0x1326040865a832f)) (q (w 0x16b2380c09306c9 0x17722d6c0ef0b6e 0xee41944703812a 0xc9431547058752) (w 0x1836019860c864b 0x1042315c33908f1 0xb6c101820503ba 0xb5c28081290b26))) (q (q (w 0x13402383290586 0x6dc00285ad0472 0xb942dd850683bb 0x1702101c2e90292) (w 0x10942f4420588ca 0xe2c0f14501830a 0x77427145e9830a 0x1c1e14a854c83bb)) (q (w 0x16b40db81dd0bd1 0x132c33441dd800a 0x16b6084855a8997 0x96e131843904b5) (w 0x1402b80eb0249 0xeb4194412583ba 0x74a2f4c3bf04c7 0x12ba0e9c20f02f6))))) (q (q (q (q (w 0x1c26268820b0422 0x194e11082b10ca5 0x189a385c2110b41 0x76c147470d8542) (w 0x1c460a584a68e1f 0x184a337c20f0cdd 0x24c2f847138316 0x1a3e149868e8e2b)) (q (w 0x8ac38bc2750499 0x8ac13a824e8e33 0x9d61518626849f 0x67a30ac13d0c29) (w 0x21c121416f82de 0x1c7624c85a68e37 0x91a38fc6d709d9 0x3f41f647038e06))) (q (q (w 0x1b9e11686e681fb 0x1a662b686990a4d 0x155c2a783bd0a35 0x1c8e336857c8e43) (w 0x1122392c2350891 0x10dc1b24727846e 0x8cc22447298126 0x1cb632183288e57)) (q (w 0x1472397c6410651 0x1bae3758527052a 0x16e42b1829f0a5d 0x175e2eb83868e63) (w 0x1cce1d6841f0651 0x1b2a383c7070aad 0x2fc1c146cb8302 0x1cd61db8528817f)))) (q (q (q (w 0x15fa036c06d0b5d 0xef42924737889a 0x1cee1a9872a8e73 0x172a39ec1bb0ca1) (w 0x1cfe1df83ad09ce 0x1d061df86430e5d 0x17123a1c48f0af9 0x8cc2df474585aa)) (q (w 0x1d1624787448b7f 0x15522d7c42d0b5d 0x15cc1a984490466 0x1d1e228844f0896) (w 0x15aa3a4c3050651 0x1122394c7290e8e 0x106c1fd474786b6 0x1d361df83288e97))) (q (q (w 0x1d3e2ad82950ad9 0x100a3a8c49100d9 0xf7c2454753885a 0x1d560ac859287bf) (w 0x14ea285c5bb0a15 0x18ac23c85290e66 0x189a2ddc2930522 0x101c3514733852a)) (q (w 0xb9430881a68d47 0x184601b80e4834f 0x126a3abc29508e9 0x56402b475987ce) (w 0x1d7605d85bc8eb7 0x55e0b2815700ad 0xfea3afc2770eb9 0xdc23b0c307031a)))))))) (q (q (q (q (q (q (q (w 0xf8402b4763860e 0x1ae17d848b00d6 0x9dc0ab819d0b55 0xf86394851285f7) (w 0x11222d5c44f0ae5 0x15541a987630d66 0x155a3b2c4510896 0x1d942b54767878a)) (q (w 0x1cfc29b47658b56 0xa4c39b873f8a4a 0x56406f47698522 0x164c3b6c0370ed7) (w 0x1cc416a86b70edf 0x2ec39b87690dd6 0xfea3b4c3e10b56 0x5cc391839b8736))) (q (q (w 0x10dc21c82410b22 0xf142be477188de 0x1d943b487710ee7 0x108c39e85e88ed3) (w 0xa44383851b0a5a 0x108c1cd473d8526 0x10e412081730dca 0x1cf43b38451086e)) (q (w 0x1d9439b84510ed2 0x1d9608485628737 0xca21cdc39b0ac1 0xefc39647678766) (w 0x1cdc39f873c8e5b 0x1cf6148829308a2 0xccc19a8045004d 0x3bc01b804b0652)))) (q (q (q (w 0xa2c35b859301d6 0xb5411985cb0c86 0x1cf439886eb0e0e 0x1cf639b845107c2) (w 0x108c1fd836f072d 0x9042c881730a0a 0x1cf41cd87290872 0xbfc1b1856a872f)) (q (w 0x16440b9872307f6 0x10e41cb838f0482 0x1cf42d5839b086e 0x158439e877308de) (w 0x142c23a8514872f 0xe5c1c885090e8a 0x1ca421a839b0b56 0x1b21c8c73708a2))) (q (q (w 0x1ca431f850f04ee 0x1cdc1c88491089e 0xe5e315832880db 0x142416685af07be) (w 0x124422887290896 0xe6e03687370722 0x146a1efc2770ea1 0x106c29685e9053a)) (q (w 0xf7c21bc5a708f2 0xe4424884510736 0x1ac06e43df8e6e 0xb3405d827702ae) (w 0xe4424882cf0896 0x169c372406b8e6e 0x124422884390482 0xe6c03587370722))))) (q (q (q (q (w 0x7e2035c06d07be 0xa7c290853302b6 0x1d72036c5750542 0x1ac13b806d0896) (w 0x11d41c883e1089e 0x113c0358575086a 0xa42f581ac80db 0x99c17d819101ba)) (q (w 0xb3413b806d0176 0xa61f083910e6e 0x153c1c783530ec5 0x77427a80090212) (w 0xa7c28d852d058e 0xb7439b84510542 0x155c1e2863f0722 0x1ac22883e10052))) (q (q (w 0xe3c36080088053 0x3b403e406b8176 0x2f42eb807c80db 0xb9205ec23706b6) (w 0x48a11bc291041e 0x99e06c812382b2 0x11840ce82d104e1 0x1692168c5cf059f)) (q (w 0x112217dc2330166 0x3b4085436b86d6 0x1f413386188723 0x99e11980b301da) (w 0x42c1d680ed0181 0x11842c9804702b2 0x354091439b8466 0x7d410b847c81ab)))) (q (q (q (w 0x19c1c880088247 0x66c1698057006e 0x9b413580dd033a 0x2ec119846101aa) (w 0xfb2033c361072a 0x126423c40d5826e 0xca4135c41b033b 0xb4e1d683bf04db)) (q (w 0xf0419a818d004d 0x12c1c8c10b073e 0xf161b087310012 0xb4429580430721) (w 0xf1400485490532 0xe5405d823306c2 0xe46230836104ce 0x5cc10386a90481))) (q (q (w 0xcd4199802700de 0x10c085839f0782 0x24168800b00b2 0x8cc1c886270a92) (w 0xd8413383950176 0xa64295400b88c2 0xb92013c5b90a92 0xaac01386270d3a)) (q (w 0x2ec00581dd0d8e 0x36c1698361072a 0x1bb2005c06701b2 0xc0409a404388c2) (w 0x11dc23384690796 0x15fa033c4750c5a 0xef42b5400b8016 0xcc4008803e81b7)))))) (q (q (q (q (q (w 0xa240d881d303a2 0x91c09b814b0556 0x83c0bd82eb05ca 0xfe14880f7099e) (w 0x15f209ac00b01b5 0x189c2b641b1852a 0x11840d8836b03a7 0xdac2b741b18466)) (q (w 0x2c11984610362 0xb841f641b1826a 0xf44102862704cf 0x15242a0838f0a86) (w 0x4d400581b10a96 0x88c0a584ca8017 0x17cc26782e50352 0xa44107817b0b22))) (q (q (w 0x4d636f871d0a2e 0x120c36183130d35 0x4dc17085c108a6 0xfac1f6833f05c6) (w 0x14840d8c3d10686 0xb46149851f071e 0x50c2f9871d0a61 0x4d4168836b0a3e)) (q (w 0x83417441358afe 0x151a168c4b10cd2 0x118412a8233026a 0x50c2f941358016) (w 0xcc6381824085c7 0x15f2199c6270a4d 0xafa1c8c3330e1a 0xb9c08e8343041a)))) (q (q (q (w 0x14a40a183ed0bf2 0x189a08ec6eb0722 0x152428c83918536 0x2c09a811d0a96) (w 0x1d4121400b84aa 0x1ae203ac0730156 0x89404140ab856a 0x47622b83308107)) (q (w 0x4d6098813f0961 0xbac17382130cd1 0x2c2bb43c5826a 0x1c74297400b8ac2) (w 0x26a1efc29d0797 0x90c120817f02ee 0x1ca1f0c44106a2 0x90c0348377097a))) (q (q (w 0x1a6041843d0876 0x145a21ac1410ded 0xb94173820f0286 0xb9c0a183328873) (w 0x2e38c800a88a7 0x129a233c29b08e9 0x17cc2748131027e 0x4c614d86d30db6)) (q (w 0x1aaa234c1890011 0xa4c28b44cb830e 0xa5c28c450f846e 0x10e621c850f0a56) (w 0x52c287c4bf0cd1 0x17dc34b83ed00e6 0x14c2039c2b507a2 0x18f402b403f807e))))) (q (q (q (q (w 0xfc2a0456f81da 0xa240e085e8807f 0xb8e14b82e28b4b 0xad40d7805b0439) (w 0x8dc0bd85f3099e 0x42a10ec291041e 0x1b740d745ab82a2 0x16e6133861c8b5f)) (q (w 0x19cc2e7c0630299 0x7d41f685d787d6 0x17ae19f83ea8bd3 0x1d6a2dcc5b90c4d) (w 0x1ccc2ba415182a2 0x16e2316c5430bf3 0xa442f945b987a2 0x18fe10984b08c7b))) (q (q (w 0x18f40d3812f0c91 0x147a0d3c20f02f6 0x1941f746498e0a 0x1a6e14b85f287df) (w 0x10ec034811b06ed 0xf441bb406987a2 0x1aa601b80088d3b 0xf12355c2910c5d)) (q (w 0x20c08e43c5899e 0xf1614983c5023b 0xdc3b582650c85 0xeb41df80090652) (w 0x17242e681590ade 0x39201bc2330b26 0x5660ac856f0d52 0x1db402b80eb0b55)))) (q (q (q (w 0x9960ee80090096 0x15be11982cf004e 0x8cc16782650a71 0x15bc0d382658c4e) (w 0x2c23180bb017a 0x16ae16985f90466 0xb4c2a4856f0c4d 0x150c23080bb017a)) (q (w 0x112205ec00b0b56 0xa440d345ab86a6 0x1c743758332834f 0x2ec0d383338a2e) (w 0x2f428c852108c2 0x12ca05ec2330016 0x133c03a84c10d9e 0xfc24281b10156))) (q (q (w 0xef41e88255018a 0xdcc1cd45f98466 0x1cc172439b877a 0x17e4295820f0362) (w 0x3141de839b007e 0x14e201fc23304aa 0x27c35f40738c4e 0x1cc0d3c1a70b22)) (q (w 0x1862013c3d1004e 0x15bc076807d0eaa 0x1642c940738466 0x121403a84c10966) (w 0x74c1e88255018a 0x1ce03980ab099e 0x1cc17d856f04c9 0x99c2e04073838a))))))) (q (q (q (q (q (q (w 0x1a5c1bb843b07c2 0x8cc0138073013e 0x9e062846107a2 0xfc01385b90a91) (w 0x69a013c0bd0016 0x1c7428b403f8522 0x118401f833280e7 0x2f41e880270a32)) (q (w 0x1cea013c2330016 0xf142a3403f88c2 0x18d2013c719004e 0xd7a03ac3490792) (w 0xf7c30b407d8746 0x9c29f82d30a3a 0xd6c3b78008817b 0x7742ae80bb070e))) (q (q (w 0x1bac39883cd07a2 0x1194313870d0bd2 0x2c06280bd0ac6 0x156c013853f08c2) (w 0x1db402b40bd804e 0x1274363810d0012 0x12040fa860d0556 0xb3c1858387079a)) (q (w 0x95405d859f06a6 0x43617d823308c2 0x4342ae83d10bd1 0x3dc1de856308ca) (w 0xdda086c00b018a 0x17540fa82bb0232 0x164403484d70882 0xf2c1e8829d023a)))) (q (q (q (w 0x954062803f0aba 0x1a4386856280d3 0x14fc05e810d0a3a 0x157a013c719004e) (w 0xdc0ac4069843a 0x14d42e481dd0b26 0x148c11985cd00d2 0x15142af80c5078a)) (q (w 0x15e2005c0270016 0x157c2a2800b0e66 0x199a005c719004e 0x22013c479075a) (w 0x2c2bf403783ba 0x1a61b684488017 0x61c05ec4f50011 0x8b4128810d831e))) (q (q (w 0xd6c03641598556 0x1b60368008834f 0x155a0d8c4cb04a1 0x14c16d421d8c4e) (w 0xcec027c1ff009e 0x3b4085828b051e 0x7fe0ca821680a7 0x61c036835b0011)) (q (w 0x13a036c251031e 0x3b4085828f077e 0x11ac32c404f89ea 0x6c2132c6e90906) (w 0x8b403642bb845a 0x61c029800880db 0x14e2fa8251031e 0xb3e076870f0215))))) (q (q (q (q (w 0x1b216dc65f062d 0x1841f7406d81ae 0x9ec036839480c3 0x8b4224406d8016) (w 0xbee10786c881af 0xd8a167c2cf0011 0x1c7429643338656 0x151c399857c8677)) (q (w 0x46c056435f85a6 0x1b0c1f48480870f 0xc5c0d1833f05d2 0xd0c08d84b70632) (w 0xc5e14a86d48347 0x12841c3c4bd070d 0x5ec2d880870132 0x17440c984ff0796))) (q (q (w 0x18340a6439b8ab6 0x197c2e183f10616 0x11fc08d84070852 0x158c23284710c3a) (w 0x3dc1ca83730736 0x17440ca819109fe 0x3141af854d0a7e 0x1194374439b8016)) (q (w 0x69e05a81a68747 0xe6e03686ad0735 0xac439982d30aad 0x1ab429e43c98016) (w 0x2c1cd82b10792 0x8ec0d3439b80da 0x156c1698764834f 0xfb42e783ea8793)))) (q (q (q (w 0xf24356853e8797 0x14d21cdc06d0736 0xac411b83c98e3a 0x15142af800b0aa6) (w 0xf861cd806d0d5a 0x15e418b86ad0a89 0x154c158806d07c2 0x1b61cd855f0016)) (q (w 0x1c1c313439b877a 0xfa629e83e18aae 0xe3c2ba83170a85 0x52c1f643ef8562) (w 0xf4c242c19504ca 0xac4260c3d10ca6 0xe8c2a444d787de 0xfa41f783d109ae))) (q (q (w 0x5660ac820487d3 0xfbe1c785510aae 0x15d417d87130a65 0x97226bc2b1071e) (w 0x12161e985d5090a 0x135c295c3d10562 0xe8a1f4c3e907de 0xe6c1f443a387a2)) (q (w 0x17a21f4c06d0016 0x3141e880f708ca 0x15741cd83ef8ac6 0x1b6036838f07d2) (w 0x7741168189059d 0x151435680d90c26 0x15e417d83170a6a 0x154c2af82b10736)))))) (q (q (q (q (q (w 0xcea036c00b00da 0x146c0a1869b0016 0x1c7421c40d98016 0x18aa06cc0d90562) (w 0x35c1ac83c30932 0x1b41ca80d908be 0x114c14d857c81b3 0x155c14d821c859f)) (q (w 0x36429282cf0562 0x1c4206cc06d0016 0xcfc0ff421d826e 0xfac235846d04ba) (w 0x7fe24085d50906 0xb9206cc0d90ac1 0xf24167c20f052e 0x157c00585530562))) (q (q (w 0x84c09f82e88677 0xe4419d8578827f 0x3642af806d0a46 0xcee1e8848481b3) (w 0xd6628d852b0a41 0xd640a185950ae5 0x2c06c838f00da 0x7fe1e881fe86b3)) (q (w 0x1c342b183df0239 0xea41dc826c872b 0x9d4389852e84db 0xe5429f826d0ac6) (w 0x7fc15c82b70962 0x14742ae83d1086a 0x1b400583590a9a 0xfea136c0d9071e)))) (q (q (q (w 0xd66211818b06de 0x14d20cec41f0339 0x151415882cf06b2 0x15e21acc55f078a) (w 0x157c29183590722 0x1b406c826d0aa6 0x69c0d8406d8016 0x2c2aa40d9845a)) (q (w 0xd660c4825084db 0x97a06cc0d906bd 0xe5610f84470c4a 0xd8c195821d09d1) (w 0x9740f983eb07da 0x120c21d846b08da 0x7ce15884810baa 0xba210ec4450729))) (q (q (w 0x13a108c14b0422 0x2410782e9025e 0x62c0c782490a66 0xf4430986ad030e) (w 0x9b400582b103e6 0x14a027c0d906be 0xf4411683ed025e 0x3641af804f0ace)) (q (w 0x1d42ba404f8016 0x14ca029c2b10c3a 0x14c1e8857505f6 0x15b2029c2b10e26) (w 0x13c0298567040a 0x3641af826d0562 0x1b7c2a3404f8a4a 0x14c1e2854080a7))))) (q (q (q (q (w 0x1a6c29b4053809e 0x8742fa804f0286 0xac42cd83cd00a6 0x14e036804f04da) (w 0x1a6c029871d0a65 0x13c2cd83d10286 0x14c1c8857c80a7 0x2d40ec404f809e)) (q (w 0x13c2b0405386b6 0x1d62f28328809f 0xeb41df804b031a 0x3b420c832881b3) (w 0xac418b41f38476 0x9b611d858c8493 0x196a094c12901e9 0xf1428d4087810e))) (q (q (w 0x8dc3478072862f 0x2c1de83170562 0x6540d14073809e 0xbfc158821b0ca6) (w 0xd4c1b983e106e2 0x2c027806d00e6 0x1ccc26085748347 0x68c03983e10562)) (q (w 0x8b42d540738016 0x8b42cb41a388be 0x13c03983530a8e 0xde0d380368437) (w 0xc5e14c87130a2d 0x1c4c29682e30e41 0xd84005853d08de 0x150a195c073009e)))) (q (q (q (w 0x192219dc2b10676 0x9ae1de836104d6 0x8341e883d304c9 0x4fc16782e90a66) (w 0xac4389826b0286 0x86c039804f0676 0xd04253413f8656 0x85e215821709f6)) (q (w 0x119423381590a35 0x5662ab85510a7a 0x9962a483a30a85 0x14cc135c2990c4d) (w 0x99429585750e26 0x1cc10d813f02b2 0x8e422440738016 0xa24094828e827f))) (q (q (w 0x12c01281e28253 0x11c427380370826 0x11d41dd83ab0e62 0x11941a9856306e2) (w 0x8740d840378ac6 0x14e30e83cd00a6 0x94414480250b09 0x14c15581a7045a)) (q (w 0xd4c01b853f06e2 0x1572012c5630a9a 0x1b41de802507de 0x960058073009e) (w 0x147414e819d0a5d 0x12841c384fe806f 0x90c371801502ee 0xca401b82210106))))))))) (q (q (q (q (q (q (q (q (w 0xdcc28e83a90772 0xde005854d018a 0x2414685e30d81 0x14bc271863309ce) (w 0x22029c51d053a 0x5ec29784e30c66 0xee402987630dc6 0xdc15580538752)) (q (w 0x1534036823d04f6 0xd4c012800b00e6 0xf940ec4037809e 0xd4c0d880b1016a) (w 0xdc29f83a9045a 0xde027807300da 0x111c14484990739 0x9ec0ff82ab00a6))) (q (q (w 0x1534027806d047a 0xdc2ae80250016 0x85c1f5405380e6 0x11ac236825d032a) (w 0x17042ea84830152 0x48406f40a98452 0xd5c00480f5003a 0xfe41b8401d86aa)) (q (w 0xa24061816d003a 0xaac116826f04a2 0x1574029853f03fe 0x1534027806d006e) (w 0x76012800b00e6 0x174c147816d08d1 0xa8c297822d0c26 0xcd41e38627073e)))) (q (q (q (w 0x1c3429f835306e2 0xe6201bc51d0ac6 0xcb4029c5a1069e 0xae4203814101f2) (w 0x1abc0fa83ed07d6 0xf4431384b9040a 0x158c23280370aba 0x1b4012851d003a)) (q (w 0x1cc005854d009e 0xb3c1698522803b 0x154c15883c90abe 0x9600e800b0abe) (w 0xac417d87130a69 0xde2bc82490a8a 0x1340ed84fd0781 0x9401b404d8216))) (q (q (w 0x742af800b0aa6 0x167423482528017 0x961488590803b 0x52c174806507e1) (w 0x13e1ea80d4806f 0x25419781c90081 0x12a407480ff0202 0xcc425984ad098a)) (q (w 0x1b61f882f500ca 0x1ce175811d0c7d 0x15fa019c0330db1 0x1c24368400b8016) (w 0x13c1a640958d76 0x5fc0bb87150e02 0x2c628285310c02 0xefc1d681f30011))))) (q (q (q (q (w 0x13ca05ac1dd01b2 0x1202061c2ab05be 0x35623683cf04ce 0x2c614880b50161) (w 0x14c426484570c01 0x654258871d0a0a 0x2c41588653006e 0xb42058c04f0522)) (q (w 0x2c206cc60108ae 0x132406c40b18016 0x18240178149009e 0x2c4281851f0292) (w 0x137a058c2930016 0xca40048427008a 0x77432184f50512 0x8cc2e685c900ae))) (q (q (w 0x115c2ee8240808b 0x2ac36784cf0962 0x2c42ff80870132 0x14c436586cc81b3) (w 0x8cc14580ef008a 0xbd4032833d0a9e 0xaac15882b3040e 0x5242c782eb07e2)) (q (w 0x2c405580d90a1a 0x18ec2ff40458016 0xacc03640d98dbe 0x163c04182eb0dc2) (w 0x364286851f0292 0x2c05880ab008a 0x17fc14883c8808b 0x11428885690126)))) (q (q (q (w 0x89438d40458016 0x8f40d2820280db 0x20e049814901a6 0x24c01781770ce9) (w 0xad4159802f801e 0x24c06986010106 0x142c14a85790292 0x1452041c0450016)) (q (w 0x24c2ff40ab8e66 0x2c04180ab0163 0x1d3c0e94083808a 0xf0a022c0450106) (w 0x342041c62b0c82 0x1b6c38540ab8dba 0x116022856081b3 0x151a06fc00b0a25))) (q (q (w 0x135427440f5808a 0xccc235846d0552 0x12ec15441018876 0x40423f81ed095e) (w 0x13c01b82e905ce 0xe5a01bc14907e2 0x82c32f83ad080a 0x11bc1f683f1006e)) (q (w 0x12640a482e901ee 0x34a027c0df008a 0xfc40468369062a 0x149201bc149006e) (w 0x1141738037052e 0x13c06f814908de 0x12fc05784f6809f 0x40615a82b10cd2)))))) (q (q (q (q (q (w 0x5241f683d10992 0xaa425d84bc8243 0x19406882eb015e 0xad4158812100be) (w 0xfb41e883f10992 0x17c28740658292 0x23406680d3015e 0xfb41f883d100ca)) (q (w 0xad415881490992 0x1961a1812080bf 0x13a090c29705d5 0x11a2027c0df00ca) (w 0xefc1d6825103e6 0x13b2032c52303ba 0x5060d786a50196 0x14d407a822b00c9))) (q (q (w 0x16d400e4065809e 0x14d4032827f003b 0x196027800b01ea 0x12040d780cb0c0d) (w 0x181c0a0847e8297 0x4cc0a581af0196 0x32e10782e9028a 0x506004818f04a1)) (q (w 0x9bc076822b0b4a 0x32e06582ab0a46 0x32c0a5c27f0d59 0x37c00580f500ca) (w 0x13c41eb4065809e 0xba4240820d0cf6 0x12fc15880ae8197 0x4e406582b50cd2)))) (q (q (q (w 0x17dc1a5813b019a 0x23426483650c0e 0x13e02780df00ca 0xcb423f86a30405) (w 0x118c061406587e2 0x194158853d0466 0x152406a84650502 0x31c31685070292)) (q (w 0x1524232862708e2 0x17d428240658a0e 0x189c14c822d015f 0x119401b40c38a2a) (w 0x197419683f08197 0x84c0a48471080e 0x120423f8663041a 0xf5425984d30552))) (q (q (w 0x84c2c780cb0902 0xda065c663041a 0x198a01bc0cb0722 0x1940618037041e) (w 0xde0058045009e 0x189c1158299015d 0x2be15885150a12 0x31c26486950201)) (q (w 0x17c0a4862705be 0xaac086868680bf 0x52417582970a4e 0x2bc02f826b041e) (w 0x1140278065006e 0x11ec16e83610016 0xdc0b98612806f 0x11ec1b080450a8e))))) (q (q (q (q (w 0xb64313403785ba 0x1142a287130af2 0x11ec16e8361009e 0x184c2a2404f806e) (w 0xb741b08045006e 0xde027817308f6 0xca2022c145095d 0xed40f9404f876a)) (q (w 0x62402fc009074e 0x642ee40658c26 0x1960ee80648033 0xca2057c1330d3d) (w 0x18ac20d80c3874a 0x88431b40c788f2 0x11609980448197 0xa6406ac0650a6d))) (q (q (w 0x3d62fd804e81bf 0xac4080c7190aa9 0x149406f8626821b 0x37e01b85470722) (w 0x15f209cc0350cd5 0x37e2be873301be 0x3320acc46104d1 0x90a0cac13b011a)) (q (w 0x7f40b7419d844a 0x69e22c875282df 0x1caa0e4c45d0b7d 0x8cc2e641d388ba) (w 0x1ae1a9806a83b7 0x10020f6c2350d89 0xa4c03941ff88ba 0x36614c80d880e7)))) (q (q (q (w 0x362101c4630ebd 0x175412f40d98416 0x162a08ac117022a 0x97a04bc0970526) (w 0x43e0878673087a 0x1f208bc3b7006d 0x1f606b807b80f6 0xdda019c02d0065)) (q (w 0xa6429640d7869e 0x84e11d8008840b 0x103414742178892 0x4fe09f82168437) (w 0x143210bc2330c89 0x11ec16e800b006e 0x5e426c400b889a 0x91a0bcc4a30bba))) (q (q (w 0x5e404c81818302 0x8a622680de843b 0x2c124c3b70a49 0x1c4c29b400b8452) (w 0x151c08682cf04a7 0x2e289800b078a 0x45a011c3370045 0x16ca086c525089a)) (q (w 0x17dc1b28573068e 0x741fa83f304fe 0x65429b809f018e 0x3140868297011a) (w 0x76226803705ba 0x151a063c2930491 0x113401b80c7003a 0x78a00ec44d01be))))))) (q (q (q (q (q (q (w 0x39c07f40c78096 0x23417382ab04de 0xdc03285250276 0x14da032c01d089a) (w 0x19400e813b0be6 0xde22680370492 0xdc00e80b10a8d 0x178200ec44d01be)) (q (w 0x83c12940198032 0x105c23b403785d6 0xf6426884ea80cb 0x7415784db01bf) (w 0x45e20786b4821b 0x3062fd84f50181 0x14ec29481bb01e9 0x103c02740f58af6))) (q (q (w 0x16820cac3dd091a 0x78e36986db00ca 0xdc0a28133055a 0x17ec0ca828884cb) (w 0x70a0cac45b045a 0x6542bb41c3864a 0xfcc24442678556 0x11740f6861f0c8e)) (q (w 0x15442b8807904f7 0xa2c0e280c504ce 0x149411682ab0512 0x99401b81490276) (w 0x1552132c01d0afe 0x1e414481c504f6 0x8b414580c506e6 0x11740f681c284cf)))) (q (q (q (w 0x11bc1b082670aa6 0xa2c03c8289038a 0x5240628373045a 0xafc0f3801d0afe) (w 0x1b4c36d8065021a 0x4cc155801d04ca 0xde01b8149028a 0x94a086c5f50a6d)) (q (w 0xec0374037806e 0x141a2804900aa 0x15c207861f0652 0x14cc22d83dd091a) (w 0x14b2002c0eb0a6a 0x8b4144853504f6 0x128c36b802a8077 0x15c02c84b1095e))) (q (q (w 0x1234100861f02d2 0xb64299845b07ba 0x240c486a68057 0xb7403b802b09c6) (w 0x39c144829908de 0x3ac27a80c504aa 0x12c2015c22d0516 0x6f409284a300b2)) (q (w 0x334048814102d2 0xa2c073828900ee 0xac05284f5045a 0xdc17082ad055e) (w 0x8040aa402b8556 0x14cc22d83dd091a 0x6f402b404985b2 0xa2416c81610282))))) (q (q (q (q (w 0x8b414580eb09ea 0xaac01585f508de 0xa6c18b8037045a 0x804323402b806e) (w 0x124299800507ba 0x17ec144828b05ba 0xea002c52d045a 0xa2c002837300f2)) (q (w 0x11bc06285f5045a 0x14d2002c22d0532 0x8b414c80050bea 0x11741168138800b) (w 0xb7c01580050a36 0xaac01b829b05c2 0xaac00e828901ea 0xdc14c829b045a))) (q (q (w 0x187c24d8488800b 0xf3424d848a8057 0xb8423782dd07da 0xdc00282ab07ce) (w 0x1600e857f08b2 0x168a01bc1c1009d 0x23407f403b8742 0x1600285468093)) (q (w 0x27c027c2810391 0x1be088869080ab 0xf8a002c1d70009 0x15ca03bc12b0742) (w 0x52a03cc7430b8a 0x3fe16e80f5818a 0x1224315840f0e5d 0x7040a041258512)))) (q (q (q (w 0x17ec194412b845a 0xa2427a83bf0256 0x124292412b845a 0x39c2bb81490256) (w 0x1e42be854704de 0x30a024c2ab000a 0x18ac23c8289081a 0x149c1da85788187)) (q (w 0x4ae2e3857681cf 0x9ba0aac3590d6d 0x102c194407d80fa 0xdcc1b0807c82c3) (w 0x1f607f82ab08ba 0x574315816108f1 0x198429241618912 0x1f42a341698692))) (q (q (w 0x8b40aa40498092 0xa2c03d81d280fb 0x5b40a041558456 0x50611584f50512) (w 0x7fc1c683470cc1 0x166c1e680cd013e 0x11740958525011a 0xaac22e81388257)) (q (w 0x3fc02482e105be 0x1822024c547045a 0xb84017c5b1005e 0xabc15680930486) (w 0x142ab80490442 0x2c605880488273 0x7ac037805d0c11 0x154066405d85d6)))))) (q (q (q (q (q (w 0x8f416e80c505c2 0x4e402480930162 0x2c6065804880ab 0x176049801d00b9) (w 0xba058c0b10092 0x12404982ad055e 0x4e6027852c805f 0xa2409c81bb0e99)) (q (w 0xaac11e80cd013e 0xefc03a4139818a 0x2429681730096 0x87c1198239048a) (w 0xaac27a83ad0272 0x1d4027851a80eb 0x33404f823d018a 0x2c41498291005e))) (q (q (w 0x154024809305ba 0xbc0a48576805f 0xa242078766809f 0x87c22e83db0912) (w 0x171c06582430aa2 0xbc170804f091e 0x15402480930556 0xbc1438048805f)) (q (w 0x1262c18328805f 0x90a027c22d0185 0x152c1498221011a 0xedc29482ab009e) (w 0x742ac80050b02 0x12423c4055805e 0x9bc04180ef0c56 0x32c2a54049845a)))) (q (q (q (w 0x142c080550092 0xbc2ac83610556 0x1242a585bb003a 0x1604155836100aa) (w 0x15600e802f000a 0x142c082ab009d 0xaac024802f003a 0xbc002858106c2)) (q (w 0x1cd42c04049803a 0x74017857b000a 0x13c09d805c809f 0x1242a5805504aa) (w 0x172027c02f003a 0x15412a804f0292 0xbc00e80490a96 0x107c119872e809f))) (q (q (w 0xa4431584790a76 0xaac024854b009e 0x7402a80050b02 0x1a142c04049805e) (w 0x124017801d000a 0x12416e802f0cee 0x19436980d8800b 0x78c03c8578805f)) (q (w 0x5140a485370416 0x1417382e50266 0x1682024c52500fa 0x1b4c03286db0416) (w 0xb9c0a2813301aa 0x132027c00505ca 0xd6402384df0b0e 0x13c01782d70a6a))))) (q (q (q (q (w 0x4cc097822d06c2 0xb9410382e70292 0xbe292857d000a 0xb9a026c0050b1d) (w 0x1d0c2bc404f8cca 0x12202ac2e70292 0x104c23b402f805e 0x17619c83288093)) (q (w 0xf7424383a70816 0x163c2bc407588b6 0x124293857500ea 0x11dc02a4075800a) (w 0x14017841300ea 0x15600282e6805f 0x96c1ec81e909e1 0x5242aa80a509b6))) (q (q (w 0xb943698133028a 0xbc002801d05ce 0x52438f804480eb 0x89c0f48133028a) (w 0xb1412d82e705ca 0x155c05280050d2e 0x302017c02f00ea 0x652022c22b08ba)) (q (w 0x15dc292857305aa 0x114292404d809a 0x1341b9836105aa 0xb54134402f805e) (w 0x6410680ae808b 0x18dc17282e706ce 0xbc00285470126 0x1a0a017c2490033)))) (q (q (q (w 0x6401380050b1e 0x66002802f009e 0x15fc00c813b00a9 0xa642994019803a) (w 0xf740aa40278aea 0x17ec01b861f091a 0x93413f82d50b96 0xd84062822d05ba)) (q (w 0xd6402f402f88b2 0xbe116802f03ba 0xaa01bc2050aad 0x9fc16a85cb02da) (w 0xb740628687049a 0x7a4358402b845a 0x97c17480910bb2 0x17c406883d304b6))) (q (q (w 0x11740138037014a 0x524015844b08b6 0x9e00c800505b2 0x93413f82d50179) (w 0xd640ee82dd018a 0x151c017822d004e 0x1433e8656804f 0xac0bf85b08057)) (q (w 0xae11080930052 0x9c00c82dd0e0e 0x72404f85e6805f 0x3141408093005e) (w 0x9e013823d05ba 0x146400c829b062d 0x1bac2be80190536 0x9e00c82dd004e)))))))) (q (q (q (q (q (q (q (w 0xbe2a382910a6d 0x3fc2a3802b0aa9 0x151c14985248057 0x83c3a08536806f) (w 0x13611982d505d2 0x1340b4812b0ae5 0x9c015823305aa 0x5043434005800a)) (q (w 0x58424780050cca 0xb5422e82dd018a 0xba002c0270056 0x8cc16a85fb0e5a) (w 0x640158005004e 0x15fc0028019006e 0x1b4c2724005803a 0x761aa83288033))) (q (q (w 0x9e115827304d1 0x112015c1430241 0x8cc0ac402f88ba 0x1160488302806f) (w 0x2b2026c08b01c5 0x13e130825d0232 0x1560ba817d0b11 0x6636d80650031)) (q (w 0x7cc27380c70011 0x1fc0ce405f83ba 0xeac1c5805e80eb 0x73c050405f8776) (w 0x8b437f4079839a 0x1fe047818080fb 0xbf417b82190585 0x2b60bc80188107)))) (q (q (q (w 0x55a057c15703f1 0x122a058c1f90b92 0x30622e82cd0922 0x2a061c29f08e9) (w 0xd1c380400b800a 0x2ae0a380aa818f 0x422065c43d08e1 0x8b42d440d585ba)) (q (w 0x38e23280c281b3 0x159205fc0bf0711 0x22c35e40ff8116 0x48614e862e8233) (w 0x172c35a81fd015d 0x8cc13b802f0b06 0x11742488124805f 0x10c412040af8466))) (q (q (w 0x5ec057857d053e 0x14dc35a80270a8e 0x8cc2c1845d0826 0x193c02e40278b96) (w 0x8cc2c186230a4a 0xbe2b0802f0a26 0x8cc017824b0a8d 0x13ba017c561004e)) (q (w 0xbc2be80c10742 0x15842ef8027038a 0xa8414e8722804f 0xb1c01385550646) (w 0xce4131402f8ac2 0x2be163849102c6 0x149405781090af9 0xbe2b58561005e))))) (q (q (q (q (w 0x160c057c3390e5d 0xb1c0178547045a 0x574194402f8ac2 0xb1c0b180f10672) (w 0x58c1d0805c8183 0xb2c2b082c70182 0x67a060c561058e 0x41c17940f183ee)) (q (w 0xdf40d380f104fa 0xec11c82c7071e 0xca418383710476 0xa341d080770672) (w 0x2403e8447058e 0xee37f823b0472 0x11da02ec0ef00b9 0x17403bc5250542))) (q (q (w 0x111401d848d0816 0x1f437f828d0a8e 0x15f424982c70826 0xb1c057403b8922) (w 0x188202ec285081a 0x1dc206807d8672 0xec02e80d90a8e 0xbc06084910afa)) (q (w 0x104c2b082c7004e 0x104c15085da804f 0xaec2a3402f8afa 0x1494001857f005e) (w 0xee14f85da805f 0xbe382807d005d 0x104c2be84b90afd 0xbc193866700bb)))) (q (q (q (w 0xec37a8546805f 0x2409481dd0a6e 0xee2be85b70826 0x104c29b82a308e5) (w 0x119420e85250afa 0xc9c01d80ed0afa 0x15fc2db821b081a 0x1de1a985968077)) (q (w 0xee19386670075 0x1c1203ec0f30575 0xbe013802f0076 0x1c0db81dd0251) (w 0x9c017805c800f 0x6ac0e381ac804f 0xee1bd876c805f 0x74202ec2c30515))) (q (q (w 0x118439240af83de 0x3661ad81b08183 0x3c623c841b0e09 0x682079c1bb0c99) (w 0x49a083c2210052 0x7d424e406f80de 0x41e885c10dba 0x10f4111800f00de)) (q (w 0x90c06982470b16 0xa408c808b027a 0x12542bb400180ea 0x34e249857680df) (w 0x15da08cc3af0aed 0xec42bb41258726 0x4a61d98576824f 0x15da095c3dd0aed)))))) (q (q (q (q (q (w 0xe942bb412f82ce 0x4e61d385768267 0xf9209dc3e707c5 0xf9c24b414187ce) (w 0x51614c866e8287 0x43a08ac4550229 0x4bc070410f8222 0x51e115864481c3)) (q (w 0xa22090c08b0241 0x1b410e41498586 0x111c11880be80db 0xa6014860e817f) (w 0x16c20aac2a10c51 0x1d1a0abc17f011e 0xf4403041598462 0xf4422880a880c3))) (q (q (w 0x110412b83768153 0x101c0ea821482bb 0x10ac15381af0812 0x55c04480150022) (w 0x13e401a86d90bce 0x14435784bb099a 0x10ec1a88693095a 0x5741bb80ab04c2)) (q (w 0xac41e88451014a 0x11bc05482b70572 0x2260a683ec8023 0x3f400d831107d5) (w 0x854044803d03aa 0x18425686d9099a 0xac41e88033035e 0x6e05482b70572)))) (q (q (q (w 0xce1e880610b5d 0x1abc21584090035 0xddc1bc843b06a2 0x14427c801104b2) (w 0xae41e884510066 0xfaa00dc0a9056e 0x1861e8803d8626 0x1abc0b584090855)) (q (w 0x1841ba843b087e 0x14427c802d0942 0x9840d580a707a2 0xae401986930036) (w 0xf44054815d056e 0x1954250401b88a2 0xb60d2821502fa 0x1a8415280410205))) (q (q (w 0x12ac00784a1013a 0x115c1a484bb096a 0xd44261834f01d2 0x4c1528102801f) (w 0x6b436c817d002a 0x10ac18f8089001e 0x1abc22b802d01d2 0xf4421d8351069e)) (q (w 0x133425d84c30962 0x3e02884f9095a 0x964016803d0359 0x3c1bb8375014e) (w 0xac434984ad099a 0x3e1e882b70572 0x4e1f5806307d9 0x4423780a9001e))))) (q (q (q (q (w 0x10aa007c3d108a2 0x17ac3614011880e 0x14427c80110d5e 0xae400780330036) (w 0x3e1e880a9056e 0x3e4203833f00a5 0x189c21a84b907d6 0x4623283d107da)) (q (w 0xcfc05280d70b41 0x4c1f58407029a 0xf4422884b907da 0x2a415b82b90562) (w 0x56007857d0027 0x5422886f30af9 0x1bca00ac00f07a2 0x13da008c3d10022))) (q (q (w 0x9e428a80a5027a 0xac422880110ac6 0x3c05482b70572 0x462a386ad002a) (w 0x1abc34c84050855 0xddc028843b09f2 0x29426d804d0156 0xadc15c83d10a2a)) (q (w 0x44228800f0152 0xf4400986f2802b 0x4400a870d08a2 0x560bd86048027) (w 0xdda00dc00f0af9 0x6ba016c351014e 0x1c341e54033801a 0x4400980c50036)))) (q (q (q (w 0x2a415882b9056e 0x1be4194401187a2 0x1bc009c1290266 0xabc09a80728037) (w 0x149408e8107055a 0xeec194403d847e 0x10602583ab01e6 0x5cc29b805f0079)) (q (w 0x14941de857c807b 0x904026c293052a 0x13412140538442 0xf61108053007a) (w 0x1362be829500cd 0x25c2928537016a 0x2a01ec03d0ad6 0xb542fd405386c2))) (q (q (w 0x149405a853680bf 0xe0401d40618dbe 0x191c004805700f6 0x103c0e081bf0892) (w 0x76c19484f50516 0x17c22e82d50b96 0x904371821f0aaa 0x18414883bf02f6)) (q (w 0x15fc002851306c2 0x13402986df0a4a 0x13603680188077 0x47407d80af0269) (w 0xb3c31e817b0d56 0xd5c0044053841e 0x1860b9815480bf 0xfea033c6310079))))))) (q (q (q (q (q (q (w 0xa5423b841300c2 0xc1c359806880c3 0xf142bf845d00c2 0x19c2aa81270a4a) (w 0x18614a803b0ad6 0x14c0a280330135 0x91c10780610076 0xa5412082250446)) (q (w 0xa54314403382f6 0x77402080bc80a7 0x1042cd85248083 0x117416a848b079a) (w 0x5cc3ab84650afe 0xcc2aa853700a6 0xa5401d856b00ce 0xb7423780610eb2))) (q (q (w 0x15ac14987388067 0x106019857d0076 0x89400681f10949 0x6bc0d481370446) (w 0x9411b817b0d56 0x10410786cf0c7a 0xaac3218704801b 0x15541de85250d1e)) (q (w 0x15ac0068537007a 0x36019857d0076 0x15ac019857d0232 0x49407040258076) (w 0x5b409d86f08067 0xee145828901d6 0x11b437081f50bad 0x5cc346403d879e)))) (q (q (q (w 0x1a4c32b404187f6 0x186207840280a7 0x14a033c3570995 0x19b423c40538942) (w 0x66c030817080d3 0x1d241838009061e 0xd5c1aa84cb07f6 0x186115844306a6)) (q (w 0x105c20a86d30129 0x39a036c29908ee 0x14da039c3290252 0x4e40394089830a) (w 0x19fc008806e80e7 0x454087811e812b 0x25e1ea82b90236 0x14da04dc0250a8d))) (q (q (w 0x8bc37a409d8316 0x1460288320814f 0x151a054c1b50a6d 0x942b0400d801a) (w 0x132057c5470157 0xb1c165404d853e 0x2fc06c8448816b 0x14205ec255018a)) (q (w 0x9840f5860302ea 0xfec20980cb0cae 0x1b6434681ad02e6 0xc2c18c803105fe) (w 0x28c2648045017a 0x1422880c50ce2 0xc62b5803508b2 0x1584069812b0169))))) (q (q (q (q (w 0x20430d4045800a 0x15ac018804480a3 0x158406980b48063 0x11626d83cd000a) (w 0x6b412d81eb0579 0x44c02286ef0db2 0x136c06780d10122 0x1440188573014a)) (q (w 0x15ac002847b006a 0x189c03c82528063 0xc6018857f0972 0x6b401781cb08e5) (w 0x1582017c0350d1a 0x11611580050d12 0xc62b580310aaa 0x15cc00780950025))) (q (q (w 0x3e22c845f0afe 0x14629b86810b4d 0x15cc333809508f1 0x184c265815906ba) (w 0x15540028561001e 0x15ac018857d008a 0x3e3418012800b 0x1584007800b0afd)) (q (w 0x14289856b0dce 0x3e03e86668017 0x3a009c6e70ac1 0xdfc01d400f8846) (w 0x1c40044031891a 0x42c09b80210db2 0xaac141821105d2 0xd8c00b81a90062)))) (q (q (q (w 0xd1c0a881a706ca 0x11240e081bf02de 0xca40b9842d0ca2 0x14941d683bf04a2) (w 0x14dc10782550056 0x11e433b84590e26 0x4c080822d05ba 0x2c0028513001e)) (q (w 0x1b4080400b8ad6 0x4c2be851304a6 0x1b9c289400f8a26 0x7bc02a81d08027) (w 0x4c4325808501f6 0x1b6c2f9806505f6 0xc6a00bc2990da6 0x1554228802d061a))) (q (q (w 0x6bc0b98055049e 0x5c0a7805b00c6 0x44424f80df098e 0x17cc36d86d309ba) (w 0x83c17d801900ca 0x8a438985370532 0x15f428980130ac2 0x15ac002800b001e)) (q (w 0x2e10c8536800b 0x14da007c18d0a6d 0x77c29b401783ca 0xae21285368033) (w 0x14da016c1e10a6d 0x12c29b4031836e 0x11620e85368077 0x14da025c1bb0a6d)))))) (q (q (q (q (w 0x11c29b40558366 0x16e0c18536808f 0x14da031c6430a6d 0x18cc29b40658bfa) (w 0x1c6270853680db 0x14da03cc5010a6d 0x71408b407d89c6 0x21620c85368103)) (q (w 0x14da048c1b90a6d 0x2c429b40838106 0x1e00385368147 0x14da052c0f30a6d) (w 0x1bf429b40b18ec2 0x2f61c58536816b 0x43205fc2210aa9 0x88c12040cb8462))) (q (q (w 0x31c22440cf82ee 0x1d403f80ac818f 0x2b6117844880ff 0x8e40a4800b0031) (w 0x1540b8400b8062 0x49c29240198332 0xa7406d852480ab 0x16c4064802881a3)) (q (w 0xe2014c1770326 0x11642bf40398166 0x35e22387628193 0x15aa06cc0150aa9) (w 0x36e2a3857d0212 0x12e204dc22d0135 0x3dc03940df8826 0x14fc2d6856280e7)))) (q (q (q (w 0x155404a857281c3 0x151c01280da812b 0x22c2a040db800a 0x7c305408d811a) (w 0x9dc30880e503f6 0x59406b81fa81cb 0xeac29240d781ca 0x1ce039852481cf)) (q (w 0x51a074c005015d 0xeb429240f386aa 0x3e6333857c81ef 0x149207dc16f0821) (w 0xb7407440fd8bf6 0x12e02584108203 0x1ee224807b0515 0x1a081c1010ab5))) (q (q (w 0x22400c40078472 0x41e227869c8033 0xe2005c0890015 0x9400040038006) (w 0xe622a80968003 0x15fa04bc2d50afd 0xb1c2bf4109859a 0x43e216857e821b)) (q (w 0x15fa069c0d30afd 0x11ec2194111891a 0x45623d81408227 0x149208bc47b0285) (w 0x41429240ed81da 0x3ae0758524820b 0x1492077c0ef0a49 0x11b877e)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4685909876874986889241),(1,972878686863958163),(2,1736885),(3,14631067692),(5,129755325423660),(6,12080390209),(7,11074052140),(8,69825498636343),(9,12953493528),(10,68723168157741),(11,1062946280089681964),(12,824256600089059372),(13,16980123744),(14,128657156366540),(17,14228693133),(18,532533),(19,15906545728),(20,30240126820377),(21,15906480172),(22,1062946280492335148),(23,563017026650816537),(24,11476951084),(25,7859182271293690134624),(27,104465954168998),(28,69825498374175),(29,86321126219820),(30,38387748641265067680301080),(31,14430150839),(32,129755525726233),(33,101167352012950),(34,15906725932),(35,86321394720812),(36,15905824828),(37,130857723322412),(38,68725181423661),(39,688330328327437770552456183826),(40,139096677154860),(41,2576158190137608340830831648047108),(42,14294974492),(45,12148039724),(46,106114818719888),(47,117112149655684),(48,1062966624209264821),(49,129205368447020),(50,106114751643692),(51,117112149811365),(52,17181941804),(53,64987621946024666032447634),(54,981896881704689708),(55,141304224292960),(56,11074158636),(57,128651182735388),(58,32988905807891),(59,14430150834),(60,117111747010604),(61,1108003170305949874),(62,12752019500),(63,562982942327283737),(64,131403116503085),(65,1153027619828269100),(66,129204562903084),(67,5704687635),(68,11074297900),(70,954862078995406869),(72,8670771446647633502252),(74,1157564206818009270),(75,12819292286),(77,1466433),(78,12148056108),(80,3221520409),(81,106115154255916),(82,129203623264300),(83,1482915),(84,11745452076),(85,1572917),(86,135254024560803),(87,1573044),(88,129756667355180),(90,1139507473754980396),(94,15906586668),(95,12214247475),(96,14094360739),(97,68727664451629),(99,1107983370572701721),(100,2023550),(101,12147908652),(103,4026966051),(104,1139456889307177005),(105,141300197212256),(106,106111261384757),(107,7969952812678310469765),(108,100063947169837),(109,2064596),(111,15905841277),(112,1135023667216285760),(113,69827377405997),(114,65289853441460719838240901),(115,14698586140),(116,1736896),(117,10671579164),(118,10403078172),(119,14698111004),(120,17181941973),(121,120410818928821),(122,105565331562521),(123,16980336668),(124,15906586748),(125,1071986469458329767),(126,120409275383836),(127,562980193548083225),(128,1736769),(129,14228652116),(130,88521089064988),(131,572010484829143062),(132,106115691372670),(134,12953575550),(135,16040943742),(136,1108016365116571774),(137,131407344418943),(138,1004422574275289185),(139,141304156643425),(140,16980287584),(141,16980221980),(144,29140078272537),(145,38387896309801497882476620),(146,119311307055200),(151,106113677860960),(157,1004422578033639521),(159,16510500996),(163,14094360757),(165,105565331562648),(171,30240126738437),(172,135254360105107),(203,1992455546986249207812),(209,14430150837),(236,999917878962176150),(253,869295345343078544),(257,118210453495961),(265,12013813892),(267,1720503),(297,1482796),(309,69827377504301),(310,16510574739),(314,69827377340445),(353,12953575568),(356,609131789255712046171119886356),(365,38387305919409498077298734),(369,53330676391965),(374,77682560577619534917451926),(380,1153027620230922289),(398,53330877489160),(437,135254494585010),(450,999917878962077846),(539,9445872476504667373621),(603,387348603703902224),(604,8523849836),(607,3252503),(626,217710416576588),(708,3911115109376611991556),(712,32988906012717),(714,69825498636320),(716,135254225862803),(728,30240126828564),(731,1466500),(734,1107991623554752662),(749,69827377856572),(755,1677901844),(758,382835108740366361),(759,53332018438169),(776,7969822190145161535621),(778,436878302859436040),(779,46733271146525),(785,68723033743385),(792,32989040255021),(796,68725181423645),(819,16980484314),(822,16980484140),(824,119311239938145),(828,141300130111585),(831,141304224292990),(834,141304223744096),(835,105565264314520),(837,12953510069),(838,2550431769),(873,8389353532),(881,32989040255012),(893,1107991623554752678),(898,16980459733),(902,69827377405981),(907,100617462104217),(908,12282405017),(915,135254024577171),(917,16510501047),(919,128656552214706),(924,16980287516),(932,128657491927237),(933,139103993102500),(945,118761551708293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2369279,get4 s2369279 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2369279 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x149208ec3bb0a49 0x57c292411f82b6 0xee01d8524824f 0x1492023c0470a49) (w 0x42c292412982a6 0x21607680848217 0x4561c4812d0229 0xa3a088c0970221)) (q (w 0x8e4018800701de 0x8ec076805c800f 0xec161807d0012 0x8cc0fd4031808e) (w 0x43c07d84028077 0x25c01b40478192 0x17634280f0806f 0x4bc13b810905ed))) (q (q (w 0x43c025409781a6 0x21611d808481a7 0x20609d80810221 0x14a076c1050519) (w 0x1134110802902ae 0x14e08a83828053 0x151a019c0b30065 0x89c02740b3800a)) (q (w 0x3b4016404f8326 0x19416180570152 0x1aa016c129024e 0xe3c05d80030086) (w 0x16dc03b404384ee 0x440d1857280d7 0x94403384488153 0x2a405dc0c9045a)))) (q (q (q (w 0x22054c0550aaa 0x32c20980b10016 0x2a405d82750972 0x3d42a340a98a8e) (w 0x1aa054c57d0152 0x1ae1a9838f0ec6 0x4e2a380a90025 0x1582054c2530a8d)) (q (w 0x2ec00980a904d6 0x11c3a440138a8e 0x4c2be40a987f6 0x2ee1aa872a8027) (w 0x6404881130805 0x1a2c2a340198336 0x1a1a077c01301db 0x19e38b814700ce))) (q (q (w 0x51a07ac22b04a1 0x29c07a818f00be 0x8ac0778066814f 0xa2009c0130a8e) (w 0x15542898035063a 0x19e01680828053 0x20e2aa80ff0a25 0x37c033811700a9)) (q (w 0x20c009823d04fa 0x1642033c57d0026 0x36403340bf817e 0x12a033c57d0026) (w 0xdc41fe832907ee 0xd4c1c7845f00a6 0x4408e80e70ae6 0x4c06180130e1a))))) (q (q (q (q (w 0x152025c06708ca 0x1554009804b0e1a 0x2ac009404b8afa 0x1cba025c04b00a7) (w 0x34c058811d0b6e 0xb740418027021a 0x14c009804b002a 0x1fe14f807e80cf)) (q (w 0x19e23780670aa9 0x16e065805b0011 0x4f42b9845f0591 0xdbc1b687390116) (w 0x16c2a380110a26 0xfec2aa866d0162 0x1ce2041c1190cda 0x144c2a380350c2a))) (q (q (w 0x20e08c8083013a 0xd842a380d1017d 0x1c1204ec04b0106 0x2b400483070e96) (w 0x15cc22f835302b2 0x12c04e85550022 0x1ce40908546813b 0x141c06886e2817f)) (q (w 0x15540b98361017e 0x20e025809d0106 0x61c22f81590011 0x15540088573031e) (w 0x18c2041c09d0106 0x20c08c409d81a2 0x19c2be40838096 0x19b4058805a80cf)))) (q (q (q (w 0x36006805080b7 0x32028c67f00d1 0x19fc078400d80b6 0x16c0a5854680b7) (w 0x341b08555013a 0x2761718738801b 0x20c033800d00b9 0xb0401682f8801b)) (q (w 0x32016c1730142 0x64004403f807e 0x1664119802d08c2 0x8cc01f830f022e) (w 0x188c00684610162 0x662be80df0026 0x4c00c80e30af9 0x6600980250ac2))) (q (q (w 0xac02280bb0651 0x6600c8512805b 0xb04005806d0011 0x5cc1fd83050176) (w 0x154150808b048e 0x158406f84610162 0x4c0128019001a 0x1d240c880408017)) (q (w 0x2ec160806304e2 0x22c2f3809f0466 0x942b1846100aa 0x34230800b005a) (w 0x65a005c0130032 0x2841238209011e 0x1d4017817b019e 0x15f414f846504aa)))))) (q (q (q (q (q (w 0x144c009800d0016 0x17c39380088017 0x6633680b108c2 0x224048801d0181) (w 0x6403c82350336 0xb603081468033 0x3b4016809d0a7d 0x199a017c00d0032)) (q (w 0x2c230802f0176 0x26c29f402f801a 0xca41aa80f30892 0x2c0178118807f) (w 0x4640008738805f 0x64017836101a2 0x6006800b0a26 0x66c04480910651))) (q (q (w 0x11241aa805f00f2 0x2e05884610466 0x11400e82170019 0x2e006800b0056) (w 0x2c009807f0af9 0xb42a3400b8a26 0x106c01f4019801a 0x118402d80190842)) (q (w 0x3600680010016 0x34012805b0ac1 0x28c000c0010016 0x48a006c04b0017) (w 0xf4420a84170da6 0x402185730bb6 0x6614f8465089a 0x76004819b0df5)))) (q (q (q (w 0x39413b803308c2 0x640008125025e 0x360258013001a 0x27c0838347042d) (w 0x15d413b84610b7a 0x7200cc0010086 0x6409280330c22 0x1184006803b02ca)) (q (w 0x36000804b04ee 0x40258719015d 0x9b4004400d801a 0x6606480b10152) (w 0x5cc224821f0481 0x124058801900be 0x66064810d00fa 0x9c058805f027d))) (q (q (w 0x2c41098076804b 0x1f400c8049061e 0x1c0124019821a 0x6415082dd0192) (w 0x15f4009800d0156 0x1c06c8012800f 0x2e00580078afa 0x16f405b80810511)) (q (w 0x32411980bb006e 0x424000804304ee 0x25c00680070016 0x14c003800d0002) (w 0x2e0358000800f 0x1c005809508f1 0x3c2005c2dd004e 0x46400580070cf2))))) (q (q (q (q (w 0x2c057400d800e 0x56405680088017 0xe3c1a987630016 0x2e00680c90002) (w 0xc3c382841b008d 0x1e00680070016 0xdac00180d70039 0x4003827708c2)) (q (w 0x29c05780070466 0x17bc2834001800e 0x405940038a82 0x2e00080da800f) (w 0x15aa006c29d0c2d 0x15f4000854701aa 0x1600080048027 0x3a200cc0b901b9))) (q (q (w 0x42b5401d8002 0xfec17f8028804b 0x17b42894027810e 0x151c110802702e6) (w 0x192013c555004a 0x7c17782f10032 0x8c19a8309016a 0x6623c800107f6)) (q (w 0x3c004835b027d 0x2622f80190112 0xadc16d8059096d 0x10bc23f847d00ae) (w 0x3e14284110852 0xd1c21d80eb0892 0xbfc01183630216 0x3a00cc4050002)))) (q (q (q (w 0x16dc010810b01d6 0xd8c1a3843b0892 0x46c07b8329080a 0x139425f804e801f) (w 0xfec00783010b12 0xca404c84050032 0xf407b811b0b62 0x24006817b023e)) (q (w 0x113416e80870072 0x151c22f8011018a 0x15540088573004a 0x199a004c00b004e) (w 0x942a3800d01ee 0x1400580090cda 0x18c2004c00101d2 0x3dc07c400f853a))) (q (q (w 0x4633f846f08f2 0x4c0288547001e 0x185c008400f8012 0x3c2a7853d086e) (w 0x2400080130cfe 0x1c2004c01d000a 0xc403980a5010a 0x242a3802501aa)) (q (w 0x153c00a856c801f 0x44026857c8023 0x3e0008547001e 0x4007810101c1) (w 0x431c856a801f 0x14003800f0afa 0x3e0378068800f 0x3a4004801b000d))))))) (q (q (q (w 0xb0407e40078002 0xc400b40098466 0x5cc0bd8207017a 0x9c40c8868d035a) (w 0x24c01a85e7013e 0x242b585470a26 0x118400082330582 0x8cc0634009800e)) (q (w 0x4e09085408023 0xe1422383ff05d9 0x16541e6857303b2 0x19c4066809f07da) (w 0x1440078069027a 0x1c00084610a26 0x34001400f8016 0x3c00080130036))) (q (q (w 0x144c0008009011a 0x4429f40038016 0x40428980030206 0xe000800708c2) (w 0x8cc10182c100f5 0x1c00184610002 0x2800101d2 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h56 h58 h64 h74 h84 h93 h94 h100 h110 h116 h120 h122 h124 h125 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u20 := (R (R (R Z3995 u56 56) u84 84) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u36 := (R (R (R Z4110 u56 56) u100 100) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u60 := (R (R (R Z4162 u56 56) u120 120) u124 124)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have good : Claims4 f s2369279 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1171 71),(R u115 Z2639 115),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z444,(R (R Z1446 u84 84) u124 124),(R (R Z3234 u64 64) u191 191),Z444⟩,⟨(R (R Z676 u46 46) u142 142),(R u36 Z1723 36),Z3868,(R (R Z676 u46 46) u142 142)⟩,⟨Z881,Z2209,Z4167,Z881⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1239 57),(R u114 Z2796 114),(R u65 Z67 65)⟩,⟨Z496,Z1519,Z3319,Z496⟩,⟨(R u71 Z733 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3972,(R u71 Z733 71)⟩,⟨(R u20 Z971 20),(R u101 Z2317 101),(R u20 Z971 20),(R u20 Z971 20)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2928 57),(R Z270 u5 5)⟩,⟨(R Z541 u67 67),(R u93 Z1580 93),Z3427,(R Z541 u67 67)⟩,⟨Z773,Z2026,Z4025,Z773⟩,⟨(R u93 Z1067 93),(R u110 Z2376 110),(R u93 Z1067 93),(R u93 Z1067 93)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1365 u28 28) u155 155),(R u121 (R u115 Z3040 115) 121),(R u7 Z342 7)⟩,⟨(R Z595 u74 74),Z1609,Z3661,(R Z595 u74 74)⟩,⟨Z799,Z2117,(R (R Z4075 u56 56) u120 120),Z799⟩,⟨(R Z1126 u94 94),Z2427,(R Z1126 u94 94),(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u20 Z1183 20),(R u37 Z2716 37),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z451,(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z3259 u125 125),Z451⟩,⟨(R u110 Z687 110),(R (R Z1760 u97 97) u100 100),Z3943,(R u110 Z687 110)⟩,⟨Z907,Z2220,Z907,Z907⟩⟩,⟨⟨Z141,(R u57 Z1251 57),Z2806,Z141⟩,⟨Z512,(R Z1525 u29 29),Z3372,Z512⟩,⟨(R u71 Z745 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3979,(R u71 Z745 71)⟩,⟨(R (R (R (R u20 Z992 20) u28 28) u52 52) u148 148),(R u110 Z2361 110),(R (R (R (R u20 Z992 20) u28 28) u52 52) u148 148),(R (R (R (R u20 Z992 20) u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z288,Z1316,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),Z288⟩,⟨Z548,Z1584,Z3500,Z548⟩,⟨Z777,(R u57 Z2067 57),Z4032,Z777⟩,⟨Z1088,(R u110 Z2380 110),Z1088,Z1088⟩⟩,⟨⟨(R u71 Z365 71),Z1389,(R u57 Z3111 57),(R u71 Z365 71)⟩,⟨(R (R Z625 u5 5) u29 29),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3670,(R (R Z625 u5 5) u29 29)⟩,⟨Z811,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z4133,Z811⟩,⟨(R u7 Z1135 7),Z2444,(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1196,(R (R Z2748 u113 113) u125 125),(R u1 Z40 1)⟩,⟨Z455,Z1511,Z3294,Z455⟩,⟨(R u7 Z713 7),(R u36 Z1819 36),Z3953,(R u7 Z713 7)⟩,⟨Z917,Z2256,Z917,Z917⟩⟩,⟨⟨(R u36 Z159 36),(R u121 Z1271 121),(R u115 Z2850 115),(R u36 Z159 36)⟩,⟨Z520,Z1560,Z3385,Z520⟩,⟨Z761,(R u37 Z1915 37),Z4008,Z761⟩,⟨Z1023,(R u110 Z2368 110),Z1023,Z1023⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R Z1339 u74 74) u94 94) u122 122),(R u60 (R u57 Z3003 57) 60),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u93 Z1590 93),Z3599,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z785,(R u57 Z2080 57),Z4042,Z785⟩,⟨(R Z1097 u150 150),Z2388,(R Z1097 u150 150),(R Z1097 u150 150)⟩⟩,⟨⟨Z387,Z1393,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z387⟩,⟨(R u93 Z637 93),Z1652,Z3757,(R u93 Z637 93)⟩,⟨(R Z859 u113 113),(R (R Z2167 u74 74) u122 122),Z4140,(R Z859 u113 113)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1222,(R (R Z2776 u50 50) u56 56),(R u1 Z45 1)⟩,⟨Z460,Z1515,(R (R Z3315 u120 120) u124 124),Z460⟩,⟨(R u7 Z722 7),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3962,(R u7 Z722 7)⟩,⟨Z954,(R (R Z2299 u46 46) u173 173),Z954,Z954⟩⟩,⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R u121 (R u93 Z1279 93) 121),(R u57 Z2922 57),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨Z526,Z1572,Z3412,Z526⟩,⟨Z769,(R u110 (R u101 Z1939 101) 110),Z4015,Z769⟩,⟨Z1056,(R u110 Z2372 110),Z1056,Z1056⟩⟩,⟨⟨Z334,Z1358,(R u121 (R u115 Z3036 115) 121),Z334⟩,⟨Z591,(R u93 Z1595 93),Z3610,Z591⟩,⟨Z795,(R u121 Z2102 121),Z4049,Z795⟩,⟨Z1105,(R Z2406 u39 39),Z1105,Z1105⟩⟩,⟨⟨(R u65 Z424 65),Z1432,(R (R (R Z3206 u94 94) u122 122) u125 125),(R u65 Z424 65)⟩,⟨Z655,(R Z1656 u94 94),Z3824,Z655⟩,⟨Z869,(R (R Z2195 u44 44) u171 171),Z4151,Z869⟩,⟨(R u71 Z1163 71),(R u116 (R u114 Z2583 114) 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1172 71),(R u115 (R Z2646 u113 113) 115),(R u65 Z21 65)⟩,⟨Z446,(R u93 Z1487 93),(R (R Z3235 u64 64) u191 191),Z446⟩,⟨(R (R Z677 u46 46) u142 142),(R u36 Z1727 36),Z3939,(R (R Z677 u46 46) u142 142)⟩,⟨Z895,Z2217,Z895,Z895⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1244 57),(R u114 Z2797 114),(R u65 Z68 65)⟩,⟨Z499,Z1520,Z3321,Z499⟩,⟨(R u71 Z739 71),(R u101 Z1891 101),Z3973,(R u71 Z739 71)⟩,⟨(R u20 Z976 20),(R u101 Z2320 101),(R u20 Z976 20),(R u20 Z976 20)⟩⟩,⟨⟨Z284,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2937 121),Z284⟩,⟨(R Z545 u67 67),(R u93 Z1581 93),Z3443,(R Z545 u67 67)⟩,⟨Z774,(R u36 Z2029 36),Z4026,Z774⟩,⟨(R Z1072 u69 69),(R u110 Z2377 110),(R Z1072 u69 69),(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1366 u28 28) u155 155),(R u121 Z3041 121),(R u7 Z343 7)⟩,⟨(R Z596 u74 74),Z1620,Z3663,(R Z596 u74 74)⟩,⟨Z800,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z4077,Z800⟩,⟨(R Z1127 u94 94),(R Z2430 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨Z35,Z1184,(R u101 Z2729 101),Z35⟩,⟨Z452,(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z3260 u125 125),Z452⟩,⟨(R (R Z699 u74 74) u94 94),Z1765,Z3945,(R (R Z699 u74 74) u94 94)⟩,⟨(R u114 Z908 114),Z2221,(R u114 Z908 114),(R u114 Z908 114)⟩⟩,⟨⟨(R u20 Z155 20),(R u121 Z1265 121),(R (R (R Z2829 u39 39) u51 51) u56 56),(R u20 Z155 20)⟩,⟨(R Z514 u3 3),Z1553,Z3373,(R Z514 u3 3)⟩,⟨(R u71 Z746 71),(R u37 Z1906 37),Z3999,(R u71 Z746 71)⟩,⟨(R (R (R (R u20 Z994 20) u28 28) u52 52) u148 148),(R u110 Z2362 110),(R (R (R (R u20 Z994 20) u28 28) u52 52) u148 148),(R (R (R (R u20 Z994 20) u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z290,(R (R Z1336 u94 94) u122 122),Z2999,Z290⟩,⟨Z557,Z1585,Z3501,Z557⟩,⟨Z778,(R u57 Z2070 57),Z4033,Z778⟩,⟨Z1089,(R u110 Z2381 110),Z1089,Z1089⟩⟩,⟨⟨(R u71 Z366 71),Z1390,(R u57 Z3116 57),(R u71 Z366 71)⟩,⟨(R u93 Z628 93),(R (R (R Z1632 u28 28) u64 64) u160 160),Z3752,(R u93 Z628 93)⟩,⟨(R Z833 u145 145),(R u110 Z2144 110),(R (R Z4136 u56 56) u120 120),(R Z833 u145 145)⟩,⟨(R u7 Z1137 7),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u20 Z1199 20),Z2753,(R u1 Z41 1)⟩,⟨Z456,Z1512,Z3300,Z456⟩,⟨(R u7 Z714 7),(R u36 Z1825 36),(R (R Z3956 u56 56) u120 120),(R u7 Z714 7)⟩,⟨(R u20 Z919 20),Z2262,(R u20 Z919 20),(R u20 Z919 20)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u121 (R u93 Z1274 93) 121),(R (R Z2856 u103 103) u120 120),(R u36 (R u20 Z160 20) 36)⟩,⟨Z522,Z1562,Z3386,Z522⟩,⟨Z764,(R u110 (R u101 Z1933 101) 110),Z4009,Z764⟩,⟨Z1050,(R u110 Z2369 110),Z1050,Z1050⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1340 u74 74) u94 94) u122 122),(R u57 Z3011 57),(R u71 Z320 71)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u93 Z1591 93),Z3602,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z787,(R u121 Z2093 121),Z4043,Z787⟩,⟨(R Z1098 u150 150),Z2389,(R Z1098 u150 150),(R Z1098 u150 150)⟩⟩,⟨⟨(R u1 Z389 1),Z1421,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u1 Z389 1)⟩,⟨(R u93 Z644 93),(R Z1653 u94 94),Z3816,(R u93 Z644 93)⟩,⟨Z864,Z2170,(R (R Z4143 u56 56) u120 120),Z864⟩,⟨(R u7 Z1148 7),(R u110 Z2464 110),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R Z1230 u84 84) u120 120),(R u114 Z2784 114),(R Z61 u130 130)⟩,⟨Z462,Z1516,(R (R Z3316 u120 120) u124 124),Z462⟩,⟨(R u7 Z723 7),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3963,(R u7 Z723 7)⟩,⟨(R u115 Z958 115),(R u110 (R u101 Z2304 101) 110),(R u115 Z958 115),(R u115 Z958 115)⟩⟩,⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R u121 (R u93 Z1280 93) 121),(R u57 Z2924 57),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨Z529,(R Z1574 u29 29),Z3413,Z529⟩,⟨Z770,(R u110 (R u101 Z1940 101) 110),Z4016,Z770⟩,⟨(R u93 Z1058 93),(R u110 Z2373 110),(R u93 Z1058 93),(R u93 Z1058 93)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1362 u28 28) u155 155),(R u121 Z3037 121),(R u7 Z339 7)⟩,⟨Z592,Z1604,Z3613,Z592⟩,⟨Z796,(R u121 Z2106 121),Z4070,Z796⟩,⟨Z1108,Z2411,Z1108,Z1108⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z1442 u84 84) u124 124),Z3211,(R u65 Z431 65)⟩,⟨Z663,Z1657,Z3825,Z663⟩,⟨(R u20 Z875 20),Z2197,Z4152,(R u20 Z875 20)⟩,⟨(R u71 Z1165 71),(R (R u114 (R Z2592 u113 113) 114) u122 122),(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1175 71),Z2700,(R u65 Z22 65)⟩,⟨Z447,(R u93 Z1490 93),(R (R Z3236 u64 64) u191 191),Z447⟩,⟨Z680,(R u114 Z1755 114),Z3941,Z680⟩,⟨(R u114 Z897 114),Z2218,(R u114 Z897 114),(R u114 Z897 114)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1245 57),(R u114 Z2798 114),(R u65 Z71 65)⟩,⟨Z503,(R Z1522 u29 29),Z3322,Z503⟩,⟨(R u71 Z740 71),(R u101 Z1892 101),(R (R Z3976 u56 56) u120 120),(R u71 Z740 71)⟩,⟨(R u20 Z982 20),(R u110 Z2358 110),(R u20 Z982 20),(R u20 Z982 20)⟩⟩,⟨⟨Z285,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2938 121),Z285⟩,⟨Z546,(R u93 Z1582 93),Z3446,Z546⟩,⟨Z775,Z2052,Z4027,Z775⟩,⟨Z1076,(R u110 Z2378 110),Z1076,Z1076⟩⟩,⟨⟨(R u7 Z344 7),Z1373,(R u57 Z3106 57),(R u7 Z344 7)⟩,⟨(R Z598 u74 74),(R (R (R Z1628 u28 28) u64 64) u160 160),Z3665,(R Z598 u74 74)⟩,⟨Z801,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z4078,Z801⟩,⟨(R Z1128 u94 94),(R Z2432 u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u20 Z1187 20),(R u101 Z2736 101),(R u1 Z37 1)⟩,⟨Z453,(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z3263 u125 125),Z453⟩,⟨Z705,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),Z3951,Z705⟩,⟨(R u114 Z909 114),Z2222,(R u114 Z909 114),(R u114 Z909 114)⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R u121 (R u93 Z1268 93) 121),(R u115 Z2843 115),(R u36 (R u20 Z157 20) 36)⟩,⟨(R Z515 u3 3),Z1558,Z3382,(R Z515 u3 3)⟩,⟨(R u71 Z749 71),(R u37 Z1908 37),Z4000,(R u71 Z749 71)⟩,⟨(R (R (R (R u20 Z995 20) u28 28) u52 52) u148 148),(R u110 Z2365 110),(R (R (R (R u20 Z995 20) u28 28) u52 52) u148 148),(R (R (R (R u20 Z995 20) u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z293,(R (R (R Z1337 u74 74) u94 94) u122 122),(R u60 (R u57 Z3000 57) 60),Z293⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1586,Z3545,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z779,(R u57 Z2074 57),Z4035,Z779⟩,⟨Z1091,Z2382,Z1091,Z1091⟩⟩,⟨⟨(R u71 Z368 71),Z1391,(R u57 Z3117 57),(R u71 Z368 71)⟩,⟨(R u93 Z631 93),Z1639,Z3754,(R u93 Z631 93)⟩,⟨(R u65 Z843 65),(R u110 Z2148 110),Z4138,(R u65 Z843 65)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1206 u56 56),Z2762,(R u1 Z43 1)⟩,⟨Z457,Z1513,Z3306,Z457⟩,⟨(R u7 Z716 7),(R u36 Z1831 36),Z3958,(R u7 Z716 7)⟩,⟨(R u20 Z922 20),(R (R Z2270 u100 100) u124 124),(R u20 Z922 20),(R u20 Z922 20)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u121 Z1276 121),(R u57 Z2919 57),(R u36 (R u20 Z161 20) 36)⟩,⟨Z523,Z1563,Z3388,Z523⟩,⟨Z765,(R u110 (R u101 Z1936 101) 110),Z4010,Z765⟩,⟨(R u93 Z1051 93),(R u110 Z2370 110),(R u93 Z1051 93),(R u93 Z1051 93)⟩⟩,⟨⟨(R u71 Z321 71),Z1341,(R u57 Z3012 57),(R u71 Z321 71)⟩,⟨Z579,(R u93 Z1592 93),Z3604,Z579⟩,⟨Z788,(R u121 Z2096 121),(R (R Z4046 u56 56) u120 120),Z788⟩,⟨(R Z1101 u150 150),Z2392,(R Z1101 u150 150),(R Z1101 u150 150)⟩⟩,⟨⟨(R u1 Z401 1),Z1423,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),(R u1 Z401 1)⟩,⟨(R Z647 u69 69),(R Z1654 u94 94),Z3820,(R Z647 u69 69)⟩,⟨(R u20 Z865 20),(R (R Z2191 u44 44) u171 171),Z4145,(R u20 Z865 20)⟩,⟨(R u7 Z1149 7),(R u110 Z2473 110),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1234 u84 84) u120 120),(R u114 Z2786 114),(R u65 Z64 65)⟩,⟨Z464,Z1517,Z3317,Z464⟩,⟨(R u7 Z725 7),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3965,(R u7 Z725 7)⟩,⟨(R u115 Z961 115),(R u110 (R u101 Z2307 101) 110),(R u115 Z961 115),(R u115 Z961 115)⟩⟩,⟨⟨Z264,Z1288,(R u57 Z2925 57),Z264⟩,⟨Z535,(R Z1577 u29 29),Z3424,Z535⟩,⟨Z771,Z2011,Z4017,Z771⟩,⟨(R u93 Z1060 93),(R u110 Z2374 110),(R u93 Z1060 93),(R u93 Z1060 93)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1363 u28 28) u155 155),(R u121 Z3038 121),(R u7 Z340 7)⟩,⟨(R Z593 u74 74),Z1606,Z3645,(R Z593 u74 74)⟩,⟨Z797,(R u121 Z2109 121),Z4071,Z797⟩,⟨Z1121,Z2414,Z1121,Z1121⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z1444 u84 84) u124 124),(R (R Z3232 u64 64) u191 191),(R Z436 u74 74)⟩,⟨Z664,(R Z1658 u94 94),Z3854,Z664⟩,⟨(R u20 Z876 20),Z2201,(R (R Z4163 u56 56) u120 120),(R u20 Z876 20)⟩,⟨(R u71 Z1167 71),(R u116 (R u115 Z2626 115) 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1182,(R u37 Z2703 37),(R u65 Z31 65)⟩,⟨Z450,(R (R u93 Z1494 93) u94 94),(R Z3258 u125 125),Z450⟩,⟨(R u110 Z682 110),(R u114 Z1758 114),Z3942,(R u110 Z682 110)⟩,⟨(R u114 Z899 114),Z2219,(R u114 Z899 114),(R u114 Z899 114)⟩⟩,⟨⟨(R Z87 u74 74),(R u57 Z1250 57),Z2799,(R Z87 u74 74)⟩,⟨Z509,(R Z1523 u29 29),Z3328,Z509⟩,⟨(R u71 Z742 71),(R u101 Z1901 101),Z3978,(R u71 Z742 71)⟩,⟨(R (R (R u20 Z991 20) u28 28) u148 148),(R u110 Z2359 110),(R (R (R u20 Z991 20) u28 28) u148 148),(R (R (R u20 Z991 20) u28 28) u148 148)⟩⟩,⟨⟨Z287,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2944 121),Z287⟩,⟨Z547,(R u93 Z1583 93),Z3469,Z547⟩,⟨Z776,Z2064,(R (R Z4030 u56 56) u120 120),Z776⟩,⟨Z1087,(R u110 Z2379 110),Z1087,Z1087⟩⟩,⟨⟨(R u71 Z361 71),Z1388,(R u57 Z3110 57),(R u71 Z361 71)⟩,⟨Z599,(R (R (R Z1629 u28 28) u64 64) u160 160),Z3668,Z599⟩,⟨Z803,(R (R (R Z2141 u44 44) u58 58) u170 170),Z4132,Z803⟩,⟨Z1129,Z2435,Z1129,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u20 Z1193 20),(R u101 Z2742 101),(R u1 Z38 1)⟩,⟨Z454,(R (R (R u93 Z1498 93) u94 94) u125 125),Z3293,Z454⟩,⟨(R u7 Z710 7),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3952,(R u7 Z710 7)⟩,⟨(R u114 Z910 114),Z2253,(R u114 Z910 114),(R u114 Z910 114)⟩⟩,⟨⟨(R u20 Z158 20),(R u121 Z1270 121),(R u115 Z2845 115),(R u20 Z158 20)⟩,⟨(R Z519 u3 3),Z1559,Z3384,(R Z519 u3 3)⟩,⟨Z758,(R u37 Z1909 37),Z4002,Z758⟩,⟨(R (R (R (R u20 Z996 20) u28 28) u52 52) u148 148),(R u110 Z2367 110),(R (R (R (R u20 Z996 20) u28 28) u52 52) u148 148),(R (R (R (R u20 Z996 20) u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1338 u74 74) u122 122),(R u60 (R u57 Z3002 57) 60),(R Z296 u69 69)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1588,Z3550,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z780,(R u57 Z2076 57),Z4041,Z780⟩,⟨Z1094,Z2385,Z1094,Z1094⟩⟩,⟨⟨Z386,Z1392,Z3158,Z386⟩,⟨(R u93 Z635 93),Z1650,Z3756,(R u93 Z635 93)⟩,⟨(R u65 Z849 65),(R u110 Z2154 110),Z4139,(R u65 Z849 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u7 Z1143 7),(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1210,Z2773,(R u1 Z44 1)⟩,⟨Z459,Z1514,(R (R Z3311 u120 120) u124 124),Z459⟩,⟨(R u7 Z720 7),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3961,(R u7 Z720 7)⟩,⟨(R (R Z943 u3 3) u51 51),(R (R Z2275 u100 100) u124 124),(R (R Z943 u3 3) u51 51),(R (R Z943 u3 3) u51 51)⟩⟩,⟨⟨Z178,(R u121 Z1277 121),(R u57 Z2921 57),Z178⟩,⟨Z525,Z1571,Z3390,Z525⟩,⟨Z768,(R u101 Z1938 101),(R (R Z4013 u56 56) u120 120),Z768⟩,⟨(R u93 Z1054 93),(R u110 Z2371 110),(R u93 Z1054 93),(R u93 Z1054 93)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1353,(R u57 Z3015 57),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z582,(R u93 Z1594 93),Z3609,Z582⟩,⟨Z790,(R u121 Z2100 121),Z4048,Z790⟩,⟨Z1103,(R Z2404 u39 39),Z1103,Z1103⟩⟩,⟨⟨(R Z410 u137 137),Z1426,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R Z410 u137 137)⟩,⟨Z652,(R Z1655 u94 94),Z3823,Z652⟩,⟨(R u20 Z866 20),(R (R Z2193 u44 44) u171 171),(R (R Z4149 u56 56) u120 120),(R u20 Z866 20)⟩,⟨(R u71 Z1161 71),(R u116 (R u114 Z2579 114) 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1235,Z2788,(R u65 Z65 65)⟩,⟨Z493,Z1518,Z3318,Z493⟩,⟨(R Z728 u143 143),(R u37 Z1876 37),Z3971,(R Z728 u143 143)⟩,⟨(R (R Z964 u67 67) u84 84),(R u110 (R u101 Z2311 101) 110),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩⟩,⟨⟨(R Z269 u5 5),Z1305,(R u57 Z2926 57),(R Z269 u5 5)⟩,⟨(R Z540 u67 67),(R Z1579 u29 29),Z3425,(R Z540 u67 67)⟩,⟨Z772,(R u36 Z2022 36),Z4019,Z772⟩,⟨(R u93 Z1064 93),(R u110 Z2375 110),(R u93 Z1064 93),(R u93 Z1064 93)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1364 u28 28) u155 155),(R u121 (R u115 Z3039 115) 121),(R u7 Z341 7)⟩,⟨(R Z594 u74 74),Z1608,Z3651,(R Z594 u74 74)⟩,⟨Z798,(R Z2112 u97 97),Z4072,Z798⟩,⟨(R Z1124 u94 94),Z2420,(R Z1124 u94 94),(R Z1124 u94 94)⟩⟩,⟨⟨Z443,(R (R Z1445 u84 84) u124 124),(R (R Z3233 u64 64) u191 191),Z443⟩,⟨(R (R Z675 u46 46) u142 142),Z1712,Z3866,(R (R Z675 u46 46) u142 142)⟩,⟨(R u20 Z878 20),Z2207,(R (R Z4164 u56 56) u120 120),(R u20 Z878 20)⟩,⟨(R u71 Z1169 71),(R u116 (R u115 Z2630 115) 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
