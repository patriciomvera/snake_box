import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16644407340) (lf 286725) (lf 286725)) (lf 434213) (lf 1695949) (lf 141304224751841)) (node (node (lf 927837191354318982) (lf 15033172054) (lf 927837191354318982) (lf 927837191354318982)) (lf 3154468903) (lf 136904298930329) (lf 3375401)) (node (lf 10330320810210796666888) (lf 136902151184565) (lf 811043) (lf 3473755)) (node (lf 14966595743) (lf 106115691372719) (lf 140203773485231) (lf 11543830572))) (node (node (node (lf 10000343173) (lf 105565330604086) (lf 10000343173) (lf 10000343173)) (lf 6912663591) (lf 14832738501) (lf 3326211)) (node (lf 14027071633) (lf 106114751766673) (lf 15101305037) (lf 3391797)) (node (lf 7969822190145161576584) (lf 104466222637210) (lf 131407277777063) (lf 3457381)) (node (lf 35736342732817) (lf 175926223028256) (lf 141303956054201) (lf 15033491552))) (node (node (node (lf 1122313) (lf 126456320278586) (lf 1122313) (lf 1122313)) (lf 32438747504683) (lf 5436448785) (lf 3326221)) (node (lf 86321931657349) (lf 1387137825643986964) (lf 53332690001951) (lf 3375425)) (node (lf 15944730714125) (lf 139101174472885) (lf 16040943787) (lf 3457393)) (node (lf 106113677893785) (lf 9445602264933595545776) (lf 208915598884972) (lf 10201194520))) (node (node (node (lf 9887797121270329483268) (lf 15435874371) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053944579064430763) (lf 120960776175764) (lf 3490073)) (node (lf 47830836387863) (lf 1396146124410372118) (lf 12986944728738600517664) (lf 3195211)) (node (lf 8117414157133615939724) (lf 35738356211743) (lf 7315497005) (lf 3441021)) (node (lf 2886000675) (lf 12027736546106338197510) (lf 1720444884832075870) (lf 10469687324)))) (node (node (node (node (lf 1335431) (lf 102266661453876) (lf 1335431) (lf 1335431)) (lf 3557072901) (lf 1679437) (lf 1157564759124410592)) (node (node (lf 5435957261) (lf 17046683734) (lf 5435957261) (lf 5435957261)) (lf 7449600047) (lf 6241869851) (lf 3506473)) (node (lf 10330573015638421438472) (lf 1116998273120780468) (lf 195720318304324) (lf 3277149)) (node (lf 12819095703) (lf 140200686117023) (lf 1144045712428351662) (lf 12214919222))) (node (node (node (lf 11074183301) (lf 12214517814) (lf 11074183301) (lf 11074183301)) (lf 127005875298467) (lf 8707854109071898083468) (lf 3482023)) (node (lf 1812111379) (lf 3959857203) (lf 123709890863261) (lf 3522869)) (node (lf 50029859676187) (lf 106115557187765) (lf 130857454854310) (lf 3408231)) (node (lf 53328528744465) (lf 175926223028256) (lf 140754200232120) (lf 2031751))) (node (node (node (lf 9739988966106397196292) (lf 12885450816) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10994736881380318601250) (lf 14027432081) (lf 3260687)) (node (lf 10268876933) (lf 103916265447573) (lf 105784551419033653416149022) (lf 3506497)) (node (lf 85837127537679366701088780) (lf 103915996946589) (lf 8389501035) (lf 3359091)) (node (lf 123708011454621) (lf 9445602263833815416992) (lf 141304224653533) (lf 126454038577176))) (node (node (node (lf 774704907479523460) (lf 704591) (lf 774704907479523460) (lf 774704907479523460)) (lf 11068532857727317475340) (lf 12617996333166656798742) (lf 3391773)) (node (lf 47832446984211) (lf 855785096552431766) (lf 123710025212113) (lf 3342667)) (node (lf 4228128799) (lf 34638576148511) (lf 138554371817644) (lf 3359103)) (node (lf 11476983971) (lf 15638143175) (lf 141304358887615) (lf 138548935098396)))) (node (node (node (node (lf 1409359877) (lf 13893009460) (lf 1409359877) (lf 1409359877)) (lf 94569074278532) (lf 5436448781) (lf 1157563659344150720)) (node (node (lf 10035389081661512712200) (lf 139653010145376) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 16040468655) (lf 53332555816989) (lf 3244331)) (node (lf 119307280507017) (lf 1116998273120764056) (lf 195720318058532) (lf 3408225)) (node (lf 1318945) (lf 140200551866543) (lf 202317522370640) (lf 12886007872))) (node (node (node (lf 73735) (lf 138550679928886) (lf 73735) (lf 73735)) (lf 1035927981531652230) (lf 778319) (lf 3178761)) (node (lf 15944596496403) (lf 3691405347) (lf 16980353181) (lf 3473719)) (node (lf 50029859659795) (lf 103916399665325) (lf 16712016103) (lf 3539303)) (node (lf 87046200935750735069642768) (lf 106115691389089) (lf 8389615707) (lf 17046757502))) (node (node (node (lf 10268844169) (lf 123158187999296) (lf 10268844169) (lf 10268844169)) (lf 102815948431523) (lf 1810649) (lf 3490065)) (node (lf 12147990677) (lf 103366442524836) (lf 1843297) (lf 3195205)) (node (lf 88521223397517) (lf 7084401006900703232156) (lf 1024109) (lf 3539315)) (node (lf 123708011454609) (lf 1613893) (lf 140754468831420) (lf 94568469331996))) (node (node (node (lf 1302673) (lf 15435874383) (lf 1302673) (lf 1302673)) (lf 97318390292621) (lf 1843417) (lf 3440927)) (node (lf 100065759912070) (lf 104465886920854) (lf 141302345375905) (lf 3359063)) (node (lf 6375596059) (lf 69823216672815) (lf 7449960551) (lf 3473791)) (node (lf 3557072931) (lf 15638077577) (lf 140754602934462) (lf 102266124582956)))) (node (node (node (node (lf 4630618117) (lf 16644472884) (lf 4630618117) (lf 4630618117)) (lf 3691307043) (lf 7315628109) (lf 3227907)) (node (node (lf 10805715081) (lf 16913465468) (lf 10805715081) (lf 10805715081)) (lf 12819226791) (lf 68725987057693) (lf 3440941)) (node (lf 6789122479188201341064) (lf 11585104751532957909034) (lf 1612349146651181094) (lf 3539297)) (node (lf 53328528793625) (lf 7084410014100092207262) (lf 1007667) (lf 1695879))) (node (node (node (lf 1122439) (lf 12482895930) (lf 1122439) (lf 1122439)) (lf 162730271342600) (lf 1827023) (lf 3326217)) (node (lf 29139004497941) (lf 1482805) (lf 53332690034775) (lf 3440955)) (node (lf 10604478619) (lf 139100906021037) (lf 7449960547) (lf 3342703)) (node (lf 106113677910169) (lf 106115557105825) (lf 8523833403) (lf 100065759117336))) (node (node (node (lf 24740957921293) (lf 139650862661696) (lf 24740957921293) (lf 24740957921293)) (lf 129205167055019) (lf 1810581) (lf 3375385)) (node (lf 17044108140563) (lf 1499191) (lf 53332555800657) (lf 3211591)) (node (lf 121508719763613) (lf 35738356244535) (lf 8389500973) (lf 3219847)) (node (lf 8265006124671624741008) (lf 1613957) (lf 2089087) (lf 105563585773596))) (node (node (node (lf 1433735) (lf 16912449615) (lf 1433735) (lf 1433735)) (lf 8707709976289488486564) (lf 1777817) (lf 3162407)) (node (lf 18143619768329) (lf 106115288719513) (lf 9445746397715736690848) (lf 3490135)) (node (lf 86441664369572614550798358) (lf 106115691405495) (lf 8523735087) (lf 10201653272)) (node (lf 3557138469) (lf 1044953874094915720) (lf 141304359002305) (lf 13892943916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138550008840236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 303109) (lf 1925325) (lf 141304224751809)) (node (node (lf 1187857) (lf 15435874390) (lf 1187857) (lf 1187857)) (lf 7449468971) (lf 16711884953) (lf 3408169)) (node (lf 10330573015638421454868) (lf 136901614280857) (lf 7181492323) (lf 3490139)) (node (lf 10671579287) (lf 106115691372703) (lf 140203773452463) (lf 12080021511))) (node (node (node (lf 11074084997) (lf 12214362166) (lf 11074084997) (lf 11074084997)) (lf 56628540203047) (lf 15906480325) (lf 3350935)) (node (lf 14027202705) (lf 97318457409680) (lf 16980386013) (lf 3424565)) (node (lf 7969822190145161560200) (lf 855787295844155546) (lf 128108608413863) (lf 3506533)) (node (lf 53328528777233) (lf 21475369022) (lf 136904835801273) (lf 15435874311))) (node (node (node (lf 1140924421) (lf 16644522042) (lf 1140924421) (lf 1140924421)) (lf 32438613270563) (lf 6510223377) (lf 3162383)) (node (lf 99516339658901) (lf 1387137825643986964) (lf 69825498701855) (lf 3408193)) (node (lf 51129237069837) (lf 106115557073053) (lf 130857723322538) (lf 3482023)) (node (lf 123705863938201) (lf 9445602264933595545760) (lf 208915598884956) (lf 13892780056))) (node (node (node (lf 95118293082253) (lf 2031683) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 1540282755513507910) (lf 3522841)) (node (lf 47832447000599) (lf 1396149973036613654) (lf 12986944728738600452128) (lf 3244363)) (node (lf 8117414155484147122316) (lf 69823350956087) (lf 68726792233005) (lf 3473789)) (node (lf 87650737709102135901454371) (lf 126457663250566) (lf 1720444884832075838) (lf 123155772080156)))) (node (node (node (node (lf 10872733828) (lf 105565196386356) (lf 10872733828) (lf 10872733828)) (lf 99517413499043) (lf 5436448837) (lf 1157564759124410560)) (node (node (lf 2214731785) (lf 126458870415456) (lf 2214731785) (lf 2214731785)) (lf 11879702699) (lf 12765696389844770185242) (lf 3522857)) (node (lf 101715094462613) (lf 9150449853405433594008) (lf 195720318304292) (lf 3277151)) (node (lf 14966579351) (lf 105015911309487) (lf 202317522370640) (lf 12482723847))) (node (node (node (lf 13221798021) (lf 123157516910646) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 1695823) (lf 3514795)) (node (lf 1812127763) (lf 3557187619) (lf 139103322218653) (lf 3359031)) (node (lf 32437539397651) (lf 106115557187757) (lf 1071984270166769830) (lf 3424615)) (node (lf 53330676293657) (lf 21475368992) (lf 136904768684216) (lf 16912449543))) (node (node (node (lf 84122371432581) (lf 12885549120) (lf 84122371432581) (lf 84122371432581)) (lf 96218878664867) (lf 123709085556881) (lf 3293455)) (node (lf 12147957909) (lf 101716973625493) (lf 140202833862815) (lf 3522881)) (node (lf 10478164982626875818004) (lf 139100905971885) (lf 8389501035) (lf 3391859)) (node (lf 106113677861009) (lf 565315) (lf 141304224653501) (lf 16644243480))) (node (node (node (lf 918828891648401540) (lf 1695830) (lf 918828891648401540) (lf 918828891648401540)) (lf 1351139264859291660) (lf 1777753) (lf 3440925)) (node (lf 47832447049751) (lf 104465954168998) (lf 123710025212065) (lf 3178833)) (node (lf 6375612447) (lf 69823216705591) (lf 130307833036972) (lf 3383707)) (node (lf 93469629776035) (lf 15638077637) (lf 141304358756543) (lf 139648446742556)))) (node (node (node (node (lf 2483101701) (lf 12080300084) (lf 2483101701) (lf 2483101701)) (lf 98967120789636) (lf 6241755205) (lf 3162371)) (node (node (lf 9731940489) (lf 16644882534) (lf 9731940489) (lf 9731940489)) (lf 11745452199) (lf 68725718605853) (lf 3309867)) (node (lf 88520954912905) (lf 1531963) (lf 1892455) (lf 3440993)) (node (lf 18144022470681) (lf 140200551866527) (lf 24696963152) (lf 1105987))) (node (node (node (lf 188423) (lf 139650191573046) (lf 188423) (lf 188423)) (lf 2617548809) (lf 909391) (lf 3211529)) (node (lf 29138736029715) (lf 3691405331) (lf 139103053652125) (lf 3506487)) (node (lf 50031738740763) (lf 103916399665309) (lf 16644907238) (lf 3162479)) (node (lf 88521357631641) (lf 141300197744825) (lf 8389615675) (lf 85772107743256))) (node (node (node (lf 684626317392527492) (lf 126456722931776) (lf 684626317392527492) (lf 684626317392527492)) (lf 129204227498147) (lf 1777861) (lf 3358995)) (node (lf 12147925125) (lf 103366442524820) (lf 53332690051153) (lf 3227973)) (node (lf 121506840682651) (lf 9298023808194401632412) (lf 893005) (lf 3252619)) (node (lf 7084274890716363292816) (lf 5167947781) (lf 140754468700348) (lf 98966515908636))) (node (node (node (lf 1433745) (lf 15436734566) (lf 1433745) (lf 1433745)) (lf 130304812884133) (lf 16711950553) (lf 3522847)) (node (lf 100066162565254) (lf 106115288719541) (lf 9445746397716005191888) (lf 3408215)) (node (lf 4228112407) (lf 69823216672799) (lf 8523735147) (lf 3506559)) (node (lf 303139) (lf 1044953874766020804) (lf 140203706269886) (lf 105564659515436)))) (node (node (node (node (lf 2483200005) (lf 138550545711156) (lf 2483200005) (lf 2483200005)) (lf 6912532515) (lf 6241755149) (lf 3252619)) (node (node (lf 11879456905) (lf 17047683198) (lf 11879456905) (lf 11879456905)) (lf 16040452263) (lf 68725718491165) (lf 3457325)) (node (lf 7969714099905612644488) (lf 11585104751532957909018) (lf 1612345298024710182) (lf 3375461)) (node (lf 53330676293663) (lf 9371810785588751483038) (lf 811059) (lf 704519))) (node (node (node (lf 1237127) (lf 13893058618) (lf 1237127) (lf 1237127)) (lf 19864535048) (lf 1958095) (lf 3178765)) (node (lf 29138736029701) (lf 1387137825643986964) (lf 69825498701915) (lf 3522875)) (node (lf 12483543195) (lf 139100906021021) (lf 7449960491) (lf 3375473)) (node (lf 123705863954585) (lf 141300197695665) (lf 8255135803) (lf 102264782405656))) (node (node (node (lf 24740957888517) (lf 1695811) (lf 24740957888517) (lf 24740957888517)) (lf 129205167022243) (lf 1613973) (lf 3408153)) (node (lf 30238247673875) (lf 34638307581975) (lf 53332555735073) (lf 3227975)) (node (lf 6936696433977169445004) (lf 35738356244511) (lf 7315497005) (lf 3375485)) (node (lf 1335331) (lf 13758931077) (lf 69827243663455) (lf 10469531676))) (node (node (node (lf 1433759) (lf 16913129596) (lf 1433759) (lf 1433759)) (lf 8707709976289488486540) (lf 16711884953) (lf 3211559)) (node (lf 18143619751945) (lf 136902151184567) (lf 9445746396616225063072) (lf 3539287)) (node (lf 10805829787) (lf 106115691405487) (lf 69826438324327) (lf 10469212167)) (node (lf 3020201989) (lf 1044953874766020744) (lf 141304358969569) (lf 11543429164))))) (node (node (node (node (node (lf 1106053) (lf 139649520484396) (lf 1106053) (lf 1106053)) (lf 29140078338053) (lf 1925327) (lf 141304224555201)) (node (node (lf 1140957193) (lf 2031702) (lf 1140957193) (lf 1140957193)) (lf 4228243495) (lf 6376104027) (lf 3424553)) (node (lf 10330573011789929414664) (lf 136902151184537) (lf 6913024035) (lf 3539291)) (node (lf 12819095707) (lf 140200686117047) (lf 1076488969238724782) (lf 12080701492))) (node (node (node (lf 10000375941) (lf 12214460470) (lf 10000375941) (lf 10000375941)) (lf 88859811120685952352403462) (lf 15906611405) (lf 3416479)) (node (lf 7674638256168252833928) (lf 105564995960976) (lf 15101304989) (lf 3473717)) (node (lf 1269787) (lf 103366643761306) (lf 131407143297191) (lf 3539301)) (node (lf 53330676293661) (lf 175926223028256) (lf 140754200363224) (lf 15436144742))) (node (node (node (lf 1677795333) (lf 138550948364346) (lf 1677795333) (lf 1677795333)) (lf 58827831877675) (lf 12396644407632502292496) (lf 3211535)) (node (lf 10537345173) (lf 169328347742228) (lf 69825364451415) (lf 3440961)) (node (lf 18143888187405) (lf 139101174472877) (lf 1941613) (lf 3506545)) (node (lf 106113677893777) (lf 9445602264933595480224) (lf 1711436586065690716) (lf 10201251864))) (node (node (node (lf 95118293049477) (lf 16912449603) (lf 95118293049477) (lf 95118293049477)) (lf 1351104630041640972) (lf 1540282755513507862) (lf 3326235)) (node (lf 30238650327059) (lf 105015777091751) (lf 12986944728738332016672) (lf 3260747)) (node (lf 8117414157133615890572) (lf 69823350956079) (lf 139104127639725) (lf 3506557)) (node (lf 11208532131) (lf 15637995717) (lf 1720444884831944766) (lf 126454307012636)))) (node (node (node (node (lf 1089541) (lf 12080144436) (lf 1089541) (lf 1089541)) (lf 99517413499013) (lf 6241787981) (lf 1157564759124213952)) (node (node (lf 5435957257) (lf 16644833376) (lf 5435957257) (lf 5435957257)) (lf 11879702695) (lf 1810525) (lf 3162411)) (node (lf 88520954929289) (lf 1116994424628740248) (lf 195719646969892) (lf 3318163)) (node (lf 14966841503) (lf 105015911309471) (lf 24696963180) (lf 12483354682))) (node (node (node (lf 7231862348606289805445) (lf 126456051843126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 819750800901554310) (lf 663631) (lf 3547567)) (node (lf 10109040946669330530323) (lf 3557187603) (lf 16980353229) (lf 3408183)) (node (lf 50029725442067) (lf 106115557187741) (lf 127558852591782) (lf 3457383)) (node (lf 53330676293649) (lf 106115691421881) (lf 8523849851) (lf 16912539772))) (node (node (node (lf 9731907717) (lf 13893107776) (lf 9731907717) (lf 9731907717)) (lf 102816082665643) (lf 15101206673) (lf 3326223)) (node (lf 99516339626117) (lf 103915996881045) (lf 123160269275294) (lf 3547567)) (node (lf 10478164982626875768844) (lf 139100905971869) (lf 7315742765) (lf 3424627)) (node (lf 123705863905425) (lf 581699) (lf 141304224522429) (lf 138548666662936))) (node (node (node (lf 9961593105864873607174) (lf 15033172047) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11068532857727317475340) (lf 53332287348761) (lf 3490077)) (node (lf 100615985504407) (lf 104465954168982) (lf 123710025113761) (lf 3244369)) (node (lf 2080595991) (lf 69823216705583) (lf 138554371571884) (lf 3408255)) (node (lf 1351717) (lf 14027366537) (lf 140754603065566) (lf 98967589650476)))) (node (node (node (node (lf 4630585349) (lf 123157382692916) (lf 4630585349) (lf 4630585349)) (lf 98967590576260) (lf 7315497029) (lf 3187075)) (node (node (lf 10805715085) (lf 138553901154406) (lf 10805715085) (lf 10805715085)) (lf 12819226795) (lf 68725987057741) (lf 3326251)) (node (lf 101715631349909) (lf 34638576050203) (lf 61029808365639) (lf 3490145)) (node (lf 35736342749213) (lf 140200551833775) (lf 24696946768) (lf 1695751))) (node (node (node (lf 319495) (lf 105565599039546) (lf 319495) (lf 319495)) (lf 19864535076) (lf 1712335) (lf 3227913)) (node (lf 29139004465171) (lf 3959840803) (lf 1135030266232406172) (lf 3522871)) (node (lf 10404368998033204142098) (lf 139100906021045) (lf 1925227) (lf 3285391)) (node (lf 106113677910173) (lf 141300197744801) (lf 8523833451) (lf 94568200896536))) (node (node (node (lf 1155085) (lf 16644571200) (lf 1155085) (lf 1155085)) (lf 129205167038635) (lf 1777813) (lf 3490067)) (node (lf 810733705035423876) (lf 101167217803412) (lf 53332690018385) (lf 3293509)) (node (lf 121506572230805) (lf 9298010295745849426076) (lf 892973) (lf 3449251)) (node (lf 8264866511433774596240) (lf 1459208065340948484) (lf 1153060608667254972) (lf 100066027552796))) (node (node (node (lf 1695889) (lf 2031695) (lf 1695889) (lf 1695889)) (lf 130303739076749) (lf 15101272217) (lf 3178785)) (node (lf 1253401) (lf 101717107974297) (lf 8302034753247350751392) (lf 3424599)) (node (lf 6375596055) (lf 96114251527134608856825886) (lf 8523735143) (lf 3539327)) (node (lf 29140078338083) (lf 972891882010476680) (lf 141304359002361) (lf 11543273516)))) (node (node (node (node (lf 4630683653) (lf 139650057355316) (lf 4630683653) (lf 4630683653)) (lf 3691372583) (lf 14832771277) (lf 3285391)) (node (node (lf 14026940553) (lf 139654889193596) (lf 14026940553) (lf 14026940553)) (lf 16040583343) (lf 12839366271999406604316) (lf 3522861)) (node (lf 7969822190145161576596) (lf 11585104749883086422042) (lf 1612349146650951718) (lf 3391845)) (node (lf 35736342732825) (lf 9371810785588483047582) (lf 203417839222834) (lf 1106006))) (node (node (node (lf 1368199) (lf 12482953274) (lf 1368199) (lf 1368199)) (lf 19864518664) (lf 1712209) (lf 3195149)) (node (lf 29139004465157) (lf 169328347856932) (lf 53332690034719) (lf 3277119)) (node (lf 1286173) (lf 106115557138605) (lf 16040960235) (lf 3408241)) (node (lf 123708011454623) (lf 141300197695649) (lf 2072701) (lf 105563317338136))) (node (node (node (lf 42334217805837) (lf 704579) (lf 42334217805837) (lf 42334217805837)) (lf 837765199746654370) (lf 14832836757) (lf 3424537)) (node (lf 47830433718291) (lf 1396149973036711974) (lf 53332287299617) (lf 3342663)) (node (lf 8117288054694580748428) (lf 69823350956091) (lf 8389501005) (lf 3391869)) (node (lf 2617548835) (lf 1630279) (lf 69827243663423) (lf 10469629980))) (node (node (node (lf 1695903) (lf 17046683727) (lf 1695903) (lf 1695903)) (lf 8707709974640019669132) (lf 16711950553) (lf 3227943)) (node (lf 48929945329673) (lf 136901614297241) (lf 843875) (lf 3211609)) (node (lf 10805829783) (lf 106115691405471) (lf 110621361574202983892762670) (lf 10470088732)) (node (lf 368677) (lf 1044953874766004360) (lf 141304358969537) (lf 123156845821996))))) (node (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (lf 3557138469) (lf 15705161932) (lf 141303956119745)) (node (node (lf 2214731789) (lf 16912449622) (lf 2214731789) (lf 2214731789)) (lf 7449468967) (lf 8255152219) (lf 3457321)) (node (lf 10330573015638421454856) (lf 864792845495992472) (lf 7315431461) (lf 3178845)) (node (lf 14966579355) (lf 140200686117039) (lf 1144045712696787118) (lf 12214255623))) (node (node (node (lf 11074117765) (lf 13893025846) (lf 11074117765) (lf 11074117765)) (lf 100617059360931) (lf 15906480269) (lf 3449251)) (node (lf 1543675923) (lf 3691421747) (lf 139103322218701) (lf 3506485)) (node (lf 32437673631771) (lf 104466155389082) (lf 130857454854342) (lf 3359079)) (node (lf 35736342700049) (lf 175926223028256) (lf 140754200363192) (lf 2031623))) (node (node (node (lf 1677860873) (lf 139650460008506) (lf 1677860873) (lf 1677860873)) (lf 10994736874783114616866) (lf 15101206733) (lf 3244303)) (node (lf 99516071190661) (lf 103916265447589) (lf 69825364418591) (lf 3473729)) (node (lf 51129505521685) (lf 139101174472861) (lf 893035) (lf 3539313)) (node (lf 123705863938193) (lf 9445602264933327044768) (lf 208915598770268) (lf 123155503644696))) (node (node (node (lf 112711552966797) (lf 17046683715) (lf 112711552966797) (lf 112711552966797)) (lf 1351139264859291684) (lf 1540279456911376406) (lf 3375389)) (node (lf 47830836371475) (lf 105015777091735) (lf 12986944727638820388896) (lf 3293515)) (node (lf 2214846487) (lf 69823350956063) (lf 139104127393965) (lf 3539325)) (node (lf 11476967587) (lf 15638077639) (lf 1720444884026638398) (lf 16644276252)))) (node (node (node (node (lf 872488965) (lf 12080242740) (lf 872488965) (lf 872488965)) (lf 98967590576290) (lf 7315529805) (lf 1157564758855778496)) (node (node (lf 5436088337) (lf 138553498501216) (lf 5436088337) (lf 5436088337)) (lf 12819243183) (lf 68725987057755) (lf 3195179)) (node (lf 119307817394327) (lf 1116998273120780440) (lf 1603340847549022244) (lf 3375457)) (node (lf 8191210140627843104918) (lf 140200551866551) (lf 202317522370640) (lf 12885426183))) (node (node (node (lf 1105927) (lf 16644489270) (lf 1105927) (lf 1105927)) (lf 1035923583015338118) (lf 647239) (lf 3383707)) (node (lf 1220629) (lf 3959873587) (lf 14832738461) (lf 3424567)) (node (lf 50031738724379) (lf 139101174472891) (lf 130857387475110) (lf 3506535)) (node (lf 87045020344130017658339344) (lf 106115691421857) (lf 8389615723) (lf 17046683655))) (node (node (node (lf 10268778629) (lf 12885606464) (lf 10268778629) (lf 10268778629)) (lf 129204361732267) (lf 1008921229322190992) (lf 3457297)) (node (lf 10537312389) (lf 846777897163456660) (lf 139652943691934) (lf 3178821)) (node (lf 88521223397525) (lf 139100905906333) (lf 68726792478765) (lf 3506547)) (node (lf 123708011454617) (lf 811075) (lf 140754468831452) (lf 139648178307096))) (node (node (node (lf 1187975) (lf 15034081376) (lf 1187975) (lf 1187975)) (lf 1351139264859242508) (lf 189122443157528) (lf 3522845)) (node (lf 86871620378758) (lf 101167352037526) (lf 141302345490593) (lf 3342673)) (node (lf 4228112411) (lf 69823216705567) (lf 1957999) (lf 3441023)) (node (lf 3020202019) (lf 15637979273) (lf 140754603065534) (lf 100067101294636)))) (node (node (node (node (lf 1409392645) (lf 126455917625396) (lf 1409392645) (lf 1409392645)) (lf 1368103) (lf 5167947789) (lf 3195139)) (node (node (lf 11879456909) (lf 139653412798566) (lf 11879456909) (lf 11879456909)) (lf 16040452267) (lf 53332555702301) (lf 3391789)) (node (lf 119309428072601) (lf 67624193450027) (lf 1612349146651181126) (lf 3514795)) (node (lf 35736342749209) (lf 140200551833759) (lf 1007715) (lf 1105999))) (node (node (node (lf 581639) (lf 12482797626) (lf 581639) (lf 581639)) (lf 162730271342600) (lf 1695943) (lf 3293449)) (node (lf 15944596496389) (lf 3959840787) (lf 1826911) (lf 3359035)) (node (lf 102815008792731) (lf 103916399599773) (lf 7315742763) (lf 3309935)) (node (lf 123705863954589) (lf 106115557171361) (lf 8523833435) (lf 98966247473176))) (node (node (node (lf 15944059559941) (lf 138551351017536) (lf 15944059559941) (lf 15944059559941)) (lf 102816082649251) (lf 1810629) (lf 3178773)) (node (lf 1237015) (lf 103366241058964) (lf 53332689952801) (lf 3342661)) (node (lf 103914654638229) (lf 1564735) (lf 8389501005) (lf 3187075)) (node (lf 8265006124671624773776) (lf 1679557) (lf 139104060407996) (lf 102265050841116))) (node (node (node (lf 1302663) (lf 2031823) (lf 1302663) (lf 1302663)) (lf 6936768500368374268044) (lf 2040025) (lf 3359011)) (node (lf 18143619768341) (lf 136901614297269) (lf 9445746397716005191840) (lf 3473751)) (node (lf 6375858207) (lf 96114251522628260181950494) (lf 7449927727) (lf 10200743943)) (node (lf 3557072931) (lf 1044949476048404616) (lf 141304359002337) (lf 11543371820)))) (node (node (node (node (lf 4630814725) (lf 102266795671606) (lf 4630814725) (lf 4630814725)) (lf 6912598055) (lf 15906513101) (lf 3293443)) (node (lf 11879587985) (lf 106114751783085) (lf 12839492372788972978204) (lf 3375413)) (node (lf 7969822186296669536392) (lf 104466222637226) (lf 131407277777095) (lf 3424613)) (node (lf 53328528777241) (lf 1581121) (lf 141303956185273) (lf 15033171975))) (node (node (node (lf 1630343) (lf 123157785346106) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 6510223437) (lf 3244301)) (node (lf 10182728842672787832836) (lf 169328347856916) (lf 69825498701911) (lf 3350935)) (node (lf 18143888236557) (lf 106115557138589) (lf 15906726059) (lf 3441009)) (node (lf 88521223381137) (lf 7121298999747529801888) (lf 1711436586065690716) (lf 10201096216))) (node (node (node (lf 9887797112474236461060) (lf 15033172035) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1053937981860438178) (lf 14832672917) (lf 3473689)) (node (lf 30238650343447) (lf 1396149973036711958) (lf 12986944728738600517712) (lf 3162443)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 8389500973) (lf 3416479)) (node (lf 2885984291) (lf 12027664488512300269574) (lf 69826438225983) (lf 13892812828))) (node (node (node (lf 1695919) (lf 17047347326) (lf 1695919) (lf 1695919)) (lf 8707709976289488437388) (lf 15101272217) (lf 3309863)) (node (lf 48930482233353) (lf 106115288703129) (lf 876643) (lf 3359067)) (node (lf 12819112095) (lf 140200686117051) (lf 140203773485287) (lf 11543085063)) (node (lf 3557072901) (lf 12175328519692063703106) (lf 141304358772929) (lf 126455380754476))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x138244fc3590745 0x139a450c4910972 0x1192451c43f092e 0x1462452c0eb0982) (w 0x119a111c2230aee 0xb72453c0e308da 0x88428c88a98b36 0x22b60f3800a9157)) (q (w 0x22be0e381b70101 0xb7a458c75f0d41 0x188c31048b38d56 0x16cc2e046218006) (w 0x22de31386a2916b 0x173a45cc3410ba1 0x1d4c37148bb8946 0x22f600183ff0c32))) (q (q (w 0x22fe1c2838f06a1 0x1b2a460c4ad080d 0xa9c15f46cb8c5a 0x231615482bc9187) (w 0x1a94463c7430e41 0xc30d86189193 0x184095863f0c33 0x191230dc14d0296)) (q (w 0xc03686170eb2 0x16c09581271197 0x1b12466c14d0296 0x1dac35548cf8eaa) (w 0xb74469c6c111a3 0x1c9a46ac2210742 0x236638d88d78ed6 0x7f4110850b0a32)))) (q (q (q (w 0x82c00548db89fa 0x32c16a88dd841a 0x238623d85a891bf 0x1d7c3ae48e385fa) (w 0x1b0a473c6c311cb 0x239c1d248e98ebe 0x23b6250840691d7 0x1d82477c2a9057d)) (q (w 0x6ac1d248f1916e 0x23d610082bc91e7 0x167247bc30311c1 0x2023a5c6250e96) (w 0xaf247cc1bd03a2 0x126427048fb840e 0x1b4311864c91fb 0xb82326c6dd0c47))) (q (q (w 0xb5a47fc5190b36 0x34416b49018666 0x18bc3a4859c9207 0x241e0e68080920b) (w 0x1d6a484c0cb05a9 0x16742e187490ed6 0x1a843af865a8e93 0x1aa631686a89217)) (q (w 0x1742486c76b0d81 0x1d5437a490f8a8a 0x1194489c76f1223 0x1abe3aa86ae922b) (w 0x12c42eb49178ede 0x246e0ce83aa9233 0x163248ec4bf09c1 0x1bc4232491f8aea))))) (q (q (q (q (w 0x248e25f89218c5e 0x249639587550edd 0x1c6c493c76b0ed1 0x24ae0d283a69253) (w 0xb4a35ac62d0d69 0x1caa496c0cb0682 0x249428c472b8eaa 0x24364868768925f)) (q (w 0x249c39d49318bc6 0x24d62c685e11267 0xeaa49bc8e50e79 0x1d7c38849398d86) (w 0x24f6270893b8eba 0xc0c49fc47b0b55 0x1c5638b87149283 0xeaa4a1c4e10d92))) (q (q (w 0x12c42e9494591ce 0x252636583aa928f 0x1aac31786c10745 0x19143ac86e08c5f) (w 0x15c44a5c06d07fe 0x1dac32c494d8aee 0xdac2f246ab8d56 0x25463b5873a929f)) (q (w 0x1a024a9c1870271 0x255e170895591a2 0x17844acc9270e1d 0x25761ac88d492b7) (w 0x16a24afc90d074d 0x24c41d1496185ee 0x206c30188189263 0x73c09049639016)))) (q (q (q (w 0x32c230496588fe 0x25a61a085d292cf 0x2a4b5c5f710a1 0x1d5438f496d8f1a) (w 0x2a4b7c6990e3f 0x1d6434747918f22 0x25c63c0800a8d1f 0x2a4b9c8b10d85)) (q (w 0x23a438e49758f0a 0x25de3aa869891d3 0x1a8a4bcc7a90015 0x1d7c34b497792ee) (w 0x1c4a4bdc6c30d2f 0x25bc288497d8c4e 0x1c724b7c55f04de 0x260639e897f8ebe))) (q (q (w 0x1d8c34dc7430d35 0x19be316866e9307 0x261621a843707f5 0x2024c3c6290d49) (w 0x262e147898982fe 0x16a21bec37d0101 0xa9c160498d8c06 0xfe41eb844e931f)) (q (w 0x11dc2d5499187f6 0x26563a187629327 0x260e13789830b81 0x75a4cbc1e50015) (w 0x14942f944f189e2 0x26662d985c28a4b 0xeac4cdc8e90a21 0x267e2af85c0933b)))))) (q (q (q (q (q (w 0x189449c49a18b5a 0x268e1ac83a08c4b 0xb14312c6250d41 0x26961a582d08d43) (w 0x108621184210b9d 0x13cc27d818103a5 0x19a63af8668934f 0xb5a4d4c20b1349)) (q (w 0x26b61a589ab8416 0xb124d7c3450ba5 0x26c639086290d4a 0x47a4d9c33b0641) (w 0x17d42d249b5818a 0x26d623d89b4936f 0x1c9a4dcc37905d9 0xe24040472792a2))) (q (q (w 0x249c3ad4951870e 0x12c41a385d29377 0x26fe22384fa937b 0x7aa4e0c357074d) (w 0xb7418c8217047e 0x27161a685d29387 0x9224e3c4ab0ba5 0x2726132826f0a6e)) (q (w 0x11e44e5c0c50235 0x273e2af85c6939b 0x174a4e8c38f05d9 0x275625889d38676) (w 0xdf24ebc4bf0bc9 0xe4c040437b86f6 0x17d42e9437d8722 0x15942b3840693b3)))) (q (q (q (w 0x277625885d713b7 0x173a336c62b0cd9 0xe2c18f49df8a8a 0x1b8637083fe93c3) (w 0x162a4f1c5450bad 0xc144c649e58aea 0x278612689e093cf 0x27a609b838d0641)) (q (w 0x170a4f5c9e10102 0xdac16f49ed8b32 0x13c60be84f093df 0xaf24f8c2011031) (w 0x166428689f39192 0x16642f249f58b2e 0x27e62dc831893ef 0x22aa4fdc4fd0a31))) (q (q (w 0xc7a4fec3630aea 0x14f42c3829d052e 0x28063aa876093ff 0x1652501c5ad0b81) (w 0x13f42854a058886 0x15d425f85e6940f 0x185436f83fe9413 0x28361c385ee9417)) (q (w 0x1a7a507c8d10eb5 0xe8a3b4c7690ed6 0x3b40404a1186c6 0x184c3ab86569427) (w 0x1af205fc003017e 0xddc32bc6490e6a 0x1bac222437780da 0x185603686430c2a))))) (q (q (q (q (w 0x1af60478235050a 0x85250ac32905a1 0xc82107c20f000e 0x1dac378421586f2) (w 0x128c23984608de3 0x1b7c3ab863a942f 0x10fc22183ff00be 0x6ac4a285c08dbf)) (q (w 0xc9c0c181389433 0x28762cc89309437 0x170250fc2210469 0x1d74510c50b0b2e) (w 0x239c1d1471d8e3a 0x16cc1ac85c10ebb 0x289610085109447 0xb72513c5591445))) (q (q (w 0x6ec4834a298442 0x241e15488fa8377 0x28ae19c825504f9 0x28b62e285970a15) (w 0x189c31487610e42 0x1972313c6a30d4a 0x40c1d08a2f919e 0x1c5c3304a3186ae)) (q (w 0x28d60c1813a9467 0x1c241ff861d0dc9 0x7ee0fd823c8c3b 0x1b961a286030ba9) (w 0xbf4384c4810b51 0x28e61ab82ea946f 0x8f251dc2fd05d5 0x85c11a4a3d8082)))) (q (q (q (w 0x29064bf8682947f 0xffa521c19d0749 0x233c34246e38dc6 0x8f4522c3a9119f) (w 0x29263008890948f 0x198411d862b0d11 0x19863aa86848c57 0x169a342c8cf0479)) (q (w 0x180c2d346898602 0x2576157895c919f 0x287c314c6290d0d 0x293629885a49497) (w 0x293e36286af1451 0xb0a528c0d105a5 0x32c1694a539192 0x295e18288e094ab))) (q (q (w 0x42252cc4fd0a2d 0xaee10082bb1216 0x19140364a5b8552 0x297616485a88c8b) (w 0x1972316c62d0cc5 0x15442e0465d8eaa 0x1c864ca87208cc7 0x2656150829f0101)) (q (w 0x165252fc0e305bd 0x298e2e08a61926e 0x232a343c9870d0d 0xaf24c3c0df01b6) (w 0x234c52f4a65854e 0x234e1ac82af0742 0x1714533c7210a15 0x2622534c5990b36))))))) (q (q (q (q (q (q (w 0x262617782ed0532 0x29ae252847108c1 0x1c72536c2a705c1 0x2904285471d8ebe) (w 0xeaa3afc4fd143e 0xbb2537c107145e 0x85c1784a7185ee 0x29d6100823c94e7)) (q (w 0xb5a53bc60d0b51 0x242c0804a798662 0x1ba41ff4101857e 0x29ee24c85c28dd3) (w 0x235c3404a7d8b66 0x14a540c51b14ff 0x2a0e04c80210226 0x18d237ac97d0de9))) (q (q (w 0x1d4c36946358ea6 0x1d5c30980028da7 0x18c0df81648c27 0x2a162d685e492fb) (w 0xb0a543c4b908c5 0x150412f4a898552 0x2a361c785f09517 0x1a8e3518a010b85)) (q (w 0x202500c78d0101 0x23ea547c395072e 0x189c15e4a91854e 0xf441f94a9394d2) (w 0xe0c1c08080952b 0x1a8e2d686a28703 0x8d254ac3dd1529 0x20f2343c2c10d0e)))) (q (q (q (w 0x2a5e41f8847097e 0x192254cc2a71451 0x195c03646498e6a 0x282c367437586ea) (w 0x1cd62d685c28caf 0x259601d803912c9 0x2a6e21c843509f1 0x17ba459c76b1165)) (q (w 0x1d5c33a4a9d8afe 0x1b40d786758c86 0x19d633a806c835f 0x2a7e26384c51295) (w 0xc7a550c53d0bdd 0x2a9619b8aa384aa 0xb12500c83b1401 0x94c0f54aa791e2))) (q (q (w 0x2aa6128831e84a7 0x2aae285859b0581 0x142a292c52505e1 0x27c4c54aad8b36) (w 0x1ade3b586b69317 0x144235dc6cd0d75 0x14cc1fe4aaf918e 0x185e30b80029563)) (q (w 0xb82559c0e31079 0x186255ac21701c6 0x2ade15682ab03fe 0x1192324c64900d9) (w 0x15d44fd4ab981c6 0x2af622680809577 0x2a0a0aac1550271 0xa5c5454a838072))))) (q (q (q (q (w 0x3c601d80f09517 0x133a266c4390999 0x10ec2c444cf8872 0x161e21d85868b13) (w 0x1612116c03d0459 0xf411745858876 0x8c601e8230845f 0x3ba079c03b01e5)) (q (w 0x10d422740ef8076 0x14e01c8052889f 0x111255fc38f0be5 0xdc1ef4445885a) (w 0xf8601b83e087bf 0xf52024c0310091 0x10c426443d58796 0x15f6219857c8993))) (q (q (w 0x27ba112c0350449 0x28427849ef855e 0x28ae2b28a2a89e3 0x1b7a4ffc43b13fd) (w 0xcc4c346df885a 0x1af621686bc930f 0x2b062f4853d0b0d 0x1b2001c61f0005)) (q (w 0x190c036461f8c8e 0x1b6325806c8c87 0x242323c6510121 0x195405640918c9e) (w 0x2b632980ac8c97 0x5e2327c67102f1 0x19dc0f141798ce6 0xffe37383fe83c7)))) (q (q (q (w 0x122a328c7030915 0x1bfc24546538e0a 0x122e380848a8cab 0x1672338c74d0b39) (w 0x1d3c2ce46738ea2 0x2b63b580ac8b3b 0x19520f1c76b03c5 0x1d0c39646558ed6)) (q (w 0x1b9e3a187408cef 0x1be2048c7430121 0x1c5c32346f98e2e 0x192e38b864a8c8f) (w 0x19c2328c7170ca1 0x1b3434e46718eaa 0x1a2e366868a8d3b 0x19e20bcc6cd02f1))) (q (q (w 0x1d5c34646798eae 0x1b363ab87328d1b 0x18f2321c7570c85 0x1d64368463d8eb2) (w 0x185e3ac86168da3 0x1b6a370c7590dc1 0x1d4c33e46db8ea6 0x18de38686368cfb)) (q (w 0xa36ac70d0da9 0x1c3403640038e1a 0xffe38683fe80db 0x190231cc6bf0c71) (w 0x1afc33246418d7e 0x1a5635f86948ccb 0xf821efc3cd07bd 0x10bc1ef43e1879a)))))) (q (q (q (q (q (w 0xf8621783e087bf 0xf8a35fc7990015 0xa7456043e3886e 0x1c0601f800a8dff) (w 0x2a381c7b10015 0x1e9400547058efa 0x1c5e3ce800a8e1b 0x2a396c7890015)) (q (w 0x1eb400547338ef2 0x1d0e3d0800a8e83 0x1af23a6c33713d5 0x95420346bd82d2) (w 0xa9c16e474f909a 0x1d4e15382de8ea3 0x124c24d85af0dc5 0xc8a3aac5c70b82))) (q (q (w 0xa841bd8081026e 0xc7a14fc32b053e 0xe341914757871e 0xab430c4759826e) (w 0x1284214476b8556 0xc9a214c3d7088e 0x22c4356477d871e 0xa9c3a982bf0f43)) (q (w 0x29622680a493d7 0x3b41764ac18542 0xcac17c83bf132a 0x17ac27a43bf86f2) (w 0x15fc2a14ac389f6 0xcdc0318276958b 0x2b260c180f2958f 0x2b2e1a0830105a5)))) (q (q (q (w 0xa8a566c1fd0479 0x8841704acf80e2 0x2b4e330873e95a3 0x202456ac60312d1) (w 0x261a56bc835108a 0x38c4274ad98432 0x2b7612088ca95b7 0x2b7e301860110a1)) (q (w 0x225256cc21d15b1 0x2b6416e4ae18a62 0x2b8e1b582af13de 0x2b9651489550469) (w 0xe0018693048d 0x10fc4a54ae78a76 0x2bae10582d095d3 0x2bb636188b111f5))) (q (q (w 0x178a577c02712f1 0x8742bc82dd122e 0x180c2fa885895e3 0x2bd602c826e95e7) (w 0x78a57bc0450471 0x261a0f1c2430a0a 0x2be60848103008e 0x2bee02381a90211)) (q (w 0x2bf625d84c31295 0x146a57fc5310a51 0xf82580c22109fa 0x178a581c61f0db6) (w 0x14c42d54b058aea 0x2c262b986e0960f 0xd741d1890d1609 0x15bc2c64b0b8b72))))) (q (q (q (q (w 0x17bc587c6e7161b 0x2c4e1a381649623 0xb4258ac9d71051 0x16e45824b1785ee) (w 0x2c6e17b85aa9633 0x1d1258ec5b913ad 0x26042c647458e2a 0x2c860f2822e963f)) (q (w 0x101a591c6f10cb1 0x6743f14b25904e 0x6240774b278356 0x85c594c2eb05de) (w 0x2cb629e85849657 0x101a597c1fd0a15 0xd744eb4b319022 0x231c2854b338b72))) (q (q (w 0xd941b3861e966b 0x2ce60fc86a0966f 0x149a59dc6770d49 0x2cfe1ee8b3d8ade) (w 0x23ba5a0c9730749 0xd745a04b438c4a 0x14bc4394b4191de 0x2d1e2988852968b)) (q (w 0x169a5a4c84d080d 0x1b4c31f4b4b85f6 0xf0c1c18994969b 0x18ea5a7c2fb0792) (w 0x99c02f82451416 0x4ac18e4b5184de 0x195e32b83d496a7 0x2d561ab856f0bdd)))) (q (q (q (w 0xaf2521c35d1485 0x24cc2c64b5792e6 0x8d410b852896b3 0x2d76013821096b7) (w 0x179249ac5751269 0x151c2c64b5f86de 0x135c2f34b618ae6 0x13fc28544d78b26)) (q (w 0x15d42f04b638a8e 0x2d9e37386a496cb 0x19f41124b698b1a 0x2db60d58b4296d7) (w 0x2dbe106820b0e81 0x164a5b8c47d160d 0xd7458c47458e8a 0x2dd62a986e296e7))) (q (q (w 0x14a25bbc6710edd 0x15e42f14b798ade 0x2c225bdc5b906da 0x2c262ca858d087e) (w 0x2d7e2dc84c316bd 0x191e02384430c8d 0x17925bec3cf1209 0x191a5bfc16902d6)) (q (w 0x10c427246478352 0xd343e84b81885a 0x10cc2c94b838696 0x25ac42c4b85885a) (w 0x17e4302889092d7 0x2e2617982d2970f 0x2e2e0198031020d 0xe8a282c5050a35)))))))) (q (q (q (q (q (q (q (w 0x4c11d4b8d86ba 0x110c3224013846a 0x29ca584c5951612 0x3344b64a7386ae) (w 0x2e4617982d0971f 0x19125c9c1f30a15 0x17ba5cac37306e2 0x15945984b9786ae)) (q (w 0x2e6e06b82ec9733 0xb7a5cec87b080d 0x80c11e4b9f86d2 0x69c30f4ba1808a) (w 0xb7456c82de9747 0x7bc10c823495b3 0x7ee02281fa974b 0x2e4a5d3cba50c32))) (q (q (w 0x5b418d4b938a02 0xcfc19e87d09753 0x127630e849c9757 0x178a30ec1a70755) (w 0xabc5144bad86d6 0x2ec62bf85f2975f 0x19125d9c2290a51 0xd941d14bb58d1e)) (q (w 0x2ee616d823a976f 0x2eee3bd87db1295 0x2ef637185010c31 0x2e7a5dfc21705d5) (w 0x14225cfc2af01be 0xa844a84bc189fe 0x2cba150c3c30792 0x16cc50c4bc389fe)))) (q (q (q (w 0x28a448b8b18978b 0x205a5e3c2af06d6 0x245c52f4bc98a62 0x2f2e1b582af163a) (w 0x1634221843f1299 0x64c0a5494d8b2a 0xbdc16a4bcd824e 0x1f54066872c979f)) (q (w 0x256e4ad84de97a3 0x298a150c33d0541 0x19943744bd38ab2 0xc6418d8537026a) (w 0xb4a09ac31b0156 0x157c5974537867e 0x118c59f85e08ccb 0x2f1259fc6f1124e))) (q (q (w 0x23c415e4bc58aa2 0x15441008bd58b82 0x2f6625f85e097af 0x2f6e46387630b81) (w 0x2e3a5eec6650abe 0x2e3e58b82d30416 0x1c4a5efc5311081 0x24dc2c64be18cba)) (q (w 0x247a5f2ca0317c7 0xc041504be78dce 0x15bc5cb82dc8543 0x17ba5f4c2210a32) (w 0x24cc2c54beb8b02 0x2fb619f87d69267 0x11925f7c9450b8d 0x1ace3598bf18df2))))) (q (q (q (q (w 0x185a5f9c1fd0ebd 0x1d7a5fac2b10566 0x232a5fbc1fd0aaa 0x7aa070c0e101ba) (w 0x15345e14bf984b6 0xbb41158a128a9b 0x284e17c838105d6 0x4225e1c5990bc5)) (q (w 0x2af2084c045016e 0x2af627b84fb0996 0xf7a5fdc6770d61 0xc042d4464d8c9a) (w 0x145c10f864c97fb 0x1b6c371464d8a32 0x28e2600c3df17ff 0x18f43224a39842e))) (q (q (w 0x52c0a6816f00c2 0x804153868680c3 0x300e58f85088c7b 0x3016153836305bd) (w 0x97a603c2fb0b51 0x8241604c0983d2 0x30261498c088413 0x17ba605c6d907bd)) (q (w 0x1b1a606c2990536 0x6440914c0f8dce 0xd840cd83a49823 0x19c633887609827) (w 0xc9c18f832d0271 0x1a1634283aa982b 0x88460bc52d1081 0x303c1d54c19842e)))) (q (q (q (w 0x30762fa85a89837 0xb4c60fc5cd0b51 0x114460f4c2185ee 0x308e5ac8bd8983f) (w 0x309625186010ba5 0x2c12384c3030e11 0x17d42f74c27922e 0x30ae0cf81029853)) (q (w 0x261a460c83b1181 0x2fec28c4c2d8446 0x2fee110857505c2 0x2fa2617c4770b49) (w 0x2302618c8d111ae 0x23062e885d30aca 0x2842619c4730b51 0x22ea61ac363149e))) (q (q (w 0x6042674c378c02 0x9ce139820e9873 0x107c50b815709f5 0x30ee25186010846) (w 0x55c50b83d11339 0x30dc2a288350322 0x7ac3148a3e933b 0x33c162896d0d4a)) (q (w 0x14fc1f58a17015e 0x30ec4ce84fb0ad6 0x168c61b860106a2 0x276c40482010946) (w 0x9ce61b883b04e6 0x207c0fe875f17bd 0x9cc1a582f70fe2 0x128c61b85d30a8a)))))) (q (q (q (q (q (w 0x180461942738c02 0x11cc2d2427384e6 0x9ce30082730b47 0x2f7a4cec60114ad) (w 0x1f5c05c86870442 0x1eec15385d3068e 0x7e4603881f133a 0x1fc42de839f15ae)) (q (w 0x169413984a3135e 0x1692139c4730c02 0x1a224cec4770c06 0x1aac08246898c06) (w 0x80428646ab85c2 0x285e10b852c935f 0x2022355c2a70d56 0x7b410087f1134a))) (q (q (w 0x279a4d2c50b165e 0x26c428549e788f6 0x81c2aa8a3f89fa 0x30de373859295af) (w 0x21023a2c74509c9 0x1fc44ce853115ae 0xd0440480b9068a 0x279c3dd83470fae)) (q (w 0x1c9e393851695af 0x11dc6038bf7103d 0x180c56b88c10fe2 0x1eea4cec99d17be) (w 0xd5c4798ad791c6 0x15bc2ba88470bde 0x1c7c365873f0b1a 0x210427e8b2f0e4a)))) (q (q (q (w 0x20d4139883f0a62 0x6ac1d54c3b933a 0x20241a58b16987b 0x25fc28581ed0402) (w 0x17bc1ab88f30d86 0x16342b78575108e 0x14c442084fd1836 0x20d4139883f0356)) (q (w 0x2b5c61d87f1133a 0x243e4878c2f985e 0x30ee10080b90589 0xd2c1a788090fae) (w 0x1b0c45885550fe2 0x6ac617890f0756 0x267441a8273107e 0x11dc526490f95ae))) (q (q (w 0x1fc45fb884115af 0x243c40f88c1185f 0x30fe0c084cc9183 0x189247ac2a711e9) (w 0x1f5c620c8f5034a 0x30bc1a5834f1012 0x243c40f8273107e 0x2306460899d106a)) (q (w 0x164a487c5550b19 0x6342664c2f8e4e 0x11a2621c5ed0bde 0x24843604c4587ba) (w 0x281a623c46d11e6 0x11b42324c498402 0x2822626c0e31897 0x15d41b18221125e))))) (q (q (q (q (w 0xea426e8592925f 0x1dd43b886cb0dce 0x31462ba8a09189f 0x19dc5dfcbbf0a31) (w 0x31562ba84fd18a7 0x2efa574c44315d1 0x2ba42c9873b11ae 0x1dc45ec85b50b6e)) (q (w 0xd5c1b3836518aa 0x15d4497881f18a2 0x20f4298884109fa 0x20fc3c588371072) (w 0x16dc2f0492f908e 0x31460d286a0977f 0x17d4235892f0b55 0x9cc4ce88351182))) (q (q (w 0x1ad433b89fc925f 0x2c1462ac7750ee2 0x2c1262bc3630b2e 0x1ad43b78a290b32) (w 0x88428c87310e56 0x210462bc57518ae 0x211c4ce883506c6 0x179a62cc8c10bea)) (q (w 0x154c4a54c5b952e 0x317e06182d298bb 0x31662d5853118b1 0x1dd4630c6cb0745) (w 0x316e62d884698c7 0x2f7a632c5b71295 0x211c6318c5b0aea 0x23042fa82730b56)))) (q (q (q (w 0x1dc262dc99d106a 0x6b43a24c37986e 0x319e0d683aa8e8b 0x175a634c9490e31) (w 0x110c3a24c6b869e 0x16dc62e89a48e8b 0x1cf42f0897f0b6a 0x20dc41c8593186e)) (q (w 0x211c1b283670f16 0x20d446087450bea 0x2696139883f133a 0x16dc2f08c530ee1) (w 0x16d42a38934986f 0x20e44d28c3715d2 0x24bc41f878b106e 0xd9c1ab8c59103e))) (q (q (w 0x15d427e8c5b06ca 0x16ac42385311082 0x20d446085f504e6 0x2d84574492f933a) (w 0x235c1ef873b185e 0xd9c59b864d0db6 0x26962ba84fd06ca 0x164a5bac54716e9)) (q (w 0x26940d684431836 0x15d449784bf0976 0x16ac62d85311082 0x20fc3c588371072) (w 0x20d446085f5108e 0x3192497c273133a 0x11dc49749a58b6a 0x30de1a682d2925f))))))) (q (q (q (q (q (q (w 0x18ee321863b00bd 0xd5c06b89150bcd 0x202248ac2eb05de 0x38c40f82f714ea) (w 0x10f41fd8041020e 0x1974330871509ca 0x1eec23686c50d92 0x20fc3dd81ab0756)) (q (w 0x2ba420c84de98a7 0x15cc2db894b1612 0x275c0cd81ad0af2 0x1cfc3b783a90bce) (w 0x305a62cc6c50e26 0x1cac3a889fd042e 0x21024fec3630d5e 0x28242f38b3d967a))) (q (q (w 0x207c1b189fd0ede 0x314c18182fd1012 0x167c4ce8835107e 0x9cc54b892f0b42) (w 0x23042fa8847107a 0x305e36283a293fb 0x1eec17e881f06c6 0x24bc139883f08da)) (q (w 0x17d4423899d106a 0x313c2f34c539182 0x1d4410b85290ade 0x207c1b18c530d5e) (w 0x1eec4a082fd1012 0x20d4139883f08da 0x211c497859f133a 0x118a627c8c10bea)))) (q (q (q (w 0x20e462c8c539222 0x9cc41f878b106e 0x17d4423899d106a 0x1b141d54c5b9182) (w 0xbf43dd81ab18a6 0x20fc62d8363103e 0x211c497899d106a 0x27f41f18c4f07ba)) (q (w 0x23042fa8a970f1a 0x1c62139c83d04e6 0x26541e048c18d6a 0x267611482f0925f) (w 0x2e424fecbe70ee1 0x8044048b91867a 0x199428587f103da 0x295a5f3c273108a))) (q (q (w 0x247c4238c4f8bfa 0x20d45f3871f0e7e 0x9cc422855109fa 0x25340b983a6923f) (w 0x121c26c84db08ca 0x1d842e385c109a6 0x1e2c41b88390d8a 0x1841d344878b2a)) (q (w 0x171c3b386cb0cde 0xd243eb81a50932 0x20245e78b17015e 0x1fc40f6801f0402) (w 0x20e428486650a16 0x1bc42434c538f16 0x10fc629871b0e3e 0x15dc2ca84fd140a))))) (q (q (q (q (w 0x6444e044878b1a 0x123427d85ef1383 0x10f442385fb0b8e 0x16342ca856f0aea) (w 0x314e36287610e7e 0x17ec423857517c9 0x80440482f71866 0x13f4629871f0a16)) (q (w 0xf442844c5388fa 0x10421e847d07ea 0xd8c4754c5b87ba 0x12645f74c5d9406) (w 0x16a42fd883f18cb 0x9cc4228c5d108e 0x1eec3eb8507033a 0x7b416a80cb01a2))) (q (q (w 0x31b617e82ee8a0f 0x171a637c5990b7d 0x24a42f04c718e42 0x13f42a8857517ce) (w 0x31ce24685c297cf 0x111263ac5ad0cc5 0x31de1d58595034e 0x247e298891f1081)) (q (w 0x314e420855118a5 0x31e6139884516e2 0x2cf65828b3d0bc5 0x121a52cc57514b1) (w 0x247c2a885c1126e 0x16ac41f8273108a 0xd245c7491f85fa 0x1fc424c88090fae)))) (q (q (q (w 0x142c33285c70402 0x121c39e897f11ca 0x211c2fe88350aa2 0x211448f85970b5a) (w 0x20f417e883f04e6 0x16fc49d84de923f 0x16ac48f8bde926f 0x20d248fc47b05fa)) (q (w 0xbf448f860718f2 0x166445882bc923f 0x8041d58a190d86 0x21142a88b1b1012) (w 0x211249dc1ab04e6 0x23f25c7c2730aa2 0x33c4b64c7b833e 0xe94517810698fb))) (q (q (w 0x31fe35482bc945f 0x21042a88c1b090d 0x9cc42281ab0a62 0x121e41e891f0f76) (w 0x16b42988be71081 0x2a125f3c273108a 0x2a5c5f34c1b924e 0x121c41a85fd108e)) (q (w 0x24f42e1448789a2 0x121e2438992927b 0x20d42cf85a11275 0x247c3dd848705f6) (w 0xb1455b82be890f 0x15e42b9894a9277 0x11841ec896c956f 0x123424c87d718fa)))))) (q (q (q (q (q (w 0x2f9e2d68b6492db 0x2114270847712d9 0x16bc2e04c7d84e6 0x14c44c94c818a92) (w 0xd941b3894a9907 0x2f5c5d0876a990b 0x1a2c1d1861d166e 0x202463a87670d96)) (q (w 0x1e2c41b883905ee 0x181c41a891f0f76 0x21142fd88470b5a 0x31e4243883f04e6) (w 0x121c41f8607106a 0x247e1008234890f 0x80428889f517b5 0x31e62a586e293eb))) (q (q (w 0x321e28485970b7d 0x24ba530ca610b8d 0x24be0e281b50702 0x301a644c4fd17b9) (w 0x32362438c8b88ee 0x121c647c4770b51 0x324e2a88c489923 0x1b0c4bf8ad71082)) (q (w 0x211424381ab0756 0x324417e87bb04e6 0x314a648cc8d106a 0x20d4139884515ae) (w 0x121c648883f191a 0x323655682bc98a7 0x29d434188b112fe 0xafa648c5510402)))) (q (q (q (w 0x187c30b876b0166 0x2ec3b54c958c8a 0x142264bc2c5057a 0xbdc6474c998b2e) (w 0x121c62988091937 0x130425c894a890f 0x314e47286f28973 0x238264ec5fd0b51)) (q (w 0xd8c62b4c9f8bfa 0x17044738a1098af 0x252a650c5ad0aa2 0xeac609835f035a) (w 0x15442884ca38746 0xaf452586a4994b 0x1b2c6514ca7854e 0x1d1c24784950b5e))) (q (q (w 0x32a62ca8a6114c6 0x170420c848f0dc5 0x16c42e14cab8b86 0xf442468460995b) (w 0x32c62fd8708995f 0x16c45438c530b85 0x1eec182893e98a7 0x1ca447285c09967)) (q (w 0x8842ba84fd0a32 0x32cc29888410aa2 0x207c13988450b5a 0x327c4234cb3890e) (w 0x327e3dd83051966 0x328c659c48f0b8d 0x1c9438f86cb0ec2 0x32d42838508996b))))) (q (q (q (q (w 0x88424185190ae2 0xc0c654843f09fa 0x1eec3af82011012 0x121c40f8c9f106a) (w 0x20dc3c58273108a 0x136c2e345079072 0x1ca436588e50756 0x20fc65485070e62)) (q (w 0x1d7c10088091962 0x20dc41c85311082 0x121c40f87bb0f16 0x327c41a8273108a) (w 0x32d6100875e8a0f 0x2cd265bc0c508c1 0x23d45eb86a50b2e 0x250440482a70402))) (q (q (w 0x1eec13988450a0e 0x141e5c78487103e 0x1d4446886c11421 0x178c2b78529042e) (w 0x25044048c610eea 0x9cc42285ad0f76 0x211c64f883506c6 0x2104243881f0a0e)) (q (w 0x30d61538c34966b 0x1eec61a89411011 0x141c4238487103e 0x2cd659a8c9f106a) (w 0x2c142ba855116b1 0x2cd4298884116b3 0x141c42385ad06c6 0x9cc4228c9f106a)))) (q (q (q (w 0x2c12283c487103e 0x286441f49fd93fa 0x8ec28d859518b6 0x18a446386770dce) (w 0x121c40f82210a0e 0x13f413988450aa2 0x1ac455982e2966b 0x207c1108507166a)) (q (w 0x316c2ca4ab3890e 0x1b9c41f823b0a36 0x6ac4bf86290cee 0x28a446a86ad0d62) (w 0x8842838ab30b32 0x21142a88487103e 0x252a559c4fd04e6 0x16bc2d880470816))) (q (q (w 0x2cd411d85090b2a 0x20e431488c70dce 0x884283878b106e 0x13f413988450aa2) (w 0x207c559836106be 0xf7c5404b35890e 0x185c02386d90476 0x88406d80e3130e)) (q (w 0xb842cc85c09503 0x2cd435887631502 0x80c0f98ab306be 0x20e42a884fd0ebe) (w 0x9cc422878b106e 0x121c40f82210a0e 0x2ace5fa82e09503 0x240a59ac661182d))))))))) (q (q (q (q (q (q (q (q (w 0x2ee40834c358692 0x2f7a5dcc62d0d16 0x17ec2d24a819502 0x300e2a88c0297bf) (w 0xb8a62dcb790bc5 0x25642704917922e 0x1be462549598bca 0x20fc54b89d70ee6)) (q (w 0x121c40f850701c6 0x9cc42285ad0bb2 0x88448b8b048ee7 0x1abc3b78b3c922f) (w 0x9cc42285ad1502 0x2cf450b82e2967b 0x21142d689171082 0x141c0718a8104e6))) (q (q (w 0x191248bc487103e 0x30641714a1797ea 0x207c28380e31502 0x11f45ef4b3d890e) (w 0x3064479883e9833 0x211c59e88d10d82 0x20f45408507122e 0x2cf64728c74922f)) (q (w 0x284440f4c4b8d5a 0x249c62d4c9f890e 0xb8c10b8c9f0d82 0x20f41f180e31896) (w 0x207c13988450b5a 0x141c3c689171502 0x229c41e478d890e 0x1bc42838487103e)))) (q (q (q (w 0x20fc0d583a90d82 0x141c3c688471832 0x1e3648b83dd1502 0x14d423083d7080d) (w 0x12543eb86e101a2 0x20e42468499091e 0x2fba48bc83b106e 0x9cc4228c4b8aa2)) (q (w 0x141c60c883f0356 0x1e341b188471502 0x2ee262dc487103e 0xf7445386fb08da) (w 0x11c0298991107a 0x245c00386450106 0x16ac1838c5b12da 0x306441f81ab08ee))) (q (q (w 0xd7c1b18361108e 0x1e2c41c8a810f1a 0x207c13988451076 0xe7c28380f5090e) (w 0x1ab44bf8c928f1b 0x211441e80e305c2 0xa9c110850704e6 0x3272139c487103e)) (q (w 0x1cec2c649178602 0x15d428c896d91ae 0x121c40f8221171e 0x202448b884709fa) (w 0x9ce3c6883504e6 0x9ca540c5370fad 0x67c540427388ee 0x2a060828107015e))))) (q (q (q (q (w 0x9cc42085fd15ad 0x2e525c7c78d106a 0x2a04022804717ea 0x11943b986fb0c5a) (w 0x11b45c78847152e 0x1e2c41b8839107e 0x20d415388090602 0x207c28380e30f1a)) (q (w 0x181c6194a81890e 0x20241808a81171f 0x20d4243881f054e 0x168a540c83d0f1a) (w 0x1bc42344bb98c0e 0x4141ee86591833 0x121c40f80e30d56 0x21045dc883f08da))) (q (q (w 0x141c3c6883504e6 0x8cc1704105907a 0x1bec35486b50582 0x187c36d83e108d2) (w 0x1e2c41c8105008e 0x20fc23680e31502 0x1dcc1b98371152e 0x2ee441e85fd108e)) (q (w 0x141c3c6883504e6 0xb82082c487103e 0x76c10c8c7d1182 0x11c07d8b950c2e) (w 0x2a043c588371072 0x11b4243881f01c6 0x1aca07dc83d0a0e 0x2f84083423388da)))) (q (q (q (w 0x2e5422181a909ca 0x8cc17082190c2e 0x41405d80b301f6 0x17f44238a970ee6) (w 0x2a043c588371072 0x11b4243881f01c6 0x1e3441a8bb9107e 0x232a07dc83d0a0e)) (q (w 0x2b5a082c21d0432 0x3ee139884101f6 0x3ec40483011325 0x197a07dc78d106a) (w 0x6a408385950dce 0x210429880fa8467 0x1c8450140fb84e6 0x16bc2a785c084e7))) (q (q (w 0x141e2b98590890f 0x153e046808b09c9 0x17022c8c0fb1085 0x6d404046599932) (w 0x166c286465f838a 0xafa3b9c2bd0d57 0x19f430f478b816a 0x48c0be811e8cfb)) (q (w 0x20de0d083aa8f1b 0x283241ec5451175 0x1b3c1ea48c18b06 0x232e20a86138c26) (w 0x1704249849b18f1 0x166415589ed0c32 0xb1415e80b5017a 0x2a062498cac941b)))))) (q (q (q (q (q (w 0x2ef254bca671341 0x12ec2704bb989fe 0x2cc1604bbd8922 0x7aa62dc201055a) (w 0x2a63cc2950532 0x1f7c2034c7d8056 0x29ee2d68a7a8fbf 0x2aaa64cc4991279)) (q (w 0x13542f04aab8e3e 0x1d6c493857513ca 0x170a26ac7630dce 0x283e1578a29141e) (w 0x3276062847908c1 0xfa629483e90a5d 0x21520c1c18301dd 0xcd41a0884306ba))) (q (q (w 0x27ec5f8872e9087 0x27ea397c4bf0aea 0x2fc62ba875b11ae 0x17c264fc8e51341) (w 0x2044a883c70302 0x10ec21c85ec995b 0x32ee1a482ce9973 0x15442d68bf10b7d)) (q (w 0x191426185e497e3 0x15445034cbd972a 0x33062fa85a6997f 0x223a661c6a91511) (w 0xd5c5044cc595be 0x1cac06b876f05da 0x331e2ba89fb0e5e 0x9ce2a88273197d)))) (q (q (q (w 0x2452664c33f1711 0x12fc6638575042e 0x200c2fa8804922b 0x2ccc1ae895e998f) (w 0xb4a665c33501f6 0x15445f24ccd8666 0x33462d980fa999f 0x1eca5acc5ad16b1)) (q (w 0x15d46114cd3834a 0x235c10b89fa9847 0x16341ab873b05d6 0x33562ba855116b2) (w 0x335e2a88bdb197d 0x2a66cc1830ef9 0xf41774cdb81a6 0x33442e04cdd8076))) (q (q (w 0x1c9e393858a99a3 0x281a66fc0d30e65 0x294e2aa820714a6 0x1672670c34b0ba1) (w 0xccc668459d8df2 0x33461c785ee8df3 0xbaa671c8d90a2d 0x118a0c4c2ef0312)) (q (w 0x1bd42344ce5897e 0x339e47285c48deb 0x1db2674c8e50b8d 0x26ec58c4c9f993e) (w 0x27ec51c8a0899d7 0x281a676c8d7124e 0x25d2677c2070aaa 0xcec2eb4cf1819e))))) (q (q (q (q (w 0x33d61bc82ea99e7 0x300625f84bb1801 0x852499c9330bcd 0x33c4bc42158306) (w 0x33e62a889f499ef 0x33a267dc87f080d 0x25744234ce98ab2 0xd645074cfd866a)) (q (w 0x11b46154a0f8b66 0x15942e84c2b81c6 0x34061ac89ea99ff 0x2fa681caf30ba5) (w 0x2ec4654d058022 0x230c62d850d0a16 0xb8435688b112fe 0x207410982a703b6))) (q (q (w 0x84e0f687af10ce 0x3ca465c2550649 0x241438d4d078f1a 0x342e34582349a13) (w 0x35c02080af023d 0xeac0208c109a1b 0x343e35a86729823 0x285e0238045142d)) (q (w 0x292688c1e9045d 0x19438140a580c6 0xf8a689c33702ca 0x21dc20343e3807e) (w 0x345e41d84069a2b 0x25aa68cc7f9080d 0x744560496b970e 0x78e15a81e29583)))) (q (q (q (w 0x2eea4c4ccdd1311 0x17f41504b878fba 0x184e1e586128543 0x26425ddc4311801) (w 0x10c457e4991930a 0x2af654d8abc95fb 0x38254fc431153d 0xd408240e18066)) (q (w 0x12e621884b8820b 0x2ada574c42d15d1 0xd0c4974ab78866 0x285e0188a16925f) (w 0x32b2600c4bf188d 0x2e144a64c479972 0x8ce2218232929b 0x15b262cc4bf18b1))) (q (q (w 0x14aa2b4c5690806 0x2eea295c03d007e 0x11c119456d879a 0x2eee29f83268467) (w 0x1c925bcc21716f1 0x27dc5144cad8d6a 0x34761ab85f09a37 0x347e25284711585)) (q (w 0xbb20d8c6750361 0x7c430c467585f2 0x11cc6034d2183fe 0x30c6664d238c0e) (w 0x1574247894a9a4b 0x16b46408a030b86 0x157424a85c69a4f 0x23cc60d86c09a53))))))) (q (q (q (q (q (q (w 0x34ae106872c9837 0x9da696c53f063d 0x11c0834d2f849a 0xa242f04d318352) (w 0x7f44c14d338bca 0xd5c5424d358abe 0x32ae3b58caa9a6f 0xc7a69cc575163d)) (q (w 0x19ec1124d3b86fe 0x34fe05e876a9a7b 0x12d26a0c4ad1649 0x27b415f4d438806) (w 0xb726a2c8b111ca 0x4c30b4d4786d6 0x20526a4c4330c8a 0x20aa5efc81d17be))) (q (q (w 0x21426a5c8330bf6 0x174a6a6c8590bf6 0x17d4212c5d1084a 0x35464b988f49a9f) (w 0x6743504d538746 0xd5c5514d558172 0x35665db8d269aaf 0x28a26adc97f1949)) (q (w 0x14446aec2a7195a 0x357e40d8831112a 0x16fc3b0871f0a21 0x20aa6b0cd5f0b5a) (w 0x82c61a4b15962a 0x79456380809ac7 0x243ac8b290716 0x27723acc251066e)))) (q (q (q (w 0x25fc65f49dd866e 0x306a563c3a90d86 0x9cc4444d65897e 0x150a6b3c8871106) (w 0xe7463c829d04ea 0xdf419281850e9a 0x19c031840706f6 0x35a61288009066e)) (q (w 0xc926b5c2a714bd 0x275a6b6c251066e 0x1d7c44a4d6f8b5a 0x24a46494d719062) (w 0x214c2d68b051ae7 0x35d6405885710b2 0xb9456489cd060d 0x116c22b81649aef))) (q (q (w 0x14c41f183f51af3 0x26c0518d771326 0x7ac4c5829f0102 0x358c004827718f2) (w 0xc7c6b48325030a 0x35de19b847704a2 0xff41fa853107c5 0x26c0518d791af7)) (q (w 0x11dc4c5828f0102 0xf9c29483e28137 0x1654630874687cf 0xdec1be8d751afb) (w 0x35d621e854506ae 0x35fe40b88c31059 0x12340b280af13ca 0x1aa447286e70b7e))))) (q (q (q (q (w 0x275c3ba876d0ee2 0xa9c5fd4d818b5a 0x222c41584fd01c6 0x36066c087c7102a) (w 0x32fc15384fd1a11 0x360441488131106 0x38c1094d098b5a 0x1f3c44b822109fa)) (q (w 0x24ca109c8331112 0x2254499c4bf0aea 0x84c684888f110e 0x35746494d0983da) (w 0x35f46aec80b1042 0x2184654882c9b03 0x222c42987a310e2 0x34241bf8d711b02))) (q (q (w 0x7b41ab8ac9139a 0x216449988529b03 0xde46b38d7d10a2 0x35d40528d810eae) (w 0x101c29e83e70a5e 0x27746bd843d083e 0x7b400383571ac6 0x9ec2a28d7703ca)) (q (w 0x2419281850136 0x94418f8d691af2 0x214a052c33708ee 0x35cc6b749339aba) (w 0x2144405885910a6 0x2cd659a823c9ae7 0x24a46244d7d9ae6 0x24a640d88951412)))) (q (q (q (w 0x35f46c0c88f113a 0x2746ba4d7d86ae 0x35d625284f4813b 0x223a6becd7d1acd) (w 0x32fc6bf49299252 0x1dd43b686a912fe 0x35bc582888a9aff 0x360e49485ad1afe)) (q (w 0x220c2d68d7f1609 0x2bc1098d83110e 0x35fe0f68165193a 0x20a4441822117e1) (w 0x13142f24d85910e 0x1d6c36789271416 0x16b400e85bf07aa 0x102c6c289291b06))) (q (q (w 0x14d42168d610796 0x1442038d090426 0x35fc1bd848d095e 0x15141ab8d7d06f2) (w 0x2742678d750082 0x26c13d8d79014a 0x6146b48d7703da 0x94419b831f064a)) (q (w 0x240038d6313ba 0x2cd4499409d88ee 0x2741bf838f1ae2 0x7b41ab8d6313ba) (w 0x26c13d85451aee 0x35a40048325030a 0x1041288337063e 0x1bfc294409d814a)))))) (q (q (q (q (q (w 0xc1a052c53115ae 0x24a61be838f037e 0x70c457838b060d 0x24ce1da89290c1a) (w 0x84c4fa8b591791 0x18340e187591abe 0x1c2a281ed06ae 0x54c0a7846107a2)) (q (w 0x2744998993076a 0x61404d827b014a 0x35a46bb81e5064a 0x94419b8477063e) (w 0x1e0048d6313ba 0x35741d18d5b0d85 0x27d440b42139abe 0xe3c6af82130eb3))) (q (q (w 0xd5c4ee83b5000e 0xf446b1854503da 0x2740a9814f08c2 0x61404d827b014a) (w 0x35dc0f28d690012 0x94423b8325063e 0x2b1c6b94007866e 0x359c2798d810eb2)) (q (w 0xec449483eb099e 0xf4400385a90b4a 0x6440a9814f08c2 0x9ec2a280a5013a) (w 0x35dc0f681e50136 0xc941ab8d69030a 0xcdc4ee8477063e 0x1e6b182510012)))) (q (q (q (w 0x224c44c85ad13f9 0x1d7c417409b9136 0xd5c04d838f1126 0x27619b89470137) (w 0x1c0a7c5511131 0xcdc4a38007013a 0x2766b1800713e2 0x1294561845502c9)) (q (w 0x20405186110c16 0xa3c14f8d6d030a 0x35a44ee80071316 0x27419b800904a2) (w 0x15140f6809a813b 0x1c04e827b04ee 0x35a44ee833704a2 0x2762ba8cce8137))) (q (q (w 0x26e19b809b1551 0x28e19b8d691551 0x2152109c3371551 0xed640c882f1aa6) (w 0x182e48f89550ea1 0x8a413b829f0769 0xcdc004825103ca 0x26c05180071ac6)) (q (w 0x226204dc21306ae 0x1b0a1dac9dd000e 0x53c38ec3a30e3a 0x2414f83b510aa) (w 0x84c1ab89dd000e 0x94404d81eb03da 0x2bc2468164853f 0x22c447288c30b7e))))) (q (q (q (q (w 0x1f2c07184c8876b 0x59437480c5092a 0x21d4431848d090a 0x29c082448582ea) (w 0x1c7c4618a25003a 0x16fc3b387610d52 0x1924311870b090a 0x17942f181750ae6)) (q (w 0x1ab43b687510ea6 0x16b41538af1076a 0x226c4178083038a 0x215469d837906f6) (w 0x21d43d388190e3a 0x9ec2a2835710c6 0x84c04d81eb03da 0x28c6b1829f000e))) (q (q (w 0x226419b800904a2 0x2cda003c00713ba 0x135c1d4409b96d6 0x14ba051c6c50e7e) (w 0x34e4624421387ca 0xed617d8cf4853f 0x1d842cd871f0a15 0x13264858102890b)) (q (w 0x8a44ce810b05d5 0x135e2d689308217 0x192623e853107f9 0x22dc46387611441) (w 0x80440b470b8d4a 0x242e2a8875e8eb3 0x2162494c817100e 0x13742ca49318aea)))) (q (q (q (w 0x34e450349338752 0x205c139881c92ab 0x224c2ba889a93bb 0x11842d082d293eb) (w 0x239c4d045a181a2 0x2c7c6774ac78746 0x17ec2664b1f8aaa 0x33bc10389f2966b)) (q (w 0x271a684c2a716d7 0x27cc62449c78c02 0x23244624d398402 0x356e1008c491a77) (w 0x1f0a65cccb910fd 0x149a6aec86b01c6 0xb826afc43b086e 0xb426b0c2b301b6))) (q (q (w 0x239c5014d678602 0x99a6b6ca111ad3 0x6946324d7183f2 0x35ce4f9850a98cb) (w 0x17ca6bbc19d11a5 0xd8c16e4d7986ae 0x2afc43f4d7d854e 0x10ec2d985ad1a2e)) (q (w 0x345e20284390802 0x2c5a6bfcd231099 0x14a3ccc79911ba 0x11dc1f9898507b2) (w 0x14e21b8075086a 0x241246ec2010471 0xbc24c2c5b90552 0xcec09c4d81845e)))))))) (q (q (q (q (q (q (q (w 0x360e03e831f064e 0x1afa6c2c1cf1535 0x332235fc20b041a 0xcbc2e84cc981a2) (w 0x351e1578d469b0f 0x188a6c4c22105c5 0x3444804d8b835a 0x10e421d8d789203)) (q (w 0x363619a82d29af3 0xb4a6c7c3591255 0x7e41624d9185ea 0x365617a82d49b27) (w 0x209a6cbc8e30f85 0x12046c24d999a46 0x366e1b18d529b0b 0x154c3744d9d9972))) (q (q (w 0x4428584bb0c42 0x166c4fb82ab055a 0x29d45b082bd058a 0x216c3ca842b0402) (w 0x25fc45886c1124e 0x1b9c36286610d86 0x34f26cfc3a30d8e 0x287400886170af2)) (q (w 0x247c1558d3d855a 0x198415e82c514ea 0xe8c36186c51162 0x3686100885b0f2a) (w 0x35546cb4da39b3a 0xd742c889d50fbe 0x1014200887b1b46 0x368e1008d9d104e)))) (q (q (q (w 0x543b5808d166d 0x32445eb8a631b42 0x368c2d68cf90aa2 0x367442d87950856) (w 0x36866078592811b 0x365a6d1c09d0119 0x156c6b84d97808e 0x17442a28c489b4b)) (q (w 0x355431d4da78672 0x1fe40fc82651b4a 0x29d46cb80451b4e 0x1cf434e868b12fe) (w 0xd943ca842b0e8e 0xbf43e1823f06ce 0x21ec6c18d1105d6 0x1fc04685131b46))) (q (q (w 0x209c1ab835d0b22 0x7e46aa42659b3a 0xcec3fc87df1b2f 0x16342a285d10672) (w 0xbac17e87c304ca 0x368c43d8d831a22 0x10041ab835d0b22 0x3674413807f080a)) (q (w 0x99604685750a26 0x2874576caed0745 0x1b0c4bf8da69b07 0x21ec58583a30b22) (w 0x15d46c187f909ae 0x23665c808d04ca 0x35fa132c2a71b31 0x11cc54d44d7811a))))) (q (q (q (q (w 0x35fe05c88c29537 0x11f427c81c90fbe 0x209c52f86ad1162 0x36143e1826509ae) (w 0x101421a84390802 0x996435808d109a 0x1dbc56b8a0910e5 0x135e1538a5f0d5e)) (q (w 0x209c0468c8b1099 0x9944378cb909ae 0x295c426426590d6 0x99613287c3011a) (w 0x2fea26bc1e90459 0x305227cc0e309fa 0x13e4439852f09ae 0xa9c1b5859110d6))) (q (q (w 0x1f421d8c07104e 0x234426843700fe 0x11dc13283571972 0x99452b87c284cb) (w 0x317a046c08d109a 0x7945944265869a 0x75415183c889f3 0xca450a8a510d7e)) (q (w 0x32e44358bcb0b22 0x1fc03e807510de 0x209c04688110602 0x30cc52b87c31916) (w 0x1afe04688110602 0x10d421c84a509e5 0x1bc46264a1588fa 0x16a262fc8f30d82)))) (q (q (q (w 0x317c3e18d838606 0x209c65c84bf06c6 0x1afc426808d1022 0x11dc50a886f10d6) (w 0x234408847712c2 0x36162988b20942b 0x36660468c9b1021 0x1d438481d31535)) (q (w 0x2854046881100fa 0x23dc3e140758d7e 0x21bc43584bf18be 0xd8c046881100ea) (w 0x21346cc88271972 0x15645f240758d7e 0x335a35fc575011b 0x1fe419e8d6703da))) (q (q (w 0x180c43d85ad0d7e 0x285603a85fd10fe 0x21cc54dc5311abd 0x2d1250aca1518bf) (w 0x10ec1088cd703ca 0x2d1601481ed086e 0x12641e885a10fbd 0x23942e38659091a)) (q (w 0xe8c43786c312fe 0x35b443f8d790bf6 0x209c2a884050802 0x213403a87990b43) (w 0x8b42974659942a 0x10ec6af859f1352 0x196443d843700fe 0x1dbc051422d80ea)))))) (q (q (q (q (q (w 0x8842ba89fb0e56 0x209c1b1822d10e6 0x18044378a15109a 0x196443d85f510fe) (w 0x175a051c79900ea 0xbac1cd832502aa 0xa410881e703ca 0x1f417b8b1705a6)) (q (w 0x1014200856b00fe 0x209c5f98c5e80fb 0x1fe450a855500fa 0x1f603a85f50146) (w 0x2c5c68b8b4505a5 0x1f443d85a105ee 0x285442680750146 0x209c5fb87f880fb))) (q (q (w 0x10e421d8abf0662 0x209c0578bce8147 0x15dc50783a700c2 0x1f7c2c68499034a) (w 0xd24365866f0dce 0x1d9c3b18443087e 0x298c3fc81ed0406 0x16cc5ee8cd70b82)) (q (w 0x17ec43780a31076 0x13f42a8809d10fe 0x1e5421584050802 0x1f450a884d00ea) (w 0x2c62051ca9b10e6 0x20ec0d2835d12be 0xcd43ef886f10fe 0x21ec1a686010bea)))) (q (q (q (w 0x1f454d88730146 0x10142008a15109a 0x18d4024407d80ea 0xd5c51d87c28147) (w 0x367c6aa8827042e 0x198410088f5123e 0xeac36186c51162 0x21bc426887f034a)) (q (w 0x1d430086030bea 0x10143ef807d1022 0x121415e422d8802 0x8042a8870b141a) (w 0x21ec42d87950856 0x100420287df045a 0x21aa116c07d1022 0x29a4161440197b2))) (q (q (w 0x9cc2988872880b 0x1f440885ab0402 0x14c4688443785fa 0x164419d831f05d6) (w 0x21346cf835706ba 0x180430185ab10de 0x1d403f843710f6 0xbf4116807d1022)) (q (w 0x10de1548bd680ff 0x2afc43d883b1a2e 0x10ec03f887f0bea 0x1f440880750872) (w 0x1544635887a80ff 0x11ec03f44858a8a 0x30f4473899880ff 0x21ec426883b0b43))))) (q (q (q (q (w 0x10ec2fa85fd157e 0x121232cc0750872 0x155443d87f90962 0x1382242c22d0aa2) (w 0x180c42681ab18d2 0x21fc25f846d00ea 0x1e6603f87c30cb2 0x21cc345853116b5)) (q (w 0x345c2df89350ece 0x10ec100879910f6 0x12fc242807d1022 0x1fc3e1865910fe) (w 0x6442398d748cb3 0x181c43d884d17de 0x121432c886f0c02 0x8b403a84350872))) (q (q (w 0x196659e86c2890b 0x10e427a81910756 0x17ec43f848d086a 0x180443d8607109a) (w 0x21bc239807510de 0x24544394435890a 0x1d4029859f0a62 0x1fc3e1843508da)) (q (w 0x348464b405390d6 0x1b0c05986e31162 0x286461e8b430a92 0x345c24784950356) (w 0x2afc43d884d1076 0x14c43f85f50bfa 0x1fc3e18485086a 0x10ac21c843b10d6)))) (q (q (q (w 0x204403a885b0f2a 0x16b45eb405380fa 0x17ec43d887f00ff 0x209c15380750c02) (w 0x10ae03e881100a6 0x18346bc862f1531 0x1f44088075073e 0x16f42158053104e)) (q (w 0x21bc4938400886b 0x21fc2ba85ad0856 0x1d421a884d0bfa 0x10424181208803) (w 0x8b418281c10476 0x14c41380d71aba 0x2ba42c9422d909a 0x140c3b78b650976))) (q (q (w 0x8b41708bfb0d5e 0x216c3ca837106e6 0x884215886f054e 0x17f443f85750b5a) (w 0x1f44088053104e 0x1a0421a884d00ea 0x2a62116c4010e76 0x21fc2d6822d184e)) (q (w 0x1d421a884d0bfa 0x14c413807d1022 0x366c43f422d98be 0x21ec30185f5109a) (w 0x20440298827045a 0x251a029c07500fa 0x30c6c84075869a 0x8b633e822480fb))))))) (q (q (q (q (q (q (w 0x4e2200cd3f0589 0x1aa447a442b827a 0x10e61108aba886b 0x2b221dc2ff14a9) (w 0x171a056c62301b2 0x1652242c5570936 0x16cc4cf44418882 0x14e02988768c5f)) (q (w 0x142233ecae909c9 0xcbc18f479589fa 0x1f0e31086dc8f33 0x175a03ec34d00f9) (w 0x18042d447f98672 0x361a413c4811023 0x36841d4483b8c06 0x1ace25f86b2909b))) (q (q (w 0xe9242dc9470fcd 0x12b43ef486b86ba 0x12bc5ce486f8962 0x21de43788738fd2) (w 0x1036270840d09c9 0x13963f384b11131 0x21ee41884b10fa9 0x143243fca390745)) (q (w 0x1a8c15e49159482 0x283e00280d48d47 0x2cda50ac4ad1a29 0xf442304a398106) (w 0x14c2034a3b8a1e 0x14c55084069483 0x33c1ed8460880f 0x17442b28cfa87b7)))) (q (q (q (w 0x14c4574a9b884a 0x2060298080915f 0x1d321bdc05306f5 0x14c47c474d80a6) (w 0x6ee02981ba91f3 0x25424c4c0531311 0x14c1be495180a6 0x2a3e0298a8e86fb)) (q (w 0xe024c5c0531315 0x14c1df438180a6 0x26560298994877f 0xa82509c0531425) (w 0x14c5a742a180a6 0x197e029865e9633 0x1a497c053125d 0x14c476400780a6))) (q (q (w 0x14e02989da91db 0x29024edc34f128d 0x12b45a44b3d895a 0x277e4ef8d38968b) (w 0x2d3e2fa85fb111d 0x29265a78a491139 0x2d3e30385fd1121 0x3532613c0af195d)) (q (w 0x24bc58c4c5f969e 0x2c66606822e925f 0x3452634c8af1579 0x32e62b38caf8aca) (w 0x33c2304d179002 0xf642304d3f87b2 0x35761148b289a9b 0x3452385c70b0579))))) (q (q (q (q (w 0x12bc1ed4d5f884a 0x2a9468a897907b7 0xf640054aa5800e 0x361e2fc89bc9af3) (w 0x29026ccc5671481 0x11c44df4d9d8afe 0x12b467d4d9f8942 0x368665c85d699f7)) (q (w 0x175a6d1c5651481 0xe3c1784da580a6 0x36a62bf852e9b4f 0x175a5a6cb4d07a9) (w 0x2904259c5670966 0x1cc2274dab9546 0x2f8e5f185c09b5b 0x2026d7c1bf0245))) (q (q (w 0x1446d74db180a2 0x12e02581229b5f 0x34526d9c07303ad 0x12c465b4db58942) (w 0x36de6d187fc996f 0x2fa6dcc3390ba1 0x6fc04040a98152 0x36f61af83a29b77)) (q (w 0x4825edc55117b5 0x6e40404dbf80a2 0x8a417541b98396 0x299c2e04dc192f2) (w 0x156c02e826e9b87 0x8b601a822c8ab7 0x1fa2635c4b118d5 0x2cc26e2c8030686)))) (q (q (q (w 0xbdc53b4dc7895e 0x4d65d481349b93 0x2ea6105820d0e05 0x45e08b81bf1311) (w 0x372e115838b05e1 0x372e6e589e90101 0x373646289731719 0x318c5994dcf83f2)) (q (w 0x251a6e9c35d1ba3 0x16b464c4dd58c1e 0x24ac4868b329baf 0x22dc3b089a09bb3) (w 0x6b430f876b057a 0x2edc1d183ab06ce 0x121c6554ddb83f2 0x239463981649957))) (q (q (w 0x35bc1d2876d0322 0x3043a04c738b5a 0x377e06389789bbb 0x16444afc95f1665) (w 0x174a6f0c843066a 0x100415e4de38c1e 0xf34672885c8803 0x2c0a6f3c6f11bcb)) (q (w 0x34842004b03885e 0x6540d0861e8803 0x43e08781168343 0x2fa08bc17308c9) (w 0x12fc44340bf814e 0x5ce2f185e70b5a 0x16b425f81a51931 0x37a610687429933)))))) (q (q (q (q (q (w 0xbc418f8293045d 0xbc40f4831e9bd7 0x36c601c8db09bdb 0x37be258833b1bc5) (w 0x37c6258834f1bc5 0x11a26f9c1a50755 0x37aa6fac033006e 0x22c0d84deb9bda)) (q (w 0x37b62a7823c8117 0xbac688c2931a21 0x27dc47d4df7863e 0x1b0436189271162) (w 0x176c28c4df98746 0x6cc6dd45db8b2e 0x36ee06382d48367 0x36ce0bf8db30735))) (q (q (w 0x34126fdccef1009 0xb1415582ad0062 0x34160fc88fb047a 0x184a6fec8e514f5) (w 0x38061558dff882a 0xaf428680b5017a 0x27c427e8c49058a 0x22c44bf88190f4e)) (q (w 0x1f9c0d283ab0d86 0x381617a8e039bde 0x11841e884fd135d 0x25fc4728735091a) (w 0x206425f8be70eda 0x27225f3c2f5135f 0x249c5b24e07802e 0x2f9c44c4e098eb6)))) (q (q (q (w 0x2f9e23c88851c0a 0xc941c681551bc5 0x200412883391552 0x55640c80af1672) (w 0x55444c894514f5 0x3243f38979034a 0x251617a8be7018a 0x22125f3cdd31109)) (q (w 0x381636089271666 0x25145f3cbe70b21 0x2644c4494590aa 0x380a4c4c11f023a) (w 0x2212701c9451b1a 0x13f433249af935e 0x273c2d68e089c17 0xcc43f388010932))) (q (q (w 0x22644d782d31a4a 0x11e444284bf1c06 0x351449c4945928a 0x55444c89398932) (w 0x20643f38979034a 0x2bc06580c50192 0x6943f34155928a 0x2f9a4a2c07d1bc2)) (q (w 0x22844a5415582aa 0x55442a49af881a 0x2edc0d083aa82ab 0x1004156878a97cf) (w 0x22323c5cbe70803 0x21c43c5415582aa 0x1aa436587a310c2 0x380e198880297cf))))) (q (q (q (q (w 0x38264048b331025 0x22c44728cab0579 0x7e42d68ddb0d86 0x1a7470382c49957) (w 0x2682000c0010d52 0x191434780010ece 0x60fc83ab035a 0x1b1445886611a09)) (q (w 0xd9465580010d86 0x218c43a8df906ce 0x2a8c68a41ad8f4e 0x24346394cab866e) (w 0x19455283571ade 0x2004003833712f2 0x226444284bf035a 0x11e407a83131bde))) (q (q (w 0x2a20d6c0c5027a 0x23bc18d81f103fe 0x1dd435486bb057a 0xd741548885163a) (w 0x4f40d685910b72 0x20643d3886301ea 0xaac02c89c88153 0x37e447d8365166e)) (q (w 0x1a44458869703f2 0x27dc4f882bc835b 0x357a4e4c4bf1032 0x27241ab8aa30c1e) (w 0x10040d688010672 0xc4c3d3886310ea 0x1b0c45886c1124e 0x12fc40c81a50756)))) (q (q (q (w 0x1aa43c54c73910a 0x29ec3b3878b8d96 0x1644702886a9a0b 0x694682889918e6) (w 0x21d440c80a90fce 0x1b0a054c7a710c6 0x97c50d4c7399d2 0x25e401584611a86)) (q (w 0xbb4175822b0452 0x126463983a706ae 0xcc43f38801034a 0x251444c82d51a4a) (w 0x221417a80cb05a6 0xd2453d87e69a4b 0x1db447289a11002 0x34942c8835d163a))) (q (q (w 0x32c16989451132 0x224c05482f5110a 0x223442a815508f2 0x28745ab83a28153) (w 0x55619c8df706ae 0x8042ba8b1f0ff6 0x2024a2c2fd1106 0x27a46d78df70716)) (q (w 0x287666e80c50676 0x27ea5abcc631411 0xbac10b823514fe 0x15d41008b5706ae) (w 0x75c51c89f696af 0x48c3c68401057a 0x1b0c05780411162 0xeac35086850eea)))))))))) (q (q (q (w 0x1d643f281a517ce 0x2d5c3d1886110e2 0xaf23c6c4bf05fa 0x1b0c49388b113ee) (w 0x1e3251cc3a50d82 0x1e3617e8945143a 0xd746e88b0b1105 0x33b23c6c78d01f6)) (q (w 0xce43f649458aea 0xd5c2aa8df716af 0x1b0439d83a70b1a 0x28743e981a5128a) (w 0xbf440b85751026 0x2f9e49587d2943b 0x15142aa87ed18d6 0xd743ba89350d96))) (q (q (w 0x287407d8e090b72 0x1e3440b8813097e 0xbf4298893e8f1b 0x2a423c878d0152) (w 0x24d61008dcc8f1b 0x2a4471878d0c19 0x2d243a785428f1b 0x27842eb8589095a)) (w 0x33bc2a287f30672 0x8044a2871b140e 0x58990a6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,29231449014095466990750206830399574918446901673989),(1,2150098839976533167854894152990724),(3,102815948365981),(9,19864535045),(36,1188963496839159812),(37,65288783381669163501232261),(41,16980484269),(48,25942680003083386629978382538154258800297690316804),(54,14942214005766452543494),(58,140754468380829),(62,1139511323186667673),(63,69827377406002),(64,95668115996806),(69,1947304454500553425822304320954374),(70,69827377872941),(72,15680092768216635506696),(77,172880391634971897449285331096375063085062),(78,8523849831),(81,1787942247279435780),(82,1121526614846857382),(84,76775940139501394460876927),(86,562214428516826602457862158569668912218118),(95,163418362088262687799254237188),(112,1764762774112797123438590556241924),(119,10604445847),(120,12215058583),(121,12215107735),(125,16711630906),(128,16020111928430140967780360),(130,193138595433860469253046665220),(132,10330573015638689914885),(133,8523251546599267180693),(135,977381735259152537),(139,12617996333166656741407),(154,3501383072076922303766703468608220092350824471),(167,16913465453),(170,344403974422134754488339869229649783857188),(185,14094447449246565933118),(188,130869688240410236721250326),(193,10403119255),(196,101167352037535),(208,119686534126683053747314694),(214,567656787386015486360217199431424816685062),(215,1582186419313723367543556622385158),(216,1947304454500553425822304321011718),(217,783714856385847430),(220,869290396399902854),(221,1013405584475758726),(241,124825391170226766032961571),(253,162730741014533),(260,1387137825643855877),(263,12081004709),(265,1071984819922575526),(266,7121289991998451941527),(273,1612345298024587311),(274,10847144912193109418018),(278,252563344060155608334577418256),(279,126455515504802),(280,126456052433063),(281,3984933617465307611153),(297,1058441031329284259),(306,1139511872942481561),(313,69827377815588),(335,69826236964917),(336,77078208348275562740187270),(349,26598323611591230288461832),(442,2555776748051376657561661292544006),(443,2555776747748960717202868393869318),(445,869299743993495686),(446,1148522920890466438),(448,869299743725060230),(474,1121502422638190758),(479,58337570702943275355152518),(490,178125984538628),(493,118761014403205),(495,21878194247),(496,21878325319),(497,1884359),(499,130855911088294),(500,130857387630758),(511,14942340130748496445506),(512,14648101939498054819846),(514,93091900282784214688235540),(515,1153061708245860542),(518,12986944728738331992096),(528,140754468577477),(530,140754468577468),(532,129757473251468),(533,10604470301),(538,29058588725),(539,68727664500789),(540,196821105041463),(541,106115490029721),(544,202317387898897),(546,1513262256791060496),(551,123159329734800),(578,208915598516253),(579,208915598762029),(581,15643388465343460237338),(590,262472305979671133941301526556),(601,1139523418284466333),(604,2150175607069896720337866078683142),(612,11400484171913575448596),(614,15034212510),(615,17047478430),(618,115154870340786686196981849),(619,100067236470951),(626,136354273919004),(632,9482567811772752035991),(636,828762947824410776),(642,1612345296145399843),(643,1657394489109340240),(658,77077544396103195135762582),(661,130857454854279),(667,869295895300251796),(678,23891632173),(679,12986944728738331500553),(685,1351122222429011997),(692,16913375404),(694,4685950429615417294919),(702,13503584176538450182190),(706,131407344877742),(707,139654017663150),(708,2832539044187912693205485654949750932830158901),(712,1523770),(718,188574432247858),(720,4612122918173140279321),(721,140754200363233),(749,13208440781555593109542),(773,34088551882790),(777,2804215866271046090756),(778,237708971168674583382570696710),(779,14499438098204019703812),(780,14647012050793696116740),(781,25942680000359466078481550488527759928556655788036),(782,175926222725137),(783,14610172612439680614406),(784,15089733908562725355524),(785,15089787958356128956422),(786,20737171488),(787,1391681011582730276),(788,3481897),(789,18857902088),(790,3547417),(791,208915598368813),(794,3252489),(795,3318025),(796,3350793),(797,1582216129874555527191914881269764),(798,30240126844948),(800,3350797),(801,14351918195407746891782),(802,14462598659850004201478),(803,1932097568133750796),(804,9187519003930297663624),(805,15827531609519291531283),(806,7261375016049396599701193009266694),(807,126940679326662691903455254),(808,15827855906080555753498),(809,15938536370522813063194),(810,15237560095721850101786),(811,32039854985043497856811012),(812,21542985853),(814,3449113),(815,869290396399935622),(816,3449129),(817,25502392442),(818,195721459154989),(820,3416349),(822,3514653),(823,3547421),(824,209465153175602),(825,237502699683890),(826,869299193969320086),(827,3481959),(828,3186983),(830,479135186863251998177422970871038399987718),(834,35736544083976),(835,238718270591762452),(836,1139547610493231285),(837,3547433),(838,3186987),(839,3219755),(842,3350827),(843,3416365),(845,3481901),(846,3547437),(848,292763115253399572),(849,4686035995256739479588),(852,3547445),(853,195717633564708),(855,3449143),(857,11474446824332237398038),(858,3547447),(859,3383611),(861,3547451),(862,732889520465330721990134472710),(863,69827377815597),(869,3547457),(870,3187055),(872,3219781),(873,3252549),(874,3318085),(877,3252551),(879,262472608100405034159400132612),(880,14499618272979467206722),(881,14610298737421724516418),(882,9335174027361385980077),(883,3481969),(884,15053020595190753755202),(888,3383639),(890,13023824702788266934294),(892,114857140193218324866244716),(895,141303285129407),(896,13355991172),(897,139648849444990),(898,89070911914012),(900,1153058408905482393),(901,563009330606391332),(902,126454709911654),(906,3514721),(907,10872717398),(910,563009331411796004),(911,3449189),(912,3121509),(915,4058770141607283523654),(917,3449191),(918,100066430844982),(919,38387195238941208669896726),(921,89070643478552),(922,208915733127260),(928,138549337817212),(929,123156175028320),(930,4058720597062908911633),(932,563017030208028722),(933,229256362475570),(934,6899906537417474179206),(935,7527136376017900625984),(936,1396149973036736550),(937,1396149973036736534),(938,119697676230353639839383581),(939,1148521271623344298),(940,126455917625381),(942,25569009726),(943,59380540563492),(948,3137845),(949,14647012061241271173124),(953,1603450796698411044),(958,1148520721598988442),(965,1072094460293901431350719913990),(966,5152286694500315798610988805922881),(968,105563988983872),(970,195720318345284),(972,1139516821349032106),(976,2548021),(993,12064467880474358890500),(1007,128656551936028),(1020,1139540462862295213),(1032,1139547610023657656),(1043,1139547610023395481),(1051,175926222757905),(1053,1139547610761666747),(1054,140754468741229),(1057,9335169497920617570367),(1062,495439943838449696),(1069,1153060609472299036),(1077,1441221704109482016),(1079,139103926198300),(1081,1135035763789889564),(1083,128657692524572),(1085,995395581528948764),(1087,1441253048109768743),(1103,175926223003703),(1104,106389051204313617468227613),(1105,12986944725439058542621),(1106,12618009843965538787359),(1107,12618009843414642122777),(1108,1396170314471628838),(1109,13209264933140576059447),(1110,94019318235268),(1111,1013405584475791494),(1112,3416373),(1113,1860020734655873046),(1114,208915598770235),(1115,3449141),(1116,1153060608667033781),(1117,140754468831457),(1118,2150158270771006118228631549427716),(1119,77076068507949713904205980),(1120,1153061707843117231),(1121,169328482099220),(1122,169328750534692),(1123,3481957),(1124,2924853),(1125,1058449279075852442),(1126,25942680003081725013854013281011702741382419578886),(1127,1139547610493231288),(1128,3383607),(1129,3210026235240525332505),(1130,3800322047248498573344),(1131,3383655),(1132,2941285),(1133,495455339551318061),(1134,162731277991944),(1135,828761848849571974),(1136,140754199969945),(1137,140754199961753),(1138,3416445),(1139,3121473),(1140,2924865),(1141,209461327675424),(1142,15705317597),(1143,169328750534676),(1144,3121461),(1145,1441205211435089945),(1146,20669980725),(1147,140754199945369),(1148,1013416030708703366),(1149,169328347856941),(1150,106390084249006641569333277),(1151,108210298332287598609088534),(1152,102816485245085),(1153,103366241058973),(1154,227057339220018),(1155,169328750534701),(1156,101167217803417),(1157,68726389399588),(1158,3137857),(1159,24696963117),(1160,3449175),(1161,3137879),(1162,163284053950500),(1163,1148554808674230453),(1164,139104060145821),(1165,175926222757913),(1166,106390158035981836896362528),(1167,19864657958),(1168,1860038329056813078),(1169,15237582615368985927702),(1170,3137895),(1171,3383679),(1172,8486322028003010707492),(1173,1441205211435089949),(1174,1139516820946329753),(1175,5192913411011999348847916925296774),(1176,1144019865918300224),(1177,111232981807195150229184574),(1178,69823350923317),(1179,309521886043776935682948923472),(1180,37782510824070576347521044),(1181,14648101939498054746118),(1182,37783433305411993916342304),(1183,136904768422041),(1184,136904768397465),(1185,11843246596168608317472),(1187,140754468438173),(1188,29058670624),(1189,2150158270771006118235229424582662),(1190,911156513711635655143947747334),(1191,14093884496543291498551),(1192,1148524020670529670),(1193,14966554779),(1194,69826236964900),(1195,1337599329254555670),(1196,314473645795076575262272897056),(1197,314473646274705433077383626832),(1198,463906499706937376),(1199,38386973832963681820303392),(1200,1153058408301519029),(1201,1157524068602740788),(1202,1013416031379726471),(1203,990910678432129177),(1204,1153060607593291957),(1205,1157564200911634496),(1206,24092983404),(1207,562987339836850188),(1208,94568872706092),(1209,2629941),(1210,98966919217204),(1211,2531629),(1212,16644325508),(1213,2629933),(1214,66497856833785376866992273),(1215,3416421),(1216,3023205),(1217,4612235516958575198220),(1218,1860056471669530677),(1219,1582191373794443236556237485244420),(1220,7969822202789545296020),(1221,105015240040582),(1222,1139547609419489464),(1223,1387138925356941332),(1224,8560298175278307475592),(1225,16712007864),(1226,869292046472691846),(1227,91820294979716),(1228,208915598639163),(1229,176478864572452),(1230,1040435979809480854),(1231,208915598884909),(1232,208915733127213),(1233,1441187618846335008),(1234,2576170576490284032236265043787782),(1235,5192853998051396058752934149816464),(1236,1139511872942612643),(1237,846776247359135892),(1238,1139510223138218132),(1239,263407354616386067684144206338408100441627688632975366),(1240,196266382622740),(1241,1139515171880018074),(1242,9187307297360724541576),(1243,1148557009912398040),(1244,869297544769233046),(1245,3137917),(1246,140754468479133),(1247,9445746396616225038496),(1248,175934679556161),(1249,6369444187942954241130943197143090),(1250,1153060607593193629),(1251,1139547610023428253),(1252,945879286452536634787746209854),(1253,7969714102104837243016),(1254,720662262310944904),(1255,208915598639149),(1256,1148520721666203798),(1257,1153060607593242781),(1258,140754468429981),(1259,14093884496543493054526),(1260,1148557009912299708),(1261,140754468315293),(1262,9371981916323182968868),(1263,9445872497398206865458),(1264,846779546565206189),(1265,139102986403949),(1266,1657394489109307472),(1267,139104932602009),(1268,846779546565075101),(1269,279253417023684628),(1270,208915598639155),(1271,1396185707433091094),(1272,16644472869),(1273,196266382737444),(1274,139654621610095),(1275,1720444882952634419),(1276,11585127269531094761514),(1277,196819964190758),(1278,572024230133948478),(1279,1144045712897966267),(1280,837765198806908986),(1281,208915733127276),(1282,202317388062737),(1283,195720318345252),(1284,14093884486098132590654),(1285,14352044320389790793794),(1286,7708078258233644407648668629573638),(1287,810733705035423879),(1288,175930383802423),(1289,8523265057397478129798),(1290,139104865829085),(1291,193138595433914521245473513481),(1292,4612235516962065096729),(1293,855786744947376279),(1295,162734633574436),(1296,1711563579860025380),(1297,563009331411771447),(1298,195720318058549),(1299,562985691509088301),(1300,1396172513494884402),(1301,9335110950025413558412),(1302,14021128846213328371748),(1303,26598766387492194846162952),(1304,57729454806307085616332820),(1305,3514649),(1306,12483518615),(1307,1153058408905498777),(1308,38386863053418397889232928),(1309,107602515485953319372603428),(1310,19865346084),(1311,486445388161908756),(1312,1917132),(1313,11806488200064876650521),(1314,163281839308832),(1315,292768063055724552),(1316,1157562001888608352),(1317,233653133565988),(1318,140754200355032),(1319,1445712109395959858),(1320,103366442524829),(1321,463899902033109012),(1322,103366442524825),(1323,140754200043673),(1324,196821105041478),(1325,26598544986030913685192712),(1326,9445854480806446538901),(1327,11437373172956055093273),(1328,68726725247056),(1329,68727664902224),(1330,169328482099236),(1331,209464213651492),(1332,563009333223645220),(1333,123708212748436),(1334,1396146124611698710),(1335,3246919708542524112904),(1336,1121500773102297238),(1337,100615380787239),(1338,19864657928),(1339,76776087826061569222508728),(1340,842272647731773588),(1341,1711437685778554909),(1342,1711436584387567645),(1343,2941225),(1344,208915598630941),(1345,10805747849),(1346,1720444885033271358),(1347,12618009845614873600070),(1348,1387141124380196884),(1349,131403183644834),(1350,1153061707239088311),(1351,1148522920622030982),(1352,169328482099245),(1353,563009333223661604),(1354,1044953874764980293),(1355,4686036004055852359716),(1356,1396172513494884405),(1357,9445877019145481330814),(1358,1153061708111863998),(1359,2576128491667288936085706539925510),(1360,1153061708246114494),(1361,1058450378654703789),(1362,9150557942545605042333),(1363,209460522156052),(1364,855787295844180131),(1365,15533545678125857538068),(1366,195720317919268),(1367,233653469216804),(1368,9150621007235448864904),(1369,973114565064546966433114931204),(1370,11437733474670140080153),(1371,314470320990737138909272211462),(1372,12617996333166656675865),(1373,196821105041446),(1374,633902377437140877204492910726),(1375,1148548761762881719),(1376,8301904123014868467848),(1377,77077323026176458423263392),(1378,1148547663124029610),(1379,572025876515373101),(1380,12215083159),(1381,1139547607875887252),(1382,19864592392),(1383,97318457409695),(1384,1396172513025081366),(1385,3023145),(1386,1139547609687924917),(1387,17181909223),(1388,6287740115727710018378522503020548),(1389,864726316518416407),(1390,106179065807071620372715647736749119029252),(1391,1157564209166024768),(1392,1135044010932404326),(1393,6287861437478485036459087106277380),(1394,3800308532600990122020),(1395,2251510887994791519974630409420804),(1396,262472608100405034160608231430),(1397,846777897163530403),(1398,292768064196722733),(1399,136350516134029),(1400,4686022467965317169199),(1401,1157564209166270528),(1402,11068532857726914764817),(1403,1333086382838718469),(1404,381130874041596086948024738761329390813188),(1405,10330613578821393350673),(1406,2576128492272046993798200480104454),(1407,136905171460262),(1408,196819494158391),(1409,3763455571901072670726),(1410,1720444884832018494),(1411,136904701575352),(1412,61147063939550162173252010535131791366),(1413,69825901109307),(1414,24698019948),(1415,28523225196),(1416,1914170596235133036),(1417,76472675527300427052908684),(1418,115460680734267067421147190),(1419,1121499673590669476),(1420,1153061707775795362),(1421,1121523865061089461),(1422,14093884482798926413883),(1423,60480052174893),(1424,126455515504805),(1425,2810137),(1426,128656552149046),(1427,1008892082800304153),(1428,101167352037528),(1429,101167351922727),(1430,131407546204334),(1431,195720318304301),(1432,128656552132660),(1433,14093884482798926438459),(1434,1157565308678693022),(1435,119688341966159519812812806),(1436,292763115857379348),(1437,2941237),(1438,16980459741),(1439,1022608598670229541841816715351),(1440,4685765761137155244052),(1441,292766414929133588),(1442,1139539363417817152),(1443,1121524413205626944),(1444,128656552230976),(1445,1153058409375342775),(1446,147889414774788),(1447,1157562006384918624),(1448,3345258796717500485362797743508487703615373316),(1449,94905178111042243969392659),(1450,140754602025023),(1451,9334903784443023360044),(1452,69827377815614),(1453,1333196347156520996),(1454,94569074278541),(1455,1720444883153936415),(1456,24697102443),(1457,23891632164),(1458,1720444884832018526),(1459,3023157),(1460,20737540204),(1461,56628406009901),(1462,3578961116714582089748),(1463,1135006623510863996),(1464,136904701649080),(1465,1720444883556638779),(1466,1783485381862867010),(1467,210564664803378),(1468,127558851878951),(1469,210015244214319),(1470,227057338966066),(1471,1720444884831445023),(1472,1585320401054588960),(1473,1139514621720625180),(1474,3014735),(1475,386269332112014665571836854288),(1476,869298094457921684),(1477,1261056276323049479),(1478,175930383802427),(1479,136904298733752),(1480,869295345544568996),(1481,23891640355),(1482,118479416146543790589607942),(1483,140754603065407),(1484,9335119966570986971188),(1485,104465954168855),(1486,138554170245244),(1487,1396148323769114649),(1488,19864428549),(1489,980472087565787576298069237766),(1490,162731412267043),(1491,983013854138461361278688575494),(1492,1144013822765604990),(1493,869298644078395420),(1494,14093884496544365240375),(1495,1396172513494917175),(1496,1148547113099706558),(1497,1071984270166646947),(1498,11031504262140027600902),(1499,175930383802415),(1500,245139331487481008941919420420),(1501,1067482317055287450),(1502,106390158035981287140098077),(1503,1720444884026638427),(1504,195720318378052),(1505,1720444884026376243),(1506,563003284097818649),(1507,69825901060151),(1508,1121524412400320564),(1509,4685909891718796730393),(1510,85837127659277656353087508),(1511,1121496924677243028),(1512,6715430083433272360988),(1513,68727664672813),(1514,4612235516959112183844),(1515,68727664451634),(1516,14093884496544365551703),(1517,23958888570),(1518,68727664820269),(1519,75264192533137351372439604),(1520,2892057),(1521,68727664918636),(1522,69827377873004),(1523,96720707099651741961404468),(1524,886458769325233850864508526642),(1525,1153061708111528111),(1526,7121294495048188510236),(1527,563009333223759904),(1528,572025879065755686),(1529,59380540563501),(1530,14499438109751106387972),(1531,6912663597),(1532,1058448727910678691),(1533,4685936919363606429718),(1534,1153058408301600949),(1535,12064648055249806393410),(1536,38386973832963681820024854),(1537,68726859513924),(1538,11437553318590417379350),(1539,1153058408301600951),(1540,128654404575399),(1541,26307379271),(1542,140754602549415),(1543,3023169),(1544,96722035391356630511132681),(1545,1441205211435032607),(1546,869299194237894814),(1547,28186255422),(1548,15237433991633413128214),(1549,38388006895683748948852761),(1550,1148557009912266936),(1551,1139547609755001016),(1552,76473745564588279843954836),(1553,4686022493257306218583),(1554,139104932864188),(1555,118753497489429),(1556,1148557009912447166),(1557,84628386433217747979804692),(1558,487301465229098890224713613853530280558596),(1559,495452590436909126),(1560,124831036756650737984266290),(1561,140754200305848),(1562,99517413490845),(1563,1139511872942481556),(1564,17047478433),(1565,169328347684889),(1566,175928370536473),(1567,15034212513),(1568,436884901674262557),(1569,140754603065568),(1570,12618469214426132832278),(1571,633902376256387104910263582854),(1572,195720318345269),(1573,68725651284000),(1574,12618009847264073670681),(1575,140204444229785),(1576,3578961113414906388500),(1577,37782510945688660766023750),(1578,1724948483184009271),(1579,69825901109303),(1580,69787045884914714289073793022548230150),(1581,169328347652115),(1582,4686036004053637849120),(1583,1157562001888378944),(1584,29058670654),(1585,25703227454),(1586,563009333559304221),(1587,175928370536465),(1588,633902377437140877204492886150),(1589,139104060022941),(1590,1121496923670519958),(1591,1711436585126035507),(1592,196271215050844),(1593,176480005619757),(1594,25502408829),(1595,911225430489290159891958734873),(1596,105015105847459),(1597,106390084249006641569308697),(1598,108312969625734),(1599,238047824592932),(1600,25502392427),(1601,16711999672),(1602,21103644591356310488466182758950109190),(1603,14021128846213328371780),(1604,68727664861229),(1605,140754200043703),(1606,1603450799382765604),(1607,17181909176),(1608,8389042184),(1609,195721459195957),(1610,419240837358325359305714266051415610802180),(1611,119997251088368065554096134),(1612,38388006895680451890389021),(1613,140754199961781),(1614,120959433679001),(1615,210565000568877),(1616,69827377504311),(1617,53171270007002193323556708665327542278),(1618,195721458909220),(1619,56628540252196),(1620,2535568624824347401156394817609734),(1621,9150503899350076596381),(1622,2924855),(1623,1139547061073051821),(1624,1148554809278111897),(1625,1711436585126076507),(1626,59380540563509),(1627,1139529466135158937),(1628,139104865853613),(1629,6789217065776431997076),(1630,65139919988403118505392991128179048454),(1631,195721459195940),(1632,1148557009912398008),(1633,1950091077801508884),(1634,9482747973347549380672),(1635,9482747944760381505580),(1636,106115154485405),(1637,5132066180991860006791950530781216),(1638,842274297536028820),(1639,8523849838),(1640,1153061708312830135),(1641,5756068751471416713240),(1642,828762945273962599),(1643,68727664861220),(1644,9408681751338913300631),(1645,99516675170438),(1646,12349530247),(1647,815240603197677592),(1648,1153060608666935469),(1649,1607845547023810630),(1650,12618144956902229598278),(1651,1878069772278399068),(1652,229256563753005),(1653,1715941283929243707),(1655,195719982391341),(1656,810737003905851444),(1657,1139540462862295197),(1658,869297544769233062),(1659,136350314766485),(1660,8389165109),(1661,1144053409278304382),(1662,5152358494115825955757794406096928),(1663,1153060608599883949),(1664,2398342472200383283220),(1665,9335174018563144925248),(1666,2576175533992912603913594962419718),(1667,65288783480748355504734344),(1668,56628540252205),(1669,29058449444),(1670,7969822186288145670153),(1671,170982246203442),(1672,15436439719),(1673,5152276789468475225108085965226110),(1674,16644915404),(1675,139104865853484),(1676,128656552067116),(1677,115463853326536569940066359),(1678,140754602934335),(1679,9408852901870058078365),(1680,14647012061240331747334),(1681,136904298733751),(1683,63140905975317496875534738511374712838),(1684,208915598680141),(1685,6715430089481660940342),(1686,1067482317055295675),(1687,56826413396900891879309452),(1688,10330613578821393367057),(1689,1720444884831944751),(1690,68727664386060),(1691,1720480069539831902),(1692,59380540547122),(1693,196266785415204),(1694,11601806674164513077258582447910882132159553937414),(1695,120960775856261),(1696,1139539363417735222),(1698,1878069770264682516),(1699,1396185707433091110),(1700,49183687354929881867559372380598042630),(1701,9482747950257939415094),(1702,120960775782533),(1703,1148557009912176828),(1704,21542395957),(1705,35738289102901),(1706,292763115253375001),(1707,1058449279075852351),(1708,517282369415833395092158159492292314005510),(1709,59380540596277),(1710,1040432681274597528),(1711,1153060609472676028),(1712,1396146123604959251),(1713,99517413482653),(1714,38388006895679900658155545),(1715,1121502422705283236),(1716,176480140107884),(1717,11437373172956055117849),(1718,572025879401078839),(1719,14093884498192760496190),(1720,1351139265396187178),(1721,486442639382954020),(1722,8302034751047790231709),(1723,3210026235240525307929),(1724,13221773446),(1725,1121515068431302792),(1726,11437553318590417379366),(1727,1387138925356883993),(1728,8486358058452586348694),(1729,1153058408301502617),(1730,1121524411998199973),(1731,140204712665245),(1732,1396172513494884374),(1733,1012664271464551554390421651462),(1734,1139513522411446420),(1735,11806353092076055748637),(1736,846777347407552660),(1737,169328347815956),(1738,824258248618221716),(1739,292763115857354777),(1740,139104127631533),(1741,69823350890549),(1742,140203773452492),(1743,140752589529248),(1744,1139547059932070061),(1745,139104127385773),(1746,139102986404013),(1747,1148520721598955670),(1748,1148547113099509926),(1749,9334908288592877297821),(1750,123159329734831),(1751,7969822188495894118545),(1752,95668116070537),(1753,76775054551670118772121756),(1754,136355147161821),(1755,9335119977567713230892),(1756,1153060608666984621),(1757,828761848245592197),(1758,175926222970927),(1759,7969822190145161576593),(1760,9150625496539814355076),(1761,563017030879166500),(1762,9298028311789867204636),(1763,1053963820920447028),(1764,628949711471096375070791491765),(1765,571985124563274103195517976710),(1766,571992890763812900),(1767,571992890763812909),(1769,572010484829003835),(1770,76776124715046115403595933),(1771,38388006895683750492110877),(1772,38386973832963681820303389),(1773,435582533688775703173170757682596526735364),(1774,9297888682611179692156),(1775,1116992224263086229),(1776,5132063705111781436031400732532768),(1777,76776124715046117282676924),(1778,1540300898059354179),(1779,1860056471602659395),(1780,8264956591673263276128),(1781,8486358061202238005398),(1782,106396393035479850236018705),(1783,76776124715046115403587741),(1784,76776124715046115403473053),(1785,175928370536477),(1786,1540282755513507847),(1787,8486358061202238013623),(1788,4685896368825488023597),(1789,13135225789353009406005),(1790,1878070871991263261),(1791,4021700975135876497412),(1792,32945774473899635934019588),(1793,9298010296295671955500),(1797,195721459195949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa44a2cb7716c9 0x13f42c488350b72 0x12fc17e880b10a6 0x16263c680a9109e) (w 0x1e362b385651691 0x11e42d585310b11 0x1fca2c4c0a905fa 0x238a50ec85717ba)) (q (w 0x2a42c48b778c1a 0x36cc1f781228b13 0xac00581e505d6 0x30846c682d508c2) (w 0xbf466e8b1b0196 0x11e42c48ced80fa 0x11e42d4860d0152 0x35ca2c4c0a905fa))) (q (q (w 0x1ff2692c5990b2e 0x80458f883f02aa 0x14c444585751616 0xbf423c85ab102a) (w 0x33b42c488510152 0x2a20aac0a908f2 0x6c2054c15516ee 0xd9436583ab010e)) (q (w 0x260c563876706ce 0x21e2d689a10abe 0x357a0aac0c912f1 0x200419c8db90aca) (w 0x16262ba8b1e8363 0x482490c9210e1d 0x165c5b24b7783ae 0x350e46b89270a32)))) (q (q (q (w 0x211c2eb85451ab5 0x357e3d8874d069e 0x20141d588e919dd 0x23a60c881bf1abe) (w 0x23a26afc0a91135 0x20740918a770962 0x11e4054885905fa 0xfbc65b48e9818a)) (q (w 0x24fc23c88e914ee 0x2a444b8d5f05fa 0x281c700850c91d3 0x2d4458897f057a) (w 0x1a1435086c30022 0x69427e82010756 0x1ebc44b88e90fd6 0x2a440e889110b2))) (q (q (w 0x357c17e893f0a62 0x226c6768a768023 0x2a423c801105ea 0xd8c1ae881e8023) (w 0x23444938d1a8153 0x346e0bf839c91d3 0x1fca3e1c7c307c1 0xd346ea4d5f91f6)) (q (w 0x36ce1a68a509ae7 0x3746019803505c5 0x362a475c8eb0e69 0xc0c6c64d8b8336) (w 0x380610682d69bab 0x1aa702c20d12f1 0x10c0484e0780e2 0x2465e182dc8087))))) (q (q (q (q (w 0x27ea704c2211a8d 0xc0c6664e0d8442 0x1dbc2f34ccd8186 0x383e54c85750d5e) (w 0xd8c2ba8c550bcd 0x3846298894098ab 0xc6c18c80ab0005 0x1adc5be8dd113de)) (q (w 0x1b040f881ff11a2 0x2e346e68af10ae6 0x16e41b182a715da 0x8842ed8b048007) (w 0x1abc3b786b10cee 0x30c18182d28157 0x30c1818c3683e3 0x31843ba8a848bb7))) (q (q (w 0xc0c53b4c3786c6 0x2a5270ac81b1c27 0x24944554a95887a 0x24962ba8b050156) (w 0x2ac49285991451 0x24960c281388157 0x179c2f285b7156d 0x2ae0558e0e9c2f)) (q (w 0x20026a1c5751a85 0xd8c57687e71be2 0x37c6008882f054e 0x1b0c45889c91109) (w 0x69463083a50eea 0x20bc1b182b91be2 0x12fc61b49c98022 0x30de4178899110a)))) (q (q (q (w 0x23aa4e4c0111392 0x20ba475c1a50932 0x8745744df18022 0x16dc16f82dd01d6) (w 0x275c4fb84e30a6a 0x378c493848d142a 0x1b0436488d10e2a 0x1e9c43183630746)) (q (w 0x1f9c0d28de1097e 0x272444288191ae6 0x358c70249c99be2 0x37864008d73986a) (w 0x272600889c9186d 0x2c5261bc2011471 0x31aa6f1c6c1124e 0x69461b4df180a6))) (q (q (w 0x38164148c37897e 0x1fbc7028df10fa9 0x37e641484bf1bf2 0x175c69684230ad5) (w 0x32dc2588df10676 0x1b8c2a285069c0b 0x123424884970bae 0x110c3f784e30672)) (q (w 0x1e1c2008b37035a 0x2a41ae88251046 0x1b9c38a88b1034a 0xeac36186c70d92) (w 0x2a470287d5034a 0x20a425f8df906ae 0x31620d6c4790022 0x1c7c365873f1266)))))) (q (q (q (q (q (w 0x1fdc10085110e4a 0x2bb43fd877f0fea 0xf442eb85451be2 0xd8c65b84b10676) (w 0x30dc3fd4507854e 0xa9c1b18aed0fa2 0xc7c49283248eff 0x2cf46cc85d6924b)) (q (w 0xce449282551267 0x178a283c5070efe 0xd8c63087750006 0x6b428380fb0b72) (w 0x3752001c9c908f2 0xa6457f41ad8196 0x14fc1928185073a 0x31542b588171a5a))) (q (q (w 0x37c42eb89ff0846 0x201c65b84b10676 0x15c0214185835a 0x125c55b86e30c32) (w 0x3a40758ae909c6 0x16d42db85790432 0x275c2f382dd05be 0x2344493871513ee)) (q (w 0x1b0436386c9034a 0xd8c0c28be70fa6 0x1e0c406880f097e 0x10e0d68813100e) (w 0x376418182650fa9 0x2e3202bc829100e 0xabc51488d10d82 0x204c708888281d3)))) (q (q (q (w 0x2a402b80e91ba6 0x44001804301f6 0x35ba001c9c908f2 0x10e418882918c6) (w 0x15e43285ad16f9 0xaf446181ff017d 0x35f410c8057054e 0x23444588dd1180a)) (q (w 0xa9c1d186c10d86 0xc00880f50086 0x46ed4043827a 0x209441187870fde) (w 0xf6c12a8a408003 0x1c19b800b063e 0x267a05fc78900af 0x1fbc00086c311ca))) (q (q (w 0x2a441885ad017e 0xd8c1ae836706ca 0x11e4008804306ae 0x34143ea40018006) (w 0x1e1c41188251062 0xc0008d530087 0x402183630022 0x2c52000c0030022)) (q (w 0x16b466680a918c6 0x2844021c831100e 0x272400180010022 0x35bc7098812817f) (w 0x385405f86c1124e 0x11e4008804306c6 0x10e00080031392 0x6942d68de30749))))) (q (q (q (q (w 0x1fbc63983aa817f 0x2fc05482d30662 0x32c18181a50932 0x2fe41888070faa) (w 0x38546b788eb0fc1 0xd8c50886c1124e 0x440008043017e 0x600189c908f2)) (q (w 0x357a001c2511249 0x442a40438672 0x6162b78afe817f 0x1d442f38265842e) (w 0x24921cec8d1124e 0x23ec24bc7f30e9e 0x141e02184b1095a 0x175c1e885450a21))) (q (q (w 0x1c6c021850708c2 0x2ac429839d0d3e 0x1dd2055c2a70402 0x20d458e8435886a) (w 0x2fc41084790156 0x44000884f097e 0xe7447488528157 0x2ac05788c30d3e)) (q (w 0x213c25f80bf1042 0x3832055c0110002 0x13f446b89050bba 0x141c4f18c48873b) (w 0xe7434f871b0086 0xe761b58835054e 0x150412c84d70a51 0x2b5c29885cd063e)))) (q (q (q (w 0x2d2212cc4ad1692 0x141e2eb84231a5a 0x1fcc3528555155d 0xf4428383390086) (w 0xe74429825908c2 0x20d41ab82a70402 0x214a021c82106d6 0x4b43094259873a)) (q (w 0x17402d84910ca6 0x9bc58485111a4a 0x212c19c87f30aaa 0x4b6100878f1092) (w 0x175c4ff81e915fd 0x231c373812d063e 0x230c35286a90d36 0x1f643c881db04b2))) (q (q (w 0x2bc06280c908b2 0xdcc1b888350086 0x11e4055835706d6 0x12fc05f80111042) (w 0x1442021c001109e 0x1db42aa83d112fe 0xdac58e87f308c2 0x20d41a58c1f03da)) (q (w 0xc0c0d682d305aa 0x11e4021880b0196 0x213c05f80111042 0x23c446140438002) (w 0x4b634f88f48157 0x215c03fc2a700fd 0x208453b83031016 0x1c8451241e98022))))))) (q (q (q (q (q (q (w 0x7a212cc5510b7e 0x11e400080bf0086 0x10e6f482ce8003 0x2fe356897f0a19) (w 0x21420f4c0011119 0x4008882b1b36 0x141e45b8c16873b 0x10e1a589ad0085)) (q (w 0x27bc06b8a3d023d 0x1b0436288d10cc2 0x1ff41818b8d03fa 0xc0c0d6883f0086) (w 0x44415847903d2 0xe7440a80cb10a2 0x384c44640438002 0x41ce88150086))) (q (q (w 0x7d415e400188f2 0x10c42f340438ed6 0x1da459941e98866 0x377c169439d918a) (w 0x1da62aa89fc8e9f 0xf8a3bfcd2d1649 0x444d48e98a26 0x35c43498248933f)) (q (w 0x86403683590a9a 0xe8c2aa8c131b7a 0x21f43d7891f18ce 0x1a94463869b0c52) (w 0xa9c47d88b70d8a 0x278e6f888049393 0x272441949fd8fd6 0x278c62087ea9393)))) (q (q (q (w 0x272641988591392 0x3ac2608c190d81 0x272444840eb9826 0x1c0a4e4c0110002) (w 0x7b428840c7818e 0xf4436182d512fe 0x20142308555074e 0x69452a834b0b9a)) (q (w 0x176c42387eb06b2 0x11ec06581ad11c2 0x272440e899f0606 0x441988591122) (w 0x30c65d41ad8022 0x1b1465140c39752 0x157447a85cd916e 0x170c2e385af0b62))) (q (q (w 0x176e43e88670f5e 0x227441988591122 0x15c4e08d12933f 0x211a4e0c7b1000e) (w 0x31423d89c1113e 0x262c0328d2e9383 0x15c68987031a36 0x262e3d88007066e)) (q (w 0x16cc3a981350b81 0x7b44c5884706b2 0x234435b88b114ca 0x123c4e086c10d86) (w 0x3144cf848d092a 0x224443e8867027a 0x2164153889b08f6 0x6b444e80111066))))) (q (q (q (q (w 0x23ea4c5c001100a 0x16c42b185cd8b9a 0x219c3d785c30b8e 0x158e24382a710fa) (w 0x158c24a848f0b99 0x21f443387af090e 0x176c4194563854e 0x262c3f545cd90b2)) (q (w 0x22442b185cd0932 0x2274008883310b2 0x15a2b1c1ad0002 0x25222e6c47b0f62) (w 0x211c2e687eb034a 0x23ec1ab8359100a 0x158c3b386a918c2 0x216444d8891054e))) (q (q (w 0x4600880011066 0x11ec0088e131039 0x6b600081ad1136 0x104e20984190a21) (w 0x9e22b1c5670bad 0xf5213cc56504aa 0x154c32b45cd8da6 0x165c2db850d0a16)) (q (w 0x262e06d86208bb7 0x1f6231cc6390ddd 0xbdc169499f93a6 0x3e007863a9383) (w 0x22b24e4cbf515b1 0xbdc58b8cdd0052 0x27242cc8cbc915b 0x27024e4c1e915b2)))) (q (q (q (w 0x3ec19a831f115a 0xd8c1ae882b115b 0x8fc1334a3d86ae 0x244e48989f6955f) (w 0x1ba258ac2af0b21 0x2de42f1498b9316 0x2cce46889271a8e 0x380a5bcc1a70c89)) (q (w 0x2e4c1244b7d866a 0xc45da4b8d8a9a 0x2e4c11b82670492 0x35ea5d4c1fd0a9a) (w 0x2cba5f3c2110056 0x15544aa4bf589fa 0x157454f4c1783fa 0xd2c4d4874e9833))) (q (q (w 0x48c0768db08e9f 0x11fc0dd811d1353 0x834105897888ff 0x8440118122983f) (w 0x30de11582290376 0x235c362887f1575 0x804162869f116e 0x29fc48f487f815e)) (q (w 0x2f4453c4a7f93f6 0x1856023861497a3 0x1cca32cc6590745 0xf3c2844c55841a) (w 0x15bc5ad4c598796 0x1b1433081fd121e 0x2e8a631c6c70dce 0x1c40794ba3832e)))))) (q (q (q (q (q (w 0x1c6958bd09977 0x29e25e8c7d50fde 0xbf42d44d05841a 0x346e25589d29a27) (w 0x34ae3dc8c570f91 0x1f92592c5671649 0x2f242d24d2f9616 0x15ac29f89249abf)) (q (w 0x12431c84449afb 0x8f42ca805b0822 0x19843738af504de 0x1b0c36286c70d2e) (w 0x7f41ae85550746 0x357e5858d5e8c73 0x2de2408c2f71021 0xd344e34197832e))) (q (q (w 0x2de623e8a4c938f 0x1f22592c5651649 0x20a26e8c60116f2 0x1944bc4dd398ae) (w 0xc40454dd582ca 0x164c20784448117 0xbd43a7440f8b1a 0x2d5a6ecc8011032)) (q (w 0xa4c26b4b57866a 0x135e19f8a508527 0x9e2581c0371605 0xd3c25942798672) (w 0x36ae19d8daa8967 0x3a5dcc3cf1771 0xdc4578400f810a 0x28f651e889095e3)))) (q (q (q (w 0x314a30ac0310c29 0x2f9c2994c53891e 0x31de61e8c7697cf 0x3a4d7cb81135d) (w 0x80438e400f8062 0x185621686148e3b 0x376e19d83390fa1 0x378e3f3807d1031)) (q (w 0x5c40b689f705bd 0x2420b6c92711a2 0x249c4688579043a 0x37e62cc82de8123) (w 0x22b61ab835d1159 0x23444938bc314bd 0xdc01a851a9787 0x380e045823c806f))) (q (q (w 0x170a46fccdd11bd 0x1c8627e850d0e42 0xe7c5b884771b91 0x1f2c3e485bd0bb2) (w 0x15a42a14e05813a 0x79c520820b1c1f 0x118402784a10e1a 0x1c7c28883d11af6)) (q (w 0x17042b7843d0ec2 0x16f42a88ccf14c6 0xb540f684810b5a 0x34da709cb710196) (w 0x15e41758927153e 0x13fc3ad84110112 0x2345e98c37110a 0xb545ee89a11a6a))))) (q (q (q (q (w 0x237c06584751002 0x384c43187a71126 0x3374702809d0b5a 0x38142ec839f0002) (w 0x13fe2398810811b 0x1dc433b8b2b1575 0x1f1c45687c51412 0x334c66548df89fe)) (q (w 0x357466f82d3069a 0x1f2427f87c70f8a 0x2343e587cd11be 0x2dbc60b880291bf) (w 0x6b441380cb05aa 0x225254fc5d9073e 0x23446f8a9f1c22 0x209c23d8cec953f))) (q (q (w 0x237c2ec839f153e 0x176423a8000953f 0x14bc1f285289657 0x37040c4839b053a) (w 0x128c230802b186e 0x1da44498b2b035a 0x363442185910b72 0x1d3c6ec82d305aa)) (q (w 0x2a7c3d488990196 0x17641cf808d11be 0x144c695408d8572 0x62464187c88313) (w 0x20b20c4c08d0f96 0x23404e8ca116e2 0x17641cf85bd14ee 0x22521f2c18908f6)))) (q (q (q (w 0x20c462b876996e2 0xe7c1f28001104e 0x60c4808d0bb2 0x2b1c4008c1f05a9) (w 0x624065882f06c6 0x2002046c001011a 0x1f9c2c8874f0c72 0x23444c8db31b1a)) (q (w 0x406581ad09a2 0x62ec839f0312 0xbdc1818ca10f71 0x319c6098d58811b) (w 0x1dd43b686cb11ca 0x1eec31c87b28313 0xd2c19a834d0f6a 0x134430084a30ba6))) (q (q (w 0xf96181808d0f9a 0x7f448782650469 0x1b1c37386c50cc2 0x1ed422c8da48c73) (w 0xd8c69583a90c72 0xb243d981a50f72 0x2343e682f701a2 0x1d3e18183e50f8e)) (q (w 0xd2c4d68c5505ad 0x6941d486390f6a 0xbdc69587b906c6 0x1f343a783e50f8e) (w 0x2bfa1f2c303011a 0x1ccc46fc53d03ca 0x240c211802b1482 0x12c41a684610bae)))))))) (q (q (q (q (q (q (q (w 0x34ac23b83e50f66 0x1d3c04687cd05ee 0x266c1d1408d8606 0xb5a1f2c1fd0aaa) (w 0x20023a7c34b183e 0x11841e8874f07ca 0x32c65088990946 0xe7c41781ad06c6)) (q (w 0x343c514499b8bb2 0x2cac4cd4a7789fa 0x404687cb05ea 0x5f40774001873e) (w 0x266e0678732811b 0x15442cd8a671405 0x299e10085ad17ae 0x5141d04a9f8f6e))) (q (q (w 0x100457a826f166e 0xce416287b30f6a 0x1b2c354869d13aa 0x31246ad87250f76) (w 0x1efc3bb85cf0a8a 0x374410085d30f82 0x1fe20a2c6010946 0x25543da87bb0a8a)) (q (w 0x2cae10085891b9a 0x86c05a80bd0c25 0x10540d28abb0d42 0x1c943988c490a1a) (w 0x2cac25887b30f16 0x1efc3bb87c909fa 0x8040a287c70f82 0xaf41e886aa9657)))) (q (q (q (w 0x1b0c05788b108c2 0x1e2c1d586a10e4a 0x35e423046ab834a 0x27fc5d9852b1336) (w 0x1aac3d9833b0bae 0x1efc3bb85d90a62 0x1eec0a287c70f82 0x14ae1008b2b1b9a)) (q (w 0x1ed451c83391aad 0xeac3e28639097e 0x12c452087b3034a 0x37343dd852b095a) (w 0x5143e382011656 0x5146cd87b8828b 0x1edc23b8a9f0f9a 0x12040d641458002))) (q (q (w 0x18e64b984008a57 0xbf449f8cd51791 0x25ce62b88068d57 0x1aae3558ca1100d) (w 0x6b430088e312e5 0x205a4b9c39f0bb2 0x206c300897315ae 0x17641cf81ad0d56)) (q (w 0x25ce02b8a1a8d57 0x1aaa025c0c90095 0x286e000814514ce 0x21fc175838b08fd) (w 0x373453f8845042e 0x337430082010aea 0xe7c00888e305fa 0x18046dc487f8bb2))))) (q (q (q (q (w 0x20c43f785910a8a 0x80462b8dcd12aa 0x21fc2ec80110b12 0xe7c0a286ab1436) (w 0x1e8454c487f8002 0x18043b447a191ea 0xe7c00888e305fa 0x180456b47698bb2)) (q (w 0x366c416883114ff 0x2a7e1cf85d90022 0x2a7a595c9271a65 0x1aac50d887f0ed2) (w 0x20c20a2c001028a 0xd9404d46ab98ae 0x1da600388008137 0x1a2c3c58e030755))) (q (q (w 0x21fe1b283670d96 0xe9250dca671031 0x32144a58a8502d6 0x22dc3628bb7106e) (w 0x2a0420c8c81141a 0x1d9c3ba8a030b86 0x21d43d388630f16 0x51444c85ad1032)) (q (w 0x21c3b4416b8002 0x164453583d912f2 0x5ac3f38dcd018a 0x4426888750f4e) (w 0x22642ec839f0f96 0x21e00081451032 0x29642c98a950a19 0x224c4fa853309fa)))) (q (q (q (w 0x1d1c39887250bb2 0x1e2e0648d4c82d7 0x155412d89731001 0xf441eb85111a2a) (w 0x5ac085899d08c2 0x1e2c4bc87a90e4a 0x21d43d3886310fe 0x44251847509a2)) (q (w 0x20642ec839f0f96 0x16441ab8001028a 0x34f2085c08706ba 0xaf448f823d0a26) (w 0x22c4330816b058a 0xe8c36186c50d96 0x25e40ed87a710c6 0x21c25184750f16))) (q (q (w 0x1f2c2ec839f0022 0xb640a280011032 0x343411e40878216 0x22c43308c05058a) (w 0x1b0436186c511a2 0x4423a83630746 0x20bc40c85d90f96 0xe7c0a280010612)) (q (w 0x44f84087810e 0x46a000c087028a 0x23443a8408781e6 0x157c54b410b842e) (w 0x5ae2af8a18828b 0x18745db8c191509 0x15446b4891a84b7 0x21fe069870c8613)))))) (q (q (q (q (q (w 0x30024b9c33314a1 0x27d61b1899d81c6 0x28364098807102a 0x2a565c58b231be9) (w 0xd5c1ae80570b21 0x2a7e0678164952f 0x22bc04080630e82 0x1c19b838d0716)) (q (w 0x2c8e25287ad00ae 0x27aa5c5c0e3110d 0x2cc49d49eb8172 0x1d0a49dcc971a42) (w 0x1b1448d4bd781a6 0x30666b987e6980b 0x2e8a61bc1fd0d09 0x1b2c35483ab192e))) (q (q (w 0xd944d082070ece 0x315652f88849747 0x3752642cd651109 0x25e264bc007066e) (w 0x30241784ccb81a6 0x175c18f81831a5a 0x36ac258833b1366 0x334e05c8b389367)) (q (w 0xb5a522ca451599 0x257a566c0d1069a 0x24d4409495f8356 0x335610088c4926b) (w 0x22043f18d771055 0x23cc4868b7299bf 0x3132486c8811106 0x1ace3598a5f1226)))) (q (q (q (w 0xc6a489c35d12bd 0x16e409384c313ee 0xccc19887d092bf 0x1f4c19b87ec989b) (w 0x192444a4ced989a 0x10421e857507a2 0x30dc2ca890f0a22 0x25fc4d0855503fa)) (q (w 0x1b1c37386c311ca 0xc245be46498756 0x1926000819d0c92 0x1f543f285311635) (w 0x1fa42af8d6d013a 0x11f41998649189a 0x29ac1e883e48c93 0xe7c131835301a2))) (q (q (w 0x3436324859106ba 0x343e36188e50cc5 0x16e41ae8d218746 0x34ce2dc8d0e9a57) (w 0x20c469bcd77110d 0x2dcc44a85311636 0x1fa452186c1124e 0x11f469588030692)) (q (w 0x343432485910002 0x26c5d487ec8c93 0x2e4c1ae8367152e 0x2edc04e83a30fa6) (w 0x448d8ca10c3a 0x15443c1880f0f0a 0x1d9c345869d0d96 0x16b433187610e3e))))) (q (q (q (q (w 0x1924521c81b08fa 0x1f946bb88828c93 0x2dce585882d152f 0x16425d4c19d12b9) (w 0x20444e3833516e6 0x180456b847d0002 0x303c48d48118c92 0xcec5ab87d3121e)) (q (w 0x15d40008d5f0b22 0x2b5c408881708fa 0x2b1a324c6490c02 0xaac30b48119746) (w 0x1a2c62d82bd03f6 0x31da5b9c2010d52 0x1d1c51285950816 0x188c3778b730e4a))) (q (q (w 0x18745db83670c8a 0x22542988c630746 0xcdc4018555182e 0x37346aa85910fd2) (w 0x21e443287ab0402 0x2e8e000864914ce 0x35546ed85890fc9 0x1ffa607c33b0402)) (q (w 0x34ba686cb0b1b9e 0x34341a782011aaa 0x43248c0f0b22 0x11f45d18601149a) (w 0x2e8e04e88168c93 0x2744164d0d9036 0x2252695c3631062 0x239463a86ab8d56)))) (q (q (q (w 0x258469583a50d86 0xe7c3068b271a1a 0x7f44ee4d0d8bb2 0x4f41998ced1036) (w 0x222a4eec5d91a1a 0x1aac5858d33187a 0x27742c88d5f12c2 0x18340008ad708ee)) (q (w 0x27762ec8649073e 0x200c2c883370fd1 0x80460b8b0b1aaa 0x2b5c4ee8a67112a) (w 0x19241cf860d0002 0x27d444349dd8bb2 0x2e45534d0d9062 0x166459f4aa794f6))) (q (q (w 0x1b0436188b1057a 0x24e2697c4bf0756 0x244c44549398172 0x16442988b0b121a) (w 0x419a8b1b115a 0x22b623b89dd0c92 0x35542c8833b0fc5 0x440a82011b9a)) (q (w 0x1442486c9dd0c92 0x10342aa8b610cae 0x1b9c38a81091142 0x1b1c364897f0cba) (w 0x7f41d586c30d8a 0x164419d8b570fa6 0x2034489846d097e 0x6ac4ee8813101e))))))) (q (q (q (q (q (q (w 0x195e456890d0002 0x2c2e3fd8cd30fc1 0x34ce2c889131269 0x14c4607c001181e) (w 0x195c456890d13ba 0x2c2c2368d2e9a7b 0x6ac19c833b0402 0x34f40008c0f1a66)) (q (w 0x2774456890d0cae 0x220c2988b328caf 0x23cc41486c101d2 0x2a42dc8cdf1226) (w 0x419a834d0b22 0x1f52074c9dd0c92 0x2c2c4fa87ef19a6 0x22b60d583390676))) (q (q (w 0x2c2e36188b119a9 0x6ac456859110d6 0x3a4506890d0002 0x277432480010cae) (w 0x19262ba890e81d3 0x1ec14c80ef14e1 0x2c8432bc2f71652 0x2c5c17b8b711652)) (q (w 0x2d64650882c90d7 0x3a443586ab1a56 0x2d6a456c00101ea 0x1d9c2b781fd0d16) (w 0xc2463a8ccf17a2 0x2f0c13282e28613 0x99636080e311a2 0x14c40008ca10611)))) (q (q (q (w 0xc2405486588613 0x1b8c2a984408613 0x186426284c70c3e 0x2e8415889f70566) (w 0x19843738a5f0ae6 0x23444938bc30122 0xace36086c50d8e 0x221c41883631422)) (q (w 0xc2443c88650f56 0x3d4074886b0002 0x15a184c8ad0002 0x1fbc2c887d506ae) (w 0x5ac4898c991836 0x1e24414846d097e 0x11062d680011056 0x157446b856d1601))) (q (q (w 0x5cc62e86c10af6 0x6240d58c1b11e6 0x21743cd88811106 0x5ce1b1800110d2) (w 0x1dbc640825b1405 0x234435788e50d82 0x217c4458d890d5a 0x5cc07189f50f3e)) (q (w 0x5ce000844106c6 0x40b98d0d111d 0x176423b83091b92 0x183456b4173873e) (w 0xe7c18481730313 0x299c52141738bb2 0x102c2ca425b82e6 0x1c943a38c770a22))))) (q (q (q (q (w 0x65c3218b730dd6 0x2edc1d183ab06ce 0x22542988c630c3a 0x2c8c40185550b12) (w 0x37346aa85910fd2 0x21e423e80010402 0x5cc40d87ab10ca 0x96c355430984b6)) (q (w 0xe7c184830716e2 0x96e000817301ea 0x3ba184ca671745 0xc22220cdeb13d2) (w 0x17641cf818902e6 0x11043f4430984b6 0x28e41ab80f51aaa 0x27d441884bf0356))) (q (q (w 0x221c1ce85910002 0x176407481890402 0x223c0b9881b073e 0x1c320b9c25b0612) (w 0x3a46124189800e 0x195c6c2425b82e6 0xbdc58b8b1b1652 0x222c62b882a8613)) (q (w 0x11065048dd2873b 0x110444189f51059 0x217c159882a8883 0x7a422088810f3e) (w 0x11061d286c1124e 0x1b9c38a8b61135d 0x246c3a286c70d92 0x1f5423684bf0aea)))) (q (q (q (w 0x20a43c38823105a 0xd8c1b38365147a 0x131659385d90882 0xd5c1b1877f0151) (w 0x175c1ce81ab0882 0x12c4068846107ae 0xc2412d8173098a 0x407a80e908ee)) (q (w 0x2d84450867c873b 0x1b1c36486e70e2a 0x25ec1334441897e 0x27fc57f44c5987a) (w 0x150457f455d8bae 0xc7c149855d1a82 0x17641ab83630152 0x2902054c17301d2))) (q (q (w 0xf5c2eb874311be 0x2b340b28461004e 0x64459384b101a2 0x220441582650752) (w 0x96c1ce80a902e6 0x3d407484770612 0x16dc5ff42658002 0x10341f085730abb)) (q (w 0x1c5467285e713ae 0x1b0436486f1124e 0x208c23684bf11e6 0x40d58829104a) (w 0x9fc14582a48af7 0x15143fd81ed04fa 0x28145228a4700aa 0x272404180470c8e)))))) (q (q (q (q (q (w 0x21740d5839f1742 0x249c46886c90f36 0x1b1433086c10122 0x267447986c70dce) (w 0x144c05482650af6 0x407a8309073a 0x37aa048c47701d2 0xd742c883210306)) (q (w 0x2a600080f506ae 0x16443f184b10ff1 0x1ff42a28dcd1aaa 0x20542c4829f0402) (w 0x176a132c0011116 0x2c141008ba116c2 0x7a442e88831026 0x16d45d085da84fb))) (q (q (w 0x28244eb8de50eb2 0x1b9c0f4827d08da 0x1bc4493897f0cc2 0x1b0436186c50d8e) (w 0x996132800111e6 0x5cc04880e90152 0x8046aa40a984b6 0x9fe40a87e304fb)) (q (w 0xa2e10080b90d41 0x1f4a14fc8130fc2 0x19846f2891f0882 0x30f436086c50de2) (w 0x12fc54a836506ce 0x85c593829f08da 0x3a4190818305e2 0xd742c889b304fe)))) (q (q (q (w 0x2440b980f506ae 0x2bfa152c00104b6 0x26cc2eb86ff05ca 0x8042588dcd0b22) (w 0x407a881504fe 0x96c0b9809101d2 0x2a4298899315ae 0x175c10b80a484ff)) (q (w 0x164448f84b11366 0x3d449a8813053e 0x6ac054809101d2 0x447986c50cc2) (w 0x29613f8173054a 0x379c206855d07c1 0x11b425f8ce513ae 0x2a42898b61014a))) (q (q (w 0x1b1c37386f10356 0x249c0f486c90e2a 0x9fc00088f30d82 0x1bec23140a5854a) (w 0x175c2a289548153 0x20b41008d5510f6 0x9942de8363100e 0x244052825b01d2)) (q (w 0xc1c58381730002 0x3d41cf8091014a 0x1aca048c4770002 0x2cf42e940a5897e) (w 0x38c23680a481d3 0x5ce0d58938814b 0xd5c1ae8cab0b21 0xccc0b241e98122))))) (q (q (q (q (w 0x6743f380d1094a 0x34d41d580550322 0x16b4000835d0b22 0x22644d087670d96) (w 0x24444c8ac70122 0x336c60f8a7884b7 0x16441988aa90f52 0x996048835706ba)) (q (w 0x226412d88010cb2 0x24444c8a1b0122 0x16b40b5800084b7 0x24412d888d1132) (w 0x32643f38de104ff 0x96c4468899110a 0x326214fc09108d6 0x2a943f3888508da))) (q (q (w 0x22341ab835d0b22 0xa7c44c800104b6 0xa7e048827f1002 0x223414f88eb1831) (w 0x9fc400889904b6 0x7b463f427f8122 0x2cdc01687670ed6 0x764041804d1a4e)) (q (w 0x58c0b2800d026e 0x33dc1eb806712f2 0x1234003833703d2 0xd9c1b287e70b22) (w 0x359464c8913127a 0xe7c2358885097e 0x22340d585ad01ea 0x2064408880104b6)))) (q (q (q (w 0x1e9c43a889904fe 0xb6048800110c6 0x5cc2c88aa50fcd 0x96c446835706ba) (w 0x9fc40c88111002 0x218c3d388751132 0x321401680910002 0x24412d888d1132)) (q (w 0x38c442402d8002 0x8fc34b826680cf 0x7f448d831f0d86 0x210c2c888010aaa) (w 0x41ab835d04ca 0x18520b9c02d0122 0x7f41f286850816 0xe9436386e70b2a))) (q (q (w 0x22142638555033a 0x13442dc8b7b0bca 0xea436089270122 0x7a6000819d02e6) (w 0x7f4133823f1249 0x96e2aa813d066a 0xb412d81e90b21 0x5cc1d486c30d2e)) (q (w 0x36820b9c001033a 0x128c0b988010696 0x1fe20b9c091005a 0x2d0440085911972) (w 0x5cc40c80b91b2e 0xb42518001033a 0x39c60041738122 0x26c70b8613110a))))))))) (q (q (q (q (q (q (q (q (w 0xa0c0f0805d15fa 0x7ec5b0858d0c92 0x13141378511046a 0x25fc33086e715ea) (w 0x1b1c0fe89270d2e 0x30f436086c30d8a 0x1e9c43180010aaa 0x24444682d910ea)) (q (w 0x174c67f8a148137 0x26c400834b01cf 0x2442ec839f0c1e 0x244c442409b805a) (w 0x11b448e41e98b22 0x183c6cb81b084b7 0x24400085d9073e 0x2e45a08591005a))) (q (q (w 0x6740b9809b1032 0x2eca04dc0910002 0x1cfc32488930426 0x20040f2871f0a7a) (w 0x1d3c4bc85110ad6 0x15141e883d707b2 0x240c2eb8a6b03da 0x13943f3834d01a2)) (q (w 0x24401685bd0136 0x16446e7880082e7 0xb4048833b069e 0xf442cd850e8363) (w 0x22c44bf8a6b057a 0xeac35086c3015e 0x372c2268d748427 0x84c0c880ef099e)))) (q (q (q (w 0x373c449859113d2 0x3d42ec82070b12 0x151400084710f52 0x5cc40c81b10bae) (w 0x16f404d84e50fce 0x32ba109c02d0122 0x175c10988010966 0x1f9c0b988190362)) (q (w 0x16f4048809b09ca 0x37bc0f44173805a 0xb400085d9073e 0x26c3f38173111a) (w 0x234462a409b8122 0x2844159888482e7 0x443a87a710c6 0x24404d882f06c6))) (q (q (w 0x24600287328003 0x1fba021c0430c31 0x25c035409b800e 0xad412189f8812f) (w 0x7a62a08c088363 0x25ba066c0cd1c01 0x18744a5421383fa 0x7f4685872484cb)) (q (w 0x41a14fce0b04ff 0x38c26441078c56 0x16c42d78264854b 0xace6a286c284cb) (w 0xad63f484a9111d 0x78e0f7821b03c5 0x16120f7c1fd0469 0x290214bc541052e))))) (q (q (q (q (w 0x10942e883098a7a 0x20c21b1c5ef06bb 0x17d41b1436586b2 0x20fc1ac882a86cf) (w 0x11f422684fa873b 0x129c2b385ce87cb 0x12a61c782ea8883 0x16a2259c7250a21)) (q (w 0x13162fd847d060e 0x207a263c1c7151d 0xd8a287c2a70552 0x157619d8363871e) (w 0xfda2bdc3e307e5 0xbc42f985250a42 0x176e4a183a48a43 0x239416f85990cc5))) (q (q (w 0x183e36086c311a2 0x18560b1809502bd 0x17c2315c5e91c1d 0x230a324c38f12a6) (w 0x17ec61942a5854a 0x29941028c948caf 0x9220faca6503ea 0x106c135826f03be)) (q (w 0x15642e385c104ca 0x31cc61e4205890e 0xafc059804284cb 0x171c2cc84950dc6) (w 0x35aa021c4870b82 0x2ec021426b91a2 0x16c445888e5057e 0x30f450c86c30b32)))) (q (q (q (w 0x22bc6cf40438ab2 0x17bc54e85831a2a 0x19663d483a106ae 0x31a468a83951539) (w 0x19640c884711b3e 0x231c3628a071126 0x164446286a5116e 0x17dc45d855d0a8a)) (q (w 0x157610384b10f52 0x19661038d3b19dd 0x23444728df90b81 0x19f61d286c10d86) (w 0x2212350c46d1109 0x1aae41785911aee 0x1abe05c8c2b1109 0xe4c266835d0bd9))) (q (q (w 0x17d419a8c2506ce 0x266447888ee86bb 0x8fc324877c86cf 0xb14352869b04ce) (w 0x174c2a28351040e 0x20041cf84a31176 0x2c6459446499032 0x11545e746b385ee)) (q (w 0x115617b8b2903ca 0xd6453e88e71255 0x29e45548cda8dd7 0xd5c1ac85910662) (w 0x1d164a9877c8dff 0x230a283c50711dd 0x11b408144c98992 0x38c23684c88e9f)))))) (q (q (q (q (q (w 0xe0018cda8993 0x1dfe6dc8d4f1731 0x8121b1c33906c5 0x69c34781f512ee) (w 0xe8c1d5819706c2 0xc9a0cbca271b7a 0xbcc17541a792a6 0x81659a85f283eb)) (q (w 0x1e6e0e681b90359 0x215a0bac1750ea5 0xe3c1bc889d0002 0x20fe0f282ea9023) (w 0x3602421c44d1a3d 0x21ae03d839702fa 0x2c2f983db1b39 0x1dc1cb818110d6))) (q (q (w 0xb945d8822e87b7 0x21ee09d816290d7 0x200444c85b302d5 0x21543e5888d0b22) (w 0x1c041a480cc9103 0xd3443d40cd9ac6 0x2a3c04a88810962 0x29ac664817f071e)) (q (w 0x43c01f847701a2 0x30fc2924095819a 0x34453583e3012a 0x148204ac10f011a) (w 0x133429980a10132 0x76404c80a107ee 0x11dc0688a6b1992 0x25604a810f011a)))) (q (q (q (w 0x2d72050c4b10c21 0x175c0b181e504ea 0x284308834d1206 0x60453882f10be2) (w 0x29ac664817d02f6 0x2842f840cd81a2 0x56426689c10143 0x3324066809508c2)) (q (w 0x184204ac0d114d6 0x118425881591382 0x3360688a6b1992 0x18420bdc5b31911) (w 0x114409d8615069a 0x334087847703b2 0x29ac1cb838f1992 0x21ac17840cd81a2))) (q (q (w 0xf6c0ad8a35030e 0x76603d839713d2 0x2202050c4a50141 0x76426680a1071e) (w 0x834520802708a2 0x12bc25284b11992 0x3444818d911382 0x3444e0897914a2)) (q (w 0x7646b1888083b3 0x2841c78d910962 0x3444e084a5099a 0x9c4cb41d99992) (w 0x61c0c5815b05e2 0x1dc1cb80a10302 0x3444e08cc903b2 0xbdc66e40a19206))))) (q (q (q (q (w 0x8ba0c0c9790016 0x9720c5cbe71b5a 0x2ca40c58ac50456 0x2c6c01181230ad2) (w 0x22020c5c2f7179e 0x76616a80230246 0x8be17a82650f95 0x2234400889903b2)) (q (w 0x62e0c0818b10aa 0x20fc4408daf151d 0x200444c822f05aa 0x62c0048855111a) (w 0xd240ac84511482 0x129425780a10666 0x344664848d0962 0x20fc0f3862a83b3))) (q (q (w 0x76417b8bcf12c2 0x123466480d10316 0xd2419984a50962 0x290422880a102b2) (w 0x28d40ae40a1895e 0x336066809482bb 0x344211842702ca 0x2844e2834d0bae)) (q (w 0x4ec0138e068317 0x27120ecc15f02ca 0x14fc3ab81d9019a 0x62c2eb8a410aca) (w 0x344050834d1206 0x2a3c09d8614819b 0x240f282f1072e 0x234066802b0422)))) (q (q (q (w 0x159429f875703b2 0x240c2eb818b1482 0xbd405080d1069a 0xbc42638880819b) (w 0x307c63e81e51b4e 0x13bc2f7418b8f52 0x2a3c178829b0be6 0x5ac44681c7115e)) (q (w 0x30d42c888010b66 0x2154046818b1202 0x1f2c44c87a91992 0x23606682f705ea) (w 0x99c33183170b21 0x1a743b083330746 0x1c9438f81650d96 0x7f41098ca500aa))) (q (q (w 0x358c63e8c348317 0x2340a7818b1002 0x1ea405080d107a2 0xbdc66488551132) (w 0xe5c09d408d819a 0x2c0f28da705e2 0x57c0b28183004e 0x3440468a6a8317)) (q (w 0x22041c7809483b3 0x3324163818b03b2 0x2346b987a905ea 0xbdc06680a101a2) (w 0x5ac535888c812b 0x25448085910b66 0x3440468d731002 0x33442a88990f96))))))) (q (q (q (q (q (q (w 0x23617a82f71992 0xb940f5853f04c1 0x36bc0774095872a 0xe5c54782ef08a6) (w 0x34416a883f03ca 0xd24108808d19ba 0x23416a802b05a6 0x57408c40cd81a2)) (q (w 0x29ac440410f821e 0x8c013810f08ee 0xd341998cc90422 0x33423082d30692) (w 0x34404682d50142 0x20042d98d348233 0x43c02a88990b22 0xbbc594811108f6))) (q (q (w 0x334230811903ca 0xb54199834d0692 0x344050808d05a6 0x2861ac8bae811b) (w 0x47a066c1fd0fe5 0x157c510410f9a0e 0x1fcc31788348223 0x180c3f9411990ae)) (q (w 0x213a08fc0011002 0x23fa0aec19f04b6 0x235c46885750442 0x62e56f85d082d7) (w 0x2bd4466824104cd 0x17143b3866f0d3a 0x12640ecc55f0b66 0x2b430c4213833e)))) (q (q (q (w 0x1d6c02c805b0286 0x260c2cd86e30dd2 0x5142b985790232 0x1e3c425884917ca) (w 0x16cc3f983130aaa 0x2b642b849b0926 0x13d44a584b70ca1 0x1640c88193027e)) (q (w 0x7643b2843d0822 0x298c4c185730af2 0x21645f280ad0232 0x214442a865708e6) (w 0x212442b85b30426 0x15543de878f1096 0x214a056c7f30626 0x214a08cca071906))) (q (q (w 0x11dc57f8c1d1262 0x1c7c39f858d0ade 0x2b42aa88550232 0x76c10581e50fe6) (w 0x3443ec80290f22 0x7b405780cb0596 0x2b44928834815b 0x1e4416681e701a2)) (q (w 0x215a056c4590052 0x46656f8c5f18ea 0x2ae209fcc2b109d 0x5162368143897e) (w 0xdb418c82830bc5 0x8be23d8c1c83b3 0x1f6212ec12b0c25 0x369a132c0b90962))))) (q (q (q (q (w 0x290213ac77d1a22 0x12c4679429b87ae 0xc6c0b885e48597 0x1ad44e1417186de) (w 0x59218bc2af0d76 0x22a1b6c33f01a2 0x12fc23443db82d2 0x114661c84f287ef)) (q (w 0xaf4057859b1475 0x1c3da4453858a 0x36c1588d48898f 0x22a411188ab01be) (w 0x235c3308d8905ba 0x13be36086c511a2 0x148618f82970bdd 0x234447289ed05b9))) (q (q (w 0xb761d186c10d86 0x16fa292c6d30dd9 0x1f622a5c5af0a96 0x16cc24c8835199a) (w 0x2142308c5c10b8e 0x280c30888591962 0x8bc41381ac8c23 0x384442946158606)) (q (w 0x1c7c16a81ed197e 0xc0c2a886110ec2 0x184630a88570196 0x8c230acb971b11) (w 0x31bc5f4462b981a 0x1c7c46888d70ec2 0x13f42a88cbf0e36 0x19c633885c48ca3)))) (q (q (q (w 0x1f6235dc92104b5 0x338c62446ed8666 0x267c41a475789fa 0xb1415480b904ca) (w 0x281c5a34827857a 0x26dc41386a5118e 0x21ae3f982070bea 0x208243dc1f90469)) (q (w 0x2b12440c80b0f42 0x16e45d648a98a8a 0x15dc10f851c9157 0x23362b78204915b) (w 0x12a407682170a32 0x370a46fc38f13a2 0x239e3858d250b36 0x2e441a833b0fb1))) (q (q (w 0x23ae15e82c50552 0x19fa478c6031379 0x105c11283d50daa 0x35c413785110502) (w 0x15540f78ba11726 0x36c68048ff840e 0x2cc3678679044a 0xd420b861307aa)) (q (w 0x9bc20b851081b7 0x356c44b45618ac2 0x2074423889b15ae 0x21644b589688cf3) (w 0x30943008a5c921b 0x269a489c4711136 0x9845208073088e 0x98625184710a7e)))))) (q (q (q (q (q (w 0xff41fa852307c5 0x26fc22389a70132 0x26455845238842 0xe6427681d31aba) (w 0x17bc2f68abd031a 0x307425185f7181a 0x1f9a48ec00908e2 0x2472355c7cb0d56)) (q (w 0x148c520853d08b6 0x128c2fb88bb03d6 0x3074130897908e2 0xd2c19a82c9059a) (w 0x17dc45d85d312d2 0x32c06880d31226 0xfd2130c4a308e2 0x26459683fd0a3e))) (q (q (w 0x26fc22381d300e6 0x132c29e8a410842 0x128c23885f10bde 0x1b5a0e9c5f71176) (w 0xb361ea82490d2a 0x2e4c2a6828101b6 0x9bc67785110ac2 0x231c48f81fb04ce)) (q (w 0xb1435286290d36 0x2bc40c87cb040e 0x30742fb88bb0a8a 0x11c460e885508e2) (w 0x116e3c687f281b7 0x11062fb84411b45 0x110460e80db1001 0x36e23885f71176)))) (q (q (q (w 0x1ffa0e9c8bf03a5 0x20045bc8201147e 0x23fa291c5f70fda 0x74c2e946959892) (w 0x17dc45d84410946 0x231c34a41d3898a 0xb1435286290d36 0x33c44cd82d90402)) (q (w 0x290429e8c29012a 0x74c4ea81571b3e 0x36c29184c5041e 0x151425185d30882) (w 0x55e05785f71176 0xc2c40c855d0c91 0x1514057852302ae 0x36c2fb88bb0882))) (q (q (w 0x1ef4435885481b7 0x11042a280db1016 0x36e23885f71176 0xedc1d68d9f080d) (w 0x36a0e9c65702af 0x17dc45d85d302ae 0x2a8445d41578946 0x23041f1430b8bee)) (q (w 0x140108c4707ea 0x111c1dc81d101aa 0x174c2388421137e 0xee66c384a30bee) (w 0xe1c1d78a0f1579 0x55c1dc8a410616 0x174c23880db1b0e 0x17ba06dc4a30bee))))) (q (q (q (q (w 0x13ec226896512a2 0x11c40e784a30bee 0x55c1d685ee82af 0x73c6cf8a410a7a) (w 0x128c2fb88bb0ba6 0x34246d487a482af 0x1e0401e878507ce 0x1df4550837d0f12)) (q (w 0x13ec27b844d12a6 0xdf2185c53d0a7e 0x73460e8aa10f52 0xc2e2fb830b022a) (w 0xf8c28f837d0bdd 0x44c1fa83fd007e 0x10844df8447039a 0x55c1a8830b1482))) (q (q (w 0x174c22080db018a 0x128c23885f71176 0x26fc223845081b7 0x133a0abc4a308e2) (w 0x13dc4a98bbb031a 0x19e468d8b390322 0x55c5208565100a 0x2bc25188bb0a8a)) (q (w 0x98406d8859103a 0x180444d415788e2 0x98406d81570617 0x225c526889a82af) (w 0xb0c35288c719de 0x211c40282a9040e 0x18142e9832f068a 0x98406d881d02ae)))) (q (q (q (w 0x36e2518471015e 0x7ac10b827f0a21 0x201440e8207041e 0x13441cf890d02af) (w 0x29fc44d426187a2 0x1fac0ce8cfc84ff 0x360c4e388330f9e 0x226c27f8c250c02)) (q (w 0x21640ab827f112e 0x15142b2853f04c2 0xf5c52083d90e06 0x36c251846107a2) (w 0xc2c45d415788e2 0xe54634415782ae 0x2a130c8bf19ba 0xb5466e847f09f2))) (q (q (w 0x9fe238846107b2 0x224c08783ef0a51 0x20044178bf30d56 0x7ac1638c1d10aa) (w 0xe6403c82990016 0x11c4251846107b2 0x25214cc34d066a 0xe540c0827f058e)) (q (w 0xf644b483350532 0x14fc22085450ba6 0x14f42f684cb0bde 0x11841eb8a411176) (w 0x2562fb84a308e2 0x1e146d48d5b0e19 0x31a41728009007e 0xe3c1ca82610b22)))))))) (q (q (q (q (q (q (w 0x34243864261917e 0x1c04396803d1b52 0x9fe005897112ea 0x46c1078c790375) (w 0x11844db84c507de 0xa6600484710946 0x83c34f810b03d5 0x2004103882f14ca)) (q (w 0xf6413f82991032 0xd5c23884a308c2 0xebc3d48abc8217 0x3cc08581d3070e) (w 0x17bc265809504c2 0x110429f853d0bda 0x17dc45d85d30a8a 0xf641eb8a4102ae))) (q (q (w 0x11c425180db08c2 0x36e07189ea812b 0x36c3e58051010d 0x23e442187e7110a) (w 0x20643d4882f12a2 0xe241c3835708e2 0x36e3d087c8810f 0x23d4441826b0d3d)) (q (w 0x36e06d810b8f42 0x20b441885511a71 0x1ab206dc50f01b6 0xabc514848d19ce) (w 0x205c55e85b30aa2 0x36c3c2881b100e 0x195c5bc8c4f0762 0xdfc1c38591010e)))) (q (q (q (w 0x21e1ab84710bfe 0x215440c814f0e39 0x220442940db9132 0x55c2a8871c82af) (w 0x22520e9c35702af 0xd5c0e988310f42 0xe440dd8abc83a7 0x288c16e8809091a)) (q (w 0x201c40b85510442 0x74c3c2881b1016 0x36c26285fb08e2 0x17ec5bc808706ae) (w 0x254043835701b6 0x5941ec8096810f 0x29ac6cf8c97078a 0x25e0e484a5065a))) (q (q (w 0x36e2ff85410bdd 0x17fc2f884cb1829 0x17fc6cf8d1501b6 0x1a7c4688ad081b7) (w 0x19c05c8893057e 0x73c47c87cb1182 0x21c04b87e701b6 0x20bc15387a90bfe)) (q (w 0x1e5444940979032 0x123423088c107a2 0x1d8444c814f0b8a 0x23bc35288b7118e) (w 0x23e43e587e70172 0x17fc23881cf0392 0x22642d988190f52 0x2af4246867081b7))))) (q (q (q (q (w 0x13f42d982a708e2 0x2a74449814f17d6 0x164406d8d9f1a2a 0x20643d4882f012e) (w 0x17fc04a80871132 0xa6c4768460812f 0x143c15e40db88e2 0x201c3288bc883a7)) (q (w 0x383444a42619036 0x235c3b089991062 0x9840e9869f116e 0x2c2c881eb03da) (w 0x15bc6bd804d182a 0x115c56b85ef052e 0x2af4040848d09d2 0x17c447c82310996))) (q (q (w 0x2b5c23880db17d6 0x154465a404d8bfe 0x1eb43c487a503a7 0x2b5c02682318f0a) (w 0x21c2ff80970b46 0x115c1fa404d812a 0x132c55e8db109d2 0x36c5f585f10376)) (q (w 0x13141f1823108e2 0x27c4473409795ae 0x36e44c814f1032 0x17ec06d4097812e) (w 0x13404a8087012e 0x11841e88cf8809b 0x25e1f183fa810f 0xa9c03381010082)))) (q (q (q (w 0x25a080c819105e 0x4043e5409788e2 0x40605781910226 0x40427d845f0af5) (w 0x215204bc471012e 0xdf44a885910a0e 0x2af2080c7a906ae 0x44e2f88beb09d2)) (q (w 0x20643d480af0202 0x111c2388d15089a 0x4060268533012e 0x8c668a85810bd9) (w 0x1f9c46188b71809 0x23e445787cb10aa 0x40427682310376 0x2bc2998097088e))) (q (q (w 0x206441787a9009a 0x121441b894a812f 0x2b42080cc811502 0xe8a0ddc7cb00ce) (w 0x986080823186c2 0x36f40dd80c50fce 0x22dc46886c50ec2 0x17fc42a88c30d3e)) (q (w 0x1340578893012e 0x21d43d388631132 0x206441782a7012a 0x6ee6de8260812f) (w 0x34544df88c111f1 0x1ea42388a9d1b6a 0x22a42e242618bfe 0xc642468db5047e)))))) (q (w 0x7442c88ac30b66 0xd5c4a8837f089a 0x1d840dd885504c2 0x1a7c45b86b70d8a) (w 0x1ea405784711186 0xa9c43a87a710c6 0x1bb905e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040449),(1,56826413419417789363560582),(3,102815948365981),(7,23576857594766550171230217),(8,1144037463540572213),(9,19864535045),(22,16912474177),(27,196819494387719),(33,2535541384400568912232851265757190),(36,1188963496839159812),(37,7969822190145161535621),(38,9408852887575668621438),(41,16980484269),(43,7969849226587675009158),(48,25942680003083386629978382538154258800297690316804),(51,136343133036567),(54,14942214005766452543494),(58,140754468380829),(62,1139511323186667673),(63,69827377422389),(64,95668115996806),(67,990910675210444853),(69,237708063293524588113074257929),(70,140200014946461),(72,89070643503128),(74,16980385918),(75,77078171621444791393747070),(77,6899902028320287932460),(78,8523849831),(80,1396172513696243767),(81,1787942247279435780),(82,4685909891718998056985),(84,1945606721976852550),(85,209460656513044),(86,864790645331632192),(95,170980635344932),(97,76773578762594728556044414),(99,9371761230047717007486),(102,105564659515429),(109,16913465524),(112,1764762774112797123438590556241924),(115,1153060609472299181),(116,140754468815036),(117,29319698144463385218441247),(119,10604445847),(120,12215058583),(121,12215107735),(125,16711630906),(128,63144820480365258807557029473636556806),(130,193138595433860469253046665220),(131,3246798111352585109512),(132,10330573015638689914885),(133,1035862002847096857),(135,7969822202239789465736),(136,1711563579859509284),(137,5192928278987557082555759423914118),(139,12617996333166656741407),(140,14020683058025576792128),(143,1157564203998896172),(150,27649302581),(154,3501383072076922303766703468608220092350824471),(159,693304454018111067058216312852),(161,103367843486943064868970521),(162,12618144956902162227225),(167,16913465453),(170,136350314733717),(171,69520318997319578630471733),(174,871567820782159110197280481305),(181,1860056472005042198),(182,15237582596125317390363),(184,115464000900499602628034591),(185,15238127531680229376025),(186,11437409201753074081823),(188,130869688240410236721250326),(189,68726389432365),(192,100617461973124),(193,10403119255),(194,136904701165679),(196,8486344542155005001830),(197,9335174027359237701696),(203,517282369375152200151507225993072777306118),(208,119686534126683053747314694),(211,1004407183059009692),(214,139653010686105),(215,1582186419313723367543556622385158),(216,11585127269531094720547),(217,783714856385847430),(220,869290396399902854),(221,5172628537014429444037957367799837),(233,68726389399605),(236,115464000900499602628034607),(241,1860043274912636963),(244,131403183644839),(247,19864592422),(248,1121499673456255129),(250,869299193969549478),(253,162730741014533),(258,9482775008696860131486),(260,1387137825643855877),(263,12081004709),(265,1393928617427841014497103331912554131834961926),(266,7121289991998451941527),(273,1612345298024587311),(274,10847144912193109418018),(278,252563344060155608334577418256),(279,1148557009912004761),(280,175926222970911),(281,3984933617465307611153),(297,1058441031329284259),(300,563017029805178933),(301,106390158035981836828803097),(302,188187742118635093167718842372),(306,76472712416232191306178581),(313,69827377815588),(314,9408875408322785919126),(316,9335110950025614958756),(318,35737684910105),(325,292763114984939545),(329,12215214247),(331,16040902827),(333,1917125),(335,68726389317670),(336,77078208348275562740187270),(338,26599578012717786016718868),(345,1445724206037114900),(346,9298154421375527026716),(349,26598323611591230288461832),(357,139104060137629),(358,262466260464985212474892763140),(388,16040960204),(395,130872271239493598526791735),(430,1148557009912029365),(433,9445881522745041674413),(434,9297978736455878959163),(435,563000534916046868),(438,8117436686676826235020),(442,2555776748051376657561661292544006),(443,2555776747748960717202868393869318),(445,869299743993495686),(446,1148522920890466438),(448,869299743725060230),(462,8264979114614571147327),(474,1121502422638190758),(479,58337570702943275355152518),(490,178125984538628),(493,237708063920772435063622270985),(495,21878194247),(496,21878325319),(498,9445854485756329066641),(500,130857387630758),(507,103367843486943064869093398),(511,14942340130748496445506),(512,14648101939498054819846),(514,93091900282784214688235540),(518,12986944728738331992096),(519,1657509388208570384),(521,195719311499300),(528,140754468577477),(530,140754468577468),(532,129757473251468),(533,10604470301),(538,25703145525),(539,68727664500789),(540,196821105041463),(541,106115490029721),(546,1513262256791060496),(551,123159329734800),(553,107605762130962074158145572),(554,9187455930443958083736),(557,1139541010738053164),(578,208915598516253),(579,208915598762029),(581,15643388465343460237338),(587,61662301196849937130192940),(590,262472305979671133941301526556),(596,1148520721666203814),(601,237501759914020),(604,2150175607069896720337866078683142),(611,6899816456628497383448),(612,29319661106850701659807764),(614,15034212510),(615,17047478430),(618,115154870340786686196981849),(619,106115221594269),(626,136354273919004),(631,6510908518369842662049090153611270),(632,9482567811772752035991),(636,828762947824410776),(642,1612345296145399843),(647,102266795630643),(656,9445881510100859322555),(658,2761029),(661,1144051209113960601),(667,869295895300251796),(677,208915598762076),(678,23891632173),(679,12986944728738331500553),(685,1351122222429011997),(688,1603446399255814180),(689,1139531665762648237),(692,16913375404),(694,4685950429615417294919),(702,13503584176538450182190),(706,131407344877742),(707,139654017663150),(708,69825901010989),(712,1523770),(718,188574432247858),(720,4612122918173140279321),(721,140754200363233),(742,218258158952452),(749,29319919527920163474620448),(773,34088551882790),(775,1445724204023865366),(776,1121501872479477824),(777,2804215866271046090756),(778,93701196901648254106001430),(779,14499438098204019703812),(780,14647012050793696116740),(781,25942680000359466078481550488527759928556655788036),(782,175926222725137),(783,14610172612439680614406),(784,15089733908562725355524),(785,15089787958356128956422),(786,20737171488),(787,1391681011582730276),(788,3481897),(789,1153061707775918247),(790,3547417),(791,208915598368813),(794,3252489),(795,3318025),(796,14648160486293210636294),(797,1582216129874555527191914881269764),(798,30240126844948),(800,3350797),(801,14351918195407746891782),(802,14462598659850004201478),(803,1932097568133750796),(805,15827531609519291531283),(806,7261375016049396599701193009266694),(807,126940679326662691903455254),(809,15938536370522813063194),(810,15237560095721850101786),(811,140204444491960),(812,56628808687661),(814,3449113),(815,869290396399935622),(816,3449129),(817,25502392442),(818,195721459154989),(820,3416349),(822,3514653),(823,3547421),(825,237502699683890),(826,869299193969320086),(827,3481959),(830,37782916652445147303510038),(834,35736544083976),(835,238718270591762452),(836,1139547610493231285),(837,3547433),(838,3186987),(839,3219755),(843,3416365),(845,3481901),(846,3547437),(848,136345952133145),(849,4686035995256739479588),(852,3547445),(855,84633957394964006148743193),(857,633902378322629610597353013400),(858,3547447),(859,3383611),(861,2576106208444534865832577618616342),(862,732889520465330721990134472710),(863,69827377815597),(869,3547457),(870,3187055),(872,3219781),(873,3252549),(874,3318085),(877,3252551),(879,262472608100405034159400132612),(880,14499618272979467206722),(881,14610298737421724516418),(882,9335174027361385980077),(883,3481969),(884,15053020595190753755202),(885,4612122903329330618397),(886,7084401007450525270044),(888,3383639),(890,13023824702788266934294),(892,114857140193218324866244716),(895,54710276649675484190728247),(897,139648849444990),(898,89070911914012),(900,1153058408905482393),(901,563009330606391332),(902,126454709911654),(906,3514721),(907,10872717398),(911,3449189),(912,4612235514212950507556),(915,4058770141607283523654),(917,3449191),(918,100066430844982),(919,38387195238941208669896726),(921,89070643478552),(922,208915733127260),(928,138549337817212),(929,123156175028320),(930,9408843883125394456732),(932,563017030208028722),(933,229256362475570),(934,6899906537417474179206),(935,84628386433205103327625236),(936,1396149973036736550),(937,1396149973036736534),(938,119697676230353639839383581),(939,495455339551440949),(940,126455917625381),(942,25569009726),(943,59380540563492),(948,1116995522865111084),(949,14647012061241271173124),(953,1603450796698411044),(959,5192928284428608588424243903307828),(965,120960775823493),(968,105563988983872),(972,1139516821349032106),(973,9371729704300569567366),(976,56629010030645),(993,30830228135087779023470596),(1007,128656551936028),(1020,1139540462862295213),(1032,1135012122008674428),(1043,762648444787166813218459123737),(1051,175926222757905),(1053,1139547610761666747),(1054,140754468741229),(1055,855785096552423587),(1062,495439943838449696),(1069,1153060609472299036),(1079,139103926198300),(1081,1135035763789889564),(1083,128657692524572),(1085,162731278049318),(1087,1035927430970384486),(1103,175926223003703),(1104,106389051204313617468227613),(1105,12986944725439058542621),(1106,12618009843965538787359),(1107,12618009843414642122777),(1109,1720444884026351671),(1110,196819494158383),(1112,3416373),(1113,1860020734655873046),(1114,208915598770235),(1115,3449141),(1116,1153060608667033781),(1118,2150158270771006118228631549427716),(1119,77076068507949713904205980),(1120,1153061707843117231),(1121,169328482099220),(1122,169328750534692),(1123,3481957),(1124,2924853),(1125,1058449279075852442),(1126,9482775008693638643823),(1127,1139547610493231288),(1128,3383607),(1129,3210026235240525332505),(1130,3800322047248498573344),(1131,3383655),(1132,2941285),(1133,495455339551318061),(1134,162731277991944),(1135,59488166022067806359470317770195656802),(1136,140754199969945),(1137,140754199961753),(1138,3416445),(1139,68726724927524),(1140,1630311),(1141,762647535842285814455130685465),(1143,169328750534676),(1144,139104932602013),(1145,1441205211435089945),(1146,20669980725),(1147,140754199945369),(1148,1013416030708703366),(1149,169328347856941),(1150,106390084249006641569333277),(1152,102816485245085),(1153,103366241058973),(1154,227057339220018),(1155,169328750534701),(1156,101167217803417),(1157,68726389399588),(1159,24696963117),(1160,3449175),(1162,163284053950500),(1163,1148554808674230453),(1164,139104060145821),(1165,175926222757913),(1167,19864657958),(1169,15237582615368985927702),(1170,103366643761308),(1171,3383679),(1172,8486322028003010707492),(1174,1139516820946329753),(1175,5192913411011999348847916925296774),(1177,139103925928109),(1179,309521886043776935682948923472),(1181,14648101939498054787078),(1183,136904768422041),(1184,136904768397465),(1186,4686022490508191580210),(1187,140754468438173),(1188,29058670624),(1189,2150158270771006118235229424582662),(1190,911156513711635655143947747334),(1191,14093884496543291498551),(1192,1148524020670529670),(1193,14966554779),(1194,69826236964900),(1195,1337599329254555670),(1196,314473645795076575262272897056),(1197,314473646274705433077383626832),(1198,463906499706937376),(1199,945881095376780156388046528541),(1200,1153058408301519029),(1201,1157524068602740788),(1203,990910678432129177),(1204,1153060607593291957),(1206,24092983404),(1207,562987339836850188),(1208,94568872706092),(1209,102816686710941),(1210,98966919217204),(1211,2531629),(1212,16644325508),(1214,66497856833785376866992273),(1215,3416421),(1216,3023205),(1217,4612235516958575198220),(1218,1860056471669530677),(1219,1582191373794443236556237485244420),(1220,7969822202789545296020),(1221,144294678971646624732147990875790345551876),(1222,1139547609419489464),(1223,1387138925356941332),(1224,8560298175278307475592),(1226,869292046472691846),(1228,208915598639163),(1229,729669461498568728),(1233,1441187618846335008),(1234,2576170576490284032236265043787782),(1236,534845714311278596982515622036),(1237,846776247359135892),(1238,1139510223138218132),(1240,196266382622740),(1242,9187307297360724541576),(1243,1148557009912398040),(1244,869297544769233046),(1245,3137917),(1246,140754468479133),(1248,1121499673590669460),(1250,1153060607593193629),(1251,1139547610023370909),(1253,7969714102104837243016),(1254,720662262310944904),(1255,208915598639149),(1256,1148520721666203798),(1257,1153060607593242781),(1258,140754468429981),(1259,14093884496543493054526),(1260,1148557009912299708),(1261,140754468315293),(1263,9445872497398206865458),(1264,846779546565206189),(1265,1144053404110143532),(1266,1657394489109307472),(1267,139104932602009),(1271,1396185707433091094),(1272,16644472869),(1273,196266382737444),(1276,11585127269531094761514),(1277,196819964190758),(1278,1144053402029096988),(1279,1144045712897966267),(1280,837765198806908986),(1281,208915733127276),(1282,202317388062737),(1283,195720318345252),(1285,14352044320389790793794),(1289,8523265057397478129798),(1290,139104865829085),(1291,193138595433914521245473513481),(1292,4612235516962065096729),(1294,9298023798844257222720),(1295,162734633574436),(1296,1711563579860025380),(1297,563009331411771447),(1298,195720318058549),(1301,9335110950025413558412),(1302,14021128846213328371748),(1303,26598766387492194846162952),(1304,57729454806307085616332820),(1305,3514649),(1307,1153058408905498777),(1312,1917132),(1316,1157562001888608352),(1317,233653133565988),(1318,140754200355032),(1319,1445712109395959858),(1320,103366442524829),(1321,463899902033109012),(1322,103366442524825),(1323,140754200043673),(1324,196821105041478),(1325,26598544986030913685192712),(1327,11437373172956055093273),(1328,68726725247056),(1329,68727664902224),(1330,169328482099236),(1332,563009333223645220),(1334,1396146124611698710),(1335,3246919708542524112904),(1337,100615380787239),(1338,19864657928),(1339,549495783549231154),(1340,842272647731773588),(1341,1711437685778554909),(1342,1711436584387567645),(1344,208915598630941),(1345,10805747849),(1346,1720444885033271358),(1347,12618009845614873600070),(1348,1387141124380196884),(1349,131403183644834),(1350,1153061707239088311),(1351,1148522920622030982),(1352,169328482099245),(1353,563009333223661604),(1355,69518990471395075005276185),(1356,1396172513494884405),(1357,9445877019145481330814),(1358,1153061708111863998),(1359,8117414157133615825029),(1361,1058450378654703789),(1363,38388006895661207014055961),(1364,855787295844180131),(1365,15533545678125857538068),(1366,195720317919268),(1367,1351173903703449636),(1369,973114565064546966433114931204),(1370,11437733474670140080153),(1371,314470320990737138909272211462),(1373,196821105041446),(1375,1148548761762881719),(1376,8301904123014868467848),(1380,12215083159),(1381,1139547607875887252),(1383,97318457409695),(1385,3023145),(1386,1139547609687924917),(1387,17181909223),(1388,6287740115727710018378522503020548),(1389,864726316518416407),(1390,106179065807071620372715647736749119029252),(1392,1135044010932404326),(1393,6287861437478485036459087106277380),(1394,3800308532600990122020),(1395,2251510887994791519974630409420804),(1396,262472608100405034160608231430),(1397,846777897163530403),(1398,292768064196722733),(1399,136350516134029),(1400,572024226576744495),(1401,1157564209166270528),(1402,11068532857726914764817),(1403,1333086382838718469),(1404,381130874041596086948024738761329390813188),(1405,10330613578821393350673),(1406,2576128492272046993798200480104454),(1407,136905171460262),(1409,459406197741830160),(1412,61147063939550162173252010535131791366),(1413,21542428725),(1414,24698019948),(1415,28523225196),(1416,1914170596235133036),(1417,76472675527300427052908684),(1418,12482699315),(1419,1121499673590669476),(1422,14093884482798926413883),(1423,60480052174893),(1426,1139541010067857462),(1427,1008892082800304153),(1428,101167352037528),(1429,1860056473280430127),(1431,195720318304301),(1432,128656552132660),(1433,1022608598670229541839668994103),(1436,292763115857379348),(1437,2941237),(1438,16980459741),(1439,1022608598670229541841816715351),(1441,292766414929133588),(1442,1139539363417817152),(1443,1121524413205626944),(1444,128656552230976),(1445,1153058409375342775),(1446,147889414774788),(1447,1157562006384918624),(1448,3345258796717500485362797743508487703615373316),(1449,94905178111042243969392659),(1450,140754602025023),(1451,1139514622123343916),(1453,1333196347156520996),(1455,1720444883153936415),(1456,24697102443),(1457,23891632164),(1458,1720444884832018526),(1459,3023157),(1460,20737540204),(1461,56628406009901),(1462,3578961116714582089748),(1463,1135006623510863996),(1466,1783485381862867010),(1467,37222765357876624705280241754222755976),(1469,210015244214319),(1470,851283146057941036),(1471,1720444884831445023),(1472,1585320401054588960),(1473,1139514621720625180),(1474,3014735),(1475,386269332112014665571836854288),(1476,869298094457921684),(1477,1134975279509479447),(1478,107605392691590576122208299),(1479,136904298733752),(1480,869295345544568996),(1481,23891640355),(1482,118479416146543790589607942),(1485,104465954168855),(1486,138554170245244),(1487,1396148323769114649),(1488,19864428549),(1490,162731412267043),(1491,983013854138461361278688575494),(1492,3800322045599230959641),(1493,869298644078395420),(1498,11031504262140027600902),(1500,29924234800717893378031620),(1502,106390158035981287140098077),(1503,1720444884026638427),(1504,195720318378052),(1506,563003284097818649),(1507,69825901060151),(1508,1121524412400320564),(1509,4685909891718796730393),(1510,85837127659277656353087508),(1511,1121496924677243028),(1513,68727664672813),(1514,4612235516959112183844),(1515,1008905833206161504),(1516,14093884496544365551703),(1517,23958888570),(1518,68727664820269),(1519,75264192533137351372439604),(1520,2892057),(1521,68727664918636),(1522,69827377873004),(1524,886458769325233850864508526642),(1525,1153061708111528111),(1526,7121294495048188510236),(1527,563009333223759904),(1528,572025879065755686),(1529,59380540563501),(1530,195720318345261),(1531,6912663597),(1532,1058448727910678691),(1533,4685936919363606429718),(1534,1153058408301600949),(1537,68726859513924),(1539,1153058408301600951),(1540,128654404575399),(1541,26307379271),(1544,96722035391356630511132681),(1545,1441205211435032607),(1547,8523669549),(1550,1148557009912266936),(1551,136351589965989),(1552,76473745564588279843954836),(1553,4686022493257306218583),(1555,118753497489429),(1556,1148557009912447166),(1557,84628386433217747979804692),(1558,487301465229098890224713613853530280558596),(1559,495452590436909126),(1560,124831036756650737984266290),(1562,99517413490845),(1563,35737148063752),(1565,169328347684889),(1566,175928370536473),(1568,436884901674262557),(1569,140754603065568),(1570,12618469214426132832278),(1572,195720318345269),(1573,68725651284000),(1574,851283146057285660),(1575,140204444229785),(1576,3578961113414906388500),(1577,4612122917624928198726),(1580,23891640387),(1581,169328347652115),(1583,1157562001888378944),(1584,29058670654),(1586,563009333559304221),(1587,175928370536465),(1588,633902377437140877204492886150),(1589,139104060022941),(1590,1121496923670519958),(1592,196271215050844),(1594,25502408829),(1597,106390084249006641569308697),(1598,108312969625734),(1600,25502392427),(1603,14021128846213328371780),(1604,68727664861229),(1605,140754200043703),(1606,1603450799382765604),(1607,17181909176),(1608,8389042184),(1609,195721459195957),(1613,140754199961781),(1614,120959433679001),(1615,210565000568877),(1617,53171270007002193323556708665327542278),(1618,195721458909220),(1619,56628540252196),(1620,2535568624824347401156394817609734),(1622,2924855),(1624,1148554809278111897),(1625,1711436585126076507),(1626,59380540563509),(1627,1139529466135158937),(1629,12215050385),(1630,65139919988403118505392991128179048454),(1631,195721459195940),(1632,1148557009912398008),(1633,1950091077801508884),(1634,9482747973347549380672),(1635,9482747944760381505580),(1636,106115154485405),(1637,136351589875861),(1638,1121499123700441241),(1640,1153061708312830135),(1642,20670013493),(1643,68727664861220),(1644,9408681751338913300631),(1645,99516675170438),(1648,1153060608666935469),(1652,229256563753005),(1653,1715941283929243707),(1654,851283137400242204),(1655,195719982391341),(1658,869297544769233062),(1659,136350314766485),(1661,1144053409278304382),(1663,1153060608599883949),(1664,2398342472200383283220),(1665,9335174018563144925248),(1666,842272647731642501),(1668,56628540252205),(1671,21542969466),(1672,15436439719),(1673,1153058408301519001),(1674,16644915404),(1675,139104865853484),(1676,128656552067116),(1678,140754602934335),(1680,68727664549950),(1681,136904298733751),(1682,67627213299748),(1684,208915598680141),(1686,1067482317055295675),(1688,10330613578821393367057),(1690,68727664386060),(1691,76166901721018333038616601),(1692,59380540547122),(1695,120960775856261),(1696,1139539363417735222),(1697,1860056472005361702),(1698,1878069770264682516),(1699,1396185707433091110),(1701,9482747950257939415094),(1702,120960775782533),(1703,1148557009912176828),(1704,21542395957),(1705,35738289102901),(1706,292763115253375001),(1709,59380540596277),(1710,1040432681274597528),(1712,1396146123604959251),(1713,99517413482653),(1715,1121502422705283236),(1719,14093884498192760496190),(1720,1351139265396187178),(1723,3210026235240525307929),(1725,1121515068431302792),(1726,8744675528628954824860),(1727,1387138925356883993),(1729,1153058408301502617),(1731,140204712665245),(1733,123616244075262640916799494),(1735,11806353092076055748637),(1736,846777347407552660),(1737,169328347815956),(1738,824258248618221716),(1740,139104127631533),(1743,140752589529248),(1745,139104127385773),(1746,139102986404013),(1747,1148520721598955670),(1751,7969822188495894118545),(1752,95668116070537),(1753,139100570427549),(1755,9335119977567713230892),(1756,1153060608666984621),(1757,828761848245592197),(1758,175926222970927),(1759,7969822190145161576593),(1760,9150625496539814355076),(1761,563017030879166500),(1762,9298028311789867204636),(1763,1053963820920447028),(1771,38388006895683750492110877),(1773,1139514622123278364),(1774,9297888682611179692156),(1775,1116992224263086229),(1777,9335169494620203024412),(1780,8264956591673263276128),(1782,106396393035479850236018705),(1784,16979959965),(1785,175928370536477),(1787,8486358061202238013623),(1789,13135225789353009406005),(1790,1878070871991263261),(1791,4021700975135876497412),(1796,1396185710385913911),(1797,195721459195949),(1798,196819964190775),(1800,136904701288601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c42ff88c118d1 0x65c3b44261894a 0x22dc2c886c50ec2 0x98442a88c31a02) (w 0x33dc06287cb00ce 0x20bc04b81bb0fce 0x1ea443187a710ea 0x2bc04a88991032)) (q (w 0xa5c1934097809a 0x34742c889530bde 0x55e0ab835706b2 0x55c44a8201143d) (w 0x55e46186a50c52 0x7b4404862b17f1 0x25d42a889291446 0x55e0ab881b1662))) (q (q (w 0x215c40581d310a5 0x239a0abc5fb02ae 0x20c40cbc5510402 0x367c0ab88070377) (w 0xc1c06280c9022a 0x195c2fd8ad7015e 0x9864d88c9282af 0x201c41688310402)) (q (w 0x35400683d484d7 0x124c2098a0b0d9e 0x21c43f285970b8a 0x289462c850b16c6) (w 0x22dc46387611926 0x154410088c30d4a 0x313c2fd8ad7015e 0x23445c582e084ff)))) (q (q (q (w 0x225446182210d3e 0x313c153827f0f9a 0x17ec56b826b02ae 0x25402680af012e) (w 0x2fac47c811284ff 0x35ec4a884471482 0xf6401280211582 0x1fb406a85fb08e2)) (q (w 0x9fc3c28bc917ee 0x313c56b80af04d6 0x17ec2d1809502ae 0x242010c04d012e) (w 0x243c287890216 0x324a135c35712a2 0x1e243d288c31192 0x9ac08987850f5a))) (q (q (w 0x367c1f284fb1482 0x313c01084a50392 0x25c2fd8ad702ae 0x254238804d015e) (w 0x29c0ee8ae68043 0x27bc6a389f90bc6 0x6e0ec801b06d6 0x224026cbb50491)) (q (w 0x142c5b1858f0a02 0x35bc6fe876c812f 0x44e64f8d6e814f 0x27e4093812b15b9) (w 0x273a0abc5b90636 0x25dc13741dd8932 0x3272135c1f90586 0x28b213fc4af07ae))))) (q (q (q (q (w 0x1f0a14cc97f11ca 0x376232846301ba 0x37216ec69f11f5 0x2164427846d097e) (w 0x23ac05d826513b2 0x7e43c788490582 0x13f4280859b0f7a 0x85c5868afe81bb)) (q (w 0x1a9431486e703de 0x13f4429855501ba 0x10fc30940dd8de2 0xc2e385885685cb) (w 0x215418580dd05b9 0x3762aa81f90b36 0x305c2c6818510a5 0x23ac13289d910b2))) (q (q (w 0x1c7c39f830b0582 0x85c0fc87bd0d52 0x2154392868b03de 0x6162aa80dd165e) (w 0x2bcc14085890449 0x28742aa882704ce 0xaac15386170cf6 0x7ec42a81850b32)) (q (w 0x1a743458c5b03de 0x37459787250d52 0x7e4131878f1092 0x119206ec5550f7a) (w 0x213c25b82c501fa 0x1ef418885fb0be2 0x1aa438d86f10572 0xe3c25481f9047a)))) (q (q (q (w 0x20d442c8da701ae 0x85c15388210552 0x2cbc392868b03de 0x215207ec5550b36) (w 0x12a407e818585fa 0x2084154883510b2 0x1a2c0f78217054e 0x15542cd8b2f0e4a)) (q (w 0x20840c280dc81fb 0x3f44284185854e 0x20d442c84a9030a 0x85c15388210552) (w 0x2cbc392868b03de 0x1ef207ec5550b36 0x280c42b8827146e 0x4662aa88510232))) (q (q (w 0x464268801101b9 0x1d8407e85d910aa 0x2084392871f0d52 0x7e42cd82a7165e) (w 0xbf411740fd8aaa 0x214c2418a4c8233 0x17d408c882117ee 0x3f406e830b035a)) (q (w 0x3f60fc84d10aaa 0x23944bf81fd0221 0x1cd4595875a8223 0x2c0c23441198b5a) (w 0xb6c07f8883096e 0x20b41af8d1d06c2 0xe8c1d581ef047a 0x1bcc34189610c3a)))))) (q (q (q (q (q (w 0x239c08888170d86 0x11f44298095112a 0x15540fe85fb0f92 0xbec01040ff912e) (w 0x225c23e80ff122e 0x6160628b1281ff 0x180c30089d90359 0xa060328a9e84cb)) (q (w 0xb76106820b0e19 0xc2e24c81a51895 0x225c04683118fca 0x19521ccc8950002) (w 0x2d7c57e894b025e 0x110c21f85790ae6 0x245c2ca858d112e 0x1d8c49386e708ee))) (q (q (w 0x1e8c0ee85590eb6 0x16cc429887110c2 0x21043f287ff0932 0x214c194833f067a) (w 0x214a1ccc8950732 0x1aca1d7c8970002 0x17d41178c1d08aa 0xd044298001112e)) (q (w 0x257a1ccc2f70732 0x195c1d743b186de 0xbdc1cc888b1a46 0x32c27c870c8733) (w 0xe6416882d30052 0x84a1ccc89305ee 0x128c4b4421383fa 0x181c44943b98c0a)))) (q (q (q (w 0xf96301889287c7 0xf8e10983e31115 0xb4a1f3c3e5112a 0x21021fdc70d01a6) (w 0x1f943e4831f07ce 0x1ffc05780cb03ce 0x2bac16982d114a2 0x1e8c1e183fb03b6)) (q (w 0xf8a1f3c87110c2 0x76c43888610f46 0xf8c1f2889487c7 0x75403d82a287c7) (w 0x29020eac09f0772 0x15a414885430852 0x2254109888b11f2 0xf0404f806903aa))) (q (q (w 0x79c18f884107c6 0x76c57582d10ffe 0x32c38687e50f92 0x1e8c05780d301a2) (w 0xf9c43888610f4a 0x756093831a80d3 0x225a034c06905a5 0x16cc2d6884106fe)) (q (w 0x2bac43f82ce8427 0x12c43f2429185ba 0xd5c0898882859f 0x181c44585fd112e) (w 0x1ffc4498603112a 0x224a034c0690522 0x1a60348113991e 0x224c148c477122d))))) (q (q (q (q (w 0xee65c7889285a3 0x126425f819f12b1 0xcfc3f283b91116 0x21041b588830b66) (w 0x225c1cc882d0652 0xd0444a87c905a2 0x2e3c44542d180d2 0x1f2444982d108da)) (q (w 0x22cc3ad42d19106 0x11d408e80d71406 0x156415781cf0196 0xcf43ff8341112a) (w 0xca4420836b05a2 0xee61cc882d00d2 0x222c0ee89bb1add 0xe64416836b0772))) (q (q (w 0xcfc3f283291082 0xcf43ff8341112a 0x224a034c88300d2 0x1a444b82d1189e) (w 0x1b6410e8ab280d3 0xb4623383e11606 0x1a603483011125 0x16521dcc5b9129d)) (q (w 0x353c6d143e38ab2 0x6ac469888287cb 0x1f244208399105a 0x225c44985f511ee) (w 0xf9e03488530002 0xf9c44589c7152d 0x20b42fa88f70f92 0x225c44988410732)))) (q (q (q (w 0xf9e03488530002 0x1b2c1cc889f1059 0x1a442986630ece 0x21041f388950b66) (w 0x123c2d7894a87cf 0x286421f836106be 0x6ac654867d17de 0x1bc445282d087f7)) (q (w 0x1b04023804511a2 0x6ac2368c3d14de 0xc53c42d181c6 0x1e9419882dd1202) (w 0x3fc32b400387ce 0x21843d182d11116 0xc3ff8883105a 0x444b839901ea))) (q (q (w 0x222a001c06910a6 0x1f246588ccd0622 0x225c1f388950006 0xd7403488530002) (w 0x214c000889707ce 0xc72001c89300d2 0x189c47d40698552 0x33c0c440ff94d2)) (q (w 0xb76361891a85a3 0xc40b88531a8a 0xde417d8b9a8623 0xa9432d882d0206) (w 0xc4400188171a8a 0x1264449888308da 0x28ac6cc4311833e 0x1f2418888950ff2))))))) (q (q (q (q (q (q (w 0x2bc0648029004a 0x174a012c2d10fca 0xb12014c33904ca 0x171c3b386a90eb2) (w 0x2bc00188170aa2 0x35401488950932 0xb443f28003004a 0xde418f40259126)) (q (w 0x3566f988528193 0x225444988e30c06 0x22dc362876103ba 0xc40b81f9058a) (w 0xb4606287e5015e 0x174a055c0ab03b9 0xd7619783118c06 0xb1445b86c501aa))) (q (q (w 0x224c055889503f2 0x3143f282d1105a 0x1ffc0578003102e 0x6ac59c40d5804a) (w 0x205c1ae885305a3 0x1ffc05788930006 0xe6606a87c9004a 0x225c10985fd0a41)) (q (w 0x1d841968a030b82 0x224c45b88530fca 0x1e8c46180430156 0x1f24057887110c2) (w 0xe6444a855901aa 0xc40b80250ffe 0xbec10a89b88157 0x1d3c44142139126)))) (q (q (q (w 0x67c24c8d450cb6 0x35c109832d0fca 0x10c42982fb1372 0x2bc43888610f46) (w 0xe6444a80d50f92 0xc40b80250ffe 0x9644980ab105a 0x2ba2021c9e71129)) (q (w 0x2f6426f8a870ae6 0x1bc449387151606 0x1d6c3b2836f0346 0x29f40538dd70232) (w 0x10c25f85b90932 0x31462787e5112e 0x9442088610f46 0x67c15240439126))) (q (q (w 0x2f2c44b8d870fca 0x205c3018c07105a 0x198a055c4770006 0x16cc47788b70ec2) (w 0x10c3e480ab112a 0x21040578003102e 0x1f22021c893004a 0x2ae001881716da)) (q (w 0x1f9206ac49906cd 0x2ac5a180c5034a 0xc40b804310a6 0x220c0128841015e) (w 0x2ae23688828087 0x84e02181a38f92 0x295c429875918a1 0x3143f28003102e))))) (q (q (q (q (w 0x84e44980af0426 0x85630185f50359 0x1f9410a80d51129 0x13440018817018a) (w 0x224c0128841015e 0x9602181a30426 0x30a2021c0c10311 0x3561ab86a5161e)) (q (w 0x16320c4c2fb125d 0xc3ac41a3956e 0x205c3ac88e68427 0x263444a42a58006) (w 0x11ac4498305054a 0x23d406a8d528733 0x205c60e82fd105a 0xa9444a40d58006))) (q (q (w 0xe6442981ad01aa 0x356235889309a2 0xe6626c84dd17dd 0x154444a82150b9d) (w 0x224c26880d50a8a 0xf9e11382ea81ab 0x35605580d50f91 0xde41958d11063d)) (q (w 0xf9c04043b5876a 0xe0402780ed0e1a 0x7046d78123023a 0xfbc08743e78f4a) (w 0xc1423d893f08c2 0x19d21fec0251126 0x11946b780d706ae 0x101e25f86f1124e)))) (q (q (q (w 0x1d6c53d83e70fc9 0x225c44a83fd080e 0xc1452b8c4f042a 0x11ec44180d509a2) (w 0x21a06ac893004a 0x205c449802508f6 0xc2462140878006 0x225410a84210b9e)) (q (w 0x118406a81ad010e 0x224c01284d108f6 0x3562fa8c42810f 0x301c4208bcb1059) (w 0x4429860306ba 0x21e44980870f92 0x35421083090b9d 0x220c04388970bea))) (q (q (w 0x224c01284d108c2 0xa92012c89308ee 0x94043c8950aa2 0x1f941098d54804b) (w 0xc40b88530962 0x4ac08241ad804a 0x87456c816f06ea 0x29d448f8ba1008e)) (q (w 0xd1467f416f854e 0x9243478cbc8427 0x5bc692821d15c6 0x7bc02c805b04ce) (w 0x84c3ff8ba50aaa 0x18a434d814b029a 0x1a9446889270cda 0x14d447a869f0d4e)))))) (q (q (q (q (q (w 0x1e8c2568a410eb2 0xc40b887110c2 0x20b41cf8025091a 0x67c0d6811305f6) (w 0xb3a089c025059e 0x5be00188170172 0x940b781131125 0x1c8c5164113810e)) (q (w 0x96c44141ad8eca 0x1f941968df6854b 0x26e406b8103033e 0x230c41682fb06f2) (w 0x196c42087670d52 0x225c6a283670e6a 0x224c30185fd112a 0x942468003102e))) (q (q (w 0x123415242cf8226 0x2c0a152c897004a 0x220c25f83f70232 0xa940d4819901ee) (w 0x1d6c3b286f10e2a 0x224c2fe88970e6a 0x1234167816f112a 0x1b8a07bc113004a)) (q (w 0x155c2a485c30b62 0x239444a85c71276 0x225c36185f51162 0x21843d18001187a) (w 0x1234001881710e2 0x214c4498113004a 0x44c05580f68227 0x134410a88e08157)))) (q (q (q (w 0x81c2aa8aac81ef 0x27840dc411391f6 0x20b208cc345077e 0x3dc043416f91c6) (w 0x224c05587c9060a 0x12c462087e481ef 0x205c07b8853004a 0x354a012c0870006)) (q (w 0x940b740f786ae 0x224c05587c9042a 0x42a012c08709a2 0xc40b809506d6) (w 0xd74420882d0f92 0x944458d230946 0x42e00080948157 0x9444580ab10a6))) (q (q (w 0x181c2fd83ae8157 0x21a0b7c0251116 0x1b8a043c8930156 0x42c44540ab8802) (w 0x25fc089410b804a 0x81c2af88e68227 0x100441b861e8353 0x1e8c08087670d52)) (q (w 0xc40b887110c2 0xd7c1b0810b112a 0x320424280aa842b 0x1b0c45888e51502) (w 0x21c443087a3042a 0x42c44a8003102e 0x121445880aa842b 0x1d9c3618a811902))))) (q (q (q (q (w 0x854055cc610746 0x205c43888610f46 0x42c44a80030fca 0xa960b788e2842b) (w 0x85441680871126 0xa961528086842b 0x1c3403284a502c9 0x70c19b8043000e)) (q (w 0x854012888b010e 0x20b41538aec804b 0xc40b8357071e 0x444b80250ffe) (w 0x20b45b48a648087 0x17bc2b781f9054a 0x40b788970086 0x943ff85591126))) (q (q (w 0xc40b810b112a 0x10e2af80fe804b 0x1d4c18d84890269 0x234435b85570b86) (w 0x31843608a230ece 0x20b41ac889f0156 0x21843d18893054a 0x21042d982a910e2)) (q (w 0x205c0858895004a 0x5bc52b40038006 0xc42980871126 0x9629787a48007) (w 0xbc41bc80010f21 0x369c3d88009000a 0x1bc500803b007a 0x21e3c4807900ee)))) (q (q (q (w 0x1ea207fc39b05e1 0x1e2401e803b18da 0x1e2401e8b288217 0x16cc21b410b8216) (w 0xbdc3c2808702df 0x1ea43d687890216 0xec17d82ee8217 0x2c2c1d14215807a)) (q (w 0x1400481810f0a 0xf41748357010e 0x243c887890076 0x189466a42a5800a) (w 0x24404a87430356 0x6043c282a505fa 0x1e4404387890f52 0x2460858009000a))) (q (q (w 0xec04885d901fd 0x1e2403c8077007a 0x1e22043c0870626 0x21e3d48087042a) (w 0x822048c0e31245 0xc341e140ff8176 0x7b46b387848217 0xcac3d68cbf1926)) (q (w 0x351c4b88a011076 0x1bc004800503de 0x1ad43d4807900ee 0x1ca44bf87310d16) (w 0x60604382211576 0xf42c380250f62 0x962018079007e 0xa442c280211885)))))))) (q (q (q (q (q (q (q (w 0x100c16c807915ae 0x1ea401285fd0bb2 0x28c42f94025810e 0x38c23680af0356) (w 0x11843a184cd0b0a 0x107422385310f3a 0xf5c23b83f507f2 0x1e403b803f0072)) (q (w 0x143818403010e 0xf63d480010012 0x75c090859f0bd9 0x1bc01c803b04fe) (w 0x1e44000870300ee 0x1ea42418009000a 0x14c42c28077099a 0x1bc01f80391322))) (q (q (w 0x1de4241840300f2 0x240028791007a 0x32c401040798f52 0x1c0c01e877900f2) (w 0x1401287910002 0x1ea404382d90012 0xe423b8990804b 0xf63d4806f007e)) (q (w 0xec23d89b516ed 0x1ea403b806f0072 0xe423b83f480f3 0x107c21187a9007e) (w 0x149c0014025804a 0x82629680028243 0xa10ac5290005 0x144c2c242a58a5e)))) (q (q (q (w 0xbbe2988002859f 0xa1bac57f0005 0x8a4001439b8b06 0x8ae11580028453) (w 0xa1d7cb5b0005 0x2cfc00143e79426 0xff656b800287f3 0xa1f4c3e90005)) (q (w 0x3704001440795fe 0x107654e80028827 0x37da214cd5d0005 0x293400144378a26) (w 0x114659980028883 0x9d222ac5130a41 0x384400142758a26 0xa5e28982968007))) (q (q (w 0x19f21dac5130769 0x3441ab8705033a 0x1ccc53c845501c6 0x25d42c887090662) (w 0x32d4511897103da 0x17ec2a8829f0ebe 0x438187170f52 0x21c1108009000a)) (q (w 0x115c04a874088af 0x1400487910002 0x438185fb07fa 0x1400487a90f22) (w 0x176448b8020812b 0x1ea404a808705b2 0x359c0f68a068043 0x16444b889750662))))) (q (q (q (q (w 0x25fc6a381ef1892 0x1cc439486b50d16 0x1ea40c084390a8a 0x88400480050303) (w 0x8438183fd010e 0x25430380050012 0x863d484730f52 0x1c14399847b1395)) (q (w 0xec0c881a50356 0x843a187a90072 0x245201dc009000a 0x8041fa8a1f07a2) (w 0xe41fe844f09fa 0x94043806f007e 0x1e4181897508ee 0x1ea40108703189e))) (q (q (w 0xf204ac0050012 0x313c03c80950b3e 0x1438180210f52 0x8cc1fd403d8012) (w 0x17d43c887410aa2 0x1e4c3cb802f0bfa 0x11b404380e30e06 0x1c5c01087430e66)) (q (w 0x1400487a9007a 0x28bc02384ee80f3 0x38c3c9802f11e6 0x1c5c01e873308da) (w 0xec04383fd0442 0x1ea403c80210e86 0x3472017c009000a 0x8403b802f099a)))) (q (q (q (w 0x24002870300f2 0x80405f82e0805f 0x1e441488975054e 0x113c1fa83d1005e) (w 0x1e41fe822109fa 0x1c0c01e873301c6 0x94037803f0072 0x11dc04387170042)) (q (w 0x963d48009000a 0x9400081810f21 0x1400480870442 0x141778990800b) (w 0x1bc01f803908ee 0x2c002c0210f52 0x130c5bf84e08013 0x207c04d87d48017))) (q (q (w 0x961ef85048043 0xdea017c0050101 0x143a64039800a 0xf600289508077) (w 0x2a3a01fc00506f9 0x141c0406f800a 0x1e600283be80ef 0xf9a040c0051329)) (q (w 0x141504087800a 0x26e002865e812b 0x6e205fc00519b5 0x1402b4181800a) (w 0x6e600286fe80af 0x6ca148c00518f9 0x143cd41b3800a 0x62600281888543)))))) (q (q (q (q (q (w 0x24b2002c0050231 0x98c2b4411985fe 0x944003892486f7 0x5f404f802e86fb) (w 0x68204fc3c3051a 0x5f635489490802 0x121408086390dc5 0x5f43b38c811502)) (q (w 0x2ae055836106be 0xa42568db71b71 0xe743d0417d84c6 0x223c52483fd02fa) (w 0x1e7c42f886d0156 0x20ac4488c4f10a2 0x1f8c181881505fa 0x2ae448822f13b6))) (q (q (w 0xff40bec22115c9 0x7e441582a7073a 0x8740b3804c8703 0x35c457a8b630742) (w 0x1b143a88753174a 0x2344314869b118e 0x155434f86a5116e 0xa9c3cf886d11f6)) (q (w 0x25c137404d83f2 0x1a6c46386e71ae2 0x7e447d85550d4a 0xd841af8c290ade) (w 0x1e7c436804d06ae 0xc4c4ea87e3054e 0x20ac05587fd0702 0x224462788e310a2)))) (q (q (q (w 0x231c67783fc809b 0x25e05c8d930d4a 0x2ae19c83e51b71 0x1f8c02680970f8d) (w 0x224405587fd13aa 0x1ff432c83fc812f 0x223c524809701f6 0x87c04280608157)) (q (w 0x5341d0823d1742 0xd144288b27046a 0x19b431486c5091a 0x1a9445b85cf0ba2) (w 0xafc2a285530d4e 0x21b41fe8d390402 0x2e413182a90f3e 0x276c3f1804d0f8e))) (q (q (w 0x2924055809701f6 0x2fdc415404d911e 0x1ff423b83fd180e 0x18600088510426) (w 0x3ec15489df07f9 0x21440308b3d06ba 0x1340008cc50002 0x120c220404d911e)) (q (w 0x25e01c832080c3 0x55a026c04d1119 0xd7c1d440ab8362 0xc4e10980e88363) (w 0x20544468ad5111d 0x11745654381809a 0x13440a888d111e 0x223c30185a90702))))) (q (q (q (q (w 0x13440a888d0602 0x2cf429e80d48703 0x223c44889d90ba2 0xe0442880011492) (w 0x25741fe40d5911a 0x223c03a8b271056 0x13440a88f70f8e 0xe0442880011492)) (q (w 0xcd464d888d01f6 0x223c026881501aa 0xe0442880011492 0x444341404d911a) (w 0xe0617785aa81ab 0x2e844c5439d88ee 0x2a0464084850c1e 0x1b0c36288e50cc2))) (q (q (w 0x1f8c59381b9074a 0x21b40ed8d630416 0x6e6026879f10be 0x6e45eb8de914f1) (w 0x15444288a230b22 0x102c4b741b9809a 0xe8c2ca86bd0822 0x1b0c341873d0756)) (q (w 0x6e43fe81fd0222 0xbdc428882b0aa2 0x1343cf839d0602 0x2fdc0dc87fc874b) (w 0x1d545d085cc8373 0x25fc47286610a12 0x2fbc36186c50936 0x2c9c1dfc5511236)))) (q (q (q (w 0x6e4415808d0fc6 0x13f4026885f10da 0x6e61d2891710a2 0xcf41698aeb17ad) (w 0x21441808c170ffa 0xe940dc88910002 0x1a2c50f41b988ee 0x7b4485804c874b)) (q (w 0x83446f835287cb 0x23dc5a787430df2 0x235c3b083e51056 0x32fc448871b0e3e) (w 0xc0c2de84fd04e6 0x15440f681b90f8e 0x6e43e38003009a 0xf9c6dd874287cf))) (q (q (w 0xf9e0dc87c70606 0x2d3c1c7808d06a5 0x9cc47182eb1122 0x82c0f283e51056) (w 0x16f406582d503da 0x6e43e38303009a 0x6e43e3800307ce 0xf9e1818a5487cb)) (q (w 0x6e60dc87c707ca 0x7aa0e5c1cb010d 0x6e444642298452 0xcfc48141b9902a) (w 0xf54292844487cb 0x249c00d43fb8816 0x1a8c3ad88d10d6e 0xaa42d9899906ce))))))) (q (q (q (q (q (q (w 0xd9e17e81228037 0x132222c37f08a9 0x3412026c1b9032e 0xdac18b41b981a6) (w 0x12c40ae87d8862f 0x3f408f415d891a 0x21544ea8df1089f 0x116a22bc04d10b2)) (q (w 0x113c2e740fd81fa 0x28ac3f9444f8ff2 0x5340f6820700aa 0x1c64354866f058a) (w 0x113c2468b4509c2 0x1f6405c819f01fa 0x213c23684bf08ae 0x216442a80110f7a))) (q (q (w 0x153c55b40fd809a 0x2f6415d8bbd081a 0x67c2dc846d097e 0x249c5af86a70e2a) (w 0x2e415482bf0d3e 0x21243c78859109e 0x1fca15dc7d90f7a 0x164415d8df101ba)) (q (w 0x3f6026801101fa 0x215a15dc36b08a1 0x227207ec0fd032e 0x19642c8440d832e) (w 0x10344ed89d5100a 0x41008d550fd6 0xb4605c82d0889f 0x4008844f0f9d)))) (q (q (q (w 0x7dc309444f81fa 0x1424503843f003e 0x1faa0fbc4fd0b2a 0x7dc2a28c6b1876) (w 0x1b9c6778c5b198e 0x1b0c36388b112fe 0x16f40d587af0756 0x113c02687cf0c1a)) (q (w 0x3f4000889b0022 0x155423b845283ef 0x1b0c458897f040e 0x37c4663444f987a) (w 0x227425887cf089e 0x4402680011136 0xa2c3f5444f81fa 0x113c00087cf0356))) (q (q (w 0xff407e8011009a 0x7dc07e80011136 0x16f430683fc8023 0x444d81f70022) (w 0x335442240fd81fa 0x10bc219851683ef 0x113e23188688517 0x3f630185f501f9)) (q (w 0x3f44ed88fb0fed 0x51c15f445189a2 0x51c22887dc828f 0x10b426f8b8110ea) (w 0x10bc22741478862 0x2a443442bf8862 0x2a6218842f0d52 0xd743ee81a51095))))) (q (q (q (q (w 0x51c154859113a6 0x137c5c0848d0152 0x134407e8431085a 0xafa054c87510f2) (w 0x2a6054870f0de2 0x173c2a284fd0e4d 0x2a402686010946 0x21e4219842f085a)) (q (w 0x11b443440a990ea 0x1d5a054c0a9009a 0x1804219842f107a 0x21e43e080a910ea) (w 0x51e000884a8153 0x147439882010749 0x180451b88250442 0x21e40548433085e))) (q (q (w 0x231441c40a990ea 0x1cc43fb86a91b72 0x80414585450aaa 0x2a407e84fd0eae) (w 0x21d443c8433085e 0x51c43e40a9832e 0x51e43a85fb0c0e 0x383215fc0e308d1)) (q (w 0x1321d2c8f51676 0x1804008444f9a46 0x4666088cf0b4e 0x21e2228c9d50b21) (w 0x11f40264453832e 0x51c07e845288af 0x51e23682be81fb 0x2a605480fd07f9)))) (q (q (q (w 0x11c402640fd90ea 0x114e302804c857f 0x13222fc5fb0099 0x72402644678c02) (w 0x11c62ff804c8393 0x132239c6070099 0x1204026447d8bee 0x1206251804c88ff)) (q (w 0x13223ac4750099 0x71c02644898956 0x70e0e1804c838f 0x132251c4a50099) (w 0x129c0264447888e 0x1286250804c894b 0x132253c4cb0099 0x113402644a989d6))) (q (q (w 0x112e225804c889b 0x1320e7c1cf0099 0x6dc02641bd837a 0x7460e8804c836f) (w 0x1320e6c1cd0099 0x13cc02644ab89f6 0x132e27b804c898b 0x1332026c4f50099)) (q (w 0x134425a44cd89a2 0x75e26881d6896b 0x183226ec4d10c11 0x11e43c544d189a2) (w 0xa8603982a089d3 0x612008c5bd0021 0x16e40b841858382 0x7662dc81d882e3)))))) (q (q (q (q (q (w 0x10a0d6c5510359 0x12042e9404383f2 0x21d4177868889d7 0x26da07ec0fd101e) (w 0x4177887d08ee 0x3f607e884b10ea 0x2e12276c47f0b51 0x13f414588d70e76)) (q (w 0x21f207ec0fd0517 0x12aa016c84b005a 0x38341fe44a18942 0x15442c5873b11ae) (w 0x115c4078961104a 0x10cc21688750152 0xb2216c0fd10f2 0x3f443a847308be))) (q (q (w 0xa2c1c0402d885a 0x2e0207ec87508ee 0x20940d580e30dea 0x10bc18082f71096) (w 0x21d4054880f0862 0x21a407e802d08da 0x1f041458002805b 0x21d4054880f005a)) (q (w 0x216462f8be8805b 0x1d2c1b586b50e52 0xabc27e8a770ce6 0xe0c04040a99042) (w 0x2b3a07ec3c30792 0xc14410428b80f6 0x10b61db84aa8707 0x5f6157836b02f9)))) (q (q (q (w 0x261a1bbc02d06ed 0xb457c442f805a 0x10ce016861e8863 0x190a277c02d0dc5) (w 0xb403644f3805a 0x13d6016864480db 0x1ba227bc02d0c45 0xb437044f9805a)) (q (w 0x13fe0168a0a89f7 0x2d421ffc02d07fd 0xb424e4505805a 0x141e016894a893b) (w 0x2b62289c02d1729 0xb4584451d805a 0x1486016864c8a3f 0x382291c02d1859))) (q (q (w 0xb409a40e1805a 0x14960168ca2826b 0x412293c02d0c75 0xb46544105805a) (w 0x14b60168cbc8a53 0x682297c02d142d 0xb40d741a1805a 0x14c60168d8a835f)) (q (w 0x2692299c02d1771 0xb40074541805a 0x22e016808a801f 0x4022a7c02d1179) (w 0xb41ed4101805a 0x55e016815687b7 0x8b22abc02d16e9 0xb4055422d805a))))) (q (q (q (q (w 0xb601683be8157 0x16921dfc6190865 0x12e22aec45708ce 0x11fc6c144b9843e) (w 0xf5436984ee88ff 0x32c17f811c8ad3 0x15ee02880868ae7 0x79c148457f8246)) (q (w 0x161624c86a28b07 0xd6c28281330635 0x54120800f010a 0x99c1378a250ac2) (w 0x18a434d88c714ea 0xaa434f86a50d6e 0x561008d2519aa 0x2166408cb315d1))) (q (q (w 0x2372099c3430311 0xeba0c4c2a712ae 0x13fc38345058cc2 0x744017449f893e) (w 0xf41e04587837a 0xf60de81d10102 0xd640deca4f0745 0x129c2f8458f855e)) (q (w 0x4bc2a745a3872e 0xa241bb45c38256 0xf5436a873686ef 0x61c26645c58afa) (w 0x173608886c2830f 0xd5c2dd81310635 0x1b3c61484ff09e6 0x184c1ea856f056e)))) (q (q (q (w 0x243c12182450482 0x1b9c13385610a22 0x11435b869712fe 0x1b0436186c7008e) (w 0x15540d58c3d186e 0x177c32a44ff83fa 0x149c0ab85c30926 0x2dec00c8171156e)) (q (w 0x14445f2859b0112 0x34d42a68b930ac2 0x15540fe8bd317ba 0x22649386b70b5a) (w 0x148a0abc039063d 0x235c33082e30026 0xac436086c511a2 0x235447980830b36))) (q (q (w 0x6ac1108357007e 0xac60e3802e8027 0x162c25b843d0989 0x1652262c57516ca) (w 0x1b9c463851107f6 0xb841b0852e8a47 0x12042e7452f85c6 0x7c00e82c48bbf)) (q (w 0x178e67d85d2803f 0x1c0a2fbc0470475 0x17ee1a48d630502 0x1f3c3f583030185) (w 0xb52061c1ab034a 0x31c3818303041a 0x31c1058908818f 0x128c2fd40c78606))))))))) (q (q (q (q (q (q (q (q (w 0x31c3e7819d0fd6 0x2bda061c1910186 0x84c2f140c78406 0x20722f1c85915e6) (w 0x301c1808833196a 0x151423b83fd0b52 0xbba2fdc89d0ba2 0x30ac41945ff96d6)) (q (w 0x16945a584571112 0xb143538a330bfe 0x201415480b903f2 0xd1442387eb103a) (w 0x17ec19783470682 0x189c47a45fb913a 0x18060c081228bff 0x10cc21786db0049))) (q (q (w 0x263a012c0e301be 0x1f520ffc1ff0176 0x137a26bc80709ae 0xd0441a408f811e) (w 0x14545ec44df866a 0x1bc425f84630b2e 0x12411d4515924e 0x23e04784e08c0b)) (q (w 0x1bb2303cbed1069 0x13ba303c6070652 0x14e629c83e10db6 0x18263dd89730f65) (w 0x266a306c60714a9 0x131e3dd87b3098e 0x177448285150a71 0x1b642da84fa8a2b)))) (q (q (q (w 0x249c28a83e117b2 0x23c0d784e08a2b 0x120422985d2811f 0xf9601383e48a73) (w 0x12aa2eec3d90011 0x98c1a8461f889a 0x188e24085d686a3 0x18960ce80b91685)) (q (w 0x48a313cabb1111 0x132315c1cf08ea 0xaa452944cf899e 0x18ee6fd881c8c73) (w 0x15442d98bdb0a11 0x49c283464389fa 0x26044874127825e 0x472322c555140e))) (q (q (w 0x32c176817f08f2 0x262208ec2f501da 0x82c004417f85ea 0x5642784649841a) (w 0x1c0c14884e91af6 0x75a278c10d08f6 0x444524889d00fa 0xd5c40283a70d86)) (q (w 0xa84278883f0416 0x5fc52a839f0322 0x238c0658bcf08f6 0x5ec2c8407d85ea) (w 0x30841c58805113a 0x1c0c230883f0416 0x48c0278db107de 0x11ec5e7800300fa))))) (q (q (q (q (w 0x47417a89410196 0x5ee5c187e880fb 0x2f8a0bfc34b16dd 0x33ac31742a18b66) (w 0xe9e15780aa8717 0x1d8434e871f0111 0x22663a875b0ece 0x6341f7c4cd0901)) (q (w 0x13c620e83750bda 0x1ed2326c4570881 0x200416280b911c6 0x194647a87ef0402) (w 0x19446ed8d5b0fe1 0x151462487250d52 0x172c1fe46518b96 0x295a2e5c6511002))) (q (q (w 0xacc6f9465188e6 0x4402845f0932 0x154420242b39002 0x29ec3b386a90402) (w 0x17f423988050932 0x2bc40082b30fe6 0x3143e880cb0fda 0x200c08f8cc68567)) (q (w 0x274001411f9002 0x47c40081970fda 0x195e1778800880b 0x16442e3849919d9) (w 0x335c38f85b30ec2 0xf9c16a81ed140e 0xacc0cb85510fda 0x47c202880508be)))) (q (q (q (w 0x1ed432b88010b3e 0x10160cb87ec8567 0x200408f82b31282 0x360c20242b38f6a) (w 0x1ed4159880108f6 0x197e52b88008caf 0x12b468c8ca709e1 0x1072278c8050b9e)) (q (w 0x1d7c6a7856b01ee 0x80427885450b96 0x44028d830fda 0x195c401865f0fe6) (w 0x200447187ef08f6 0x131207bc7b50566 0x1cac246873b0ede 0x16b421c8bf111ae))) (q (q (w 0x1332159c2210aa2 0x2f8a20ec5ed031a 0x1fea262c5af0ae2 0x2e0c3f887ef1aee) (w 0x172c3f68b5705ee 0x115c2d484eb0bbe 0x407b880508be 0x2c42278c8010fe6)) (q (w 0x246c33e86c706ae 0x1d7c1fe4657833a 0x195c3e8890103da 0x1fbc51180e30b22) (w 0x117c22b85a905ee 0x3dc4008001100a 0x13c440185510fe6 0x101620288028caf)))))) (q (q (q (q (q (w 0x13c420286570ff5 0x195e22b8c0689e3 0x13c432fc4730b49 0x30c438d46719002) (w 0xacc27e8c93100a 0xa9c239867105de 0xbec3f783010fda 0x200422b880109e2)) (q (w 0x19ce22b88008ce3 0x200427884730b51 0x177a338c6730ce2 0x200c23984eb0b96) (w 0x13c418087ed0ce2 0x200423985a91002 0x13c6400845709e2 0x2e4278819f0991))) (q (q (w 0x26f2264c7fb01ee 0x13243e885bd023e 0x132464587ee8993 0x132640085bd023e) (w 0x2ff42e9845d05a5 0x200418085bd023e 0x117626487ed0682 0x11044b080a10fdd)) (q (w 0x176c360846b11a2 0x1fc425b8357187a 0x14f46be85ed1852 0x353c2e8848d1a32) (w 0x201427881ab13b2 0x407b80751002 0x16f408f845d0fe6 0x25844ae87ee8143)))) (q (q (q (w 0x47c400847707fa 0x11743f984f10356 0x2845be87f101ee 0x172c2e740a18b7a) (w 0x35543e889470962 0x1fcc05087ed0402 0x3dc2de811f08ba 0x313400984548143)) (q (w 0xbdc01685910fde 0x16a420284fd178a 0x200c3fa847707fa 0x201427881ab0142) (w 0x4e07b88010002 0x200a08fc22114d9 0x11063f680a1032e 0x200222ac2210e5d))) (q (q (w 0x32b4536445d991e 0x200c1fe82211926 0x1fb417d87ef0142 0x1fcc400845d0602) (w 0x1fbc07b80e30026 0x1fcc400845d05f6 0xe02009c7fb0026 0x2844018477013a)) (q (w 0x17f440282fb1002 0x1f4222ec8010026 0x10145f7808d0932 0x28426888030aa2) (w 0x3dc00984f10356 0x3fa046c45d0fe6 0x3fe5c986130b36 0x316c4bf850b0a22))))) (q (q (q (q (w 0x324c46c8aba880b 0x12fc35d445d8442 0x67c3fd846d01c6 0x13c440180f70932) (w 0x2343f788050142 0x2eac52887d08993 0x13c426883010992 0x28400984411002)) (q (w 0x23942a885c68993 0x166e24c891b0d86 0x1fcc27880a11006 0x4c40084c90bfa) (w 0x2a2c10245cb81ee 0xc8418f813703ce 0xea428286c4840b 0x1d7c10283570bd2))) (q (q (w 0x2404676859f03da 0x15445e2859112e6 0x1fcc0d585cb0fa2 0x110415c84c90bfa) (w 0x200c009808d0fde 0x200407b84f10142 0x11842c1831e8027 0x2862ee8460811b)) (q (w 0xaac156801f1bfd 0x7e15e8773191a 0x2a042008c8109dd 0x8162a8840481ef) (w 0x7a07bc48501ed 0x27c1e0401f92fe 0xea61a08b88813f 0x14245e084fd0af9)))) (q (q (q (w 0x5b42618178880b 0x17ac02640df81be 0x144300404d8956 0x10c20b6c2ff0196) (w 0xdcc06f41798212 0x134c2c540df8332 0x10c625184aa8333 0x1aa220c2070a21)) (q (w 0x11e413f84e91b5e 0x3142588855030a 0x36cc4c6880a890b 0xef44e244c988ee) (w 0xdb625883e506da 0x1dbc1dc831f0b21 0x11944e289110766 0x240c10881e7068e))) (q (q (w 0x1f2c23680e306da 0x221425f8a5105fe 0x332429c889b105e 0x215440c83471b0e) (w 0x11b422a436d8962 0x167c0f282150773 0x38c004853d08ce 0xa6c4e2891910b2)) (q (w 0x208442783d91206 0xbdc23089d90f7a 0x202c068834d0606 0xdb423b84c911e2) (w 0x374233436d8962 0xf664a384b104ca 0x14441e88cb701b9 0x1a944638555040e))))))) (q (q (q (q (q (q (w 0x2dac1fe8467120e 0xf6419d88350552 0xdb400988f108ee 0x361c2c4889a87b3) (w 0x57c56489cc87cb 0x13a417c806b0126 0x12140c281c104fe 0x21541a384b1018a)) (q (w 0x37b4116409387b2 0x7640b881ef1726 0x249c38a8629118e 0x1a7c35386a50d6e) (w 0x81c1548bcb120e 0x5c623684bf0aaa 0x20bc18f83570149 0x24642b5853f0192))) (q (q (w 0x361c44d83470a72 0xde4052882e830b 0x24434f427f86ae 0xfa4230409188da) (w 0x2444c743d787ae 0x60c05782f1105e 0xc844ff8c0907ae 0xb2c201827f063e)) (q (w 0x22140b88591030a 0x14e46c3889b0962 0x4c10387cb068e 0xf6442a809307ca) (w 0x213a048c01306da 0x16e418b4093963a 0x6160db82b082e3 0x2efa13fc6090f6d)))) (q (q (q (w 0xcd427542b18976 0xbc605c8d928597 0x4a18bc4570b51 0x2dac0094335868a) (w 0xbec2d5436d868a 0x16b4611881287af 0x15442fe8473103a 0x301c17d898d1036)) (q (w 0xaca1ebc3d71792 0x1dbc2ba85ad17b2 0x10e21ecc4390e56 0x204c5ec87710cee) (w 0x16b423983d7100e 0x20742ba839f12c6 0xf961ce85a90bfa 0x16fc65984950345))) (q (q (w 0x1bcc37b88e50dce 0xdcc1198b0308d2 0x29425f846d06e2 0x154432f85ad01c6) (w 0x2f24409880d0f06 0xc143db83d7100e 0x258c2d241a387ca 0x68e1cf8bc90346)) (q (w 0x68c40e85fd0b49 0x9430a41a39792 0x88c2fb80c70ade 0x1ab439486831c1a) (w 0x20742fe84fd0442 0x20343c187290872 0x16cc157874a804b 0x20741ec881287d3))))) (q (q (q (q (w 0x15c3e943d9888a 0xecc40e8bf10932 0xcac1ec85fd08e6 0x1edc01283e90b22) (w 0x4c27e8221060a 0x68c1eb880717ee 0x1094598402587ca 0x16440098b570426)) (q (w 0x1ad43458e0903de 0xf6611084390e62 0xd141098d4f1661 0xf945fb801287cb) (w 0x206c4b183d9103a 0xf5c403839f004a 0x25b470640258346 0xf5e3ae85c68347))) (q (q (w 0x89e4ba82271b61 0x6f41d185991a1d 0x201c2f78357037b 0x944058001103a) (w 0x18d450c860487b3 0x1d9c21985b10d16 0xd84042844315d2 0xf6422f81bd0a52)) (q (w 0x1e0c110875f0406 0x201c000881d101a 0x15c42a880251016 0x15440d1856f0aee) (w 0x36e40094085900e 0x6f62a285550347 0x2fcc0098b570efd 0x17d440381bd0bea)))) (q (q (q (w 0x440e80851036 0x2022042c0251016 0x202c40380850b1e 0x12b40264085804a) (w 0xfc404c8b31099a 0x10842248d7a8133 0x1bc1cb80991662 0x169440e8c290bda)) (q (w 0x944058001010a 0x35ec54184aa8133 0x173c230841f099a 0x17c414d8b31095a) (w 0x264167807b053a 0x944058001103a 0x1384236881280f7 0x6ac61e86c90e2a))) (q (q (w 0x14f42e785df091a 0x344c3db881d1852 0x944058001010a 0x61430f409980f6) (w 0x159400988bf09fe 0x20241f785cf13b2 0xe54037838f072e 0x20343c184b70132)) (q (w 0x21468987b7103a 0x1ec012880b0002 0x27ec25c85da8133 0x1b04236843f11ae) (w 0x6ac61e8813109a 0x173c2ef8083091a 0x15bc29e835700de 0x14d404c85ed0be2)))))) (q (q (q (q (q (w 0x2074406878300f6 0x40428d130f6e 0x3482037c0251016 0xd5c1c788090b66) (w 0x1ee4058001103a 0x4c02b82a11011 0x25fc48d8e0b0fa6 0x16343a3873d0d96)) (q (w 0x344c3db85ef0ade 0x1bc40d807b0aa2 0x202c000881d010a 0x13c113406f804a) (w 0xbac1768d7b01da 0x36c46bd409985fa 0x10f404c8395072e 0x190c53187b707a2))) (q (q (w 0x21440485b3178a 0x17d440d855108be 0x202c000881d00de 0x4446764227804a) (w 0x1654530873d0932 0x2334601429d8aa2 0xa7421e809907a2 0xbf44e8843701da)) (q (w 0x1bc2fa881b08be 0x214113838f09fa 0x944058001103a 0x3b62e68c3c8133) (w 0xb43e980570026 0xe3c04c87b70356 0x21440684fd044e 0x1bc2fa881b08be)))) (q (q (q (w 0x944058001103a 0x15c47e87d280df 0x7f4409801308da 0x15bc55f8505096e) (w 0x1b2437387150b1a 0x164461e86c50d8e 0x440e8551178a 0x1edc03d81ab1036)) (q (w 0x206c1c08bdf05fa 0x20740378bc9136e 0x1ee012880b0002 0x123424c8c9d0fa5) (w 0x14d46298ae8810b 0xf5c6e380eb06be 0x21464e83dd1026 0x10f4406878307e6))) (q (q (w 0x1ce4202858c810b 0x1d8c298871f0dce 0x171c5f7835f0ec2 0x4a04cc55107ae) (w 0x136c02b83ab0b9a 0xe6404283d10132 0x154440687830a52 0x288c2c88c650fa6)) (q (w 0x26dc40d8bdf0aa2 0x1ec18388071792 0x440e806f0702 0x2732042c0251016) (w 0x1441d1860f01ae 0x16441c8803f0366 0x15446328a230fa6 0x201c183808506ae))))) (q (q (q (q (w 0x26dc5ef881b00f6 0x20740378bc90702 0x96012880b0002 0xb6c2fb80c7085d) (w 0x1be1958012807f 0xe8a012c4770049 0x414559407b86ae 0x242042c3730a26)) (q (w 0xcbc29c40918266 0x35e01288188133 0x179c2cc851508c5 0x249c3788bd90562) (w 0x130408b40eb897e 0x2e7424487de822f 0x4cc25282b48267 0x2bac05f82d28267))) (q (q (w 0x221a0d9c301067a 0x6ac46987e10dd6 0xa7630887bc844f 0xa863e682271061) (w 0x1d2445080b10a65 0x102408482af1856 0x12d42368821033e 0x30d44278bcf0fb2)) (q (w 0x1d94316871508b2 0x12342a885bf0ece 0x18443de878f0c92 0x6ce0d988570b66) (w 0xcc453c837d017d 0xad40d980fa856b 0xc0c48441b38c92 0xcae3248c34859f)))) (q (q (q (w 0x154463282cf0f65 0xe5c16787cc872f 0xe5e19586490366 0x155a1ccc48d0b41) (w 0x4ac0ed894d0c32 0x2f340a58009025e 0x2f3c1ce80af01a6 0x3d45d082a105ee)) (q (w 0x1b0c33488650f56 0x1b1c37386c50cc2 0x6ac24687e91236 0x3ec19583970732) (w 0x4ae0d98649056a 0x2e9a0d9c4fd1289 0x1bec354868b18b6 0x8cc2198b0308d2))) (q (q (w 0xc040128d090aaa 0x12fc07188650f56 0x2941b8837308da 0xe0215ac88708e6) (w 0x11cc23682b508aa 0xad644380e308ee 0x8840b5868103dd 0x221c07182b507fa)) (q (w 0xbec60b838082d7 0x5ae23b816b1062 0x17d4614841d09d5 0x14bc2368106856b) (w 0x178c23380e30186 0xd2c15a8a9b1112 0x1b741ef41078442 0x1d7c10181f30c42)))))))) (q (q (q (q (q (q (w 0xf3401b88d11ac2 0x88446b84fd0a36 0x9201bc0e30aa2 0x4c5f482a7020e) (w 0x234442e8bf70bea 0x2aec31384fd0446 0x235c706856f0442 0x41c01b8886820f)) (q (w 0x15dc2c6403781c6 0x17dc2a88b93085e 0x213a083c221018e 0x7b41a58d670362) (w 0x8ec11a881301f2 0x7bc00986c1123e 0x1cec08388870442 0x217401b86810e36))) (q (q (w 0x7cc50f40f981c6 0x17dc06380f9085e 0x217411080370d02 0x7cc11a403781c6) (w 0x21742fb80c7085e 0x15c00940c781c6 0x3e6095801280af 0x4d2083c55917a9)) (q (w 0x266445a89ef092a 0x234415385ad06d6 0x22dc3b0869f0d6e 0x4d615385848257) (w 0x231400d848f0255 0x1c14089788037 0x6c609a801a8257 0x7ce42e859d114d)))) (q (q (q (w 0x55a111c60705a5 0x26e0e2809b049a 0x140c57e856d1159 0x10fc25f84c30a42) (w 0x302a11dc5750886 0x150428b84fb022e 0x178410f85970b6a 0xac411d8d430bce)) (q (w 0x10fc37888d7124e 0x1eca08bc5750886 0x77c123423b9be6 0x1adc45b8069058a) (w 0x16ec0a586670cd6 0x141c3498491025e 0xc2c3de406980da 0x12c40688460825f))) (q (q (w 0x1ee4684864c83bf 0xd043db8467180e 0x119c27583450026 0xa5c0d3424788ae) (w 0x27541c78cd10be2 0x1edc1838d5b0b22 0x69e3de80010f9e 0x69c4b08bf30f71)) (q (w 0x115c2ef8545062e 0x119c326824708ce 0x120402985ce834f 0x1f2c23381a70026) (w 0x1f3c00087bc80a7 0x1de03b83c0834f 0x24ca123cdf10025 0x15542ca42979546))))) (q (q (q (q (w 0xa5e14b8012856b 0x1f2a195c34b0025 0xd3c11d434b991e 0x151445b85d10d8a) (w 0xd8c3dd8d5b19aa 0x1f3c02982f70f6e 0xd2c17d87bd0002 0x33442c8423b8f96)) (q (w 0x15543228d5b0ade 0x1edc100823b0026 0x1ef400087cf05ee 0x8ee3e5834b05f6) (w 0x69e2fa8603034d 0xff21a5c5550029 0x8ee3e581a70476 0x3da189c3450625))) (q (q (w 0x38c3f040f791ca 0x1c404b43458f66 0x4a038cac901e6 0x5dc0ba409784ee) (w 0xa1c144875082eb 0xcbc12b815682ef 0x936126801284af 0x34c4082808505c5)) (q (w 0x26e4194809e820b 0x4a13bc37919ea 0xd24009433d867a 0xcde19b80128693) (w 0x4a1a1c3430025 0x82c009420d841a 0xcc619880128417 0xd5219cc3390025)))) (q (q (q (w 0x98c1a9435584c6 0x83e131820e86a7 0x4a1b1c5670025 0x98c12f427b84f6) (w 0xa8e13182a284bf 0x842035c26300d5 0xd3c009421184c6 0x9461288012869f)) (q (w 0x15aa032c0650025 0x1594009438184c6 0x95612a8012872f 0x4a138c2710025) (w 0x93c009424b8496 0x18e0318012849f 0x4a01dc03b0025 0x1b940094399935a))) (q (q (w 0xf5e53c80128783 0x4a1ecc97d0025 0x1e400943df9546 0x206040801280f3) (w 0x4a04ac0950025 0x2aa400943e59722 0xfc66b1801287df 0x4a003c0070025)) (q (w 0x9e400943f393b6 0x10163fc801284f3 0x7a2204cc1f0025 0x232c00941e984c6) (w 0x39e0738012883b 0x4a066c2630199 0x94c009442f9356 0x10e66d2801284a7)))))) (q (q (q (q (w 0x4a140c2810025 0x1400943b5876a 0xa60148012800b 0x4a109c2130025) (w 0x3f4009444395d6 0xdf61be801281fb 0xa2a0dcc1b90025 0x158c009428b84c6)) (q (w 0x30e0618012888b 0x4a224cce10025 0xf40094455964a 0x98e131863a807b) (w 0x4a0bfc17f0025 0x4ac00944658c92 0x26e04d80128257 0xb5a009c3130025))) (q (q (w 0x3441f884610522 0xc4e22b83490946 0x2082234c20b0521 0x352a0b8c85902e2) (w 0x30c3e7888911a6 0x1d9c0b884858002 0x16cc2ee866302e3 0x11a41eb8bcf0b22)) (q (w 0x12e622b847308c2 0x11cc2d981710b81 0x94449241718416 0x246c3f544c18662) (w 0x1b2c55d8c5f0f9e 0x1d9c214821711ae 0x170417b8b290eb6 0x16442d9855102e2)))) (q (q (q (w 0x130e18980bf0982 0x13045e781710b21 0x382415d41718416 0x234424288591042) (w 0x167c2d985c70eb6 0x6e416a8bcf0b22 0x15440b88009041a 0x11cc26184b9091a)) (q (w 0x11945e741718626 0x16cc68789a2890b 0x4061889d1a96 0x1d6a25cc48508ce) (w 0x121441086630576 0x12e442b88590b5a 0x2f1c2cf846708e6 0x12e442c84851042))) (q (q (w 0x1e4215dc2d508e6 0x12e415d820d0416 0x5c442b42bb88e6 0x11cc23384858c22) (w 0x227406581708973 0x119c15d84b90002 0xcc41f381708577 0x16440008467113a)) (q (w 0x119c23984850576 0x6e41be800882e3 0xff215dc5910373 0x20840b884570566) (w 0xace180885905ee 0xcac240845b0ba9 0xc040b882b310ae 0x567))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(1,136901345615974),(2,9334921798841734996012),(3,102815277228076),(4,1327236),(5,945892580172179104599559045151),(7,2804112281281264459785),(8,1139547610493157429),(9,140754468479020),(10,32643432392579132307120156),(13,172884213550828036222991343758685491134470),(15,1878170372961239046),(16,6715348961458999623708),(18,16711581748),(20,9335174018563078037548),(22,37782547722068920463761433),(23,11678236816),(27,1121452935755276311),(28,106115691405456),(29,842273746169495596),(30,633902376256405123705946767404),(31,732880452857506240679622418455),(33,68725651185709),(36,1188963496839159812),(37,7969822190145161535621),(38,77077138540716923630649440),(41,139098422247448),(43,972881985667309612),(48,140754199715942),(49,86321394720812),(50,86321126219820),(51,136343133036567),(52,79327478062417243668854350739719159961110295118741510),(53,918813498284212269),(54,1823983139865886726),(55,106115557187628),(56,869298094726365335),(58,140754468380829),(59,77378373745326616365891728),(60,7121285486198257819692),(61,21476401217),(62,76775976848335907830349889),(63,69827377422389),(64,106114751643692),(66,51510160866112281633736428779493965828),(67,869295343665283174),(68,4686035980963490930694),(69,29015916919841163728584713),(70,66498889928031742979252372),(71,479133691420904558970605357691512679497734),(72,77380587629339986583855168),(73,115459499894931873937735739),(74,9408960980014106673196),(75,6936768498718703976492),(76,139101174456416),(77,7121289991996975587372),(78,8523849831),(79,77378373754336014710923415),(80,120960775897236),(81,1787942247279435780),(82,4685909891718998056985),(83,4686035998007800348701),(84,616552174718625217716257554491),(85,427415755685924351888863206407067406483460),(86,864790645331632192),(95,12148031637),(97,76775976839298466099593249),(99,10920720214906877714455),(100,869298094726373546),(102,105557411602469),(106,19932356653),(107,1474612),(109,16913465524),(110,7084234324778437484589),(111,130881457555898974932819993),(112,215421515808933400127878594564),(115,1153060609472299052),(116,140754468815036),(117,8376949636327341983770926417281090),(118,563003284097703961),(119,10604445847),(120,12215058583),(121,12215107735),(123,126041880452160737408950278),(124,9298280530965011636268),(125,16711630906),(126,77378373745326616365760556),(127,59156893062011653262603468103032651782),(128,7708107968794144530410048858595334),(130,28319716500493599397737310009159017963693723926532),(131,4612235486722341052452),(132,10330573015638689914885),(133,5192910935131994583077511188709528),(135,7969822202239789465736),(136,27985420333),(137,229268844355629),(139,1022576859644963048274944081926),(140,139101174407321),(142,100617461948569),(143,1396172513025105942),(144,130857454583910),(147,2150123604822501389363800002658310),(149,74961518230278986056048684),(150,27649302581),(151,7084234340173814669336),(153,1053963817161850908),(154,38388006895662307666591773),(159,693304454018111067058216312852),(161,103367843486943064868970521),(162,12618144956902162227225),(163,103366736668787292517097497),(167,16913465453),(170,136350314733717),(171,869298094726267024),(174,871586260369323980357859016729),(181,76171513983534900755931161),(182,7969862734088089313425),(183,8389091381),(184,9482770505093406785580),(185,15238127531680229376025),(186,1396168114978594847),(187,1396176911071617071),(188,46524764867941886511574046668503588884),(189,6973684497164993396764),(190,572013781484757028),(191,851279846449315884),(192,106114550341785),(193,10403119255),(194,95668317429856),(195,14966546529),(196,247727119113830408),(197,9335174027359237701696),(203,1024053),(204,13577299093589378981981),(208,14610114065644726231046),(209,1153060608666984492),(211,1157564209166483480),(212,8389042221),(214,235303877705764),(215,158470228893074475671022075910),(216,21104029974466313015501873017417662470),(217,572024229798330418),(219,88521357631584),(220,103366643851308),(221,138550679355445),(222,140754468429933),(225,88521223381088),(227,88521223315552),(228,106113677893728),(229,869295344202227814),(230,88520954880096),(231,106113677860960),(232,106113677795424),(233,68726389399605),(234,94905178124557991190716445),(235,7084274890716363227233),(236,14094726672420039966767),(238,1711436584387452957),(239,1139529466135355549),(241,1860043274912636963),(244,131403116503085),(247,19864592422),(248,1121499673456255129),(249,302086991847196984601066487833),(250,869299193969549478),(251,1387247236178477109),(253,162730741014533),(255,1387138925356851205),(258,1032535084664145796850864300038),(260,127556637737062),(261,99516876611628),(262,99516876365868),(263,12080947245),(264,90720582008877),(265,1153060608599924780),(266,130857454321766),(273,6789217052025824952348),(274,10847144912193109418018),(275,76168082456757537329307673),(276,824252201304350822),(277,100617059360870),(278,30829600855720030204313616),(279,1148557009912004761),(280,175926222970911),(281,3984933617465307611153),(285,139100503080984),(291,16979828780),(293,96218744381484),(294,102816082649132),(295,129204361715756),(296,102815814148140),(297,1058437182904361004),(298,129205167022124),(299,9334921798841198207120),(300,563017029805178933),(301,106390158035981836828803097),(302,188187742118635093167718842372),(303,1053937981793255469),(304,563006581827207188),(305,13135225793751055917101),(306,9482766001496397414553),(309,3984735438192324542476),(312,97318255829036),(313,69827377815588),(314,9408681751337839542375),(315,9445602263284059660469),(316,9335110950025614884908),(317,8707709976289286914092),(318,35737684910105),(319,6789086398157802405912),(320,8117414157133615767596),(325,11879571501),(328,13221798050),(329,12215214247),(331,1139515171947372588),(332,1878069771338743844),(333,1917125),(334,1121501872478748696),(335,68726389317670),(336,623976791680692890493579173947),(337,97318457180205),(338,130855172620390),(344,1720444884026663003),(345,76775976857343103259377708),(346,24696717357),(349,103366240190508),(351,1777760),(357,1153060605378601056),(358,262466260464985212474892763140),(359,136901345706137),(360,3578961113415510368281),(366,228702780891161),(370,29319439808961765628231684),(375,16712015974),(376,1387137825308385305),(388,16040960204),(389,68725986828317),(392,1139547609687924924),(393,1121495823554445356),(395,140754199969888),(405,139100905971756),(408,103916399665196),(410,139101174472748),(411,103916399468588),(412,139100906020908),(414,106115557138476),(417,106115556941868),(418,702645108444725271),(420,103915996815404),(421,2435262984144590053404),(423,139100905775148),(424,7084401006900703100973),(425,9298023808194401501229),(426,9298010295745849294893),(430,1139547609687924923),(433,139104127393836),(434,9297978736455878959163),(435,75263602088697211659649160),(438,9334921799935877095474),(442,140203773485158),(443,311994439915961126988795740166),(445,16913375277),(446,103366643703852),(448,130307833036845),(449,9187311814704246554678),(453,4686036001304657485869),(459,139104127639596),(460,1139510222467006508),(461,140203772993638),(462,16711614566),(466,60480052191285),(467,427415755685924351889047673847804501999620),(468,1139516820879220884),(471,1333196347155464228),(472,115464000900485858732531741),(474,9187347846252058173484),(476,38387195238940656766492694),(479,163421989087109479419942584324),(480,9335174027361385979948),(490,178125984538628),(491,842272647127662636),(492,66497856761725583470239788),(493,29016544167688114276597769),(495,1058450378654703660),(496,21878325319),(497,202318528774189),(498,869295345544495148),(499,136901815607449),(500,1878069770667384887),(503,855787295844098092),(504,99516742344748),(505,140754468184108),(507,103367843486943064869093398),(508,1022608594833284245516976848983),(509,432390099079135236),(510,17181909094),(511,1824016129241743426),(512,14648101939498054819846),(514,1139540462862295084),(515,136905170927718),(516,136351589900332),(518,139654889193525),(519,1657509388208570384),(521,9150440845656489754726),(526,1058449279075696684),(528,140754468577477),(530,140754468577468),(532,828762947690102886),(533,10604470301),(534,633891799004123800033536974944),(535,846776246687924268),(536,9445705857618750447712),(537,1783450743219552262),(538,25703145525),(539,7010609527556261994599),(540,139102986403884),(541,106115490029721),(544,1603340845535633453),(545,846777897163448364),(546,1139531665762648108),(547,14027432032),(548,1153060608666935340),(549,114912723607648),(550,14026940512),(551,136902151168096),(552,140754468184122),(553,141304224292960),(554,1139541010066882604),(555,16711884896),(557,1139541010738053164),(558,572025879065452597),(559,141304358969440),(562,12148056108),(563,141304224751712),(564,108314043392044),(568,141304358510688),(569,141303955857504),(570,14563876960),(574,141304359002208),(575,1153058405952462944),(576,16980353120),(579,208915598762029),(580,139103053258848),(581,15643388465343460237338),(587,61662301196849937130192940),(590,32040076413534073833144348),(591,37480611536681379310354460),(592,9445705857621770371168),(593,14832345184),(594,139103053652064),(595,140202699120736),(596,122610378874976),(597,9445723876418527690848),(601,237501759914020),(602,1135028615823720545),(610,68726725369959),(611,5608481266640972120088),(613,9445732885817342558304),(614,14966571105),(615,76774907085813264256581728),(616,1157564759123951713),(618,115154870340786686196981849),(619,7121271974842505527324),(622,1157564759124410465),(623,1139514621720789050),(626,136354273919004),(628,14765203589),(629,140754468438112),(630,1153058406153789536),(633,1751925545827958790),(634,1765436344710070278),(635,1841997538375368710),(636,1837526928123854914),(637,1769972933713297474),(643,262470491963644309505084358662),(647,102266795630643),(649,14462819345579271913478),(654,767542773920603402427797995524),(655,7464241203558369405907953655201798),(657,15680218904191849070596),(658,6490633545776634918179284158177286),(659,188180789725234124029280960516),(660,309517654397503338270587019270),(661,1144051209113960601),(662,7951650389209365051915210374381574),(667,869295895300251796),(668,139101174464608),(677,208915598762076),(678,23891632173),(679,262470491963644302907209203716),(685,1351122222429011997),(686,139104932921440),(688,1603446399255814180),(692,3911115109378961195012),(694,4685950429615417294919),(697,7969862734087149789334),(701,869295343665225830),(702,13503584176538450182190),(703,534848434431306750442224124006),(707,106114550341728),(708,69825901010989),(711,56629211390007),(712,1523770),(717,563003284097572889),(721,1153061704621613152),(737,2150123604822501335320604474130436),(738,311994441502579287808666877956),(751,140754468831328),(765,77380624522828130177482777),(767,4612172457768370216996),(773,34088551882790),(774,6789217054774604021788),(776,1121501872479477824),(777,2804215866271046090756),(779,14499438098204019703812),(780,14647012050793696116740),(781,25942680000359466078481550488527759928556655788036),(782,175926222725137),(785,139104060145760),(786,292766414929109017),(788,3481897),(789,7121271958905895845984),(790,3547417),(791,208915598368813),(794,3252489),(795,3318025),(796,463903200769318932),(798,30240126844948),(800,3350797),(802,60480052109348),(803,1932097568133750796),(805,15827531609519291531283),(806,140754199298144),(807,126940679326662691903455254),(808,136902150922336),(809,15938536370522813063194),(810,15237560095721850101786),(811,1153058406758015072),(812,56628808687661),(814,3449113),(816,3449129),(817,25502392442),(818,195721459154989),(820,3416349),(822,3514653),(823,3547421),(834,35736544083976),(835,238718270591762452),(837,3547433),(838,3186987),(839,3219755),(843,3416365),(845,3481901),(846,3547437),(848,136345952133145),(852,3547445),(855,84633957394964006148743193),(859,3383611),(862,732889520465330721990134472710),(863,69827377815597),(869,3547457),(870,3187055),(872,3219781),(873,3252549),(879,262472608100405034159400132612),(883,3481969),(885,4612122903329330618397),(888,3383639),(906,3514721),(911,3449189),(912,4612235514212950507556),(918,100066430844982),(928,138549337817212),(930,9408843883125394456732),(949,14647012061241271173124),(968,105563988983872),(972,1139516821349032106),(1007,128656551936028),(1032,1135012122008674428),(1051,175926222757905),(1053,1139547610761666747),(1055,855785096552423587),(1069,1153060609472299036),(1079,139103926198300),(1081,1135035763789889564),(1083,128657692524572),(1085,162731278049318),(1105,12986944725439058542621),(1107,12618009843414642122777),(1109,1720444884026351671),(1112,3416373),(1114,208915598770235),(1115,3449141),(1116,1153060608667033781),(1121,169328482099220),(1122,169328750534692),(1123,3481957),(1128,3383607),(1129,3210026235240525332505),(1131,3383655),(1132,2941285),(1133,495455339551318061),(1137,140754199961753),(1138,3416445),(1140,1630311),(1141,762647535842285814455130685465),(1146,20669980725),(1147,140754199945369),(1155,169328750534701),(1156,101167217803417),(1159,24696963117),(1163,1148554808674230453),(1164,139104060145821),(1165,175926222757913),(1167,19864657958),(1171,3383679),(1179,309521886043776935682948923472),(1190,911156513711635655143947747334),(1194,69826236964900),(1197,314473646274705433077383626832),(1200,1153058408301519029),(1203,990910678432129177),(1207,562987339836850188),(1212,16644325508),(1215,3416421),(1217,4612235516958575198220),(1218,1860056471669530677),(1222,1139547609419489464),(1236,534845714311278596982515622036),(1243,1148557009912398040),(1248,1121499673590669460),(1255,208915598639149),(1257,1153060607593242781),(1258,140754468429981),(1259,14093884496543493054526),(1260,1148557009912299708),(1265,1144053404110143532),(1266,1657394489109307472),(1267,139104932602009),(1272,16644472869),(1273,196266382737444),(1277,196819964190758),(1278,1144053402029096988),(1282,202317388062737),(1283,195720318345252),(1290,139104865829085),(1295,162734633574436),(1296,1711563579860025380),(1297,563009331411771447),(1298,195720318058549),(1305,3514649),(1312,1917132),(1316,1157562001888608352),(1317,233653133565988),(1322,103366442524825),(1323,140754200043673),(1324,196821105041478),(1325,26598544986030913685192712),(1327,11437373172956055093273),(1328,68726725247056),(1334,1396146124611698710),(1337,100615380787239),(1338,19864657928),(1341,1711437685778554909),(1342,1711436584387567645),(1346,1720444885033271358),(1348,1387141124380196884),(1350,1153061707239088311),(1352,169328482099245),(1353,563009333223661604),(1356,1396172513494884405),(1363,38388006895661207014055961),(1365,15533545678125857538068),(1367,1351173903703449636),(1370,11437733474670140080153),(1371,314470320990737138909272211462),(1375,1148548761762881719),(1380,12215083159),(1385,3023145),(1389,864726316518416407),(1392,1135044010932404326),(1399,136350516134029),(1400,572024226576744495),(1401,1157564209166270528),(1402,11068532857726914764817),(1405,10330613578821393350673),(1406,2576128492272046993798200480104454),(1409,459406197741830160),(1418,12482699315),(1419,1121499673590669476),(1422,14093884482798926413883),(1423,60480052174893),(1428,101167352037528),(1438,16980459741),(1442,1139539363417817152),(1443,1121524413205626944),(1444,128656552230976),(1446,147889414774788),(1449,94905178111042243969392659),(1450,140754602025023),(1455,1720444883153936415),(1456,24697102443),(1457,23891632164),(1459,3023157),(1469,210015244214319),(1475,386269332112014665571836854288),(1476,869298094457921684),(1478,107605392691590576122208299),(1481,23891640355),(1487,1396148323769114649),(1488,19864428549),(1490,162731412267043),(1491,983013854138461361278688575494),(1492,3800322045599230959641),(1506,563003284097818649),(1507,69825901060151),(1509,4685909891718796730393),(1510,85837127659277656353087508),(1511,1121496924677243028),(1516,14093884496544365551703),(1518,68727664820269),(1520,2892057),(1521,68727664918636),(1525,1153061708111528111),(1528,572025879065755686),(1529,59380540563501),(1530,195720318345261),(1531,6912663597),(1533,4685936919363606429718),(1539,1153058408301600951),(1544,96722035391356630511132681),(1545,1441205211435032607),(1547,8523669549),(1550,1148557009912266936),(1553,4686022493257306218583),(1555,118753497489429),(1556,1148557009912447166),(1557,84628386433217747979804692),(1559,495452590436909126),(1563,35737148063752),(1566,175928370536473),(1568,436884901674262557),(1570,12618469214426132832278),(1572,195720318345269),(1575,140204444229785),(1580,23891640387),(1581,169328347652115),(1583,1157562001888378944),(1586,563009333559304221),(1587,175928370536465),(1592,196271215050844),(1597,106390084249006641569308697),(1603,14021128846213328371780),(1604,68727664861229),(1605,140754200043703),(1606,1603450799382765604),(1607,17181909176),(1608,8389042184),(1609,195721459195957),(1618,195721458909220),(1619,56628540252196),(1625,1711436585126076507),(1626,59380540563509),(1629,12215050385),(1631,195721459195940),(1633,1950091077801508884),(1637,136351589875861),(1642,20670013493),(1643,68727664861220),(1644,9408681751338913300631),(1652,229256563753005),(1655,195719982391341),(1665,9335174018563144925248),(1668,56628540252205),(1671,21542969466),(1673,1153058408301519001),(1674,16644915404),(1675,139104865853484),(1680,68727664549950),(1682,67627213299748),(1684,208915598680141),(1686,1067482317055295675),(1690,68727664386060),(1691,76166901721018333038616601),(1692,59380540547122),(1695,120960775856261),(1696,1139539363417735222),(1702,120960775782533),(1704,21542395957),(1705,35738289102901),(1706,292763115253375001),(1709,59380540596277),(1715,1121502422705283236),(1720,1351139265396187178),(1727,1387138925356883993),(1735,11806353092076055748637),(1736,846777347407552660),(1737,169328347815956),(1738,824258248618221716),(1747,1148520721598955670),(1752,95668116070537),(1753,139100570427549),(1758,175926222970927),(1759,7969822190145161576593),(1761,563017030879166500),(1762,9298028311789867204636),(1774,9297888682611179692156),(1775,1116992224263086229),(1777,9335169494620203024412),(1785,175928370536477),(1797,195721459195949),(1798,196819964190775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2296215 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2274242c32b09d5 0x30c32684fd005a 0xc4c3f587cf10ce 0xacc00081710606) (w 0x252016c171062e 0x117c180833d007a 0xa3c04b403d805a 0x117c18b4095852a)) (q (w 0x2d547064171805a 0x88446888d705c6 0x16cc054428f81c6 0x34c3c8837d0b22) (w 0xbdc65f81ed05ae 0x213a054c03d02e2 0x117c054871b051e 0xbdc410829d005a))) (q (q (w 0x22054c03d02e2 0x10bc16b828f841a 0x117c05483fc852b 0x2a601e8857005a) (w 0x1ee43ea8d0f1235 0x3482171c58f0567 0x10be2d982b306b2 0xc0c054831305ee)) (q (w 0x164215dc2bb02e2 0xbdc41881b91a6e 0xaec3e683130fd2 0x13ac05481710606) (w 0xff2054c02d08be 0x13f41f4417188be 0x5c411082e10d5a 0x215c41082af15b6)))) (q (q (q (w 0x117c18b82f7053a 0xaee2d982e282e3 0x5ec171c5511445 0x1f320bdc3490faa) (w 0x5ec21788311a6e 0x11fc18b82f702e2 0xcc419583490b22 0xb422f803d0152)) (q (w 0x6ac4698886805b 0x17d401ec8310f9a 0x5c61cb8b3c8153 0xf419585d30ba2) (w 0xb5201ec02d0152 0x32c1f3830302fe 0x5c44ec403d807a 0x2a619585f50892))) (q (q (w 0x16440b8c3310371 0x353201ec03d02f7 0x5fe23b8009017e 0x1f820dcc33106f9) (w 0x6ac0dc859111a6 0xfc43ea82cf0f66 0x6e6016817f0416 0x89e09e85bd044d)) (q (w 0x89c2d9813d0565 0x89c37587b8844f 0xb410582cf044f 0x6e2159c1b9007a) (w 0x6e601e802d044e 0xacc0dc828f059d 0x16f401680f902f6 0x10a4004403d807a))))) (q (q (q (q (w 0xbdc1678bcf01a6 0x164201ec03d08ca 0x5ee2c882a10576 0xd240dcc0d10529) (w 0xf40bd802c844f 0xb20bdc1710152 0x15dc070428f978a 0x27ec0818afb0212)) (q (w 0x1b0436288d70cba 0x1fa44328887187a 0x386016828f0356 0x3843e6812f0f65) (w 0x5c42c880a9005a 0x2fc0ed80af042e 0xbdc2328bcf1652 0xf61cf803d02f6))) (q (q (w 0x3863e6830b0f65 0x384236828f110d 0x1644054802d007a 0x118201ec22702e2) (w 0x32c23d82cf08d2 0xb405480f9007a 0x34c10682d6807b 0x2a41cc80088153)) (q (w 0x116421c40e18656 0x20ca070c32b01c2 0x22242c88b1711a6 0x1f3c061817108ca) (w 0x30e01e800107ce 0xb2081c37d0b21 0x2f143e741098dd6 0x1fac084883300fa)))) (q (q (q (w 0x30c19883490b22 0x401e80e1113a 0xcf46b3403d805a 0x216404e83fc8187) (w 0xb4061885709a2 0x2f84615409d807a 0x272061c19f04b6 0xcac054409d88ca)) (q (w 0xe62054c009013a 0x10e404e80a908b2 0x40a04ec09d0656 0x4fc32d88e514fa) (w 0x2b43ec8b171042 0x245c004829d10ae 0x2bc06980d108ee 0x2744ec803d005a))) (q (q (w 0x116414a409d852a 0x105c12e409d813a 0x1c7c0a6814b0a12 0x1d9c3b082030cde) (w 0x15443318cd709fa 0x2bc2d9878f073a 0xa740cf83310b22 0xb41a487d90932)) (q (w 0x76c164832b10ae 0x27419e80d30f22 0x2ad412940a9807a 0x11840bf829b109e) (w 0x1d6c4688477053a 0xcac42b85b30cc6 0x2a45e78821055e 0xcc42c8833d007a)))))) (q (q (q (q (q (w 0xcac01680f9013a 0x32fc1ce402d813a 0x1c7c01681ed058e 0x16442d986630ec2) (w 0xcf419588570662 0x20ca016c03d013a 0x12aa01ec00100fa 0x93c2a1407d822a)) (q (w 0x128c0c2804c813b 0x356c54680fa809b 0x1ee2054c2f7004a 0xb401240ad8476) (w 0x3e61098d4081a7 0xc3c1698443017d 0x42610082048207 0x1c7c62d80ff0a15))) (q (q (w 0x16fc3b387610d52 0x1dec100855104b2 0x4560e5807881ff 0x13d2097c5511b85) (w 0x3fc30b84170c8e 0x1c7c0ff8c5b1726 0x1d9c3b080df0d52 0x6b412c85bf0eb6)) (q (w 0x2bc423987db0ef6 0x154410082a70b5a 0x43ec86030fd2 0x3ac38d8b6281bf) (w 0x8cc1b98ab7170e 0x1f841a2846d014a 0x154406f848f092a 0x1ecc3ed877b0402)))) (q (q (q (w 0x1fa42d68af108e6 0xff400087d90c06 0xc0401287d5054e 0x1fac00087d905f6) (w 0x289461385be81bf 0x22c44bf88e50582 0x236c109886e81d7 0x1f5c41d835d0a8a)) (q (w 0x1f643018575178e 0x11743f440ff8002 0x37c180802501fe 0x43ec82fb0faa) (w 0x15443f440df8fd6 0xc1c153836d1a72 0x1f5207fc7d50572 0x2fdc109413f83a6))) (q (q (w 0x4fc3f484250fbe 0xae418385fd01fe 0x1f5207fc7d501be 0x3fc012802d17ee) (w 0x3b401640ff87fa 0x17d43ec83070fd2 0x1ecc07f85fd08be 0x65c3f440ff81be)) (q (w 0x7e458801e827f 0x80461e817b8d86 0x1f64012877b035b 0x22c408941d38f66) (w 0x3bc09c82748227 0x2a46ad84a70fae 0x4fc2ef854507fa 0xbdc0e9845f004a))))) (q (q (q (q (w 0x2a607f82fb01be 0x1f5206fccb505dd 0x9410082fd194e 0x2a403080a90606) (w 0x1842fa813e80c3 0x943ec80010fd6 0x18605483050606 0x4fa07fc45f09d9)) (q (w 0xbbc2d341398b7a 0x74e030839c827f 0x1f5455f823f0e89 0x287c2b787d704ce) (w 0x305c3f58645116a 0x1c7c34e868b0ec2 0x7f40e98cbf0e4a 0x4e4012802d0ab2))) (q (q (w 0x18423b8c1c8273 0x26320e9c1390fd2 0x4e43f4806108ee 0x74c3f580010fb2) (w 0x4e6065829480c3 0x177a006c00d0011 0x1cc0b641d388fa 0x76e22985de82db)) (q (w 0x14e20bbc1770b19 0x2041e24205866a 0x18603087e6841b 0xa113ccd50b21) (w 0x1d8438f802d1c16 0xf9a127c02d03ba 0x93e127889d0682 0x7c2129c47308fd)))) (q (q (q (w 0x94c1278061067e 0x184180853683e3 0x93e03080d11136 0x1d8438f8e0b0739) (w 0xc04301889d03ba 0x382c1774253805a 0x17ec0ee87610e3e 0xc0412782530b4e)) (q (w 0x922127c89b005a 0x13cc0588491179a 0x1b3c30985690d1a 0xf5414381e10a76) (w 0x7bc487826715ea 0x15545d085610a22 0x25fc34b866903fa 0x1b9c36286610d86))) (q (q (w 0x1ebc129cdf30d8e 0x216444d802d10ce 0x2fdc10a425b849e 0x167c16b853d03ca) (w 0x77c6d989190536 0x2704419847702fe 0x227403a834d0962 0x96c03080d101da)) (q (w 0x226c016824f10b2 0xbbc5d4883282ff 0x16944b080a901f6 0x119c18b82cb00ea) (w 0x25ba03ac45701ea 0xf8c35e83fb0822 0x18741d183ab03f6 0x44436186830e7a))))))) (q (q (q (q (q (q (w 0x5fc3d78075113a 0x1d644d802d03fa 0x317c054c301062d 0x5fc44d807510b2) (w 0x15545f9800280eb 0x1f3c0f88611007a 0xf644d802d00ea 0x18203ac1c900c1)) (q (w 0x344030417f8372 0x6e60fc855a81a3 0x72610b856f080d 0x207443d8263121e) (w 0x22c407b41df807a 0x79623d87ce81ef 0x7c601e81971039 0x29240bdc17b1be5))) (q (q (w 0x35543e7852b1a26 0x20741cf87af0402 0x79210ac89b007a 0x2bcc17d898d0bf6) (w 0x7c444e821510b2 0x2420f2c8331136 0x2272048c85915e6 0x20cc048821583e2)) (q (w 0x24644d81e500c2 0x16a4423833b04c9 0x226c00a82fd0a56 0xe7c41988670aaa) (w 0x12c4048803d103a 0x93e10a81e500c2 0xfcc25882651135 0xf440e840d069e)))) (q (q (q (w 0x93c0f2825b80c2 0x1844f1840c849f 0x211a12ec03d103a 0x226c00a846713a6) (w 0x10342aa81ad0962 0x97403088670f5e 0x2440f2824f0f9e 0x1272048c03d103a)) (q (w 0x1d8413785c70836 0x22dc2d885af0d36 0x156415e81070d4a 0x7962518060820f) (w 0x182127c9d500c1 0x2e44fe425d800e 0x8741af860a84c7 0x207406f809084cb))) (q (q (w 0x37e44d8551007a 0xff213ac34300c1 0x244153828f9a72 0x177c2a2803d103a) (w 0xa8644e889b1492 0x226c22b85a501be 0x614015809481bf 0x33c032828108c2)) (q (w 0x1c19b80570012 0xb8c15040578946 0x226c06f8c5f0122 0x15c0fc8106812b) (w 0x219c09e8095108e 0xa8422b8091054e 0x15e44d803d103a 0x1d846de82310201))))) (q (q (q (q (w 0x6841d540958d8a 0x25445b8dbd0802 0x219c048803d103a 0x3dc36140958f5e) (w 0x317c02b8061012a 0x219c3d782a101be 0x15e44d803d103a 0x226c42c8af314ad)) (q (w 0x226c0ef825a812b 0x1a9437388c70c52 0xf440e809111ea 0x7c444e80951882) (w 0x15c048803d103a 0x226c2de85fa812b 0x37e3e7821510b2 0x25406f8af30429))) (q (q (w 0x98c40e40df9136 0xbbc44d40f7807a 0x3dc1008686820f 0x134408382211a12) (w 0xe7c18385a90b56 0xb6404a87cf01be 0xf440e8091054e 0x226c23b80571136)) (q (w 0x15e0628060807b 0x246246849908c2 0x1c5400582b11299 0x135401a89270dce) (w 0x2fc43ad87630eca 0xf441e580910b7e 0x2462a885750b5a 0x1cfc2f081990b7d)))) (q (q (q (w 0x1c6c38f89270ec2 0x154427e80910a12 0xe72048c5750b5a 0xf40488095860a) (w 0xf9a048c5bd09a2 0x65c40540c58652 0x447b8a5701bf 0x92048c091007a)) (q (w 0x194207bc47311ee 0x184406f40918122 0x11ec048803d0002 0x41e2ba83a48123) (w 0x6662dc82a90365 0x305c25f83b50b22 0x20c46038473110e 0x11ec048803d13ce))) (q (q (w 0x66625f81988343 0xce425884ad092d 0x66441a80298052 0x6664278467182e) (w 0x68442b882111c6 0xf40008091020e 0xe7417e8382820f 0x77e56483248343)) (q (w 0x7c64878b671521 0xa61ce83050051 0xa441a84351155 0xe74182885703e2) (w 0x24a10ac0010342 0x20d4096836b124e 0xeba049c4670002 0xbbc10082150ade)))))) (q (q (q (q (q (w 0xa454886a50c52 0xe7418288570126 0x41c00081a107fa 0x221a083c091007a) (w 0xc0c2aa839d1846 0xb406285910b72 0x414e83e70682 0x9414e80f701ea)) (q (w 0x407a8091020e 0xd8c5204091807a 0x2e005808e818b 0x245a047c1c300c1) (w 0x21a07bc0910906 0x32d4418410782da 0x10cc0518a74825b 0x1eac35283610c52))) (q (q (w 0x9940cb88f51aa6 0x70e1b9851e8147 0xc6418d8241024d 0x6a60d48898824f) (w 0x2faa10ac4570861 0x12c0434231872a 0x11e4083404b85f2 0x96e1498542820f)) (q (w 0x6c1a1812b0b21 0x4d403087a710c6 0x4d60b587cc8257 0x5ae25f846d07f1) (w 0x6c095809b0b21 0x1e9c43180d713e2 0x6e0308343105e 0x1c64468862d0209)))) (q (q (q (w 0x2dc05883730e1e 0x38c06180a518f6 0x26e24c84bf08da 0x24da05bc2f101ad) (w 0x1932061c4150816 0x1bc18f410588e6 0x98e2048d948257 0x73602881cd0245)) (q (w 0x7320b2c16500c1 0x32c13141cd88ea 0x9966ef82d484c7 0x43e4bc804f021d) (w 0x1024132820b1211 0x22640a78a228417 0xa06564811a84cb 0xcc419582650b21))) (q (q (w 0x82c17f88550272 0xe8a09cc263105e 0x20ba105c1110d86 0x2d4a131c8551446) (w 0x141c30c8245056e 0x11f426742658866 0xa8618082228527 0x242158c24700c1)) (q (w 0xd411c42b3989e 0x5c36f42398062 0x1b3c366857c802f 0xaf619980608577) (w 0x1e1a163c33700c1 0xb26019803514da 0xbb212fc25f064d 0x27e17981f5013e))))) (q (q (q (q (w 0x52c0a6805b0b85 0x21cc1ec803a8297 0x1e03080071bba 0x111201dc47d0079) (w 0x1e9c0d6414d895a 0xf42fa87cb059f 0xe5c31181a30002 0x68e19c814d1482)) (q (w 0x8ec3dc8d511b1d 0x401e81d30c4a 0x91c2c88061072e 0x17d416741a38346) (w 0xf211dc001007a 0x173c11d81d30002 0x8ec0d387ca8477 0x29041b184ad0b9e))) (q (q (w 0x2e8429141a38346 0x69e30e8629187a 0x8520d1c0f50345 0xb1405c8061030a) (w 0x8c428687250d52 0xff414d83eb09fa 0xc1c22b85a50402 0xae4000803d062e)) (q (w 0x29241e8839f01ea 0x226400087ab035a 0x247c53983a0830b 0x1a9445b86290d8a) (w 0x3bc05c819d058a 0x118425185a300c2 0x401e820101ea 0x364098864a842b)))) (q (q (q (w 0x15a436782ad09e6 0x14342a983d50c26 0x13f4503821f0436 0x2e845b1804707fa) (w 0x18a4463891f047a 0x2bc16286a70d4a 0xc5c1838185042a 0x6b410084571492)) (q (w 0xe7c44c87ab10ca 0x36600080f50572 0x3620c2c35b03a9 0xb4403040d9832e) (w 0x16420d6c0d90346 0xb3c2fa89d3118a 0x22c40fc81ad0962 0x3640d183ab0d86))) (q (q (w 0x6b60d58001007a 0x1320eac45100c1 0x14f41188c2907d6 0x18423084211482) (w 0x12046c982f1015e 0x115c4db81d30346 0x36423e8317060e 0xae4000803d035a)) (q (w 0x22026c39f01ea 0x33646d342159a7e 0x8fc0f5821506a2 0x1a6c11a8d71042e) (w 0xc1c02686a50c52 0x7e407a8457062e 0x151423e84eb0902 0x74c0d182b9041e)))))))) (q (q (q (q (q (q (q (w 0x3640d68001007a 0x54228404d873e 0x134431827d00c2 0x74c2a2847d0346) (w 0x401e80d9035a 0x13623a8966802b 0x36618b84570859 0x371209cc02d0271)) (q (w 0x8bc04841a3866a 0x74e0398256835b 0x9da048c0ff0121 0xf2c2b440ff85e6) (w 0x85600a88ea83f3 0x30a117c5490989 0xa4c25540c3892a 0x40e01681028463))) (q (q (w 0xf2075c20101d5 0x17d401e423b8bfa 0x95e2fc803c848f 0xf213bc38f0079) (w 0xdfc01e427d870a 0xab61cd803c8527 0xf2167c3950079 0xe2401e42d1870e)) (q (w 0xb8e1c9803c85ab 0xf2182c3910079 0xdd401e430b8b02 0xc4e22f803c861f) (w 0xf218dc4710079 0x17bc01e4325894e 0xcce2f8803c8657 0xf219bc5ed0079)))) (q (q (q (w 0x1764268403d8be6 0xd162ec84dc8687 0x1820a8c15100c1 0x54c0304137826e) (w 0xd46257806082a7 0x18219fc33f00c1 0xd340304347868e 0xcb61968060869b)) (q (w 0x18219dc33b00c1 0x704030435b8962 0x6fe0df80608383 0x1820e2c1c500c1) (w 0x30403040cf819e 0x19603280608183 0x1820acc15900c1 0x6d4030406380c6))) (q (q (w 0xd762448060836b 0x1820e3c1c700c1 0xd3c03041b7836e 0xd261a48060869f) (w 0x1820afc15f00c1 0x584030416382c6 0x1860ad806082c3 0x12d20adc13d06a9)) (q (w 0x4f40eb4355827a 0x4f609e835283af 0xeba1a9c2cf005d 0xe2a1b1c629168e) (w 0x2b4c487436d86d6 0x48410b856f03de 0x30409141218412 0x15bc195404f809e))))) (q (q (q (q (w 0x6b617e81ac8183 0x122a104c73d0b19 0x10cc09484bd0922 0x18642a786230b32) (w 0x1aa462d82150582 0xf442868725118e 0x104023847707ea 0x164c53a8ba1087a)) (q (w 0x151c2a987bd0172 0x208410481ad0a8a 0x38341ee821b043e 0x21243c785170a32) (w 0x1a0c394820109fa 0x86c30d41298e7a 0x8d45d0819f091a 0x15142a985df0b9e))) (q (q (w 0x1a9c0418d390cda 0xbc05c82a90c72 0xb3c3de8835044e 0x2a6441081ad04ee) (w 0xcdc1958357031a 0x4a42b7857515e6 0x1ab410088490f1e 0xd3c2eb41298d06)) (q (w 0x6361ad85450aaa 0xd3c19d89071069 0xd6c60b8d02835b 0x312439286a9035a) (w 0x6b42eb845b031a 0x312439286a906b6 0x664579418d831a 0x142c4588227037a)))) (q (q (q (w 0x8040c6812912fe 0x640a4419989fa 0xaac20e8613024a 0x2e462d819f0582) (w 0x2d2424681990f7a 0x154c233814d0bae 0x14340de83390a8a 0x25fc113850b19de)) (q (w 0x63409486691162 0x4a610084fd0f1e 0xff20a4c35b0ba5 0xff20c6caf30252) (w 0xb40ccc55517e6 0x636579818d01ae 0x2584094c1291015 0x208457983fd08ee))) (q (q (w 0xabc5fd418d831a 0xff40c682cb106a 0xee423b89611042 0x13f414e818d01c6) (w 0x11dc4b0882107fa 0x305c0c641ad909e 0x1a7413341bd805a 0xc7c1fb823f0df6)) (q (w 0x8cc41a84df1606 0x2f2c1ab837306e2 0x213c23680a501c6 0xe7406682f71042) (w 0x155414e818d037a 0x6b60d68467005a 0xeba0dec45b0809 0x7c4352856f0c52)))))) (q (q (q (q (q (w 0x68404980291522 0x202c10082ef031a 0x10aa014c3fd035a 0x2d141ef841d071a) (w 0xc1c0de833906b6 0xa406e82ef0022 0x202a008c1ad1016 0x175a049c1ad044e)) (q (w 0x1a9c38a845b02ba 0xa406e87bd0126 0x63400881ad1016 0x1a7c0b5884e8127) (w 0x20d42dc8093042a 0x80401487bd0022 0x6340d6880b05de 0xa637881448023))) (q (q (w 0x4617780110ab9 0x4600881ad0251 0x18bc0ee80d10445 0x33406a823c8127) (w 0x356016801110ae 0x16b429187630cc5 0x1141fe8c5f019a 0x156414e80d5008e)) (q (w 0x336016801110ae 0xc3c45383630ded 0xa7423b84610536 0xff41a1802d03fa) (w 0xbdc42788210022 0x44432d40d5873a 0x35405780d11856 0x215c427812107ba)))) (q (q (q (w 0x33414e802d0022 0xe7417b882105de 0x7bc0e4858c819b 0x123467486830e7a) (w 0x4442b8559019a 0x123467440cd805a 0x3765fb882081ab 0xbdc4b0809318bd)) (q (w 0x305c38f876101ba 0x4442b80cd1c16 0x215c06f802d08ee 0x79423040118022) (w 0x9dc195409380ae 0x3762158326819b 0x289206fc2010bfd 0x2152090c20113e6))) (q (q (w 0x9c419140118022 0x18c0b0412982c2 0x5761a38148828b 0xcca0b0c27d0655) (w 0xb44017416b84fa 0x81c549418d85aa 0x22dc38f8c8c8343 0xe9c1e98126835b)) (q (w 0xd2414a41bd86d6 0xfbc05f41c981a2 0x7c61f78740817f 0x7e2104c0d105a5) (w 0xe40f842158816 0x68e0d1806300ca 0xf1a0f8c24d063d 0xa8a10fc27d0636))))) (q (q (q (q (w 0x9c619583c7055a 0xa9214dc2b31131 0x211212dc30f04b6 0x4dc190429d86ca) (w 0xc140f842a3858e 0xa8e17182a283e3 0x8446d882cf107d 0xbaa152c04f0246)) (q (w 0x56402741e983d2 0x13e52a847909d2 0x1a74133823f01b9 0xb5426640dd8ece) (w 0x1da0acc3370656 0x3f40da81c50102 0x27e13e809e80ef 0x2e945d380b102f1))) (q (q (w 0x5b2058c68b0c5a 0x6341e240fd88f2 0x5e6149832a82db 0x108c20f807d08c1) (w 0xf14192808080fb 0xb0614982ab8666 0x5941be80650011 0x79409d81448597)) (q (w 0x4a609b81288277 0x1da0a2c2d50101 0xf7a167c27505f6 0x63419542d184ee) (w 0xa4c196831e85a7 0xa4c19683c285ab 0x238a171c0750636 0xc940b542eb8626)))) (q (q (q (w 0xc1e11d8a5685df 0x482060c3570181 0x3a190c3d1054e 0xce611e8235043a) (w 0x22a048c3030121 0x8f42c68169050e 0x1a0c39e83ab03de 0x157c088820b0d86)) (q (w 0x24442a808b83fa 0x3d40cb80d70272 0xeac14283da850f 0x1b1411e82350746) (w 0xcee35288b70c52 0xd7409982d11061 0xa8c017806302ca 0x2314057859103e2))) (q (q (w 0x18e10082c511ea 0x231403182c70b21 0x3d4100833b0402 0x4e406b8011011e) (w 0xd342e94063850e 0x226401d835d0267 0xd9a151c0d70122 0x8f441880af0082)) (q (w 0x1aa43458a91058a 0x155425942d183fa 0xb460fe889905a2 0x15142c882a90241) (w 0xb4401d85df049e 0x23c23a809307a2 0x18e14382a300c6 0x35c00a81970f99))))))) (q (q (q (q (q (q (w 0x35a047c0110392 0x14c099824f802a 0x35a143c03b06ba 0xa1c04742a38392) (w 0x1f32047c0630022 0x72440d42d180a6 0x164403d831e8677 0x1a5c2d981e70d86)) (q (w 0x9c13789830012 0x7f40b282d700aa 0x1b2c0d340098abe 0x7f445a87670ec6) (w 0x2abc18f40278abe 0xbc36183050d2e 0x6440db81c70756 0x9c2c882bd0012))) (q (q (w 0x3440f2855f03fa 0x65c06b808f0116 0x287c57040098022 0xf4428887250d16) (w 0x34417b84611062 0x169400a80d70aaa 0x7941898457062e 0xa1c004889905a2)) (q (w 0x23c0fe80630022 0x9dc0f483268013 0x18dc0244027819a 0x98c5c6826680c7) (w 0x1d8417a869d0e3e 0x40409186930ece 0x654142804100da 0xeac0f7823d0322)))) (q (q (q (w 0x4443618683106e 0x218c3d381fd0416 0x35c04880cb0272 0x1ee23a81970aa2) (w 0x22013c42b004d 0x103a03dc01100f6 0x13dc37787390afa 0x1b141648b63106e)) (q (w 0xd8446888c70dce 0x1a7c35288b706be 0xb6465388f51aa6 0x3042c6408b8402) (w 0x6b4362873f0746 0xc4c047c5df0a8a 0x306100882f1062 0xbac44c803b011d))) (q (q (w 0x35c100808b0182 0x22e008807b0012 0x46c09182e701e5 0xd5c02083a10322) (w 0xcdc195823d064a 0x1c9429e86cb0d16 0xf4421085111482 0xec24085df009a)) (q (w 0x4e444c81fd0aaa 0x4404580910196 0x35a03dc07b08ea 0x93c168408b832e) (w 0xcc4081408f8116 0x15bc189832a8123 0xd5c48d890f0f96 0x44410586c30e7a))))) (q (q (q (q (w 0xb6451185910122 0x332048c551011e 0x22d42c685910ade 0x1b0c36388e50dce) (w 0x3063e5882f1236 0xbdc08882dd0f71 0x15440608317005a 0x9dc19880be8183)) (q (w 0x22d40f6859107ae 0x25fc47281111442 0x1f2c417891b0d86 0x154404880c10626) (w 0x24008807b011e 0x11429186c68123 0x7f461b83ab008e 0xec24240bf8aaa))) (q (q (w 0x23c05f802d1132 0x1ec04882d1033a 0x1f2a004c0090022 0x1da01dc02d0272) (w 0xc6c160407785f2 0x2264167883080f7 0x20409d816c811f 0x115c03d84cb064a)) (q (w 0x1d413a81e50636 0xfb4140407b8012 0x15c04984ab02be 0x2403a831b08ea) (w 0x5141e4409183ca 0x1ec048830d0216 0x1d413a81c90636 0xbbc040407b8012)))) (q (q (q (w 0x1ec13e83c50123 0x2403a831b04ea 0x135c180882e80f7 0xc6c2af828e817f) (w 0xc6c0cc807a8183 0x2abc16a40cd8012 0x3040d6850f0d32 0x195c06688310abe)) (q (w 0x1ec10380090636 0x24c1e88a248183 0x1642066c7cb08ea 0x3d418682e3116a) (w 0x22dc4638761019a 0x2416c8a910d4a 0x18aa066c55f01ae 0xbe404984ab07da))) (q (q (w 0x79403a847500ae 0x1dac1ea81208127 0x106c02f863f0da6 0x1a64023804504de) (w 0x81c0d081ad1922 0x24c079c7cb0abe 0x1e9c44c80cd105e 0xc6c06b80c110c6)) (q (w 0x2a2049c07b0012 0xac03540a98636 0x1184226844705ae 0x594015c2bf0956) (w 0x794049833f01a2 0x2418d807500f6 0x7c42c382aa80d7 0x1ee19e831b0526)))))) (q (q (q (q (q (w 0x1ee41538551051d 0x35c18d86570566 0xff2049c0090152 0xb1435288c71926) (w 0x35c04980b90402 0x1ac004831b0152 0x80450f83fc8127 0x20c446186a50c52)) (q (w 0xb4405c831b0cae 0x2a406b806b0566 0x118a049c0930012 0x1bf444283e108de) (w 0x132c27d84b70db2 0x37c24684930936 0x73c431831b16c6 0x1a7c37880090f96))) (q (q (w 0x23d435288c71892 0xec06b89f10153 0x22643e584750aa2 0x87a060c06b0126) (w 0x30441782f90122 0x2418d87cb039e 0x2e840fc40918126 0x37c249849b0183)) (q (w 0x18a41008ca516c6 0x15446bf86a5118e 0x24c048889900d6 0x204192818e819b) (w 0xc742c38125078a 0x3c40f5823f0496 0x16cc23282d71996 0xc6c19e807b0b22)))) (q (q (q (w 0x297c1708357042e 0xabc3ad88d10d6e 0x2214071807b0b22 0x164445a80f505b2) (w 0x35c2a8800900f6 0x2440498899019a 0x28945b180c080f7 0x126c3528629118e)) (q (w 0x2e454982c50926 0x27a060c0d713e2 0xc6c41780c1067a 0x24403d814f0012) (w 0x1ee049889900d6 0x2462af81fd0151 0x35428883d10099 0x1362af81fd12fe))) (q (q (w 0x15ca054c18d04e1 0x3360e784751976 0x8dc06682210151 0x48c020804d0d06) (w 0x24406b82ff0196 0x73c0fe831b05b2 0x1063e584750012 0xf0c0ad828b004d)) (q (w 0x73c17c827d078e 0xa344d440278636 0x9c0fa85730196 0x20bc13e82f9078e) (w 0x1f2c0e784750082 0x226403580090636 0x297a013c07b0126 0x1061ab8293162a))))) (q (q (q (q (w 0x12aa026c329063d 0x74422686ad01aa 0xafc18d818d0082 0x345422684a08083) (w 0xc3c1928587005e 0xc6c1958333055a 0x22140208091857e 0x16645ee40418012)) (q (w 0x88438d88d105c2 0x19c02084fd1c16 0x9c2af80c08083 0x24c035889900f6) (w 0xf1c14580ee80cf 0x7d418d822b0b0e 0x2413e82f305da 0x3fc2c885b31912))) (q (q (w 0x3d4020882f00ce 0x24c44c807b004e 0xcaa013c0090636 0x9140934041861e) (w 0x1ae434c83190372 0x15540fe81ad1a4a 0xc6c1d684ea80cf 0xaaa035c0270012)) (q (w 0x9c004831b066a 0x24e29e838080f7 0x11d40ed848100fa 0x73c03d831b0656) (w 0x1f6004806b004e 0xc6c19284a90419 0xc6c19a84ea8153 0x62a060c0270012)))) (q (q (q (w 0x22e2066c30d0612 0x174c25280cd0126 0x2e431c40cd873e 0x129422580d881ab) (w 0x1041568a41005e 0xc6c195832501aa 0x9419783470b22 0xc3400480270682)) (q (w 0x14c19580cd0682 0x2418d806b00fa 0x24a020c0c1004e 0x1041994053884a) (w 0x106004831b00d6 0x161c2ea830b0189 0x5ac19a807b0152 0xc6c013827d02c2))) (q (q (w 0x14c2e8406b8012 0x2418d84ea80a7 0x1204013407b804e 0x107c15f823080fb) (w 0x1f40ed853d0702 0xc94035807b076e 0xc6c020816b02c2 0x242020c0270012)) (q (w 0x19a035c0d70cb2 0x218c3d380d70a1e 0xc6c18b407d8b22 0xd0403e80090082) (w 0x1ec1978347066a 0x20c13e8357004e 0x1aa03ec009031a 0xcd402082bf131a))))))))) (q (q (q (q (q (q (q (q (w 0x1ec19783410b22 0x2603e80270012 0x9e0cb8d531061 0x1992020c2bd063d) (w 0x165c29286c312fe 0x121c2e08cb31a52 0x8fc020406b8abe 0x1a741d1826706ae)) (q (w 0x1e9c03587670d96 0xaf41f3882f10c6 0x1062af8c6503fa 0x16cc1318c890005) (w 0xec2af80410b22 0x1d840ee40418012 0x22c020801080f7 0xd8419c826e8083))) (q (q (w 0x82c21f869d0d16 0x1ac2948c650ece 0x1efc01d81fd0abe 0x2402087b90eee) (w 0x273a020c08b0022 0x9dc15e849901ba 0xaec5f1406b8abe 0x11e4152407d87aa)) (q (w 0x144400c807c8107 0x99c12282410ac2 0x1d9c3b0869d0e3e 0x16cc45a8c891a6a) (w 0xec2af806b0b22 0x7b46c8811d0012 0x22c02080cb1b2a 0x1c7c03d827e80d7)))) (q (q (q (w 0xe746448bf50b66 0xec3e5855f05ee 0x22c020806b0572 0x97400640418012) (w 0x1ce42be890f0146 0x2d8c6de84f7053a 0x319c0138df3194e 0x231c10087ab1826)) (q (w 0x22dc36286a50dce 0x3640d883111ea 0x204416383df000d 0x1b14608823c800f) (w 0x7dc35288b70c52 0x11ec1008057000e 0x5ea003c89905fa 0xdda013c2010f56))) (q (q (w 0xe8c1d5890f0336 0x6b4362873f18ce 0x9c00385550696 0x8043e688650f56) (w 0x2400682d91036 0x16442c78002800f 0xe72001c8311132 0x37cc3628661143e)) (q (w 0x7f44188003057a 0xe44c830307ce 0x8440df8353107d 0x32c6ca804f0106) (w 0xc08e88990606 0x1cc12f400d8012 0xd540eb842b0806 0xa4401184610246))))) (q (q (q (q (w 0x4f4408883f0422 0xc08e8d95001a 0x22641f3847b0606 0x1c06580090076) (w 0xe02087cd0022 0x2407680150545 0x152c10a8c86800f 0x42006ccb309ce)) (q (w 0x22003c003000e 0xc00880070b36 0x215c00a833a800f 0x15845a6805e8047) (w 0x1a5c4bf826f0a22 0x1a143618047008a 0x7f40d58555187a 0x215c0048023004f))) (q (q (w 0x2262011c0070006 0x215c00a881b005a 0x8c12980070006 0x1c42b87ab10ca) (w 0x7a001c0030012 0x37cc34286c30062 0x2406b8201034a 0xc00882b1000f)) (q (w 0x44c341401f8076 0x10fc144800f14ea 0xad4487826f0336 0x1cfc34c83a30756) (w 0x7f42aa81ad0d8a 0x4400f800901ae 0x1642003c011000e 0xe8c1ab8359011a)))) (q (q (q (w 0xf4428887250d96 0x20bc23c846105ae 0x4cc12387cb1bc6 0x442aa835b01a2) (w 0xd3415c801f03fa 0x612003c003000e 0x13cc12482b70b76 0x18c4347861709f6)) (q (w 0xf2c0f080490c66 0x1634141853b00b6 0x9bc288856103de 0x19843738af504ce) (w 0xc435b869712fe 0x1b0436186c50d8e 0x6940fe83ab0d0a 0x7c00380090aaa))) (q (q (w 0x38406b40078022 0x1c0018011002a 0x3e01380108007 0x25fc12983cb0a21) (w 0x37cc61b86c30062 0xc0fe8555001e 0x1c00880090356 0x5a40b382de8007)) (q (w 0x1e1538177035e 0xc72007c06512f1 0x57200ac26d0282 0xd1c1e1401f84ae) (w 0x279c417402384ae 0x2fdc159882e804f 0xad400b826e8083 0x2264130822f1966)))))) (q (q (q (q (q (w 0xbe4183802310c6 0x1d8439f804104fa 0x33bc392871f0d3a 0x15540e080d7040e) (w 0x4b200bc0030012 0x15bc58f4023804e 0xc1c44c825702c2 0x1d840ee8bf70046)) (q (w 0x35c2aa8cef0e3e 0x5e0018009002e 0x382a011c33f0875 0x9e2af849918e2) (w 0xd0402980fd05a5 0x106001801704ae 0x1d840ee88b50c19 0x10444c8cbf0e3e))) (q (q (w 0xbfc1cf800903fa 0x1554001801701ee 0x95c32c81d4802f 0x2b2020c00301ae) (w 0x2fdc39286a905e2 0x35c00b804119de 0x5e42b7890e8083 0x1c7c39f86590b22)) (q (w 0x1040d4823b19de 0x2fa020c00301ae 0xc0464740458572 0x1960018257009f) (w 0x15140328bf3105d 0x95c1a0809f1172 0x2262032c0030082 0x88414f804f809e)))) (q (q (q (w 0x19419f809f008a 0x13a035c0030082 0x104032806b004e 0x17a027c0090006) (w 0x8fc320826903f6 0x10fc149804d09f2 0x28142ca85910ae2 0x1cfc3178cb3121e)) (q (w 0x1c7c34e868b0ec2 0x53c70580270e4a 0x8ec43187cb1132 0xc00481fd009e) (w 0x5e0328041002e 0x36c00fc01f0005 0x2262013c0030566 0x10643187a701e6))) (q (q (w 0x104026c23b07f9 0x5c001801f004e 0x124432a401f81ae 0xda41998265096e) (w 0x349403385c306ae 0x16c0dc8af50d72 0xa9c0d6869904de 0x8742a68ba50d3e)) (q (w 0x1a94463862903de 0x9e2aa82071522 0x10600182930f31 0x29d411280630cfd) (w 0x9c352862903de 0x164411382430482 0x99c02d823f0082 0x6b434c8af504de))))) (q (q (q (q (w 0x35c00f82070012 0x155412b87a710c6 0x9e07a80170006 0x16440fc84910295) (w 0x11042a6823f0082 0x99c0dc81fb1726 0x19ac34c8629118e 0x2e405b81ad0d4a)) (q (w 0x155401387cb033e 0x35c00f82070012 0x10a013c7a710c6 0x9c44c80090932) (w 0xc026801f01ae 0x14c0ac401f802e 0xc0409f40278682 0x8ec12b88988083))) (q (q (w 0x10401388988087 0x10c00f80170012 0x12540fc40278006 0x7ec5b185111966) (w 0x1a2c4bf88e519d2 0x15540fe87470e7a 0x1a0c5cf8338809b 0x16cc0888d350d5a)) (q (w 0x10fc2b781790b22 0x1f2c02683e3121e 0x96a020c1fd0082 0x33a468a86f3188a) (w 0x61c0af848d06a2 0xef401e8885096e 0x38c104823b0766 0x243c2b7888508da)))) (q (q (q (w 0x10411d87cb009a 0xcfc0688b89008a 0x7c00b80030046 0x9c2de837b0012) (w 0xa0c02d85c4803f 0x99c1378b630a22 0x10fc34e871f121e 0x29843b387610e7a)) (q (w 0x7c24c81dd0222 0x7f400b8009004e 0x9d403b40178aaa 0xc12b8012803f) (w 0x88431e4027802e 0x10652586b0807b 0x8040208037023d 0x10c04783fd006f))) (q (q (w 0x226415987cd002e 0x106013881b0006 0xff401e8c8b1061 0xacc3e680410172) (w 0x206c00180431132 0xcf40744027804e 0x5c00182570426 0x10619e817e807b)) (q (w 0x9c016803d1131 0x3c0304027802e 0x3e13a8081026e 0xf606b8197004d) (w 0xa6416484950211 0x1d1c39e88d10d52 0x10e2a882010e76 0x1aba027c1510645))))))) (q (q (q (q (q (q (w 0xa029c6a71466 0x10600b803d0082 0xf202fc33d0875 0x32030c0170076) (w 0x239414c87130406 0x30ac32d865d12fe 0x1544057888508da 0xcf414a819f0932)) (q (w 0x5c01e802d0006 0x240308041004e 0x3623283e48013 0xf40168009105e) (w 0x15fa001c003002e 0x15c0e082f908f2 0x2ac1b784328013 0x5430c8af50482))) (q (q (w 0x1c9435b81e30d3a 0x16e41038c490e36 0x2d405e82a90006 0x546618724802b) (w 0x184a00ac2071892 0xd1c29c40178436 0xf60de8002804f 0x1bc435081431109)) (q (w 0x20ba020c0030eb6 0x15c00484610642 0x64293400988f2 0xc15383730242) (w 0x33c11489788033 0xef411582e880c3 0x7140a48183005e 0x1840b28163036a)))) (q (q (q (w 0x17941ab8019105e 0x15e411f805515fa 0x2d84133826f087e 0x1dbc15a890f140a) (w 0x34940d6873f0d32 0xd1c60b820f0012 0x218c3d3889909ca 0xc00080110aaa)) (q (w 0x4d2004c0d7040e 0xacc60b83fd0c06 0xc00080110012 0x345421381648013) (w 0x16441118d2d077a 0x1f2c0528bcb06ae 0x2214011885b0bae 0x2e24022889909ca))) (q (q (w 0x44004833f01a2 0x88a00cc0030002 0x64180839d178e 0xcfc0688b89008a) (w 0xc00080110012 0x1554603812c8013 0xc000801108e6 0x5f406882a08033)) (q (w 0x6441881fd01ae 0x22642398105180e 0x4400482bf004e 0x70a004c0030002) (w 0x243c0528cb30af2 0x20bc02688850082 0x3440118b890f96 0x1644196819701ae))))) (q (q (q (q (w 0x155443187a70112 0xc00480010022 0xe741b680448033 0x3441808b890446) (w 0x640cb80d7067e 0xc00480010022 0x2341d9802a8033 0x34410482d702ca)) (q (w 0x65c2c880d7065a 0x1e9c15f81e50112 0x6403a800910c6 0x2600180010022) (w 0x640048c170209 0x2600180010022 0x193a00cc8b71555 0x394098819302ea))) (q (q (w 0x1b41ff85130092 0x1a4c34786350c32 0x153401e82490d22 0x234431488c714ea) (w 0x1a7c352821d0432 0xa9c3438d250242 0x6e435c80031522 0x9bc02d826715ea)) (q (w 0x15540fe80190d32 0x6e45d286128047 0x2f405a86990c52 0x8c0d681210d4a) (w 0x7f42aa8a91054e 0xc5424886528047 0x2d841338b7b0a0e 0x17402c83b10156)))) (q (q (q (w 0x1a643b786a900b6 0x2a2413586b90e7e 0x16e40fe85550032 0x9e00184bf0552) (w 0xae05781cb0245 0xbe42bd8885004e 0x20bc000801108f2 0x2443187a70046)) (q (w 0x8b2013c0030b12 0x231c1d88b7b1726 0x1a9435c876f00b2 0x2dc34381ad04d6) (w 0xaa401387cb0172 0x1e9c01181fd0aaa 0xc2c4800910c6 0xb9415a402781ae))) (q (q (w 0x2e4c51280bd016a 0x1a5c38f80190e7a 0x32411f82670d32 0x15540138591065e) (w 0x226400180010022 0x35c011882f03fa 0x6600488630f4e 0x1a9402d80590a45)) (q (w 0x7f42aa8a8904d6 0xbe40e640278552 0x2bc05c82d1010e 0x2642c88015004e) (w 0x35c011882f0032 0xc00080110aaa 0x22643d388630012 0x6660b8002802b)))))) (q (q (q (q (q (w 0x2c0c05886fb028d 0x8cc1b883730866 0x11b4071819f014a 0x46444287cb097e) (w 0x1e9c43180090aaa 0x226400a83410a72 0x6400180010022 0x41c2148cca804f)) (q (w 0x9c41782f30752 0x4444c80150032 0xb3200ac0030002 0x14442b0857900b6) (w 0x243c69a82670a9a 0x1b9c0fe80891726 0x1d843b1869d0e3e 0x542d686630ece))) (q (q (w 0x155400188630f4e 0x1afc00140158012 0x35c0118830804f 0xc0417d87ab10ca) (w 0x441fe839d0c06 0x5400480030002 0xc0406b40098032 0x240138197073a)) (q (w 0xc0008011002a 0x562898a848013 0x55a00cc9550005 0x33c3964023849a) (w 0xf60678740804f 0x2262020c1a302c9 0x40084045840a 0x4622a83c08003)))) (q (q (q (w 0x20c4240882f1062 0xb4401b864c8093 0x114227804908e6 0x2402280d30012) (w 0x1d6a024c197006f 0xabc1b588b502e6 0x5c406b404d8b22 0x20bc02680090092)) (q (w 0x12406b802d0076 0xdc00480030aa2 0x3402480d6806f 0x22a01bc009006e) (w 0x24022800900be 0xc00080370566 0x9d40948080806f 0x1d843548aaa808b))) (q (q (w 0x16b42a885bf0ece 0x15b461740498006 0x1c443b6800a809b 0x6c005c0eb091a) (w 0xe7c01b8479012a 0x2401d80d7054e 0xb2a02ac0030b5a 0xff423b83bd0016)) (q (w 0x1543e5839d098e 0xdc2d6855115e2 0x16440018275073e 0x2401d80d7054e) (w 0x15614d87cc8017 0xdc00482b30035 0x12fc005401b8006 0xec06b82010362))))) (q (q (q (q (w 0x15400480370006 0x20bc15987b88017 0x46c028803880b3 0xd1400781df078a) (w 0xd4468a837d04aa 0x70400d82b300ae 0xc0048275006e 0x7421f83d4801f)) (q (w 0x12412c86d109c6 0x28142468015000e 0x1c4439e876d0596 0xe7407583bd0d5a) (w 0x1f2c26383fd0aa2 0x12fc005846b001e 0xa9c2d68275073e 0x35c10081b10b22))) (q (q (w 0xdc02c80030076 0x2212003c00900aa 0x1e00387c50566 0x1c3d382b30eed) (w 0x2413a8438800f 0x1e003800b86b6 0xc00f82b30689 0xe72007c009006e)) (q (w 0x3c3e5801585f6 0x35a003c00b000e 0x15402c800308ba 0x6e00380090076) (w 0x6a00ec4bf0365 0x1f12007c00f0016 0x324c38d892717b2 0xec06b80370b5a)))) (q (q (q (w 0x1f3400185750012 0x1e0058007001e 0x14740428b93007d 0x1d8435686830e3e) (w 0x16fc14c80b30176 0x2bc410085510092 0x3e00185ad054e 0x231c2968b6309f5)) (q (w 0xc34f86a5124e 0x1a0c11c401b806e 0x1544100800f0532 0x7e00482ca801f) (w 0x1a7c00d88d10591 0x31a00dc0030b5a 0x1a0c28e808505b6 0xa9c57881090d5a))) (q (q (w 0x3c24a80030b5a 0xfe62d81ff006e 0xcc01880350311 0x123c24a801b007e) (w 0x16b41538af1001e 0x15440218a050402 0x2e4a007c0370006 0x30c3b086130e3e)) (q (w 0x9642df80b30176 0xdc00185ad0092 0xba00dc5510402 0x7c0da81c50046) (w 0x11b425f801b091a 0x1e1c01080271052 0x9d40b78591001e 0x1c01b80030012)))))))) (q (q (q (q (q (w 0x934027827a801f 0x7140408039005e 0x35a00dc275036a 0x2413a800f02fe) (w 0xd5c0528886801f 0x10443b82550256 0x2413a80370006 0x241be803c803f)) (q (w 0x54c23b808c8043 0xbc12680970646 0x6d40e280810072 0x16440d18021003e) (w 0x20c4004889904ea 0x7c5e58886803f 0x3c00180371062 0x94413d400f800e))) (q (q (w 0x6c0b28045007a 0x22a00dc2750346 0x7e0078009001a 0x5200dc8110035) (w 0x6c07d82a90366 0x151c24f85b70976 0xc01b85450832 0x7c0068899004a)) (q (w 0x862468009001e 0x3c00f80151131 0x279426c81168047 0x281c38d871f0e7e) (w 0xc01082010046 0x226401287ab006e 0x24007801f001a 0x6c1ef88768043)))) (q (q (q (w 0x256a00dc2751022 0x15d427e8037009a 0x5c28640278006 0x1c6c11a8ba118b6) (w 0x9c08b86810d3e 0x13f410080370006 0x221a00bc5470aa6 0x3ec2dc801708da)) (q (w 0xdc3d585450036 0x9400380210006 0x3c00f800d1132 0x8c00c80230012) (w 0x226400680250402 0x2c004800f003e 0x2e008882e800f 0xf3443285ad03e5))) (q (q (w 0x1efc0018037079e 0xb40128823054e 0xd6c188400f8012 0x236462c401184ea) (w 0x3c2a8801514b2 0x218c159801110ca 0x240018007079a 0x2212003c0030002)) (q (w 0xdc00387a70136 0xc004803b005a 0x53412a8d14801f 0x2942c88357063e) (w 0x3c44c88851796 0xc000833d006e 0x24016882f0076 0x4603f8002801f))))) (q (q (q (q (w 0xdc05c80531185 0x5e00780d7000e 0x95413c8aef04f5 0x5540508a150b92) (w 0x39c1dd83b307de 0x240018001066a 0x554087401988f2 0x55a00dc01908f2)) (q (w 0x94403881811b7e 0x11e400c801b03a6 0x240018001066a 0x3c06b80111132) (w 0x221200bc0170f96 0x16e41b5892713ae 0x5c11385910d3e 0x3c06b8003006e))) (q (q (w 0x1a7c0148886802f 0xdc3e680b91186 0xc00082b3000e 0x4e30180128033) (w 0x6e00480030002 0x4400b80130031 0x3c06b80010012 0x3e400540118006)) (q (w 0xc00080090c06 0x35c00881bb105e 0xde414b400b801e 0x240018001066a) (w 0x228c5b18068801f 0x231c02381d916be 0x296c35b89270e2a 0x1a7c35386a50552)))) (q (q (q (w 0x67c10082270b22 0x3406b80070172 0xc01b80090002 0x11b400780118016) (w 0xdc5538899110a 0x3406b8201000e 0x2c00480030002 0x28141df400f8f4e)) (q (w 0x2d409785510a02 0x7645af82c3017a 0x1adc49386a90dce 0x29ec3ad87670ec6) (w 0x16e43d38201006e 0x1f2c08a85910552 0x3406b8007001e 0x2400180010016))) (q (w 0x285404e8180802f 0xd5c20984e90096 0x16e45ec8b1d0ade 0xdc44281150b22) (w 0x345c001800105f2 0xcc00908f2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1572991),(1,126),(2,9334921798841734996012),(3,28),(4,45),(5,1491010),(6,106115154485292),(7,16643538969),(8,837717913631924230),(9,139104932601900),(10,136902151168102),(11,136347831287874),(12,14094452019371546189926),(13,2072825),(14,4686022490508124414002),(18,16711581748),(21,534848434431306746592792199189),(22,16711589932),(27,96),(42,138551418126360),(55,106115557187628),(60,7121285486198257819692),(83,4686035998007800348701),(107,1474612),(138,7121285486197787639852),(313,69827377815588),(345,16711688345),(539,7010609527556261994599),(701,869295343665225830),(712,1523770),(852,3547445),(906,3514721),(912,4612235514212950507556),(1032,1135012122008674428),(1140,1630311),(1218,1860056471669530677),(1341,1711437685778554909),(1363,38388006895661207014055961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2296215 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x1dd4354802b0585 0x80423c857b0032 0x4542c882a905f2 0xc000800d01ae) (w 0x1f2c00b88990012 0x2c00a800b001e 0xa00ac0030002 0x8040038037154e)) (q (w 0xfd408682ec802f 0xdc0c884e3087a 0x11e4001800105f2 0x1e44c285908033) (w 0x12fc05383570032 0x1d6c27e888511d2 0x12642d6872107a2 0x29ec3b287150402))) (q (q (w 0x5c3e58037000e 0xc000800d01ae 0x1e00580150012 0x16e4154801d1109) (w 0x3406b80050b22 0xc0048001006e 0x1400787ca800b 0x5400580071132)) (q (w 0x1bc4088436800b 0x1eac443846d0022 0x3406b8037002e 0x417d80150012) (w 0x1e00580050006 0xc000827300a9 0x3406b8201000e 0x400a80090016)))) (q (w 0x16002801b0006 0xb4012801710c9 0x218c15987bf0012 0x4c00280030002) (w 0x24000800510c6 0x6 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h24 h28 h30 h50 h52 h56 h58 h59 h60 h64 h73 h100 h105 h107 h109
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4014 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u50 (R u20 Z879 20) 50),(R u101 Z1889 101),Z3302⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4140 u107 107),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1141 7),Z2268,Z3508⟩,⟨(R Z567 u28 28),Z1433,(R u57 (R u50 Z2497 50) 57),Z3738⟩,⟨(R u71 Z740 71),Z1584,Z2847,Z3902⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4035,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u20 Z926 20),(R u101 Z1936 101),Z3327⟩,⟨(R u71 Z369 71),Z1222,(R u106 Z2366 106),Z3564⟩,⟨Z597,(R (R Z1496 u89 89) u125 125),Z2627,Z3780⟩,⟨Z772,(R (R (R Z1627 u24 24) u28 28) u30 30),Z3097,Z3926⟩⟩,⟨⟨⟨Z141,Z4060,Z141,Z141⟩,Z1025,(R u56 Z2027 56),Z3380⟩,⟨Z477,(R (R Z1312 u28 28) u58 58),Z2389,Z3614⟩,⟨Z657,Z1539,(R u101 Z2742 101),Z3829⟩,⟨Z796,Z1654,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3949⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4093,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1073 u69 69),(R (R u106 Z2169 106) u122 122),Z3437⟩,⟨Z500,(R (R Z1365 u28 28) u59 59),(R Z2458 u64 64),Z3663⟩,⟨Z702,Z1559,(R u50 Z2772 50),Z3876⟩,⟨(R u1 Z823 1),(R Z1788 u36 36),(R (R Z3232 u59 59) u64 64),(R Z3972 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4018,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 Z884 50),Z1905,(R Z3311 u120 120)⟩,⟨⟨(R u7 Z338 7),(R Z4146 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1149 7),(R u37 Z2285 37),Z3514⟩,⟨(R Z572 u28 28),(R Z1442 u84 84),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3746⟩,⟨(R u71 Z748 71),Z1589,(R Z2857 u120 120),Z3906⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4042 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,Z958,Z1957,Z3335⟩,⟨(R u1 Z392 1),(R u57 Z1242 57),Z2370,Z3570⟩,⟨Z603,Z1527,(R (R Z2642 u113 113) u123 123),Z3786⟩,⟨Z776,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R Z3101 u122 122) u123 123),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4065,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1049 u5 5),(R u100 Z2050 100),Z3386⟩,⟨(R u106 Z481 106),Z1326,Z2404,Z3618⟩,⟨Z674,Z1543,(R u56 Z2755 56),Z3833⟩,⟨Z800,Z1658,Z3198,Z3955⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4116 u107 107),(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1099 u24 24),(R Z2195 u59 59),Z3452⟩,⟨Z509,(R Z1388 u89 89),Z2463,Z3670⟩,⟨(R u7 Z713 7),Z1565,(R (R Z2801 u114 114) u120 120),Z3880⟩,⟨(R u65 Z849 65),(R u100 Z1852 100),Z3246,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4024,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z913 u84 84) u114 114),(R u37 Z1909 37),(R Z3316 u120 120)⟩,⟨⟨(R Z360 u24 24),Z4152,(R Z360 u24 24),(R Z360 u24 24)⟩,(R u71 Z1165 71),Z2333,Z3521⟩,⟨Z581,(R Z1446 u84 84),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3759⟩,⟨Z758,Z1594,(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4048,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z968 u84 84),(R u37 (R u7 Z1973 7) 37),Z3351⟩,⟨Z441,(R u57 Z1250 57),(R u106 Z2374 106),Z3577⟩,⟨Z612,Z1531,(R u100 Z2681 100),Z3792⟩,⟨Z780,Z1638,(R u57 Z3111 57),Z3938⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4072,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1054,(R u106 (R u105 Z2144 105) 106),Z3397⟩,⟨(R u106 Z485 106),(R (R Z1336 u89 89) u122 122),Z2435,Z3633⟩,⟨Z680,Z1547,(R u56 (R u50 Z2764 50) 56),Z3841⟩,⟨Z804,Z1712,(R (R Z3206 u122 122) u125 125),Z3961⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4122,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1105,(R u106 (R u100 Z2260 100) 106),Z3463⟩,⟨(R (R Z543 u73 73) u107 107),(R (R Z1393 u89 89) u123 123),Z2481,Z3716⟩,⟨(R u7 Z720 7),Z1571,(R u56 Z2807 56),Z3884⟩,⟨(R u20 Z866 20),(R u100 Z1863 100),(R (R Z3260 u123 123) u125 125),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4031 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u20 Z919 20),(R u37 Z1913 37),Z3321⟩,⟨⟨(R u71 Z365 71),(R Z4165 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1172 71),Z2345,Z3530⟩,⟨Z593,(R Z1469 u30 30),(R (R Z2616 u52 52) u59 59),Z3764⟩,⟨Z765,Z1600,(R u57 Z2925 57),Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4054,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R u20 Z994 20) u28 28) u52 52),(R u101 (R u71 Z1999 71) 101),Z3359⟩,⟨Z452,Z1288,Z2383,Z3593⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1535,(R u37 Z2712 37),Z3825⟩,⟨Z790,Z1646,(R u57 Z3118 57),Z3943⟩⟩,⟨⟨⟨Z261,Z4078,Z261,Z261⟩,Z1064,(R u106 (R u105 Z2150 105) 106),Z3432⟩,⟨Z494,Z1341,Z2446,Z3644⟩,⟨Z694,Z1554,(R u56 Z2768 56),Z3868⟩,⟨Z809,(R u106 (R u100 Z1753 100) 106),Z3211,Z3965⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4128,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1124,(R u106 (R u100 Z2264 100) 106),Z3498⟩,⟨Z551,Z1426,Z2486,Z3722⟩,⟨Z728,Z1580,(R u56 Z2815 56),Z3896⟩,⟨(R u20 Z875 20),(R u100 Z1868 100),Z3294,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4015,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u50 (R u20 Z880 20) 50),(R u101 Z1892 101),Z3303⟩,⟨⟨Z334,(R Z4142 u107 107),Z334,Z334⟩,(R u7 Z1145 7),(R u100 Z2269 100),Z3509⟩,⟨(R Z569 u28 28),Z1436,(R u57 Z2499 57),Z3739⟩,⟨(R u71 Z742 71),Z1585,Z2850,Z3903⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4036,(R u65 Z64 65),(R u65 Z64 65)⟩,Z935,(R u101 Z1937 101),Z3328⟩,⟨(R u71 Z370 71),(R (R Z1231 u84 84) u120 120),(R u106 Z2367 106),Z3566⟩,⟨Z598,(R Z1497 u125 125),Z2630,Z3782⟩,⟨Z773,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z3098,Z3929⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4062 u60 60),(R u20 Z153 20),(R u20 Z153 20)⟩,Z1028,(R u56 Z2031 56),Z3382⟩,⟨Z478,(R (R Z1313 u30 30) u58 58),Z2392,Z3615⟩,⟨Z661,Z1540,(R (R Z2748 u113 113) u125 125),Z3830⟩,⟨Z797,Z1655,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3950⟩⟩,⟨⟨⟨Z287,(R Z4097 u60 60),Z287,Z287⟩,Z1076,(R (R Z2191 u41 41) u59 59),Z3439⟩,⟨Z503,(R (R Z1366 u28 28) u59 59),(R Z2459 u64 64),Z3665⟩,⟨Z703,Z1560,Z2773,Z3877⟩,⟨Z833,(R (R Z1817 u97 97) u107 107),(R (R Z3233 u59 59) u64 64),Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4019,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z895,(R u37 Z1906 37),(R Z3312 u120 120)⟩,⟨⟨(R u7 Z339 7),Z4148,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1158 71),(R Z2299 u41 41),Z3515⟩,⟨Z575,Z1443,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3754⟩,⟨(R u71 Z749 71),Z1590,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3907⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4043,(R u65 Z71 65),(R u65 Z71 65)⟩,Z961,Z1958,Z3337⟩,⟨(R u1 Z398 1),(R u57 Z1244 57),Z2371,Z3572⟩,⟨Z605,Z1528,(R Z2643 u113 113),Z3787⟩,⟨Z777,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z3102 u122 122) u123 123),Z3935⟩⟩,⟨⟨⟨Z178,Z4068,Z178,Z178⟩,Z1050,Z2052,Z3388⟩,⟨(R u106 Z482 106),Z1328,Z2418,Z3619⟩,⟨(R Z675 u30 30),Z1544,(R u50 Z2758 50),Z3835⟩,⟨Z801,(R u37 (R u1 Z1666 1) 37),Z3199,(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4117 u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1100 u24 24) u30 30),Z2223,Z3454⟩,⟨Z512,(R (R Z1389 u89 89) u123 123),Z2465,Z3689⟩,⟨(R u7 Z714 7),Z1566,(R (R Z2802 u114 114) u120 120),Z3881⟩,⟨(R (R Z859 u89 89) u113 113),(R u100 Z1856 100),Z3247,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4026 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z914 u84 84) u114 114),(R u37 Z1910 37),Z3317⟩,⟨⟨(R u71 Z361 71),(R Z4159 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1167 71),Z2339,Z3524⟩,⟨Z583,Z1447,Z2594,Z3760⟩,⟨Z759,Z1595,(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4049,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u20 Z973 20),(R u37 (R u7 Z1974 7) 37),Z3352⟩,⟨Z443,(R u57 Z1251 57),Z2375,Z3578⟩,⟨Z615,Z1532,(R (R (R Z2695 u84 84) u114 114) u120 120),Z3818⟩,⟨Z785,Z1639,(R u57 Z3112 57),Z3939⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4074,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1056,(R u106 (R u105 Z2145 105) 106),Z3401⟩,⟨(R u106 Z486 106),(R (R Z1337 u89 89) u122 122),Z2437,Z3635⟩,⟨Z682,Z1550,(R u56 (R u50 Z2765 50) 56),Z3854⟩,⟨Z805,(R u50 Z1731 50),(R (R Z3207 u122 122) u125 125),Z3962⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4123,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1120,(R u106 Z2261 106),Z3467⟩,⟨(R (R Z545 u73 73) u107 107),Z1421,Z2482,Z3718⟩,⟨(R u7 Z722 7),Z1572,(R u56 Z2808 56),Z3885⟩,⟨(R u50 (R u20 Z868 20) 50),(R u100 Z1865 100),(R (R Z3263 u123 123) u125 125),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4032,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u20 Z921 20),(R u37 Z1914 37),Z3322⟩,⟨⟨(R u71 Z366 71),(R Z4166 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1174 71),Z2349,Z3531⟩,⟨Z594,(R Z1470 u30 30),(R (R Z2618 u52 52) u59 59),Z3775⟩,⟨Z768,Z1603,(R u57 Z2927 57),(R Z3923 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4055,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R u101 (R u71 Z2000 71) 101),Z3372⟩,⟨Z454,(R (R Z1309 u28 28) u30 30),Z2385,Z3596⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1536,(R u37 Z2716 37),Z3826⟩,⟨Z791,Z1650,(R u57 Z3124 57),Z3944⟩⟩,⟨⟨⟨Z264,Z4082,Z264,Z264⟩,Z1067,(R u106 (R u105 Z2152 105) 106),Z3433⟩,⟨Z496,Z1358,Z2450,Z3645⟩,⟨Z699,Z1556,(R u56 Z2769 56),Z3873⟩,⟨Z811,(R u106 Z1756 106),Z3225,Z3966⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4129,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1126,(R u106 Z2265 106),Z3500⟩,⟨Z557,Z1427,Z2487,Z3724⟩,⟨(R u71 Z733 71),Z1581,Z2817,Z3897⟩,⟨(R u20 Z876 20),(R u100 Z1869 100),Z3296,(R Z4009 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4016,(R u65 Z19 65),(R u65 Z19 65)⟩,Z881,(R u101 Z1896 101),Z3306⟩,⟨⟨(R u7 Z335 7),(R (R Z4144 u60 60) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1146 7),(R u37 Z2278 37),Z3510⟩,⟨(R Z570 u28 28),Z1439,(R u57 Z2503 57),Z3741⟩,⟨(R u71 Z745 71),Z1586,(R Z2855 u120 120),Z3904⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4039,(R u65 Z66 65),(R u65 Z66 65)⟩,Z943,(R u101 Z1939 101),Z3331⟩,⟨Z386,(R (R Z1233 u84 84) u120 120),(R u106 Z2368 106),Z3568⟩,⟨Z599,(R (R Z1498 u89 89) u125 125),Z2639,Z3783⟩,⟨Z774,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z3099 u122 122) u123 123),Z3930⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4063,(R u20 Z155 20),(R u20 Z155 20)⟩,Z1032,(R Z2033 u36 36),Z3384⟩,⟨(R u106 Z479 106),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2394,Z3616⟩,⟨Z663,Z1541,Z2753,Z3831⟩,⟨Z798,Z1656,(R (R Z3183 u30 30) u58 58),(R Z3952 u107 107)⟩⟩,⟨⟨⟨Z290,Z4099,Z290,Z290⟩,(R (R Z1097 u24 24) u30 30),(R (R Z2193 u41 41) u59 59),Z3449⟩,⟨Z505,Z1372,(R Z2460 u64 64),Z3666⟩,⟨Z704,Z1562,Z2788,Z3878⟩,⟨(R u65 Z840 65),(R u100 Z1847 100),(R (R Z3234 u59 59) u64 64),Z3975⟩⟩⟩,⟨⟨⟨⟨Z35,Z4020,Z35,Z35⟩,Z907,(R u37 Z1907 37),(R Z3314 u120 120)⟩,⟨⟨(R u7 Z341 7),(R Z4150 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1161 71),Z2329,Z3517⟩,⟨Z577,(R Z1444 u84 84),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3756⟩,⟨(R u71 Z751 71),Z1591,(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3908⟩⟩,⟨⟨⟨Z87,Z4045,Z87,Z87⟩,(R Z964 u84 84),(R u37 (R u7 Z1962 7) 37),Z3339⟩,⟨(R Z410 u41 41),(R u57 Z1245 57),(R u106 Z2372 106),Z3574⟩,⟨Z606,Z1529,(R (R Z2644 u113 113) u123 123),Z3789⟩,⟨Z778,Z1633,(R u57 Z3106 57),Z3936⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4069,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1051,(R u100 Z2055 100),Z3390⟩,⟨Z483,Z1331,(R (R Z2430 u107 107) u109 109),Z3620⟩,⟨(R Z678 u30 30),Z1545,(R u50 Z2760 50),Z3837⟩,⟨Z802,(R u37 (R u1 Z1672 1) 37),Z3200,Z3958⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4118,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1101 u30 30),Z2230,Z3456⟩,⟨Z525,(R (R Z1390 u89 89) u123 123),Z2470,Z3691⟩,⟨(R u7 Z716 7),Z1568,(R (R Z2805 u114 114) u120 120),Z3882⟩,⟨Z864,(R u100 Z1857 100),(R (R Z3258 u123 123) u125 125),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4027,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z916 u84 84) u114 114),(R u37 Z1911 37),Z3318⟩,⟨⟨(R u71 Z362 71),Z4160,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1169 71),Z2343,Z3525⟩,⟨Z584,Z1461,Z2606,Z3762⟩,⟨Z761,Z1597,(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4050,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R u101 (R u71 Z1988 71) 101),Z3353⟩,⟨Z446,(R u57 Z1253 57),(R Z2379 u109 109),Z3579⟩,⟨(R Z621 u5 5),Z1533,Z2700,Z3823⟩,⟨Z787,Z1642,(R u57 Z3116 57),Z3941⟩⟩,⟨⟨⟨Z247,(R Z4076 u60 60),Z247,Z247⟩,Z1058,(R u106 (R u105 Z2147 105) 106),Z3408⟩,⟨(R Z487 u73 73),(R (R Z1338 u89 89) u122 122),Z2440,Z3639⟩,⟨Z685,Z1551,(R u56 (R u50 Z2766 50) 56),Z3861⟩,⟨Z806,(R (R Z1734 u36 36) u42 42),(R Z3208 u125 125),Z3963⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4126 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1121,(R u106 Z2262 106),Z3469⟩,⟨Z546,Z1423,Z2483,Z3719⟩,⟨(R u7 Z723 7),Z1577,(R u56 Z2811 56),Z3886⟩,⟨Z869,(R u100 Z1866 100),Z3291,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4033,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u20 Z922 20),(R u101 Z1933 101),Z3324⟩,⟨⟨(R u71 Z367 71),Z4167,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1175 71),(R Z2351 u42 42),Z3534⟩,⟨Z595,(R Z1472 u30 30),(R (R Z2619 u52 52) u59 59),Z3776⟩,⟨Z770,Z1604,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R Z3924 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4057 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z2011,Z3373⟩,⟨Z457,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2386,Z3610⟩,⟨Z652,Z1537,(R u101 Z2729 101),Z3827⟩,⟨Z794,Z1651,Z3158,Z3945⟩⟩,⟨⟨⟨Z267,(R Z4087 u107 107),Z267,Z267⟩,(R Z1070 u69 69),(R u106 Z2156 106),Z3434⟩,⟨Z497,(R (R Z1363 u28 28) u59 59),Z2453,Z3651⟩,⟨Z700,Z1557,(R u50 Z2770 50),Z3874⟩,⟨(R u1 Z814 1),Z1765,Z3226,Z3969⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4130,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1127,(R u100 Z2266 100),Z3501⟩,⟨Z561,Z1430,(R u57 (R u50 Z2490 50) 57),Z3726⟩,⟨(R u71 Z736 71),Z1582,Z2832,Z3898⟩,⟨(R u50 (R u20 Z877 20) 50),(R u100 Z1870 100),Z3297,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4017,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u50 Z882 50),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3309⟩,⟨⟨(R u7 Z336 7),(R Z4145 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1148 7),(R u37 Z2284 37),Z3512⟩,⟨(R Z571 u28 28),(R Z1441 u84 84),(R u50 Z2560 50),Z3742⟩,⟨(R u71 Z746 71),Z1588,(R Z2856 u120 120),Z3905⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4040,(R u65 Z67 65),(R u65 Z67 65)⟩,Z954,(R u101 Z1941 101),Z3333⟩,⟨(R u1 Z389 1),(R u57 Z1239 57),Z2369,Z3569⟩,⟨Z602,(R (R Z1499 u89 89) u125 125),(R (R Z2641 u113 113) u123 123),Z3784⟩,⟨Z775,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R Z3100 u122 122) u123 123),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4064,(R u20 Z158 20),(R u20 Z158 20)⟩,(R Z1046 u5 5),(R u100 Z2048 100),Z3385⟩,⟨Z480,Z1325,Z2401,Z3617⟩,⟨Z665,Z1542,(R u56 (R u50 Z2754 50) 56),Z3832⟩,⟨Z799,Z1657,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3953⟩⟩,⟨⟨⟨Z293,Z4101,Z293,Z293⟩,(R (R Z1098 u24 24) u30 30),(R (R Z2194 u41 41) u59 59),Z3451⟩,⟨Z506,Z1373,(R Z2461 u64 64),Z3668⟩,⟨(R u7 Z710 7),Z1563,Z2799,Z3879⟩,⟨(R u65 Z843 65),(R u100 Z1850 100),(R (R Z3236 u59 59) u64 64),(R Z3977 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4023,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z912 u84 84) u114 114),(R u37 Z1908 37),(R Z3315 u120 120)⟩,⟨⟨(R u7 Z343 7),Z4151,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1163 71),Z2332,Z3519⟩,⟨Z579,(R Z1445 u84 84),(R (R u50 Z2566 50) u58 58),Z3758⟩,⟨Z754,Z1592,(R u56 (R (R Z2882 u24 24) u52 52) 56),Z3909⟩⟩,⟨⟨⟨Z88,(R Z4047 u60 60),Z88,Z88⟩,(R Z966 u84 84),(R u37 (R u7 Z1971 7) 37),Z3341⟩,⟨Z440,(R u57 Z1248 57),(R u106 Z2373 106),Z3575⟩,⟨Z609,Z1530,(R (R Z2646 u113 113) u123 123),Z3791⟩,⟨Z779,Z1635,(R u57 Z3110 57),Z3937⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4071 u107 107),(R u100 Z182 100),(R u100 Z182 100)⟩,Z1053,(R Z2061 u120 120),Z3395⟩,⟨(R u106 Z484 106),(R Z1335 u89 89),(R (R Z2434 u107 107) u109 109),Z3632⟩,⟨Z679,Z1546,Z2762,Z3840⟩,⟨Z803,(R u37 (R u1 Z1678 1) 37),(R (R Z3205 u122 122) u125 125),Z3959⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4119,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1102 u24 24) u30 30),(R (R (R Z2249 u36 36) u42 42) u60 60),Z3458⟩,⟨(R (R Z541 u73 73) u107 107),(R (R Z1391 u89 89) u123 123),Z2471,Z3696⟩,⟨(R u7 Z719 7),Z1569,Z2806,Z3883⟩,⟨(R u20 Z865 20),(R u100 Z1860 100),(R (R Z3259 u123 123) u125 125),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4029,(R u1 Z40 1),(R u1 Z40 1)⟩,Z917,(R u37 Z1912 37),Z3319⟩,⟨⟨(R u71 Z363 71),Z4161,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1171 71),Z2344,Z3528⟩,⟨Z591,Z1462,(R (R Z2615 u52 52) u59 59),Z3763⟩,⟨Z764,Z1598,(R u57 Z2923 57),Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4051,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R u20 Z993 20) u24 24) u52 52),(R u101 (R u71 Z1997 71) 101),Z3357⟩,⟨Z451,(R u57 Z1254 57),Z2382,Z3589⟩,⟨Z628,Z1534,(R u37 Z2710 37),Z3824⟩,⟨Z788,Z1644,(R u57 Z3117 57),Z3942⟩⟩,⟨⟨⟨Z258,Z4077,Z258,Z258⟩,Z1060,(R u106 (R u105 Z2148 105) 106),Z3412⟩,⟨Z493,(R (R Z1339 u89 89) u122 122),Z2444,Z3641⟩,⟨Z690,Z1553,(R u56 Z2767 56),Z3866⟩,⟨Z808,(R u106 (R u100 Z1749 100) 106),(R (R Z3209 u122 122) u125 125),Z3964⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4127 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1123,(R u106 (R u100 Z2263 100) 106),Z3477⟩,⟨Z547,Z1424,Z2484,Z3721⟩,⟨(R u7 Z725 7),Z1579,(R u56 Z2813 56),Z3895⟩,⟨(R u50 Z873 50),(R u100 Z1867 100),Z3293,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4034,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u20 Z924 20),(R u101 Z1934 101),Z3325⟩,⟨(R u71 Z368 71),Z1210,(R Z2354 u42 42),Z3563⟩,⟨Z596,(R (R Z1495 u89 89) u125 125),Z2626,Z3778⟩,⟨Z771,Z1606,Z3096,Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4058,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,(R u56 Z2025 56),Z3375⟩,⟨(R Z462 u42 42),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2388,Z3613⟩,⟨Z654,Z1538,(R u101 Z2736 101),Z3828⟩,⟨Z795,Z1653,(R (R Z3179 u58 58) u64 64),Z3946⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4089,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1072 u69 69),(R u106 Z2161 106),Z3436⟩,⟨Z499,(R (R Z1364 u28 28) u59 59),(R Z2456 u64 64),Z3661⟩,⟨Z701,Z1558,(R u50 Z2771 50),Z3875⟩,⟨(R u1 Z817 1),(R Z1787 u36 36),Z3231,Z3970⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4131,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1128,(R u100 Z2267 100),Z3505⟩,⟨Z564,Z1432,(R u57 (R u50 Z2493 50) 57),Z3733⟩,⟨(R u71 Z739 71),Z1583,Z2843,Z3901⟩,⟨(R u20 Z878 20),(R u37 (R Z1888 u5 5) 37),Z3300,Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
