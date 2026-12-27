import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2369359 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 140200686117039) (lf 3244303) (lf 9518817198302440767492)) (node (lf 204819) (lf 1695823) (lf 10201096216) (lf 204819)) (node (lf 3020202019) (lf 139103322218653) (lf 123157516910646) (lf 3020202019)) (node (lf 3288719405) (lf 1957999) (lf 15302574166) (lf 3288719405))) (node (node (lf 581639) (lf 140750441922744) (lf 3227975) (lf 581639)) (node (lf 118208171548823) (lf 6107619411) (lf 10469531676) (lf 118208171548823)) (node (lf 100617059377319) (lf 140202833862815) (lf 139650460008506) (lf 100617059377319)) (node (lf 3959840803) (lf 2064612) (lf 3959840803) (lf 3959840803))) (node (node (lf 86321394720901) (lf 1468216364241534982) (lf 10470088732) (lf 86321394720901)) (node (lf 102814874558611) (lf 5973401685) (lf 1597608) (lf 102814874558611)) (node (lf 102816082665643) (lf 1153045214564942040) (lf 1597524) (lf 102816082665643)) (node (lf 106115288719513) (lf 68727664902204) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 1695903) (lf 1925325) (lf 14362402902) (lf 1695903)) (node (lf 4228112407) (lf 1810525) (lf 13892943916) (lf 4228112407)) (node (lf 792728653582860428) (lf 7449960491) (lf 14362001487) (lf 792728653582860428)) (node (lf 8389107757) (lf 141304359002305) (lf 8389107757) (lf 8389107757)))) (node (node (node (lf 1335431) (lf 140200551866551) (lf 3178785) (lf 1335431)) (node (lf 204805) (lf 909391) (lf 10201235480) (lf 204805)) (node (lf 125905424130211) (lf 1135030266232406172) (lf 139650191573046) (lf 125905424130211)) (node (lf 106114751783081) (lf 131407411994799) (lf 15302656096) (lf 106114751783081))) (node (node (lf 1630343) (lf 565315) (lf 3260747) (lf 1630343)) (node (lf 6715326495144419672198) (lf 1761367) (lf 13892812828) (lf 6715326495144419672198)) (node (lf 6715398561535624495238) (lf 9371954918371161129118) (lf 1572943) (lf 6715398561535624495238)) (node (lf 34638307680279) (lf 8523800663) (lf 34638307680279) (lf 34638307680279))) (node (node (lf 95118293049477) (lf 114912455614601) (lf 11543830572) (lf 95118293049477)) (node (lf 981871590655615122) (lf 6510288981) (lf 14362673238) (lf 981871590655615122)) (node (lf 1053937981860438178) (lf 1594332548849745954) (lf 1884355) (lf 1053937981860438178)) (node (lf 4501284810151336230954) (lf 69827243663423) (lf 4501284810151336230954) (lf 4501284810151336230954))) (node (node (lf 2214731785) (lf 1925339) (lf 1867911) (lf 2214731785)) (node (lf 14966579351) (lf 68725718605853) (lf 15302230060) (lf 14966579351)) (node (lf 1062944631225090188) (lf 130857723322538) (lf 1867855) (lf 1062944631225090188)) (node (lf 69823216705591) (lf 141304291885248) (lf 69823216705591) (lf 69823216705591)))) (node (node (node (lf 873787397950718084) (lf 140200551833759) (lf 3309863) (lf 873787397950718084)) (node (lf 1237015) (lf 1958095) (lf 15436283928) (lf 1237015)) (node (lf 125905424130181) (lf 69825498701911) (lf 13423296570) (lf 125905424130181)) (node (lf 106114751733905) (lf 60480387940400) (lf 17047519358) (lf 106114751733905))) (node (node (lf 92919001325701) (lf 1614019) (lf 3342691) (lf 92919001325701)) (node (lf 118757524684936) (lf 4353854988144777674774) (lf 15436316700) (lf 118757524684936)) (node (lf 6789194545579406164104) (lf 436900847076180000) (lf 15033958496) (lf 6789194545579406164104)) (node (lf 105015642742935) (lf 8389615723) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 385041) (lf 972891882211803272) (lf 12483354682) (lf 385041)) (node (lf 10537353356) (lf 119311441666201) (lf 16912810108) (lf 10537353356)) (node (lf 3984766962290204688420) (lf 15973802150) (lf 1638479) (lf 3984766962290204688420)) (node (lf 104466155389082) (lf 572024230268092478) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 14026940557) (lf 6241755149) (lf 17046683655) (lf 14026940557)) (node (lf 1335331) (lf 68725987057693) (lf 102266795671606) (lf 1335331)) (node (lf 4228243495) (lf 8389501005) (lf 17046683727) (lf 4228243495)) (node (lf 69823216672799) (lf 3252619) (lf 69823216672799) (lf 69823216672799)))) (node (node (node (lf 13221601413) (lf 141300197744825) (lf 3350935) (lf 13221601413)) (node (lf 87421443301523) (lf 941365585509941392) (lf 94568469331996) (lf 87421443301523)) (node (lf 30239724199971) (lf 140202833862875) (lf 123157785346106) (lf 30239724199971)) (node (lf 417827) (lf 1007667) (lf 417827) (lf 417827))) (node (node (lf 110512261177481) (lf 125907840344261) (lf 3219847) (lf 110512261177481)) (node (lf 1269787) (lf 118761685827734) (lf 12215189558) (lf 1269787)) (node (lf 828759099802173576) (lf 123709890961617) (lf 17047224446) (lf 828759099802173576)) (node (lf 101167352037526) (lf 8523833435) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 9961593105864873607174) (lf 12175328519692063703106) (lf 1695751) (lf 9961593105864873607174)) (node (lf 120956816408716) (lf 6376087579) (lf 12886310956) (lf 120956816408716)) (node (lf 95119232770189) (lf 1925227) (lf 1884360) (lf 95119232770189)) (node (lf 12550750362) (lf 140754603065534) (lf 12550750362) (lf 12550750362))) (node (node (lf 221203) (lf 14832738501) (lf 94568200896536) (lf 221203)) (node (lf 11476967587) (lf 105180088500219139439820828) (lf 12214460470) (lf 11476967587)) (node (lf 16040452267) (lf 139104127639725) (lf 1867860) (lf 16040452267)) (node (lf 140200686117051) (lf 3350935) (lf 140200686117051) (lf 140200686117051))))) (node (node (node (node (lf 1106053) (lf 140200686117023) (lf 3260687) (lf 1106053)) (node (lf 237587) (lf 663631) (lf 13087473688) (lf 237587)) (node (lf 3020201989) (lf 1135030266232520908) (lf 15302311990) (lf 3020201989)) (node (lf 1369121227842879504) (lf 8523735147) (lf 15436791894) (lf 1369121227842879504))) (node (node (lf 1122439) (lf 140750441922736) (lf 3162443) (lf 1122439)) (node (lf 118209782161559) (lf 5839151123) (lf 13087506460) (lf 118209782161559)) (node (lf 127005338443943) (lf 140202699612375) (lf 1572931) (lf 127005338443943)) (node (lf 499749) (lf 1040503) (lf 499749) (lf 499749))) (node (node (lf 95117487743109) (lf 127008023060679) (lf 1376263) (lf 95117487743109)) (node (lf 120409073885339) (lf 6510288983) (lf 1638568) (lf 120409073885339)) (node (lf 102815948431523) (lf 1153045214564942032) (lf 14362001475) (lf 102815948431523)) (node (lf 101717107875993) (lf 68727664771132) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1695919) (lf 1794255) (lf 15033171975) (lf 1695919)) (node (lf 10671579287) (lf 53332555817045) (lf 11543412780) (lf 10671579287)) (node (lf 1062946280693907620) (lf 7181459499) (lf 14362992726) (lf 1062946280693907620)) (node (lf 8389107741) (lf 141304358772929) (lf 8389107741) (lf 8389107741)))) (node (node (node (lf 1335443) (lf 140200551866543) (lf 3244321) (lf 1335443)) (node (lf 696345) (lf 1712335) (lf 117657945423896) (lf 696345)) (node (lf 125905692565667) (lf 1826911) (lf 12886425658) (lf 125905692565667)) (node (lf 106114751766697) (lf 140203773452463) (lf 138553498501216) (lf 106114751766697))) (node (node (lf 1122313) (lf 581699) (lf 3342667) (lf 1122313)) (node (lf 1253401) (lf 4353854988144777773126) (lf 10469670940) (lf 1253401)) (node (lf 97318121824421) (lf 1843297) (lf 1695936) (lf 97318121824421)) (node (lf 531458844581576742) (lf 8523800631) (lf 531458844581576742) (lf 531458844581576742))) (node (node (lf 112710479093893) (lf 972891882211819716) (lf 12214255623) (lf 112710479093893)) (node (lf 981886983952621714) (lf 5973385241) (lf 15033761888) (lf 981886983952621714)) (node (lf 1053944579064422562) (lf 15906676933) (lf 16912449603) (lf 1053944579064422562)) (node (lf 4501284810151336230938) (lf 572024230805094494) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 5435957257) (lf 1053962173398220994) (lf 1884295) (lf 5435957257)) (node (lf 14966841503) (lf 53332555767885) (lf 15436447788) (lf 14966841503)) (node (lf 1062946280693858444) (lf 1941613) (lf 1884367) (lf 1062946280693858444)) (node (lf 69823216705583) (lf 141304157438144) (lf 69823216705583) (lf 69823216705583)))) (node (node (node (lf 2483134469) (lf 9371810785588483047582) (lf 3309867) (lf 2483134469)) (node (lf 47832447000599) (lf 6510223437) (lf 138548666662936) (lf 47832447000599)) (node (lf 125905692565637) (lf 53332690001951) (lf 13893058618) (lf 125905692565637)) (node (lf 797232803100295312) (lf 1007735) (lf 16913318012) (lf 797232803100295312))) (node (node (lf 110512261111941) (lf 1630403) (lf 3285391) (lf 110512261111941)) (node (lf 118759605084310) (lf 122609976533143) (lf 138548935098396) (lf 118759605084310)) (node (lf 828759099802173604) (lf 436900846807679008) (lf 1867968) (lf 828759099802173604)) (node (lf 855785096552431766) (lf 8389615707) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 647185) (lf 647245) (lf 1572871) (lf 647185)) (node (lf 120956816408716) (lf 123709622395033) (lf 17047027838) (lf 120956816408716)) (node (lf 3984766962290204688396) (lf 130857387475110) (lf 1695944) (lf 3984766962290204688396)) (node (lf 12752216234) (lf 572022031244836926) (lf 12752216234) (lf 12752216234))) (node (node (lf 11879456905) (lf 14027432133) (lf 17046757502) (lf 11879456905)) (node (lf 2617548835) (lf 68725718556749) (lf 12886392886) (lf 2617548835)) (node (lf 12819243183) (lf 8389500973) (lf 17047347326) (lf 12819243183)) (node (lf 106115691405495) (lf 3285391) (lf 106115691405495) (lf 106115691405495)))) (node (node (node (lf 882795696314450053) (lf 141300197744817) (lf 3178821) (lf 882795696314450053)) (node (lf 100615582834835) (lf 5839167571) (lf 100066027552796) (lf 100615582834835)) (node (lf 1324083581831888902) (lf 123710025195679) (lf 15302344762) (lf 1324083581831888902)) (node (lf 417811) (lf 679987) (lf 417811) (lf 417811))) (node (node (lf 110512261243017) (lf 125907571875973) (lf 10200743943) (lf 110512261243017)) (node (lf 50031738707987) (lf 999917878962077846) (lf 12483625018) (lf 50031738707987)) (node (lf 828759099802157192) (lf 141302345474265) (lf 1638595) (lf 828759099802157192)) (node (lf 855785096552431766) (lf 8523833403) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 1302673) (lf 1695949) (lf 688135) (lf 1302673)) (node (lf 14765236364) (lf 14967087323) (lf 11543273516) (lf 14765236364)) (node (lf 130303739125901) (lf 7315742819) (lf 16913072252) (lf 130303739125901)) (node (lf 4094124077) (lf 140754602934462) (lf 4094124077) (lf 4094124077))) (node (node (lf 1812127763) (lf 13758931085) (lf 100065759117336) (lf 1812127763)) (node (lf 11476983971) (lf 123709890977949) (lf 13893025846) (lf 11476983971)) (node (lf 12819226791) (lf 130307497500845) (lf 1884244) (lf 12819226791)) (node (lf 106115691372719) (lf 3178765) (lf 106115691372719) (lf 106115691372719))))) (node (node (node (node (lf 1597573) (lf 105015911309487) (lf 3227927) (lf 1597573)) (node (lf 696339) (lf 647239) (lf 10201194520) (lf 696339)) (node (lf 1315075282931302404) (lf 1135030266232520860) (lf 15436529718) (lf 1315075282931302404)) (node (lf 97318524526761) (lf 8523735087) (lf 138552827412566) (lf 97318524526761))) (node (node (lf 1237127) (lf 1153027620231119024) (lf 3195211) (lf 1237127)) (node (lf 118209782145171) (lf 6241820755) (lf 13423050780) (lf 118209782145171)) (node (lf 127005875314855) (lf 122610245099679) (lf 1597632) (lf 127005875314855)) (node (lf 4026941476) (lf 974935) (lf 4026941476) (lf 4026941476))) (node (node (lf 95118293082253) (lf 7896134315035445444742) (lf 1376391) (lf 95118293082253)) (node (lf 102815008776339) (lf 53332287348761) (lf 1695912) (lf 102815008776339)) (node (lf 129205167038635) (lf 1153045214564909264) (lf 15033172035) (lf 129205167038635)) (node (lf 106115288604825) (lf 68726725247036) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 927837191354318982) (lf 1925327) (lf 15033491552) (lf 927837191354318982)) (node (lf 12819095707) (lf 68725987057755) (lf 117659287601196) (lf 12819095707)) (node (lf 8707655931444491223180) (lf 16040960235) (lf 15033172047) (lf 8707655931444491223180)) (node (lf 1564735) (lf 141304224555201) (lf 1564735) (lf 1564735)))) (node (node (node (lf 1597587) (lf 140200551866527) (lf 3277089) (lf 1597587)) (node (lf 696349) (lf 1695943) (lf 123155503644696) (lf 696349)) (node (lf 95119098552453) (lf 53332690034775) (lf 12482797626) (lf 95119098552453)) (node (lf 97318390276241) (lf 1144045712696787118) (lf 1884388) (lf 97318390276241))) (node (node (lf 84122371432581) (lf 680003) (lf 3277149) (lf 84122371432581)) (node (lf 396334361072549896) (lf 4353854988144777773078) (lf 123155772080156) (lf 396334361072549896)) (node (lf 97318121824393) (lf 53332689952801) (lf 1572948) (lf 97318121824393)) (node (lf 531458844581576726) (lf 7986667575) (lf 531458844581576726) (lf 531458844581576726))) (node (node (lf 112711552966797) (lf 972888033719779464) (lf 12214919222) (lf 112711552966797)) (node (lf 1286173) (lf 123709622509769) (lf 1867944) (lf 1286173)) (node (lf 1417261) (lf 129757741613220) (lf 16913031292) (lf 1417261)) (node (lf 4501275802401721630746) (lf 572024230805094462) (lf 4501275802401721630746) (lf 4501275802401721630746))) (node (node (lf 3288604689) (lf 6241787981) (lf 16912449543) (lf 3288604689)) (node (lf 53328528744465) (lf 68725987057749) (lf 138550008840236) (lf 53328528744465)) (node (lf 3154468903) (lf 8389501035) (lf 16912449615) (lf 3154468903)) (node (lf 69823216705567) (lf 3162371) (lf 69823216705567) (lf 69823216705567)))) (node (node (node (lf 303109) (lf 9371806279240076607646) (lf 3326251) (lf 303109)) (node (lf 47832447049751) (lf 123709085556937) (lf 139648178307096) (lf 47832447049751)) (node (lf 1026913085091496068) (lf 69825498701855) (lf 12482936890) (lf 1026913085091496068)) (node (lf 450611) (lf 974899) (lf 17047535742) (lf 450611))) (node (node (lf 92919001391241) (lf 1613893) (lf 3252619) (lf 92919001391241)) (node (lf 972878684850667656) (lf 122060287959238) (lf 139648446742556) (lf 972878684850667656)) (node (lf 792726454291169416) (lf 436899747296051232) (lf 1884352) (lf 792726454291169416)) (node (lf 104465954168998) (lf 8389615675) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 647199) (lf 745551) (lf 1572999) (lf 647199)) (node (lf 14765236378) (lf 123159866572952) (lf 100067101294636) (lf 14765236378)) (node (lf 97318390292645) (lf 15503769766) (lf 1638484) (lf 97318390292645)) (node (lf 12752216218) (lf 141304358887615) (lf 12752216218) (lf 12752216218))) (node (node (lf 936845489248239752) (lf 14832771277) (lf 85772107743256) (lf 936845489248239752)) (node (lf 2885984291) (lf 68725718556701) (lf 12214362166) (lf 2885984291)) (node (lf 11745452199) (lf 68726792233005) (lf 14362001492) (lf 11745452199)) (node (lf 106115691405487) (lf 3293443) (lf 106115691405487) (lf 106115691405487)))) (node (node (node (lf 188423) (lf 106115624272048) (lf 3342661) (lf 188423)) (node (lf 118207768879251) (lf 6107603027) (lf 102265050841116) (lf 118207768879251)) (node (lf 100616656707747) (lf 140202833862871) (lf 15436562490) (lf 100616656707747)) (node (lf 3959873587) (lf 549504032302579762) (lf 3959873587) (lf 3959873587))) (node (node (lf 7379382255801213173892) (lf 918844288368394372) (lf 10201653272) (lf 7379382255801213173892)) (node (lf 10404368998033204142098) (lf 122060220711062) (lf 1573032) (lf 10404368998033204142098)) (node (lf 32438613270563) (lf 141302345474257) (lf 1695811) (lf 32438613270563)) (node (lf 104465886920854) (lf 2072701) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 1433745) (lf 1679555) (lf 1106004) (lf 1433745)) (node (lf 4228128799) (lf 14832853147) (lf 13087637548) (lf 4228128799)) (node (lf 130304007577741) (lf 7315742763) (lf 688207) (lf 130304007577741)) (node (lf 8389107771) (lf 1153061708313116862) (lf 8389107771) (lf 8389107771))) (node (node (lf 10403111059) (lf 15906611405) (lf 102264782405656) (lf 10403111059)) (node (lf 93469629776035) (lf 139103322218701) (lf 12214501430) (lf 93469629776035)) (node (lf 16040452263) (lf 139104127393965) (lf 16912449620) (lf 16040452263)) (node (lf 106115691372703) (lf 3162383) (lf 106115691372703) (lf 106115691372703))))) (node (node (node (node (lf 1204359) (lf 105015911309471) (lf 3244315) (lf 1204359)) (node (lf 237593) (lf 778319) (lf 13892780056) (lf 237593)) (node (lf 95119098552483) (lf 1135028616763637916) (lf 138550679928886) (lf 95119098552483)) (node (lf 106114751783085) (lf 140203773485287) (lf 139652339056726) (lf 106114751783085))) (node (node (lf 1368199) (lf 140750441873584) (lf 3244363) (lf 1368199)) (node (lf 118209782210711) (lf 414379549934633028) (lf 10469629980) (lf 118209782210711)) (node (lf 127005875364007) (lf 140202699579551) (lf 1638592) (lf 127005875364007)) (node (lf 1499191) (lf 974903) (lf 1499191) (lf 1499191))) (node (node (lf 112711552868493) (lf 110514274869385) (lf 11543085063) (lf 112711552868493)) (node (lf 120409073868947) (lf 5973401625) (lf 1376340) (lf 120409073868947)) (node (lf 129205167055019) (lf 1153045214430691536) (lf 1867843) (lf 129205167055019)) (node (lf 101717040758936) (lf 2089087) (lf 101717040758936) (lf 101717040758936))) (node (node (lf 1187857) (lf 1794243) (lf 1867783) (lf 1187857)) (node (lf 12819095703) (lf 68725718605909) (lf 123156845821996) (lf 12819095703)) (node (lf 1062946280693907596) (lf 15906726059) (lf 15034081376) (lf 1062946280693907596)) (node (lf 34638576148511) (lf 141304291885280) (lf 34638576148511) (lf 34638576148511)))) (node (node (node (lf 1597603) (lf 140200551833775) (lf 3178789) (lf 1597603)) (node (lf 696325) (lf 1827023) (lf 15302066200) (lf 696325)) (node (lf 125905692598437) (lf 69825498701915) (lf 13087752250) (lf 125905692598437)) (node (lf 106114751766673) (lf 909421) (lf 16913301628) (lf 106114751766673))) (node (node (lf 92918464454789) (lf 811075) (lf 3318163) (lf 92918464454789)) (node (lf 101165338640520) (lf 4353827965996922093590) (lf 15302098972) (lf 101165338640520)) (node (lf 97318121808009) (lf 436900847076180048) (lf 14362869846) (lf 97318121808009)) (node (lf 531454995955236886) (lf 8523849851) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 918828891648401540) (lf 972891882211819656) (lf 12482723847) (lf 918828891648401540)) (node (lf 121506572230797) (lf 123709622509721) (lf 1884328) (lf 121506572230797)) (node (lf 59926403964965) (lf 15973802182) (lf 17046683715) (lf 59926403964965)) (node (lf 105015911211163) (lf 572024230804963390) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 5436088337) (lf 7315628109) (lf 16912539772) (lf 5436088337)) (node (lf 10625473221738958618640) (lf 68725987057741) (lf 139649520484396) (lf 10625473221738958618640)) (node (lf 7449468971) (lf 68726792478765) (lf 16913129596) (lf 7449468971)) (node (lf 69823216672815) (lf 3227907) (lf 69823216672815) (lf 69823216672815)))) (node (node (node (lf 11074084997) (lf 106115691389105) (lf 3178801) (lf 11074084997)) (node (lf 84023517438318590189256710) (lf 123709085524113) (lf 11275567132) (lf 84023517438318590189256710)) (node (lf 1368103) (lf 123710025195735) (lf 117660227125306) (lf 1368103)) (node (lf 483379) (lf 1007699) (lf 139654889193596) (lf 483379))) (node (node (lf 110511187435657) (lf 1459208065340948484) (lf 3187075) (lf 110511187435657)) (node (lf 118759605084296) (lf 122060287959190) (lf 11544100908) (lf 118759605084296)) (node (lf 828755251310133384) (lf 123710025212113) (lf 16913006716) (lf 828755251310133384)) (node (lf 104465954168982) (lf 8523833451) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 647215) (lf 876623) (lf 1638535) (lf 647215)) (node (lf 120956816408716) (lf 6241869851) (lf 102266124582956) (lf 120956816408716)) (node (lf 97318390292621) (lf 130857387475110) (lf 1867976) (lf 97318390292621)) (node (lf 104466155389082) (lf 140754603065566) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 188435) (lf 14027432077) (lf 11275534360) (lf 188435)) (node (lf 6644080675) (lf 68725718491165) (lf 13087719478) (lf 6644080675)) (node (lf 12819226795) (lf 130307900350637) (lf 15033172052) (lf 12819226795)) (node (lf 106115691405471) (lf 3326211) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 319495) (lf 1153027620231119024) (lf 3211591) (lf 319495)) (node (lf 100615985504407) (lf 5704933395) (lf 12886179868) (lf 100615985504407)) (node (lf 127004935774371) (lf 123710025162911) (lf 138550948364346) (lf 127004935774371)) (node (lf 3691405331) (lf 2072805) (lf 3691405331) (lf 3691405331))) (node (node (lf 9887797112474236461060) (lf 1630279) (lf 10469212167) (lf 9887797112474236461060)) (node (lf 102815008792731) (lf 53332287348821) (lf 1376323) (lf 102815008792731)) (node (lf 10994736874783114616866) (lf 1013431976714764496) (lf 688195) (lf 10994736874783114616866)) (node (lf 106115288719529) (lf 68727664902236) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 1302663) (lf 1794253) (lf 14362001415) (lf 1302663)) (node (lf 2080595991) (lf 122060556427418) (lf 13423181868) (lf 2080595991)) (node (lf 130303739076749) (lf 7449960547) (lf 1695828) (lf 130303739076749)) (node (lf 68723570860077) (lf 140203706269886) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 10335994003) (lf 14832738445) (lf 12886147096) (lf 10335994003)) (node (lf 1351717) (lf 123709890863261) (lf 117659958689846) (lf 1351717)) (node (lf 16040583343) (lf 1135037413930401964) (lf 17046683732) (lf 16040583343)) (node (lf 140200686117047) (lf 3211535) (lf 140200686117047) (lf 140200686117047))))))
set_option maxRecDepth 524288 in
private def p2369359 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x71401d85af012208740f281ac842f085c10cc3a70c36109c22684fb0c01085e10b82190316023424b42178432062c26284650432062c0c3818f042e02ac3098638842f0b4c10d82170a1e1184147828b0689143e01280230b5d086610c850f043a07141de82490b3a0234303450f8a1e08642fd45d783ba17e211ac2350c1d143e10c8223067a08740e284c505a611a630283078c1616a216dc2e10b7a143c29081e30bf10aee12182ba843302ac30982188493096c131830684330b842de83bd05b6079416984690b8e07d430c84f10a420c2c0ca81ab035a0ebc1e6811701220e042eb80b30a3a08641a2824906a511a60f2828f051613ec1a28195035a086404880b285b70b4c14b80370c2e0b6c1a28219016d02c62ff8119016211a4314c08b08f117a6045847a88d317a431582e10b7a0ef4182861d08d2061c2d185cf0c4d11a62f4862b043a071c3148023004e04d4234462b877a0c140c780450c5618b22f4c3bd0c3a0b8416e84eb03ea168e045843c89d716f431342dd877a0c1402e818f008a034416e830304c209f42cc85a281630ef430e83050bfe046417080b10892135427383a7032a16f426b84eb0bd218bc25b81890b9d18be0c884b68bd30b842ff84e7074e06542de84d709d608740e284b689d707942f481ab09ca045c2d984ea81630464058862f0c62062c0c386368c7318d40324637888a0b842de83bd0c3a0c1403284bb0c6b02fc0eb815701a118c608c80b1043a071422286308c6716f42784631877a0464058862f0c4617ee10e81c508cb0b8431240b18c5e02c40c5821708ca11ce01285fa88cb0ef430e846185c207d431240b18c5e18c4011862f077a18741708631004a119422683a701620b4423085bd08a207e423983110c3118c61de861d05c207d42e383e7044e0714312462f877a0c140c78037008a18b603a827506060b74068462b8072071c10e4629877a0b842de86230c4f022c23e44278746109a2f4c1e503f217a427746238c3e188c13e83028c4b16f425d46238c3a0c1430f830304fe0344310c5cd02cd187e16e81d48c3b096c13183028c370e941d384fe8c3307941f5847303ea148230bc07504fe01141834615811611d2287c50f0b521272309c0250046175c21e4601859a1802308c1c5044d046608c84bc8c1f0a6c16082a68c1b142c305c14503a5182606781d88c0707940e941198232092e045847e8233180c29a803b0bfe136422a852b0a4a0b841de824b0a5e0a6c153808d046a127c304827d0a660ddc13582fb0231182626c8533062f043c1a6424b862e092a301c4550a56149416482c1059614c4297847f00760c5c29a45c3836e06d404f85c28b2b026c057438983ca0e041e6424b85a2090c125830305b60ad219bc3a30b290c5e1698243062e092c12785f304d60cdc14b83890c060aea125c27904ea092a2dac221044e039c2da41fb83fa07ec032460187c60c741a282970c01181e26085a9092d18161188233049508460c885b4841f083c1088064816b028c05a460381420192300c5c707b517fe17083088bfb00d403a459d84c216722fdc023015d0c260f085fa84bb09741338302860b0c2412f83048bf70dcc1e245f9875e0f0a219c45100c9106e048830b056d1036083814302c1102e0a180fc8807041c086801101820352186c03902710a86150830d05550fae1d783ce866b011406d4293886e0fb400041198a620ef41f5852d05260462189c03b0271046617683a50586115429585290a46114c2de832f066a142c18583110626022c042808f011a14e41ed81e504160834104806509e6019c0ca81ab01de102c206843508660fbc201800102320162149c4bd0a6614b4176829b058614a42918293083614b41b5837309b2043c1a68235054d0bc617883c28bef10ac12c45f5832a06ba2dec1dd0b79093601d824c8be7090c1a745f1832a1792216c093075a06b20e8c0bf03a1105e0c7818700c9060e0c1841700b110a609281b4814b02940dc4427874e1422065c42704b101f603e80ca87e710b412c83f3085117be026816a8bdb05d407d814a8197038c06545eb803a007c0d745e9875e17222f3c1f303a917960f081a486cf09f41b3826a8bc706440e282248227044c08580108bc3028415b4317862e0ad2211c09f00c903fe07f81a488370efc1cb83b307620a9c12c808f046e108c21b841a8bbf0ebc1e045dd85360ab21e9c15901b50f461e9839307a1176e1dd81c8872b0e541cc83ce8bb30eac0f481ac8baf0b4c05845d38ba6019405f820703a9174e0a085d28b9b05042e645d584860af2212c42504b1174e10281d28ba3082c10680648b9f07542e6c0bf00c90fe60a181d883ef0fe421541f583ea07da2e5c14103ea074a2e4c311079d171e100820300c917160f981b68b87048403245c1824a04da2dfc243057116f61da83c28b7704740dc45b9802208c4119824c83ef07dc03245b78312048409c45b5831201922d9c24306a904d608781348a83150400845b18a1e114400845af85a602d21ffc05904b20ffc21c84248b5b02e40e540a981c601f405445ab81ca0b7a2d4c2ff05f609aa2d3c36b0781169604c807e8b4705ac0b380f90295168600083f187e20fba2cfc00104b20fbc21a84268b3b09a4183459b876a0f0220bc3fd086e105a2ccc1cf02cd) (ReplayFast.packedGroup 6 0x2141528206846b0e8c1d285390a5e028c167831d056d081e0ee83b5032e0e741e081a501ee0d6c2cf40d383ca142c02281970b5a034a102c06708aa14ac292802d046a01f602f84550a5600b4102820700f908d607581cf839e036a02fc06700be092a08cc16302d6050c024801101bf03040ea405f819a13cc02f80df0a1614a42918453017b0ed40ca83a70b7a0a9405e839c81bf046406f81e782ae074a06fc02d01b502f6042808f032a07740d280f700020fbc21a840707ee106421583b505ce0bcc06f825903ce0d8c05e81cc8233148c229811903ee142a104c091022e06ba0fbc1dd076a06541d385bd011e0214152839d0782069407b836d00020d241fb841908610566032814103a505560a181d281d703ac19a815502b2074a0aac62101ad046622a852b0a4a00b40fb811902a907de016833482ab03ac0aa81cf82b6074a0aac0d70b9a0582075c16b008a03aa08cc3d303a503ae0b58163009205040a18065002202fc2d2405f80be079406684f30a46114c01680eb0a1604561d385bd05ce037a07fc2ed0b7903ae0b984550a5601f407280d702ae076206fc1dd076a06540d681c90396069407a807b01be023c067c0bd00020fc4203405f81d6017c06740eb89e607941d385290a46053417382f300be142c0ca80ea80bf13cc02f84550a5600b41de83350ba20fa2075c0eb0355017e25e802d01fe0454195805f019d04560f283a7032a14c40d5811701fe16f428584550a5614940168403022a011402485d10a720ebc1f58311077e14bc1b585350a6616cc11a411581ae073c0b040ff83ca06541d385290a46053401682ed05ce0bcc0d580eb00be142a075c3b503ba07240d283c101ea05b41ae813f04b207dc20a405f8a6207941d384550a56017c18580eb07d614e4105807d866a019202fc34106860b4c19a80db009a0a62016c5ff005a017c26c8629022a0b8403e84e1089203fc25b41158c520b8403e81c1043903fe0e081910312019404f80af025a06ca03ec1ff03e613bc2eb84d680bf00b402f80ff00f9029e05381b681ff11841de80ff030e0b840c7811504920704239815500c9044e0e081b681ff03fc1d7811305c2022c23a81e3078503fe08980ff077a0c1411183e30679044e0e0821d01ff07cc0ff83bd0492167416d83048163070c2e1407d80be019e046849e80bf00b403380b101fe01f40c584c505c201f40c3818f022a017c0e0811280bf0b8403e8187031e0454110833b0412017c08c83390c4d082603281bd804a009c0d94119813e02ca08ac1f303fa16f4289843280fb0b8403e821d038209442de8113811611f4241830680fb0b842de81f30c4e07cc289845103f6011417d81c1044e0cec068807d016502c6033852b0a4a16a408a852b00ce02c40b985250b5200b41708119008a033c22a8525028a08240ec8539018203e41b58169022614ca08cc4550a5600b41708065040e033a058c0670a5614942d480b1022b183407fc2e10b7902c6033802d0a56149422a82fb05c202c41b5836701f214e4104820f0a1601140cb81dd01fe058207cc3af077d02c6295852505c20ff40674067805a019c05882e101f2063c0c383bd0c3a0b8403281fb023204520aac1c102a9045608a84eb02ab027c0db4119831e0ef430e85d28163019c01682e1016203e607c85bd08a103e6013802503e606f2058c067005a0b8405880f9043a04560e084ea81f30ef430e82dd03f502c61de81f30c3e08740df830304fe09f40b385ef01f209d412e8623023202c408a406785c2019c067c5bd0a15019e1de802d08aa033c29c83a3075e14c4294852308a6187417083bf06e20db40aa806708aa12f40c2818d0b9d019e1d781e5040a081c1f583cd00ca0c54187838500ce0ffa0aac2e1077a00b422a80cf0a720ebc1df853306d6187412e81550c3e0c0c13f811882ab0dac102820700ca011408c40cf8c3a097410481d303aa174c30f814306ce033c0608303002209e413a80b102aa01cc00d40b182d6005c30b402d816217fc01684de881b022c2414217811a126a016c217005a02c4170808d0b7a154c22b8511094a0ce42a9853b0b520ff41bb855688130d5c2b543fd8b5205143048166805b02c401685ff09bd086610e822703f20f9a016c0b1005a0b842de8510805b02c410b802d08ae0ef40c78187060a187410c8638805b085c01685a3077a0c1412e82190c46011410e861f01a2071c18180c1081a09f42f7810d002100b610b80b108ae00b211ac5ef047a0d32016c3bd060a097410c86230c3e011418180d104ea030430b802d04fa00440a1816684330ef430e82dd03e9085e058852681df016407783fd086e102208cc0d102d6030408940b18bfe04640588217043218a411a8461811a185211ac5e9046a168c128833905c213aa19cc18f030e01940fa8634846b168c1708235038e089c10e83e306760944230833888cb017402d821488c307d402282e101a216641b583bf075e0cf60458494846b0b841de8251046a13aa19cc1e5032a06b42de809108fa10b428b85bf0a3909460458486846b0bec11a825103ea088c19e8468846b0a5c11a425185f60ce419d822303ea08d601c8616842f086410b84d508c212dc270844905a60b840c48191038a00ec03285af0b6a028419e84e5046a0942230c195096e)) (q (ReplayFast.packedGroup 6 0x41a0afc10b02d20ddc21740fd828600241fc804d008a003c0fa85d103b203942e9821301fa05fc0af836886f30df41bc800e885f0dec007433983d20ce21fcc0c307f107360ef83c0829f065c0f081cd034a053c1e04147828e074a205c14102c1010602080da820f041c205438d822e0e321eac1c5006a02ba1c1c2ed0bf10cf61448382836f06fc0db403d837e00f200bc1bf002d0cee16083d4847b138419e41898a260cea036c06f00da0e42090c12506a902a609285b2807b088420381fa802f08f40908189007a005c0994029805202a201ec05d007a08f2053c1fb014e0192215c1f3036910961d783ca88470dcc2ef41b783e606dc0da8121043a064403280e30bcd1086088813a87af0a4414783d680e704cc039813685e30234043848884fb0ebc178423382220424119835482f712a413e40fd82ee05ec07e43fd851a0a3c15e41b9824a06e20ddc09f037509fe1c5820107b103460e185c081330264057404f81aa034413f804e84f716cc1fe85f28033006413d821680d707fc110406980d601a4199441987620dbc1e04415832a10b206ec093015a0374216441387560d5408b81e685cb0b941d983c2881f0f0c1e0826f05ca032a1c2c36d07620f021c1c38507060ffa206c29b0555101e0c88226880b13c41da8506829305d407d81488807171428f4401838207ec0da81b7024e108a1d4c3a906220f2a1b1c3a905560d8c1e543fd82fa04a21fbc37307810a9e17680f8853b0a7415343f381ee0e7217cc3f305f10fd61798371077d0fc61418287065d08a61168229054d0fbe2f5844a87db124c1f4c08b0af900460ff81b4800b15bc0078005001a0042183c55f060d0f561d285dc87a709640ce84f4862b0e7c2c84259845a09620f6c3bb062a07b213cc4c504f10e361c0835084f30014007800d04f107b60f683ce860f00141834367844e08840fe841684fb001413e4363847e0e041a742dd89f6003c002800d05b90d761dd835b8752172202cc05904a2086219dc00506750cf6002833c86930d8409fc001082604fa19ec00d001e09aa19dc00f001a16c213ec00f001a09f2183c00f060d0ce61d581aa85ef0e1c1a741d18316071410e419b8c1600320ccc199033616820c3c187031e07d40e8806485d30f141e082e905ee0ec40654335832a06b2194c0c704cd0c3e2af8143028a0014183c00d05310c0e2958145000a14ac0a18145001a0b6a008c46f00210bd621e82f485bb113416e42db88aa0b6a14cc45d0a810a06235829884fb11041404279888a09f2135c44904f108ce0148232848b05fc12240a9851a02a210cc28504560862007c00f04d50016002826a801b003413540118a9a004217ac48300210b7627b801085b7149400842998a920042140c4a3002109f6260801084f31374008426784ce0042119c233002108c61188010849310641244001885e000212ec4350809094621a8420849b10e4212405988020162000c3f5000109261fb8000848b0f541b280b8848306742ec423d837e16da08dc01f023508de1148236843300841204097803a025a10bc231047900f6011803c840f0a2c14c4129804e04a205ec28f065102e6148838c815308cc1224067804a02a202fc05f00ce02e405e41f787c60c741a040bd811a10fc25084a7093a16f405e824905da126c25a84ad03fe0f8c112808b038211d20acc1e305ea17e205cc0670172023425440b980ce118402f80b9038207cc10e40b980ce02e402f41158486093205cc0b9011a126c24b8195038a08740f281f5035a00d4075c091015d02e61d3821680cf02e4128806700be00b405c80eb043a06fc07fc08b08ed019e05c8251017217a403380ff0172056402f822307c606541d380b9019a17ac0fb820703d20452103c0b90c4d05660f280cd032a0e9c2f58627022b045408cc08b0901019e016805f00ce056207fc0b900be00b408c825d0c4e0e9c0ca85eb01fe16f42a28565040d073e17684ea8233019c10e81c7081a100c08c40b980be00b405c828108b214f40e784fb038208740ff81f30ae6092428941cf8a7a116414080cd039e02f428941cf85160a3c0e78205867e0b4c2a941cf877a08640e284c48173017c01680b903820874075c33503f502e602f802d0172088c10e81c5040a0f8c07581cf089613e427a8509049213c20e7c427039d0966117839c839f06542f581ce83ef15c42a780bd0a41073e25d84bf03ed03ae0e784c101d5081602f80b9043a071406682590409097628082ed0c65096605c802d02b30cd406a80bf02b108d617683be8173017c01681e50172065c1da81dd046902e603380b9097508d62d680d4841f0ed40ee83c0840b081423185450aca140405e8518840b0bb431240b9866a171c03381e5038a083c06a80b901ca08540bb8163021e081428d420f81b6057c06a80e5042a05ec0994205832e0ed40ee81ca83cf06540d5412d86560f9a033c33503e9017e02f806681a704b4057407d85da0f0a02fc07d0a16017c07f8531046a092a03ec07d005a08140f380da80fb019c03e850b03ba0ed402f802d01a6142c294852308a6092429c40d388aa14ac069820e849307741d182070bf10816102824a8233073c08c4105800204141f68437081d0816102850b01fe14c402f8235846a16f4294852308a6081e17982e7011e) (ReplayFast.packedGroup 6 0x16f408a82d704e500be125802e861310a40174121824200ba068c0d1005d016602c802e84db09b401742bb857600ba17bc5d5005d041e083802e846708cc01742f5882600ba179c5f3005d09ee13d802e85df0d8c01741fb83f600ba16ec5b3005d049e093802e8247048c017411f823e00ba121c243005d0af61c5802e855f0e1c0174125824a00ba13ac353005d081e1a8802e804b0d540174023869e00ba004c2230442062c0e3400784ee081a001c003000e002416d82750046009405781c5088909d600482750006001c045829880d303b4034400f801e052a151c1c500c100fe0478085007d04de1da813685030784211402f805e0a04151429187760a4203cc3bb00f10a8e2c9802d0af50a7e0e2809f80760b4405b402f8b1a15ec267802f01161242017c535011a12c423581c5013e02bc01780910a0a09940f280d5043a038c108409f8076156201fc199007d00be23580af013e0844017429d8076071409d428b85da0c22140c39f0b1902d616880b483bf089c110818f029104fe0cb828a805f00bc09d81110b2a0a0208ec031084100be08e802e826f077c1fb41098582096a07ac03b026d00fe20c803f0342032a04ec09d057101e608480150bb6072c1e6836101ea01e409f4291821200540f482410672176c1e6807701e60d220f5c28f034907261da839c82df10641e282ef019504260f581c902de0f3204ac2ad05560254010402f821204ca00dc02f021a006a147c195032e13c2146c4b305fe162a0a8c56102a1096e1d2840c82a3150c22f83fe807f0bcc12d401382a60544009803e84b70dd41e2425985e6096a0d0c3b304b104f60d0813d0bb506662d081990202179213fc2e7053909d6003800305e909ce1ba836f0bed092e1d5824a82cf0eec0b38240829f14341dd83d2822b0ed40a7405985a20452010c02100b10996008833483cf00440f340fb82ea03ea131c39f095d096617383c284970ce41c683cc845b092c296406980d202b208cc1190a7d08ae0c2840a83ef152c1d782588193074c06481d8837b0e7c27441b984760d3204bc29b053e025a064c0e501910346092823301a106ce1518077055d04a601880ae822708ac116854306220aaa054c023051901f6046852c80b30a1402c406b80920a62008c011057a0e9c28281290922028c19b81130a6a00461d38129037201ac008861b08f612e418e82cf04c602a40e283e303ee0d1413a8407040d01ae1d381b9002204a423d84b900d6141c05481b300fa14020d9c1dd036607e427841b383c2074426a40a9874e13cc008c011037204a41328125052207fc0df81b3037a028c054848e84cb00440dc812908ee028c25e811383fe044a008c1b9074a04a424584c903860494008826480d70e9c03581b90c3604a423d84b9089a13cc1f0827f038a09cc1018211044d09ce2f1828f07b5098e16882430076045417b824f04e60b7419182b480d706e4131806b0523098c13280a304da12f2131c1b9025211dc148847e80fb13f41c9807c80d7070403541b9874604a424a83a50b0e109c0518263038206e4269428f864e0192059c0b3016e028401a8064806f00dc05b428d806e0192136c1c3037102a60df8125014a02a4119801700e6029a094c129011615ea035c3e100d504a61d3828f051a09b41488128866715f40ee8514836f14dc0ee850a804f06fc0db802708550af61d28582852304940ff83de851f022c263428d8746022c2bf428b83ba0692136c08b0a5909961d2852e84c70e8c29c406180c20de207ec06101f908460308210836f01840db40a780c2029a01ec061007907ee030840083eb01841b3400d80c200320cdc061033507ce0308416830f01840c3400f80c2003a0c4c06103f502c603080b0829301840fa406580c20192094c08b09f9019e29b81e109b1018e198826d0665018603081290ade0f5c1d1857307c214aa030c52b025215bc030837d0ae5018603384c5051a018c0308291078e052410a856b024a0d5a0a4c0670292158c0f281f309f6062419a4149829204a42b7828f05160f7420d414980ce079414682910ace0d74289856b03e613ec21781e680cf019c14682910811019e13184fb022e019c15e851280cf098c03384c504ca074c0e8814880cf045c27d8487057a144c0338563012617d2033c06703a90af6094856f033a0e840d54067851a0a3c03382bc84c713140df82630ad50f7e0df81b484c710a426242058102022412441298252157a0c4c09107f904a609485730a5606242de81290ae614ac145828f05c20bb42b383e3068504a61de828b051e0f1c13183e70252157c016820486e3062c02f42638abe00b4094855f075e14ac262828b051e0d0c2b3823506e613840c5861084b70dc41e2418984ca098c12d8189051e0a440fc83de825304a424343a1851e0a440f281e9074215ca217c11706ad106e132826304b605ec046855e8253022c2af40fb81f604a213ec1e304f90f5e1d183d70ae50fe603b81ae84270f1c1094339833a0ce21eec3e506020d0a1d0c3e107b90df61f083d686f3101c0fa822082ff15e40afc08b091d0556016852c81fb0fe40a180fd02aa0ef40af83a082d30a6c04982ae82cf106c1e7415582aa0fe40a180fd02be14ca0aac00907f2050c07e815f030e059c1bc858e81fb03f40aa4107823e))) (q (q (ReplayFast.packedGroup 6 0x25a033c1e900cd03c601f80ef864e0002073c141000102861f080a081c70b2427e40e182c20002036c06d0611037e087829c81930bec06440cf82160002065c10f0001032606481cd0519032600281b502f5015602a8125019102de0fa80008143071405040a38442089c23280e702e60192050c221044e080c108409782de0f040cc839902060692031c063091501ee2ba802109f9019e1dd81db032a004412081cb027a0f3c0f681a500f60b6408180ce805f0eec0174001837a13b427180010582139426f84b709c61364045829f08f1014616980b6809709940574041852204fa000c0a309aa0e9c0468499011611e4042808f032a136c223805109de0ebc01683f501aa036c033813f09ae030c02085a100960a9417682e7073a02841af8359079608f4185827700020b4c26f404b810a111c04784db0082092420e805109de0ebc1fa83bf06da060411b827e8083023424c805109de136401680d5014613541d3844709b60654033813f09ae02fc06080c301b603c413580410096052403281470479019e1d783f5010a023c0d181a1070a17e40c082a507e5014625b80a309aa023424c808b08f2065403381a5027e014426b4067811a12640458479010a023c05184d5032a0e9c26d84470346068412c83850302028407880f301ee09740f380d103ca03840488097073a0ed426b80df04d604a40e284d880a30ef403381f9038a00b402840b587620ecc05040b1833e0fe2055c09301a102a61858000814b02a405a403785a600da051c0a309b101e603c813e80db049403640a389c6022c23c8069096d025614d82bf06220bba037c0e305bd01b60df81fd03120844186406b80d6070c05185bb00d201b416d8125014901b605181c3025101ae297806980d601b409781c300d101b603681c3012a084409c406d80d6070c095806d00dd02560fe81ba80df070c057406b80d600f2036c1b1043901ae0e1806b043a062401a8131036202ba035c191043602c2034c03503120872029c11f05b900860ca83a7058601b407e81ef062200842be809505860a6c188825b03ee0bac171805304320ea420f83b70195014e1e481a90739008603180ab034e06541d382c307de01b40fb80fd03d20c44212827d02260084255851500de0b8402984e303c201aa031c3a7058603f403180690911018e0898186804307bc0f88311004203bc15080630679061e1d382c300da0c442498093030d06a61af821904a20282034c311012601a4158802183de07c4010411381fa07bc0f8831105da0b0c12d806f00410256037829b012901b607e81ef03e20c4416182a9074e044c0d483a9072e0ee41db82ab004201bc10c841f0196018c137806c83530b0c18880fd07920e7c177829b0af101be0378330830f0ac411f80fd030e06bc08b82ad072e0ea41c08274830f0e6c0d482ac81fb0c4416183a706b60f441ca8397070206ac1558117047e09d2037c06f065d034600885f4813709b404d80d080d70e3c2ef405381fa035406d80c100d500fe029803e830b014c125408380a6020a0b7c05302dd060e02982728303014c2cf40ef80a603ba0a9c05303050546029840e8213014c17c40cb80a60932050c0530195015e0908125014a00a202ac125040d014e2a8818502a6095c029805700aa094c12a80a1090a04240a882430aba0b2c0c2856d03020b3413882b482130c642ae40a18aba0a1c14280a102121582050c55d04860b74179817d0142061c16882fd00ca02a414b824e830f06142b682ed030d02861688243030a15b42ae828705060aec05080650152093c14b82ed05920cba0a9c5710ada0a1c14483af02a50c66143828502110bfe16982fe85230eac14841678756059a04ac3ad01290276168809c85ab0cac16a40bd865602f2182c32b0609000619f800086270d0c00043018682000217fc34700010bee17d8000859f0b3c00042cd859a0002169c2d300010a5e14b800085fb0c7c00042c58642000214ac31b00010a4e18c800084e30c74000420f85fe00020e6c2fd0001072614a8000836b0c0400041ad87c600020cec3e50001061e16483f0830b0e7c2b4418185da0fc20b6c2c501260ac20a9c011079500be0f4802e81af00b406b805e80030004265411b831a06140324001836a0004298818b00be15da03bc3b50399009e0ce81c8800314c4000850109ce06d41b984cb036a083c0138518807f078401f400180020cd42464001836a139c2658373000207940f085650a8a118c29881c50782020c1da84ad0a320f141708051843a0ca406a4001832a139c00881ad0002079a009c1c5062500060da85f1020604040da837303c215942a2846300ee0004149841107f6046c028818102da020c0a9801304e20f1206bc18703e6055c05f80d6813b090c04e43378292075219ac08b0aed06d60da858a84cb02441324329817e08420dac39f0b1103261c481b48017002c0a180fd01910a8e0a4821c8007000c15141df8006077a193c00306e102ce00180b280c3000c030421180060842053c003014d00f6001803c83f7000c0fd41f5800607d2174c003065107ce00181f28463000c11842678006099a16bc0030b71061e001818680bf000c02f418980060622058c00301610526001814880cb000c03240838be20ba408180830331092e0ed83b50782) (ReplayFast.packedGroup 6 0xb7c159807e81d703ac087c01d023201641f641018a0e059428f4059807e016424440eb830e040413480cb025e05bc087811300320bc407585ed004a091c09a418784d205e40e3817d05aa037c0378157044d01be192806f056d061600c810e82fb05f4179417984d2032c097816f021e044c00c817905e5040608084b88103048c1034005823e04e4002406380c611ea02cc1e105ca0202001c0590005032e065800280030004001416f82de000a067c0cf0005026e04d8002823b0474001407180e2000a0c1c233000504d609a8002827304e4001417f8476000a08fc11f000505261a5800282870e7c00140e78472000a03cc18d00f100be017851e81b3000c065812f038a04ec0a1822481ab03c406c40c1821e01140a680e6813f027c0ab40a983ca05241f58297015100f6170803c8093036c06a804901820a62026c10701b60354024804c80eb01d415a417982f202e2010c2f3004205f616e817d0171051e11380fd028d05ee0c5820682ef023426341738116124a025c069038a056c025850682bf131c03484fc828f04c411040f782f60bda06cc0d90422063c07b4129825e088a07bc18d01ed041617080d481b3063411140d183160642063c29705fd0276068809d0236019402282970bf9001e18982d3000d02be2f6812881130274068806480ef0dcc0414003800605fa027c07706ea0dbc04440038a66000c027404b83ca012c09840038006163c0f080af099902d60ab821b013f02fc06c404f8af214cc001858f01de1332001c5330af2022c0018503091e01a4266400382ee000a010c36505e5000e2478003016a067401084cd038a160404f8556807b071406a80bf0422031a018c0c3020a02ec0a4814703ad000e0b984cd000600f4281400382fe057c0278031099a151c233800300ce146a0afc4cd025e18440bf404f8af2057c02784cc80631334018817e82ef022c2bc4169808a036a07ac131044503ae0a680c3020a039a03cc07901d1039e19b80bf00c903460c380d0813b062404e40d1817e0752055c0e5031a089204ec0e703a5004e268855b0b1e027400984d10ab60b740758584813b13442ad809d0b0a0494283811701a2049428381170156124a04ec58f07da016602c809c80a300ec0e2805081d7124c29b80430a0e15f416383a502d2026611f8024802700ec29b81c5002603d410880990465034601d8537038a03ac0684161811a15f20aec4f10042145a0a1c035026306140c1806481d3039407b406f81d201ba082c0450175036605d814303ad02f6098800b0186076203ac2b901d202f2026c0c105b500e601c8297008a01d2019c03303aa07640bb80d902c201340cc80ba81b3065c16f815d042601e2019c0bf0182030c08d800b05b600cc024810500ca0a5c03a4007800e036a066c0cd060902ee06c80ba8333083c05d419785f602ea022c0450175012602480ba809b013405d40c3818602ea05fc0bf0175030606080ba83270f1c10a40bd878e02f205cc3c7017103de1ed80f683230f6407b418f858a03da0c6c1ad01ed062e15780f68313082c07b4187841a03da0c2c20301ed060e10080f682f70c8c07b4111857a03da078c1f901ed03960ff80f6816b0f8407b409783c2025a051c22f016901b61d783cc808706fc036401b8086006a00bc069002d01c608881b8800f01c4003406b80d60484154802880f30a4c07b401f832e07740088078803b007400f80d1089502860a08368806300c4051858f03c20282051c1c5033a000c113851b03b604ba018c069038a013c05783c70b1e06740018227014604bc018817a815f013c2ef8373014303bc2bc404f88ce151c07b80a10b1e03c42bc403187aa071430880af0422088401880e5009d060613e80d682f702ec0b9c08d0af1035e06b80ba81b7036c05d40d581aa02ea07dc0fb06d1059e2c280210a0d032606480ba808306540ee8040824f049c103416583d2059a049c575012613f20aec2950b5502ce16780b282ab023427e4151859e0bf42f0412d8a46114c01f852c819303340644115875e040a086c4bf088600fa084c1550a6d0416086816482070dcc11a41018042132207bc4d3062a165c2a784710afe03c429c40598476016204ec2d10139031e10e81e50292012e01a804a818b04bc30840bb81ee12aa044c13f0b7a061408a81030202042405d8248810302040448096808f074c0ea80e7018e0314032815d0236011c0874001825e000204ec03b00a6027416b40f784c612cc250843f093e03c424b4037806e019206fc3c7025902de0e080b6816b03dc0824097812e10640cc80b502a1000606f800081af035c000400b8016000208dc11b000105be18b8000820f041c0004009801200020b5c1df000105362e58000809f0534027401b803600020b2c22b0001058e187800082c30c0c000415d833600020adc1d10001055e0f9800080bf017c0004135826a0002022c0450001010e0218000828f056c000414582ba00020a1c157000105060a28000827b05341bf413986ee0002024c049000104c60a18000825f062c000412b829a064a094c165000101360268000808f011c000411f86f60002089c1630001043e0b58000821b0434000410b831a000207ec18f0001020e0f18082816b0dd40cc80b481e707840ca81a505ca040404082050306)) (q (ReplayFast.packedGroup 6 0x1e035803b013500160018001000a01a40bb4005800a000c000806909850016001800100d2002c268800501ca07040348007031a02ac05b80d1025600440634007800e0a2c004400b800600040e0800b03f6017402d80a50b0a00dc2be83110676025404883bb0805002e0018001000e0a04004c05f01fa07ea003c1a702bd000e116800307d90016088812680070bc4000800501ca001c0018009031a0344008800b0072131a005c18d0002003407440098232002402c800b011610ea004c55505da16f40044007800200140728043000e003c03c818d01a200b401c818d001a0c4c0e48278801f010c17681190b7a002422180588013035c31340078086131a002c22d00020fb4002802b01fd00161d783a3000a131a001c1250242005c0df8029014e015c0014005837e0152001c18300e500060a1800302ee0014001816100020554046853f08b601dc296818d01b20bc2002c00302ee000c0b0800300fa000c0ac8281025e032c27e82f1038a04cc09d8117006a0ce415185148007000c25e80050006001c268810d098d001e000818d028e071c0048011001a001c0074011832e0664064802d060d00260c581390011003e0c68301001b06340c7816902ae03d2004c0fb02f5001600184c3000612f4001800505021342002c0030022000400284d105a6002425c828f029e0fbc02084ba8013035c0068009032e0664183816301420e04301806c80130034054809f00120302006c11f027200541834009819e0122002c0010006071c268800501fe008427e400582d60014004805f005a02d2004c4fd091215d420a81e5043a055c04f80bf032e06640b181d6800700040018009001a00f429b852d0022003c279805f004e054408d400f803214b2006c22d00130004009801b000600440c680d500120714062828f001a141c0598029004a045c0d581af03ca0244069821e801b07841b9800d026e1434227803e801b166c28a40098002004c001800907da03540194009800203540c6801b025e032c004800d0262047c09c804501c2003c0cb80da8027000c009852d003a148c229803f0a6d007600e84f30a46114c29b80410a15007629685370033042402f811b017e02ec00c814502dd004e0018001003a004c0178281038a018c09780cb018a056c12281330246008c0c981510051004e00e8003000200bc1d7803301de003419985a680070044000801f0062011c1168003002604b40db828f0a5a012c225840509fe0a6c0478085073a028c0f5404b8a5a009e229850b0a5e0a6c0478085004e028c09f4047845a027401ec12d002500c6000801f00a2004c06a8031006700cc01cc08b090210ec01f40338a7e116c0278514806306340978129007204c200fc001006213cc29184530a6e00cc28581e9025a007a019c52d0a6e148c229803f006500c60008051003a00c42f484fc80630084009802b850203ba010c515091207a420a857504860bd200ec001003a0a04009401d80fe04bc08f81390026005402f8306802b065c0184005817a09ea000c1430002114c291852d000a14dc25e803f05da02342de850b0112042c02f40018286000426880050002005416482ed0452023417685bd003a00fc01684bb01e2027c02f4015898e000600084fd0896141c071802101dd00060028015000100861768229007d006e0888080802b00541458012802b03bc0258172800315f40ca845b0a7e0044002801b0aea0b0c00081e10be20b9400a8097016206cc08b809880031554097857508b60004244842d012606bc08b8171026a0094103802b047e091c1c080dd015a05b40b780ed065a0dac0a983908037116c29f801b01e60dcc0f08489026e020c1e2803d0a29006e0ca801b023e04e4183855505ba082407b401b819604bc0b7800d0226014c17982dd02fe05d40c58299029603c402340058286001429681090a6e148c22984bd070600fc0ac804d036d001600280670036001401084d1038a037c030402183c20e0c263838309fa09f401e85f8803700141f683af0206002e29f845b00b1001600d80050172008400d800b00ca130c031c0cb025e07140b780630266006413080ae80cb0b4412180748017006c005855b03021552010c01b004200161b5811f0272001407c82ed060d008601083ed0746053c0e7801d09fa010428a40218036002c037800d819604bc0c2816e8017002c13d80cb025e05bc038811301ce08c40a0800c8037097c1348087027a021c1b5801b01be008403d82a702cd008601080c300420dac032855a818705ac0e284c2810f021c061807b022a059a061c0c300cf03342be846d0a96141c28f808d00cd03360f0827d070614fc22d84fd00ce1452061c26902fa156c1d781e104fa030c08283c2810f021c05cc07b02ce0e0c0ee818102b9018e0008062810f006c134825f02fa130c031c12f038a05bc08e82168037006c170806306d603e41f6402f805e141a031c10f0036021c066806301720fa2066c26902f205f426140b985c200b42de8514810f006c066806f00ff032c09780c080df071c06f816a803709a412f80eb027a03ac00d836b00c6021c018806502cd006e075836b0036008416a810100cb0ebc2ef82350665006e07580df04d205240a6802101720b54011806f00ca006c0e3816a8037041c00d826705d2) (ReplayFast.packedGroup 0 0x1430002000c00380050979))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2369359 : (runProg 5 (evenMask 217) (s2369359,get4 s2369359 0) p2369359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h26 h28 h32 h52 h56 h58 h60 h64 h80 h94 h106 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2369359 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1588,Z3385,(R (R u1 Z18 1) u5 5)⟩,⟨(R u26 (R u10 Z443 10) 26),Z1958,Z3946,(R u26 (R u10 Z443 10) 26)⟩,⟨(R u26 Z869 26),Z2371,Z4043,(R u26 Z869 26)⟩,⟨(R u56 Z1186 56),Z2806,(R Z4141 u50 50),(R u56 Z1186 56)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1655 u80 80) u94 94),Z3645,(R u7 (R u1 Z101 1) 7)⟩,⟨Z526,(R u57 Z2076 57),Z3966,Z526⟩,⟨Z948,Z2418,Z4064,Z948⟩,⟨(R u57 Z1253 57),(R (R u122 (R (R Z2998 u90 90) u106 106) 122) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩⟩,⟨⟨Z284,(R (R Z1788 u36 36) u51 51),Z3898,Z284⟩,⟨Z631,(R u60 Z2226 60),(R Z3986 u20 20),Z631⟩,⟨Z1051,(R Z2484 u80 80),(R Z4086 u106 106),Z1051⟩,⟨Z1426,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1426,Z1426⟩⟩,⟨⟨(R u71 Z331 71),(R u101 Z1892 101),Z3924,(R u71 Z331 71)⟩,⟨(R u7 Z722 7),Z2329,Z4007,(R u7 Z722 7)⟩,⟨(R Z1123 u94 94),(R u37 Z2716 37),Z4116,(R Z1123 u94 94)⟩,⟨(R u26 Z1518 26),Z3294,(R u26 Z1518 26),(R u26 Z1518 26)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1592,Z3469,(R u65 Z26 65)⟩,⟨(R u26 (R u10 Z454 10) 26),(R u37 (R u7 Z1974 7) 37),(R Z3951 u106 106),(R u26 (R u10 Z454 10) 26)⟩,⟨Z894,(R Z2381 u106 106),Z4049,Z894⟩,⟨Z1213,Z2845,(R Z4147 u50 50),Z1213⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 (R u1 Z1666 1) 37),Z3666,(R u71 (R u65 Z127 65) 71)⟩,⟨Z540,Z2170,Z3970,Z540⟩,⟨Z964,Z2432,(R Z4068 u32 32),Z964⟩,⟨Z1353,(R u57 Z3011 57),Z1353,Z1353⟩⟩,⟨⟨Z290,Z1851,Z3902,Z290⟩,⟨(R Z647 u69 69),(R u60 Z2235 60),(R Z3991 u20 20),(R Z647 u69 69)⟩,⟨(R Z1072 u69 69),(R (R Z2511 u50 50) u51 51),(R Z4094 u51 51),(R Z1072 u69 69)⟩,⟨(R Z1469 u157 157),Z3226,(R Z1469 u157 157),(R Z1469 u157 157)⟩⟩,⟨⟨(R u7 Z339 7),(R u101 Z1901 101),(R Z3928 u50 50),(R u7 Z339 7)⟩,⟨(R u71 Z749 71),Z2339,(R Z4011 u50 50),(R u71 Z749 71)⟩,⟨(R Z1127 u94 94),(R (R Z2748 u113 113) u125 125),(R Z4120 u50 50),(R Z1127 u94 94)⟩,⟨Z1566,(R (R Z3312 u120 120) u124 124),Z1566,Z1566⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1598,Z3505,(R (R u65 Z34 65) u69 69)⟩,⟨Z493,(R u101 (R u71 Z2000 71) 101),(R Z3955 u51 51),Z493⟩,⟨Z906,Z2388,(R Z4053 u36 36),Z906⟩,⟨Z1225,(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z4157 u50 50),Z1225⟩⟩,⟨⟨Z181,(R u101 (R u65 Z1692 65) 101),Z3774,Z181⟩,⟨(R (R Z594 u74 74) u80 80),(R Z2195 u171 171),(R Z3975 u51 51),(R (R Z594 u74 74) u80 80)⟩,⟨Z1017,(R (R Z2458 u64 64) u176 176),(R Z4072 u32 32),Z1017⟩,⟨Z1384,(R u57 Z3110 57),Z1384,Z1384⟩⟩,⟨⟨(R u7 Z305 7),(R Z1870 u116 116),Z3908,(R u7 Z305 7)⟩,⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z2258,(R Z3997 u20 20),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨(R Z1098 u150 150),(R (R (R Z2642 u113 113) u116 116) u123 123),(R Z4103 u36 36),(R Z1098 u150 150)⟩,⟨(R (R Z1494 u89 89) u94 94),(R (R Z3235 u64 64) u191 191),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩⟩,⟨⟨(R u71 Z364 71),(R u37 Z1914 37),Z3937,(R u71 Z364 71)⟩,⟨Z811,Z2345,Z4034,Z811⟩,⟨(R u7 Z1146 7),(R u56 Z2767 56),Z4130,(R u7 Z1146 7)⟩,⟨Z1572,Z3322,Z1572,Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1639,Z3613,(R u65 Z68 65)⟩,⟨Z520,(R Z2060 u120 120),Z3961,Z520⟩,⟨Z928,Z2411,Z4058,Z928⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u57 Z2925 57),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨Z186,Z1750,Z3868,Z186⟩,⟨Z599,(R (R Z2220 u105 105) u123 123),(R Z3982 u20 20),Z599⟩,⟨(R Z1021 u116 116),Z2472,(R Z4078 u32 32),(R Z1021 u116 116)⟩,⟨(R (R Z1391 u89 89) u123 123),(R u57 Z3117 57),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R Z1888 u5 5) 37),Z3918,(R u7 (R Z317 u5 5) 7)⟩,⟨(R (R Z703 u74 74) u94 94),(R u37 Z2291 37),(R Z4002 u32 32),(R (R Z703 u74 74) u94 94)⟩,⟨Z1108,Z2700,(R (R Z4109 u36 36) u51 51),Z1108⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z3259 u123 123) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),(R u101 Z1936 101),Z3941,(R u10 (R u1 Z392 1) 10)⟩,⟨(R u65 Z843 65),Z2351,Z4039,(R u65 Z843 65)⟩,⟨(R u71 Z1171 71),Z2788,(R (R Z4134 u50 50) u106 106),(R u71 Z1171 71)⟩,⟨Z1583,Z3328,Z1583,Z1583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1589,Z3386,(R u65 Z19 65)⟩,⟨(R u26 (R u10 Z446 10) 26),(R u37 (R u7 Z1962 7) 37),Z3947,(R u26 (R u10 Z446 10) 26)⟩,⟨(R u26 Z881 26),(R Z2376 u106 106),(R Z4044 u50 50),(R u26 Z881 26)⟩,⟨(R (R Z1203 u20 20) u32 32),(R u56 Z2808 56),(R Z4142 u51 51),(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1656 u80 80) u94 94),Z3661,(R u71 (R u65 Z115 65) 71)⟩,⟨Z529,(R u57 Z2080 57),Z3967,Z529⟩,⟨Z950,Z2420,(R Z4065 u32 32),Z950⟩,⟨(R u26 (R u10 Z1305 10) 26),(R u60 (R u57 Z3000 57) 60),(R u26 (R u10 Z1305 10) 26),(R u26 (R u10 Z1305 10) 26)⟩⟩,⟨⟨Z285,Z1799,(R Z3899 u20 20),Z285⟩,⟨Z635,(R u60 Z2229 60),(R (R Z3987 u20 20) u36 36),Z635⟩,⟨Z1054,(R Z2485 u80 80),Z4087,Z1054⟩,⟨Z1428,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1428,Z1428⟩⟩,⟨⟨(R u71 Z332 71),(R u101 Z1895 101),Z3925,(R u71 Z332 71)⟩,⟨(R u71 Z742 71),Z2330,(R Z4008 u106 106),(R u71 Z742 71)⟩,⟨(R Z1124 u94 94),(R u37 Z2719 37),Z4117,(R Z1124 u94 94)⟩,⟨(R u26 Z1519 26),Z3300,(R u26 Z1519 26),(R u26 Z1519 26)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1594,Z3471,(R u65 Z31 65)⟩,⟨(R u26 (R u10 Z456 10) 26),(R u101 (R u71 Z1988 71) 101),Z3952,(R u26 (R u10 Z456 10) 26)⟩,⟨Z897,Z2382,(R Z4050 u32 32),Z897⟩,⟨Z1219,Z2850,Z4151,Z1219⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1672 1) 37),Z3670,Z141⟩,⟨Z546,(R Z2191 u171 171),(R Z3971 u106 106),Z546⟩,⟨Z997,Z2435,(R Z4069 u32 32),Z997⟩,⟨(R (R Z1363 u28 28) u155 155),(R u57 Z3012 57),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩⟩,⟨⟨Z291,(R Z1865 u116 116),Z3905,Z291⟩,⟨(R Z651 u69 69),(R u60 Z2239 60),(R Z3992 u20 20),(R Z651 u69 69)⟩,⟨(R Z1075 u69 69),(R u122 Z2584 122),Z4099,(R Z1075 u69 69)⟩,⟨(R Z1470 u157 157),(R (R Z3232 u64 64) u191 191),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u7 Z341 7),(R u101 (R Z1904 u69 69) 101),(R Z3930 u51 51),(R u7 Z341 7)⟩,⟨(R u71 Z751 71),Z2340,(R Z4012 u51 51),(R u71 Z751 71)⟩,⟨(R Z1128 u94 94),Z2753,(R Z4123 u51 51),(R Z1128 u94 94)⟩,⟨Z1568,(R (R Z3316 u120 120) u124 124),Z1568,Z1568⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1604,Z3524,(R u1 Z41 1)⟩,⟨Z503,(R u56 Z2025 56),Z3958,Z503⟩,⟨Z909,Z2389,Z4055,Z909⟩,⟨(R Z1231 u120 120),(R u57 Z2919 57),(R Z4160 u51 51),(R Z1231 u120 120)⟩⟩,⟨⟨Z183,(R u101 (R u65 Z1698 65) 101),Z3823,Z183⟩,⟨(R (R Z595 u74 74) u80 80),Z2214,Z3978,(R (R Z595 u74 74) u80 80)⟩,⟨(R Z1018 u116 116),(R (R Z2460 u64 64) u176 176),(R (R Z4073 u32 32) u50 50),(R Z1018 u116 116)⟩,⟨(R Z1388 u89 89),(R u57 Z3111 57),(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩,⟨⟨(R u7 Z306 7),(R u37 Z1873 37),(R Z3909 u32 32),(R u7 Z306 7)⟩,⟨(R (R Z700 u74 74) u80 80),Z2267,(R Z3998 u20 20),(R (R Z700 u74 74) u80 80)⟩,⟨(R Z1100 u150 150),(R (R Z2643 u113 113) u116 116),(R Z4104 u36 36),(R Z1100 u150 150)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z3236 u64 64) u191 191),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1932 101),Z3938,(R u71 Z366 71)⟩,⟨(R u1 Z814 1),Z2346,(R Z4035 u32 32),(R u1 Z814 1)⟩,⟨(R u71 Z1163 71),(R u56 Z2768 56),Z4131,(R u71 Z1163 71)⟩,⟨Z1580,Z3324,Z1580,Z1580⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z1641,Z3632,(R Z87 u74 74)⟩,⟨Z522,(R u57 Z2067 57),Z3963,Z522⟩,⟨(R (R Z940 u20 20) u51 51),Z2412,(R Z4059 u50 50),(R (R Z940 u20 20) u51 51)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u57 Z2928 57),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨Z187,Z1754,Z3895,Z187⟩,⟨Z618,(R Z2221 u123 123),(R Z3983 u20 20),Z618⟩,⟨(R Z1022 u116 116),Z2473,(R Z4080 u36 36),(R Z1022 u116 116)⟩,⟨(R Z1392 u123 123),(R u57 Z3118 57),(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1889 101),(R Z3921 u106 106),(R u71 Z320 71)⟩,⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R u101 Z2304 101),Z4003,(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨Z1112,(R u37 Z2706 37),(R Z4112 u36 36),Z1112⟩,⟨(R u26 Z1505 26),(R (R Z3260 u123 123) u125 125),(R u26 Z1505 26),(R u26 Z1505 26)⟩⟩,⟨⟨(R u1 Z398 1),(R u101 Z1938 101),Z3943,(R u1 Z398 1)⟩,⟨(R u65 Z849 65),Z2359,Z4040,(R u65 Z849 65)⟩,⟨(R u71 Z1172 71),Z2798,(R (R Z4135 u51 51) u106 106),(R u71 Z1172 71)⟩,⟨Z1584,Z3372,Z1584,Z1584⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1590,Z3425,(R u65 Z23 65)⟩,⟨(R u26 (R u10 Z450 10) 26),(R u37 (R u7 Z1971 7) 37),Z3949,(R u26 (R u10 Z450 10) 26)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z2378 u106 106),(R Z4045 u51 51),(R (R Z887 u20 20) u50 50)⟩,⟨Z1209,(R u56 Z2815 56),Z4145,Z1209⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1657 u80 80),Z3663,(R u71 (R u65 Z125 65) 71)⟩,⟨Z535,(R u10 Z2124 10),(R Z3968 u36 36),Z535⟩,⟨Z952,Z2421,(R Z4066 u32 32),Z952⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u60 (R u57 Z3002 57) 60),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z287,Z1813,(R Z3900 u20 20),Z287⟩,⟨Z637,Z2230,(R Z3989 u20 20),Z637⟩,⟨Z1058,(R Z2486 u80 80),Z4089,Z1058⟩,⟨Z1437,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1437,Z1437⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1896 101),Z3926,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z745 71),Z2332,Z4009,(R u71 Z745 71)⟩,⟨Z1125,(R u101 Z2729 101),Z4118,Z1125⟩,⟨Z1553,Z3306,Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1595,Z3472,(R u65 Z32 65)⟩,⟨(R u26 (R u10 Z459 10) 26),(R u101 (R u71 Z1997 71) 101),Z3953,(R u26 (R u10 Z459 10) 26)⟩,⟨Z902,Z2383,Z4051,Z902⟩,⟨Z1220,(R Z2856 u120 120),(R (R Z4153 u50 50) u51 51),Z1220⟩⟩,⟨⟨Z178,(R u37 (R u1 Z1677 1) 37),Z3746,Z178⟩,⟨(R (R Z571 u28 28) u140 140),(R Z2193 u171 171),Z3973,(R (R Z571 u28 28) u140 140)⟩,⟨Z1002,Z2444,(R (R Z4070 u32 32) u106 106),Z1002⟩,⟨(R (R Z1364 u28 28) u155 155),(R u57 Z3015 57),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩⟩,⟨⟨Z293,(R Z1868 u116 116),Z3906,Z293⟩,⟨Z652,Z2254,(R (R Z3993 u20 20) u50 50),Z652⟩,⟨Z1076,(R (R Z2590 u113 113) u116 116),Z4100,Z1076⟩,⟨(R Z1472 u157 157),(R (R Z3233 u64 64) u191 191),(R Z1472 u157 157),(R Z1472 u157 157)⟩⟩,⟨⟨(R u7 Z342 7),(R u37 Z1907 37),Z3935,(R u7 Z342 7)⟩,⟨Z776,Z2341,Z4015,Z776⟩,⟨(R u7 Z1141 7),(R u56 Z2755 56),Z4128,(R u7 Z1141 7)⟩,⟨Z1569,Z3317,Z1569,Z1569⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1605,Z3525,(R u10 (R u1 Z43 1) 10)⟩,⟨Z512,Z2048,Z3959,Z512⟩,⟨(R Z914 u90 90),Z2392,(R Z4056 u106 106),(R Z914 u90 90)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u57 Z2922 57),(R Z4161 u51 51),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨Z184,Z1712,Z3854,Z184⟩,⟨(R Z597 u80 80),(R (R Z2217 u105 105) u123 123),Z3979,(R Z597 u80 80)⟩,⟨(R Z1019 u116 116),(R (R Z2461 u64 64) u176 176),(R (R Z4074 u32 32) u51 51),(R Z1019 u116 116)⟩,⟨(R (R Z1389 u89 89) u123 123),(R u57 Z3112 57),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨(R u7 Z315 7),(R u37 Z1879 37),(R Z3910 u32 32),(R u7 Z315 7)⟩,⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R (R Z2275 u106 106) u124 124),Z4000,(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨Z1103,(R (R (R Z2644 u113 113) u116 116) u123 123),(R (R Z4105 u36 36) u106 106),Z1103⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z3246,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R Z386 u80 80),(R u101 Z1933 101),Z3939,(R Z386 u80 80)⟩,⟨(R u1 Z817 1),Z2348,Z4036,(R u1 Z817 1)⟩,⟨(R u71 Z1167 71),Z2773,(R Z4132 u106 106),(R u71 Z1167 71)⟩,⟨Z1581,Z3325,Z1581,Z1581⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1653 u80 80) u94 94),Z3641,(R u7 (R u1 Z99 1) 7)⟩,⟨Z523,(R u57 Z2070 57),Z3964,Z523⟩,⟨Z945,Z2414,(R Z4060 u51 51),Z945⟩,⟨(R u57 Z1248 57),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z189,(R Z1760 u106 106),Z3896,Z189⟩,⟨(R Z621 u5 5),(R (R Z2222 u105 105) u123 123),(R (R Z3984 u20 20) u32 32),(R Z621 u5 5)⟩,⟨Z1028,Z2475,Z4082,Z1028⟩,⟨(R (R Z1393 u89 89) u123 123),Z3158,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1890 101),(R Z3922 u106 106),(R u71 Z321 71)⟩,⟨(R u7 Z713 7),(R u101 Z2311 101),Z4004,(R u7 Z713 7)⟩,⟨Z1118,(R u37 Z2710 37),(R Z4114 u106 106),Z1118⟩,⟨(R u26 Z1507 26),(R Z3262 u123 123),(R u26 Z1507 26),(R u26 Z1507 26)⟩⟩,⟨⟨(R u65 Z424 65),(R u101 Z1939 101),Z3944,(R u65 Z424 65)⟩,⟨(R (R Z859 u89 89) u113 113),Z2369,(R Z4041 u106 106),(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1174 71),Z2799,(R Z4138 u106 106),(R u71 Z1174 71)⟩,⟨Z1585,Z3382,Z1585,Z1585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1591,Z3445,(R u65 Z25 65)⟩,⟨(R u26 (R u10 Z452 10) 26),(R u37 (R u7 Z1973 7) 37),Z3950,(R u26 (R u10 Z452 10) 26)⟩,⟨Z891,(R Z2380 u106 106),Z4048,Z891⟩,⟨Z1210,Z2843,Z4146,Z1210⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1658 u80 80) u94 94),Z3665,(R u71 (R u65 Z126 65) 71)⟩,⟨Z538,(R (R Z2138 u58 58) u170 170),Z3969,Z538⟩,⟨Z961,Z2427,(R (R Z4067 u32 32) u36 36),Z961⟩,⟨Z1341,(R u60 (R u57 Z3003 57) 60),Z1341,Z1341⟩⟩,⟨⟨Z289,Z1848,Z3901,Z289⟩,⟨Z644,(R u60 Z2233 60),(R (R Z3990 u20 20) u106 106),Z644⟩,⟨Z1064,(R Z2487 u80 80),(R Z4091 u50 50),Z1064⟩,⟨(R (R Z1444 u90 90) u124 124),Z3211,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩⟩,⟨⟨Z334,(R u101 Z1898 101),(R Z3927 u50 50),Z334⟩,⟨(R u71 Z748 71),Z2335,Z4010,(R u71 Z748 71)⟩,⟨(R Z1126 u94 94),(R u101 Z2736 101),Z4119,(R Z1126 u94 94)⟩,⟨Z1565,(R (R Z3311 u120 120) u124 124),Z1565,Z1565⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1597,Z3488,(R u65 Z33 65)⟩,⟨(R u26 (R u10 Z460 10) 26),(R u101 (R u71 Z1999 71) 101),(R Z3954 u50 50),(R u26 (R u10 Z460 10) 26)⟩,⟨Z903,Z2385,Z4052,Z903⟩,⟨Z1222,(R u56 (R u52 Z2860 52) 56),(R Z4156 u50 50),Z1222⟩⟩,⟨⟨Z179,(R u37 (R u1 Z1678 1) 37),Z3756,Z179⟩,⟨(R (R Z593 u74 74) u80 80),(R Z2194 u171 171),(R Z3974 u50 50),(R (R Z593 u74 74) u80 80)⟩,⟨Z1008,(R (R Z2456 u64 64) u176 176),(R Z4071 u32 32),Z1008⟩,⟨(R (R Z1365 u28 28) u155 155),(R u57 Z3106 57),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1869 u116 116),Z3907,(R Z296 u69 69)⟩,⟨Z687,Z2256,(R (R Z3994 u20 20) u51 51),Z687⟩,⟨Z1083,(R (R (R Z2641 u113 113) u116 116) u123 123),Z4101,Z1083⟩,⟨Z1487,(R (R Z3234 u64 64) u191 191),Z1487,Z1487⟩⟩,⟨⟨(R u7 Z343 7),(R u37 Z1913 37),Z3936,(R u7 Z343 7)⟩,⟨(R Z779 u32 32),Z2343,Z4016,(R Z779 u32 32)⟩,⟨(R u7 Z1145 7),Z2762,Z4129,(R u7 Z1145 7)⟩,⟨Z1571,Z3321,Z1571,Z1571⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1637,Z3545,(R u65 Z64 65)⟩,⟨Z515,Z2055,(R Z3960 u20 20),Z515⟩,⟨Z917,Z2409,Z4057,Z917⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u57 Z2924 57),Z4167,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨Z185,(R (R Z1735 u36 36) u50 50),Z3866,Z185⟩,⟨(R (R Z598 u74 74) u80 80),(R (R Z2219 u105 105) u123 123),(R Z3980 u20 20),(R (R Z598 u74 74) u80 80)⟩,⟨(R Z1020 u116 116),Z2463,(R Z4077 u32 32),(R Z1020 u116 116)⟩,⟨(R (R Z1390 u89 89) u123 123),(R u57 Z3116 57),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨(R u7 Z316 7),(R u37 Z1880 37),(R Z3916 u36 36),(R u7 Z316 7)⟩,⟨(R (R Z702 u80 80) u94 94),(R u37 Z2285 37),Z4001,(R (R Z702 u80 80) u94 94)⟩,⟨Z1105,(R (R Z2646 u113 113) u123 123),(R (R Z4108 u36 36) u50 50),Z1105⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z3258 u123 123) u125 125),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R u101 Z1935 101),(R Z3940 u20 20),(R u10 (R u1 Z389 1) 10)⟩,⟨(R u1 Z821 1),Z2349,Z4037,(R u1 Z821 1)⟩,⟨(R u71 Z1169 71),Z2786,(R Z4133 u106 106),(R u71 Z1169 71)⟩,⟨Z1582,Z3327,Z1582,Z1582⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1654 u94 94),Z3644,(R u7 (R u1 Z100 1) 7)⟩,⟨Z525,(R u57 Z2074 57),(R Z3965 u32 32),Z525⟩,⟨Z947,Z2415,Z4063,Z947⟩,⟨(R u57 Z1251 57),(R u122 (R u121 Z2977 121) 122),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R Z269 u5 5),Z1765,Z3897,(R Z269 u5 5)⟩,⟨Z628,Z2224,(R Z3985 u20 20),Z628⟩,⟨(R Z1046 u5 5),(R Z2483 u80 80),(R Z4085 u106 106),(R Z1046 u5 5)⟩,⟨Z1425,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1425,Z1425⟩⟩,⟨⟨(R u71 Z327 71),(R u101 Z1891 101),Z3923,(R u71 Z327 71)⟩,⟨(R u7 Z716 7),(R (R Z2325 u105 105) u125 125),(R Z4005 u36 36),(R u7 Z716 7)⟩,⟨Z1121,(R u37 Z2712 37),(R Z4115 u106 106),Z1121⟩,⟨Z1509,(R (R Z3263 u123 123) u125 125),Z1509,Z1509⟩⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R u101 Z1940 101),(R Z3945 u32 32),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,⟨Z864,Z2370,Z4042,Z864⟩,⟨(R u71 Z1175 71),(R Z2803 u120 120),(R Z4139 u106 106),(R u71 Z1175 71)⟩,⟨Z1586,Z3384,Z1586,Z1586⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2369359 ok2369359)
