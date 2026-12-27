import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2477524 : Store4 := (node (node (node (node (node (lf 2113554) (lf 1744981) (lf 17046929534) (lf 2113554)) (node (lf 118207768879251) (lf 53332488618016) (lf 15436734566) (lf 118207768879251)) (node (lf 101716705222823) (lf 2023651) (lf 101716705222823) (lf 101716705222823)) (node (lf 1613893) (lf 3178785) (lf 1613893) (lf 1613893))) (node (node (lf 1237127) (lf 123709622509769) (lf 13423296584) (lf 1237127)) (node (lf 120409073885339) (lf 1892455) (lf 126458870415456) (lf 120409073885339)) (node (lf 7449468967) (lf 17114833147) (lf 7449468967) (lf 7449468967)) (node (lf 7896134315035445444742) (lf 3277149) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 1187975) (lf 1567305453124927564) (lf 1867968) (lf 1187975)) (node (lf 14966595743) (lf 128108608659657) (lf 14966595743) (lf 14966595743)) (node (lf 507926) (lf 69827176546398) (lf 507926) (lf 507926)) (node (lf 6241755205) (lf 1695879) (lf 6241755205) (lf 6241755205))) (node (node (lf 12013723795) (lf 69825498701911) (lf 116561655005256) (lf 12013723795)) (node (lf 123705863938201) (lf 7449960551) (lf 123705863938201) (lf 123705863938201)) (node (lf 140200686117023) (lf 141304291885280) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510223437) (lf 15302066200) (lf 6510223437) (lf 6510223437)))) (node (node (node (lf 1597573) (lf 990910679573217476) (lf 13423149128) (lf 1597573)) (node (lf 1253401) (lf 7181492323) (lf 117661971955796) (lf 1253401)) (node (lf 128105521225897) (lf 2056403) (lf 128105521225897) (lf 128105521225897)) (node (lf 125907840344261) (lf 3326247) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 40133852274697) (lf 123709622395033) (lf 15033909344) (lf 40133852274697)) (node (lf 981871590655615122) (lf 495453140528185382) (lf 2064612) (lf 981871590655615122)) (node (lf 12819226795) (lf 17114816747) (lf 12819226795) (lf 12819226795)) (node (lf 468418346611146760) (lf 3285391) (lf 468418346611146760) (lf 468418346611146760))) (node (node (lf 1695903) (lf 139103053766869) (lf 13423370312) (lf 1695903)) (node (lf 14966579351) (lf 1925227) (lf 14966579351) (lf 14966579351)) (node (lf 1126004372998078634) (lf 141304358953183) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906480325) (lf 1867911) (lf 15906480325) (lf 15906480325))) (node (node (lf 10537345157) (lf 140202833862875) (lf 126457259802696) (lf 10537345157)) (node (lf 123708011454609) (lf 8523735087) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691389105) (lf 3252619) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510223377) (lf 1376412) (lf 6510223377) (lf 6510223377)))) (node (node (node (lf 1597587) (lf 47834259308566) (lf 14362673238) (lf 1597587)) (node (lf 2147688456) (lf 15772475619) (lf 16913170516) (lf 2147688456)) (node (lf 1044931881915957384) (lf 1728691) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 125908377182341) (lf 3195205) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 92919001391241) (lf 1008925627771322520) (lf 17047175294) (lf 92919001391241)) (node (lf 2214846487) (lf 8781695141208057757862) (lf 17047715966) (lf 2214846487)) (node (lf 16040583343) (lf 16846119099) (lf 16040583343) (lf 16040583343)) (node (lf 1695949) (lf 10201653272) (lf 1695949) (lf 1695949))) (node (node (lf 2214731785) (lf 139103322218701) (lf 14362894422) (lf 2214731785)) (node (lf 53328528793625) (lf 15906726059) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564735) (lf 9445881521099733975230) (lf 1564735) (lf 1564735)) (node (lf 647239) (lf 10470227992) (lf 647239) (lf 647239))) (node (node (lf 116558434287748) (lf 140202699579551) (lf 14228774996) (lf 116558434287748)) (node (lf 1017911383730471075) (lf 901224) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1153027620231119024) (lf 3178761) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 5704933395) (lf 13423050824) (lf 5704933395) (lf 5704933395)))) (node (node (node (lf 13221568645) (lf 9076770979996205891734) (lf 2064552) (lf 13221568645)) (node (lf 155037179559963) (lf 1062977070778040516) (lf 126458199326806) (lf 155037179559963)) (node (lf 102816082649251) (lf 16577781975) (lf 102816082649251) (lf 102816082649251)) (node (lf 56630687899719) (lf 3195211) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 253969) (lf 9224371956933029675162) (lf 1695936) (lf 253969)) (node (lf 4228112407) (lf 1908841) (lf 4228112407) (lf 4228112407)) (node (lf 12550824083) (lf 140754468946140) (lf 12550824083) (lf 12550824083)) (node (lf 1794243) (lf 1572999) (lf 1794243) (lf 1794243))) (node (node (lf 1812127763) (lf 139103053652125) (lf 2064579) (lf 1812127763)) (node (lf 88521357631641) (lf 139104127590605) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691405487) (lf 141304359002337) (lf 106115691405487) (lf 106115691405487)) (node (lf 1695943) (lf 109961363914776) (lf 1695943) (lf 1695943))) (node (node (lf 2080579607) (lf 53332690051105) (lf 15034081376) (lf 2080579607)) (node (lf 96218610196643) (lf 1007715) (lf 96218610196643) (lf 96218610196643)) (node (lf 1614019) (lf 3260687) (lf 1614019) (lf 1614019)) (node (lf 14698586323) (lf 15033663584) (lf 14698586323) (lf 14698586323))))) (node (node (node (node (lf 1106053) (lf 6174711890) (lf 1523880) (lf 1106053)) (node (lf 118208171548823) (lf 141302345490649) (lf 2064463) (lf 118208171548823)) (node (lf 128104984289447) (lf 2023635) (lf 128104984289447) (lf 128104984289447)) (node (lf 46734412161093) (lf 3211559) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 1368199) (lf 119311441666201) (lf 1695930) (lf 1368199)) (node (lf 102815008776339) (lf 61029808136231) (lf 16913268832) (lf 102815008776339)) (node (lf 7449600047) (lf 16980599019) (lf 7449600047) (lf 7449600047)) (node (lf 1646665) (lf 3277151) (lf 1646665) (lf 1646665))) (node (node (lf 1302663) (lf 123709890978005) (lf 15436611686) (lf 1302663)) (node (lf 10671579287) (lf 128108608659625) (lf 10671579287) (lf 10671579287)) (node (lf 311318) (lf 69827176546366) (lf 311318) (lf 311318)) (node (lf 14832771277) (lf 14228185172) (lf 14832771277) (lf 14832771277))) (node (node (lf 10537345171) (lf 53332690001951) (lf 117661166649416) (lf 10537345171)) (node (lf 123708011454621) (lf 8523735147) (lf 123708011454621) (lf 123708011454621)) (node (lf 140200551866527) (lf 141304291655872) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510223433) (lf 126454038577176) (lf 6510223433) (lf 6510223433)))) (node (node (node (lf 1204359) (lf 1761367) (lf 1376335) (lf 1204359)) (node (lf 2147688470) (lf 15504023779) (lf 123159530176596) (lf 2147688470)) (node (lf 128104984289417) (lf 2056371) (lf 128104984289417) (lf 128104984289417)) (node (lf 125908377215173) (lf 3277119) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 145137145610249) (lf 1008925627905638600) (lf 1867962) (lf 145137145610249)) (node (lf 981886983952621714) (lf 128108608413863) (lf 17047519358) (lf 981886983952621714)) (node (lf 16040452267) (lf 17114816731) (lf 16040452267) (lf 16040452267)) (node (lf 8560226109437932765320) (lf 3252619) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 1695919) (lf 121510733455517) (lf 1597519) (lf 1695919)) (node (lf 14966841503) (lf 67077592146018) (lf 14966841503) (lf 14966841503)) (node (lf 1126004372998078618) (lf 141304358887615) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906611405) (lf 15436144742) (lf 15906611405) (lf 15906611405))) (node (node (lf 14295474329) (lf 123710025195679) (lf 16913072200) (lf 14295474329)) (node (lf 11476983971) (lf 140203773452463) (lf 11476983971) (lf 11476983971)) (node (lf 141300197695665) (lf 3285391) (lf 141300197695665) (lf 141300197695665)) (node (lf 1728595) (lf 1523868) (lf 1728595) (lf 1728595)))) (node (node (node (lf 1597603) (lf 51682885550102) (lf 15033761888) (lf 1597603)) (node (lf 12416393353) (lf 15504007331) (lf 139652204838996) (lf 12416393353)) (node (lf 1044936279962468488) (lf 1126035161941164210) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7822338331541218279556) (lf 3211591) (lf 7822338331541218279556) (lf 7822338331541218279556))) (node (node (lf 110512261177481) (lf 1794139) (lf 1597632) (lf 110512261177481)) (node (lf 4228128799) (lf 9076843046387410583718) (lf 4228128799) (lf 4228128799)) (node (lf 106114751783081) (lf 141304224653533) (lf 106114751783081) (lf 106114751783081)) (node (lf 1794253) (lf 1278087) (lf 1794253) (lf 1794253))) (node (node (lf 5435957257) (lf 139103322218653) (lf 15033983072) (lf 5435957257)) (node (lf 53328528744465) (lf 16040943787) (lf 53328528744465) (lf 53328528744465)) (node (lf 8523341871) (lf 9445881521099197104318) (lf 8523341871) (lf 8523341871)) (node (lf 778319) (lf 11275534360) (lf 778319) (lf 778319))) (node (node (lf 1237015) (lf 9371954918371161129118) (lf 14362001487) (lf 1237015)) (node (lf 1368103) (lf 901200) (lf 1368103) (lf 1368103)) (node (lf 1153027620231119008) (lf 3162383) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6107619411) (lf 1695900) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 1155205) (lf 9076798002144061472918) (lf 17047027838) (lf 1155205)) (node (lf 102815008792731) (lf 129757943210210) (lf 16913186902) (lf 102815008792731)) (node (lf 129205167055019) (lf 139654554501334) (lf 129205167055019) (lf 129205167055019)) (node (lf 1468229558850879559) (lf 3244363) (lf 1468229558850879559) (lf 1468229558850879559))) (node (node (lf 385041) (lf 1810525) (lf 14228652116) (lf 385041)) (node (lf 6375596055) (lf 860263) (lf 6375596055) (lf 6375596055)) (node (lf 102266595197074) (lf 139105000063196) (lf 102266595197074) (lf 102266595197074)) (node (lf 1925339) (lf 1597575) (lf 1925339) (lf 1925339))) (node (node (lf 45081721749523) (lf 1826911) (lf 17047249022) (lf 45081721749523)) (node (lf 106113677910169) (lf 130307833233612) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691405471) (lf 141304359002305) (lf 106115691405471) (lf 106115691405471)) (node (lf 1827023) (lf 13892780056) (lf 1827023) (lf 1827023))) (node (node (lf 5838675991) (lf 53332622934096) (lf 1867855) (lf 5838675991)) (node (lf 127004935774371) (lf 1007699) (lf 127004935774371) (lf 127004935774371)) (node (lf 1630403) (lf 3293455) (lf 1630403) (lf 1630403)) (node (lf 14698602707) (lf 1867932) (lf 14698602707) (lf 14698602707))))) (node (node (node (node (lf 1204357) (lf 5704925252) (lf 1573032) (lf 1204357)) (node (lf 711652314142883974) (lf 9445746397716005126304) (lf 2064591) (lf 711652314142883974)) (node (lf 101716168335497) (lf 2023603) (lf 101716168335497) (lf 101716168335497)) (node (lf 178125984563269) (lf 3227943) (lf 178125984563269) (lf 178125984563269))) (node (node (lf 1630343) (lf 123709622493385) (lf 14228602964) (lf 1630343)) (node (lf 120409073901723) (lf 495453140528414790) (lf 139653010145376) (lf 120409073901723)) (node (lf 11879702695) (lf 16980599003) (lf 11879702695) (lf 11879702695)) (node (lf 468418346611163204) (lf 3293535) (lf 468418346611163204) (lf 468418346611163204))) (node (node (lf 1433735) (lf 139103322218715) (lf 2064576) (lf 1433735)) (node (lf 12819095707) (lf 128108608430249) (lf 12819095707) (lf 12819095707)) (node (lf 106115288604825) (lf 69827176415294) (lf 106115288604825) (lf 106115288604825)) (node (lf 15906513101) (lf 14362402902) (lf 15906513101) (lf 15906513101))) (node (node (lf 14295441555) (lf 69825498701855) (lf 123158724870216) (lf 14295441555)) (node (lf 106113677861009) (lf 8523735143) (lf 106113677861009) (lf 106113677861009)) (node (lf 1144019871287591070) (lf 3195139) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 53331750363153) (lf 16912678936) (lf 53331750363153) (lf 53331750363153)))) (node (node (node (lf 1335431) (lf 51682885648454) (lf 1695912) (lf 1335431)) (node (lf 1677901832) (lf 15772459235) (lf 15302557780) (lf 1677901832)) (node (lf 828759099802173576) (lf 1859795) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 125907571875973) (lf 3350935) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 92919001325701) (lf 1008925627905638552) (lf 15436562534) (lf 92919001325701)) (node (lf 990879889489084556) (lf 9076870068535266394310) (lf 16913317990) (lf 990879889489084556)) (node (lf 12819226791) (lf 17114816699) (lf 12819226791) (lf 12819226791)) (node (lf 8560262138234951729288) (lf 3187075) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 927837191354318982) (lf 139103053766813) (lf 1695939) (lf 927837191354318982)) (node (lf 8191210140627843104918) (lf 16040960235) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1126004372998013082) (lf 9445881521099734106334) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906480269) (lf 2064519) (lf 15906480269) (lf 15906480269))) (node (node (lf 14295441541) (lf 140202699612375) (lf 139651399532616) (lf 14295441541)) (node (lf 12013854883) (lf 1144045712696787118) (lf 12013854883) (lf 12013854883)) (node (lf 141300197695649) (lf 3326211) (lf 141300197695649) (lf 141300197695649)) (node (lf 5839167571) (lf 1573020) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 873787397950718084) (lf 9076798002144061571270) (lf 1867944) (lf 873787397950718084)) (node (lf 14564139161) (lf 130307497681093) (lf 123159664394326) (lf 14564139161)) (node (lf 8560118009301034123400) (lf 17114783975) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8412634141899923931268) (lf 3227975) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 110512261243017) (lf 6376104027) (lf 13423345736) (lf 110512261243017)) (node (lf 6375612447) (lf 9076870068535266164902) (lf 6375612447) (lf 6375612447)) (node (lf 106114751733905) (lf 1153060609606910172) (lf 106114751733905) (lf 106114751733905)) (node (lf 1794255) (lf 1376391) (lf 1794255) (lf 1794255))) (node (node (lf 5436088337) (lf 139103053717709) (lf 1867971) (lf 5436088337)) (node (lf 1297054836638023696) (lf 9224444023324234498218) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 8523341855) (lf 9445881518900173848766) (lf 8523341855) (lf 8523341855)) (node (lf 909391) (lf 12886147096) (lf 909391) (lf 909391))) (node (node (lf 17044108140563) (lf 9371954918370892693662) (lf 14362992726) (lf 17044108140563)) (node (lf 6912598055) (lf 7382827088) (lf 6912598055) (lf 6912598055)) (node (lf 1153027620231053472) (lf 3211535) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 5839151123) (lf 14228357204) (lf 5839151123) (lf 5839151123)))) (node (node (node (lf 1613957) (lf 9076798001593970114710) (lf 1573050) (lf 1613957)) (node (lf 120407194837147) (lf 127558718603460) (lf 139652339056726) (lf 120407194837147)) (node (lf 128654538793122) (lf 8523833451) (lf 128654538793122) (lf 128654538793122)) (node (lf 1468229559387799623) (lf 3260747) (lf 1468229559387799623) (lf 1468229559387799623))) (node (node (lf 385055) (lf 53332555817045) (lf 14362869846) (lf 385055)) (node (lf 6375858207) (lf 7047274569) (lf 6375858207) (lf 6375858207)) (node (lf 4228177943) (lf 140754468831452) (lf 4228177943) (lf 4228177943)) (node (lf 1053962173398220994) (lf 13422878792) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 1237139) (lf 53332690034775) (lf 13422420040) (lf 1237139)) (node (lf 88521223381137) (lf 138554371817676) (lf 88521223381137) (lf 88521223381137)) (node (lf 140200686117051) (lf 141304358772929) (lf 140200686117051) (lf 140200686117051)) (node (lf 1958095) (lf 116558433779736) (lf 1958095) (lf 1958095))) (node (node (lf 5838659603) (lf 53332622934048) (lf 1867983) (lf 5838659603)) (node (lf 127005338443943) (lf 811091) (lf 127005338443943) (lf 127005338443943)) (node (lf 1728707) (lf 3326223) (lf 1728707) (lf 1728707)) (node (lf 14430134419) (lf 15436316774) (lf 14430134419) (lf 14430134419))))) (node (node (node (node (lf 1335429) (lf 6174711876) (lf 1597608) (lf 1335429)) (node (lf 963857191810515078) (lf 1859683) (lf 17047347326) (lf 963857191810515078)) (node (lf 128105521160359) (lf 2056419) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111747322053) (lf 3309863) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 1122313) (lf 119311307448473) (lf 14362820694) (lf 1122313)) (node (lf 120409073868947) (lf 495453140528414758) (lf 15436906598) (lf 120409073868947)) (node (lf 11745452199) (lf 16980598971) (lf 11745452199) (lf 11745452199)) (node (lf 468418346611163144) (lf 3318163) (lf 468418346611163144) (lf 468418346611163144))) (node (node (lf 1433759) (lf 123709890977949) (lf 17047224446) (lf 1433759)) (node (lf 14966579355) (lf 128108474212521) (lf 14966579355) (lf 14966579355)) (node (lf 855786745484361882) (lf 69826371108926) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832738501) (lf 15033491552) (lf 14832738501) (lf 14832738501))) (node (node (lf 14295474323) (lf 105784551419033653416149022) (lf 15302459464) (lf 14295474323)) (node (lf 123708011454617) (lf 7449927727) (lf 123708011454617) (lf 123708011454617)) (node (lf 1144019321196232862) (lf 3227907) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 5436416017) (lf 139648178307096) (lf 5436416017) (lf 5436416017)))) (node (node (node (lf 1335443) (lf 51682885648406) (lf 14228455508) (lf 1335443)) (node (lf 17593863946248) (lf 15369789603) (lf 126458065109076) (lf 17593863946248)) (node (lf 1044936280432255142) (lf 1859763) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 125908377247941) (lf 3178821) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 110512261111941) (lf 1008925627905540248) (lf 2064570) (lf 110512261111941)) (node (lf 2214846491) (lf 9076870068535266394278) (lf 139653412798566) (lf 2214846491)) (node (lf 16040452263) (lf 16846250171) (lf 16040452263) (lf 16040452263)) (node (lf 1486246157188972620) (lf 3219847) (lf 1486246157188972620) (lf 1486246157188972620))) (node (node (lf 1187857) (lf 139103322218709) (lf 14228676692) (lf 1187857)) (node (lf 1318945) (lf 15906726115) (lf 1318945) (lf 1318945)) (node (lf 1126002723126591642) (lf 9445881521099734106302) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 663631) (lf 17046757502) (lf 663631) (lf 663631))) (node (node (lf 14295474309) (lf 122610245099679) (lf 14227767375) (lf 14295474309)) (node (lf 15235113123) (lf 7382827088) (lf 15235113123) (lf 15235113123)) (node (lf 869299194036617376) (lf 3350935) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6107603027) (lf 1597596) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 1122437) (lf 8191327264458147414166) (lf 15436415078) (lf 1122437)) (node (lf 7969822190145161576584) (lf 130307766132933) (lf 15302574166) (lf 7969822190145161576584)) (node (lf 1044936280432255112) (lf 17114783959) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1630279) (lf 3342663) (lf 1630279) (lf 1630279))) (node (node (lf 112159850864772) (lf 14967070875) (lf 1572943) (lf 112159850864772)) (node (lf 2080595991) (lf 9076870067985174806694) (lf 2080595991) (lf 2080595991)) (node (lf 12550824099) (lf 140754468946156) (lf 12550824099) (lf 12550824099)) (node (lf 1925327) (lf 1523847) (lf 1925327) (lf 1925327))) (node (node (lf 11879456909) (lf 139103053717661) (lf 15436636262) (lf 11879456909)) (node (lf 1297089471455674384) (lf 139104127639781) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1432213954964602910) (lf 9408965512754617893054) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1712335) (lf 13087473688) (lf 1712335) (lf 1712335))) (node (node (lf 1677910035) (lf 1843297) (lf 15033172047) (lf 1677910035)) (node (lf 161635054764071) (lf 852048) (lf 161635054764071) (lf 161635054764071)) (node (lf 1153027619828400288) (lf 3244303) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14430150867) (lf 14362574934) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 1122439) (lf 119311441764553) (lf 1597626) (lf 1122439)) (node (lf 102814874558611) (lf 129757741859012) (lf 15302656096) (lf 102814874558611)) (node (lf 4228243495) (lf 8523833435) (lf 4228243495) (lf 4228243495)) (node (lf 127008023060679) (lf 3342667) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 1216014783430770704) (lf 53332555767885) (lf 15033958496) (lf 1216014783430770704)) (node (lf 3468267126628559306774) (lf 860233) (lf 3468267126628559306774) (lf 3468267126628559306774)) (node (lf 507942) (lf 2089087) (lf 507942) (lf 507942)) (node (lf 6241787981) (lf 1105999) (lf 6241787981) (lf 6241787981))) (node (node (lf 10403111059) (lf 69825498701915) (lf 13893173320) (lf 10403111059)) (node (lf 106113677893785) (lf 1957999) (lf 106113677893785) (lf 106113677893785)) (node (lf 140200686117039) (lf 141304224555201) (lf 140200686117039) (lf 140200686117039)) (node (lf 1712209) (lf 123155503644696) (lf 1712209) (lf 1712209))) (node (node (lf 5838725143) (lf 53332622835744) (lf 15435874383) (lf 5838725143)) (node (lf 1035923583015338118) (lf 2056439) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1859779) (lf 3326235) (lf 1859779) (lf 1859779)) (node (lf 14698569875) (lf 2064540) (lf 14698569875) (lf 14698569875))))))
set_option maxRecDepth 524288 in
private def p2477524 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcc4295413b8026004400481bd027605fa29ac1e304f510962018425057610b2212c41d085e14d407e842b05160ae414d853b053a0b5c27b8181084a0fac29f835b04ea147c2aa453585720afc29a84210856109c14584f7053a10940c084d08a6b0afc29a455589a2109a029c05305ed154e029805104fd154617182f2832b01bc0ca454f85d20b8c264454d802e044a273c1e3057a139a10ac1830349064e147829d05360b640c940c983c609fa02ec219042a032402e80848a97146417c82a48a8f0c742a3454983da08322a3c31f099111260f484488a8b0bec29c4543826a05da29fc54306720cf4192853e8a87108c12682590a7e101c2a0c323066d14fe21182d705b2101a29ec28b056514ee15f8420824f049c075811c8a7309841a044cb85ee0bc40f481e1099514de232819f092914d621584fb084114ce03c808a8a63015417b452f839e074c13d452d85160b0414d407580ea022a0f8c1f1040914ae2428013001200441e14529873a0ce21b7c47106dd149e06885258172022a229c2f708a607a4063452384ce0902290c23d04f9133e267835b06be1292267c4cf088d0e860e781d505e905fe0be817f06250dae0f0823f04f5099e10181c1040909061b583a1048108d613381ef046a080a1c7c373018e0e3c1b281f1040608140e08184861702cc05a834481af0c2c06b450d85c60d02229c2f705e2078422943a5881a00240098011074913b6188821c89b7001c03844bb85ca0d0222dc1ef047a080a14cc1890531116619182d706750dbe004836e889710e422543c780120f1a22bc2ad056604bc13a4455847a08fc0d7445385c60dea228c19703490e461b683910335101e0048406819703140658238889f143410e405b83e201dc02d444d83e2080a225c013002200241e0444983c21322219c25b032e085a203c0130022107a1e3c01300220eb21b7c013078d06760e8836f0339043e14e829b0392064a049c1110126043a1b4c34b06d10fbe198823887af04e409b81b886030cc41eb814a856b0c1426d42b185620c0415a43d7814e06e21e3c011077500561e3801487870f3422443b187620f5a1e0c3b908650eee1e1844e87670f1420343af87960fba1d6c3b3075d0eae1e483ac874f0f3c1d543a5876a0e9a1c6c3bd074906f61e081bc86970efc1c6413182620d2a176c02305d905ee0ec817a87330f041cc419d83a206720cdc1d1033506f61dd81bc8027004c0de4009801206f2008c0110379005622980148893116400a43d787ae0052219c4330029101e228801487df115c00a43af87de00521d6c45500290eae22d8014874f101c00a43a5889200521ccc44d00290e362258014837306e400a417d82fa00520bcc179002905fe0bf801480030e340004389871a0e221bfc38d06fd00fe1d3803e872b0e9c1d2438587560e121c8c3ab07290dee1d7839886cb0ebc1b24377875e0e421b9c3ad06e500fe1bd803e86e70dcc01f436d86ee00fa000c36d00010d2e1a582cd04e900660048018873f0774276406582fe0192133c1d304cd064e0bc8192810f0084043408580420212176c127097503fe01180fe832b05e40ca427583ba0bb20d0c1db04e905ee0bd81a0825704ac1cf44eb83b613aa02fc02100bd147e18c819f055914760f6807b041d06b60cf81ac829b053401f451b80f6050a28ac2c30a290d961b280008a330b941a1451781e604fa1b0c27706c10ede03980f302850ea6284843c8717108c1db4381865e0b34168834f060a05221bcc28f053d0c2e185803e81ab00fc06a830b86e60eb41c0421b8632030a10bc2170606086a14cc2c10531055e0ab838b007d05361d48378828f053418581468a2b0a2c14e44d385760afc2344355826a134a1a9c35505fe0d4a289c10302dd14460f682108a1f078c17b402f805e044a1dbc3b700990e7e169811c84bb07cc12e820c84e7078c17a41e58432086c0fd8272835f0e7c0d741a783ca069a286c30d056d06b601a81ac8a1701e403b836886eb01ec0a040c786ea00fa055c0c70155140616c8500838707140e1833c8a1307b4101450782a205ca282c1e30501140e13c808a8a03062414c439d86420c9c218436b835e0dac1ce44ff831a0a7227ec28b05860a6a00cc4f502260a6c14e81c90032064a27dc28b0632067c16082b289f30b0c087438b86f20ea41c544f78516062c160829c89eb064414e44f385f6080a278c2e504c20d1a277c1e905ed13b616682ed026204ac0a444eb818e08dc13944e983da083a096c13302de04b408a44e785ca0bba262c35b09890e661cc81ae89cb0c9c196836089ab056426a44e384c20d12070c0df01c210fa270c28b0531137e0e481c7066913760cf83190431136e17f814a89b3062c14e44d7802a05e40bd81ac89ab056c02644d382660132032c28f00c9113e227801480cb019400a44d183da081220fc41f076e0052267c359087d133606380a889970b9c17084c9807e06bc1ba83af0731131e12b8338898b0c8419b44c383ee0862260c3270625030e14582c3055d017e061805f010912fe17282f0897b095c19d437d818a08e21b7c397007e0dbc1be44bb81d603fa25cc181040907fe0ff831286d3000401f8365075e0dd21b3c00106d20d9a1cdc001035e0d9c1d5839a896f01ec10844b583160822259c2bb094d) (ReplayFast.packedGroup 6 0x54422c82d9065606d2234c07b0932129c043846909a6143a23ac06b07f9079607f804d01360792238c14501c900b6016811688bf0344299443984a2091421c82fd03690a9603c82a5028110e61928323036908de18b834e80db0ae420b806900da110c11b8307064a14040da4237806a0f2c0a280df078e06d41268117006614ac024406d85720b5c0364177806a0b1408940ab846e02aa040c1fd01020862072c17702e2039407f42e184c2084a144c2e1051108760d981bb05b501f60f684e9041a01f410e4433841e083403f8310876301bc03383c0817702ec0a0432188d613dc25642d389be0b6427041bd83960cdc16681bd00220c82152c0b30a49082611b84cc81f30b4c09340f181f203c20dbc00b00060ec20c3c13f028203d428540ef81de08240c381b680b30164045428985120a92211c06700de0052206c20901de019c0bc406580ca1362190c009002605fa058c0b1028102de05b8140835b0b140d641b1864206c20d6c223035909fe145827e83cb0c9c0a5410d849e0792018c03102190fce18e831f05f60fca1cac39501ed069600880090349090612983b2837f06fc120440783da113a1cac395070d0f1e12c83c687e7148c27943db83260bba1e3c2d906750ece1938338811f154c0474281849a132a11fc23f03c20a02036c28d05350196036806487330b942a54255851a09521c8c2610a6903160a480c5029d0d5609b84c085f30b9417c40c5818a02a20ffc13903fd079612481e486a708ec103421d843a066a17cc2a705f212ea1a6c559041d097e12f852086530b941a3431b849a075a188c1d107210c36035806300d20eea17fc1f9034d0af6004801305790b2e07280db00990af600883b0856f00240088013075509fe161801884fb01cc219425585ae0a7a0f2c25503ad077615f846683b70d6c0e541d98012004400983b283af00440048013002906460c8818f036f06f4008801302f106d6008801300120eba0d8c35b098d0696009838c832b0084012821882eb122c12983f482cf12941298400827704e400a408783ee021a024c04906a9042e024813a80130124004401180920042009c0490025042602481e481ff012426a404d80920132077c01d041103ae145845908ad021e10f84b4810b09f40df827e80c3095c1248255078d0126024843880bf06640d2404b85c60b2a024c049090e12140ee81db0a9e108a024c05f009211d40a88141027e01cc07980ef01d50126242804900be0cfc025816700c20d7c289406180be0544206847909e2120409f80f3080e0b0c23e405f890a103402f8303010a121c03083db010e0d7c07f8475063601ec0a180f3080e0b0c162819481ff017c04280ff090d040615d82f0810f0214243808701ff0c64075c53d0901021e0438479010a121c23a826105fe121420681d903ba0ce411d827d019e05cc0ba810902020ac418d4087890a076c0eb855507e5021624281db03ba0d4a030c05f084610340a282ff060a12140da804b009206dc0eb81db0292052c093811d001e02a42aa80df0a9a05bc20382c50632042c043809700d608aa02fc04b036e06c421182bd00be01840d882bd036a01240428149026e04e41cc80a8810b012c0db808501d60472042c54d090901860a58147026e047202fc42303620af402480ff00be0214030814a81ff0ca42438485084606c415e80ff081a07640ee8311090215740778407056e0b1423a830d032a0d7c1a6419588be11d41ed81b108f208bc0f1826104f6147411d8471041206541f943118622108a289c1b1057a12141a6c3390476093c284847086230d34242421d80020e5a07fc423043a06dc09381b1057a10340a281d9036a012c02481dd028e05241878137027203fc05482ad01be144a10ec0f307b6108c10e851b08e9087620681d903b607742af831100be158410e82c5061a147a188c1d90092076c0d882bd02960c4409c80850439158624281d9036a01240eb81db00be085c10e81fd03ee02a42aa82308abf0764025804903b603fc176800f01da021410e83090292108a2aec40d03b2077414582c30559156e0a882b4889f06641064329836e06d40d8830103b60774194815d06ad03be0ec81db03ba113a075c1d903ba03bc07582b6873301a41cc455985f612ea2abc33f02c901de03b8142889f0c64227454d887212040ee81db0a9e15322aac35f01c6094c142454f82ba0d4e1ad8352869b10e4193834d0a9b121c29ec2bb097d0d361ad834c896f106c25f8416865f07b425b4203865e0cb413a41cb866e072c19c41eb83d6080a295c037013a02b2265c0a101590cae19880a10295069e05083ee805300a40d3400580160012194c32d06520cac180444980460094158440783b2077415843a18742132a0c9c1d50a9d00be0e78448800f001c0c94019805e0062002c33100090a6614582988603108c20342bd865e14aa053c4870012029a0d2c1e3057a0692094c1e30349029e243801300220e9a002c0a70272003c00281bb060204a40a7405580aa0bca019c135006500be163802e89730b0c29e42fd85ae0cda143c28705fa12e414e417b804a05ea092c007002e153400e8117053a049414580fe8a7f0a4c07d82ae8a7708ec19c412982520472168c2d102390d360ee81db069900ce0198116878f0fcc1e3452b864e)) (q (ReplayFast.packedGroup 6 0x52076c22500290386076845d01c211ec07881eb08dd03c621b80e101da117423d80ff020611640788325001a023c0e981d10a9211cc059816d06720d6c116410381c203b422e847b01fe040c07882d70411040e11d82450a5e005207fc2d9043103c6009801100120d2a02ac1f700a901c61848323064a01c2077c0b302da0092076c1d5039e0afc17740e183aa073c15d82ee818303ec00d4081858e13fa02ec16d01010056251801500ba0924192833b087e07e41248325037606cc16d80c106720fe421484cf06b60bfc211828f026e0d54178832b05ca056c05981a081830ae415d82bf001a1364232405d802a128c06081d7093e063c02e842307f10306191849f05ae12f41fc4071821a03ba02ec2d906f10156059816d00b9006607f814a802b005424584a300320c9c21440198a76081c0c0849f04aa0fe41e3831b06710056209801507be122c25184cf0032009c046809100f201ec06080f102a604f402a82bb01da01c202ac0c108ee03841a08235074601540a640e185be1254059849f01c20254006822b004503c628c8343068a04fc17483950469030623b83f280e30b941538287093d0066209801507be128c267801901e604fc0a1815100e601ec2148495064e030415d82e500e20be4154814904b6065c18284ec818300541ef848b01e6050c03d849500e604fc0a884a3087e0d6c26780c101c21254059835b08ca08ac24f80eb84120ccc07540e188ee0afc24f827f03020bc4102820705ee0b8c0f781be818302cc0838103011e06540b78231042e03040844019882610fc26780e100320442076c2b9097d03860b5811300330ae424f82f105ca025200ac4a3099e14f421f814501c20c3c24f8095002a00640784015812a051407684290272049400a40f1885204dc09d40e1893e10fc0a2800d012a03840788279021d03c6079813f085205441938149024e0b5c0f940e1812a10fc0a2803508520fe4070812d03ca04d40b7811502a2145a01ec137023203c2001c0030079079600181e48557000c238406580060192150c00308190a6600182ca8093000c024417f800605fa149c00307ad05e600181788373000c0dc42918006135a0bec00302f903fe00180fe809b000c026417781f6011200dc17700350a2e169801a8437086c00d42818a7e006a061c0c3003509fe28a801a835b06b400d427984fe006a120c2a1096d03ae075801a846f12e400d422f8a3e006a116c457003508ae29b801a84330a6400d42098a5a006a0f9c4fd003507ae27b801a836f13e400d41b589f6006a0cfc4dd003503f607e801a832b0aac00d40fb81f6006a0b6c19f003505a6175801a823f0a4c00d40e5862a006a059c31900350256161801a811f0b1400d40758582006a038c2a105d90116158801a80870abc00d40258566006a011c2ad0035008615084b2803f0a4400d400d8516006a005c15d065a08da001c00d0006002c1d6801f00420ee407283cc80430034001800b083d007e012802100860f1404a80250042088c1de800d0006002c00a8023003e0ed408982b90a1d010e0218021041608ac0128023003e02541da808f0225010e0da8025801a06dc001800b002a0ee401283c50042008c00f83bf00860eec11883b500e2023c089811102d2011403a83ce811f0b1c1e4407180460f2427d816c808b0034001800b00e20114196841e80e30d6c1e64045846e0b7c1784043804a0f14010821f077a0034001800b002a01060f182bf05ed009600681b70042000c0058015041608bc1168025074e0eb41dc81b1079900ee069808e804b01ec13082e1041e0bec0a1853905460b7c1e58449058a0ed2010c03b001a08240db800300160efc0388025067e00841e2807b054a0dd40a1808d0116047c028815680430c5c01040258076003410481b70006002c00a83cf008209e41e24021804a003400180210016130c10c81eb077501061ba807b0286047c130815504f6083c17d81f30a720b8c017403b801a08240db80030016005401d8241078900ee0128021042e096c11d8045008601041dc83cd007602cc0ca4279804a008410b825b008a010c02084c301670c5c275838b0ab602ca120c00d0006002c03d82a5011a022c0288279041e05040fa8143023e0da201dc043004a0084181830900760422104c00d0006002c00f80210412025c1da814507810826006800b00060eb406f83c0836b0804006800300160c341d6416d8576006a072c35f048102ce18c831700360ca41e7401b803612b201ec14501ca05cc09a80fe801f0cb41a78351001e04ac0a4814702720822007c00f026e08240a5401b80361284221835f094e006c250843907c5006e00d823b095a00f4247820703020ff41268259036a0954253403d803612b412b83fc80770d6c19c401b875e123c23f84690036116c22184ad06b612bc01d826506d600f41bd831d0a1900f601e838302aa03dc09f403b88fe143c22d803b05e20ba41c7407588b601d417882e908a500ee01d845280eb116c06882650a4e08fc03a8345063a0e6a058c0c900db02cc058401b885a105c26984b3075e110c15c846904ee1394256845906760b640da800507fa01b4038801b024a05b41404469885a0ecc25643e3876610b21d7c42d095a11d41f1832706760ff40378067075e04dc2348141094e) (ReplayFast.packedGroup 6 0x422384b109560954018c4b1095606241e380a7028a10c40508113017e00641088030802b0054000405d80d60002017c0e3000300041fd400f80da0bc2005c18108a20312000c3eb07fe00041fa805d00c206241f6800f010a10041f4802f07ee021c1f884e7001501761ff800107ea01741f8818b04a901761f5800107ea0ffc0c482d700fa0fb402e800f08b2100411d839105ca0fdc00583e880fb00041fa83ed00ba0afc139405d81e20422025c08f006a011402e8290800300041ff400b812a0034059827f03e6060416b822d032e05b406b83f080030fb41f483fb07d6002c04a828704fe06040f88207040a000411d82fb07660d6c0788401009607da005c3ed00160ffa02ac33f06c1002e1f583e90576002c1ad84bf0801002e15d800305e20b7c17284010016153c1fb805504b613a2038c339039605240a6844a80730bec18e8267007101b60908123027d016e05e80ba80ab0f4403d83f68023004407883d480230f840ba8149029a044415e400f898a0c9c0ae835b03b6003c1c083b3060a0ad412480108083127425581b508d900a60cc80290a3601ec07a81f4802b010412b801500aa10d40d8846d08ce062422c83c700d601bc03383d9071a004c210813701420654195801904b60544027813f02820d1c09081d080ab010402a80ed088201c407682570152016a02ac04100aa110403683b080ab01040d8805500de019c0f582bb05e20904172807f074d015602081b100fa12ac24b821f00d6015401084be80fb06c401584aa8083005403e848d087611842078041058e0d6c24980f100561224059816d01d501061ad853d0925005600a843b00fa0104078407d80fa093412c836f0292123203ec17509190056020801480e70c9c0c4842a80db095c0c4817500b60a3c0fc825702d610740d3834906a9016e1e384590895005612b801500b61164220405b839e016c1e3844080b7073c2638073097a095c16d844b03f2016c03e828f080a107409b81a7007a0cac08c816480b704340ca841c8077079c17b401584ae03c4071808502ea00ec1918325056e095c19e81c3039a005403380ab0159016603680d4807303840d7805b06fe01640578098803f0c1c00f833703960b6a001c2ab0072000a094c1590295049615d82e50732050413e8346807f00fc0cf407981a2055403c40ed81e206ca054c0ed0151047e15d83a0817f03cc093813f016f05440a3407980f202dc13280be80e7043c039411380d20a4a083c28f026e0c4a06bc2bf0251031614b829501ae0bba029c0530a620242023c2c7006a011c1db8112812f006c1db8046811b0a94028408581e20682022c08f008901fe147821880fb095c1504073820e0ce2032c18303c9011e01a8125012d011608f80fb01dd00fe039814280770c9c062402f805600bc1e8807b028205540a98050805f0ffc1f4802b07da039c078800307d500ae01d802f005611141ff80df02a20cfc1b08419028a05ca01dc02f0056054c0aa826107ca01ec01d8143041e084c01f82fb070e14e415180f6807304cc14c40118022004c023402f80ca00e4017802b02a60554277804480cb109401c8261005e02140468261005600bc0a88039010a06a409e82bf00ca119c01a801b01e603f40a1829900e6025c113807d0919019615f802b02a200bc01c8261041602140d4833f027a0c9c15c800d053a01fc16c818105ae07040eb806509ea06440bd8005052606e41cf817683af0034230836f0036020400281d581f606e20e0c02b02a609840f6854906d6081c219819b047a07a41c9855103ad06a615c82bf0812105400680ff053a01fc0c682d7074a0a4c19583e8827b0514046c2b9057e10d4220806500fa10ea042c2bf07b20f840f5807d07b901fe006829a808b09840228311086609742a2819301aa0212022c261011900e6130807b0056050c017815302aa00ec01f838701ed00be0158261069a0aec09e82f880570dd4130814109c60d1c03f82fb063e0c7416f813f041a03cc09081970546011401782b904f600e40ea843304120dc40e0802b035100e613084e3068e04fc09082fb041a0a8c07982df032e011415c803909c60c7c18e802f05ed023606a80c880a3022c028808c814704e400c80a30099086616384d88423012409a809b00310426084833482eb062419c414983120bf2062c175067102a60fc81490969011e05480c5008e0b420fac1990422084c0fa826306ce074a06bc2df0045014602880d681c303841cd418781c2061a10bc0e107e50826070854681ab038406a41f781c211520abc0e102ad035e07080d683df03841c741e581c213220ebc0e106f506be07081ae818f0384063403f81c200fa0eac0e106e5074e070836c83a3038428541c7857e10220c4c1cf073a0c9c18381d105b20a7c14d8189038e0cf4078842109ce025420141d1864a0c8c1938300839f0c9c20e41bf85ce0bd2070c0e1090506ce03881a182120ce2070c0e108150176111805c80e303b4038419584960bfa0bac10902e905ae13b8362802b0a1400a40e981d200520adc2470029053612280148293090c00a40e781ce005209dc221002904961148014823309ac00a411584d20052088c2510029043e1298014821b0a0c00a4109849e0052083c3590029040e1ae801481c7038c00a40f186be))) (q (q (ReplayFast.packedGroup 6 0xb7c07780f3027e050c05c8156804f037c0a280d702de012404180e50159002e00580cd004301cc08a801d867203e4058400b819a023c00e8089002a0034005802700ea00840354027838e13bc013825f047e10240f1804107b5002e0158089015e027c00680950016076411980a90066118c15f80ca8067037c0a28081006a04b4019802d806e013404e8000801702cc0058003857e078c001400b8166012c0a281a50842002c05480a5009200b200ec0cd011e02bc04f809700e600ac01c81d9084e104406180d9003a0a4a01cc08f01ba00e40e384ef001e01da01cc0cd011e037401580af013e005404a8039057e078c020845b001e13bc177819d042a064a01cc00d01660f640d28421046607ec05480a101fe0fbc01c804304b602dc1a2408f819a0054039800d06760d4c0c0808e819b02ac06680e68197078c02084ef0195033606e846b007e143a065c2ef004e08fc0c940a5866207ec06580db010609bc05280cc805b025401681d5019d039e076841881bb003403a802081870474050812880f703f4061406181ce040c0a2806100f5025e04b82010029000e076800301b1025e20c80dd001a025407680a7012e0b74166808700cd03fe19880fe8017003405d84208007002c001407180e2000a07fc107000501fe03f8002808f011c00140f98292000a040c081000503de07f8002812b025400140ef8436000a061c0c300050036006800281db07cc00140e98516000a070c237000501d603a800281bb07ac00140d984fe000a067c1b70005001e0038002818f116400140af85ae000a053c29d0005027e16c8002812f063c00140918536000a047c29f00050236147800280f30a34001406f858e000a012c33901520092029c00f00a60232028c21700a1019e033806f0785016e08c805a80ef0f4c03c80c703a60d941c280f700ed012e0d6801d00950086117802101de04bc089407b81da05ca02dc0a906dd016605e806c808b037406c804c804f003c02c40258396042a008c01107c9007e084804c8007000c2544017821e133c2944003888210ac1938017067602a400180f1003e005411d8119040e113415b82c900b5005e00180f1018a007c00a841500f2116c08f80e1011e00ac24b816d008a0ccc01082db039a07240e281ab004e02440678001002e025a010c2cf059a08ba00fc3e1000603140788415028a00ac24b806900c60eac05782f101c20b940254003802a0084053802b092e000c1f08079082a027c22d811f01c2007c0b680b3011e009401180fd059a044a010c0150856035c00183e1073a029c20a809f043a01ec24b80bf00da044416f82cd0282039407082f305e20b6c02481df057200840e4817102da03bc08281aa80f701ec28485030a39038623381dd0a1d000e20a80030855029e215810f076501b606b810c80b7116c07081e106d608fc0c182f300b6034c03681ee813f150404f8123056d027e19283368117043c19c405180a20c2c0454097813e0eaa00cc01901360132030c0e90a85006e20c846b0952018400d800d083211ac16380ef09360f940f5849100f6050c2888197033600941cb80c107120dd40a980f680c310642358061093603ec09c80f30a360f92030c4a9058e018407c403f85760afc254800d083211ac090809707ca029c07980fb0a36126c09d803f03fa02040be4097857e11ac20c82bb0242025c222406180c2012a04bc14501ce025a053c2bb0952003415c82bf08d603bc24d83e50256029c248412b83da099c268832f03360e4c1bb818482430afc235841909520aec00682b9025603bc24d801b07ca00ac03d80c1046e065c2888120803711140a2801a8257106415d80fb025604e60348063078504ae15d8419057e11ac25482b901f30f9407d80f3001a050c09f807b02a2126c11780f901020f0a093c2030272027c0a540f981f210bc04f8146824307ac248405d80ba124207ac121067103b607a80ed0099010e093812b00850506183830f037904760dd80a1000a053c26d811c8247046419e40b182320502046c1d10119026609182390132155c05841418152112a09ec19702da0cbc21e413380d2018c1e040ad81360332000c0ad0001043e08780008247056c00040d981b20002034c069000101be037800081bb037400040df81be0002090c2570001018e031800080cf019c000411984b20002050c0a10001027604e80008137026c000409f813e000208ac33f02d5044e19f827480630d5c018411186a200c2086c34f0061040e08180308213058c01840f582c200c2076c15f006103ae136803081cb09c401840e382d200c206bc15d006103161ad80308183039401840bf862e00c205ec32d0061029e15d80a680e3062403840bb866207fa058c115006102be0ee8021018102ae015849a8153093400040a7857e0c84254409982320df2043c28102ee02cc0bd4085828a04cc0b7407d85ea078c235406b80561042020c05b016100c625580310962133c0b38174806300c415d82bf095611b402081eb0925010601882bf08da12ac15d800d08360ae4258829d01fe06040f984d105ae10c40008041014e028405f403180620f9c22f84b1002a0bdc0f481e3001e07ba018c031083501860c681ac8097088c059804a806312c400a84b1095601840c08001088e00c41a9845880c3) (ReplayFast.packedGroup 4 0x3c0178145008d003e00383e50017000415d8052800f106400380df00de051401a800f085e002c08b8135017a028c00c830f026e02041e1400f8002001c06f80ab00aa088c2838124800f001c00083e5001b116c15d845f0741001e248841900fe019a002c0730039000e0c080a68003000400180170002000c0098405012e10ec04a8005086a001c15f803b001e00340998010801b07440284005883a003404080f7012a01cc08780c707660cec225800501420a4c0dc814b007a04c404c83030501004e0008003001303c4039808a800710640018009007e0254031806907860bc416f80868017056404240098002000c008846b057e014a001c1a300350006004800b005610140608001000610d2000c0330182003404080f7012e10ec00983d5009610f428480450476031c225802d083a0254039800d01760284149817f000203ec02b80928027025404b843b001a04f40708023083a03cc07d813f078205440934009801600ac00480c500e603e40e5833901520e92004c00d012a024405780c500e602540748013067202a40044013818a01cc04a80e90066030407c8339004a02a406b8059024e004c0bc80d880571064005802b012a0304006801b034605ec01182df007e09ca019c0c101c601ea015c01b007e078c00784ef05de)) (q (ReplayFast.packedGroup 3 0x82002c00700090046044800d800e00340098445001f133c038400d800e003c21d83d5001a0002007c20100170054004c445000f001c00580090831002e003801300c2001c0058010800f004c0078013002e106400c842f01ae000406f81450576001c05e802702de126c024805d080e01f404d825b05be0ad401840178026005a00cc00708d5005e003846b07ca10bc06b8001000e0aec014849b017e078c0df80bd002e032412d803105be01f200bc00101a2034c0ab8186800f001c009800f818a01cc07a81cb067203e411d80a900b61424007830103b20b7c05f806c802714f4000400f82020002003c419000e) (q (ReplayFast.packedGroup 2 0x14140df82f504f602d416f825b01aa0b54018804f0236007a006c07900de0242001c001000e01cc15d833b018e027c277844b0466028400c843d001a000c21a400d801600040f682bb002d000e0068007001601bc09984d1011a000a00cc0eb03f60fba00bc199089e078c02f828904c606fc0324015800e) (ReplayFast.packedGroup 1 0xe10140008009000e004c00740018012001c0058073002a001420e8003047602c419983a9000e00040088079057602fc006843503c6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477524 : (runProg 5 (evenMask 217) (s2477524,get4 s2477524 0) p2477524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h26 h27 h28 h32 h33 h44 h56 h58 h60 h64 h74 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u86 := (R u22 Z1076 22)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u30 := (R (R (R (R u26 (R (R Z1311 u10 10) u25 25) 26) u28 28) u58 58) u154 154)
  have u18 := (R (R (R (R u26 (R (R Z1312 u10 10) u25 25) 26) u28 28) u58 58) u154 154)
  have u29 := (R u30 (R u26 (R u22 Z1505 22) 26) 30)
  have u14 := (R u30 (R u26 (R u22 Z1517 22) 26) 30)
  have u62 := (R u30 (R u26 (R u22 Z1518 22) 26) 30)
  have u82 := (R u18 Z864 18)
  have u17 := (R u26 (R u22 (R u18 Z869 18) 22) 26)
  have u20 := (R u26 (R u22 (R u18 Z875 18) 22) 26)
  have u2 := (R u26 (R u22 (R u18 Z881 18) 22) 26)
  have u50 := (R u26 (R u22 (R u18 Z882 18) 22) 26)
  have u21 := (R u30 (R u22 (R u18 Z1081 18) 22) 30)
  have u24 := (R u30 (R u22 (R u18 Z1087 18) 22) 30)
  have u54 := (R u30 (R u22 (R u18 Z1094 18) 22) 30)
  have good : Claims4 f s2477524 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),Z2117,(R Z3979 u14 14),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33)⟩,⟨Z523,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4123,Z523⟩,⟨Z1001,(R u121 Z2936 121),Z1001,Z1001⟩,⟨Z1712,Z3469,Z1712,Z1712⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z2254,(R Z4053 u29 29),(R u71 (R u65 Z125 65) 71)⟩,⟨Z635,Z2594,Z4148,Z635⟩,⟨(R u7 Z1148 7),(R u121 Z3132 121),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1813,Z3746,Z1813,Z1813⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z2353 u14 14) u62 62),(R (R Z4073 u32 32) u50 50),(R u71 Z319 71)⟩,⟨(R u71 Z740 71),Z2676,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1910 37),Z3920,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u65 Z427 65),Z2388,Z4105,(R u65 Z427 65)⟩,⟨Z797,(R u56 Z2807 56),Z797,Z797⟩,⟨Z1589,(R (R Z3311 u120 120) u124 124),Z1589,Z1589⟩,⟨(R u56 Z2025 56),(R Z3954 u50 50),(R u56 Z2025 56),(R u56 Z2025 56)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z2164 u122 122),(R Z3987 u20 20),(R u65 Z23 65)⟩,⟨Z546,(R u57 Z2499 57),Z4132,Z546⟩,⟨Z1014,(R u121 Z2940 121),Z1014,Z1014⟩,⟨Z1750,Z3506,Z1750,Z1750⟩⟩,⟨⟨Z159,Z2267,(R Z4058 u29 29),Z159⟩,⟨(R Z647 u69 69),(R (R Z2619 u59 59) u179 179),(R (R Z4156 u50 50) u62 62),(R Z647 u69 69)⟩,⟨(R u71 Z1169 71),(R u121 Z3142 121),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1844 u44 44) u164 164),Z3823,(R (R Z1844 u44 44) u164 164),(R (R Z1844 u44 44) u164 164)⟩⟩,⟨⟨(R u71 Z331 71),Z2361,Z4080,(R u71 Z331 71)⟩,⟨(R u71 Z749 71),Z2700,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1495 u94 94),Z3243,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u101 Z1937 101),(R Z3928 u50 50),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u74 Z477 74),Z2411,Z4109,(R u74 Z477 74)⟩,⟨Z804,(R u56 Z2815 56),Z804,Z804⟩,⟨Z1637,Z3322,Z1637,Z1637⟩,⟨(R u56 Z2031 56),(R (R Z3960 u14 14) u20 20),(R u56 Z2031 56),(R u56 Z2031 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3991 u20 20),(R u65 Z32 65)⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R u121 Z2525 121),(R Z4138 u62 62),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R Z1019 u82 82),(R u121 Z2944 121),(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨Z1758,Z3633,Z1758,Z1758⟩⟩,⟨⟨Z184,(R Z2275 u124 124),(R Z4064 u29 29),Z184⟩,⟨(R u7 Z710 7),Z2643,(R Z4167 u62 62),(R u7 Z710 7)⟩,⟨(R u71 Z1175 71),(R u121 Z3150 121),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u101 Z1889 101),Z3896,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u7 Z339 7),Z2369,Z4088,(R u7 Z339 7)⟩,⟨Z765,(R u101 Z2736 101),Z765,Z765⟩,⟨Z1553,Z3260,Z1553,Z1553⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z3939 u14 14),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩,⟨⟨(R (R u74 Z490 74) u90 90),Z2427,Z4115,(R (R u74 Z490 74) u90 90)⟩,⟨(R Z859 u82 82),(R (R (R u56 (R (R Z2881 u24 24) u54 54) 56) u64 64) u184 184),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1654 u94 94),Z3351,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2074 57),(R Z3968 u14 14),(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2220,(R (R Z3997 u20 20) u62 62),(R u65 Z65 65)⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R Z2588 u122 122),Z4142,(R (R (R Z623 u5 5) u14 14) u29 29)⟩,⟨Z1060,(R u121 Z3039 121),Z1060,Z1060⟩,⟨Z1773,Z3663,Z1773,Z1773⟩⟩,⟨⟨(R u7 Z304 7),Z2325,(R Z4069 u32 32),(R u7 Z304 7)⟩,⟨(R u7 Z722 7),Z2647,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u121 Z1280 121),(R (R Z3207 u94 94) u122 122),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u101 Z1898 101),(R Z3910 u32 32),(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨(R u1 Z398 1),Z2375,(R Z4100 u62 62),(R u1 Z398 1)⟩,⟨Z785,Z2796,Z785,Z785⟩,⟨Z1581,Z3293,Z1581,Z1581⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3948,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨(R u27 Z499 27),Z2439,Z4119,(R u27 Z499 27)⟩,⟨Z944,(R u57 Z2923 57),Z944,Z944⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3386,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2096 121),(R Z3973 u14 14),(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R Z3983 u20 20) u29 29),(R u65 Z19 65)⟩,⟨Z526,Z2467,(R Z4128 u62 62),Z526⟩,⟨Z1003,(R u121 Z2937 121),Z1003,Z1003⟩,⟨Z1723,Z3500,Z1723,Z1723⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2258,(R Z4055 u29 29),(R u71 (R u65 Z126 65) 71)⟩,⟨Z637,Z2613,(R Z4151 u62 62),Z637⟩,⟨(R u7 Z1149 7),(R u121 Z3136 121),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1818,Z3754,Z1818,Z1818⟩⟩,⟨⟨(R u71 Z327 71),Z2356,(R Z4074 u32 32),(R u71 Z327 71)⟩,⟨(R u71 Z742 71),Z2677,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1933 101),Z3922,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u74 Z467 74),Z2389,Z4106,(R u74 Z467 74)⟩,⟨Z800,(R u56 Z2808 56),Z800,Z800⟩,⟨Z1595,(R (R Z3315 u120 120) u124 124),Z1595,Z1595⟩,⟨(R u56 Z2028 56),Z3955,(R u56 Z2028 56),(R u56 Z2028 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2170,(R Z3988 u20 20),(R u65 Z25 65)⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R u121 Z2516 121),Z4133,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z1015,(R u121 Z2941 121),Z1015,Z1015⟩,⟨Z1752,Z3610,Z1752,Z1752⟩⟩,⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),(R Z2270 u124 124),(R (R Z4059 u29 29) u50 50),(R (R (R Z162 u2 2) u3 3) u20 20)⟩,⟨(R Z651 u69 69),Z2630,(R Z4157 u50 50),(R Z651 u69 69)⟩,⟨(R u71 Z1171 71),(R u121 Z3143 121),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1867,Z3854,Z1867,Z1867⟩⟩,⟨⟨(R u71 Z332 71),Z2362,Z4083,(R u71 Z332 71)⟩,⟨(R u71 Z751 71),(R (R (R Z2722 u21 21) u54 54) u181 181),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1496 u94 94),Z3246,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u101 Z1939 101),Z3930,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u74 Z479 74),Z2412,(R Z4112 u62 62),(R u74 Z479 74)⟩,⟨(R u65 Z849 65),Z2850,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1650,Z3324,Z1650,Z1650⟩,⟨Z2064,(R (R Z3964 u14 14) u29 29),Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3992 u20 20),(R u65 Z33 65)⟩,⟨(R u74 Z586 74),(R u121 Z2529 121),Z4139,(R u74 Z586 74)⟩,⟨(R Z1020 u82 82),(R (R u121 Z2945 121) u122 122),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z1760,Z3644,Z1760,Z1760⟩⟩,⟨⟨Z186,Z2276,(R Z4066 u32 32),Z186⟩,⟨(R u7 Z713 7),Z2644,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1213,Z3198,Z1213,Z1213⟩,⟨(R u101 Z1891 101),(R Z3898 u14 14),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u7 Z341 7),Z2371,Z4090,(R u7 Z341 7)⟩,⟨Z776,(R u101 Z2742 101),Z776,Z776⟩,⟨(R u27 Z1571 27),Z3261,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z3940 u20 20),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩,⟨⟨Z493,Z2432,Z4116,Z493⟩,⟨Z917,(R (R (R u56 (R (R Z2883 u24 24) u54 54) 56) u64 64) u184 184),Z917,Z917⟩,⟨(R Z1655 u94 94),Z3382,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2076 57),(R Z3970 u14 14),(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z2221,(R Z3998 u20 20),(R u74 (R u65 Z66 65) 74)⟩,⟨Z628,(R (R Z2589 u82 82) u122 122),(R Z4145 u62 62),Z628⟩,⟨Z1064,(R (R Z3050 u91 91) u124 124),Z1064,Z1064⟩,⟨(R (R Z1788 u3 3) u33 33),Z3665,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩⟩,⟨⟨(R u7 Z305 7),Z2329,(R Z4070 u32 32),(R u7 Z305 7)⟩,⟨(R u7 Z723 7),(R u60 (R u56 Z2652 56) 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z3209 u94 94) u122 122),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u101 Z1901 101),Z3914,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R (R (R Z410 u10 10) u25 25) u137 137),Z2382,Z4102,(R (R (R Z410 u10 10) u25 25) u137 137)⟩,⟨Z790,(R (R Z2802 u86 86) u120 120),Z790,Z790⟩,⟨Z1582,Z3294,Z1582,Z1582⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3950,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨(R u27 Z503 27),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4120 u50 50),(R u27 Z503 27)⟩,⟨Z947,(R u57 Z2924 57),Z947,Z947⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3388,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2102 121),(R (R Z3974 u14 14) u50 50),(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R Z3984 u20 20) u32 32),(R u65 Z21 65)⟩,⟨(R Z540 u91 91),Z2485,(R Z4129 u62 62),(R Z540 u91 91)⟩,⟨Z1004,(R u121 Z2938 121),Z1004,Z1004⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3501,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2260,(R Z4056 u29 29),(R u71 (R u65 Z127 65) 71)⟩,⟨Z641,(R (R Z2615 u59 59) u179 179),Z4152,Z641⟩,⟨(R u71 Z1161 71),(R u121 Z3137 121),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1839 u44 44) u164 164),Z3755,(R (R Z1839 u44 44) u164 164),(R (R Z1839 u44 44) u164 164)⟩⟩,⟨⟨(R u71 Z328 71),Z2358,(R (R Z4077 u32 32) u62 62),(R u71 Z328 71)⟩,⟨(R u71 Z745 71),Z2683,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1437,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1437,Z1437⟩,⟨(R u101 Z1934 101),Z3924,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u74 Z470 74),Z2392,Z4107,(R u74 Z470 74)⟩,⟨Z801,(R u56 Z2811 56),Z801,Z801⟩,⟨(R Z1604 u91 91),Z3319,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2029,(R Z3958 u62 62),Z2029,Z2029⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3989 u20 20),(R u65 Z26 65)⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u121 Z2519 121),(R Z4134 u50 50),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R Z1017 u82 82),(R u121 Z2942 121),(R Z1017 u82 82),(R Z1017 u82 82)⟩,⟨Z1754,Z3613,Z1754,Z1754⟩⟩,⟨⟨Z181,(R Z2272 u124 124),(R Z4060 u29 29),Z181⟩,⟨(R Z702 u94 94),Z2641,(R Z4160 u62 62),(R Z702 u94 94)⟩,⟨(R u71 Z1172 71),(R u121 Z3144 121),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1868,Z3866,Z1868,Z1868⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2365,Z4084,(R u71 (R Z333 u69 69) 71)⟩,⟨Z754,(R u101 Z2729 101),Z754,Z754⟩,⟨(R Z1497 u94 94),Z3258,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u101 Z1941 101),(R Z3936 u62 62),(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨(R u74 Z481 74),Z2420,Z4113,(R u74 Z481 74)⟩,⟨(R u65 Z851 65),(R Z2856 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1651,Z3327,Z1651,Z1651⟩,⟨(R u57 Z2067 57),(R (R Z3965 u14 14) u32 32),(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2217,(R (R Z3993 u20 20) u50 50),(R (R u65 Z34 65) u69 69)⟩,⟨(R u74 Z588 74),Z2573,Z4140,(R u74 Z588 74)⟩,⟨Z1021,(R u121 Z3036 121),Z1021,Z1021⟩,⟨Z1761,Z3645,Z1761,Z1761⟩⟩,⟨⟨Z187,(R u37 Z2278 37),(R Z4067 u32 32),Z187⟩,⟨(R u7 Z714 7),Z2645,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1225,(R Z3205 u122 122),Z1225,Z1225⟩,⟨(R u101 Z1895 101),(R Z3900 u20 20),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u7 Z343 7),Z2372,(R Z4092 u50 50),(R u7 Z343 7)⟩,⟨(R (R Z779 u14 14) u32 32),Z2748,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u27 Z1572 27),Z3262,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z3945 u32 32),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩,⟨⟨Z494,Z2433,Z4117,Z494⟩,⟨(R u27 Z935 27),(R (R (R u56 (R Z2884 u24 24) 56) u64 64) u184 184),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1656 u94 94),Z3384,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u57 Z2080 57),(R Z3971 u14 14),(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z2222,(R (R Z4050 u29 29) u32 32),(R u74 (R u65 Z70 65) 74)⟩,⟨Z629,(R (R Z2591 u82 82) u122 122),Z4146,Z629⟩,⟨(R (R Z1072 u69 69) u86 86),(R u57 Z3116 57),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨(R (R Z1791 u3 3) u33 33),Z3666,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩⟩,⟨⟨(R u7 Z314 7),Z2330,(R Z4071 u32 32),(R u7 Z314 7)⟩,⟨(R u7 Z725 7),(R u56 Z2653 56),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u27 Z1358 27),(R (R Z3210 u94 94) u122 122),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3916,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z2383,Z4103,(R u74 (R u65 Z415 65) 74)⟩,⟨Z795,(R (R Z2803 u86 86) u120 120),Z795,Z795⟩,⟨Z1583,Z3300,Z1583,Z1583⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3951,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨(R u27 Z509 27),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4121 u50 50),(R u27 Z509 27)⟩,⟨Z950,(R u57 Z2926 57),Z950,Z950⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3390,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2106 121),(R Z3975 u14 14),(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R Z3986 u20 20),(R u65 Z22 65)⟩,⟨(R Z545 u91 91),Z2488,Z4131,(R Z545 u91 91)⟩,⟨Z1005,(R u121 Z2939 121),Z1005,Z1005⟩,⟨Z1749,Z3505,Z1749,Z1749⟩⟩,⟨⟨Z141,Z2264,(R Z4057 u29 29),Z141⟩,⟨Z644,(R (R Z2616 u59 59) u179 179),(R Z4153 u50 50),Z644⟩,⟨(R u71 Z1167 71),(R u121 Z3138 121),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1843 u44 44) u164 164),Z3756,(R (R Z1843 u44 44) u164 164),(R (R Z1843 u44 44) u164 164)⟩⟩,⟨⟨(R u71 Z330 71),Z2359,(R Z4078 u32 32),(R u71 Z330 71)⟩,⟨(R u71 Z746 71),Z2689,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1494 u94 94),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u101 Z1936 101),Z3926,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u74 Z473 74),Z2404,(R Z4108 u50 50),(R u74 Z473 74)⟩,⟨Z803,(R u56 Z2813 56),Z803,Z803⟩,⟨(R Z1605 u91 91),Z3321,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u56 Z2030 56),Z3959,(R u56 Z2030 56),(R u56 Z2030 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3990 u20 20),(R u65 Z31 65)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u121 Z2523 121),Z4135,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R Z1018 u82 82),(R u121 Z2943 121),(R Z1018 u82 82),(R Z1018 u82 82)⟩,⟨Z1755,Z3632,Z1755,Z1755⟩⟩,⟨⟨Z183,(R Z2274 u124 124),(R (R Z4063 u29 29) u62 62),Z183⟩,⟨(R u7 Z707 7),Z2642,Z4161,(R u7 Z707 7)⟩,⟨(R u71 Z1174 71),(R u121 Z3149 121),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3868,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 (R (R Z1888 u5 5) u33 33) 37)⟩⟩,⟨⟨Z334,Z2367,Z4086,Z334⟩,⟨Z758,(R u101 Z2732 101),Z758,Z758⟩,⟨(R Z1498 u94 94),Z3259,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3938,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩,⟨⟨(R u74 Z484 74),Z2421,Z4114,(R u74 Z484 74)⟩,⟨(R u65 Z856 65),(R (R (R u56 (R Z2880 u54 54) 56) u64 64) u184 184),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1653 u94 94),Z3328,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2070 57),(R Z3967 u14 14),(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z2218,(R Z3994 u20 20),(R u74 (R u65 Z63 65) 74)⟩,⟨Z597,Z2579,(R Z4141 u50 50),Z597⟩,⟨(R Z1022 u82 82),(R u121 Z3037 121),(R Z1022 u82 82),(R Z1022 u82 82)⟩,⟨Z1765,Z3651,Z1765,Z1765⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u101 Z2317 101),(R Z4068 u32 32),(R (R Z296 u69 69) u86 86)⟩,⟨(R u7 Z716 7),Z2646,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u121 Z1279 121),(R (R Z3206 u94 94) u122 122),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u101 Z1896 101),(R Z3908 u29 29),(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨(R u71 Z363 71),Z2374,Z4094,(R u71 Z363 71)⟩,⟨(R (R Z782 u14 14) u32 32),Z2784,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R (R Z1577 u29 29) u32 32),Z3263,(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u101 (R u71 Z1988 71) 101),Z3947,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩,⟨⟨(R u27 Z496 27),Z2435,Z4118,(R u27 Z496 27)⟩,⟨(R (R (R Z940 u3 3) u17 17) u20 20),(R (R (R u56 (R (R Z2885 u24 24) u54 54) 56) u64 64) u184 184),(R (R (R Z940 u3 3) u17 17) u20 20),(R (R (R Z940 u3 3) u17 17) u20 20)⟩,⟨(R Z1658 u94 94),Z3385,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2093 121),(R Z3972 u14 14),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2251,(R Z4052 u29 29),(R u71 (R u65 Z115 65) 71)⟩,⟨Z631,(R (R Z2592 u82 82) u122 122),(R Z4147 u50 50),Z631⟩,⟨(R u7 Z1146 7),(R u57 Z3117 57),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1799,Z3670,Z1799,Z1799⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z2340,(R Z4072 u32 32),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z728 u143 143),(R u60 (R u56 Z2664 56) 60),(R Z728 u143 143),(R Z728 u143 143)⟩,⟨(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z3211,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1907 37),Z3919,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u65 Z424 65),Z2385,Z4104,(R u65 Z424 65)⟩,⟨Z796,Z2806,Z796,Z796⟩,⟨Z1588,Z3306,Z1588,Z1588⟩,⟨Z2011,Z3953,Z2011,Z2011⟩⟩,⟨⟨(R u27 Z512 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4122,(R u27 Z512 27)⟩,⟨(R Z969 u91 91),(R u121 Z2935 121),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3449,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2109 121),(R (R Z3978 u14 14) u62 62),(R u121 Z2109 121),(R u121 Z2109 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2477524 ok2477524)
