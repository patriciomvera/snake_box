import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 125356540198966) (lf 286725) (lf 286725)) (lf 88859811084653856798556166) (lf 15906480325) (lf 16040927441)) (node (node (lf 385055) (lf 139653278580836) (lf 385055) (lf 385055)) (lf 7449468967) (lf 6510288983) (lf 8188166236)) (node (lf 118209782161559) (lf 1107986125593821334) (lf 140202833862871) (lf 3227973)) (node (lf 88521357631641) (lf 46734143692805) (lf 4353927053985891008550) (lf 100065759117336))) (node (node (node (lf 4630814725) (lf 1695811) (lf 4630814725) (lf 4630814725)) (lf 22542605918217) (lf 53331750395977) (lf 974899)) (node (lf 2214731785) (lf 35737416572945) (lf 123709622509721) (lf 1153061709118619870)) (node (lf 88520954929289) (lf 16778674330) (lf 436900847076114464) (lf 3277151)) (node (lf 8264866511433774596240) (lf 98531217785703672605851654) (lf 57731139051561) (lf 12886179904))) (node (node (node (lf 1368199) (lf 13893173320) (lf 1368199) (lf 1368199)) (lf 101716705222793) (lf 5704933395) (lf 1859763)) (node (lf 369322658980085779) (lf 1482931) (lf 14967070931) (lf 3326211)) (node (lf 14832345243) (lf 11732696719620923834398) (lf 6778806307) (lf 11274616839)) (node (lf 29139809902627) (lf 8560262142083443769540) (lf 4501501009324950700074) (lf 13087604776))) (node (node (node (lf 110511187435657) (lf 15436734566) (lf 110511187435657) (lf 110511187435657)) (lf 4094042125) (lf 4353854988144777773126) (lf 17114783927)) (node (lf 1237015) (lf 1499191) (lf 123160135155916) (lf 3178785)) (node (lf 14966595743) (lf 140750441873568) (lf 486445941139210276) (lf 1695879)) (node (lf 125905424130211) (lf 1925315) (lf 1957999) (lf 13893009460)))) (node (node (node (node (lf 1335429) (lf 13087801408) (lf 1335429) (lf 1335429)) (lf 127004935774371) (lf 15906480269) (lf 17248919729)) (node (lf 1187975) (lf 11879702695) (lf 5973401625) (lf 2089087)) (node (lf 6715326495144419672198) (lf 106115288719529) (lf 140202699612319) (lf 3342663)) (node (lf 123705863954585) (lf 97926090784102505085681668) (lf 9076843046387410583718) (lf 109961363914776))) (node (node (node (lf 1155205) (lf 1597524) (lf 1155205) (lf 1155205)) (lf 57727112241161) (lf 12396644407632502292496) (lf 811091)) (node (lf 5436088337) (lf 106114751733905) (lf 123159866687640) (lf 17249067233)) (node (lf 155037179559963) (lf 4362575925) (lf 123710025212065) (lf 3211631)) (node (lf 3422871587) (lf 8486430125394151096454) (lf 128108608659625) (lf 1278031))) (node (node (node (lf 40134925950981) (lf 125357748158536) (lf 40134925950981) (lf 40134925950981)) (lf 8560118005452542083208) (lf 14430134419) (lf 1040503)) (node (lf 10403111059) (lf 12282388643) (lf 16846119067) (lf 3326217)) (node (lf 1302559) (lf 35738356260897) (lf 15504023779) (lf 12214255623)) (node (lf 55528894275619) (lf 8560262142083443753096) (lf 16040943787) (lf 11274977320))) (node (node (node (lf 7379382255801213173892) (lf 15033172052) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315365901) (lf 9076798002144061571270) (lf 2056315)) (node (lf 30238650343447) (lf 34638307581975) (lf 69825498701915) (lf 3227943)) (node (lf 999887088878043286) (lf 1597507) (lf 1044961022799544484) (lf 14362402902)) (node (lf 125905424130181) (lf 5436448837) (lf 13503584176538449985582) (lf 125356405981236)))) (node (node (node (node (lf 1335443) (lf 12885590080) (lf 1335443) (lf 1335443)) (lf 100617059360931) (lf 647239) (lf 1153052362330144976)) (node (lf 1302663) (lf 16040452263) (lf 5973385289) (lf 572024230805094494)) (node (lf 48380659310614) (lf 106115288703129) (lf 9371954918371161129118) (lf 3260747)) (node (lf 123705863938201) (lf 112713432342661) (lf 7047274597) (lf 117657945423896))) (node (node (node (lf 13221798021) (lf 15033983072) (lf 13221798021) (lf 13221798021)) (lf 468400752277372936) (lf 15101206733) (lf 2056439)) (node (lf 10805715081) (lf 864788446912512144) (lf 6376104027) (lf 141304291655872)) (node (lf 14698127515) (lf 35738356211759) (lf 8302034753247350751392) (lf 3342703)) (node (lf 11476967587) (lf 40136939708425) (lf 15638241481) (lf 15033663584))) (node (node (node (lf 40134926082057) (lf 1695828) (lf 40134926082057) (lf 40134926082057)) (lf 1342130966160039970) (lf 51133264076869) (lf 8523800679)) (node (lf 12147990675) (lf 1482805) (lf 6510321755) (lf 3244303)) (node (lf 2080595991) (lf 35738289045536) (lf 15504007331) (lf 548871)) (node (lf 29139809902597) (lf 876611) (lf 7315742821) (lf 126455112319016))) (node (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 486421748326416396) (lf 9076798002144061472918) (lf 8523833451)) (node (lf 84022336846697872777953286) (lf 531454995955236886) (lf 69825364451415) (lf 3326251)) (node (lf 53330676293663) (lf 811075) (lf 61029942616135) (lf 15301927012)) (node (lf 30239321546787) (lf 7315497029) (lf 16040911023) (lf 12214362166)))) (node (node (node (node (lf 1089541) (lf 126456722931776) (lf 1089541) (lf 1089541)) (lf 6715398561535624495238) (lf 1695943) (lf 1153052362061512880)) (node (lf 927837191354318982) (lf 35737416622121) (lf 53332287234073) (lf 572022031244836926)) (node (lf 10805780631) (lf 864792845495894168) (lf 53332690051105) (lf 3342673)) (node (lf 106113677861009) (lf 1026932878448541828) (lf 7047274537) (lf 139648178307096))) (node (node (node (lf 319495) (lf 15436636262) (lf 319495) (lf 319495)) (lf 128104447402149) (lf 15101206673) (lf 2056419)) (node (lf 14027202705) (lf 3557187603) (lf 8255168603) (lf 3227907)) (node (lf 981871590655615122) (lf 69823350956063) (lf 9445746396616225063072) (lf 10200743943)) (node (lf 15235113123) (lf 3837319124235667931144) (lf 7449976939) (lf 98967321215016))) (node (node (node (lf 92919001325701) (lf 15034081376) (lf 92919001325701) (lf 92919001325701)) (lf 128654538793122) (lf 50583441154116) (lf 7986798647)) (node (lf 12147990661) (lf 4026966052) (lf 6241820749) (lf 3211543)) (node (lf 6375858207) (lf 141300197695649) (lf 486445941139456068) (lf 13422362631)) (node (lf 6778429477) (lf 1925325) (lf 893005) (lf 12080144436))) (node (node (node (lf 253969) (lf 125359358771296) (lf 253969) (lf 253969)) (lf 4228259887) (lf 48934106603593) (lf 2089211)) (node (lf 100615582834835) (lf 1107986675685277862) (lf 105785658223678075989245982) (lf 3309887)) (node (lf 53330676293649) (lf 1859779) (lf 4353927054535982596166) (lf 17046757502)) (node (lf 56628540153895) (lf 14832771277) (lf 9372022478413690945710) (lf 13893025846))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126456051843126) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811120685952352403462) (lf 13758931085) (lf 16040927409)) (node (node (lf 647199) (lf 139653412798566) (lf 647199) (lf 647199)) (lf 7449600047) (lf 53332287348761) (lf 8188166204)) (node (lf 118208171532435) (lf 106115288719541) (lf 123710025162911) (lf 3342661)) (node (lf 106113677910173) (lf 55530236715013) (lf 9076870068535266394310) (lf 105563317338136))) (node (node (node (lf 1122437) (lf 1597519) (lf 1122437) (lf 1122437)) (lf 57727112241189) (lf 53331750395921) (lf 1007715)) (node (lf 3288473609) (lf 106114751783081) (lf 119311441666201) (lf 1153061709118554334)) (node (lf 14564139161) (lf 16778608794) (lf 436900846807679008) (lf 3318163)) (node (lf 1335331) (lf 98531217821735768159698950) (lf 7047028777) (lf 1278019))) (node (node (node (lf 1630343) (lf 13422461000) (lf 1630343) (lf 1630343)) (lf 6789194545579406164104) (lf 6107619411) (lf 1728691)) (node (lf 1237139) (lf 12148170915) (lf 16846151899) (lf 3350935)) (node (lf 14832378013) (lf 11732696719070564040734) (lf 7181492323) (lf 11275395112)) (node (lf 55528088969251) (lf 8560226109437932765320) (lf 16040960235) (lf 109962437656616))) (node (node (node (lf 110512261177481) (lf 17046683727) (lf 110512261177481) (lf 110512261177481)) (lf 7315365937) (lf 4353854988144777773078) (lf 16577781975)) (node (lf 17044108140563) (lf 34638307680295) (lf 121510666272924) (lf 3211553)) (node (lf 10671579287) (lf 140750441808032) (lf 130307497435301) (lf 688135)) (node (lf 125906229436579) (lf 1925339) (lf 69826438324327) (lf 12080283700)))) (node (node (node (node (lf 1597573) (lf 109964048269376) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 8707854109071898083468) (lf 17248886993)) (node (lf 1302673) (lf 16040468655) (lf 53332287332425) (lf 69827243663423)) (node (lf 7895918115861830975622) (lf 106115288719513) (lf 140202699579551) (lf 3162443)) (node (lf 123708011454623) (lf 97926681079912863791333380) (lf 9076870068535266164902) (lf 10201194520))) (node (node (node (lf 13221601413) (lf 14362001475) (lf 13221601413) (lf 13221601413)) (lf 216195324652584968) (lf 123709085556937) (lf 811059)) (node (lf 5436219409) (lf 12953460905) (lf 119311374549144) (lf 17249067201)) (node (lf 10671595675) (lf 4362575925) (lf 123710025113761) (lf 3244399)) (node (lf 6644097059) (lf 8486466157489704943750) (lf 15638257865) (lf 1695900))) (node (node (node (lf 22541666230281) (lf 126457259802696) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034123400) (lf 14698569875) (lf 974951)) (node (lf 14161240211) (lf 12282388627) (lf 9224371956933029675162) (lf 3326221)) (node (lf 2214846487) (lf 35738356162593) (lf 15772459235) (lf 12214919222)) (node (lf 3557105701) (lf 647245) (lf 9224444023324234498218) (lf 117659019165736))) (node (node (node (lf 7379454313395251101828) (lf 15301640276) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 270242368740163596) (lf 8191327264458147414166) (lf 1040507)) (node (lf 47832447000599) (lf 279253416822489110) (lf 69825498701911) (lf 3309863)) (node (lf 1318945) (lf 565315) (lf 1062975421309026468) (lf 15033171975)) (node (lf 125906229436549) (lf 6241787981) (lf 16040943847) (lf 126455917625396)))) (node (node (node (node (lf 1597587) (lf 117660629778496) (lf 1597587) (lf 1597587)) (lf 127005338427555) (lf 778319) (lf 1153052362330144944)) (node (lf 1433735) (lf 1450033) (lf 48933972287513) (lf 572024230805094462)) (node (lf 48380189523976) (lf 101716973658265) (lf 9371950412022486253726) (lf 3293515)) (node (lf 106113677893777) (lf 125907571875973) (lf 57731273498697) (lf 123155503644696))) (node (node (node (lf 1105927) (lf 15301640259) (lf 1105927) (lf 1105927)) (lf 468400752277356552) (lf 15101206729) (lf 2023651)) (node (lf 11879456905) (lf 1466419) (lf 6241869907) (lf 3162371)) (node (lf 10671579283) (lf 35738356211743) (lf 9445746397716005191840) (lf 3252619)) (node (lf 12013838499) (lf 44535120453641) (lf 15638241449) (lf 15302099044))) (node (node (node (lf 79790579942186610048679940) (lf 14362001487) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11745452195) (lf 414379549934633028) (lf 8523800663)) (node (lf 10537345157) (lf 32988906012708) (lf 6241869909) (lf 3260687)) (node (lf 6375596059) (lf 35738154827808) (lf 15772442787) (lf 1597447)) (node (lf 55528894308389) (lf 12175328519692063703106) (lf 893035) (lf 139649252048936))) (node (node (node (lf 112159850864772) (lf 125358687682646) (lf 112159850864772) (lf 112159850864772)) (lf 486421748326367244) (lf 9076798001593970114710) (lf 8523833435)) (node (lf 84023517438318590189256710) (lf 531458844581478422) (lf 69825364418591) (lf 3211583)) (node (lf 35736342700049) (lf 1614019) (lf 61029808365639) (lf 15435874311)) (node (lf 56627600613411) (lf 7315628109) (lf 17114718383) (lf 13087719478)))) (node (node (node (node (lf 2483101701) (lf 139650862661696) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 1827023) (lf 1153051262549885104)) (node (lf 1187857) (lf 4362477609) (lf 6510288921) (lf 140204578824415)) (node (lf 10268893321) (lf 864792845361676440) (lf 53332689952801) (lf 3195229)) (node (lf 123705863905425) (lf 1630279) (lf 57731273269289) (lf 11275567144))) (node (node (node (lf 581639) (lf 17046683715) (lf 581639) (lf 581639)) (lf 128105521160359) (lf 1728595) (lf 2056403)) (node (lf 7674638256168252833928) (lf 3691405347) (lf 4501428942933745877018) (lf 3252619)) (node (lf 10805813403) (lf 69823216672815) (lf 1859683) (lf 10201653272)) (node (lf 8338730055520019054755) (lf 3837319128084159971336) (lf 7315742763) (lf 100066832859176))) (node (node (node (lf 110511187370117) (lf 15301640271) (lf 110511187370117) (lf 110511187370117)) (lf 4093992997) (lf 1761367) (lf 7986667575)) (node (lf 85772108710020) (lf 12416622771) (lf 12839366271999406669900) (lf 3277079)) (node (lf 3468267126628559306774) (lf 141300197630113) (lf 486445941139456036) (lf 13422878792)) (node (lf 6778298373) (lf 1794255) (lf 15906726117) (lf 13087703092))) (node (node (node (lf 385041) (lf 126458870415456) (lf 385041) (lf 385041)) (lf 7449485359) (lf 5973401685) (lf 2056427)) (node (lf 118207768879251) (lf 1107986675685277846) (lf 123710025195735) (lf 3350935)) (node (lf 10625612834976808763408) (lf 1613893) (lf 4353927054535982596134) (lf 10470227992)) (node (lf 30239724199971) (lf 15906513101) (lf 17248936173) (lf 12214501430))))) (node (node (node (node (node (lf 1106053) (lf 139650191573046) (lf 1106053) (lf 1106053)) (lf 96218610196643) (lf 15906611405) (lf 17248919785)) (node (lf 647215) (lf 4058562945784431853606) (lf 5973401673) (lf 8188035132)) (node (lf 118209782145171) (lf 101717107974313) (lf 140202833862815) (lf 3211591)) (node (lf 123705863954589) (lf 55531042086981) (lf 9076870068535266394278) (lf 10201096216))) (node (node (node (lf 11074084997) (lf 1695939) (lf 11074084997) (lf 11074084997)) (lf 26940786663433) (lf 53331750363153) (lf 1007699)) (node (lf 5435957257) (lf 11879702697) (lf 123709622395033) (lf 1153061708850118878)) (node (lf 7969822190145161576584) (lf 137450900242586) (lf 436899747296051232) (lf 3342687)) (node (lf 2617548835) (lf 127008023060679) (lf 15638257893) (lf 1597596))) (node (node (node (lf 1122313) (lf 117661166649416) (lf 1122313) (lf 1122313)) (lf 8560118009301034123428) (lf 5839151123) (lf 1126035161941164210)) (node (lf 1269907) (lf 12148170899) (lf 14967070875) (lf 3178761)) (node (lf 14832345229) (lf 1581121) (lf 6913024035) (lf 12080021511)) (node (lf 3557072931) (lf 8560262138234951729288) (lf 16846266603) (lf 11274936360))) (node (node (node (lf 110512261243017) (lf 17047347326) (lf 110512261243017) (lf 110512261243017)) (lf 7315365925) (lf 4353827965996922093590) (lf 16577781943)) (node (lf 30238247673875) (lf 34638307680279) (lf 1826911) (lf 3326241)) (node (lf 14966579355) (lf 1153027619828400288) (lf 1062977070778040516) (lf 1106004)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 69826438291503) (lf 117659824472116)))) (node (node (node (node (lf 1204359) (lf 12885549120) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 1695823) (lf 17248886961)) (node (lf 1433745) (lf 11745452199) (lf 6510288981) (lf 69827243532351)) (node (lf 1253401) (lf 101717107875993) (lf 9371954918371161194702) (lf 3195211)) (node (lf 88521223381137) (lf 97926681115943859833552900) (lf 9076870067985174806694) (lf 13892780056))) (node (node (node (lf 1351813) (lf 14362894422) (lf 1351813) (lf 1351813)) (lf 468400752277372964) (lf 14027432137) (lf 679987)) (node (lf 2951695242168969035784) (lf 11879653521) (lf 123159866572952) (lf 141304358772929)) (node (lf 120407194837147) (lf 532541) (lf 123709622460577) (lf 3285391)) (node (lf 3615787041520735256611) (lf 1646665) (lf 15638257833) (lf 1278036))) (node (node (node (lf 40133852274697) (lf 139651399532616) (lf 40133852274697) (lf 40133852274697)) (lf 8560118009301034107016) (lf 981902380672499858) (lf 974935)) (node (lf 10537345171) (lf 1466531) (lf 1810525) (lf 3162383)) (node (lf 4228128799) (lf 35738289143856) (lf 15369789603) (lf 12885426183)) (node (lf 2751766533) (lf 745551) (lf 1941613) (lf 123156577386536))) (node (node (node (lf 1155085) (lf 15435874388) (lf 1155085) (lf 1155085)) (lf 486421748326416420) (lf 9076798002144061571222) (lf 1007723)) (node (lf 47832446984211) (lf 531458844581576742) (lf 53332690001951) (lf 3326247)) (node (lf 35736342749209) (lf 581699) (lf 1062977070777794724) (lf 15033491552)) (node (lf 810740302977712260) (lf 7315529805) (lf 17114718443) (lf 139650057355316)))) (node (node (node (node (lf 1597603) (lf 123158187999296) (lf 1597603) (lf 1597603)) (lf 127005875298467) (lf 909391) (lf 1071986469257216176)) (node (lf 1433759) (lf 3288719401) (lf 5973385241) (lf 572024230804963390)) (node (lf 396334361072549896) (lf 106115288604825) (lf 1843297) (lf 3342667)) (node (lf 123705863938193) (lf 1026932878649893058) (lf 57731273498665) (lf 125354526933016))) (node (node (node (lf 73735) (lf 15302418532) (lf 73735) (lf 73735)) (lf 97318121824421) (lf 123709085524113) (lf 2023635)) (node (lf 14026940553) (lf 3691421747) (lf 8255152219) (lf 3187075)) (node (lf 14698143899) (lf 69823350956087) (lf 9445746397716005126304) (lf 3187075)) (node (lf 15235063971) (lf 3837319128084159971396) (lf 128108474212521) (lf 15436316774))) (node (node (node (lf 79791760533807327459983364) (lf 14362992726) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15772016811) (lf 50583441154130) (lf 8523800631)) (node (lf 12147990681) (lf 4026966066) (lf 6510321749) (lf 3293455)) (node (lf 4228112407) (lf 106115288670369) (lf 1876069) (lf 1105987)) (node (lf 55528088969221) (lf 1695949) (lf 7315693645) (lf 100067638165556))) (node (node (node (lf 112160656171140) (lf 126458199326806) (lf 112160656171140) (lf 112160656171140)) (lf 1433647) (lf 1777753) (lf 17114816747)) (node (lf 84023517546408279781031942) (lf 101717107957927) (lf 105784551419033653416149022) (lf 3244351)) (node (lf 53328528744465) (lf 1630403) (lf 56631493189671) (lf 15436144742)) (node (lf 30239724216359) (lf 3984911095072614285324) (lf 140203773485287) (lf 109963377180726)))) (node (node (node (node (lf 4630585349) (lf 13422362691) (lf 4630585349) (lf 4630585349)) (lf 8486322024707295297670) (lf 1958095) (lf 1007735)) (node (lf 2214731789) (lf 3288670225) (lf 5973286937) (lf 9445881521099734106334)) (node (lf 12416393367) (lf 11946770586) (lf 436900847076180048) (lf 3277149)) (node (lf 123708011454617) (lf 56630687899719) (lf 7047258185) (lf 12080873524))) (node (node (node (lf 1122439) (lf 17047249022) (lf 1122439) (lf 1122439)) (lf 97318121808009) (lf 5839167571) (lf 2056371)) (node (lf 1204243) (lf 3691405331) (lf 14967087323) (lf 3260675)) (node (lf 88521223397517) (lf 69823216672799) (lf 6913040483) (lf 1277959)) (node (lf 1351717) (lf 3837319128084159954952) (lf 7449960547) (lf 105564391079976))) (node (node (node (lf 110512261111941) (lf 15302516836) (lf 110512261111941) (lf 110512261111941)) (lf 4094042149) (lf 47834326425623) (lf 17114783975)) (node (lf 98966248243332) (lf 12416622757) (lf 123709890977949) (lf 3326231)) (node (lf 10805829787) (lf 106115221553312) (lf 468429893160960036) (lf 1695751)) (node (lf 55528894275589) (lf 1925327) (lf 15906676941) (lf 109963242962996))) (node (node (node (lf 647185) (lf 139653010145376) (lf 647185) (lf 647185)) (lf 4228243499) (lf 48934106603545) (lf 2056411)) (node (lf 100615985504407) (lf 9076626847213796245654) (lf 140202833862875) (lf 3178821)) (node (lf 10625756950164884619280) (lf 55530505183301) (lf 4353900032388126785574) (lf 92369177608216)) (node (lf 56628540203047) (lf 14027432077) (lf 16040960209) (lf 117659958689846))))) (node (node (node (node (node (lf 1204357) (lf 12885450816) (lf 1204357) (lf 1204357)) (lf 100616656707747) (lf 14832738445) (lf 15906709681)) (node (lf 9961593105864873607174) (lf 11879702699) (lf 48934106505241) (lf 7248511036)) (node (lf 118209782210711) (lf 101717107974297) (lf 140202699612375) (lf 3227975)) (node (lf 106113677910169) (lf 55531042021381) (lf 8781695141208057757862) (lf 13087473688))) (node (node (node (lf 13221568645) (lf 688195) (lf 13221568645) (lf 13221568645)) (lf 57727649128487) (lf 12396576851988690042896) (lf 1007667)) (node (lf 3288604689) (lf 12953460911) (lf 123159866687688) (lf 1148555360443678942)) (node (lf 155033153003538) (lf 137450900242586) (lf 123710025212121) (lf 3195235)) (node (lf 2886000675) (lf 7896134315035445444742) (lf 128108608659657) (lf 13423050824))) (node (node (node (lf 22541666164741) (lf 123158724870216) (lf 22541666164741) (lf 22541666164741)) (lf 8560081976655523119240) (lf 14698602707) (lf 2023543)) (node (lf 1728659) (lf 1499315) (lf 14698569883) (lf 3211529)) (node (lf 990879889489084556) (lf 35738356260913) (lf 106993846205060452603936802) (lf 12080701492)) (node (lf 6778298403) (lf 8560262142083443769480) (lf 15906726059) (lf 13892911144))) (node (node (node (lf 6198790635083801870468) (lf 14362001492) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315169293) (lf 4353854988144777674774) (lf 16577650871)) (node (lf 47830433718291) (lf 30239992635415) (lf 53332690034775) (lf 3211559)) (node (lf 14966579351) (lf 1153027619828400288) (lf 1062977070778040484) (lf 14362001415)) (node (lf 125906229469349) (lf 1679437) (lf 13503516619794991923246) (lf 123157382692916)))) (node (node (node (node (lf 1335431) (lf 13893107776) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 663631) (lf 15638077617)) (node (lf 1695889) (lf 16040452267) (lf 53332287332377) (lf 69826438225983)) (node (lf 18143619768329) (lf 106115288703145) (lf 8265145767599913156766) (lf 3244363)) (node (lf 106113677893785) (lf 125907840344261) (lf 1908841) (lf 10201235480))) (node (node (node (lf 1613957) (lf 15033172035) (lf 1613957) (lf 1613957)) (lf 468396903785332744) (lf 114912724066449) (lf 549504032302579762)) (node (lf 11879456909) (lf 12953460881) (lf 1794139) (lf 17248821441)) (node (lf 10537361555) (lf 499765) (lf 9445746397716005191888) (lf 3309935)) (node (lf 11208532131) (lf 44535120453701) (lf 128108608430249) (lf 14362574934))) (node (node (node (lf 40134926016521) (lf 688207) (lf 40134926016521) (lf 40134926016521)) (lf 1400875) (lf 51132995625029) (lf 974903)) (node (lf 12147957907) (lf 1466515) (lf 53332555817045) (lf 3211535)) (node (lf 6375612447) (lf 35738289143840) (lf 15772475619) (lf 12886007872)) (node (lf 6778331173) (lf 876623) (lf 7315742821) (lf 125355600674856))) (node (node (node (lf 1207006482650996740) (lf 17046683732) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 486415150853947404) (lf 9076770979996205891734) (lf 1007707)) (node (lf 47832447049751) (lf 531458844581576726) (lf 69825498701855) (lf 3309867)) (node (lf 53328528793625) (lf 680003) (lf 1892455) (lf 15301640199)) (node (lf 1368103) (lf 6241755205) (lf 17114718439) (lf 105565330604086)))) (node (node (node (node (lf 873787397950718084) (lf 125357211287616) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 1712335) (lf 1153052362329948336)) (node (lf 1695919) (lf 4362477615) (lf 6510288969) (lf 572024230268092478)) (node (lf 48380659310600) (lf 833265998702641304) (lf 53332690051153) (lf 3178833)) (node (lf 123708011454621) (lf 918844288368394372) (lf 7047274569) (lf 126454038577176))) (node (node (node (lf 188423) (lf 15435874371) (lf 188423) (lf 188423)) (lf 92919941079177) (lf 14027399313) (lf 2023603)) (node (lf 11879587985) (lf 3557187619) (lf 6376087635) (lf 3195139)) (node (lf 14698111123) (lf 69823350956079) (lf 9445746397715736690848) (lf 3219847)) (node (lf 11476983971) (lf 3246987285079943315464) (lf 15638012073) (lf 17046929534))) (node (node (node (lf 110510650499205) (lf 15033172047) (lf 110510650499205) (lf 110510650499205)) (lf 15771984035) (lf 48384216547396) (lf 7986798679)) (node (lf 12147957893) (lf 3557179428) (lf 6510321741) (lf 3326223)) (node (lf 6375596055) (lf 141300197695665) (lf 59930162274341) (lf 1597575)) (node (lf 3557072901) (lf 1794253) (lf 893029) (lf 105565196386356))) (node (node (node (lf 139271) (lf 139652339056726) (lf 139271) (lf 139271)) (lf 3288719399) (lf 53332287348821) (lf 17114816731)) (node (lf 87421443301523) (lf 828762948696850582) (lf 105785658228184424664121374) (lf 3277119)) (node (lf 53330676293657) (lf 1728707) (lf 61029808136231) (lf 17046683655)) (node (lf 56628003282983) (lf 14027432133) (lf 140203773452463) (lf 12214460470)))) (node (node (node (node (lf 2483134469) (lf 13423370312) (lf 2483134469) (lf 2483134469)) (lf 1384489) (lf 1712209) (lf 974947)) (node (lf 5435957261) (lf 4362477585) (lf 123709622509769) (lf 1153061709118619886)) (node (lf 14563877015) (lf 16778674346) (lf 436900847076180000) (lf 3211615)) (node (lf 123708011454609) (lf 98530627489893313900199942) (lf 7047258153) (lf 12215091254))) (node (node (node (lf 1237127) (lf 13422420040) (lf 1237127) (lf 1237127)) (lf 128104984289445) (lf 6107603027) (lf 1859795)) (node (lf 3422740499) (lf 12282405043) (lf 14832853203) (lf 3285391)) (node (lf 10537361549) (lf 11732417495893667069982) (lf 7181475939) (lf 1278087)) (node (lf 2751766563) (lf 114912455614661) (lf 7449960491) (lf 11274838056))) (node (node (node (lf 92919001391241) (lf 15435874383) (lf 92919001391241) (lf 92919001391241)) (lf 7315267621) (lf 52232641372183) (lf 17114783959)) (node (lf 98966516678788) (lf 101167217918116) (lf 123709890863261) (lf 3277083)) (node (lf 10805829783) (lf 140750441873584) (lf 486444291670442020) (lf 1105999)) (node (lf 99517145063587) (lf 1794243) (lf 130307833233612) (lf 12080242740))) (node (node (node (lf 253959) (lf 126459138850916) (lf 253959) (lf 253959)) (lf 4228243495) (lf 53332287348809) (lf 7315628093)) (node (lf 118208171548823) (lf 1107986675685179542) (lf 123710025195679) (lf 3195205)) (node (lf 10625756967207516225552) (lf 55531042054213) (lf 4353927054535982366758) (lf 98966247473176)) (node (lf 88858040197222780681601030) (lf 14832738501) (lf 16040960177) (lf 123157516910646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2216434848110cd 0x221e4388485108d 0x222624084971089 0x18b41774887910e) (w 0x13b4199888b88c6 0x120c232488d81de 0xbb2447c65b01d6 0x22460fc857b0c56)) (q (w 0x9641f0c3e1002d 0x83c12548938362 0x61404c48958b5a 0x4c41924897832a) (w 0x226e18a83669133 0x1b0600186c30d81 0x1c3a44ec2930699 0xc1e986b90e66))) (q (q (w 0x228615a82d4913f 0x2122451c44708e5 0x1aec35c48a583b2 0x1cdc36746b98006) (w 0x1aee00180870d6e 0xab412680b50c35 0x73c2ad40b58b66 0xd7a454c53d114f)) (q (w 0x79c05a48ab861e 0x22be0bb834e915b 0x1a82458c5d70ab5 0x17c12548b38cc2) (w 0x196444848b5855a 0x22de1bd84569123 0x26245cc1f905d9 0x1f7245dc18b033e)))) (q (q (q (w 0x229245ec7f51142 0x6f431985ff0ace 0x1f7419788bc914b 0x22fe0db821c917b) (w 0xb5245ec8b31179 0x76416948c18656 0x72c16948c3865e 0x262463c32b118b)) (q (w 0x1b0c36b48c98332 0x133434346c3810e 0x212429e88b08daf 0x212c12181bd03ce) (w 0x232e2d988489163 0x15ec0ef853d049a 0x1d6c45881ef043a 0x22c642587f50cb2))) (q (q (w 0x19642bd862b05e1 0x3ac2448110919b 0x2c445883130f12 0x2c615687f502d6) (w 0x211c21c84ab0a6d 0x3ac244811102ee 0x22c2467c845021a 0x22c6156805f0626)) (q (w 0x2c445888cf0f11 0x211415688ab1016 0x4ac19040b18fea 0xd92467c7a71163) (w 0x262468c2ab030e 0x1d6c42080b1119e 0x6f42b340b18c6e 0x180c2ff88cf845a))))) (q (q (q (q (w 0x3543d348d38526 0x3ac46bc78911ab 0x2c43e181f9119a 0x1784350865f108a) (w 0x212c45987f50be6 0x2c645e86a30bde 0xc5446888c906c9 0x16643e148bd8556)) (q (w 0x212c3ad8841117a 0x23262cc884a917b 0x234635185ef0162 0x1fd246cc19b0131) (w 0x1f74195830d1142 0x202c46887c30626 0x17cc2f780b1117a 0x4d419348db8d46))) (q (q (w 0x17c45f83e50132 0x159c12682450802 0xb4c0de88a50ad2 0x1d6c420881f0656) (w 0xe5a452c6370c66 0x15a42b380d70802 0x229245fc63303ce 0x1fd445f87dd056a)) (q (w 0x17b42f9881f0cc2 0xb0416f48a58bde 0x163c45286a0917f 0x202c46d88d10f86) (w 0x164442485f3117a 0x2c435185ef1096 0x229624488448163 0x1a4245ec1f90af5)))) (q (q (q (w 0x32408448d189ca 0x16a42c248db82c6 0x166411648dd8a92 0xcd41a648df83f2) (w 0x1b3c39b870c91c3 0x4e2471c08707a6 0x79c12448e582ca 0x1ef2473c5b50626)) (q (w 0x1f0a474c3110626 0x16c43f448cb9196 0x12940ce812491d7 0x1d94428809891db) (w 0x23c621983c691df 0x1f5a414c829002d 0x1622479c313062a 0x1abc30d48f5874a))) (q (q (w 0x10f422b48f78866 0xfdc1cc48f988f6 0xb7a47dc3c7078a 0x77c16f48fd8586) (w 0x2406151809891ff 0x240e20b8419078d 0x2416151820b0495 0x241e10382c905ed)) (q (w 0x242617b863705fd 0xad416b490b8416 0xdcc1ba83c4921b 0x1a7a488c017121f) (w 0x16442ae49138cc2 0xb2417e49158a7a 0x18c41904917840e 0x1a0a48dc2fb1233)))))) (q (q (q (q (q (w 0x247e335891d8bae 0x24861d2866308dd 0x922491c679064d 0x198417d4925841e) (w 0x24a619a8692924f 0x922495c5490ac9 0x82c04c492d83c2 0x92c0d7824c925f)) (q (w 0x10cc25285389263 0x9cc2dd82509267 0x175c343426b84d6 0x13ac34a45bb865a) (w 0x24de26a8458926b 0x1a8249cc63b08d9 0x14c249dc5010cbe 0xaac1ae493d8866))) (q (q (w 0x25062db824a927f 0x159a4a1c70d07a5 0xe9423949458a9a 0x25263138684928f) (w 0x18624a5c0d50f35 0x1a524a6c5f3054a 0x1a5a4a7c6210c4e 0x115a34bc6990c3a)) (q (w 0x124c34cc2d50c5a 0xee405283b492a3 0x255621e846292a7 0x255e0b284c50a21) (w 0x25662dc85bd0ab1 0xe94490863f0b11 0x2576335868292b7 0x257e1d585af074d)))) (q (q (q (w 0x156a4b0c7370d6d 0xe9423749638a7a 0x1c2c1e949658202 0xa2c04c46b58d6a) (w 0xa9c04c470b816e 0xdec47c4967855e 0x160c31c869e92d3 0x17bc107858492d7)) (q (w 0x176c2a5856492db 0x25c6152809892df 0x25ce357819d0a71 0x160a4bac0fd0131) (w 0x2624bbc5eb0a9e 0x9224bcc161016e 0x1cb437b497b83d2 0x21c1a1897d8da6))) (q (q (w 0x260618888be92ff 0x226e0cc82a91135 0xc824c1c32f05a5 0x58c09c4985858e) (w 0x4e618f831d0cfa 0x261e2ca81f90459 0x26262ad86230d05 0x262e01b803905e1)) (q (w 0x162245cc6591171 0x152433183a50b4e 0x263e08082fc931b 0xe5a46cc18911b1) (w 0x159c2b48401004e 0x15a24c8c1e90492 0x127408949938726 0x1afc388499580a2))))) (q (q (q (q (w 0x1c4638e86bf87a6 0xbe24cbc1cd0465 0x16dc30d4999840e 0x267609082429337) (w 0x159a4cfc29306b9 0xc3417d49a18b52 0x14408b49a38202 0x11624d3c493134b)) (q (w 0x40417d49a986f6 0x122c1bf84589357 0x157431484568917 0x26be0f7822c935b) (w 0x15624d8c10108dd 0x1c3c1e949b38a7a 0x26d632788048e1f 0x1eda4dbc10505f9))) (q (q (w 0x16942b349b981aa 0x26f6201856a9377 0x26fe0f3830f05bd 0x27061c785b10ac9) (w 0xbea4e1c43d08a9 0x271631e86310186 0xd4a4e3c20f05f1 0x14f42bc49c98536)) (q (w 0x1b3e36780869397 0xbba4e6c39d0af9 0x8c24e7c0eb0cb6 0x18b422a49d183de) (w 0xdfc4d949d385ae 0x27560e9890c9367 0x275e07480e50d75 0x11524ecc62508a9)))) (q (q (q (w 0x18fc2c649db89aa 0x277e33d898493bb 0xbc24f0c4250775 0x7bc18049e3856a) (w 0x1c5638a83d293cb 0x14424f3c32b1035 0x27a62378471088e 0x160a485c3091215)) (q (w 0x44a4f5c65d0bde 0x19412549ed81ca 0x27c6075811293df 0xa380c7330e01) (w 0x1a52359c7350d66 0x139c23049f38cd6 0x252416a49f58886 0x27e62e4825893ef))) (q (q (w 0x1fbc459c6791165 0x15244f549fb9036 0x27fe335868493fb 0x23124bdc05d12f5) (w 0x1192500c32f1292 0x18942294a03887a 0x1862503c685140b 0x27da504c41d082e)) (q (w 0x159a505c4cd065e 0x1a8a506c5db0a96 0x2ea351c6a50c62 0xa403a46a580be) (w 0x2406154890080eb 0xb4a507c6790d41 0x284e0e58a11856a 0x28563a185a30eb5))))))) (q (q (q (q (q (q (w 0xf02464c8c90f85 0x1f4250bc37306ea 0x232646485a30b2e 0xf0250cc5e111a1) (w 0x11a250dc3ff07f2 0x1a4a25fc4bf097a 0x170c1f24a1d8bc2 0x287e30c861b080a)) (q (w 0xd82510c20b05f1 0x16cc2b64a238616 0xbe407e892e944b 0x3ec236492f85f6) (w 0x28a63128680944f 0x28ae21e847b08a5 0x140424f89390d41 0x17cc35149398cbe))) (q (q (w 0x22ee29488bb145b 0x1862517c16b06c5 0xe62518c5ab0bde 0x285c50f439986e6) (w 0x287e15a82ec942f 0x28ce155831506b9 0x13861ea83db09c1 0x28d6246847b10e1)) (q (w 0x28de24684950f25 0xc724dac6491369 0x25aa18ec3230c7a 0x117c2be43238bde) (w 0x28e6174846492d7 0x21a369c72d0da5 0x11c24bec34112fa 0x11c251dc663074a)))) (q (q (q (w 0x28aa235c46b0c6a 0xf4476447186f6 0x17d434f48ed807e 0x1b3439a86e0947b) (w 0x5ee043817b147f 0x290633c865f0d4d 0x290e3b484e508d5 0x291628e83af08c1)) (q (w 0x184a51fca3f010d 0x1a7a523c6ab0bde 0xc8431b82cd13f2 0x1aac4b3812b063a) (w 0xd8a524c679054e 0x29241b14a4b8d5e 0x29362f6869e9493 0xb1c01f804105ed))) (q (q (w 0x293e080846a85ef 0x1043bc86610601 0x41c17d4a51807e 0x12543c84a538cce) (w 0x101c03a4a5588f6 0x129449e40758d4a 0x1c3439b8728880f 0xc7a352c3d30bce)) (q (w 0x28a44ed470d8cf6 0x127c297493d89aa 0xb5a514c5010866 0xbea16bc55b0c56) (w 0x19ac3404a57820a 0x296e315855a94b3 0x274e26a848d13a5 0xed252ec37f0ac1))))) (q (q (q (q (w 0x13543404a5f86fe 0x298e0fc822e94c3 0x14d2532c37f0771 0x19ac5304a678d5e) (w 0x29ae2e68a6094d3 0x15aa35bc6b70005 0x3ac1784a6d8c66 0xadc0e886b894df)) (q (w 0x19e43534a718572 0x24ca53ac66114e7 0x258436c4a778d5e 0x1b4c04349618006) (w 0x10f407584628da7 0x198c1d2858294f3 0x29f64ec868494f7 0xd9253fc53d0af5))) (q (q (w 0xfc46d4a818d56 0x255e20d895691b7 0xea24fcc28f13f1 0x10742fc43a986ea) (w 0xe9e1ba83a68bf3 0x14321d5c3750755 0x106c287450d8836 0x144e20d85128a1f)) (q (w 0x11321cac3730729 0x106c288444d86ee 0x221651a88848a23 0x86210ec0410439) (w 0x10410d42198082 0x42601f81088437 0x1a2085c03f0215 0xf40334069807a)))) (q (q (q (w 0x1ae01e806a80cf 0x25e21cbc373072d 0x107438549798836 0x3ce01b80f28e17) (w 0x10a207ac03701e9 0xec1cf4429881e 0xe8601d83a0873f 0x14a1d1c03b0745)) (q (w 0xd402a4053806a 0xe261b5838880ab 0x13da1c6c36b0719 0x104c27a44f78826) (w 0x13e620984f889eb 0xe2a2f3c4150bcd 0x103c213438b86d6 0x17a620a85e8884f))) (q (q (w 0x8022a3c3710a8d 0xdc07842018072 0x7fe01c81fe81e3 0x239a101c0390405) (w 0xc2448248e780ca 0x257e1ba895e920b 0x29da4b1c59112c5 0xb1c48d4a35833a)) (q (w 0x256e331895a9237 0x22a253bc47d14f1 0x243c47d48a98b2a 0x243e23d89c291f7) (w 0x22ea352c4150d49 0x196c44648bb8d5e 0x26460058990911b 0x285a4ebc03713ad)))))) (q (q (q (q (q (w 0xc344974a179412 0x291623f8a44925f 0x21a001c6bd0005 0x1b3404346bd8da2) (w 0x21e36a80868d9b 0x151a1e9c71307a5 0x1cd436645478e4e 0x1b4639b86fe8d9b)) (q (w 0x1ada36ac7370e35 0x1cdc4a146b78e6e 0x151e39b85468dff 0x1ba2383c7330e0d) (w 0x1cb400146e98e66 0x21e39180868007 0x1b221e9c72307a5 0x1bec36546c98df6))) (q (q (w 0x1b7637d86dc8d97 0x1bb2372c6fb0dc9 0x1bec37846ed8df6 0xde61bc80168de3) (w 0x5a1b9c373002d 0xda400b437786ee 0xdd61ba801686d3 0x5a1efc3df002d)) (q (w 0x208c00b46fb8ea6 0x1c6e41280168e27 0x5a391c81f002d 0x20f400b47278f82) (w 0x1cce41a80168e5b 0x5a39ac7a5002d 0x20b400b47379072 0x1e963ed80168ea7)))) (q (q (q (w 0x5a3e0c809002d 0x1e1c00b47db8fe6 0x5e41880168f0f 0xf92009c01307c9) (w 0x541f2400b8016 0xf963ab83e4802b 0xe821cfc36d073d 0xdb41d143a186da)) (q (w 0xe7e208839e8747 0xe8a1d0c4110741 0x1d8438d43a38822 0xea620c83a88e37) (w 0xeaa1d3c419074d 0x1d541b443ab8832 0xdd6021837486d3 0x1c4a37dc0330df5))) (q (q (w 0x1d841f247138ebe 0x1d5e20c895e87cb 0x1c9a391c75b0e45 0x1de439647278e86) (w 0x1cce3b887328e5b 0x1cda39ac73f0e69 0x1da43a947378eea 0x1d4e3b288288e7f)) (q (w 0x1f023b0c7470f49 0x1d2c3ed47658e9e 0x1e1e39d87868f4b 0x29da00bc76d002d) (w 0x1aac52447c18cb6 0x1fce00987528fb7 0x162a09bc13707bd 0xbba2c3c5870c66))))) (q (q (q (q (w 0x4ac18e458b856a 0x246240fc0991013 0x19e419048238c6e 0x20a633c831e904b) (w 0x4de33e81370641 0x20b615b82b90d71 0x20c6098867d1309 0x20d616782cd07bd)) (q (w 0x191241cc2c71245 0x125c3c4483d8a96 0x12743c849198936 0x22943c44923890a) (w 0x19f426548a59246 0x216424d878c8997 0x250e36187249247 0x53c25884f5014e))) (q (q (w 0x27cc1a7834d0d0a 0x1aa430d495f8cd6 0x167c3e64a498872 0x17d42c14a7790f2) (w 0x73c1194a798cba 0x159c20083969507 0x6fc1174a858ad2 0xe0422c4a8783e2)) (q (w 0x2a260f889d688b3 0x2a22545c72109e9 0x543f94a8983ea 0x5400987348fe7) (w 0x2a3e1cd846a951b 0x111c224801506ed 0x2a46235846d0086 0x54009800b0ec9)))) (q (q (q (w 0x4c00587609527 0x110422a4a95802a 0x110407280c0952f 0x2a6e4ee84729533) (w 0x2a760258175022d 0x2a7e27484ef11c5 0xe82550c37f1359 0x24d2551c6bd0e0e)) (q (w 0x108454f49358ca6 0xdfc2ae4aa5884a 0x2aa615f82de954f 0x5400580130f49) (w 0x5dc3d84aab8ff2 0x2a563f08a94955b 0x2abe21386b50e2d 0x2ac619b83390d79))) (q (q (w 0x2ace1cd85e10b05 0x2ad601b80350225 0x2182546c00b1519 0x203c5494ab78b1a) (w 0x1fce00587f29527 0x8b429d81ef0b09 0x169c2b24ab98ab6 0x133c22a4abb871e)) (q (w 0x107c2914abd887e 0x540098726957f 0x18ba560c7c70016 0x1a42561c36f06e2) (w 0x5fa562c4150826 0x53c34a417f947e 0xfbc1c54ac7829a 0x1adc220845508ae)))))))) (q (q (q (q (q (q (q (w 0x2b2636686cf0dfa 0x110407ac96101e9 0x13a425d4961887a 0x13d225dc43f099e) (w 0xdac22b4acb8e3e 0xfbc22b4acd86de 0x2b4637f8acf88aa 0x2b4e02380210465)) (q (w 0x2b5620784130a45 0x2b5e1bb83790c89 0x2b6601b80350229 0x147a56dc5450af9) (w 0x1441174add899e 0x34406c878695bf 0x8b400d823095c3 0x2b960aa811095c7))) (q (q (w 0x2b9e15f830305bd 0x1c3a574c1c30ab5 0xcec3674aeb905a 0x5dc1a94aed867a) (w 0x2bc6149836295df 0x2552579c4330a69 0x10c429a4af58c9a 0x2be614e823295ef)) (q (w 0x8c23f9c8510fe5 0xc0c17c49e593ca 0x2bf63308afb857e 0x38e24a80e30221) (w 0x2bfe11981a50461 0xe5a580c16d069d 0x15342b54b038b62 0x2c1e0b986bc960b)))) (q (q (q (w 0x2c261768a8905dd 0x2c2e0df81f10459 0x1ae44cbc047132d 0xc0c1b04b0d9616) (w 0x251e3318946961f 0x238a588c4470c89 0x2c4e42d88330ede 0x2c5655a8acd11c5)) (q (w 0x2c5e2a485a70acd 0x173433f89a90ad5 0x2ba62a08ae88cff 0x114a4c5c98b0e91) (w 0x147258cc36f06d6 0xeea58dc40f0826 0x36400b4b1d80a2 0x136a58fc7b101a2))) (q (q (w 0x127442147118e22 0x2c8e02883b89643 0x2c960b780e90229 0xa84593c17306a5) (w 0x1dac41788e29653 0x1ddc41d88e29657 0x2cbe21f8452965b 0x26b2598c0a7022d)) (q (w 0x1612599c38703aa 0x2cd63328551042a 0xcdc1a64b378b56 0xce41a74b398532) (w 0x2cee59c88e302da 0x44259ec29b15dd 0xba41184b3f81d2 0x2d0e26a89fe9683))))) (q (q (q (q (w 0x2d1639e87a311c5 0x150638785410d71 0x269a5a3c6290af9 0x1a925a4c9950296) (w 0x9ec1164b4b84f6 0x11043174b4d8502 0x3640688752969f 0x2d4e29f88a696a3)) (q (w 0x1cda59dcb291675 0x1a125aac7b501a2 0xe944384b5789aa 0x127c29c4b59908e) (w 0x213443b8b5b8866 0x215c5954b5d90fa 0x2d7e2f086909657 0x28663248a190c21))) (q (q (w 0x1c525b0c3bf0c21 0x1b0c2ec85d309a6 0x2d9621e89da96c7 0x270a5b3c5bd0c5d) (w 0x112449049c388fa 0x3643914b69820a 0x3643d24b6b8f4e 0x3645aa4b6d8f3e)) (q (w 0x134c3424b558f6a 0x2d6e3578b5a96df 0x2dc62ac862908a5 0x229a5b9c2910431) (w 0x2acc3484b758bae 0x1a42559c65308c2 0x1a525bbc65309d6 0x19ac5bcc3350caa)))) (q (q (q (w 0x2df60fc823096f7 0x1aa45bfc6611499 0x3ac1794b818cf6 0xaec15e86b69707) (w 0xb241658372970b 0x2e2612b81ba970f 0x2e2e15f830705f9 0x25d25a9c5d116a5)) (q (w 0xc2c17c82fb042e 0x2e36313869292eb 0x4225c7c4330791 0xb1c17d4b9182be) (w 0xad419a82ee9727 0x25c61568970972b 0xc825cbc1b704b1 0x2e5a5ccc2cf025e))) (q (q (w 0x1c141cf4b97851a 0x1b6c0794b9b8d6e 0xbc4176800302aa 0x2e760b8834e8007) (w 0x1441de4b9f8666 0x2e8e2a485889743 0x2e961c586c10e05 0x17e25d3c031072d)) (q (w 0xa2e30d86110516 0x120c4e7862d08c5 0x19cc348448381d6 0x2eae31485789753) (w 0x238a5d6c0e108d5 0x2fc0784baf8ce6 0x2ece21e84609763 0x15925d7c671175d)))))) (q (q (q (q (q (w 0x190c5294ba7974e 0xe624f4c46f13d2 0x30c0844a5387fe 0x2ed6237846902ce) (w 0xb2433282150601 0x2ee6196834c976f 0x2eee31f86331361 0x1a125dec6230d01)) (q (w 0x10ec4ed4bbf899a 0x2f0e0f7857e9783 0x2f16011802d0491 0x29c616c8a7105a9) (w 0x2f1e19b833911c5 0x249a5e4c1ef0b01 0x1a7c351863d02ce 0xb4a5e5c9670c06))) (q (q (w 0x20b416a4bcd94b6 0x11925e8c6bd179f 0x188c2ac4bd3873a 0xa840bc835297ab) (w 0x2f660bc88e297af 0xd341a98b9f0662 0x2f760b5835c97b7 0x1c3a5efc4b10d49)) (q (w 0x1a1434183f309a2 0x2f8e337868497c3 0x2f8c5ed4be589a2 0xcd432a8a1e97c7) (w 0x2fa61f488e297cf 0x3ac5f5c39d1405 0x70c44f4bed8cb2 0x18b42324bef8b9e)))) (q (q (q (w 0x2fce5c286ce97e3 0x123e24784d50a3d 0x18b41784bf582ee 0x3ac243839d08ca) (w 0x8840894bf78cb2 0x7d40f886ba97f3 0x2ff638f84f697f7 0x238a5ffc39d08cd)) (q (w 0x1a1c336866f0bb2 0x174c3414c018d0a 0x135c38a8c038cda 0xccc3618c0109a2) (w 0xe742304c018662 0x301e0fc857e980b 0x148a604cb4708c1 0x1a7a605c0a50142))) (q (q (w 0x2f6a606c5ef0cba 0x2f8a607c4d109ae 0x1a14343866d0bb2 0x1a725f1cc03181e) (w 0x1a0a607c5010d52 0x16944fe4bd597aa 0x26345b98a7a93fb 0x60c04c4c118a92)) (q (w 0x17ac2a785849827 0xaac1878244982b 0x17ac2a78a7a982f 0x304e0c98c129833) (w 0x115a0e4c1c90d71 0xc3417c4c1b8922 0x15ea60ec20f0cca 0x27ca60fc27b04ee))))) (q (q (q (q (w 0xc344924c21866a 0x308e2fb869e924b 0x1a0a4bac66512e9 0x175c4c18c258c4e) (w 0x19746114c2783b2 0x26407e82fe9847 0xbfe18a82a90546 0x15622a0c53f0a81)) (q (w 0xb5a614c4570c52 0x30ae2eb82d783b2 0x30b633685cf0d05 0x1a02617c6ab06bd) (w 0x2fe41784c3193b2 0x11a4250810897f3 0x1cfc280865f08e6 0x4c00a837706ea))) (q (q (w 0x197c4514c3387ca 0xf7c39f8375007e 0x23f60f188fc986b 0x2c4261bc4091379) (w 0x2d5a588c6770cbe 0x276c61886250cfe 0x126408b4c3989aa 0x1eac546449980a2)) (q (w 0x2a3616083208f57 0x7a40f083750b11 0xb2c4db4c3b8a92 0x9140598248936f) (w 0x30f616483748167 0x492013c0270731 0x1ac0924c3f8046 0xb2410a82fc80d7)))) (q (q (q (w 0x13f433b86a09883 0x42e0b1810a9887 0x9320b1c1770931 0x11f4409449980c6) (w 0x107420d869c988b 0x31262778694988f 0x1e82625c5f30d3d 0xe941e24c4d81a2)) (q (w 0x3146609835c989f 0x247a629c4010731 0x3443d94c55865a 0x3643b24c578e66) (w 0x23fe16188fe98b3 0x93262dc4010c35 0x317e02e8c5d83d2 0x194419b85e50d25))) (q (q (w 0x16040d381fe98c3 0x173c2f185c10dd2 0x194433588e30d7a 0x32408541a78a7a) (w 0x1741c983c28193 0x2d1e5a384648217 0x92a631c2c91331 0x20e2632c245004a)) (q (w 0x10417e48398192 0x7941bb4c67807e 0x19e434f4c6983be 0x1ecc06c8c5698d7) (w 0x31b6335869098af 0x27321cbc02f072d 0x31be2c989cd8a7a 0x11ca638c4250a45))))))) (q (q (q (q (q (q (w 0x15a2639c449020a 0x8242c24c7586f6 0x152410e4c778aa2 0xbc12685690512) (w 0x31e60048023178a 0x288263dc64308d1 0x1a44824c7d858e 0x10c1d34069811a)) (q (w 0x1a40128244874f 0x96482820b0546 0x14ec31488b70ad1 0xa8e1bd83b480d3) (w 0x159245bc5a91745 0x18cc4e34ba38b6a 0x16d44bd4c7f8c82 0x16bc63f88f492f7))) (q (q (w 0x32247ac665041e 0xb1c17c4c7f8cce 0x320e15484989903 0x32161078665116d) (w 0x1192643c6330acd 0x1c09b4bab9756 0x156a09bc2cf0022 0x27da644c53d0b26)) (q (w 0x1cb2645c4d50656 0x323643280150026 0x1aee02780490d75 0x21325fbc1f917ed) (w 0x3443964c8f873a 0x14f42c98aa69923 0x12c0238bf2954f 0x324e0db821a97e7)))) (q (q (q (w 0x323264ac4a5171d 0xea2646c8650016 0x10c1d543a98086 0x1d5e02187568757) (w 0x2b8253cc54f14f1 0x16ac60c4ae181aa 0x31ce3338c729833 0x2bd24dbc667136d)) (q (w 0x17744e04af588f6 0x2aee2a48aba9383 0x2e2225dc6730975 0x15244dd4b89859a) (w 0x26c633389b09377 0x312a607c65f181d 0x16d462f4c978d56 0x42e2da810a98bf))) (q (q (w 0x2a624d9c5931365 0x19bc5b74a99857a 0x30462d38c1096df 0x2fb2191c65d0645) (w 0xc240124bed88f2 0x30ee2d48c3a804b 0x26424b2c4a312c9 0x1ea45a2497b92f6)) (q (w 0x2cb64318b2c9323 0x31324b0c03712c1 0xc2447a4b45865a 0x2eae32b8baa91eb) (w 0x1a4254fc413153d 0x196c5c14c4d8ca6 0x120e32d84829707 0x222a5fdc03917f5))))) (q (q (q (q (w 0x104c552488b8cb6 0x2fce01a8bf2954b 0x2f2a64cc47716c9 0xd1c6004bcb8c1a) (w 0x2b265668ac8868f 0x300620c841d0b0d 0x4da2a9c5531711 0x199c4b24137801a)) (q (w 0x25861b7896092cb 0x132a5c4c6611795 0x19545ca4bcb8262 0x2a0e2d08a82972b) (w 0x29d264dc94f1171 0x28fc0be4c9d89ca 0x327e18582fa947f 0x15444898c230431))) (q (q (w 0x19742c385830c72 0x7440e086b89227 0x308e19582d88383 0x2dd2650c4d70d0d) (w 0xcd44004ca38b2a 0x11245134ca59102 0x329e2668a58944f 0xc82386c5c70e19)) (q (w 0xc72654c67d0262 0x19fc40041418282 0x20144ff8a590bae 0xffc5814cab892a) (w 0x32aa581c56b0ace 0x1e940dc81b10fb6 0x35406887fb0f02 0x13343a587f901b2)))) (q (q (q (w 0x1f520a0c1410286 0xc720a0c1411416 0x19d4526414384aa 0x32b631c86a0949b) (w 0x19ec12ac255063d 0x32c62eb8800995f 0x452659c0870e5d 0x1a4265ac1750096)) (q (w 0x259a65bc6950506 0x1aac1af83610306 0x1d2c3fc87da9973 0x4ac4b3835c9977) (w 0x175c0e78272997b 0x9cc19787d484e7 0x6c42b68801117e 0x1eec1ec840304b2))) (q (q (w 0x1834036802900e6 0xa4c15582a70c12 0xd741b08147063a 0x5043a587f9197a) (w 0x32f61978c2684e7 0x13941cd84610ff9 0x10cc2d583c316b6 0xdfc35787f515e6)) (q (w 0x200c3ff837b089e 0x29644548a61135a 0x12544da859f039e 0x19c3fd87810f76) (w 0x1f5406c80d5061e 0x50433585d7197a 0x1fe43a587db100a 0x15340d8856a889f)))))) (q (q (q (q (q (w 0xf64201840904b2 0x207c0a3802900e6 0x10264b382a70256 0xc7403981b11379) (w 0x26b62a68009028e 0x182e205860b0ac9 0x182c1bd89370ff5 0x2aac4e087f5092e)) (q (w 0x264129831f0cf6 0x26b409f812b0262 0x1534166874b0ff2 0x2aac0988146827f) (w 0x4fc2ed85dd00e6 0x29843fd413f8012 0x289418b460b8b9a 0x2db4069802d005e))) (q (q (w 0x13544fb49ad8f4a 0x1fec512c32f137b 0x182c4d680d10faa 0xd8c35787ff027e) (w 0x19ac22788010812 0x1d2c3fc87db100a 0xc5a09fc2730282 0xc5a0a0c0cd01a2)) (q (w 0x5043d28b6d01a6 0x9ce01480728283 0x10261bf84911851 0x17344ae444f8b3a) (w 0x2f840eb882c8c17 0x30a61578362935b 0x300c4d64cbf827e 0x1ffc4d6c2d505b2)))) (q (q (q (w 0x20143358cbf0d5e 0x1fc43ea832f1976 0x292a65dc7f70e92 0x15344004a4b855e) (w 0x13545308cab0bae 0x1a243358a4b0ffe 0x292c3ed88049497 0xb743d287fb0f02)) (q (w 0x32ec06c80d501a2 0x292e09f874b0ff2 0x1fec47e8cb114c1 0x32ae06c80d10f4a) (w 0x1f544d6c32f1359 0x1fdc3a487f11956 0x1abc655c7ff0cd6 0x292c65c8367100a))) (q (q (w 0x4fc157874b0ff2 0x292e2eb8a60827f 0x247a658c32f12b9 0x4ec09f4cb9865e) (w 0x32ee1d484728277 0xfee30c83fb0c25 0xb5265fc679192d 0xb043ea8cc1865e)) (q (w 0x2002661c3210566 0xb4461583170b66 0xc3c0a04cc58b1e 0x2aac1fd8cc50faa) (w 0x63c1ac8cc30cfa 0xc7412989f90286 0x304c09d818312ce 0x32ac3a587f9027e))))) (q (q (q (q (w 0x4ec4118cbf100a 0x65c3fc874b1826 0x18f464b413b827e 0xb7c1618b6c827f) (w 0x50e21d84548283 0x15fc314868f08c1 0x196c24288b90afa 0xd662cd81f9073a)) (q (w 0x1a0a4f0c04f13c1 0xcac3f7461d8c3a 0x18ac30f82ec96db 0x10f407584649957) (w 0x1f242cf886a9987 0x331e1958b42998b 0xbae179862105d5 0xbce3f4859f0f71))) (q (q (w 0x2192664c4d50d0d 0x63c3d54ccb92ba 0x33361ed83dd07aa 0x2a6a667c63f08e5) (w 0x19746234a9b8cc6 0x33465308850988f 0x36438d4cd38cd6 0x216266ac147025e)) (q (w 0xbc2668c6af19a2 0x1a8a66bc2bd01ca 0x219266cc41b083a 0x309416a4cdb8d46) (w 0x334c42c4c258656 0x1aac357886519a7 0x337e26a885099bb 0x14d266ec5cd19b9)))) (q (q (q (w 0x1a0426687ab032e 0xf7420b841b07aa 0x2822670c66b07b6 0x334a671c5b30556) (w 0x33644328cd399c2 0x339e0ec896299cb 0xb7a600c5ad1801 0xc145544ce9860a)) (q (w 0x10744ae8cda99d7 0x203c676c32d0836 0x1b3a677c5cd19c6 0x2f8c37f8297053e) (w 0x1fe444684d719e3 0x198442c888510aa 0x219433786a90cbe 0x1a1c4ae86831806))) (q (q (w 0x1734410875d081a 0x1f82446c32d19de 0x33744074cf39962 0x305a446ccef111a) (w 0x33cc66ec5b303ce 0x173467186ab10ca 0x219433486a699df 0x106c20e895d0d06)) (q (w 0x203c196888d0b9a 0xf741ea85df19de 0x33be2e68cec911b 0x33bc4078ce30bbd) (w 0x32c2671c3dd07aa 0x1aac4328cef8b9a 0x79c18788be99e7 0x177c67987e119eb))))))))) (q (q (q (q (q (q (q (q (w 0x238a679c3dd07aa 0x2f6c1988cf7853e 0x135c3fc82ed173e 0x19bc354885914ea) (w 0x300c34388650c4e 0xcb430e895d0d06 0x1d74206841b083a 0x187640785cd1042)) (q (w 0x1872481c0651205 0x22346718cf303de 0x29d4432461d8f8e 0x223620d841d0cd6) (w 0xc7a53ac6ab19b1 0x58c3c64ce38582 0x33ce195895c82c7 0x23f401680d10e35))) (q (q (w 0x1f843d5830315ce 0xf6c1ee83d5065e 0x19ac6688cd299f3 0x334453a886499a3) (w 0x22345f187f899a3 0x103435488590d06 0xcb414d88210eba 0xac41968a091996)) (q (w 0x25c0478cd1101e 0x187630e821f0b9a 0x1f82504c0d50f19 0x192466d4ccb95ce) (w 0x203a668c41b083a 0x18743028ced19ca 0x63c1b046058b9a 0xf6c1ee83d50f56)))) (q (q (q (w 0x13ac5ee851e8c3b 0x199c0808b9297bb 0xd7266dc30b19a7 0xc2c3068ccd999a) (w 0x1834185861c8c1b 0x6f40e58cca8c1b 0x16c442080510466 0xa4c67085d710ba)) (q (w 0x163c3578cd910ca 0x1abc30b860d0f1a 0x187620b8605083a 0x2baa665c49510a1) (w 0x231460184d109ae 0x1d74206832f1402 0x72c4e94cd99042 0x2172672c85113a7))) (q (q (w 0x30c434285d719f2 0x1e34665888d09aa 0x183430e885910a2 0xcbc16c460d901e) (w 0x2a6a665c1cb0c3b 0xbbc43081ef01c2 0x106c20e88b905da 0x1443c64a9b8832)) (q (w 0x1f842d889811082 0x6f40e781cb10ba 0xa4c2c7822d0462 0x33e606a87aa99db) (w 0x2a0c02887e10f1a 0x16ac42e88411856 0x33b40fc88610b4a 0xf6c1ee83d50526))))) (q (q (q (q (w 0xc446664cfb8b1e 0x106c2568468999b 0x32644284cfd8832 0x18fc67e8cff90aa) (w 0x145420c841d0b1a 0x33f43318cfe99fb 0x27543f04ccd999a 0x16942d5885d199a)) (q (w 0x33ec0f781f910c2 0x2756407860d0ff2 0x33e2666c45d0af9 0x1f841ed83dd07aa) (w 0x2fcc0894ce599ca 0xbc4175833b067a 0x275a67dc821081a 0x2a74410840d037e))) (q (q (w 0x33ec19d8cfd839a 0x33fe4078a7510ca 0x2174680c5d712c5 0x16ac2d88d0390c2) (w 0x33fc11780511082 0x163c32785151246 0x33943c6860d0ff2 0x2fcc67e822e99ff)) (q (w 0x3a42c78821081a 0x16ac028884099fb 0x179413d88610462 0x33fc3498a9b19fa) (w 0x14544918cfb10aa 0x21943358ce50f1a 0x18343fc864f14ea 0x33ec075858f101e)))) (q (q (q (w 0x2754672878d1246 0x193c4078a7510ca 0x248e28a860d0ff2 0x169443081f919d9) (w 0x338443249d58ff2 0x73c4c38861188e 0x1fe44ea885d0bae 0x2ada4c3c2930d5e)) (q (w 0x106420e81ef03f2 0x261c67686310c72 0x216435786170ff2 0x105c20e860d1246) (w 0x122a306c80f0c0a 0x2164245c85109aa 0x217442086170d5e 0x1f1c2d985b70556))) (q (q (w 0x105c20e880f0c1a 0x3540b1460d8c0a 0xf6c1ee83d50f56 0x16cc2d887c71082) (w 0xbaa0b1cc5510ba 0x58c306492383f2 0x2174245884082c7 0x2172245c5b30b6e)) (q (w 0x218447189fd0baa 0xd3445c81790532 0x1d7420c840d069e 0x1b0a14ccb9f1042) (w 0xa84361441982f2 0xa645ed87150662 0x2524337866d07e2 0x13545ab8a070d0e)))))) (q (q (q (q (q (w 0x1fe45cf8851091a 0x1f1c410875d081a 0x58c432848b065a 0x2d5c42841638c1a) (w 0x18341968163111a 0x107435486a282c7 0x2cec50442998836 0x214426987ab1806)) (q (w 0x1a141f9829910ca 0xf6c1ee83d50d06 0x2164410875d081a 0x1aa4432448b911a) (w 0x21724a4c64919a2 0x122c3e385b3123a 0x58c306832d111a 0x2b1c05388e28917))) (q (q (w 0x16e413d83f30962 0x1a4c4ae89ff069e 0x19ac19a88e10d2a 0x1d74206829910ca) (w 0x122c3fc832d1042 0x18340b188591292 0x45c00d82d882c7 0x8cc19c86ba8037)) (q (w 0xa6c15b82b91772 0x210459c81cb118a 0x21742d985b10f8e 0x103414c8c2710ca) (w 0xcac2c788210eba 0x33640248232822f 0x1f1c42081cb0536 0x309c42e85b30b62)))) (q (q (q (w 0x45c42c832b0b1e 0x45e30681630fc2 0x1f820b1c6671355 0x188c2bd429999f2) (w 0x2cd447e8d028917 0x33c06b81bd0e36 0x107415f830705be 0x1aee0e582d88c1b)) (q (w 0x203c1968cdf13ed 0x216466587c70556 0x1c6c30687e08e37 0x1c6e07c82fc8c1b) (w 0x1d74206832d17c5 0x223642c82931042 0x203c1558ce50f8d 0x216430687f9111a))) (q (q (w 0x105c30281170c2a 0x240c158460d883a 0x11d442884911082 0x1abc30a8097011e) (w 0x107420b86050c22 0x13340b58530911b 0x105c20d89ff06a6 0x106c19582988837)) (q (w 0xa4c1ed83dd07aa 0x300214cc865101e 0x165c1dd441b841e 0x2a420d8861073a) (w 0xcdc3fc88e30142 0x2b1c5dc88e11806 0x27fc1a984d909a6 0x19ac410875d081a))))) (q (q (q (q (w 0x181430a8293065a 0x2104428841d082e 0x185404b82b08837 0x181430886af011e) (w 0x215420d841d082e 0x223414c84a1094a 0x2524354880f10ca 0x184430a860d0d5e)) (q (w 0x107420b8605022e 0x238c2698850812f 0x257460183370bb2 0xd4c0b9816d1772) (w 0x203c432832d13fe 0x1d7420686af0d52 0x184430a82931042 0x107420b8605022e))) (q (q (w 0xd4a14cc0970f1a 0x10361498177065a 0x217447e827319a9 0x21442708a610bae) (w 0x332c3f0866b0f56 0xd5c35587c710ca 0x103440782ab06b6 0xf6c04783dd07aa)) (q (w 0x185414c88590f1a 0x105c30281170c22 0x119a047c097083a 0x6dc10c409781c2) (w 0xc2c0c7835c822f 0xbe463f890884e7 0xd6e07686b68533 0x268a1eac707073d)))) (q (q (q (w 0x148a1edc667058e 0x2f2a1eec51f07d6 0x130c32243eb888e 0x105e19587a0881b) (w 0x15c1c8842f0791 0x1741c88c4e80af 0x106e19588188723 0x26220ec08f112d)) (q (w 0x23c46c4099811e 0x130e0478966885f 0x1f6a270c08f125d 0x23c45d4605811e) (w 0x5604780148c1b 0x2a423aec08f103d 0x23c009478d811e 0x2e047800a8027))) (q (q (w 0x25d23e3c08f12e1 0x23c60947db811e 0x1fe60478b888fc3 0x30ca407c08f13d1) (w 0x23c17f481f811e 0x20860478c5085ff 0x159a047c08f1201 0x12c427c48418b9a)) (q (w 0x17bc2c248518a4a 0x8660d7821890ab 0x45242cc1ef1211 0x17cc04c485d82aa) (w 0x1a8434f850b10c3 0x223600a872290cb 0x27aa44bc5cd1375 0x16ac30848bb8b56))))))) (q (q (q (q (q (q (w 0x85417c48d98bde 0x240e2f78c0e9203 0x24761578437142d 0xe942f785ab1225) (w 0x153432249138d56 0x540058736925f 0x109c28e49498026 0x259e00581ec884f)) (q (w 0x25c62d1859f1091 0x25d643d891310e1 0x4c0058015002d 0x4c00a873e930f) (w 0x127c29b49a38016 0x18863108cc093ab 0x24ea4f4c6ad1275 0xb2c61e4a098cf2))) (q (q (w 0x2a46224864494eb 0x2a6e1078a75116d 0x20f255bc2c70601 0x319453a483d8cea) (w 0x2cd6320820f0b12 0x320259dc13b0f3d 0xaac1af4b898082 0xc24600c6ab17c7)) (q (w 0x304e1958810981f 0x161a619c32b1025 0x161261ec5ad0bde 0x2c823abc58d0eae) (w 0x3343b24b21892a 0x2d2e2dc8b4a988f 0x2f124bdc5a912f5 0x2625e2c30d041e)))) (q (q (q (w 0x81c496406180c2 0x138663384e0925b 0x1d5a627c2150b11 0x1f1c44a45f78bee) (w 0x31461c78014912b 0x1cca40fc00b103d 0x31960058013002a 0x1e1a0c6c18d0131)) (q (w 0x141c1f54c678026 0x19dc283869c87d7 0x6640c3809898ff 0x28f633a8a3c8333) (w 0x242217fc20f05fd 0xbf2668c30d041e 0x33664078cd594ea 0x83c5e28cd5116d))) (q (q (w 0x2f1466c48b7861a 0x15c0054bc58b5a 0x85428583770132 0x29e42238041042e) (w 0x2da42d3898d1476 0x15e08083a512ca 0x2da6005801518cd 0x15a633c02f0ad1)) (q (w 0x25ec54d40578946 0x14a4bdc641041e 0x313a54dc3b912a6 0x34c3a94c4f8aa2) (w 0x34c39f4cd5819a 0x1a943484cd9819a 0x2d0c3e44cdf996e 0x33960b8851e99c3))))) (q (q (q (q (w 0x3102676c32b0f71 0x331c3b04c418cca 0x3340698c4119f3 0x33ee25381010246) (w 0x33ec3f689d30fa5 0x47c6208cd499f7 0xca435d4cfd8246 0x33ee67d8cfc99ff)) (q (w 0x134426b85b919bd 0x16e43524cfd92ba 0x1eb2681c4d109ae 0x105c3db8d059686) (w 0x1c3a67dccfb0f3a 0x24d455e8acf0ce2 0x1d9a567c43d0692 0x341e01b803b1406))) (q (q (w 0x2eca551c4111545 0x2fc16a4d0989d6 0xce45ce4d0b81e2 0x33cc6818c6c973b) (w 0x1f242758b3913fe 0x340e5a18867104e 0x340c686c9bd10dd 0x33ec251856f0656)) (q (w 0xce45d8862e9a07 0x19c45bb89350b7a 0xf7426786fe9763 0x2ce455144cf8a3e) (w 0x133c0b88179159e 0x1c2438386dd1762 0x342457a83a10e0a 0x1f943f184eb087a)))) (q (q (q (w 0x1f643ef87ed0f72 0xeb42518d030e8a 0x11d4170810d19f6 0xcac3f344cf8ade) (w 0x1f9c35d87cc959f 0x133e2678acf959e 0x2ec6267832f0fad 0x20545d88b431035)) (q (w 0x18b416a4bb1899e 0x133c5d8881099f7 0x83c3328c80899f 0x1d5a267c4cf061a) (w 0x1a442f082f90c82 0x1d5e275820f0cca 0x133a5d8c0d30ec1 0x38457a4d0381aa))) (q (q (w 0x33c06b87349a1f 0xc1c689cc411a23 0x2bd2267cd03099e 0x1eb43d78d0389d6) (w 0x133e08f84ce9a2b 0x345e06780d70ec9 0xc0418f828d0435 0xca414d834c9a33)) (q (w 0xc040db831e9a37 0x18601e80609a3b 0x347e484828d063d 0x119a690c29f06a5) (w 0x1e9a691c0370076 0x349e3da8d25873a 0x28fa68ccd1d1a31 0xce41198d298142)))))) (q (q (q (q (q (w 0x346c0e589c91672 0x18ba695c3290536 0x26f2696cb770ae6 0x34c66638d2f93ce) (w 0x13446018bd91391 0x27fc59c8b9d09ae 0x213c3b188271826 0x34c6698886f17b3)) (q (w 0x178c37f86d91a15 0x2ddc26b84d108c6 0x27fc2758cfb173a 0x213c4138c130cd6) (w 0x118267dc86d10ce 0xdb41b7882b09d6 0x33b66768ce09a17 0x147a698cd310fa6))) (q (q (w 0x11ca699c9f30692 0x135469984e51782 0x128c3f183a91686 0x2f0623a86670202) (w 0x2f043f28c990fc5 0x2f062678d310fda 0xd341a782a1147d 0x1dac2cc8d2a9a63)) (q (w 0x21ec695c10d10ae 0x2f043f3887d0f9a 0x2a40bd4bc1899e 0x32dc28f851d158e) (w 0xcbc5a188109a6b 0x1f5c40d88151a6f 0xa346494bc19782 0x34e620d8b429927)))) (q (q (q (w 0x34ce5a184d51a65 0x1ebc18382bf1355 0x199c3d749ab81aa 0x24224d5c0d51356) (w 0x33c06b8735035e 0x35418382bf05be 0x26ac2758af501c2 0x3543d749ab9782)) (q (w 0x34f606a87ac9a77 0x34f269fc519069d 0x1ec24d5cbc11356 0x26ac5e08d4181aa) (w 0x7ac0f180169357 0x351606a87a09a87 0x26ae4d589b91781 0x2f064d583db094d))) (q (q (w 0x1e7420bc4171a09 0x33e60698cf89a0b 0x33e20c0c1810319 0x3344d5830d120e) (w 0x3526663879c9a8f 0x351a6a5ccc70fc9 0x35246a584eb1a1e 0x33525e0cbc10946)) (q (w 0x1eb41868667122e 0x343e5e089ab094e 0x16dc0bc8abf0c21 0x17842f185cd11c6) (w 0x31b46308b9d12ba 0x19ac4ff84d709a2 0x1d8c4138c1309d6 0x1f8c433886d109e))))) (q (q (q (q (w 0x31c255fc4750946 0x13442f188e302f2 0x31b46308b9d09ae 0x2114335832b13fe) (w 0x2302638c8530ece 0x342c63884630c5a 0x27fc67e8c6c98e3 0x342c638841b0cd6)) (q (w 0x1f745ff87e498e3 0x2a7a5ffcc710fd6 0xd4c630829f1806 0x1a0c4ff83f30a32) (w 0x1d9c415866b0656 0x2ffc27588750fca 0x343c070810117ff 0x133c23a86b1157e))) (q (q (w 0x311a55fcbc11356 0x26ac186890701a6 0x21642be4bc1957e 0x1e8242cc4610c52) (w 0x204a5e0cabf1782 0x384080881115ea 0x1e825e0cabf1782 0x11cc639837701a6)) (q (w 0x40425189170752 0x139427588130cce 0x133c55f874f1782 0x3442267c9ab061a) (w 0x26ac06a830d11fe 0x79439f44cf899e 0x7943a94abf83be 0x7943b24bc183be)))) (q (q (q (w 0x33400b4c4783be 0x33f63d88c7181a6 0x1b9c0ff4d0f922e 0xc344834d478d6e) (w 0x307a6a7ccfd1a9b 0x317c51f88790a7a 0xd3c1a68293014e 0x317a6a8c76b10ae)) (q (w 0xae46a34d538f8e 0x14f4317857b056e 0x1a3c3468d5310f2 0x87c00c8d51066e) (w 0x1a363b6876b105e 0xd340538297147d 0x6c418f4d47869e 0x35443e382429aa3))) (q (q (w 0x5c1038c630c62 0xc34170810d0d1a 0x1a3616388150eda 0x133c4d5811f1a9d) (w 0x353e06b8016899f 0x1cb2699c4eb1a65 0x47c06980cd120e 0x133c4d5830d0f6e)) (q (w 0x26ae39485e8899f 0x27224dcc9b90fd9 0x29d44d84d518652 0x13a456e4d538c86) (w 0x34661638d1895bb 0x1ef26aac32d1685 0xc1c6aa87d71996 0x356605585229aaf)))))))) (q (q (q (q (q (q (q (w 0x178c471817906a6 0x13446308c6d173a 0x13ac24089ff09ae 0x33fc3e44d5b8cd6) (w 0x355c18387e31aae 0x33ea6abcd571022 0x33ee2b78885198e 0x1f8a6aecc990fc9)) (q (w 0x34cc3d74d5f9a7a 0x22146af8d5d01aa 0xb840868cd319f6 0x14f46514cd39aae) (w 0x351466587d69947 0x1f9a669ccd30f7a 0x1f346958cfb9a82 0x21b2669ccd3102a))) (q (q (w 0x331c5ec4d2b9a72 0x34ce6aa87e297b3 0x31041ba4bd997b2 0x34e63328101101e) (w 0x34e468a80e11a25 0x33c06a80d70f6a 0x334c2678bd9060e 0x334c4a58ced19a7)) (q (w 0x344e263844c99a7 0x1f5c68ac32f1685 0x302c1184d3999a6 0x334c69c88109aaf) (w 0x357606b83749a73 0x135469a4d61819e 0x351469c4d358cd6 0x2b3c40a4cd399a6)))) (q (q (q (w 0x2b3e6698d4119a6 0xf1a407c101101d 0x25c42c4cd3886e 0x21662cb839d012f) (w 0x16d449680d31221 0x34e61868065019a 0x203c48b80d306e9 0xbea6b1c30d0202)) (q (w 0x24445c38d6581f2 0x16d449683c50726 0x25a488c065061a 0x16445c3c39d09d6) (w 0x49468f818c9acf 0x63631886371162 0x23e2458c597170d 0x347e4258b8786fe))) (q (q (w 0x25a6b4c86d10ea 0x25e3d38d270b2e 0x2f12693c0cd1ac5 0x83c332830d0202) (w 0x16a461d8924978b 0x1d5a492c20f0cca 0x1d5e27584630c4a 0x341261dc0fd1129)) (q (w 0x2b3c26786671a4e 0x352e6a588669a0b 0x33466accf919a9 0x358e186891719f3) (w 0x119c19584111ab5 0x342c6918d6301c2 0x34cc6a584eb1a56 0x632699cd05159e))))) (q (q (q (q (w 0xc342678cf9001e 0x356a0c6cd33159e 0x2bd4691884f1826 0x33e62758d2b1a16) (w 0x38467c8af50fc5 0x34146a584eb031a 0x3344838cd4831b 0x6340328bff01c2)) (q (w 0x22146828acf061a 0x105c3f1418d9a0a 0x1d5a0c6c18d1a92 0x22146a58cd101c2) (w 0x133c0c68bc5061a 0x199c693418d959e 0x12042758d34882f 0x43420b88131022))) (q (q (w 0x1d344068acf099e 0x31c20c6c18d0f42 0x2f1607087579a9a 0x2f14232495592aa) (w 0x21a421e8847073a 0x1a325e2cacf031a 0x1943ab80fd019a 0x34e443c468d8b22)) (q (w 0x13cc5e283290d1a 0x1db4434843d12aa 0x21c443d87e7102a 0x133c5678417031a) (w 0x2b3c2678417110a 0x5a346c18d0f62 0x199462082fd0596 0x3e4631801692ab)))) (q (q (q (w 0x1994186805912aa 0x30ec3ab4955841e 0x25543d8876d061a 0x636567818d0d1a) (w 0x222443988b11091 0x6f45538bc08d1b 0x2732121c1ef0486 0x90a3abcb8b03de)) (q (w 0x1d5c07e8c6f0f8e 0x3543d3830d019e 0x163c186868d1a76 0x347c43642438b66) (w 0x90c6b4887e8d1b 0x3f417d42438b66 0x1c8a3abc30d0f8e 0x2afc39b87331ace))) (q (q (w 0x93449881e503ce 0x33c15f82430eae 0x2e240c68889061a 0x2b3c18683a9101e) (w 0x245c6a74243899e 0x22141ce8a0301c2 0x21ec434884710e2 0x634067880f0486)) (q (w 0xea42678acf061a 0x22c63338d3a8487 0x79c2d980d71509 0x13ac06a809692ab) (w 0x2736444830d012f 0x25544e6868d10fd 0x350433386331162 0x90e567818d0486)))))) (q (q (q (q (q (w 0x40440789171ab9 0x794126468d861a 0xc342db875711f6 0x1a341d58911057e) (w 0xc340c680cf1712 0x1a3612184cf159e 0x24b41c9804106e5 0xf1447d830d11ce)) (q (w 0x35c2db83c5819e 0x90c34686670756 0x90e2678acf031a 0x90c346c665138d) (w 0x63415f8acf061a 0x1d5e0f382de8487 0x245a458c2bf061a 0x164186873f0236))) (q (q (w 0xc3442c88d48237 0x1cda47dc4eb1112 0xafc18688fb1332 0x46e03280590236) (w 0x22142c8839d14c9 0x21a4423887110f2 0x22c408d888590f6 0xea44078045031a)) (q (w 0x2b3c186824300ca 0x46e0c680cf099e 0x203e319806512a9 0x34ec04b88ff0e6d) (w 0x203c442830d1112 0x199c0328059008a 0x90c0c6811b019e 0x2b3c186868d159e)))) (q (q (q (w 0x1f4a04bc18d057e 0x26e404b881b19fe 0x326443b411b812e 0x46c43e87b7082e) (w 0x25c4378097099e 0x46e0f587a4812f 0x6360f581e30e4d 0x90e317868b0af5)) (q (w 0x161a20bc3870ab9 0x3562267c5e103de 0x32ac4b5468b814e 0x7e42cc8c9b1246) (w 0x22160548a3e901f 0x16242c181af16e5 0x22c61f985609113 0x8b247dc29b1771))) (q (q (w 0x3543ea495583e6 0x34dc06a87d692d7 0x271e06a87b89333 0x25c3ff83351a35) (w 0x78c08d49cd902a 0xdc01c82ea8237 0x2a9e19a88fa94cb 0x31ea20cc1710831)) (q (w 0x331c4b54abf8c6e 0x25c3fd8acf8f3e 0x1b6636c80f296e7 0x1cda5c5cbd919d9) (w 0x105a5e2c1e303d6 0x3545c541d583aa 0x105c47d879a882f 0xbb220bcb73066a))))) (q (q (q (q (w 0x26643d04b73971a 0x7e453f4417882e 0x23341cd8bac9333 0x29fe0fc85990afe) (w 0x3ce21e844101e5 0x2de25c5c3930ad9 0x19ac19a89ff1a7e 0x1cc421186c296f3)) (q (w 0x2b0a211c5e70d4a 0xe746044ac38cd6 0x1f325d6c47f0b36 0x105c67d8417139a) (w 0x1e7c0688140882f 0x77c0f287a48283 0x5063cf814101a2 0x23fc06b80cf0f49))) (q (q (w 0x1a5a4e6c7d50626 0x1b4a5ecc4150826 0x3cc34986db0502 0x3ce5ec84550c4a) (w 0x1cd236dc3130ead 0x23fc68b4bff819e 0x23ce47987d71813 0x23fc06780d70ea5)) (q (w 0x2ac2924c3b8626 0x3392638c17906a2 0x3cc1774c7b89de 0xcd46388c7b05da) (w 0x1cd40f288be81e7 0xc4c06788ff01aa 0x272e2c889ca98e3 0x23ca567cacf0fdd)))) (q (q (q (w 0x18b407948f39a2a 0x43453289db09aa 0x23cc2468acf066a 0x1f8a079c417012e) (w 0x2de4195841781aa 0x3cc3fd88110f5a 0xc4c60440f3812e 0x29c0a58a3e91e7)) (q (w 0xca41a6834f04ee 0x215c086858b17ce 0x1ffc40a83350ed6 0x3cc67d809701e6) (w 0x3ce0278bfa812f 0x2b3e06780d70e59 0x26e25bcc31311fe 0x25c43e886f1a5e))) (q (q (w 0x300c67b8bda812f 0x2e7c67849b9973e 0x126c51b878e97cf 0x22c61f788b09813) (w 0xdbc1b58457104d 0x20b4601870e98f7 0x136416c84570042 0xb544fb862d09a6)) (q (w 0x20bc3b58a3719a3 0x25c1958cc710ae 0x33cc12f82d8998f 0x21a4609817706a6) (w 0x331e04b8cc70f1e 0x27dc16a84d315d5 0x33562698b2a95d7 0x452575cc0315d5))))))) (q (q (q (q (q (q (w 0x300c67b4ce59816 0x33c62f0861499db 0x109a679c27f0af5 0x109e3618a9f0e32) (w 0x331c40a8a251021 0x17e614785f88e33 0x20ca541c29b1505 0x157e1b8836b0abe)) (q (w 0xedc1de85970745 0x34406c8368876f 0x23fc58f4cc78f46 0xfb42924cf7860a) (w 0x34162ea868099f3 0x8ca2e7c5cf0d01 0x11b268bc0510b46 0x2b82082c449020a))) (q (q (w 0x136466a4d1b91fa 0xcb44ff8b291806 0x25c3c98339066e 0x33566aa8689068a) (w 0x23ea4a2c1e31289 0x5cc3674cd599aa 0xcd467b87fe9a3f 0x1a241a287190fce)) (q (w 0x1c666aa8cd50f9a 0xd3c14b816d19d9 0x335626c84d31772 0x1dac42b832d13fe) (w 0xd1404b8793105e 0x1c6638c8d550d12 0x349e011802f171d 0x1cd20c6c1e70319)))) (q (q (q (w 0x4e2695c79b03ca 0x1a3c2bf4139851a 0x34be42c8597073a 0x1a3c5d54d3388f6) (w 0x34d642c8597073a 0x301269bc0c301b5 0x15e223cc43d08f2 0x1eca69cc36d06e2)) (q (w 0x254c0d34d3f81aa 0xe7427884f30baa 0x1e8c3d7837f1366 0x16dc47841a78f66) (w 0xdda6a0c3ab11e3 0x2e2448b80d7019e 0x128433381011362 0x26c448b8d609363))) (q (q (w 0x23c24d8c6670202 0x212c1d584a500ca 0x2ec25c4c7191362 0x3543cf4bb1819a) (w 0x1f1c24c80989a93 0x53c69844998b6e 0x8c2698cb39069e 0x7bc1154d4b80a2)) (q (w 0x2c1e0b68b069a9b 0x1ae26a7c14f147d 0x31326acc1cd037e 0x313642984150826) (w 0x2236009800b1119 0x184268fc16d1a3d 0x13745e54d5b8b9a 0x263e333898e9abb))))) (q (q (q (q (w 0x34a2682c4d91a09 0x34c434a4035806a 0x25ae4b5879e9a53 0x30763c28c1d106d) (w 0x33b227aca0309e9 0x1a4c1a684f304f6 0x134c26c866b13e6 0x9ec4af4d3193fe)) (q (w 0x1c6428a8d31069a 0x2624afc66b0d26 0xb52698c03f020e 0xa3408b4d618572) (w 0x313e3328c4e822f 0x2e4a51ec65d1479 0x198455b4b938cc2 0x31fe32f8c7e9ac7))) (q (q (w 0x30226b3c21f1191 0x199c0824c098a2a 0x2ec606a8bb0820b 0x162a50fc621143d) (w 0x18dc4bd458b8c42 0x31be32b8c6e92f7 0x11e2551c03b1545 0x1aac1b044798cae)) (q (w 0x278e31089e29ad3 0x2cd21c8c5af0721 0xb244804b358c6e 0xbfe33282fe9203) (w 0x3422270c30d09c1 0x16544cc4d098ca6 0x26661838aa88b2b 0x22da554c1e918f1)))) (q (q (q (w 0x198443248b78b52 0x15061b8854090cb 0x26c263cc2c91a39 0x103c44249b1860e) (w 0x2eb632b8bac910b 0x108a407c653101d 0x123461c4423882a 0x26e619689b89873)) (q (w 0x109a676c32d19d9 0x199448044279636 0x138633084e09203 0x165268ec4771a11) (w 0x199445b45958cb2 0x35ae2ce8a5c916f 0x29fa1e2c0650789 0xcbc5754a7f8cb2))) (q (q (w 0x33b614b8cec95d7 0xd3c1a680a71a9d 0x5444a782ee9a9f 0x189c177415182a6) (w 0x2a126b6c14b158e 0x5456b4c6798ce 0x32c6894ad78016 0x1440258aa28197)) (q (w 0x344e23e8a03022a 0x2e3632a8b8d139d 0x15626b7c12b028d 0x346c3ca4d718baa) (w 0x35ce3bd8ca31a37 0x35cc3be82bf0ead 0x35ce62a87948eaf 0x28411947578eae)))))) (q (q (q (q (q (w 0x341c36782a106a6 0x24541b584510dfe 0xce40b18999037a 0x192459c8599057e) (w 0xec01c857c88a3 0x30b426984509aeb 0x6f448a838513fe 0x14f46ba8d291332)) (q (w 0x2b142cc87190a2a 0x11463358d3f0c92 0x7bc17c896914d9 0x8cc11887af037a) (w 0xce401a85cd02c6 0xa6c47d89c90d06 0xafc38c851501aa 0x8ca48ac6491672))) (q (q (w 0x2b1448a4d29806a 0x1664228866b0c92 0x1946a04451865a 0x12440b187cb108a) (w 0x245615f847508f6 0x12942db8d270789 0x1ebc0d38478878b 0xf1446a859701aa)) (q (w 0x252c4d883ab1a0e 0x15bc48a8c61158a 0x2ffa0d3c6490e32 0xf162d980d7128a) (w 0x3544ae879b0b9a 0x114433581a7065a 0x164442441a78eae 0x315468d44518b2e)))) (q (q (q (w 0x3543da47578ef6 0x26c61bf8a2a91ab 0xce401a8d4d05f1 0xa6c47d89c91672) (w 0x315469f4bff865a 0x225c4ae4d1b8eae 0x1ed43328bff037a 0xcb415f80d50f52)) (q (w 0x192438c85151a36 0x2e243e847578eae 0x83c64048978c92 0x2e2633280d50f36) (w 0x2422079c04901e5 0x11e4070868f1792 0x32525e4c39d1406 0x346e2d8805b0726))) (q (q (w 0x1941ed868d1a81 0xd4a693c4a5061a 0x34a619b83391a52 0x313c6a0c03106e5) (w 0x15242d289bb0aca 0x2e3426782ea9a9b 0xb0c5a844cf81d6 0x110c2304d7785be)) (q (w 0x110c2314d798962 0x3ac5f889ce8887 0x29c61958a7097e3 0x21c43ff8bf710f5) (w 0x1c5c2144bf7908e 0x174c38a44298d9a 0xfcc38847178bb2 0x35ee4ae89ff1806))))) (q (q (q (q (w 0x35f64a8838115d5 0x33a616381e719d1 0x2d2a6bfc4d10e2d 0x25744ff83f30962) (w 0x36062ee856c9697 0x333a2e3c5c70649 0x120a667c4e501c2 0x13ec3c6448389d6)) (q (w 0xafc18381628f1b 0x360e69e878e82c7 0x2b1437f8acb19bd 0x1d5c5c4887e9597) (w 0x20043ca8307034e 0x21cc69a887e9b0b 0x3c418683db0d1a 0x1c5c66586dd0f9e))) (q (q (w 0xb1c42d88330f2a 0x27fc269895d1002 0xcac32484911ac2 0x21244358d850fd2) (w 0x3c619c833518aa 0x1d5a36ec2c71a4d 0x1f3a3abc307034e 0x1f3c3ab87e91996)) (q (w 0x21ac40082c71a4e 0xcd40788c550f2a 0x25c38c878e81e3 0x1c663248689068a) (w 0x1c6269ac32d13fd 0x2e2446a40f181e2 0xc1c3ab88d5834e 0x3400287869b0b)))) (q (q (q (w 0x3626324895e9b0f 0xb846c24d8b8656 0xcb46c44d739ae6 0x35cc3ef87450fb2) (w 0xcac48f4d7381e2 0x9ec6a74d859ae6 0x216c6c58d729b1b 0x3c46c2876f1066)) (q (w 0x36162db86189ae7 0x257a5e5c4cd1795 0x1ce43c2878b065a 0x134c5974d8b8c92) (w 0x257c5b6896a965f 0x1d243fb8649068a 0x3c46b98d8b0fe2 0x1a4c6c6834c92bf))) (q (q (w 0x19245328bd913e6 0x1c6419685150cd6 0x1f92078c95f01e2 0x1e6a4afc7eb074a) (w 0x304c20b49c7938e 0x3c448f886a96db 0x1eb43c7834516da 0x306c3c440f181e2)) (q (w 0x25142b585b106f6 0x1b042208ae10a9a 0x8cc57f81bd039a 0x2b825b6c7850e72) (w 0x1c5c5b6858f128a 0x27fc01a85cd09a6 0x1c6428a89c912ba 0x1dec3c5878501e2)))))))))) (q (q (q (q (q (w 0x2db614d83370672 0x16643cb866517fd 0x1dfc18d81cb1a52 0xd1410f829b16da) (w 0xb1c3c587190a2a 0x36025b6c3350f02 0x75c5754bd9871e 0x2bae4ae85d905b2)) (q (w 0x1ae441681c51305 0x40eb826a838b 0x1c3c378809d038a 0x300c1a9871711c6) (w 0x13646768d6112ba 0x1dfc135c9ff09a6 0x1e045b6877d19d2 0xce419b80f1066a))) (q (q (w 0x1bc639c87850f16 0xb62416ccf10d21 0x1bc46c44b6d83ae 0xcb43c587850e72) (w 0x20ac5e4881c8de3 0xc341ed8d27183a 0x9ac1b887f1058e 0xcdc19c83350c92)) (q (w 0x17842ed861486e3 0x140c34880150f8e 0x2ffe2d984e509f6 0x19ec60dc257063d) (w 0x307616684dd002a 0x1e9460e8bff0a61 0x10c36e87fd019a 0x19464a88f1071e)))) (q (q (q (w 0x19ac2d984331a36 0x2112478c19108ea 0x23c647887f507b6 0x23c43cf83db0f5d) (w 0x1c641b8847b0922 0xcd4378864901e2 0x1d64699877286e3 0xf6c36e868d0ece)) (q (w 0xe43a482c7061a 0x1bc419a83710c92 0xf6c62643718e32 0x6ac0ff48f18fee) (w 0x1c5c5e48d2f0dda 0x1f643f287dd0fd6 0x134c4ae88d50c92 0x6ae19b833513fe))) (q (q (w 0x6ac23d89150fc9 0xc341ed86dd0d1a 0x19ac478821f058e 0x23c41b889cd066a) (w 0x19ac19a86f10e32 0xdc63a886fe8357 0x2b1c0be8a3f0dc6 0xd3c601829f052e)) (q (w 0x27fc26984d9069a 0x145436ec66b0c92 0x19ac3248ac50e32 0x5f46a841ab8356) (w 0x1c5c03b87410dca 0x1c6428a8acd04d6 0x134c19b83390356 0x25743358ac513fe))))) (q (q (q (q (w 0x166411840778c92 0x2ecc3488cdf0aee 0x64401a840709ca 0x1f643ce829b1392) (w 0xcdc19c85150f72 0x225a203c649158a 0x1d5c1838b89034e 0x40433389e4834f)) (q (w 0x2b2c3f280350b32 0x1f64203829b1392 0x145416381a70f72 0xcdc19c8335075a) (w 0x27fc26c84d3099a 0x1924601866b158a 0x33c4a287a4834f 0x173403b81a70faa))) (q (q (w 0x346c2d881ab12ba 0xcd4378871901e2 0x176c3c68ac080ef 0x15340d785670bba) (w 0x199c06683010e4e 0x12943cd87cb0202 0x69e1638d1b0b62 0x6ac37887190d76)) (q (w 0x101e03b847b01e2 0x101c3a487f115d5 0x19245624407866a 0x2102203c66b080e) (w 0xc04341854d035e 0x33408086670ec2 0x69c3ab879d0fca 0x16c433581ab058e)))) (q (q (q (w 0x1bc438c80f11a36 0xcd4378896b066a 0x1de03b847b080e 0x19ac3248ac50db9) (w 0x1c6428a8077034f 0x1ff43ab87e480ef 0x1ee418388d4880f 0xce419b87bb04d6)) (q (w 0x1d043df86dd066a 0x80a135c5150f8a 0x8c457f86ed073a 0x1f642d187170776) (w 0x1d5c6a442038fba 0x341c4ae88850406 0x27fc1a984d3006a 0x192422d847b189a))) (w 0xce419a829b0cd6 0x6ac1358ccb066e 0x1bc438c851500ee 0x407)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,160627567726412864958653021312499385942020),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(13,3246897202089729138693),(18,70125077104573321095487640),(19,125358017388681),(26,29017097570010325697363977),(41,9740061028098951421956),(42,9740205143287027277828),(43,77077544427637189358575769),(48,905319193217540233),(51,756688309946753156),(52,8560320664682497769557),(53,4381495706021261492624337459609732),(58,547232368000773152476685869201),(59,7416163121517522550808),(67,14942214005766452543494),(71,869292046204256390),(75,1144037463540572278),(76,95668115996806),(88,77380661420835825108852808),(89,8560118005452542083217),(90,77379960349964539169898641),(100,117658147291287),(101,14363025563),(113,382823562593116179),(120,125352848924696),(121,1582208708279871308746537518120969),(122,1744450650320982405170890815881220),(130,999917878961954963),(132,819742003801809042),(133,8449545644995675234437),(139,100067035119783),(141,8449428540408032542774),(155,1794195),(156,6567829111995081351314),(157,106115087179830),(159,1148553157863170223),(160,828762399142387766),(161,116004651466837),(168,4686004453566807531547),(177,118209782390937),(189,193137990638882247014325813254),(191,237708063957665923211175526406),(192,783714856385847430),(198,1031423831544315944),(204,869290396399902854),(211,38386936930468335146467352),(213,6235571500800111247384),(224,119988322805682997972582406),(226,14647012061239056580612),(228,982954919004746136508650536964),(234,3837377684775725506565),(255,10846928735012546469922),(256,10847144907794660253730),(257,38386604889075008441647128),(268,819750800968704165),(269,1035923583082487970),(270,1035927981531652258),(289,2576158204948905274243567503949862),(298,137454725513391),(309,4563958154920924189256492284968984),(313,869295345208893593),(325,77380624464303882124443856),(332,6789226075724600008856),(337,7268485587786690797638),(363,59380608049205),(373,34088551759894),(377,1026919682362122292),(379,12349530247),(383,69822587350213336656715910),(398,1392794),(401,1153061707910537414),(419,1967586870150014934573747645054982),(428,38387195193896963911598121),(429,973047167450103448657668915204),(436,89070240825411),(440,14499618272979467206663),(441,887298196832829572),(442,109412279795844),(443,950348591616016516),(444,1022406185653944452),(452,11953868503918762827780),(453,11953940561512800755716),(454,11953940565911115702276),(456,69823436044571310682349701),(458,125358017413317),(459,13691846853),(460,125358017388676),(463,179226167279687),(464,179227241021511),(465,179227241136199),(467,14362935495),(468,15436677319),(469,15436792007),(475,98530701312902803938115592),(482,8707894626622721196185),(489,14942340130748496445506),(490,218258830065735),(493,118209782292633),(494,436900846807654432),(495,986377388634980484),(496,1058434982672908420),(498,128657491853447),(501,1148538865957134493),(509,1153052362061488304),(515,35559952410378623325599263340286517272),(516,486445941139349577),(518,9076816020391130185906),(523,86321931124788),(524,123616244075262640916799494),(525,1035933474257084469),(526,1013405584475791494),(529,18445188629502782599727253331441336326),(531,1416241615949024695872086655212401595296907270),(532,237708971168674583382570696710),(535,1013405584475758726),(545,4353854989794112364566),(550,119861130453138),(551,59380406591561),(552,125357748199527),(556,414379549934559237),(565,999917878962077846),(568,108308070064213),(572,463922444504834121),(577,4685909891718998056985),(581,4538430527368699109414),(583,436900846605959193),(588,60755311621173496046141574),(605,572010485097603098),(607,9076793500193768792262),(609,106114751643782),(613,999920078253867162),(615,574474000999981850562608422937),(624,9408663734191557648528),(634,58156118377636503188470741655317889046),(635,12913288357932669026334),(636,12913288357382577635358),(646,1144037465621479638),(647,1008928926708973726),(648,1144037465621479582),(649,1144036915530088606),(672,250093812170447533423001124868),(675,14499618279578013556770),(681,129203757678755),(687,125351573872676),(707,1071984270166769830),(709,34088551882774),(714,495452590638030889),(733,6778748993),(739,1126030214742556826),(743,67077390770268),(755,1648378493627318318),(756,1648386740300103726),(763,631423777496863933121885970598),(764,1144045712696983723),(770,1148524018590261382),(773,15905841212),(774,9408852909017017884806),(782,434212),(784,974901),(831,69219341839909105148010557),(837,436900846807425041),(838,1040432681274720425),(843,69826371108926),(844,396363501016678453),(849,140754603065566),(850,33551602663466231138893870),(857,14351864145614343290884),(858,14352044320389790793794),(859,14499438098204019703812),(860,14647012050793696116740),(861,4026966057),(862,14610172612439680614406),(863,14794766178158820032578),(864,15089733908562725355524),(865,15089787958356128956422),(868,3350793),(869,3350797),(870,14351918195407746891782),(871,14462598659850004201478),(872,3219781),(873,14794640053176776130566),(874,3219805),(875,14831943740),(876,14462634679850527547410),(877,1031423832416919705),(884,3252519),(886,3350823),(888,684616968053465112),(893,89070240825351),(895,14499618272979467206722),(896,3252549),(899,3252551),(901,1076457628526428294),(902,15906726066),(903,14610298737421724516418),(904,262472305979671137239970709570),(905,89070240825423),(906,15053020595190753755202),(907,1837528577391312962),(908,123153825669144),(909,74355727132375418844422291),(913,900808995714924616),(915,756693807639068712),(918,1144003375592931454),(921,1026909785281298532),(922,89070912028804),(923,1035916984536039526),(927,963859390498111574),(937,89070240825428),(939,3712129138008575451337854705541144),(942,783719804188098694),(944,810737003167514676),(946,864780198695960640),(963,729666712316706840),(978,819744202422255670),(981,128657491853468),(992,423386199433338905),(995,97318121750662),(1005,69822587350213885338714246),(1008,869290396399935622),(1017,128657491853396),(1020,77077618052466853973205126),(1028,11409809565),(1031,4685936913316762279977),(1039,631420150498008126055739801686),(1040,7121271971552024567942),(1041,2023578),(1042,17114218650),(1044,17114218666),(1046,584377823914875376269286883422),(1048,14698340509),(1050,120408536825988),(1052,9408803348528852304023),(1054,9408947492308190380210),(1064,7099155351487940967603626408411166),(1066,9408947490659057287334),(1068,455617247167162834287646662729),(1070,3246910701343672049672),(1072,1148549307223376006),(1074,77380661420831975677231238),(1091,123159665246297),(1092,609136625549358428175966994597),(1093,3468384250457521315862),(1094,1053962173263970376),(1095,3579060208551909056537),(1096,4058752127206357917737),(1097,6420237143906712600708),(1098,69822255308815611099938950),(1100,1126020315312636061),(1101,1153027618821578897),(1102,97311141642300),(1103,2150158270771006118228631549427716),(1104,4026982453),(1105,9076798003793328914582),(1106,117661167190105),(1107,486445941139456041),(1108,59380540940329),(1109,1153027619627073705),(1110,77379960349964539975245969),(1111,436884902144081945),(1112,468429892825489444),(1113,140754602934455),(1114,8560118005452541993105),(1115,8523427186985137283222),(1116,463904850171019305),(1117,1148544913740734662),(1118,35667370430758769427669033),(1119,12349513892),(1120,4362510386),(1121,6778429490),(1122,32988906012713),(1123,35737685082153),(1124,126457260343401),(1125,1049448671051579432),(1126,4058752127205888016406),(1127,584377824689863794697106169894),(1128,1004372544080232558),(1129,72241767348670681707782182),(1131,109963310071832),(1132,9445881513402145833161),(1133,100065961246871),(1134,9076870067985375895718),(1135,463901001410486308),(1136,571992890830938160),(1137,2150158270771006118235229424582662),(1138,1004422574141300882),(1139,8449514108801221181593),(1140,833265447134036008),(1141,1049449226176331828),(1142,8301940162809621061767),(1143,95668115996756),(1145,864790645600100416),(1146,8523364146487569604777),(1147,8707908161613006905520),(1148,5839167556),(1149,4362584105),(1150,125906430894243),(1151,101167217844387),(1152,127005942538403),(1153,1148555359436939479),(1154,8560158545546373832840),(1155,828762948092846230),(1156,101167352037526),(1157,869295345141883030),(1158,3691421732),(1159,6174728277),(1160,4990039804325714370577877165088902),(1161,9408879927316784357544),(1163,9076626847213192241302),(1164,109961364119641),(1165,101167351939222),(1166,633895425966095133299619405969),(1167,8523653180),(1168,8523368657784919367830),(1169,463904850170945558),(1170,69823915515782244624121992),(1171,1148519072331612310),(1172,4686022498755333857335),(1173,1062977070912282820),(1174,70126146975197199200444552),(1175,9224480048271284650147),(1176,8560118009301034098824),(1177,9445746396615218036889),(1178,572024229395619902),(1179,53332220223556),(1180,9445881507353758081174),(1181,1153061709118447831),(1182,59380138180693),(1183,106115221495968),(1184,7416419876731041923208),(1185,12949965645805820968966),(1186,1062977070777671843),(1187,8523395679382683590806),(1188,1053968771273293926),(1189,99517077856296),(1190,9445881511201578803369),(1191,69825297104947),(1192,3136275292690844131353),(1193,3837319124235667931153),(1194,3837386664484236722211),(1195,139653010940059),(1196,499958389490360388),(1197,70126220906306276448059542),(1198,8523710524),(1199,7416487432919978786868),(1200,25692736069540179337207812),(1201,59380540940324),(1202,8523364151435908800665),(1203,70730204146705235390537890),(1204,13221158997),(1205,100065826226228),(1206,77078097843478997297979561),(1207,129208187396292),(1208,125357748199465),(1209,8302025743848535761049),(1210,631417127297902764157481779286),(1211,1108014716520554694),(1212,1004400035360940166),(1213,8523427187535832834217),(1214,311984466314865308045613858822),(1215,311984466277931287501548421126),(1216,106115020128409),(1217,3557179428),(1218,16778715290),(1219,1053965472738410592),(1220,486445941139144740),(1221,100063477383175),(1222,1040457422434017446),(1223,7932928714643804045465),(1224,47152018080079915230937104),(1225,8560320698774203957381),(1226,40134926082070),(1227,468400752277266437),(1228,100617461989529),(1229,9445795929614049476777),(1230,455615133428830169469295992983),(1231,106115221422129),(1232,8707903660214080315556),(1233,1053962173935091798),(1234,396356902134743065),(1235,382846103252631577),(1236,108308070072405),(1237,1765480330611736622),(1238,4501442446034368634886),(1239,752158315597078564),(1240,454914145738465353),(1241,486445391383535689),(1242,17047142519),(1243,968375087236694163),(1244,1967616584338141084430151201439750),(1245,129757876101284),(1246,53332018692149),(1247,1031430429688086697),(1248,125909249663177),(1249,50583374045209),(1250,138001058816147),(1251,92369244815400),(1252,35738154770464),(1253,531485236082286662),(1255,391847256133091353),(1256,752158315597078536),(1257,53332018634793),(1258,77379554490086765215948960),(1259,1582191373794443236556237485244420),(1260,67626139844693),(1261,53332220223570),(1262,9076870067984168173734),(1263,15772082330),(1264,31435650374687562276347921),(1265,30240126844950),(1267,1144019866924589109),(1268,1148555359034204353),(1269,1148545463832297670),(1270,396347005456244744),(1271,70125113957525223174881433),(1272,396364599655604232),(1273,69826907979838),(1274,4353868500592994476102),(1275,6174507061),(1276,16040419490),(1277,9445732870418139185206),(1278,140203236565190),(1279,8523579452),(1280,6174449705),(1281,4353827965997123420182),(1282,553993337607725124),(1283,414379549934518332),(1284,140754602959063),(1285,1810485),(1286,129208187396260),(1287,140754603131102),(1288,32989040255012),(1289,32989040255017),(1290,109962438172777),(1291,633895425966095133300089233584),(1292,77379960363496781145694330),(1293,8560284664479895593158),(1294,1076430138118160446),(1295,34088551882790),(1296,9076626847213796319401),(1297,1153027619761160345),(1298,6510256181),(1299,9076798002144061104275),(1300,9445881507354093740233),(1301,50583374045252),(1302,140754602934447),(1303,140750441807905),(1304,9445881510651823202480),(1305,106114214789273),(1306,1013430875927879833),(1307,123155503587413),(1308,292180448849484069200078495783),(1309,8523395679932774949014),(1310,140754603040999),(1311,237708063293524588112805756934),(1312,140203706269911),(1313,7969885235041178214486),(1314,292183169190877664491053064261),(1315,9408902454662783312048),(1316,9408902454662380519569),(1317,67076988084309),(1318,140754603131115),(1319,8191327264457341984921),(1320,100617260425342),(1321,125359158239364),(1322,117657945448533),(1323,9076766459352336187539),(1324,8523710556),(1325,486445941139071012),(1326,3984965149813551734820),(1327,31435797948646749693878342),(1328,67077457846357),(1329,3837386668332527419400),(1330,4161200135),(1331,8302034753246813757600),(1332,69826236915797),(1333,130300315967573),(1334,1112518865702125732),(1335,4353823444802960932889),(1336,14647012067838475444230),(1337,140204243271902),(1338,109413689352324),(1339,1026943871617933408),(1340,1148547113166889158),(1341,8781695141208057897161),(1342,50583441154108),(1343,67103352950386161659338793),(1344,1148524020201029792),(1345,454903698901245960),(1346,8560320698774136848516),(1347,468404600568045576),(1348,1582191373794258791633498526580740),(1349,14757827656764711682078),(1350,16778698906),(1351,999917878961684551),(1352,9224480046622352752787),(1353,1053962173263904832),(1354,1053962173263806516),(1355,50583441154067),(1356,382836206641291283),(1357,5354813653491273922465216791248900),(1358,436897545118228497),(1359,2576128492272046993798200480104454),(1360,3837377679278167629860),(1361,3763460089245669244944),(1362,2576128492272047016320048250077190),(1363,69823350890537),(1364,8560320675683184746629),(1365,1053962173263822902),(1366,1008892082800304153),(1367,262470492148165809933201719312),(1368,119688341966159519812812806),(1369,40878466961410817424006821977403351122),(1370,5905784839),(1371,135252212498582),(1372,40878588658345829868817308748528033828),(1373,1062976521022054601),(1374,53332421574741),(1375,999917878962077875),(1376,1053962173263708200),(1377,69826907758642),(1378,69827176611919),(1379,572024230804463647),(1380,136127570000526976178834296865758493327364),(1381,172883715516359266756832274683508545830942),(1383,1144013822027309182),(1384,973052910733338980513516994626),(1385,3837233542096906035205),(1386,53332220174368),(1387,619044377214654560520776073350),(1388,48380659310599),(1389,4353900032386247475235),(1390,4685909893919766388768),(1391,3837251552646923583513),(1392,99516675235864),(1393,468400752277372933),(1394,396351403972616217),(1395,106115154485412),(1396,486445941138989091),(1398,118479416146543790589607942),(1399,436884902009765913),(1400,140750441676849),(1401,9445746397716005068960),(1402,51682885672982),(1403,9445746397716005101728),(1404,468396903650959368),(1405,1107991623487627430),(1406,1148524020133961894),(1408,292768064666329113),(1409,8707894651365222547588),(1410,1062975419295498403),(1411,119686534126683053747281926),(1412,19607695129203419520865495694713159684),(1413,468404601037856803),(1414,8052374124127189899089050991738886),(1415,1153027619761332384),(1416,1148542164492017842),(1417,564532698138107373520033136656),(1418,17614096578917603432241712414689796112),(1419,1062976521022021796),(1420,50583441154115),(1421,53332488683599),(1422,31435318297265438485454873),(1423,123157450342496),(1424,13422501913),(1425,31435318265738591692202009),(1426,3579064697305511960584),(1427,292766964349345809),(1428,292766963879583761),(1429,554629177676250378731163729936),(1430,628911625031406149845175746576),(1431,50033685340228),(1432,396343706921345032),(1433,3837377679278167367685),(1434,70126220762173494709846185),(1435,1071983718397567139),(1436,571992890830872617),(1437,12953501750),(1438,436884902009708569),(1439,396347005926105113),(1440,31434395847458016481959944),(1441,69825498619964),(1442,105565264175165),(1443,292185285143085369019565654038),(1444,382846103252623385),(1445,38387490409368233041166385),(1446,499956736397221924),(1447,4501537032622934736915),(1448,99516675235924),(1449,58830852235305),(1450,126455985225830),(1451,67076719550524),(1452,8523404677778193956936),(1453,8302025743298310185120),(1454,633902075020948267349203140680),(1455,1076430138118160478),(1456,77380034168492421826535621),(1457,2211012929337890813090616467128326),(1458,53332220239957),(1459,4501537039771236974642),(1460,1053962173263577112),(1461,900819442149245000),(1462,4026966021),(1463,6107603004),(1464,32644834507276465109377092),(1465,4686004479955556556838),(1466,57181383442473),(1467,572024230268117079),(1468,1144013822497071230),(1469,69825297129527),(1470,3837386668332997222408),(1471,1153061709118529719),(1472,140203504967863),(1473,391847256132993049),(1474,14499438109751106387972),(1475,55531176370249),(1477,8707908163812029923461),(1478,4685968438514153873433),(1479,8560302678878136598664),(1480,819743653069250706),(1481,140200082071702),(1482,571992890495377430),(1483,15704875175),(1484,16778502291),(1485,212947450041573385342862540804),(1486,572010483352567839),(1487,436884902009823263),(1488,31435318297265438351237145),(1489,8707894651363880632489),(1490,2028429149014349121198275170451460),(1491,71335183677961895713243301),(1492,572022031244836955),(1493,33249297426088779860983830),(1494,31133418946813199529615398),(1495,2576170576490284032236265043787782),(1496,89070979194932),(1497,4353854988144777797702),(1498,74356907868128918665347224),(1499,127005875265686),(1500,4362584112),(1501,8375794705194437501081),(1502,7248568412),(1503,14832058428),(1504,815244452360765524),(1505,6161744005855139651654),(1506,8486533697737938059366),(1507,21103644591356310488466182758950109190),(1509,999919527893639261),(1510,3984965149811873849380),(1511,14647012065089696088068),(1512,1582191375305858819537499725021188),(1513,35667112104275346289401878),(1514,486445941139210300),(1515,436884902009708561),(1516,1044961021390299300),(1517,144295842289536806560234485352461299482630),(1518,477900472245684983484025339991),(1519,274854729019137892834475524142),(1520,119688157624837165476757564),(1521,140750441873577),(1522,6510305340),(1523,17614238560734473457059873700251623430),(1524,17614096561584326929975633642000613382),(1525,35667112104275346490728470),(1526,3800421139085892444185),(1527,148379895306585960579731324446134734209028),(1528,35666558697440188184322073),(1529,1582191373794627758048966672064521),(1530,436900846606229529),(1531,569520125813280629222543794201),(1532,292180447668748317349927657494),(1533,1582191373794258791636246970105860),(1534,14462814860124271362078),(1536,140200686059689),(1537,876604),(1538,35667112131297494145056841),(1539,35667370430758767548620841),(1540,10201342041),(1541,436900846807162889),(1542,140754603163879),(1543,140200686051497),(1544,69823915659915026832359586),(1545,105558753910837),(1546,1108014716520554662),(1547,8560158544446459527332),(1548,129208120172745),(1549,137454725513379),(1551,4353900032388126613551),(1552,572022030170857527),(1553,4362510372),(1554,7248289845),(1555,6778486837),(1556,140750441676945),(1557,6980149301),(1558,7181475900),(1559,140200686059696),(1560,59379802636373),(1561,963875879145414709),(1562,77077212341178725563400278),(1563,1031448573240443021),(1564,1031448570488430677),(1565,99517144965204),(1566,1148544911861424294),(1567,7969822190145161576581),(1568,1040432681274597526),(1569,1153061708850012379),(1570,7896071203610115440665),(1571,7084364968756828586048),(1572,4686022498754461417503),(1573,1153061709118619823),(1574,117656267997263),(1575,1044962120432017571),(1576,8634107670670995923107),(1577,130307430326404),(1578,8523653185),(1579,125356473598052),(1580,7084364964908001017920),(1581,9445777915215808602288),(1582,70126146975193350909526149),(1583,8449514110450958409861),(1584,572024229798092847),(1585,1107986675685204131),(1586,1053967671761666148),(1587,1044961022799577252),(1588,7785341243557791547526),(1589,140754603131118),(1590,69826908110942),(1591,463926292795432998),(1592,12148088985),(1593,999917328065290387),(1594,1044961022799282245),(1595,9076870068535265927331),(1596,1126035159055098006),(1597,720963),(1598,1107986675685253289),(1599,1153061708313092311),(1600,135252279746726),(1601,70125113998062017867710609),(1602,1040457421293019305),(1603,1112518865903722660),(1604,486445391383437348),(1605,53332018733109),(1606,1144042962843959422),(1607,9371846778646071795783),(1608,9371761230047985303678),(1609,126455314186407),(1611,1148555360443310255),(1612,6510272597),(1613,4685936917165052977193),(1614,140203705950303),(1615,9076667379610442473622),(1616,59380138090556),(1617,6913040425),(1618,9371972910221762240575),(1619,14832099436),(1620,14698299549),(1621,54429986775078),(1622,1153061708850028766),(1623,15772041391),(1624,8523710517),(1625,13540261456164526620678),(1626,3579064689608527888401),(1627,572024230804963375),(1628,8523653173),(1629,74357424408490929508909206),(1630,827445),(1631,140204242903215),(1632,434226),(1633,35666558697448435058401305),(1634,125355600715860),(1635,12148031555),(1636,59380138156092),(1637,434217),(1638,292185285143130405016711774231),(1639,9076820519591300816919),(1640,26599504329331431312891910),(1641,8560262138234951311496),(1642,1886474566522772609544890454581254),(1643,531454995149824019),(1644,963859391236481110),(1645,118210453495961),(1646,1031430429688012966),(1647,2576168112700570624422408457125954),(1648,756674562896658472),(1649,16778698922),(1650,29319919509874975954878481),(1651,59380540940341),(1652,125906363785385),(1653,100617462030500),(1654,222852783929053307267423911942),(1655,15905841205),(1657,35667370430758769427734575),(1658,125907034874025),(1659,1008906933993021536),(1660,4021827107815978278944),(1661,123155570753588),(1662,123156175200352),(1663,4362510377),(1664,6913040420),(1665,572010484829167638),(1666,67076987985997),(1667,963835197349601287),(1668,4685909892270431838278),(1669,7895778485578060464195),(1670,1143983581094707253),(1671,609134205963531585260077891680),(1672,99516675227801),(1673,19608181959034339802322495421376831510),(1674,69825498619957),(1675,328789163828871193),(1676,9224480048819228442774),(1678,572010484829167686),(1679,118477608307068424572575750),(1680,35738154696721),(1681,531476438982516743),(1682,900805694293991495),(1685,6678464537692285845544),(1686,2576168112700459921436119235354674),(1688,968374536876777616),(1690,8523579457),(1691,85772108750980),(1692,531485236149411907),(1693,117659892129878),(1694,12147957844),(1695,125356473524324),(1696,887299847174111366),(1697,8449617691592382103648),(1698,105565264224320),(1699,237708063994631483796039598086),(1701,3837251556495415623705),(1702,71335146784458353721622662),(1703,1947346554134476421422183438548998),(1705,7969961814379738636420),(1706,69825498619969),(1707,257520848090868980952139612177),(1708,14647012054643261980678),(1709,1153052362061512813),(1710,1013431976647606429),(1711,10268344372),(1712,4026966035),(1713,140200014823574),(1714,9076626847213796139155),(1715,126457259827241),(1716,140200686059680),(1717,486444290798067748),(1718,4686004453566807547935),(1719,990879889623326860),(1720,468429893161033796),(1722,531481937547378695),(1723,828761848245624916),(1724,4353850486194484994118),(1725,38386936952996779717574716),(1726,1724197957928804599941680848904198),(1727,15053034109838933213250),(1729,12147392536),(1730,9445804936813304217769),(1731,89070643503128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7418085a313a1 0xb1c3ab81010cce 0x1d5c3ef89c9006a 0x332c101840712d6) (w 0x145419a8339066e 0x6ac03b826b0536 0x14540d387190de2 0x2e9c2b340778e32)) (q (w 0xb0436d894a834f 0x15745f785588357 0x171a101cb2f0a82 0x8140dd426b8cf6) (w 0x101e03180ba8377 0x15765588b071a41 0x25722e3c66b1589 0x1f143df89ff16c6))) (q (q (w 0xd4c56c89c9053e 0xcdc19c832d092a 0x134c26c8b148dbb 0xcb424a89ff1806) (w 0x1b740b983370672 0x2c4c67487f08dbb 0xd4c56c829f19da 0x5cc58a46e39806)) (q (w 0x134c26c86e30dcb 0xcb44ff8c0318aa 0x1b7419b8339066a 0x1b7632484950b8e) (w 0x97c67682d90fb1 0x25742e3835315b2 0x27fc26c84d30c92 0x300c3728495065a)))) (q (q (q (w 0xcb44ff84d309b2 0xce432484950b8e 0x2c5236ec6dd066e 0x134c26c827b0b72) (w 0x19ac4ff895d0d26 0x5b41a680a70b8e 0x192424a86dd069e 0x1aa449d46dd865a)) (q (w 0x1afa372c6790dc7 0x281c58c866d07e2 0x1c665b786850d0e 0x1a1a3a8c4e50f81) (w 0x30b447184d90baa 0x9e41a945d596de 0x1e36371882a8eaf 0x2cb467687c10cf2))) (q (q (w 0x135426c8b2b09ee 0xa7c36187250dba 0x1a1c1f88cec8e4b 0x300c3928a071632) (w 0x12541998ad916de 0x25fc1b886f28e4b 0x1e3441d43718686 0x33a4440478d905e)) (q (w 0x221624a81109083 0x1f4c40285d71081 0x210633486790d06 0x13641b881551109) (w 0xdc2442cc0316de 0x221434385d915ca 0x1c9424a8b6f1806 0x1d5c1a986dd053e))))) (q (q (q (q (w 0x1c962ec868686e3 0x280c38f836d0dfd 0xccc3e080eb09ee 0x2e5a3abc47d0dba) (w 0x7c03748858b92 0x191200fc27104da 0xc7c22689f90372 0x19e46548b990d3e)) (q (w 0x207c1f38b1480df 0x197c28086a70b92 0x113626c872484db 0x1726415876711c5) (w 0xc8418f812b04d9 0x264459685c91952 0x2dbc601844d1656 0xb0436e82e10662))) (q (q (w 0xdc40bb817302da 0x2654423426d892a 0x5463c89c101c2 0x1f3458f82570372) (w 0x7c2eb887919d2 0x300c22687150d96 0x1b8c41787ff16de 0x32a418f824f0cbe)) (q (w 0x36439f481f8582 0x1ff4064866118f2 0xc840868b99103e 0x1b8c3d7481f8582) (w 0x5dc0b9881f155a 0x1b8e13683710696 0x3844e089951099 0x95c0dc8c79002a)))) (q (q (q (w 0x33a43e980d90e5a 0x1b2c00f85d71102 0x2dbc601844d0e2a 0x21dc6548b990cce) (w 0x1b8c41d88050f6e 0xb0436e831f049e 0x9b41b8834b02e6 0xdec536806e84db)) (q (w 0x200422b86a90236 0x1b2c00f85cd0bae 0x116c16087f10e2a 0x11346018b6f087a) (w 0x3641f0411b892a 0x29443308c7904b2 0x116c064831f0236 0xb041908b99021a))) (q (q (w 0x198463c8b1e8237 0xc84064811b0ffe 0x46e086845b0582 0x198463c8b8104b1) (w 0x1b7408d8aad0f3e 0x32418f817702e6 0x43422d82c10642 0x224c5368d188237)) (q (w 0x33a406c8d4d06f6 0x175c1cd888108ae 0x13dc00f8bb30b9a 0x1c545cc871f0d96) (w 0x20ec40287b70dfe 0xc7c064811b0ef2 0xb0436e810d0642 0x116c0bb817302da)))))) (q (q (q (q (q (w 0x11346018b6f087a 0x9d413e84950c9a 0x300c226875712fe 0x116c3268d0716de) (w 0x5cc0b686dd04da 0x12541b8834b02ee 0x2dbc60186fe803f 0x352a08dc3310d9e)) (q (w 0x2704426826d8b46 0x210434185d71102 0xf9c08d897f04fe 0x19f43bb883b191a) (w 0x18e433486790cf6 0x5cc0b686dd003e 0x2fd200fc3710696 0x364648411b89ca))) (q (q (w 0x7e196801e84fb 0x2eca1a5c4c511c9 0x1b9442943718c9a 0x1044209849506e2) (w 0x2b52365c6dd10c6 0x1b2c42b86e382ee 0x101a00fc01f092a 0x2c9c47144078f8e)) (q (w 0x2fa2372cc0319da 0x1a1450380ab0cda 0x12542928aef16de 0x21823abc17709aa) (w 0x1aa4350869f0a0a 0xd0c38c86f6903f 0x1bde26a84950dba 0x9e437b8159091d)))) (q (q (q (w 0x214a37bc17715de 0x32ea420c4111766 0x1404318863b1272 0x14d42f9841c912f) (w 0x235621884df0d46 0x23542f7803f112d 0x225e35485010d46 0x1ffa2e4c8530b91)) (q (w 0x2a52472c7d51916 0x18d42f687191796 0x1a84351872111aa 0x2bd427284f70f3a) (w 0x1aa449d87e501d6 0x2dbc3a387df0cf2 0x7c36e83331142 0x334238cc515092a))) (q (q (w 0x1f543fb87f10e92 0x1c6624a801f0e32 0x1d143ec87570fcd 0xcc419988a10fbe) (w 0xcb400f871911ca 0x1d143ef8cec8e33 0x2e4a3abcb6f0fb2 0x1e7403884070636)) (q (w 0x1f743ab835302d6 0x3840aa839d07ce 0xdc457a87eb152a 0x1f9427285ef0bda) (w 0x1a8434f808b0872 0x1aa440f8c431276 0x1c643308345021a 0x1c624a801f0e8e))))) (q (q (q (q (w 0xc6c11d87c707f5 0x2bd4070830105f6 0x1f9427285050d36 0x1984354889711aa) (w 0x19d454a863d0e8e 0x434038879d0cee 0xcb400f8719068a 0x8ee0a68ae480e3)) (q (w 0x101e23e845b1a0d 0x35f23abc4131081 0x1bf41a1838b010a 0x155c35b86b30de6) (w 0x31ec34c86830042 0x136416c823b156a 0x27dc31382b70572 0xb8436e849505aa))) (q (q (w 0x1c6038832b0e32 0x1c64170832d0ded 0x7c03887e70fbe 0x1ace24a8cd08717) (w 0x1dac41788570656 0x8ec4bf46f79916 0x1c437b838a8dfb 0x594262850e80e3)) (q (w 0x218c3bb86b28717 0x1b741a289e71076 0x1b74038801f0fda 0x1c60098ad6803f) (w 0x1c221fc43f08a9 0x1334487407187ca 0x584266814687cb 0x1394287851f02ca)))) (q (q (q (w 0x11345b78cec8d67 0x2cac36586e48e33 0x1e342268b6f1806 0x5dc53286dd052e) (w 0xd3c1a6816d02e6 0x46c3ff46cb803e 0x46e32f893b0d42 0x22bc08d86a90ffd)) (q (w 0x46e00f86cb0ffa 0x1c4365c4df15ed 0x22ba372c69d0bda 0x19e408d478d803e) (w 0x13dc13b89428237 0x2fc43e082eb0822 0x116c23e8d0701d6 0x2bcc255853284ef))) (q (q (w 0x1fc43fb871889ef 0x5b40b9817704ee 0x341c1a7834d16de 0x116c00f86dd0c9a) (w 0x1ba08dc11b08fa 0x283c28082bf0cc2 0x1c6213bc6a90cc2 0x1c661a7834d02da)) (q (w 0x9dc3d1873d0f52 0x33dc3e64277803e 0x225c00f88fa912f 0x9de08d878d04ee) (w 0x225e2ee85b10c21 0x1c6246ac945163d 0x7c3ef87450fb2 0x14043548a0e91cb))))))) (q (q (q (q (q (q (w 0xe045e848f18cc2 0x25440b68173183e 0xd342cb862b069e 0x214c415884505aa) (w 0x7c47888750ece 0x2e0403843818c42 0x10c416a82b30cf2 0x5ac299853909fa)) (q (w 0x7c4fb834f099a 0x116c25586a90cc2 0x1c6472810d0702 0x27521c0c4e508f1) (w 0x23c635484330a02 0x1d9c4298cd513ed 0x155c5d24767803e 0xb6434c86830042))) (q (q (w 0xb5431382b70572 0x11f420389f709b2 0x23c431083ad0ece 0xade00f834f02d6) (w 0xadc1b588f91055 0x7c1a7816b11e2 0xae63548a28856f 0x1c603882b711c9)) (q (w 0x31fc36586751529 0x17bc35485011206 0x27f45c387e8856f 0x5ac15b83a70fca) (w 0xade00f834f0fba 0xadc219889d1461 0xade354801f0f3a 0xb64203c25f0d05)))) (q (q (q (w 0x7c16a834d0c4e 0x46c13b8071056e 0x1e3437b87e680e3 0xade28486a08237) (w 0x1c613b80710235 0x2fc208dc0630785 0x107429a42778cb6 0x266a20ec5f30bfa)) (q (w 0x312c04c4557886e 0x1d9e1d08a028def 0x218c3bb801f0e31 0x7e03886dd1076) (w 0x7a038cbbd0ab5 0x13f46ae46dd865a 0x1e36194879c8e33 0x29220e4c1dd0391))) (q (q (w 0x23bc3f982ad0bba 0x32220eec5f30bda 0x308a44ec5d703b2 0x175c43548e584be) (w 0x30944728aee922b 0x24e60f0824491cb 0x295a49dc20f1879 0x13405649438596)) (q (w 0xa7c1a388ae9297 0x2546196817706a6 0x28346338c5116a1 0x25fe0f385b30ad2) (w 0x156433783ef0e21 0x164429e86870d06 0x21b44bf886b122a 0x18cc31a865d0e32))))) (q (q (q (q (w 0x21a4413884f00de 0x28243d68c030582 0x254436e8869065a 0x209c3b1884f0ff6) (w 0x221418f49158dba 0x198433c869f05f2 0x22843f14885857e 0x1b7419687fb122a)) (q (w 0x24541828884922b 0x25fe2ee861a910b 0x1a7c621850503b9 0x16cc33086790d42) (w 0x77636e8cbd10d6 0x1f8c0ee88e510d1 0x1b741968915110a 0x2544354886883bb))) (q (q (w 0x1b744138763109e 0xa5c37e88ae910b 0x5dc1968353053e 0x221435488690936) (w 0x1b74427876303ba 0xa5c5dc41dd8d12 0xdbc23246fd8662 0x75c611488586da)) (q (w 0x5cc69048af979e 0x223e447882a91cb 0x17a248ac3331601 0x21724c8c4151966) (w 0x165c2be485d829a 0x334a4cdc64d073a 0xd240bd49cd8b62 0x6bc0d982f88693)))) (q (q (q (w 0x79c2d9824c93a3 0x73c2eb898893ab 0x78c1bb49e58b3e 0x8342fb49e783d6) (w 0x205c0e787bc8bef 0x19842d6896c93ef 0x11840778aa292db 0x197442a4a0988c6)) (q (w 0x28a633082f890ab 0x294634384d70e1d 0x72c4864a579806 0x2ab614c882294db) (w 0x119a378c6f10f1d 0x2d2c1a64ac589d6 0x19ac32489f30d26 0x2b5633d8644959b))) (q (q (w 0x173a56bcb510f59 0x23f43b245cf8cda 0x13ac3e04ad981a2 0x2bae2cd8d4a95cb) (w 0x564551804b0225 0xbc44e781f903ea 0x3ac21e84650f82 0x2b6606c8ad895ef)) (q (w 0x205a57fc5ef18d5 0x2c063de88191152 0x1d1a593c329184d 0x2e42595c74f0656) (w 0x1aa08cc1190186 0x1241dd406b987e 0x238c36784210d6e 0x3ec2374b2f93c2)))))) (q (q (q (q (q (w 0x2cd434640fb8892 0x100c1cc4b358b5a 0x73444f402b8056 0x16d45c54399837e) (w 0x48c08e846e8807 0x11345b7870e823b 0x2d2e0e281239806 0x201c6b0861d03ae)) (q (w 0x1876197874d101a 0x2f324d0c5491341 0x11ec1b84b638bae 0x2e1e30e88109703) (w 0xbc414180ed165d 0x18ac2a285431956 0x266c4fa857f09da 0x19340fc839d175a))) (q (q (w 0x68c44f4b2f8b46 0x34406c8abd0eca 0x2e263a6880d100e 0x12c29280ab0465) (w 0x251462c4b8b82ea 0x345a5c8c5b101a2 0x2e225d2c26304ca 0x332c3eb8a9708b2)) (q (w 0x174c40884d5091a 0x2e444054b898bb2 0x17342eb88171712 0x30c25c4cccb0fae) (w 0x20445c8c4d5091a 0x9fc01a4b899712 0xd341168233029a 0x1a146bf8682974f)))) (q (q (q (w 0x11fc212851c975b 0x176c2ee800a88ff 0x19f433d89489767 0x7e00f8076977b) (w 0x2d525e4c9c11779 0x1e5a5e5c2df0586 0x2f4606a886d0dba 0x2fa606b81df0e6d)) (q (w 0x2fbe18382bf1ac9 0x2f4640c8bd10f69 0x2f525fac07710d9 0x1cda5eac32d0bae) (w 0x22fc06181b1005a 0xc7c1818c931212 0x26625ffc2bf17a2 0x242414c80f917d2))) (q (q (w 0x2f444c28303057e 0x314449429997fe 0x82c18188bf03ca 0x261418f8bff0532) (w 0x7965e882bf0eea 0x274401680c30e6d 0x79431888bf05f6 0x30e15f8bd10606)) (q (w 0x1ed20f2c28704b1 0x220a143c4c30306 0x1dd4525866b0c0a 0x1abc43d42998f6a) (w 0xa661b0886d0532 0x1ed45e580d11789 0xa6614c873790fe 0x1a7a4e8c2a706bd))))) (q (q (q (q (w 0xa1c1af4bc58cbe 0x29a2143c2990eea 0x1aac4418bcb8bae 0x1ed2143c86d050e) (w 0xa1c43d8be9832e 0xae2143c7370532 0x32b214cc8f10c1a 0x19e44f442b98c66)) (q (w 0x18ce0ac84628c1b 0xc3c3e889951095 0x1cde14383110f2e 0x8c41498be906c5) (w 0x2324028873705d2 0x1f4418887971096 0x30c40186af061e 0x140c2614737850e))) (q (q (w 0x10cc35783630a6e 0x1cdc5f489e9893e 0x4ac3da47378eea 0x212c4ca80e102d2) (w 0x1dd41b189e90986 0x1abc3e883110f2e 0x193c39b89f309ca 0x183444180c31006)) (q (w 0x2962306c287061e 0x183239bc4cd0b9a 0x2bd4436460d97d2 0xc845de86cb09ca) (w 0x65c1b184c30256 0x3ac16086af0eea 0xc443cb860d10ea 0x1ed414380c31006)))) (q (q (q (w 0x1b2e26a886c8c1b 0x21b2425c06d04dd 0x1b2c43d49e994c2 0x30c44364be98c1a) (w 0xc443cb849b17d2 0x1734306887b050e 0x9945c58aae97d3 0x2e2e24d85d3174a)) (q (w 0xa2c52c89ff0b1e 0x217c41b841f0a2e 0x220c27483e707b2 0x8b40fa88e28a2f) (w 0x5d413185d304ca 0x1dcc52c89ff0a4a 0xc3c3e8885f106e 0x1e5c306887b0936))) (q (q (w 0x30c40182870622 0x163c5ffc6cb07ce 0x2ffa60ec60d10f6 0x3074145842d1192) (w 0x1f4427784e90a2e 0x1e5c306887b061e 0xf645f482870622 0x35bc26145179106)) (q (w 0x184c1fc83fd06aa 0x148a1fec3d90516 0x28be20f860f145e 0x2ffe4368a4b10fd) (w 0x183443d8147186e 0x2ffa60ec28706aa 0x6c40dc8c1d1606 0x1d7409582590012)))))))) (q (q (q (q (q (q (q (w 0x185c15382af0986 0x31b42f083fd145e 0x21ec24d87750a2e 0x193c18887970c1a) (w 0x2fa40618803050e 0x220c33587b507b2 0x197c35986a28013 0x64c09e86f7051e)) (q (w 0x20940b581830fc2 0xb0430286791052 0x1dd41eb87b50012 0x1e5c306887b0936) (w 0x130a004c2870622 0xb043ba83210256 0xd8a09ec009177a 0xb043ba82550fc2))) (q (q (w 0x4f609e8009177a 0xb0409e8ca91291 0x1c2004c7b50012 0x167c09ec5d7039e) (w 0xc7c12b8b548373 0xa3e1ec82c1177a 0xf6633784d10d01 0x147c1f684e91715)) (q (w 0x1f4442f88370a4a 0x1aac44189ff061e 0x183443d849b0012 0xfb614383110f2e) (w 0xf9c2e98ba5084d 0x5bc3da8ca91292 0x20dc3b983ed02ea 0xb04147830f0fa2)))) (q (q (q (w 0x24355888313fe 0x1e5c306887b0936 0x33e21f6c2870622 0x2b8c118889f021e) (w 0x16e413d80e50576 0x1a4c17582ed09d2 0xfb419d81f5196e 0x1f4442f88370ee6)) (q (w 0x1aac441866b061e 0x183443d849b0012 0xa1c32783110f2e 0x2f22061c0c31006) (w 0x4c43da427b8c72 0x17e430a842d1292 0x21fc13d831f0642 0x30c2c7859f1192))) (q (q (w 0xa3c1ab830f0fa2 0xb0414380090d56 0x183443d86cb0b9a 0x19ac306887b13d2) (w 0x2f4400486ab1106 0x30e2eb8d6a8013 0x230a13dc6c90e61 0x12344364287856a)) (q (w 0x18b44ed886c851f 0xa3c00487eb05aa 0xd5e5b68bce851f 0xfb6004832f0fd5) (w 0x31721fec2071271 0xfb4147451780b2 0x66409f84e0851f 0x1aac54086611136))))) (q (q (q (q (w 0x262209fc3090556 0x74c19785d70b3e 0xd844e887e08bf3 0x19418a824c8c1b) (w 0x1a6401082d88d67 0x118c0708c9e8d33 0xb1c18f46c989d6 0x1cc605083ba8d97)) (q (w 0x21ec35787750c19 0x1b7440c87b5051e 0x1f42412c79710da 0xb6440181cb0612) (w 0x243f5832f1142 0x1e5c36e8819104a 0xaac1b142d990da 0xb341a583208f2f))) (q (q (w 0xb3c1a548258022 0x20944fc831f063a 0x209633c869f0d42 0xf02414cba706a5) (w 0x21d4436847188e2 0x24cc47884cd0756 0x163c6b384a50866 0x106c086885f1052)) (q (w 0xb643da8191068a 0xa6c147887b0d52 0x1f4400487eb0396 0x2465e87ea90eb) (w 0x292443086129137 0x1a72430c6a90f8e 0x137427e8635083a 0x176c2ee89490e32)))) (q (q (q (w 0x21ec35486790eea 0x7a4449441d851e 0x18dc64380f7064e 0x1414095881f02d2) (w 0x107443080950116 0x21d444d887f0b66 0x1ed40c887750cf2 0x3de147887b05b2)) (q (w 0x43407b8bf51105 0x1fac1a2841b05b2 0x35845a540f78012 0x217c41b87730837) (w 0x1fac23a886d0d32 0x1f4220ec3ed0012 0x243f582ab118a 0x200a34cc0f71032))) (q (q (w 0x59c15a806b0616 0x1dd415584c30d32 0x24cc1f680090fd6 0x1abc29989730872) (w 0xb6407b8819033a 0x1076147887b083a 0xc544018a130fa1 0x1abc20e83650616)) (q (w 0x21ec16c8819033a 0x1fac50583ed051e 0x23ba004c0f70012 0x1400680171932) (w 0x2440448093001e 0x3de3a586670ed2 0x1d943a98b2b00ed 0x3439d830b060e)))))) (q (q (q (q (q (w 0x358c3bc800f000a 0x1de17b803f0082 0x343b286dd11dd 0x244044800f000a) (w 0x299a147c0770126 0xe7402883bb083e 0x1abc57942d9832e 0x1dc24482d90eb6)) (q (w 0xc243a185990ed2 0x65c332800905ee 0x1046b188310a26 0x1d2c1478667007e) (w 0x1d1c505809101ee 0x1d2c17b828f0606 0x3c002800d0e6a 0xfc0208ab680ef))) (q (q (w 0x1dc203bc74b00ee 0x282c51a40f78392 0x1d3c47683110e8e 0x14043bc89f3066a) (w 0x1d6c39d846b09ca 0x124424a87690eda 0x343a9847b091a 0x10c0078005007e)) (q (w 0xa3e23a80770c9e 0x340028bb10e69 0x147a16cc2d1001e 0x10c01f890f1486) (w 0x63c59542f7851e 0xb643a380df1142 0x37e03b800d000a 0x35545638cb702f5)))) (q (q (q (w 0x197c28e87790152 0x10ec235811d09ca 0x243c22a89d90ed2 0x10c3af803305ee) (w 0x1d4c08680170c9e 0x4941478077001e 0x3401e803f01be 0x5c3a984d5000a)) (q (w 0x37e0078005001a 0x3400b84d50ea5 0x1d4a08ec00f000a 0x3406e42d98286) (w 0x1cd217bc0df000a 0x1400689c316a2 0xb645da43ed801e 0x10c0078005001a))) (q (q (w 0x208a16cc07705c2 0x11ac16c865f12ae 0xfc17b83ed0ed2 0x3c06f8d870086) (w 0x339206fc11d051e 0x116c254411d82ea 0x12ec38b42d981be 0x1d544be812714b2)) (q (w 0x1b4c36f86c302ee 0x1d7c0ba803304fe 0xa3c26a8a9702de 0x3400b8d870ea6) (w 0xbbc178800f000a 0x2a22093c0770c9e 0x1dc3aa875f03a2 0xbbe155824683a3))))) (q (q (q (q (w 0x1dc42be85b500d1 0x7040e4839f0e86 0xcec36186bd0e12 0x1d543af80330ef2) (w 0x1a61d681bd00ee 0x8c20e4c6ab0f2d 0xb843a18317133e 0x263407b42f780ee)) (q (w 0x1a419d87750d7a 0xcc17b81c90ef2 0x1da402087550ebe 0xa3c48682d105b2) (w 0x1d0a034c0770c9e 0x1d5401981c105de 0x163c0de8041007a 0x1dc44c6877481ef))) (q (q (w 0xd8415583168383 0xcec39686ab06c6 0xba403480f70d7a 0x1d7c0198005001a) (w 0x243416880e505c2 0x1a603b800f1b0e 0x10401e85b705dd 0x1a450f81d10e86)) (q (w 0x24340de8753095a 0x5d40b5807701be 0x5c0bb874f02de 0x49c0878005001a) (w 0x2502034c00f1b0e 0x10401e830f0556 0x2ccc4c6877081ef 0x8bc0fc8a890eea)))) (q (q (q (w 0x1dc02087550ebe 0x167c2cc81c08393 0x150c56841c18082 0x1c241cf857d0c52) (w 0x8c413c86c30d9e 0x1d7c01988b903f2 0x8c20e8c0770eaa 0x2fec58489d704f2)) (q (w 0x26343b88b330386 0x7040e481d10eea 0x1d4c55e80f70e86 0x1043aa875f075a) (w 0xb643b4864f051e 0x5dc3a7816f02ea 0x394002800d002e 0x361c093810f00ee))) (q (q (w 0x12b40348747001e 0x144531406981be 0x22e4347859481ef 0x16dc2d887430ee2) (w 0x26a41e1410f80ee 0x10ec4a38009021e 0x10c01e803f08aa 0x107c27284d5051e)) (q (w 0x197c0a18472821f 0x1494272810f0e5a 0x10c01f84d5091e 0x12b403482d90ed2) (w 0x361c147875301be 0x3c002800d002e 0x18b414789da80d3 0x14006801700d2))))))) (q (q (q (q (q (q (w 0x22404988ef001e 0x28c11740698122 0x3c5d840a3845a 0x43e15a88c081bf) (w 0x1d543af803319a1 0x1d4c034873501be 0xa3c007800d000a 0x1a439a80df065e)) (q (w 0xce006800f000a 0x1f04272845b09ee 0x1abc03b800f1b0e 0xb4406f83e5032e) (w 0x14006800f0e6a 0x2b8439a40698066 0x1403487650dba 0x492034c00f001a))) (q (q (w 0xfc250819d0622 0x2d044ca403d807a 0xc3c3a18a1500a2 0x1dc1b183610526) (w 0xf46c386af075a 0x1cd40cb80690ed2 0x27cc002800d001e 0x37e03b864f0066)) (q (w 0xfc490866313b9 0x2962093c0430082 0x2d6c26689ff04ca 0x49c00481f9045a) (w 0xa4c18787430382 0x127c357836306c2 0x1a442f080df0eb6 0x1a43b4864f09ca)))) (q (q (q (w 0x3c39a819700ee 0xcc3358005001a 0x1d0c0fc8aea81bf 0x1abc1b182930556) (w 0xc7a093c03300ee 0x18fc31d858d13f2 0x49c3ba866308e6 0x37c235849f0eb6)) (q (w 0x10c020803f0582 0x1a43b4803d1b0e 0x340078735032e 0xf63a78033000a) (w 0x11cc321863b0dc9 0x140432f86ad186a 0x10c01f803d0e5a 0xcc0cb80690ed2))) (q (q (w 0x14006800f0e6a 0x30843bc403d8e9e 0x128423584e50a02 0x1da401e86dd0e76) (w 0x193c021803f00d2 0x244477803300ee 0x10fa01ec0890126 0x1abc019403f89a6)) (q (w 0x72c3a140418e9e 0x1d3c0cb8361062a 0x2434006800501ba 0xf43a380330082) (w 0x14006873500ee 0x2cac4504005801e 0xd1403b803d0e8e 0x176c3084005800a))))) (q (q (q (q (w 0x3e33c8bc4801b 0xea2019c5a50011 0x15bc1d5403d8ade 0x10e2a480088083) (w 0x22034c54f0011 0x160c00440778bde 0x2462c480088113 0x22049c5850011)) (q (w 0x163400440dd8b0e 0x49e2b7821c81bf 0x220a1c56f0435 0x169c00441c18b56) (w 0x72633280088387 0x220e8c5af0011 0x16b4004421b8b52 0xa3e3318008843b))) (q (q (w 0x2216cc65d0011 0x1544004420f841e 0xbde2f5800885df 0x221d4c5f50011) (w 0xe9400443ab8be2 0x85610a8008874b 0x22104c2090011 0x85c004420d841a)) (q (w 0x84e1098008842f 0x221e1c9210011 0x256c00443ed931a 0x10fe4f58008883b) (w 0x2322256ca310011 0x29e400444bb8ade 0x144e55c800889ef 0x222a4cb370011)))) (q (q (q (w 0x2c5c004454f948e 0x160e55d80088aa3 0x222c2cb590011 0x2acc00445878fb6) (w 0x16364fe80088b13 0x222d2cc0d0011 0x305400445a79376 0x16ae60c80088b53)) (q (w 0x222d6cc110011 0x24ac00445af976e 0xc8e19180088bd7 0xa2a2f7ca7b0011) (w 0x2594004428b8ade 0x17d647a80088be3 0x324a32eca3b0011 0xe4400446638ade))) (q (q (w 0x199645b80088723 0x2234ccc4f0011 0x244c00446d39206 0x1c6645d80088dcb) (w 0x2239dc8d90011 0x22540044743947a 0x1d2e4bd80088e8f 0x223a7c8dd0011)) (q (w 0x2404004405780ae 0xbfe17f80088eab 0x223adcc410011 0x15bc68c475f9112) (w 0x1db649280088ed3 0x223b8cc850011 0x31dc004468d8d1a 0x1dd66a680088ee7)))))) (q (q (q (q (q (w 0x22267c4cf0011 0x15bc5fb477992ee 0x1f4649d80088f6b 0x223edc8550011) (w 0x2cd400447eb92da 0x15be2b78b009007 0x2240cc9a10011 0x2bfc00445f78bee)) (q (w 0x207e33589ac8013 0x46e2db84370235 0x147a41bc6dd0ea5 0x1fba42ac4ef158e) (w 0xdc07a485f9676 0x21861cf8ada81eb 0xbc457b870713ae 0x8bc14a8bf30d7a))) (q (q (w 0x19642cc81f9045a 0x4041858c3e90db 0x73c6b548759aa6 0x266002809890f7) (w 0x25e2217c005085d 0x14261487f800a 0x1c2e002870a8987 0x1d72302c0050c09)) (q (w 0x141bb475d800a 0xf8600283e086ef 0xde21efc00507bd 0x141b94379800a) (w 0x20d6002883486e7 0x161a3e3c0050f8d 0x143f04587800a 0x1fe600287f88fc3)))) (q (q (q (w 0x2082441c00518d1 0x140474821800a 0x21960028864811f 0x6623a3c0050e8d) (w 0x1417f4199800a 0x2226002891085ff 0x12623bac0050ee9 0x1437b4499800a)) (q (w 0x224e0028d408def 0x279a0c0c0050301 0x1414c4895800a 0x4fe002813e8533) (w 0xc02002c0050c19 0x974118460d8392 0x94c0dd425d845e 0x2dc04c41bb859a))) (q (q (w 0x2de1b0828902be 0x4e60c781390331 0x2e9a44dc0fd0131 0x22de19483530396) (w 0x23c45dc0fd1211 0xad41ed87fe9183 0x23260cc81249187 0x8b40cc829306c9)) (q (w 0x84618581ef0422 0x37215bc2b70131 0x7bc2bb88d9843a 0x2e34175839b0bc2) (w 0x3ac327833517e2 0x23b636e886891bb 0x2fba477c0770d39 0xe9407d48f58cc2))))) (q (q (q (q (w 0x61e0c384c29203 0xb1400b490386be 0x10c3ed49118586 0xc544f749138066) (w 0x249615a8cc09243 0x17a2495c54d06f1 0x303c3ff49338506 0x77440a4939924a)) (q (w 0x241249cc7931272 0xaac42e8821008a 0x157440a833f0612 0x12c43d889f3196e) (w 0x257460185d90e1e 0x24e443e866b13fe 0x1dac2d983570dea 0xcbc3108857105e))) (q (q (w 0xcfe3c989250ffe 0x157618482ab1005 0xcfe19f8cbd10f1 0x181212bc25707c1) (w 0x332c3e646f58fc2 0x28dc434433f867e 0x7bc514433f867e 0x24161638a289043)) (q (w 0xacc514493983de 0x20842be48c7918e 0x188416982b30c56 0x188c49c857c9043) (w 0x138249cc6210d06 0x17342b380b50c82 0x72c3e685b31272 0x227443c8821037a)))) (q (q (q (w 0x165c1978871073a 0x4045c94821908e 0x24943ff833f1042 0x1f3414d88b69043) (w 0x215c185830d102a 0x26bc463489d821a 0x2f4a463c1cb0536 0x2e4c438888701c2)) (q (w 0x18844c1862d1186 0x221e4238597113a 0x221c0eb841b10d1 0x20bc3b588c70f9a) (w 0x165c44e832f10ae 0x1aac40a441b908e 0x165c44e88210836 0xcfc49287ff108e))) (q (q (w 0x32fc10881428837 0x166446282b305f2 0x1aac09f87cd0396 0xcfc1858661065e) (w 0x20a2108c9250ffe 0x1f340e585990536 0x43419788571112 0x24943ff8661067e)) (q (w 0x84440a80410836 0x11d466888688423 0xcbc42b882f0ed6 0x7642c889888567) (w 0x21e220dc32f0bae 0x846159841b0422 0x343a410c89d1725 0x20842cc87cd061a))))))))) (q (q (q (q (q (q (q (q (w 0x1ffc10881010cc2 0x1c62108c33f124a 0x221e1d284a31776 0x221c423859d1041) (w 0x168c41048878202 0x15c33288470f9a 0x15e080888710f2 0x1984353838b0641)) (q (w 0x15c03b8b9305ea 0x24943ff833f1226 0x208217ac6790422 0x19043f546a794ee) (w 0x1a9c186820f05fa 0x1ffc330833f05ea 0xe9a17ac211124a 0xc343e8874700ca))) (q (q (w 0xf22353c05705fb 0x85c04c84370566 0x16c0e089130726 0x3f403b8549002e) (w 0x29dc5b1401781f2 0x72c197801710f2 0x5e07e86a70f9a 0x168c2c68b6310f1)) (q (w 0x72c00b8847074e 0xbd407e86a70f9a 0x1ffc197821100ae 0x1ec200bc33f124a) (w 0x15e07e84c304e6 0x332c3e6890719f9 0x188404b80570616 0x24943ff833f002e)))) (q (q (q (w 0x15e0e0875e802f 0x153c2b382890431 0x169204bc9130086 0x27044c382118cee) (w 0x31fc1d342198086 0x176c10c85dd130e 0x10c03b843f012e 0x16d44c940978066)) (q (w 0x9ce00b8cfa8433 0x77c104821d182d 0x8bc12f8aea8567 0x1e4c2cc884700a2) (w 0x25d212fc1f904e6 0x296c43d884715ee 0x21e453b85d7039e 0x21a424a86ab012e))) (q (q (w 0x193c13987930f9a 0x21ec57b40978ffe 0xcfe3278a5b05eb 0xcc09788230ebd) (w 0x5c3f38d430086 0x175c53b833e887f 0x11941cd843f10f2 0x125421e80eb0f62)) (q (w 0x193c13987930f9a 0x15a21fc1bd0ffe 0x229c42385850a76 0x21e453b85d710f6) (w 0x15e438828f0f9a 0x178443e86ab001d 0x3a449188cd067a 0x9cc3c9859903f2))))) (q (q (q (q (w 0x32fc37a88248a77 0x12c35e454f8d56 0x153a2c2cb0d0462 0x16c463a46a78cbe) (w 0x153443887b511f2 0x21e458f81e315ce 0x9cc3c988691946 0xa1237ac0170fce)) (q (w 0xa5419d85e504b6 0x11c0288ac910da 0x21f44ae825d0096 0x7e437a853b0d4e) (w 0x68c0f18ae70ffe 0x215c417876b163e 0x12542cc8ca310f2 0x1f9c139879310d2))) (q (q (w 0x16c446a4285802e 0x1734651887904be 0x97e00b87e7050a 0x2b9c33389431a85) (w 0x21e412f87ff0606 0x5c3f387cd1946 0xdec0f18b0484bf 0x1f9c43488f9163e)) (q (w 0x97c438453b802e 0x21e414285cd0a76 0x244212fc7cd1946 0xaac4ea89bf0046) (w 0x5c3f3825f061e 0x6dc102875c8047 0x6f42db8c83182e 0x156c3d88b1f108e)))) (q (q (q (w 0x175c2c8853d0812 0x97c187802310f2 0x8e00b87e710d2 0x1f9c01182b3163d) (w 0x72464041b7802e 0x15c47e8b1e840b 0x5c3f38869087e 0xb7c0db8023040a)) (q (w 0x15e00b87e70582 0x5c3f381af163d 0x5c3f388bf00ae 0xdec47c887080af) (w 0xcc633856907da 0x21a401182dd0086 0x6de02b80170fce 0x227c565814f01c5))) (q (q (w 0x2ba45a9833f19be 0x175c0e78d051666 0x20bc3b5887914ee 0x19ac32787cd10ae) (w 0xc3c04b887d007e 0x15c18187ff0046 0x9cc3c98869092a 0x36a04bc0170fce)) (q (w 0xbc09b867d1132 0x6dc4e08b97130e 0x319c2d385db0ad2 0xb7404b80430066) (w 0x1f9c011805705b6 0x205200bc273002e 0x9cc3c9801711da 0x8e165871a802f)))))) (q (q (q (q (q (w 0xc3402bc0f91725 0x57c0ae891a812f 0x57633b82b681c7 0x664105899d1215) (w 0x6de216873a82bf 0x134426b8b9d19d9 0x8ec624425f93fe 0x9ce212894a8477)) (q (w 0x15e2142cc2d14a1 0x3012159c411082a 0x127458e42b7890a 0x18842cc82b285b7) (w 0x253421788f0867f 0x7a204c4330d52 0x1aca217c84f0656 0x203415588f70ac6))) (q (q (w 0x1042048863085e 0x1942198b8f078e 0x2482204c5b3094a 0x28443fb442f8556) (w 0x92c0de830d0652 0x5a221fc065048e 0x1d5c095850b01fe 0x1ea40c0884f091a)) (q (w 0x203421f82a50f8e 0x6062d98621085e 0x1ea221fc49b0dc5 0x103c291816b0c0a) (w 0x203443180170826 0x6043c5849b087e 0x20320c0c863002e 0x1b7424a87570532)))) (q (q (q (w 0x604204878b109e 0x20fc2e3862110c6 0xacc2c0859703de 0x1f1420a84110c42) (w 0x16441594181867e 0x606310818110b6 0x104c20a86210d21 0x181214cc1810c46)) (q (w 0x1ea4195880d032e 0xcfc31582d4867f 0x6060c0829910c6 0xa6624684d50a39) (w 0xcfe209840f109e 0x213a0c0c181002e 0x104c207851d09aa 0x103c2c98a5e8813))) (q (q (w 0x3ac233443f8822 0xb6e2d182da8a77 0x1b4a2b1c491109d 0x18842e388630cf2) (w 0x135458d45818302 0x1d5c2c080170b27 0x158e3108563109e 0x2422c0c59d14bd)) (q (w 0x1c4a310c28f074a 0x1ace00a80130016 0xc842f9800f0715 0x28b433c8c970c6e) (w 0x18140cb86ab0fc2 0x65e0cb8016801f 0x5a1c5c6ad002d 0x149c00b46058d5e))))) (q (q (q (q (w 0x6560ca80168a4f 0x5a0c8c191002d 0x10ac00b46a98d52 0x137e26f80168857) (w 0x5a218c431002d 0x13f400b45018a02 0x13fe27f801689fb 0x5a282c505002d)) (q (w 0x14a400b45038a06 0x10ce21980168a53 0x5a21ac435002d 0x10e400b452b8a56) (w 0x14b629680168873 0x5a252c4a5002d 0x128400b449f893e 0x6760ce80168943))) (q (q (w 0x5a26ec4dd002d 0x62c00b44fb89f6 0x6260c480168317 0x5a0c2c185002d) (w 0x66c00b419f833e 0x14e629c80168337 0x5a297c52f002d 0x14d400b45338a66)) (q (w 0x14c629880168a6b 0x143200bc537002d 0x1454287450d8a2a 0x144628a85108a1f) (w 0x12a20d0c5150341 0x145425344a98a2a 0x145628a86b0894f 0x225a29bc6ab1459)))) (q (q (q (w 0xc241b046ad885a 0x1ac625189008d5f 0x2cf2217c5b7085d 0x194c56246d3865a) (w 0x1bd618589028dc7 0x57a38dc3151005 0x19540a8415f862a 0x3de2cd80f682a3)) (q (w 0x35b232ac657056d 0x5341a4473b829a 0x1d1e32d8a088693 0x20923b5c65110b1) (w 0x67429c406f80de 0xdc44294793894a 0x18623d8c49f0f53 0x1ed604c84c30756))) (q (q (w 0x14bc29c8161033e 0x104c2088b808f9b 0x1f9e2808a4e8fa3 0x1ffe208840f0b01) (w 0x1b743c548038922 0xb7c5738307101a 0x14042e44815857e 0x2096219861a9043)) (q (w 0x11823e8c7d1109d 0x218a417c43d08f6 0x192c15948478b8e 0x171a42bc5910a7a) (w 0x78c38948598c92 0x21b642c886290d3 0x1924326882110c5 0xf2c042808300fa))))))) (q (q (q (q (q (q (w 0xb6a410c3cf079a 0x285a438c411081e 0x14f415948798986 0x21ee28088468567) (w 0x216642c86a910c5 0x211a43ec5910565 0x221e20488478d52 0x289c3ad80d70e25)) (q (w 0x1e2c25083070202 0x1fdc1c5880d0dba 0x193c41088630b92 0x191c324864b0c9a) (w 0x158c3ef8409110e 0xf2c042808300fa 0x191e42783cf079a 0x1c643c5863f0be1))) (q (q (w 0x218c427880d0dba 0xe9432787f70c92 0xf2c1e6864d0b92 0xf3c03e80850106) (w 0x192443186ab0c96 0x211a2f8c647107e 0x21622f8c5f1067e 0x17c642785f1091a)) (q (w 0x1841e382990869 0x103c32e80ff0132 0x128c1d2884f0826 0x18421a83c68533) (w 0x191e25185030132 0x17bc1488299067e 0x70c1d283ed0086 0xa645c088528533)))) (q (q (q (w 0xa6642784130822 0x213c36e86e51019 0x1e2c3e885c9043e 0x20c1e583cd0532) (w 0x21b41e7807d010a 0x1b9632785c68cbb 0x11241bb83910d65 0x13dc2808469088e)) (q (w 0xcfc24f86e510c6 0xfb42fa82090fee 0x1f442e4828f074a 0xf2c042808300fa) (w 0x20340e183cf079a 0x213c14c878b0dba 0x319a14cc65d0f8a 0x1f7c021821b03ce))) (q (q (w 0xdde14c883f0ac6 0x15a21c8c1eb10d1 0xdec51383910066 0x1d5c1da84a10a02) (w 0xcfc431878b05b2 0x103c32786e510e2 0x213c24880430822 0x1f142d185630fbe)) (q (w 0x13de14c883f06ee 0x1244208840f0545 0xddc3e285a3109e 0x21b2151c299107e) (w 0x1acc22586450cee 0xa8c4b785650bba 0xafc0198c670722 0x1f7c27b87f70392))))) (q (q (q (q (w 0x10c14c883f0ac6 0xa8e401884e8533 0xe9424f84330781 0xe9424f83c086ef) (w 0x158e28286a289ef 0x213c20984f71081 0x17d620484330382 0x11ec24683770b91)) (q (w 0xf2c042808300fa 0x70442783cf079a 0x17241d2832286ef 0x1f4324864d10c6) (w 0xf341e580850106 0xc8e0e085f1079e 0x127c29c887f0a5d 0x19ac6268803107e))) (q (q (w 0x186c03b83ab10c6 0x213c1ff84010c22 0x197614c885b0be2 0x10441e383a50f51) (w 0x9c3d8884f0826 0x104c208865d072a 0x20fa1cac299109e 0x10241ca81c10546)) (q (w 0x20fa151c29910b6 0x103c2c781c114be 0xa6442d884f0822 0xdfc6ad8558872b) (w 0x218c41f80770b3a 0x213c30f86490646 0xe5414c885b0be2 0x216c3ff884e8647)))) (q (q (q (w 0x17d441f43958532 0xa8e1518323072a 0xa8c42785930865 0xa8c2c0883e8547) (w 0x216c4278411081e 0x140c38542a38532 0x14bc29c86110c36 0xf1c01383ff0802)) (q (w 0xe940e0843306ee 0x123424885c9107e 0x1f4151847508f6 0xf341e580850106) (w 0xa642f8884f079e 0x1f7c40a884e8533 0x5a151c2990302 0x11ac2f881190866))) (q (q (w 0xaca08cc2a3093e 0xe443e2885b0b3e 0x197c23484491106 0x1f7c32585c710c6) (w 0x216a151c2990302 0x462159c39110fa 0xaca08cc49f0546 0xa640c087df0c96)) (q (w 0xace42b82988547 0x1f7c42782a31029 0x127c08282990302 0x10d40cf8016820b) (w 0x10ac0c580168547 0x19dc23686b30212 0x218c350863b0cea 0x1fdc24f85f10dca)))))) (q (q (q (q (q (w 0x3fc0474109820a 0x1940ce812506ca 0x17cc04c4125893e 0x18ec23681030647) (w 0x197c35086a30212 0xc3c09286e510c6 0x1fdc14c81810fbe 0x17c424f82a3020a)) (q (w 0x4262cc8c068207 0xa6432584150822 0x49408187c4824b 0x3c2081c1050fee) (w 0xa640c087df0356 0xdde42786dd0f16 0xe3c1df84e30a5d 0xb0c2a68b110ad2))) (q (q (w 0x934144812701aa 0x17c40f385b511ce 0x1940828119093e 0x1b743c587c50626) (w 0xa640c087df109e 0x40c406837710c6 0x1fdc1598b130212 0x1f420a8411020a)) (q (w 0xf341e580850106 0x40e14c864b079e 0x1fdc53f86db0f89 0x1e2c2508a4f157e) (w 0x2c4c01e84150dba 0x40c41f8491087e 0xf2c1e68083109e 0x1f7c1e7807d010a)))) (q (q (q (w 0x3372082c2990302 0x1f7c20a84111786 0x10fc58985970302 0x213c14c864b0922) (w 0x2141e583cd0106 0x293a03ec3cf00fa 0x4943c587f70942 0x203403e87c510e2)) (q (w 0x40c41f803d020a 0xa64325887b0532 0x20e0c5809880fb 0x104403e882f10a5) (w 0xa64325884f0826 0xc3c600407d867e 0x40e26a8a7c810b 0x15d41784105891a))) (q (q (w 0x10f4075862f08ca 0x1912084c64f092a 0x103208cc4c70992 0x13fc29841258982) (w 0xa262ff85628303 0xa6630283630986 0xace31582e70af9 0x259a161c6f51445)) (q (w 0x83c3a7433f802a 0xe461c78ba286ef 0x46003801103d9 0x50a0f6c5030a69) (w 0x1f44eb4395835e 0xf3603e86bc8797 0x1b321e7c07d0e1d 0x1f4043440980fa))))) (q (q (q (q (w 0x103603e86ce810f 0x1c52207c07d0d85 0x1f437f441180fa 0x105603e86be8827) (w 0xf4a215c07d0d69 0x1f458a43d380fa 0x10fe03e8710886b 0x2bb2232c07d11c5)) (q (w 0x1f4558446980fa 0x5fe03e817e88db 0xd1a260c07d12f9 0x1f45ed434780fa) (w 0x158e03e8be0898f 0x28fa2c0c07d17e5 0x1f40bd459380fa 0x106603e841882f7))) (q (q (w 0x2eba2a0c07d0a81 0x1f46a345c780fa 0x17c603e89b88b93 0x33b22fac07d17cd) (w 0x1f401a465d80fa 0x1ace03e8d4e806b 0x347a35ac07d160d 0x1f407946bd80fa)) (q (w 0x1afe03e8bc681e7 0x35ea214c07d0851 0x1f42ea46c380fa 0x1b3603e889e8bab) (w 0x80a367c07d0e2d 0x1f44a8420380fa 0xe6603e83988db7 0xd22372c07d155d)))) (q (q (q (w 0x1f4091434980fa 0x1bd603e8a568247 0x20a237fc07d165d 0x1f440f470f80fa) (w 0x1c4e03e8ba68e23 0x22da38ac07d1759 0x1f42c2471780fa 0x97e03e825e8b0b)) (q (w 0x5fa03ec07d0509 0x5043ea42858142 0x1c6638083ce8283 0xb6447743898712) (w 0x1d5e0cf8c288e9f 0x17aa006c2f70019 0x1a1c1bd85cd0066 0x62c3da475b940e))) (q (q (w 0x32323c5c605033e 0x14e425e87a99382 0x206c3028433002e 0x1ed610b8afa8f63) (w 0x14e41e38a1b004d 0x127c1d2878b09ee 0x2c3a3e2c4330382 0x131428847d1832e)) (q (w 0x12fc0c481808a23 0xe3c109801500c2 0x13dc1f685ad078e 0x10cc2d5828f074a) (w 0x1ec20c0c1c1094a 0x10cc0e08043001a 0x129440d819d0c0a 0x11ac10b86468427)))))))) (q (q (q (q (q (q (w 0x129408083ed074a 0x12f44d141818302 0x191e0068539002e 0x443d8c1b11125) (w 0x25bc2ed867b0b96 0x4602182f7141a 0x1f7e5948a7108d9 0xce45eb840f0e29)) (q (w 0x1fca3fbcacd066e 0x1fda3ffc67b0cfa 0x209c19687f78cd6 0x200e2cc88110ec6) (w 0x136a406cd351021 0x1b5455183f31af2 0xce435e817312ba 0x12245668353066e))) (q (q (w 0x33c44941738c92 0xcd43fd85490022 0xd344b78a0d05ee 0xa4c40681730f1e) (w 0xbdc2ed88670c2a 0xcb43b188270b56 0x168c42188030866 0x166410f8cc50b1e)) (q (w 0x23ec40846d59022 0xc9c22587b09007 0xb1c33e81190c8a 0x200c19a87fb0392) (w 0x25742e685670aca 0x1fcc408858f065a 0x168c42189c10daa 0x166410f8cc50086)))) (q (q (q (w 0x2ca420786ce864f 0x12bc335832d0d06 0xce419b8763104e 0x16ac0b988668897) (w 0x27fc4e087f30536 0x10c3b18827065a 0x17aa0b9c44b075a 0x173421483bd06f6)) (q (w 0x1a144ae8b2907e6 0x2c84028866b065a 0xcdc19c81731086 0x2b320b9c0330ec6) (w 0x5ce0b98827065a 0x1d8c4138c130fbd 0x3154435444b9022 0x20443788173095f))) (q (q (w 0x6f42d34173864e 0xcb414d89c90e26 0x19ac19686830b9a 0x20440b9810d01e2) (w 0x1cac2f34173864e 0xdde0e483768dab 0x1c4e2ed85dd0fe5 0x1a82395c063048d)) (q (w 0x20923d8c65f0a02 0x3c3d647df8b6e 0x14b629683649007 0x1fca406c19706c5) (w 0x32a45cc831f04ae 0x35c47e875284af 0x207e1888815819e 0x73414a829d0795))))) (q (q (q (q (w 0x14407b8aeb150e 0x207c3c7882183f2 0x1f8c4218599104e 0x26543c7482594da) (w 0xbc415a87e3103e 0x210c0fc864b104a 0x20a6651886a904b 0x10cc1e34825904a)) (q (w 0x1b3c20c843e905f 0x174c2ec8763104e 0x1e3c38b8416907f 0x19541db44178536) (w 0xede4218b2100a2 0x21062d8894516a1 0x1b44383838d076e 0x1af435a84290fc6))) (q (q (w 0x105c59489970896 0x134425884b302e6 0x272459c8339107e 0x17342ec886b11f6) (w 0xa6c3b1895d123e 0x1eb21dbc345064e 0x67c04c44178fc2 0x19244f9419f8316)) (q (w 0x1ad624f852e8897 0x12fe14783a5097d 0x138a368c5050d41 0x19d43f944e387fe) (w 0x1dc0db869f0cee 0xd840c5808e836f 0x2f023f0c30f06be 0x1daa41fcd7701a2)))) (q (q (q (w 0x5a423c48509d6 0x1f22427c53307f2 0x20fc3d648539876 0x30ec41487c890af) (w 0x31545f1881090b3 0x216e437830510d6 0x21bc25787e11021 0x22ac36d881090c7)) (q (w 0x1fec3b1882710c6 0x21643c787c910b6 0xaac25788108db7 0x1b6e3e4886f0db6) (w 0x1e3c15581dd1021 0x216e36d87c910b2 0x1e3c36d81dd0f91 0x216c1af46db90b2))) (q (q (w 0x1f2436d8811061e 0x20c00b46db9052 0x10cc28082a30a6e 0xa8e19686868107) (w 0xc44414c0050f59 0x153e16c854e90b3 0x212c0a3485b8db6 0x13343ae812b049e)) (q (w 0x20a434087ad06aa 0xa9c15787c9039e 0x175c14984c30556 0x2f7a425c66b10d6) (w 0xbb434989f303ea 0x1192431c66b0c92 0x203424d83d9153a 0x22c4431833d0676)))))) (q (q (q (q (q (w 0x2dd45a986810c56 0x1fec3e48cc5039e 0x20a43d68303061e 0x21ac2eb8763104e) (w 0x212c33588590f1e 0x212e36d885b10de 0x175c34186690b49 0x12bc437832d10d6)) (q (w 0x1b6e36d884b1022 0x27042ed82110fe5 0xb6436d8043036e 0x6dc1368842836f) (w 0xa6c36d891303de 0x21bc3fb81728423 0x209c1a2832d0422 0x1ffc12b41738ec6))) (q (q (w 0xb0436d80431382 0x95e16e8c668423 0x20a402180330422 0x1eb406c81731022) (w 0xcc12b41738db6 0x5cc3e442118086 0xcc5b085ea82e7 0x257212bc0770b1a)) (q (w 0xc3c414426d865a 0x173413688110fef 0x1b6c0b981e71032 0x31fc0db83a684db) (w 0x9b4437858d00ee 0x5cc0f388190e26 0x13f43a741738db6 0x5ce0b98d82836f)))) (q (q (q (w 0x9b6408832d0c15 0x283414583f7072d 0x1a240f385b30ada 0xe5e0b986db04da) (w 0xcb44ff83b70f59 0x20441cb87c9076f 0xfdc09b87f2872f 0x28342b687530516)) (q (w 0xedc3e481e70806 0x16c44a281730d12 0x1b6c1368811072e 0x1c4a145c7f704db) (w 0xb045a889451952 0x25121cbc6db0f5a 0x20943e443b78e26 0x16c413681730516))) (q (q (w 0x130a145c6db072e 0xc0c587835f01c6 0xe5e266853481c7 0x9b414580e30ff5) (w 0x50c0ae83b68517 0xaac15382af0ff2 0x2bec18181730db6 0x30bc145886f0cc2)) (q (w 0x576145886f0606 0xede1af82a7082d 0x233a201c2ab06c9 0xedc6b444178572) (w 0x105a1dbc28b10de 0x130c14985050532 0x1a8c15c88d28533 0x1fcc21683c68573))))) (q (q (q (q (w 0x142c28480410952 0x2bac02288430572 0x8b40de8a0d0462 0x1b6c145886f0532) (w 0x7e42cc83110f1e 0x1fec0b9830f0f92 0xedc261829302ba 0x20e24f8082808b)) (q (w 0x20942d8804506c5 0x1fec1db830f0f92 0x11636d817302ba 0xa6614586a710dd) (w 0x18b414186330b01 0xbc417588cd022a 0xa64433848901d6 0x16640fc804502d6))) (q (q (w 0xc3c18887c90f1e 0x192c0ae87fb076e 0x1602022c173104e 0x8c417886fd122a) (w 0x1f2414d859903f2 0x1964413832d03ba 0x2044145886f02e6 0x23320aec0eb008a)) (q (w 0x2844c8840d06b6 0x2b8c5858c030666 0xd4c47d86fd0462 0xcb414d859903f2) (w 0x1d8c41388530143 0xa2c0ae878f02e6 0x32820aec0451022 0x19bc20881738d9e)))) (q (q (q (w 0x300c04d840f0e2a 0x19e437b86fd173e 0x219c32f8763104e 0xcb4145886f02ba) (w 0x219c28580451022 0xa66145886f02ba 0x574433865f141d 0xa6614c828b10de)) (q (w 0x112438988950acd 0x283a1adc63f088e 0x219c32f82990a02 0xa66145886f02ba) (w 0x18043348bbf0a69 0xd4c0b586a30d42 0x114408829b065a 0x21bc14c87fb0cc2))) (q (q (w 0x1b6c2d987c90516 0x1b4c0b1878e876f 0x16cc3e482990ff6 0x105e02288110db6) (w 0x21bc20b8501076d 0x22cc43743b78516 0x105e14c87fb0516 0x1e3a224c3051159)) (q (w 0x1f240b1829b15de 0x1c4c28088650892 0xa2c43784170a0e 0xcb436d82990ff6) (w 0x22c0451022 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,160627567726412864958653021312499385942020),(2,140750441873565),(4,140754603130982),(5,128657491853445),(6,9445791439210440949862),(7,17114341533),(8,8671014675663201566822),(9,128657491853459),(10,128657491853475),(11,9445732883617782431840),(13,3246897202089729138693),(15,69824693149756),(17,9076626847212990832787),(18,70125077104573321095487640),(19,125358017388681),(21,15302434957),(25,15638241382),(26,3541982045879048273929),(30,13423403111),(31,6107627605),(32,14362927207),(33,15369789542),(34,1153058957990207572),(41,9740061028098951421956),(42,9740205143287027277828),(43,1148519072331407507),(48,905319193217540233),(51,756688309946753156),(52,15772442726),(53,534850550051423522048869318800),(55,1153061708849922226),(56,486445941139406884),(58,547232368000773152476685869201),(59,17114718310),(62,119687641093485104277766204),(65,9445881501855260352608),(66,140200686035113),(67,1823983139865886726),(68,9076870068534930620518),(71,106114751733918),(72,9076843043636752203878),(73,9076870068534930358374),(75,1148518521636069523),(76,11678236816),(80,311992022949801648114515648518),(81,468396903785332753),(88,77380661420835825108852808),(89,8560118005452542083217),(90,77379960349964539169898641),(91,9445602261634322325655),(97,55531042054180),(100,117658147291287),(101,14363025563),(110,1071984267951915110),(111,9076870065234516426854),(113,140750441865397),(120,125352848924696),(121,180759195041015678651917811721),(122,212945636025510547506212257796),(123,3800358072196287201305),(125,9076770979995400216723),(129,53332220223548),(130,6510256188),(132,36876037919385274512982041),(133,8449545644995675234437),(135,4362526773),(139,100067035119783),(140,1108009767845380251),(141,905332389907341457),(142,3579091737044815364113),(145,217709007093820),(146,1108009768114151602),(147,819750800901554279),(155,1794195),(156,58337238589485757005750418),(157,106115087179830),(158,57181383393321),(159,1148524020133863577),(160,828762398336139316),(161,783718705347706983),(168,571991241227755547),(174,1153021016248320055),(175,58337423097463289532391577),(177,118209782390937),(185,15052980062794040229948),(189,19344510362924130062434310),(191,29016581061176261829853190),(192,574473397164594652662899458144),(194,88521357631584),(195,106114751668377),(196,88521357598816),(197,106113677910112),(198,1031423831544315944),(200,88521223381088),(202,88521223315552),(203,106113677893728),(204,106114550341785),(205,88520954880096),(206,106113677860960),(207,106114550341728),(208,5940563246247708852321),(211,8707908163813707972808),(213,125906229338152),(219,9445881521097921052768),(220,6778748969),(221,1017909734395904163),(224,15638012006),(225,128108474212454),(226,14647012061239056580612),(228,16577388646),(232,128106594902118),(234,3837377684775725506565),(238,140199074471961),(242,128654740119714),(246,77379369991116979216572512),(255,10846928735012546469922),(256,10847144907794660253730),(257,141574247927619703263784386341938000871428),(258,101167352037478),(260,92919941062758),(262,96218610196582),(263,100616656707686),(264,1031434278247243878),(265,628942758376426354819312910400),(266,100616522457190),(267,100617059360870),(268,8449626709787021705349),(269,128108473950310),(270,15637749862),(285,38387896309796549677015065),(289,2576158204948905274243567503949862),(298,137454725513391),(299,9445881513402011557990),(302,468407899102953480),(303,38386973738388089511223302),(309,130307899932826),(310,1153027069870858324),(313,29319144566479895058849804),(315,3247018808627530489881),(317,3006729),(318,1144013822027341950),(322,29016581061176261829795846),(323,6778445877),(324,9445881513948277366880),(325,140749636100180),(327,16577650790),(332,140749635747895),(337,7248511041),(345,35667149065308140458106903),(347,4353895523839958990921),(348,633902377584723815548248727590),(353,140750441865369),(363,59380608049205),(364,17114783846),(365,360328107062009881),(373,34088551759894),(375,15235047526),(377,1026919682362122292),(378,19608303688155191019531582847454617625),(379,16040943718),(382,77076917031147808721412198),(383,7121267468501817434214),(398,1392794),(401,140203772854416),(403,864760954490617897),(415,8634058123377103929509),(419,240180317295747901310437031942),(420,19042832368891128478564358),(421,122606016749714),(427,1787965339976769542),(428,38387195193896963911598121),(429,8560320692727561232468),(436,89070240825411),(440,423386749323616326),(441,108312768168068),(442,109412279795844),(443,1071982617677865062),(444,124805442584708),(448,1004359347591618633),(452,262470492258837264976979705860),(453,141304358510688),(454,11953940565911115702276),(456,8707894651364149108905),(458,783718705347731559),(459,9445732879216514170973),(460,262470491963644306756775067654),(463,179226167279687),(464,179227241021511),(465,179227241136199),(466,118210990497894),(467,14362935495),(468,140203773485158),(469,16040452198),(475,1153049612141371476),(481,7969961829224621981798),(482,8707894626622721196185),(485,163424709612943488351884935172),(486,1783450743219552262),(487,1783483732595408962),(489,1824016129241743426),(490,218258830065735),(492,7248552027),(493,118209782292633),(494,436900846807654432),(495,120407396073604),(496,129203489095812),(498,14831771733),(501,1148538865957134493),(502,1031442525658071142),(509,1153052362061488304),(510,70126146975197199670255779),(513,1153027619828342944),(515,67074236227621),(516,1751925545827958790),(518,1765436344710070278),(519,1841997538375368710),(520,1837526928123854914),(521,1769972933713297474),(522,1806001730732261442),(523,140752388005972),(524,15089873537195483340806),(525,6913040437),(526,70125667499472766603804774),(529,18445188629502782599727253331441336326),(531,1416241615949024695872086655212401595296907270),(532,29017208385589903601303558),(533,1751958535203815490),(535,905329639316308121),(536,14027432032),(537,14027399264),(538,2150158273793652753701125407055888),(540,14026940512),(543,32040076413534074370097218),(545,4353854989794112364566),(549,8523595838),(550,5704884284),(551,59380406591561),(552,125357748199527),(556,414379549934559237),(562,262470491963644309505084358662),(564,14462819345579271913478),(565,999917878962077846),(566,14610393299268996825094),(568,574469467897426504574728593493),(572,463922444504834121),(575,3579091739247999787025),(577,4685909891718998056985),(581,4538430527368699109414),(583,436900846605959193),(588,7416419875631530279070),(591,119311441666144),(592,119311441272928),(594,119310501748832),(595,119311374549089),(598,9445881498006969516134),(599,125352849080385),(605,109962437927015),(607,8154447287659701805158),(608,38083524784854321131028486),(609,12953460894),(611,17614238560733868625210678562731196422),(613,999920078253867162),(615,574464024742419781414476505113),(622,121510732996704),(623,121509793472608),(624,9408663734191557648528),(625,121510666215580),(634,58156118377636503188470741655317889046),(635,70125630574459423805980768),(636,12913288357382577635358),(637,122610245099616),(638,140202699612256),(639,122610244640864),(640,140202699579488),(641,122609976205408),(642,140202699120736),(646,1144036915530088545),(647,1004422578033639521),(648,1144036911503073377),(649,40878588658308655252281199112474664996),(650,141304291393633),(651,70126146975193350909665413),(659,122610379333728),(660,122610378874976),(661,122609573568608),(662,77379259283622694468583520),(663,9445732885817342951520),(664,8191345279406278180960),(665,9445732885817342558304),(666,9445732885816805687392),(667,140202632290479),(668,9445723876418527690848),(669,35666780062882018712018969),(672,30529029805961730265759748),(675,14499618279578013556770),(676,1071967224515027046),(679,17114341478),(680,1062975419631042662),(681,129203757678755),(683,9445795925764081000593),(686,106115154387046),(687,125351573872676),(689,14610370803813130453052),(695,8412580081106236006464),(704,163424709797464981081071755273),(705,1062975419899781222),(706,141568431885727010705488292658911910182918),(707,7121267469050499432550),(708,40878466949001495932560044426695204946),(709,34088551882774),(710,140203102093414),(713,29015916919841163460083718),(714,495452590638030889),(722,140754603163750),(723,129757741351014),(724,1108014716520022118),(725,129207046316134),(726,69218936178212807294337126),(727,100616253915238),(733,6778748993),(739,314473947251642101741538902022),(740,29016618026736846693924870),(743,7181475932),(746,250089580044554085397669478406),(755,1648378493627318318),(756,1648386740300103726),(757,1062977070777794662),(759,8781695138458540515430),(760,240187571256507475003938553862),(762,2150175605558333572413412910489606),(763,77078097816448050262253670),(764,6778429481),(770,17248559200),(774,824256599484973158),(782,105558821044277),(784,8560307181928007909478),(803,348487695984125403165219733517171524632662),(810,463922444504809545),(814,27203635143701673105670150),(817,94019519832167),(818,8449433037409784873062),(831,69219341839909105148010557),(837,436900846807425041),(838,828762948696875110),(843,69826371108926),(844,1044943977483362406),(849,140754603065566),(850,33551602663466231138893870),(852,17249067104),(854,1153052361860161737),(855,1153027619761234080),(856,9076766468696171503718),(857,237713201929364845971105841158),(858,77379443800615123703898208),(859,14499438098204019703812),(860,14647012050793696116740),(861,4026966057),(862,14462540113055049785350),(863,2576128490155725788161253572739078),(864,15089733908562725355524),(865,4685905389770114613308),(868,334869920387723469511734305750776665530450),(869,16778715306),(870,262470491963644302907209203716),(871,224307687669826),(872,9445881521099733459040),(874,1783486482448433198),(875,14831943740),(876,14462634679850527547410),(877,140752790659156),(878,5704785945),(881,4685909892270431715350),(882,32039854998554296940249104),(884,3252519),(886,3350823),(888,83571407069208),(890,14610307748470075179068),(893,89070240825351),(894,4362526767),(895,2089328376143321511229624991162374),(896,3252549),(899,3252551),(901,131403519107230),(902,15906726066),(903,257520544789376820230125551640),(904,572010483419619334),(905,130307497607252),(906,1837535724686557244),(907,31435613377605626835050520),(908,1463728159052103746),(909,7121267467952061620326),(913,900808995714924616),(914,6174646332),(915,756693807639068712),(917,70125113921492577663877265),(918,1144003375592931454),(920,31435318297265438485389329),(921,1026909785281298532),(922,89070912028804),(923,15906611327),(925,572022027553349663),(927,963859390498111574),(929,140754603040870),(931,2069038538899434169059723526389776),(933,8449437548707738624102),(935,1153061709118423142),(936,1004350551364132889),(937,89070240825428),(938,101167352012902),(939,140750441554016),(941,8449068203504407584828),(942,95668921409680),(943,609136625364764877852272533606),(944,810737003167514676),(946,864780198695960640),(947,807172572689278726433300611094),(948,9224480022979698409575),(949,455617247499204227614418591817),(950,69217755442460957411967078),(952,1031433178601300070),(953,9076870068531105128550),(954,8707894635969509474406),(956,1108014716520284262),(963,729666712316706840),(965,8560226105037402456160),(966,98966516015165),(969,77379369959587935748825184),(971,140750441750688),(978,819744202422255670),(980,76775423653204022777159806),(981,128657491853468),(984,1153061709118365792),(986,9076667379610643980390),(992,423386199433338905),(994,77379665139018312492826720),(995,11879653534),(998,633895425929192633554361434208),(1000,9445602261084834865248),(1005,1148545463496261734),(1007,9445795925764081000544),(1008,1153027619627016288),(1011,77076990962255236231798880),(1013,1148542162075721830),(1017,128657491853396),(1023,16845996116),(1025,17114341460),(1028,11409809565),(1030,1153027619291373664),(1031,4685936913316762279977),(1034,1031425481885556820),(1036,1062975417483559014),(1039,1031430429687881812),(1040,257522660704736076456588943383),(1041,2023578),(1046,584377823914875376269286883422),(1047,8560262138234951237728),(1048,14698340509),(1050,14698307716),(1051,729663412841750553),(1052,9408803348528852304023),(1054,9408947492308190380210),(1055,828761848581169236),(1056,8707894637618642788436),(1059,55617339782617703767531593),(1063,9445732883617581105248),(1064,7099155351487940967603626408411166),(1066,38387896309796549945917471),(1067,101167217844308),(1070,396351403905458184),(1071,12214337590),(1072,807172572763133256171920867363),(1082,65289927228437015951573145),(1084,5192871329514251331994331001659550),(1090,531473140380360726),(1092,609135718301478805002182271129),(1093,3468384250457521315862),(1094,1053962173263970376),(1095,64681110387066617347891225),(1096,4058752127206357917737),(1097,108312969625746),(1101,824254399589310608),(1104,4026982453),(1105,9076798003793328914582),(1106,117661167190105),(1108,59380540940329),(1111,14647012067838945304582),(1112,468429892825489444),(1114,8560118005452541993105),(1116,463904850171019305),(1117,828762947891486873),(1118,35667370430758769427669033),(1119,12349513892),(1120,58337460022481032725184665),(1124,65289115531160426537730184),(1125,1049448671051579432),(1126,4058752127205888016406),(1128,1004372544080232558),(1131,109963310071832),(1132,1071965574308085862),(1133,100065961246871),(1134,51081801748077405184385049),(1135,463901001410486308),(1136,571992890830938160),(1138,35738154639377),(1140,833265447134036008),(1141,1049449226176331828),(1145,864790645600100416),(1146,1148518522441375891),(1148,5839167556),(1149,4362584105),(1150,125906430894243),(1151,101167217844387),(1153,1153027619828277401),(1154,140200082071718),(1155,828762948092846230),(1156,101167352037526),(1157,869295345141883030),(1158,3691421732),(1159,6174728277),(1161,140203101831270),(1163,9076626847213192241302),(1164,109961364119641),(1166,633895425966095133299619405969),(1167,8523653180),(1169,463904850170945558),(1170,450613),(1171,1148519072331612310),(1172,4686022498755333857335),(1173,125909316288644),(1174,70126146975197199200444552),(1175,9224480048271284650147),(1176,8560118009301034098824),(1177,1648386740300103743),(1178,572024229395619902),(1179,53332220223556),(1182,59380138180693),(1183,106115221495968),(1186,1062977070777671843),(1191,69825297104947),(1193,3837319124235667931153),(1194,3837386664484236722211),(1196,499958389490360388),(1198,8523710524),(1199,7416487432919978786868),(1200,25692736069540179337207812),(1201,59380540940324),(1204,13221158997),(1205,100065826226228),(1208,125357748199465),(1215,9445777926760882086064),(1216,106115020128409),(1217,3557179428),(1218,16778715290),(1220,486445941139144740),(1221,100063477383175),(1223,7932928714643804045465),(1224,38085258972452033805811718),(1225,8560320698774203957381),(1226,40134926082070),(1227,468400752277266437),(1228,100617461989529),(1229,463924643527991334),(1233,1053962173935091798),(1234,396356902134743065),(1235,382846103252631577),(1237,1765480330611736622),(1240,454914145738465353),(1241,486445391383535689),(1242,17047142519),(1243,968375087236694163),(1246,53332018692149),(1247,1031430429688086697),(1248,125909249663177),(1250,138001058816147),(1251,92369244815400),(1252,35738154770464),(1253,531485236082286662),(1254,8449581673792694001800),(1255,391847256133091353),(1257,53332018634793),(1261,53332220223570),(1263,15772082330),(1264,31435650374687562276347921),(1265,30240126844950),(1266,6778486825),(1270,396347005456244744),(1272,396364599655604232),(1273,69826907979838),(1274,4353868500592994476102),(1275,1026926279431553061),(1276,16040419490),(1277,9445732870418139185206),(1279,8523579452),(1280,6174449705),(1281,4353827965997123420182),(1282,553993337607725124),(1283,414379549934518332),(1285,1810485),(1286,129208187396260),(1291,633895425966095133300089233584),(1292,77379960363496781145694330),(1294,1076430138118160446),(1295,34088551882790),(1296,9076626847213796319401),(1297,1153027619761160345),(1298,6510256181),(1300,1148519072331612326),(1301,50583374045252),(1305,106114214789273),(1308,292180448849484069200078495783),(1312,140203706269911),(1314,292183169190877664491053064261),(1317,67076988084309),(1318,140754603131115),(1319,8191327264457341984921),(1321,125359158239364),(1322,117657945448533),(1324,8523710556),(1325,486445941139071012),(1326,3984965149813551734820),(1328,67077457846357),(1330,4161200135),(1332,69826236915797),(1333,130300315967573),(1334,3691421737),(1335,4353823444802960932889),(1337,140204243271902),(1338,109413689352324),(1342,50583441154108),(1343,67103352950386161659338793),(1345,454903698901245960),(1346,8560320698774136848516),(1347,468404600568045576),(1349,14757827656764711682078),(1350,16778698906),(1351,999917878961684551),(1352,9224480046622352752787),(1353,1053962173263904832),(1354,1053962173263806516),(1355,50583441154067),(1356,382836206641291283),(1357,5354813653491273922465216791248900),(1359,2576128492272046993798200480104454),(1360,3837377679278167629860),(1361,3763460089245669244944),(1362,2576128492272047016320048250077190),(1363,69823350890537),(1364,8560320675683184746629),(1365,1053962173263822902),(1366,9113520335361215348888),(1370,5905784839),(1376,1053962173263708200),(1377,69826907758642),(1379,572024230804463647),(1381,172883715516359266756832274683508545830942),(1382,4685932398172464201788),(1383,1144013822027309182),(1385,3837233542096906035205),(1386,1108014716117729458),(1387,12148031572),(1388,8449473578054647521344),(1390,4685909893919766388768),(1391,3837251552646923583513),(1393,468400752277372933),(1394,4685909891720541560857),(1395,106115154485412),(1396,486445941138989091),(1397,3800358068347996520473),(1399,436884902009765913),(1400,140750441676849),(1402,51682885672982),(1403,2393542236975084184354286167466009),(1404,468396903650959368),(1405,1107991623487627430),(1406,1148524020133961894),(1413,468404601037856803),(1414,8052374124127189899089050991738886),(1415,1153027619761332384),(1420,50583441154115),(1424,13422501913),(1425,31435318265738591692202009),(1426,3579064697305511960584),(1427,6778527797),(1428,292766963879583761),(1430,628911625031406149845175746576),(1432,396343706921345032),(1433,3837377679278167367685),(1437,12953501750),(1439,396347005926105113),(1441,69825498619964),(1442,105565264175165),(1443,292185285143085369019565654038),(1444,382846103252623385),(1446,499956736397221924),(1447,4501537032622934736915),(1448,99516675235924),(1449,58830852235305),(1451,67076719550524),(1454,633902075020948267349203140680),(1455,1076430138118160478),(1457,468429890610700324),(1458,53332220239957),(1459,4501537039771236974642),(1460,1053962173263577112),(1461,900819442149245000),(1462,4026966021),(1463,6107603004),(1464,32644834507276465109377092),(1465,4686004479955556556838),(1466,57181383442473),(1467,572024230268117079),(1468,1144013822497071230),(1469,69825297129527),(1470,3837386668332997222408),(1471,1153061709118529719),(1472,51682885673030),(1473,391847256132993049),(1474,14499438109751106387972),(1475,12885426229),(1476,864777446627999785),(1478,4685968438514153873433),(1480,7248552021),(1481,140200082071702),(1482,571992890495377430),(1483,15704875175),(1485,212947450041573385342862540804),(1488,31435318297265438351237145),(1490,490932495651774489),(1492,572022031244836955),(1493,33249297426088779860983830),(1496,89070979194932),(1497,130307497607301),(1500,4362584112),(1509,69825767153749),(1510,3984965149811873849380),(1514,57181383196737),(1515,436884902009708561),(1516,1044961021390299300),(1518,477900472245684983484025339991),(1521,140750441873577),(1522,6510305340),(1525,35667112104275346490728470),(1526,3800421139085892444185),(1532,292180447668748317349927657494),(1534,14462814860124271362078),(1537,876604),(1540,10201342041),(1541,436900846807162889),(1545,105558753910837),(1549,137454725513379),(1554,7248289845),(1557,6980149301),(1558,7181475900),(1559,140200686059696),(1560,59379802636373),(1561,963875879145414709),(1564,1031448570488430677),(1570,7896071203610115440665),(1571,7084364968756828586048),(1577,130307430326404),(1578,8523653185),(1579,125356473598052),(1581,9445777915215808602288),(1583,8449514110450958409861),(1584,572024229798092847),(1585,1107986675685204131),(1586,1053967671761666148),(1587,1044961022799577252),(1590,69826908110942),(1591,463926292795432998),(1592,12148088985),(1593,999917328065290387),(1597,720963),(1598,1107986675685253289),(1600,135252279746726),(1603,1112518865903722660),(1606,1144042962843959422),(1607,9371846778646071795783),(1611,1148555360443310255),(1612,6510272597),(1613,4685936917165052977193),(1614,140203705950303),(1615,9076667379610442473622),(1617,6913040425),(1618,9371972910221762240575),(1619,14832099436),(1620,14698299549),(1621,54429986775078),(1623,15772041391),(1624,8523710517),(1626,3579064689608527888401),(1627,572024230804963375),(1628,8523653173),(1630,827445),(1632,434226),(1633,35666558697448435058401305),(1634,125355600715860),(1635,12148031555),(1636,59380138156092),(1637,434217),(1638,292185285143130405016711774231),(1639,9076820519591300816919),(1641,8560262138234951311496),(1643,531454995149824019),(1644,963859391236481110),(1645,118210453495961),(1646,1031430429688012966),(1647,2576168112700570624422408457125954),(1648,756674562896658472),(1649,16778698922),(1651,59380540940341),(1653,100617462030500),(1655,15905841205),(1657,35667370430758769427734575),(1658,125907034874025),(1663,4362510377),(1664,6913040420),(1665,572010484829167638),(1666,67076987985997),(1667,963835197349601287),(1668,4685909892270431838278),(1669,7895778485578060464195),(1670,1143983581094707253),(1672,99516675227801),(1673,19608181959034339802322495421376831510),(1674,69825498619957),(1675,328789163828871193),(1678,572010484829167686),(1681,531476438982516743),(1682,900805694293991495),(1685,6678464537692285845544),(1686,2576168112700459921436119235354674),(1688,968374536876777616),(1691,85772108750980),(1692,531485236149411907),(1693,117659892129878),(1694,12147957844),(1695,125356473524324),(1698,105565264224320),(1707,257520848090868980952139612177),(1708,14647012054643261980678),(1711,10268344372),(1712,4026966035),(1716,140200686059680),(1717,486444290798067748),(1720,468429893161033796),(1722,531481937547378695),(1724,4353850486194484994118),(1729,12147392536),(1730,9445804936813304217769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfde2b283f70c21 0x1fcc02286390d36 0x20f420b85070e26 0xafc36d83b706b6) (w 0x21bc14c87fb0cc2 0x137c3f940458516 0x198415f806e86b7 0xa2c43782990ff6)) (q (w 0x23f45a84045808a 0x65404c406f8606 0x199407c876c8517 0xede4018c128533) (w 0x3314193891310dd 0x104c4d54417843e 0x16dc21983c88893 0xa044ac89908953))) (q (q (w 0x31bc2bc895302ae 0x14f41bf84791406 0x23fc13e4507873a 0x1e6436e881b061e) (w 0x142643787b716f2 0x14b2285c1e71419 0x129429c452d8c0a 0x1b32300c4330322)) (q (w 0x188c2ac81d5070a 0x7562e78ae90d02 0xb3c19081330131 0x9f647e827c8267) (w 0xf341e5870710c1 0x2a42305c0eb01d2 0x83c1024633858a 0x196620a8a8a840b)))) (q (q (q (w 0xa14089466582ae 0x18143d042858222 0x19ec0f246a78dba 0x1a9c190835f063a) (w 0xd7a353c6dd0f42 0x1b4e18482ab0c0a 0x1a2a150c2a116f9 0x6741b2468b89d6)) (q (w 0xd7237bc6050db7 0x87406e820d0332 0x1c4e2f083150556 0x1db6275868b1aad) (w 0x148c1d98d59045d 0x168c3b6817b079a 0x3b417487130f36 0xd1415b846108c6))) (q (q (w 0x116c1d38485021a 0x32dc39e87a3075a 0xcf45bb864909d6 0x6fc0d642b7926a) (w 0x1a0c12e80490d72 0x179c31485b90b7e 0x1cbc2e38b77056e 0x5ec04383cd07ba)) (q (w 0xb94174877b0eda 0x168c27580eb01da 0x120439e87a30dfe 0xcd43d0833b067a) (w 0xcc5a987b28093 0x1cf4043872f0bce 0x1c0c5ba838c835b 0x8cc1f780210d82))))) (q (q (q (q (w 0x1094345847f077a 0x3cc2f080dd035a 0xbc45bb81ef03e2 0x18b43128629088a) (w 0xcec024846315ea 0x168c275864f067a 0x120439e87a30dfe 0x12622d83ad074e)) (q (w 0x6b61de83ef0d49 0xa0407984230a3a 0x19c407780ed05da 0x222c34b894f0ce6) (w 0x168c37f8049126a 0x1204327873d0f46 0x1c1c36a404989d6 0x189433884610742))) (q (q (w 0x13ac24089350d2e 0xece054851c856f 0x27e04e809f0a45 0x163c15b8c0b0359) (w 0x7bc2f0839b01ba 0x11842bb84230a3a 0x253c17682810c4a 0x1a5c338888b01de)) (q (w 0x19cc532845b1a16 0x13ac3278481126a 0x14c0008200835b 0x1bac1f783bd01e6) (w 0x21c3a385c70d8a 0x163c28e81ad0812 0xe6c2bb80dd0846 0xbb423081ef0502)))) (q (q (q (w 0x189433986710bc2 0x1a5c4a780ef01da 0x2994685888b126a 0x13ac240845b0c9e) (w 0x15cc5bb40018906 0x333412140538c46 0x18a4029846081df 0x3bc17840f389d6)) (q (w 0x18b4172846281df 0x166407980ef035b 0x8743e7424383f2 0x179c2dc855b0066) (w 0xade10081a50b1e 0x147a1dec0430acd 0x7a410c43b38766 0x114c52287468433))) (q (q (w 0x90a1eec3b3087a 0x427584810c9e 0xdc41d98aa28487 0x6b468e8d2d0902) (w 0x1204327843d09aa 0x419d833d09d6 0xeb43f184098cd6 0x3ac22184648847)) (q (w 0x14742dc817b0842 0x193c52c851f0766 0xcf419a84eb0902 0x1f8a210c0010676) (w 0x19ac5bb842109aa 0x1f643a284230fba 0x13ac3278c6c8847 0x205c26a89b0884b)))))) (q (q (q (q (q (w 0x419a8ad91022 0x1e0c572826c8887 0x1e845c4844311d2 0x419a86890a2a) (w 0x1e3c02889f084db 0x1e6a221c4810f92 0x13541ee40498092 0xc44187844308f2)) (q (w 0xcec27584810c9e 0x1a921eec26d0002 0x168c121886b16a6 0x135c3e48443102a) (w 0xcec21084d509a2 0x342c1ee84250002 0x13ac3278d2308b6 0x135441f42438902))) (q (q (w 0x120412182ab17ba 0x1eb2121c3dd04da 0xb044df87b31796 0x12613682430092) (w 0xdc451583af0a39 0x15dc07742438902 0xcf455180f30ae2 0x3be27581ad0676)) (q (w 0x13ac075811d08ce 0x8040e686b681e7 0x16fc2dc826f034a 0x1c1438484130dda) (w 0xbc422285770742 0xf3a0d2cd2308c6 0x14c2de83a10e0e 0x13440d2845d0c5e)))) (q (q (q (w 0xecc04f868b09ae 0x108c024833b01de 0x6b422d8d0b0cd6 0x13ac2408c6d0002) (w 0x2e243d040498c9e 0x3ac02486e280a7 0x108c2408d3d0f1e 0x27c0248370813f)) (q (w 0x1022024c48109d6 0x27e27584d50486 0x1cbc10f82b701b9 0x18a41cd85770dd6) (w 0x119c043844303de 0x47407989e308c6 0x178404f878f01d6 0xcec19e84eb18da))) (q (q (w 0x193c240898b0002 0x602482e1056a 0x1f22043c9250091 0x10cc308409f9466) (w 0x3ce09a831c81df 0x5a08ec67116cd 0x29c2c941a58c0a 0xd3c34985e50e76)) (q (w 0x193c19a8acd11c2 0x29e335873d0f46 0x80630283610f41 0x29c3d08311033a) (w 0x24943ce810d010e 0x6741a28200814f 0x24943ce80870622 0x90e19687a08403))))) (q (q (q (q (w 0x1b32053c0a70402 0xf943d642018576 0x31435387ac84db 0xc3c47f88bf1a56) (w 0xade160877b0f36 0x118c27882f5087d 0x2d4c52d88b10c52 0xadc2cf81cf16ea)) (q (w 0x21c32785d714b2 0x3ac3d084890f46 0x5fa15bc0a70ef6 0x345c68982f5853a) (w 0x273c0848af70676 0x3ac39e80870c9e 0x1dec3e084f30912 0x5fc08a4109814e))) (q (q (w 0x345c0288295053a 0xcec5a68b8c87bb 0x45417a823287cb 0x21c08483e50b02) (w 0x1224075873d0f46 0x1dec3e084f30cd6 0xcec1754109814e 0x44c5fc85810442)) (q (w 0xf963c585348443 0x163c2cc86050866 0x8841ee81090f4e 0x193c3e084e509e6) (w 0x122439e87a3010e 0x1ecc4df879b04da 0x1dec07582c1056e 0x4263d687a1014e)))) (q (q (q (w 0x1dec08486dd0f59 0x18143cb4109814e 0xcf419d82848443 0x4243ce8b950b16) (w 0x29c3bd80eb0912 0x14e2084c0870e7a 0x10cc255426d8866 0x188215bc5350a66)) (q (w 0x48a104c2ef0412 0x62404c435786ae 0xbfc38d41898336 0xaac0af835c85ff) (w 0x33643d7415f861a 0x10262d987e887bb 0x57c18682371211 0x108648588c8846f))) (q (q (w 0x14e2211c02d02bd 0x4fc396407580ea 0x21bc42386d2884b 0x3e44db892710ce) (w 0x110e17f830d0596 0x4fc43788470ded 0x1d4c0d9898f10ce 0x8e411f82ff061a)) (q (w 0x210c221802d02be 0x10820d9c15f0472 0x16dc0d94239861a 0x6bc46089308367) (w 0x1eb211fc15f061a 0x108c066c753019a 0xd720d9c1b3047e 0x82c0cc815f046a))))))) (q (q (q (q (q (q (w 0x2ec43ce4235861a 0x10bc25386d2847f 0x23c37b4421846a 0x108e11a830d1176) (w 0x10be4398aa11089 0x10bc5018d03191d 0xbfc32581bd027e 0x22ec047824b0b1e)) (q (w 0x8e40708235061a 0x6cc211848d0842 0x92c2db815f03c2 0x8d418688bb011e) (w 0x1cfc6818424827f 0x3e4211813f005a 0x57c210823901c2 0x404484413f8366))) (q (q (w 0x4fe1868235027e 0xc3411b812106b9 0x4860af813f047a 0x81c1fe88bb0f8d) (w 0x7c421413f861a 0x6ce105809882bf 0x484405832d02bd 0x1c8c16584e1109a)) (q (w 0x16602f8059027e 0xca40af80571099 0x48440580cf0fba 0x57e2cb8057861a) (w 0x8d639180d30f4d 0x1644424813f02be 0x8d20afc58f0b2e 0x2c9c4244235827e)))) (q (q (q (w 0x8d6090880b046a 0x8de10381df0491 0xc3411b80d70e45 0x1384078884c846f) (w 0xafc11b805f00b2 0x202c08682350fba 0x81c51440598242 0x3c43918509046b)) (q (w 0x202c186810d01ae 0x1642d982bf0242 0x8dc20d87dc846f 0x15c10f80591196) (w 0x16625087e680af 0x1f94619801f10cd 0x48440988771a76 0x317c05c810a846f))) (q (q (w 0xc3416482348173 0x42e1ed83dd046e 0x8d63f1801f0fd9 0x8fa11bc0d30f19) (w 0x241c11f4207840e 0x198463e4239861a 0xc3408680f10fda 0x198468187ec847b)) (q (w 0x2fac3b8423f8fc6 0x193422d83a70fba 0x2e40d982488497 0x24b4020876103d2) (w 0x92c03285b50532 0x384085845b061a 0x26205cc0fd01f2 0x11dc05c80fd047a))))) (q (q (q (q (w 0x6ce11c87e30216 0xc608d80310931 0x1042c885070fba 0x1d1422d830d05fa) (w 0x1fb43f4864d01fa 0x42c23b80b901e2 0x23408682390fc6 0xc3463187610366)) (q (w 0x42c070823f01f2 0x145c3b0408d8472 0xc343e380b9827e 0x2e618680b881f3) (w 0xb240f080b309c1 0x8c3b08409061a 0xc343f686610aaa 0x129441740b3840e))) (q (q (w 0xcb400f41b380ca 0x2ce05987e3040f 0x8d42b686a90511 0x2e407c8237005e) (w 0x1c2aa808d0812 0x2ff2003c0b303d2 0x23435440b38826 0x1c08680f10fda)) (q (w 0x1a8428283228173 0x234270863d0d3e 0x43407887ed0cc2 0x14e207cc0b9000e) (w 0x17c05d8075028a 0x7bc01140758336 0xa463789170ec2 0x1d4085830d023e)))) (q (q (q (w 0x2ec015811b0fba 0xbf43e384390082 0x198408587e908b6 0x1c08680f10fda) (w 0x66c02f808b0172 0x226a003c08d01f2 0x138432089090bee 0x724085845b061a)) (q (w 0x16643ed4023841e 0x16dc0d940298b1e 0x18140cf83648057 0x1d641c8b9280bf) (w 0x1622046c5b50499 0x2e621e847709d6 0x5ea034c06915a9 0x2b7465b83b310aa))) (q (q (w 0x169205dc4e90ce6 0x1aa43d840f98d52 0x5160e88208823f 0x7fa0bdc30d0409) (w 0x66e2bc857d0502 0x3e20d9c6a90959 0x19d45bf40f98cf2 0x130c1b141d18d56)) (q (w 0x141426186168413 0x24ba11ac6ab0d36 0x18143ef42378592 0x8f6261835c8473) (w 0xd7a0c5c18b0985 0x62c1af40b7816e 0x2da0c5c60506c2 0x168c56f423f8d56)))))) (q (q (q (q (q (w 0x92e261880c8493 0x35a2126c3150db5 0x2d3a144c19d0622 0x166445e4299857a) (w 0x35c410142cb8c9e 0xbfe149851285fb 0xbf6314844105f9 0xc8e336866f079d)) (q (w 0x3c21eec1650a21 0x19404640f18dba 0x13bc0ad408d8626 0x47a0a8c0e902a2) (w 0x1aa4300415b8cf2 0x13140b2850e8813 0x2e0c0d682f08843 0x5bc19e8150835b))) (q (q (w 0x19ec1668c1a82a3 0x108e46d847282df 0x1f9211bc667046d 0x1fea212c7d50092) (w 0x1e42217c867010e 0x61414540018002 0x189c0eb82d28517 0x75e37a8683038a)) (q (w 0x1eea220c28319e5 0x175c2ac41418282 0x66a221c53d0b3a 0x258c03e81c70dd2) (w 0x328c2eb85f1065a 0x31bc2bc89f50502 0x192c24b8d75073a 0xdf41b5853d0b3a)))) (q (q (q (w 0x300c224407d8886 0x175c62a832d07b2 0x5c40bc840c8337 0x103625885228503) (w 0x110c1b5837d0335 0x11162748ba88337 0x112625c84b50a39 0x6a60d48b8503fd)) (q (w 0x117625b84b30a39 0x1126224866d0825 0x17044b1825b1805 0x117420984638ba2) (w 0x15ec1c181a90c5e 0xebc22483b11506 0xdac1be819b0af2 0x167429e8d750886))) (q (q (w 0x118a0d4c4970c96 0x1034292445d8a7a 0x5c40bc83cc881b 0x1bb422e8411081a) (w 0x35d422481a90dd2 0x15e41d7837d06d6 0x125c221853d0336 0x7fa0b8c64b0b3a)) (q (w 0xcb44c485f1038e 0x1b9c140840d0bae 0xebc1d88a8302e2 0x35d40cd85790af6) (w 0x14f42ce864b092e 0x5c6221837d06d6 0x1e040a083130fa9 0x2fc5c286d88283))))) (q (q (q (q (w 0x5040fe82eb05da 0xd34194878f0216 0xe0c1b58d750f92 0x11041a881770102) (w 0x1f40b882970a7a 0x192c2ce844306fe 0x73c0fb822c80fb 0x16740b8829700fa)) (q (w 0xeec054811480fb 0x1c641c6404d809a 0x70427b414186d6 0x10cc2b0896306f6) (w 0x66e18a8be282e3 0x135454b83d903a9 0x7561ea83cc8353 0x7f61d98cb7084d))) (q (q (w 0x114a0ffc6dd0efd 0x124c1bf8b3305fa 0x137c54a42818b42 0x1442498112852f) (w 0x17c426b872485fb 0xcb45f286fd0653 0x174c5f285f486a3 0xdf61968cc90bb2)) (q (w 0x19721c1c189002d 0xd3c56385d90962 0x257422588e113fe 0xcb432783350cd6) (w 0xeee35486a0875f 0x1fb433c811f0fc9 0x1d143eb87d9075e 0xf545f2832887ab)))) (q (q (q (w 0x1bf419687d90e8a 0x1aa429743298fae 0x19721eac5010866 0xcb41a783530666) (w 0x52c57a84da881b 0x10243f64427829e 0x109c32e88e10f3a 0x1c7420686bd0efe)) (q (w 0xca41a88413082a 0xcb460187450fb2 0x102626687d70dfa 0x109e1968b6f0fc5) (w 0x109c20484d90fc5 0xac3dc44098fae 0x95c3bf80410142 0x104c20686a90d7a))) (q (q (w 0x175c2ec866f0fd2 0x1a1c34287ed0b9a 0x116c37e840913fe 0x1d143ec832906a2) (w 0x95e3eb832d1806 0x188c3128a391335 0x10261ce84850c9e 0x1034054c0a90e61)) (q (w 0x1a0c6bc85d908ca 0x165c1ce84090d0a 0x1fb433c86a90b4a 0x300c37e83350666) (w 0x1f74242832d0c9e 0x1f5c194835104ae 0x1722204c7450fb2 0x52c4454427865a)))))))) (q (q (q (q (q (q (q (w 0x23743f6414b829e 0x1ee40a5842703ba 0x121420488fb069e 0xca41a882570fba) (w 0x1f643a287d7065a 0x95e3a5868c829f 0x219a194c64b0915 0x131a204c7910dba)) (q (w 0x300c38a866f02e6 0xfb44264173865a 0x372213c8771102 0x212443983a500ee) (w 0x11062d1858f1226 0xdd2221c6dd0f29 0x112600a800b0026 0xef2225c2290225))) (q (q (w 0x251406785eb1126 0x14d427f84c288bb 0x118e302878b0c36 0x44a233c4330f25) (w 0x219a089c0eb08fa 0x163c42180430c42 0x11ce0fc85a303de 0x176c4d18ca90f5d)) (q (w 0x11f6157861488ef 0x95406e8133077e 0x224c09b89a305ee 0x11dc64389450bd6) (w 0x18c414788451382 0x168c0f780430c6e 0xc8212ac58f03f2 0x268c160867d0232)))) (q (q (q (w 0x9542d486211382 0x163c0fc804303de 0xc7409787a68233 0x7ac0f1837513f2) (w 0x244049811918ce 0x168c2c7804304aa 0xc8208cc1ef03f2 0x19ac34884e50846)) (q (w 0x1104213864f05c2 0x18e4147810d0b46 0x178431086410c7e 0x167c43983a501ba) (w 0x163c0fc811912e2 0xe94439411983de 0x1fa212ac59f12e2 0xdd62cf8223121a))) (q (q (w 0xba40c5849b0895 0x10c04985e10d26 0x193c2c7866b06ea 0x168c2cf8441084e) (w 0x46418b81ef03f2 0xdd610f82e1021a 0xdd4147890d0fc9 0x4660fc82230232)) (q (w 0x9546528a1d01b9 0x109c335858f102e 0xdd62d1859f0882 0x167c2208aa7084d) (w 0x108e0fc85a303de 0x108c40583ed1025 0x193c170811906ea 0x4660f781f90b46))))) (q (q (q (q (w 0xc4422e85fb06c1 0x1f721bac3ab0332 0x88c1ba8423921a 0x163c08c87890126) (w 0x7bc2d181f90086 0x7e40f783ed051e 0x168c0f783ed1016 0x63c3d7444b83f2)) (q (w 0x1294219864688ff 0x173422e44838c0a 0x219c23f848314c2 0x211448687e51382) (w 0x163c22588130f22 0x109c33581190446 0x7bc021859f0882 0x2382225c1f90b46))) (q (q (w 0x109c113844b065a 0x7e42d1859f0882 0x334c04c422783de 0xeac39980ff00b6) (w 0x37407d841d05de 0x954251828f0c42 0x163c4b8879510e6 0x464113805b8b3e)) (q (w 0x5a07dc1f903de 0x12943c58467097a 0x193c49441198866 0x25144fc42278cd6) (w 0x18141b1831f0bfe 0x1784113880b033e 0x108c42680870756 0x37404886370c62)))) (q (q (q (w 0x116c2d18223074e 0x7bc2c787db01f6 0x572113c1f90086 0x21c48687ed16ca) (w 0x44c3cc441d8902 0x3ec114821310de 0x89c02181ef0fb6 0x1ca2109c1f90b1e)) (q (w 0x18bc08e85e70a8e 0x193c17482e70d26 0xe5c487411d8cd6 0x10f408e8af509ca) (w 0x167c0fc81f103ea 0x24343f1422981f6 0x1e2c109822902ba 0x3ec111841d0866))) (q (q (w 0x10c0f7858f0fb6 0x5761a2822703f2 0x12040438b6510dd 0x1f6c07d815d0c0a) (w 0x7e402181ef0b1e 0xba40598af482bb 0x11346018b6f0666 0x20ec40d832d11f6)) (q (w 0x163c3ed815d0a2a 0x3ec0fc804303de 0x4d426684ca8427 0xcd41bd8a931456) (w 0x1a4c2f589c10132 0xbdc2fd86350136 0x24455185e10756 0xe6c27284f301ba)))))) (q (q (q (q (q (w 0x19ac08e8a0315ea 0x7c40fa81ef0426 0x167c2d1864f0b1e 0x57411381f90086) (w 0x84e07d847b087a 0x2bdc3c184a50705 0xeac349833505c6 0xe6c27280dd0bc2)) (q (w 0x10cc08e8a0315ea 0x7d40f780870cd6 0x193c2c781f903e2 0x11ec21e859f0b46) (w 0x4d4411411d81f6 0xccc551809b0132 0x1ea40fc85a303ea 0x37404883ab05ee))) (q (q (w 0x23ec1748a030736 0x11ec109811d1036 0x163c3ed80fb0c9e 0x89c0fc804303de) (w 0x7bc0ae841702ba 0x276c354411d83f2 0x11ec1b884e50e9e 0x1f6c31c80fb087a)) (q (w 0x7e403b80dd0736 0x87c66281ef0b1e 0x3c46624135823a 0x47409a8881043e) (w 0x1d44662415d8b3e 0x10cc23385350f2a 0x33120f8c0870c0a 0x1e2c0f884cd121e)))) (q (q (q (w 0x21c219815d102e 0x4744b881351102 0x87c2c7859f01f6 0x278420740fb83f2) (w 0xe0a08ec4ef092e 0x192c4e541358866 0x7c6258843e82bb 0x19ac63083371599)) (q (w 0x1c5420c83528427 0x88e109866b04be 0x146435f85b918d9 0x19241a6835302f2) (w 0x2814682417989ae 0x70c4c94227870a 0x12443c7422983d6 0xb8e0e085ee84bf))) (q (q (w 0xb9e35485010e9d 0xcde35485010d45 0xfda05bc0b705f5 0xe0e019834d8bba) (w 0x1021c2c39d02b9 0x1e2a1cbc3c9093e 0x1e0a1fbc4330382 0x17845b944178de2)) (q (w 0xa3c04885ef03de 0xe2c3f0441d874a 0x14dc29582348847 0x1e2211ac19f192e) (w 0x1814041842784be 0x110652a878e8107 0x112e33588d114fd 0x193c22080830f32))))) (q (q (q (q (w 0x1e3a041cc0908ea 0x98c116444193b6 0x18a4220447f84ca 0x1152220c0830596) (w 0x18141b144838c52 0x3b43668ae30526 0x1dec3828197073e 0x120c26984d90826)) (q (w 0xbc439c8785075a 0x1192241c64f0c56 0xec41188279053a 0x55426984d908ae) (w 0x166445c81f905e2 0x1e2222ac4550c9e 0x1ce43c284550906 0x7e42a185450c52))) (q (q (w 0x11043c785990c56 0x193c04182cb0afe 0xd2041c1f90b32 0x2724118878f09aa) (w 0xcc419686850536 0xb2c44886230666 0x20c3c181f90b32 0x2bac5718b9a8107)) (q (w 0x208414e81d48883 0x3ac074844104f2 0x23342bf85450ede 0x34e416585951122) (w 0x7e42cc864f19ae 0x166441041d58106 0x103c0238b3088ab 0xe7c38287090d6e)))) (q (q (q (w 0x110413c80e908aa 0x11562cc81f9006e 0x2c8421985b1078d 0x6404d806708ea) (w 0x1c1438486b7081e 0x9e422a849d073e 0x3a42a2839b0882 0xb2c2bf8891006e)) (q (w 0x193c66b88cd1a72 0x7540fc8599043e 0x3ac46640198106 0x22420eac1f90b32) (w 0x335c165854508aa 0x75400c849b0afe 0x2334041864f1a72 0x119200cc1f90b32))) (q (q (w 0x2f943428bd707e6 0x276c43540838d06 0x7562ca82cb0c52 0x2d5c029881f0fc5) (w 0x75416586230032 0x276c3f144419142 0x72c165862908ab 0x23f41888d448907)) (q (w 0x122c4c087648917 0x6f40ea80190906 0x35c22a40bd817a 0x72c16586290032) (w 0x640868003017a 0x233401b864f1a72 0x151431581f90b32 0x152001c1cd0596))))))) (q (q (q (q (q (q (w 0x117c35b86c71816 0x73400186ff01da 0x15fc69c8019021a 0x151446680370c9e) (w 0x7e4220825d0596 0xdc26040038b32 0x9e405188cd02aa 0x22440fc8003045a)) (q (w 0x135c1fa40558b32 0xe7c2088aa50762 0x15404384450d22 0x98c130840f0e12) (w 0xc11680a304f2 0x15fc69c844104ba 0x23340aa80370c9e 0x188c2cc889103f2))) (q (q (w 0x148a001c2cb0a86 0xcb4041405590a2 0x55401b864f1a72 0x150c31181f9119a) (w 0x224400183310596 0x135c20940038b32 0xe7c382836d09a2 0x139453f88668107)) (q (w 0xb2c2a180830a42 0x125c240848d08ea 0xa8405284190006 0xec198840f0b32) (w 0x12041cf87090666 0x193c2bf8003092e 0x166444881f90b32 0x2962cc88908107)))) (q (q (q (w 0xc240848d10cd 0x21bc1db82d4817b 0x1a44315848d0fc6 0x11d405e8a7f09ca) (w 0xb2c311864f0006 0x20c4088019103e 0x16544358003091a 0x1f8a001c003091a)) (q (w 0xe742bf4083808a 0x3b63f287dd017b 0x282c3d086011015 0x10cc2d8861a83ab) (w 0xc188818a84c3 0xd411842798032 0x1664196829b1392 0x9e440980358662))) (q (q (w 0x22444668155021a 0x16640fc80190006 0x1fa2150ca6d0fca 0xb5653682790b2a) (w 0xf0425e80d509c5 0x10cc2d88467002e 0x1f8a198c19d0c0a 0xf04266837b1456)) (q (w 0x23ac252843308ce 0x1554302827901da 0x7e42cc864f05aa 0x29b402080030032) (w 0x29b40a740ed8542 0xcd4437427981da 0x11440886a9014a 0x16c41e0837b11f2))))) (q (q (q (q (w 0xa8402080030866 0xd2a16ac27901da 0x2c454680d5019e 0xcd442686a90cf2) (w 0xc00c880b014a 0x193c2cc81f9017a 0x2c425282d48163 0xa84001801904f2)) (q (w 0xcd405040b181da 0x1654419876f102e 0xa8407680b1014a 0x67430282088143) (w 0x2284348832b1036 0x188c27285010a06 0x128432782cb14fe 0x2c600c80030142))) (q (q (w 0x29419a815b0fd9 0x2f605880030142 0x112a076c0030c09 0xc05084a10c9e) (w 0xfe454a415b8032 0x14cc00b86750cee 0x56c3f685010f62 0x67405880a10942)) (q (w 0x1f5c07680190006 0x29fa058c0b1017a 0x140453f40bd8942 0x6400180a10942) (w 0xc05e80a081db 0x7e401a40a18032 0xc0528019021a 0xc4447e8ace8007)))) (q (q (q (w 0x1a4444080031036 0xbc40aa82cb0c46 0x2c400c81f90c9e 0x13940768595014a) (w 0x18ac16540038142 0x3ac3d740038006 0x140c10440198ef6 0x56405940358c0a)) (q (w 0xcbc1ab40a18d66 0x17640e28322814b 0x9dc1cd84ce8163 0x44c02386b6817b) (w 0xaec15e83a10e0a 0x3b60758af71406 0x924118825d080d 0x21741e6411380a2))) (q (q (w 0x248c14e82950d72 0x20845758a87039a 0x3de0fc805101ee 0x1f0434781590681) (w 0x1b74315857d073e 0x55614186f30e0a 0x3a41e5829d0b09 0x1adc141815505e2)) (q (w 0x6fc0fc8cd7039a 0x15f4075839e82b7 0x1c140ad8cab05d6 0x335c0e681bf0d6e) (w 0x2e140aa415b83f2 0x11c305892305e2 0x56c11780a3169a 0x335c001849501ee)))))) (q (q (q (q (q (w 0x28e32781f90b32 0x279207bc04b15f1 0x2a3c1594155865a 0x56e45c892301c2) (w 0x1e1a0dfc443102d 0x4c00581cd906e 0x6fe0df886a8017 0x1fbc3fd86dd0f01)) (q (w 0x976535856a845f 0x2a13cc02f14a5 0xc4629400b802a 0xc604585570236) (w 0xb1c19080c90ed1 0x1e2436e88428117 0xa8648183608193 0xd220b9c41902e5))) (q (q (w 0x24d428f83b3196e 0x135433584eb1686 0xaf619688ae8567 0x217a073c0e70ecd) (w 0x21ba15ac345056a 0x1b4c40242cb892a 0xc8e40d82d59142 0x16cc184802500bd)) (q (w 0x10c44bf40258556 0x21bc36e83228667 0xd0635d87d28647 0x2c42b143238646) (w 0x2c60eb8c03038a 0x6c5f2883b0eee 0xcbc16583231ac2 0x20ec3bb80a28037)))) (q (q (q (w 0x13742d58c8c838b 0x3b45ae887709be 0x125441d8777109a 0x206c3028197038a) (w 0x20144d281d78dba 0x18143db87d1136a 0x21bc36e84951036 0x6c3f685090fa6)) (q (w 0xc8e19689c88597 0x1ddc0d4c1a910dd 0x1f4c2cf849b1076 0x6c3f682cb0a12) (w 0x80417843498bae 0x2c94023822519ae 0x20ec3bb8b2d01d2 0x2f9413183d881d3))) (q (q (w 0x19b4530886e8403 0x114c43742258ba6 0x149434083e90c4a 0x3a21a5c4d70bb2) (w 0x126c14e82950402 0x1ddc59f840e81d3 0x20ec20888050936 0x3ac15d82f0873f)) (q (w 0x1b9402380550d9a 0x335c1cc8d170456 0x1ddc1cf808103ea 0x26d424d85090fa6) (w 0x20ec20a8721100a 0x123c239822a80ab 0x39427c8399161a 0x1e40258cb501d6))))) (q (q (q (q (w 0xf3c20a872100aa 0x3a424d883b0eee 0xc0c4da8805044a 0x1f4c191881b04fa) (w 0x237c2d640558a12 0x139c2d88877128a 0x147c2e68265109a 0x2f9426883d9174a)) (q (w 0x8941a580e900aa 0x9f418189b5100a 0x2204191881b0f6e 0x1fb428487d30692) (w 0x6e165849b0036 0x1f444da81d71009 0x15628487d30c0a 0x9f440281c50421))) (q (q (w 0x181428487d10fa6 0x12aa03cc6dd1036 0x20629c853509f6 0x1aec40280250fa5) (w 0x1e43f6832f1142 0x1b7440d810d075a 0x1abc1a040798f6e 0x1fb419788a1100a)) (q (w 0x5ac3db807900aa 0x1b7440d86050036 0xcbc16a405590de 0x21ba03cc5090fda) (w 0x1e440d80e98dba 0x2ccc4f6820280f3 0xa0402884d91642 0x21bc0eb83ad06fe)))) (q (q (q (w 0x1ddc3e889b5100a 0x1814440859f1076 0x1e43e980e91036 0x2d8a074c7b700aa) (w 0x3a43f6832f03a6 0x220403c87d30b3e 0x175c0d4405580aa 0x167c24d883b0eee)) (q (w 0x32f43f6407980aa 0x1e603c87d30a12 0x14243f6832f1a19 0x16b443b40e980aa) (w 0x2e944a2884d01da 0x201405189b50b9a 0x30c43bb883b0fa6 0x135405180330eb6))) (q (q (w 0x126c41d877710de 0x220413e8303100a 0x332c3f687b700f2 0x5dc40d80e90fa6) (w 0xc8200dc01b00aa 0x11ac321863b07ba 0x1cf4052405588de 0xa243ce40798f46)) (q (w 0x13f43d540e980f2 0x17c11a85370bba 0xae202fc38b06ca 0x1ecc02f84c30a0a) (w 0x2143cd85991946 0x7443308afd03de 0xe2c03c879d0606 0x28c211879a80bf))))))))) (q (q (q (q (q (q (q (q (w 0x3a43bd805f0f3e 0x1e43ce87a30e7a 0x1e7c051877a80bf 0xc3c18183110f36) (w 0x1e743d1873d010b 0x1cf405140e980f2 0x25409341778f46 0x337405a81a1128a)) (q (w 0x1aac20181e70b66 0x30c42e685d70f66 0x1e7417081770f36 0x17c24684d500f2) (w 0x17e08680e90f6e 0xafc493823f15f9 0x1e7402f80e90f3e 0x30ba02fc7b700f2))) (q (q (w 0x3a43db8d69030e 0x344202fc05f0ef6 0x175c3d940b591fa 0x1e43ce80b501d3) (w 0xb7c320856a824f 0x2612016c02d005e 0x1e6c051879f138a 0x36c16280c5137e)) (q (w 0x1dec3d1873d005a 0x175c3d980790f3a 0x62a016c5cd024e 0xb402f866b14c2) (w 0xbe3028466805b 0x1e43ce80850059 0x1cd2016c7a30e7a 0x35c4cc81e311ea)))) (q (q (q (w 0xc1e2879a80bf 0x17c3cf86fd0bd2 0x104c39483570f3a 0x134c2eb85d30f66) (w 0x1dec3d1873d09b2 0x7c3db85cd0dba 0xcb453e802d0f42 0x90a02fc02d0f42)) (q (w 0x19e41dd4079805a 0x1edc32f848d0a02 0x11ec3d78079003e 0x17e01687a100be) (w 0x1a1c3db84cd07a9 0x1b743bd84a1003e 0x21601687a100be 0x56c19a8a410f6d))) (q (q (w 0xc2f085990c96 0x14045bd87b6818b 0xcb404240db89ca 0x6aa042c02d0f42) (w 0x1dec25080db018a 0x1e9c4d987b30dba 0x31601687a100be 0x164196801f0f6d)) (q (w 0x21401e80c50f3e 0xb43d086dd0ef6 0x19b405940598f3a 0x1a0c5b7815709b2) (w 0x349423c8a030d0e 0x17c32587a30f4e 0xb43d0801f08f6 0x2bd42f08c9c810b))))) (q (q (q (q (w 0x2e4c0f780e10652 0x1edc02f86831452 0x31601687a1003e 0x16643d988890f35) (w 0x21425280c50b22 0x1dec00f87b70cc2 0xcb401687a10dba 0x1b743bd82bf060e)) (q (w 0x1ebc3ce802d0f42 0x22e2062c0590082 0x36e39480031266 0x104c06d802b0f35) (w 0x2dbc26c86270cda 0x1e404286870d06 0x104062879f014e 0x1dec3d180590f5e))) (q (q (w 0x17c01687a10dba 0x17c612805f1722 0x1b42016c02d0f42 0x4243d740598cc2) (w 0x17e16c828f0f6e 0x2ca004c6a90011 0x19342308a7d09aa 0xb8c3d7847b087a)) (q (w 0x1dc5b787a30f4e 0x1e7a03cc02d0f6e 0x58c19b808586fa 0xe6c03c83ad074e) (w 0x5343db80770b1a 0x23ec191844d003e 0x1cf4021832d1806 0x1b743bd802d0f46)))) (q (q (q (w 0x1e40aa87b280f3 0x1e6665879d0f42 0x29e2cf84d50279 0xc440b589a70ef5) (w 0x316302818b06c6 0xd8a061c1cf0185 0xb406287a707ee 0x6406040c58c0a)) (q (w 0x1e7c2a081290f8a 0x7436f87a70622 0x35ac2b0818b161e 0x18ac3148233082a) (w 0x2d4c2eb819f0292 0xa9c2618b75039e 0x1e8c39e80c50526 0x18142cf8555005a))) (q (q (w 0x29c0dc84d309b2 0x6603c8ccb0f3a 0x16943a186770f55 0x2d40f58d36803b) (w 0xafc18182fb117e 0x1dea053c02d0392 0x11743d381bd0492 0x1eac2ee85830b4e)) (q (w 0xc7418f84c90cf6 0xcc10f81ef022e 0xba417e40b58582 0x6f4349877b0492) (w 0x1e9c63385e106ea 0x1ebc05a83ed0126 0x29c3cf805f0212 0xcc021866b0c92)))))) (q (q (q (q (q (w 0xe0c00e405f805a 0x17c3db80770d56 0x1e400c87b30086 0x66665879d005a) (w 0x643cd802d0ab9 0xc3c492879c803b 0x1e7c00c879b0316 0x33d4074401d803a)) (q (w 0x1c443ce80190f36 0x1e8c39e801d14c2 0x153c3db401d8cd6 0x8a00ec02d003a) (w 0x21410e820f116a 0xc4c01687a30e7a 0x743d086dd0ef6 0x3c2011c0190f36))) (q (q (w 0x8c07c405f8356 0xb400c805f0f6e 0x743d086dd0ef6 0x64052879c8033) (w 0x663d687a30e7a 0x300a00ec2bd0799 0x8e1f78389065a 0xb66b08b6d0161)) (q (w 0x1ee202fc19f06c5 0x1e61a2831511d2 0x6200dc01b0f31 0x35400d4085832e) (w 0x294437401b8032 0x6c3f6883b0eee 0x29e0c880188037 0x6a058c0870f95)))) (q (q (q (w 0x10cc0d940b5836e 0x30462a801a8183 0x1f0c2c88bb90526 0x3e400d40c58b3a) (w 0x1eec062833501b7 0x2400d40c58b22 0x164406281c918aa 0x31606a80188013)) (q (w 0x2d1a06ac4c30ded 0x1b743e440e9873a 0x6207cc77d01e3 0x1534393400f801e) (w 0x3e400787bc8213 0xb7461c87c8801f 0x364068810881f3 0x88a07cc01901f2))) (q (q (w 0x292c3e44109865a 0x6c07c87cf0cd6 0x14c3de400f801e 0x3e60a787d480a7) (w 0x1fec3b1882706a1 0x4f6302824a824f 0x5261b683711055 0x4f415382591011)) (q (w 0x55e26e8296829f 0x1f5a0adca0b0fad 0x1e141ab4163970e 0x204a0bbc32f0e72) (w 0x32440541878812 0x65e14580188323 0x156a078c0f10f79 0x1f3a0d0c53f0ba2))))) (q (q (q (q (w 0x620d4c5910b32 0x65400c4185830a 0x6ce0cb82b6832b 0x6de45489b30f85) (w 0x620e2c4fb0d69 0x81c193418f831e 0x19ac5bb41d1868a 0x7460e8801a83a7)) (q (w 0x1dbc10f80a51989 0x21aa0ebc59f1066 0x72415f86c9087a 0x192424080491002) (w 0x4e407f823c8093 0x1ac425182c100aa 0x21cc12a805b051e 0x168c42485990092))) (q (q (w 0x75c17987950622 0x7442cf8817043e 0x1d5462b40498036 0xbcc2cf85990606) (w 0x26c21a4055843e 0x45c222875d0ba6 0x17bc31085e10756 0xbbc62b405b87ce)) (q (w 0xcec6548c6500b6 0xb042d580191002 0xbac667869480b7 0x19ac530805b083a) (w 0x21cc14781510936 0x16e3248801010e 0x200407d808704aa 0xbcc0248cc500aa)))) (q (q (q (w 0x16642c7821f03ae 0x74440b85a31092 0x4ea024c01b0b3e 0x15600c87d101da) (w 0x6c3248d3f0f2a 0x11ec30288330ede 0x1f1405282f310e6 0x20cc0248605198a)) (q (w 0x87c42488170ede 0x167c2cc85a303a2 0x46422483308093 0x3402189c1094a) (w 0x1e9204dc6050866 0xda437d80ed01c6 0x192400a801316d2 0x152071c47b0036))) (q (q (w 0x15a202ac47b0c0a 0x4dc3c381e312d2 0x4ec172827681db 0xdb456188850fa2) (w 0x192407680550032 0x11423d80430452 0x38c683809b0c0a 0x192422d847b0136)) (q (w 0x270411480450036 0x1814219800d0086 0x19c25f891c8137 0x127c0c083c70a72) (w 0x10cc1fb8605074a 0x38e26e801880cf 0x38c23182c108ed 0x344e0809b1346))))))) (q (q (q (q (q (q (w 0x8a403386050866 0x168c2c7821f0086 0x235a033c0490b32 0x20743ac864900aa) (w 0x223204dc605008a 0x7b2076c1a70bb6 0x17ac261878b07fe 0x18142ee83330862)) (q (w 0x4ee07185348273 0x2e5c160867d063d 0x181409d85fd0126 0x176c04284fb051e) (w 0x211409c81a701da 0x168c00d80670136 0x1242c785990086 0x10c53581a680cf))) (q (q (w 0x6204dc66b1086 0x3b644980d181a2 0x17742f58945077a 0x37204dc01b0136) (w 0xa9c1468615077e 0x60621b847c8273 0x6042e581390265 0xdcc009867b05ee)) (q (w 0x270411489450bd6 0x29a400d41398086 0x4e42e685db0fe6 0x6209cc0431382) (w 0x219c04387fb00de 0x29a404185fb05c6 0x1be2e6804305a2 0x10c114813707bd)))) (q (q (q (w 0x1bc4a285990092 0x163c033809b0272 0x166402485a30036 0x1be418801880cf) (w 0x6c41387630e21 0x17342a8409b8fc6 0x257a09cc66b14c2 0x4e20ebc7d5010e)) (q (w 0x21c3f2828f0ebe 0x10c10f87d503ae 0x75e33580b88273 0x31b42728c730ee9) (w 0x75c3f28a610b9a 0x10c32480890bc2 0x257a0ebc1c90cd6 0x4e40eb839b1a12))) (q (q (w 0x163c4e987dd091a 0x1242cc85a30036 0x162204dc0670136 0xcbc0e482d30c5a) (w 0x219c00281cb062e 0x14d423a849f09ca 0x10c10f853908ce 0x19ac302843307ee)) (q (w 0xd6a09cc7e30032 0x3400c813909ba 0x4e642184330c0a 0x19240a48d070149) (w 0x11d424f84e50036 0xfdc21985390a6a 0x207405241d78c0a 0x282c0eb81ed8eb2))))) (q (q (q (q (w 0x124033809b0272 0x163c00d85a30b32 0x13fc09e80188273 0x177454a80e30a6a) (w 0x1814219800d07ee 0x142d78316827b 0x14d42338167029e 0x181421983f7043e)) (q (w 0x98400c81570986 0x10cc302800d027a 0x19c04d81390fba 0x1242cc85a30b1e) (w 0x641608ca8800b 0x10c4e08a9300cf 0x4e606887648137 0x8a404d85db128a))) (q (q (w 0x1440581630086 0x16642d181d10b1e 0xc0c0c540058092 0x26e30287c48093) (w 0x1a0209ec6050ead 0x66a0a7c4d90bb2 0x9320abc01b0d56 0x6a0b3c2ab0c0a)) (q (w 0x2d7c00d419b8a02 0x30621980c10c2a 0x620e8c6a90035 0x14640f840d981b2) (w 0x1a140bc86c283af 0xac42141798cd6 0x5ec1ed86550082 0x12cc38b87c90216)))) (q (q (q (w 0x1d8c0eb817917ca 0xd4c34283f3104e 0x19ac34186f10ba6 0x3320bcc6f11abe) (w 0xc342d983fd0a2e 0x5e4149829b0f92 0xebc3fd40cd8de2 0x3364138763019a)) (q (w 0x251454286090119 0x33c04187530a9a 0x1f8c06b87e303ce 0x104084802a811b) (w 0xc3422d825702be 0x1d8c08787fb0216 0x143e4808d104e 0x1bc4066858f0d12))) (q (q (w 0x17344a28ad6819b 0xcb433585b30d06 0x2c845d040cf8fc6 0x1c041c688411086) (w 0xce423680190852 0xfcc14d88fb132e 0x1a0c2e68b290d0a 0x33c3e480050426)) (q (w 0xd143f180830a2a 0x19ac34488270ec6 0x33e19680cd0aaa 0x33200ec16d0039) (w 0xd3a084c32d11ca 0xcb406680cf003a 0x11b200ec763104e 0x209c067801d057a)))))) (q (q (q (q (q (w 0x84a00ec1090ec6 0x12bc00e8827065a 0x33660988a0803b 0x6c354841b0105) (w 0x8a067c86b003a 0x26242dd8be50042 0x1f419685d717aa 0x21ac4138591019e)) (q (w 0xc340ee878e8043 0x1fac10786411452 0x8600e801b0042 0x843fd828710d5) (w 0x20c09386a88047 0x8400e801b0046 0x840aa87c88043 0x19e400d402190d6))) (q (q (w 0x169a03ec01d0047 0x8b40de80cf8bba 0x7bc48941098042 0x424010801d0036) (w 0x6a084c5a30536 0xfac00c416d80ee 0xcb434387f3099a 0xe9c0d385cd0bb6)) (q (w 0x6c084858d0066 0x210c0108043003a 0x1bf40b983528213 0x5ce4138763065a) (w 0x1e3c1a38a1f0119 0x1fec0b9829f03ba 0x1d8c48987eb03de 0x10c00e801b104e)))) (q (q (q (w 0x8408487c90436 0x163417383a6811b 0x7400d8021011a 0x31c034408d80fa) (w 0xea43b98753059e 0x70c00e801b05b2 0x23401080430432 0xb4404681c30022)) (q (w 0xb6453940118042 0xb1c093406980ee 0x1fcc03484fd024a 0x10c4e082d90022) (w 0x7400d8021011a 0x1a610a87528023 0x209c3b183510d51 0x7400d80110106))) (q (q (w 0xb04065832080ef 0xfb43198068818f 0x191403b87fb018e 0x443f182290582) (w 0x7400d82d9011a 0x4603e80210086 0x7400d86a90105 0x1de14d871680d3)) (q (w 0x442cc810d00d2 0x198c08f807480fb 0xd1403e831b120a 0xb4400e801b0cf2) (w 0x4600887c900d2 0x1a4008810f0ff5 0xd1406680688023 0x13f419987f280d3))))) (q (q (q (q (w 0x293402c86a10f8e 0x1fec33085b30d52 0x6c33c801100d2 0x6a008c021003a) (w 0x1d4a02cc01d03ba 0x25c186813f0a2e 0x1643c740698b66 0x7400d806900b3)) (q (w 0x138402c40698042 0x7400d8069055a 0x33fc3f14059858e 0x1d4c0f1899880d3) (w 0x1e3c03480d711ea 0x6c14d832d15de 0x1f240088021003a 0x46008812700b2))) (q (q (w 0x1d2200ec32d020a 0x8601b803913c6 0x2bea01cc43118b5 0x16618182bf016e) (w 0x6a034c6dd0021 0x3ac0d6407589fa 0x44408407d8912 0x4600f8010811b)) (q (w 0x22ea00fc1b103c9 0x16c45ec40978616 0x31e2498458816f 0x32065c5b30a15) (w 0xa4002400d8066 0xa61558238800b 0x8a2066c15f0975 0x166412a40d78086)))) (q (q (q (w 0x43e33586928213 0x2208fc4a50269 0x136411340098b3e 0x4663028118824f) (w 0x9209ac14d0295 0x195c07440258242 0x4fe30283e481d3 0x1f20a5c6490d21)) (q (w 0x12143b5407d8cb6 0x1de034807682bf 0xc20b9c6570a0d 0x2ad41424031855a) (w 0x6b632982b282f3 0x6a060c1c10181 0x197c00d41c38cc2 0x77633a801a83af))) (q (q (w 0x6a0f8c6770035 0x1aac00d420385b2 0x8462f6801a840f 0x6a109c5f30035) (w 0x141400d42198716 0x88e351801a8437 0x6a112c69f0035 0x1a7400d42278d42)) (q (w 0x8a6344850c8037 0x62097c12f0031 0x4b400c412b8256 0x4c60988018825b) (w 0x620c9c1930031 0x60c00c40d381a6 0x8ce26f80188307 0x26200cc1470031)))))))) (q (q (q (q (q (q (w 0x258c0b641478426 0x17841c2816c846b 0x8f610982248473 0x204a11fc7c71b09) (w 0x46a121c19b0702 0x46e3e385b70072 0x46c0318039072d 0x16dc21980990f8e)) (q (w 0x18e0ca813a8073 0x5a208dc2331525 0x330c409413b8256 0xe94622839b074a) (w 0x92e06c813882d3 0x9361ce84870771 0x204a077c1c101dd 0x15040b8870501ce))) (q (q (w 0x35ac269880b0826 0x175c52c8ca3024e 0x73c59981a116ea 0x1924403874d0b3e) (w 0x5b446c40e7892a 0xf0401383c682e3 0x6860c98098804f 0x964079425582c2)) (q (w 0x892079c3e3012a 0x5b410382578406 0x112404442598046 0x18e40f881dd04fb) (w 0x45c18f42818406 0xa160e486310c6e 0xa2621981c10791 0x3192145c1c30035)))) (q (q (q (w 0x2a4a146c1f103ba 0x84c111400b8016 0xa2e0e8828a852f 0xa0405a820304f9) (w 0x9e425440b583a2 0xd9a13cc4a500ca 0x29640b6427d810a 0xab6071800a853f)) (q (w 0x2a4a159c5c3080a 0x173426680e30546 0x17ec13e84050b86 0x1254618427d8bfe) (w 0x1734266829e8573 0x2aac0018ac0853f 0x1784202829f01c6 0xc4c183829f8b86))) (q (q (w 0xa7a159c27d0566 0x9f4159830f0606 0xa7e30287e084fb 0xace59084910f11) (w 0x18142948297033d 0x66c0eb801a857b 0x15840ec80828037 0xb2e2e684cd16e2)) (q (w 0xb2c1bf82d70105 0x88a165c1d10b9a 0x6740cd80170bfa 0x12443c78867011a) (w 0xb2c23a8b21090a 0x77444642cb83a2 0x38c44642d383e2 0xb5616584050b86))))) (q (q (q (q (w 0x2114266890f1085 0x74416982d50036 0x1f72165c4050596 0xa0412b42d3814a) (w 0xb2c2c7845102da 0x21ca165c1d1080a 0x744266801b121e 0x1014165828d10d6)) (q (w 0x170c0718c64851b 0xa3620282cb051a 0x4c54a86fb0149 0x34e40718bb3002a) (w 0x192c2ed84050b2e 0x20743ac82d28597 0x9f42f0828d0596 0x38c3f942cb82da))) (q (q (w 0xb2c2ed840505a7 0xcc05a42cb851a 0xa342ed82d2816b 0x139411142d3880a) (w 0xb2c0e8843d0caa 0x1014071888d05a6 0x88a169c28d0bb6 0xb4c05a42d58336)) (q (w 0x4c1bc82d51346 0xb2c0718bb3002a 0x744202828d0bb6 0xf042938222816b) (w 0x112400a801306e6 0x10142ed85b11766 0x4e05a843303a2 0x177a146c2bd06c5)))) (q (q (q (w 0xa3215ec013080a 0x15ba146c60703a2 0x16dc14682cb8546 0x2d42e684cd0382) (w 0xa8c3de428d8026 0xb4e10d82228547 0x10cc0e882a3047e 0xa8e05a85cd099a)) (q (w 0x95e2e281d104ad 0x87c2e684cd0595 0x130a12bc2a304ae 0x186412b82a385a6) (w 0x10cc0e882bd051a 0x4e0718013016a 0x170c2028a0b1529 0x4e071801304fa))) (q (q (w 0x4a12bc0690de1 0x25c06a427d8e6e 0x2ab463e40d58616 0x892105c2c70416) (w 0xd92146c16d040e 0xe9a15ec2af040e 0x1d82165c0890036 0x89a167c2cf059a)) (q (w 0xa0414642d38336 0x20b216ac20302da 0x7f216bc41f0a36 0x6740d241fd90aa) (w 0xb6630282c2834b 0x1dfa09dc0fd0275 0x2b4a170c7d50a76 0xfa40a084650156)))))) (q (q (q (q (w 0x1ee402882db049a 0x150c13f87d5004a 0x15fc08780eb0fd2 0x13c45d5815d0af2) (w 0x165c1ce814b09e6 0x19ac32487450fb2 0x3140df40258fba 0x70c17d40ab868a)) (q (w 0x1660e18058821f 0xd7c1b081830985 0xb520a0c0ab102e 0x6fe0b6815d87f6) (w 0x205a126c64f14dd 0x5060a080ab0c0a 0xb8e190812b0131 0x98c2e989970d99))) (q (q (w 0x2a5c6188a7d07e2 0xfe26a8937007e 0x1f3c00282e590d6 0x22fc0da81df035e) (w 0x50424d8c570346 0x442002c8330ede 0x1082088c179158e 0x8c111822503ae)) (q (w 0x68e33d8c648283 0xa9c21882e30cfa 0x21409e83630a6a 0x19ac530886a835f) (w 0x12240758110836b 0x139401a8cb710e6 0x214160864f035e 0x1814088c0ab102e)))) (q (q (q (w 0x19ac52c84cd036a 0x205c00283031002 0x21410441af8156 0x21aa0efc12b036b) (w 0x84c11282030146 0x81c419876f033e 0x67e05588170046 0xb9e2f0800302d9)) (q (w 0x50410d819f0411 0x8c19082e70446 0x2ac40b82c1040e 0x12c13380ac833f) (w 0x148c54f80f7053a 0x178400183aa815b 0x9d4056841f0c2e 0x5ac0c981830132))) (q (w 0x2b624d85cd06c6 0x2b41498b0b05c9 0x1764419876f0936 0x1f3c0cf81af0ba6) (w 0x205c1818801061e 0x56c0050156 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7895891080516546781208),(1,60480052191273),(2,1026921882257752089),(3,6752319071829623316532),(4,756662468537483329),(5,1053962173263904920),(6,1153050712592744550),(7,6826110551174266232872),(8,8523358268),(9,130306959982688),(10,128657491853475),(11,9445732883617782431840),(12,120957017735308),(13,9445858996502446194784),(14,794689),(15,128654740119717),(16,12214247431),(17,2056318),(18,2230337247750531322205578479751237565770268697),(19,70126110225837986101665990),(20,1062960025931423840),(21,905332388095271008),(22,3579073710554027040774),(23,990902431893364832),(24,633894216302315666135517044881),(25,15638241382),(26,1004420927356928096),(28,633887264978744787379294101600),(30,13423403111),(31,2109610785746899363138334707884038),(32,14362927207),(33,15369789542),(34,17181352020),(36,106115154485344),(38,31435318265738588806365201),(41,105564391350336),(42,2152268295700037873923610707881163199890006022),(43,7379521881134630494280),(44,1153027619761332350),(45,173623839128540363933028346896977267485172927765463065),(47,1153027619291512928),(48,905319193217540233),(49,9445732885267049750624),(51,1794229),(52,532505),(53,534850550051423522048869318800),(55,1794231),(56,486445941139406884),(58,122610244370528),(59,468427142167175209),(60,869296443176157224),(62,423386197419933721),(64,633891799114804268322138554464),(65,17180557364),(66,12953329760),(67,69825498636343),(68,9076870068534930620518),(69,75566940487869525365293159),(70,1572948),(71,106114751733918),(72,9076843043636752203878),(73,9076870068534930358374),(75,869295344537821337),(76,11678236816),(77,8412683682045311631456),(79,869282699281072168),(80,1405091243183666737008775202750469686872440838),(81,31132976098837046600343558),(82,46733673799686),(83,10805780576),(84,3837319124235667644433),(85,125356473090113),(86,77379664985842592607117337),(88,7895963138110584709160),(89,311992929976338370547667189790),(90,1067474621144481888),(91,125907840344228),(92,4990047234985534171455083749498965),(93,21103887997606946652376657574936903686),(94,574442565386721367666364702745),(96,584368453558938542846748917854),(97,55531042054185),(98,1482905),(99,414377899861417989),(100,109961363914817),(101,129207985676457),(102,900820541056557159),(103,125907840041062),(104,1482899),(105,1253509),(106,869295344537772128),(107,1031434827734229094),(108,1482885),(109,8456552544),(110,1071984267951915110),(111,9076870065234516426854),(113,14832853088),(115,475407362207033485224657100825),(116,31435871735624143573663766),(118,108314043392162),(119,9445804952206466400352),(120,105564390883353),(121,14698168479),(122,212945636025510547506212257796),(124,105565331554356),(125,57728051781671),(129,53332220223548),(130,6510256188),(132,1026930123494572073),(133,100616656592982),(135,828762948696719486),(136,42539920799255266378705857686823952409),(137,4501473968481303314457),(139,100067035119783),(140,70125778116882415158607968),(141,8634071641873372151872),(142,67959357408044335892045904457857572870),(143,9445732875369163464800),(144,106115154387097),(145,217709007093820),(146,1108009768114151602),(147,55531243479117),(149,1302683),(150,14698143899),(151,1269907),(152,1794203),(153,137450631618704),(154,396364599655669791),(155,1794195),(156,864790645130166336),(157,999899733328912537),(158,12953198688),(159,70125888882923499357519968),(160,1153052356893458529),(161,783718705347706983),(162,968384432145981542),(163,131402243899518),(164,963822003210068035),(165,69827176546398),(167,8187977805),(168,572010482681241625),(170,6778527785),(171,106114214731902),(173,121508921245760),(174,77380034150456581161992294),(175,55617339782617703566205001),(177,12886376512),(179,106114214731872),(180,4077257088502414569080298731397145),(182,16040050790),(183,1925283),(184,891805646093008998),(185,2555841132721848326258724927250438),(187,83568588398616),(188,29017466585963740006653974),(189,100616656592998),(191,29016581061176261829853190),(192,8781713156154645291153),(193,12953329823),(194,10805829728),(195,117660630319190),(196,95668317397088),(197,12953518176),(198,1031423831544315944),(199,12953329817),(200,109964048924744),(201,12953329809),(202,10805715040),(203,11678261344),(204,106114550341785),(205,122609975935072),(206,106113677860960),(207,68915450006897078137331737),(208,106114550341790),(209,1130528865426964580),(210,8191327260608715497568),(211,8707908163813707972808),(212,125355600715879),(213,125906229338152),(214,38386973837479377618796550),(215,8412530518970346536985),(217,77379443800614571665981536),(218,140750441660512),(219,7379454293601759830101),(220,6778748969),(221,1017909734395904163),(223,9445777906967524655206),(224,15638012006),(225,16577388670),(226,77379370009135229238321248),(228,16577388646),(230,729666712316706881),(232,17248010336),(233,69826371133527),(234,77378336694164096027197493),(235,16577650814),(238,16846250110),(239,140750441635936),(242,128654740119714),(246,109956867620917),(248,16846119038),(254,1416263397510015100891965212239675438364377094),(255,810731501515186228),(256,6510305329),(257,16576921702),(258,101167352062054),(259,17248559230),(261,828762948495548568),(262,96218610196582),(263,100616656707686),(264,16040943742),(265,16040452222),(266,100616522457190),(267,100617059360870),(268,141300197212256),(269,122606217838688),(270,15637749862),(272,106114214789216),(273,140753462083710),(274,1153058960071049342),(275,1153058960070918270),(276,1004422578033385569),(279,105565331324982),(281,14832738400),(282,1076429587422683172),(283,9224403479381037998243),(284,1076429586952806473),(285,38387896309796549677015065),(286,1153058960070533246),(287,9445804936813304160414),(289,552179290609664534924084453440),(292,328785315336847385),(293,105565264298048),(294,391843407506751513),(298,122608499933345),(299,10201587777),(300,12953043046),(302,69219341984054532075429973),(303,83568856997912),(304,9445795941158921568352),(309,130307899932826),(310,9445723876418057928800),(313,29319144566479895058849804),(315,3247018808627530489881),(316,8412710703641465659488),(317,3006729),(318,15906611296),(320,9261337509270549151846),(322,135800961687654),(323,6778445877),(324,7969898771128894931040),(325,9224444015624162623584),(326,1126035159725883494),(327,16577650790),(331,140752387956862),(332,4501537032622934777875),(335,106115020169312),(336,140750441873561),(337,9445804928565355987040),(342,8634071634176791216224),(345,109961364054101),(346,106115086327859),(347,77379443800614570726457440),(348,59379802611737),(350,869295893890867326),(353,140750441865369),(357,42540367076656659825509152104693678176),(359,98968060067892),(361,9445859000900492705888),(362,1044947276689031270),(363,4787223123837444722041542645784609),(364,106115154255968),(365,360328107062009881),(368,3691844252222281754401416835285044),(369,137450900275344),(371,131400095686697),(378,237703832163894954196025458694),(383,40878588658329509370252511807982084132),(398,1392794),(401,4362412064),(409,9445777926760680521824),(415,8634058123377103929509),(422,9445804950009323208909),(428,38387195193896963911598121),(441,108312768168068),(443,1071982617677865062),(444,124805442584708),(456,8707894651364149108905),(458,783718705347731559),(464,179227241021511),(465,179227241136199),(466,118210990497894),(467,14362935495),(469,16040452198),(481,7969961829224621981798),(487,1783483732595408962),(489,1824016129241743426),(495,120407396073604),(496,129203489095812),(502,1031442525658071142),(516,117657945423937),(518,27203635143701673508339718),(521,1769972933713297474),(522,1806001730732261442),(523,105563317854232),(525,6913040437),(530,7896026217644439642164),(531,109961364054040),(533,1751958535203815490),(535,963870384339034196),(536,14027432032),(537,14027399264),(540,14026940512),(543,32040076413534074370097218),(550,5704884284),(551,59380406591561),(562,262470491963644309505084358662),(564,14462819345579271913478),(568,574469467897426504574728593493),(572,463922444504834121),(575,490949538082005030),(591,119311441666144),(592,119311441272928),(594,119310501748832),(605,109962437927015),(608,38083524784854321131028486),(609,12953460894),(615,574464024742419781414476505113),(634,58156118377636503188470741655317889046),(639,122610244640864),(662,8006828286427287388256),(663,9445732885817342951520),(664,8191345279406278180960),(665,9445732885817342558304),(666,9445732885816805687392),(668,9445723876418527690848),(672,30529029805961730265759748),(676,1071967224515027046),(680,1062975419631042662),(681,129203757678755),(686,106115154387046),(687,125351573872676),(707,7121267469050499432550),(723,129757741351014),(724,1108014716520022118),(725,129207046316134),(743,7181475932),(746,250089580044554085397669478406),(756,1648386740300103726),(759,8781695138458540515430),(764,6778429481),(770,17248559200),(774,824256599484973158),(782,105558821044277),(812,262472306053458114634186244126),(814,27203635143701673105670150),(818,262472306053458114634186244119),(831,69219341839909105148010557),(838,828762948696875110),(844,1044943977483362406),(854,1153052361860161737),(869,16778715306),(870,262470491963644302907209203716),(871,224307687669826),(873,106115154387040),(875,14831943740),(878,5704785945),(881,4685909892270431715350),(888,83571407069208),(891,869295894964674656),(893,89070240825351),(894,4362526767),(899,3252551),(901,131403519107230),(902,15906726066),(903,257520544789376820230125551640),(913,900808995714924616),(917,70125113921492577663877265),(936,1004350551364132889),(937,89070240825428),(938,101167352012902),(943,609136625364764877852272533606),(944,810737003167514676),(956,1108014716520284262),(963,729666712316706840),(986,9076667379610643980390),(992,423386199433338905),(995,11879653534),(998,633895425929192633554361434208),(1007,9445795925764081000544),(1017,128657491853396),(1023,16845996116),(1031,4685936913316762279977),(1036,1062975417483559014),(1041,2023578),(1050,14698307716),(1063,9445732883617581105248),(1066,38387896309796549945917471),(1067,101167217844308),(1071,12214337590),(1082,65289927228437015951573145),(1084,5192871329514251331994331001659550),(1095,64681110387066617347891225),(1097,108312969625746),(1104,4026982453),(1105,9076798003793328914582),(1106,117661167190105),(1108,59380540940329),(1131,109963310071832),(1132,1071965574308085862),(1141,1049449226176331828),(1145,864790645600100416),(1148,5839167556),(1149,4362584105),(1150,125906430894243),(1151,101167217844387),(1164,109961364119641),(1167,8523653180),(1169,463904850170945558),(1170,450613),(1173,125909316288644),(1177,1648386740300103743),(1182,59380138180693),(1183,106115221495968),(1186,1062977070777671843),(1194,3837386664484236722211),(1198,8523710524),(1199,7416487432919978786868),(1200,25692736069540179337207812),(1201,59380540940324),(1205,100065826226228),(1208,125357748199465),(1217,3557179428),(1221,100063477383175),(1226,40134926082070),(1227,468400752277266437),(1229,463924643527991334),(1235,382846103252631577),(1246,53332018692149),(1247,1031430429688086697),(1248,125909249663177),(1251,92369244815400),(1252,35738154770464),(1254,8449581673792694001800),(1263,15772082330),(1273,69826907979838),(1275,1026926279431553061),(1276,16040419490),(1277,9445732870418139185206),(1279,8523579452),(1280,6174449705),(1282,553993337607725124),(1283,414379549934518332),(1285,1810485),(1286,129208187396260),(1291,633895425966095133300089233584),(1292,77379960363496781145694330),(1296,9076626847213796319401),(1297,1153027619761160345),(1298,6510256181),(1305,106114214789273),(1317,67076988084309),(1319,8191327264457341984921),(1322,117657945448533),(1324,8523710556),(1325,486445941139071012),(1326,3984965149813551734820),(1328,67077457846357),(1333,130300315967573),(1334,3691421737),(1338,109413689352324),(1342,50583441154108),(1353,1053962173263904832),(1354,1053962173263806516),(1355,50583441154067),(1356,382836206641291283),(1357,5354813653491273922465216791248900),(1364,8560320675683184746629),(1376,1053962173263708200),(1379,572024230804463647),(1381,172883715516359266756832274683508545830942),(1387,12148031572),(1390,4685909893919766388768),(1395,106115154485412),(1396,486445941138989091),(1400,140750441676849),(1413,468404601037856803),(1414,8052374124127189899089050991738886),(1420,50583441154115),(1424,13422501913),(1425,31435318265738591692202009),(1433,3837377679278167367685),(1437,12953501750),(1441,69825498619964),(1442,105565264175165),(1444,382846103252623385),(1449,58830852235305),(1451,67076719550524),(1461,900819442149245000),(1462,4026966021),(1463,6107603004),(1464,32644834507276465109377092),(1472,51682885673030),(1475,12885426229),(1483,15704875175),(1490,490932495651774489),(1497,130307497607301),(1510,3984965149811873849380),(1514,57181383196737),(1521,140750441873577),(1522,6510305340),(1526,3800421139085892444185),(1537,876604),(1540,10201342041),(1557,6980149301),(1558,7181475900),(1560,59379802636373),(1571,7084364968756828586048),(1578,8523653185),(1585,1107986675685204131),(1587,1044961022799577252),(1592,12148088985),(1593,999917328065290387),(1597,720963),(1600,135252279746726),(1612,6510272597),(1613,4685936917165052977193),(1615,9076667379610442473622),(1617,6913040425),(1619,14832099436),(1623,15772041391),(1624,8523710517),(1626,3579064689608527888401),(1628,8523653173),(1630,827445),(1632,434226),(1634,125355600715860),(1635,12148031555),(1636,59380138156092),(1637,434217),(1643,531454995149824019),(1645,118210453495961),(1647,2576168112700570624422408457125954),(1648,756674562896658472),(1649,16778698922),(1651,59380540940341),(1653,100617462030500),(1655,15905841205),(1664,6913040420),(1667,963835197349601287),(1669,7895778485578060464195),(1674,69825498619957),(1675,328789163828871193),(1688,968374536876777616),(1692,531485236149411907),(1717,486444290798067748),(1724,4353850486194484994118),(1729,12147392536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xb8c07182330345 0x205c09e82c10222 0x1f3c0cf866b0156 0x205c1818801061e) (w 0x3de05680050156 0xa9c088c08506c5 0x2b4055881701ee 0xa741008464815b)) (q (w 0x1b340728cb481ef 0x13a40fe40e588ca 0x3920d1c66b09a2 0x126c07b89971616) (w 0x7d466b8b0c81cb 0x193c1e780e5052a 0x2f945d281a281cb 0x181424d815101ca))) (q (q (w 0x6bc2ec85d3015a 0x1f3c419876f033e 0xc0c400864f061e 0x2b60558817000a) (w 0x26c439805510d5 0x25c432788330ede 0xc0c40087cf0b46 0x1418780ad0352)) (q (w 0x21aa02ac0ab102e 0x163c043810900b6 0x6a43e780fb12e2 0x200402a830f015a) (w 0x2ac40b80050606 0x200418787cf033e 0x2ac40b80050606 0x81c18882a0800b)))) (q (q (q (w 0x14062879480ab 0x20cc3b780a4800b 0x1643580050fd2 0x88202dc219037d) (w 0x66c5274087810a 0x3840f780e88137 0x70c163810f05f2 0x2b610d811e8157)) (q (w 0x572074c21b0a69 0x8f207bc2070382 0x3143eb41098046 0x1c3a0aecb87021f) (w 0x67e19681cf0536 0x271a0d4c37f17a9 0x5740048c2b033e 0x732004c10d000a))) (q (q (w 0xbfc30c415d81b2 0x30c40584330382 0x234454820302da 0x7442eb859f039e) (w 0x5560028155000a 0x5540cfc0f10ef9 0x129413640098012 0x25604a80ac82ab)) (q (w 0x177a056c297023d 0xa242d480ef0802 0x47e101816d0382 0x5c20d7c1c10125) (w 0x76408741bf841e 0x43e00285d71ad6 0x43c06281d50fad 0x83c46c410f811a))))) (q (q (q (q (w 0xe9c2ce81730472 0x116c002874d1016 0x744087417388f6 0x7360118226821f) (w 0x8fa0eac19b03ae 0x10cc0b681fd812a 0x8262eb844e8403 0x61407187c7142d)) (q (w 0x16dc21980170a5e 0x184211cc19b093e 0x8cc13e8a930422 0x51c11f423d81c6) (w 0x8f415b8185032a 0x204c2db84330ea2 0x234104880b0472 0x2408787830fde))) (q (q (w 0x19bc3664147800a 0x173c3408387038e 0x175c54b8b7100e2 0x51a038c495024e) (w 0x86c15b414783a2 0xe42ef4185830a 0x1f7c108821302da 0x8f40c287c7047e)) (q (w 0x204c0b985b70866 0x2340a3810f0012 0x43e104808c8073 0x10cc24f823d0a5d) (w 0x66c087880b0b6e 0xe600480050072 0xe2087c1c31441 0x7440ea403983a2)))) (q (q (q (w 0x7b421981fc828f 0x7646738d6b02da 0x5ce0e885d701f2 0x5ca0cac59d0351) (w 0x74408f4173818a 0x7b410784a500ca 0x5cc0ca85d719ce 0x19600280390012)) (q (w 0x47e1d38057037d 0x74408f827902a9 0x1c15f810f0312 0x5cc186819500ca) (w 0x19601c8009000a 0x19208fc1d10401 0x942032c08d028e 0x2746808271038e))) (q (q (w 0x2e0432e85d50742 0x1c1c05081350dde 0x30b45b7840d07a6 0x1e0409386fd0246) (w 0xcb42eb87390f0a 0xbe204ec6dd032a 0x262050c1c3041e 0x30c401884cd030a)) (q (w 0x43c0e880a10082 0x295404e82bf060a 0x3242eb877f0812 0x1b740048177032a) (w 0xe40328005011a 0x10cc36b852e8013 0x127c19685d703a2 0x65406480090336)))))) (q (q (q (q (q (w 0xe4046800500ca 0xb040ef83208013 0x338a018c2190046 0xb9c15140398046) (w 0x24042821906c6 0x31414387b880cb 0x19600280650efa 0x25c0a182c9193d)) (q (w 0x17e4002409781fa 0x274511896a813b 0x240ce80650432 0x27451187ba813b) (w 0x1940048219033a 0x2862fc877c813b 0x1e0405080590efd 0x2410c8005013a))) (q (q (w 0x934422406580ca 0x18e406f81ef0492 0x80c07b8225074e 0x86417388a914b6) (w 0x2760e7859f0bae 0x18e406f81ef0491 0x3dc11283a70fea 0x274454820302da)) (q (w 0x86410d819b0986 0x1400481cf0bae 0x88c454816c813b 0x175c10c809d0143) (w 0x17a04ec0050012 0x18e41d380df042e 0x16c0b6828d0382 0x86c0cd84c31152)))) (q (q (q (w 0x1400485d70432 0x284032809d0386 0x142eb80090432 0xa1c01887b880bf) (w 0x163c2c8805a80cb 0x14032800880b7 0x130c02d8bcc80cb 0x8d4111405b8436)) (q (w 0x1ee40ec832f00b6 0x17c03287bb00b2 0x2410c80050bae 0xaac10c811080b7) (w 0xb4a004c05b0012 0x74029405b83ae 0x572032c00900bf 0x302449e409d81a2))) (q (q (w 0x1c07c40a1811a 0x1f5c4de8008800f 0x3143eb832f011a 0x1de45cb80388193) (w 0x1644101816902e2 0x82440580710b6e 0x1354403874d0c9e 0xc14631824a81bf)) (q (w 0x1f5c06f87ef0386 0x3240468783197a 0x3260328009000a 0x3246388cbd000d) (w 0x282032c065000a 0x2400280650bae 0xaf404b809880cb 0x25e18581c30332))))) (q (q (q (q (w 0x1ee2050c2a706c9 0x328c2c881571856 0x19402a8065000a 0xd8c12a82268193) (w 0x37e10380230212 0xd841af81610e15 0x3de0118225044e 0x504171825313f1)) (q (w 0x18dc4118193063e 0x81c01180df06c6 0x1ee407ec2ab01bf 0x1420d8d01039e) (w 0xf82084c0650012 0x2f8a087c0d101b2 0x13540384123861e 0x1efc3a0877d0f92))) (q (q (w 0x2410385910246 0x1408480c900ca 0x8b414980de80e3 0x217c0fc81cf0b22) (w 0x1c41a2820700b2 0x19400480050212 0x1c631e85868013 0x5b4064c0230449)) (q (w 0x80c0328109840e 0x60c0d040098012 0x48e26b80e480cb 0x156c30f898b0a81) (w 0x81c02c413594b6 0x32631b80c880b3 0x3a0a1c2070541 0x4ac261400f861e)))) (q (q (q (w 0x51e1b183210257 0xc241058065127d 0x2465c800480cb 0x57653087e282af) (w 0x2433580050bae 0x178c2e0416182ae 0x5ce0ba827282e3 0x9ba0bac66b02b9)) (q (w 0x1ee4036824f039e 0x8841498019063a 0x214302811103be 0x29642668c550fae) (w 0x2400285d702ae 0x31420b406d82c2 0x1b20abc00900da 0x4a454c4161818a))) (q (q (w 0x4a620a86cd0dbe 0x6160de8ceb13ed 0x243358a4b0009 0x360a0cac08d0313) (w 0x215a0ccc06d0312 0x1b40ca830f0312 0x217c18187548343 0x340411d8b5301ca)) (q (w 0x29640e784d109ae 0x209c3b187c90ea6 0x192406880d9198a 0x2433580050bae) (w 0x68424d806d068a 0x6260c481950332 0x6240ab829f00d9 0x584651877c832b))))))) (q (q (q (q (q (q (w 0x337a0ccc005032a 0x136409f84e516a6 0x19ac0dc84cd09a6 0x167c3c280090c92) (w 0x140ca81610efa 0x55c0cc81c10866 0x1b416880830312 0x4fe0c481570c0a)) (q (w 0x4fc3c48a5d1b05 0x5843be81cf0b3e 0x1b400285d7032a 0xa640c287ee827f) (w 0x134c26c81710d9a 0x296412d81c703b6 0x1b429e891f12c6 0x201c324866b0bae))) (q (q (w 0x2400286dd0e9a 0xc141024157827e 0x13940cb853082c3 0x90430a80c10756) (w 0x9c1e083c70802 0x296411784cd02d2 0x10cc324810d060a 0x9e2db86dd0012)) (q (w 0x1f0440981450495 0x30636e810d045e 0x139406082bf0d19 0x55c01384330a62) (w 0x4fc36e80e701e2 0x142eb80090cd6 0x247a0b8c06d0312 0x8341228c47168a)))) (q (q (q (w 0x9c2db8197054a 0x1b7407380f102ae 0x175c004866b027e 0x5c40368189000a) (w 0x2400285d7194e 0x5c619d8178804f 0x3ac2798169099e 0x434036822f0182)) (q (w 0x55c2db84950c92 0x2400280e701e2 0x624013849f1026 0x1b40b0813f0dba) (w 0x62436e80e701e2 0x55c09f8009000a 0x8244054027811a 0x9c09f80050dba))) (q (q (w 0x2d4c5654027811a 0x1f2c19e859f1152 0x13940a487c113e6 0x134c29c8535093e) (w 0x125452c8127099a 0x21414f885f008a 0x142eb806d0092 0x18141a2813f0cd6)) (q (w 0x19240c48433004e 0x8243e140c18012 0x2a640a9812881cf 0x2d4c09a875919be) (w 0x30c5748b330abe 0x136407381cf0b3e 0x192433581b709a6 0x29641a2804910be))))) (q (q (q (q (w 0x9c14f80050bae 0x2c84004818900da 0xb44041813f0182 0x624013860500da) (w 0x2624a80bc800b 0x72410b83ab035d 0x64c3da8098804f 0x12036c1c90306)) (q (w 0x16d400240838aaa 0x3061c78004817b 0x12061c1e70009 0x152c00240e78b66) (w 0x4d62a68004824f 0x1209fc56d0009 0x159400241498ace 0x55e2ee800482a7))) (q (q (w 0x120b4c3930009 0x78c00241798b62 0x6160f580048307 0x120c4c1e90009) (w 0x15a4002419383c2 0x6662ed8004832b 0x12041c08311d5 0x270400241a1937e)) (q (w 0x6be33f80048353 0x120dbcaa90009 0x251400241b991fa 0x6360c68004837f) (w 0x120e3cc670009 0x6ac00241cf941a 0x69e0d380048357 0x120eac6ad0009)))) (q (q (q (w 0x2ecc00241d9939a 0x7862d3800483b7 0x12019c0330009 0x154400241e387da) (w 0x10e021800483cf 0x120f4c8190009 0x32c00241eb8722 0x3600680048197)) (q (w 0x120f6c3770009 0x35c00241fd869a 0x806130800481af 0x12102c3330009) (w 0x33c002420984ba 0x82e11b8004819f 0x1205bc0b70009 0xb5c28e40059256))) (q (q (w 0xcbc5f2802c841b 0x83e2d18b22805b 0x83a000c0010f01 0xdac1b6881d1642) (w 0x7b60b681ec841f 0x1eea084c1c90211 0x1d7c0f340b18162 0xa3c02181c1074a)) (q (w 0x88601981a6842f 0x10c1104217842e 0x7a40c488348443 0xa3c02184470c8a) (w 0x19f41eb8043042e 0x896010802c842f 0x89e32484251a16 0x30240108c7b0059)))))) (q (q (q (q (q (w 0x302410b8226846b 0x173411a8174842f 0xf5c1104217842e 0x1840ec80988443) (w 0x78c1e1829101fe 0x128c0e085ef074a 0x22843fd40618086 0x88207fc32f1686)) (q (w 0x10ba030c44700c2 0x1840ecc4251a2a 0x3fc0ae4061842e 0x18603085cd0cd6) (w 0x209c3b1802d0fc5 0x16ac0d48a9482bb 0x7ec17641e38086 0x119409484690576))) (q (q (w 0x83456e41298826 0xaac0fdc12909d2 0x2e940b980c70f72 0x1d1401981e30fba) (w 0x174c134877f0faa 0x2c6442a832f04c6 0x13540a78b4314c2 0x1924604866b02ba)) (q (w 0x63c519420d80c2 0x8b40fa811c842f 0xe8c10b87b90b46 0x337c1e787dd0e0e) (w 0x99405d81e30d9e 0x298413185d30bb2 0x1d1424684d51686 0x19243f187d50fb2)))) (q (q (q (w 0x19ac086845b068a 0x186106806101fe 0x1842e68cef02e9 0x3b40a9406183b2) (w 0x10c01981e1037e 0x30c0f440bb80c2 0x19f4160864481db 0x55c0cc87f3088e)) (q (w 0x184021866b14c2 0x2ee05d85cd051e 0x8ac02580470251 0x1ff40d180e501f6) (w 0x99413185d3174a 0x2d0c0008c99029e 0x19ac42a8d071a16 0x173407680b10c92))) (q (q (w 0x10bc24684d514b2 0x603080bb018a 0x201c3a680a50fad 0x14a023c08d003a) (w 0x29842e680ed065a 0x11c046866b1686 0x62000c0010097 0x1860398099025a)) (q (w 0x29204cc00104b1 0xb52058c4d51632 0x7040b6820703aa 0xb140db83728177) (w 0x39618781a10372 0x123426a8a0514c1 0x6540a4837b0b9a 0x3fe019815281f7))))) (q (q (q (q (w 0x743f789250fad 0x10c07d411d8132 0x26410e80c3011a 0xcc0494099823a) (w 0x4a6101804302da 0x409481170071 0x5c2000c099023a 0x3ac3e0800909e6)) (q (w 0x4043400988f6 0x45e492822e8133 0x58c08ec32b0021 0x26604c812981f2) (w 0x45c07c412d8176 0x404c812d023e 0x47e0ff87d6822f 0x10c0b681d10595))) (q (q (w 0x7f4140412d8406 0x4b4021816d03a2 0x87408b8099025b 0xc5c0c540998002) (w 0x5c604c8001022f 0x46400682331529 0x704302802f0866 0x330208cc00102e2)) (q (w 0x282c01741a3856a 0x466000811902e2 0x4a20dbc11d170d 0x9f40d341198232) (w 0x128401a8533109e 0x181401980850086 0x22414280dc834f 0x52206ec0330086)))) (q (q (q (w 0x44441185ff0ebe 0x69c1d380dd03be 0x5c402180330c0a 0x26608c80990002) (w 0x24943a487f10149 0x26604c812881bb 0x401980bb0259 0x466019812c8177)) (q (w 0x4a604c80bb01f1 0x3ba05dc0990175 0x5b40e881550026 0x2345c386dd02ee) (w 0x1b740bb80a70232 0x4a405d808d170e 0x204a009c0010132 0x105c1258009028a))) (q (q (w 0x8744ae832d11e6 0x71c04680ed0b9a 0x26061821d0086 0x3940048c71045d) (w 0x10c10e81950002 0x62004c0130186 0x35c0ef813d00e6 0x33c3028085038e)) (q (w 0x266021814904fa 0x77c088801f0639 0x363028433001a 0xcc04c82dd0315) (w 0x3c40d586f08133 0x6e412540a78f7a 0x26406282570632 0x2600080130012)))))))) (q (q (q (q (q (q (q (w 0x4e4009c32d0021 0x2ee0d78a7c8133 0x36a067c09d0495 0x14ca000c0010012) (w 0x54a004c07501c6 0x1394639876102d2 0x17bc34c85e10d22 0x70402187e512be)) (q (w 0x298405c85cd065e 0x724021866b16ae 0x40ae81c10c92 0x1ee45d287dc81cb) (w 0x19ac5308b570efe 0x5743358b57065e 0x11c07280010aba 0x51c0d487fe808f))) (q (q (w 0xb1c04280430c0a 0x3600681e681cb 0x3438681571529 0x13d2006c06f058e) (w 0xdc01d807f0e3e 0x31ec052841319be 0x27fc1f985d309a6 0xcbc33586491962)) (q (w 0x181421987cc806f 0x34505803708ea 0x11c00080e50382 0x18145788d16801b) (w 0x210c3c787c90396 0x5fa01dc0850fc6 0x1784026869304fe 0x10c04880930736)))) (q (q (q (w 0x4540198ac703de 0x44c0f7860d01c2 0x19ac2d1804d80a2 0x1d143bf87b90fba) (w 0xb1c12b86490392 0xdc2ae803b0566 0x342ae803b0566 0x95c0b180470002)) (q (w 0xde0008109001b 0x400e81ed00a5 0x3406d8037001a 0x327c0698a74801b) (w 0x2241cd86e301c2 0x219c24081d30bc2 0xde00081c90086 0xcc05c8cdb0fc9))) (q (q (w 0x19ac3f181c90086 0x416c800d0002 0x336c01b403b801a 0xcc1978b430002) (w 0x416c803b001a 0xaf40384033801a 0xcc18581c9051a 0xce000800d031e)) (q (w 0xcc0db80130fad 0xcc02f80da8027 0x4c000800d02f6 0x2e5c095831c801b) (w 0x6e40878c8106ba 0x4e0e4830300da 0xce000800d0096 0x17ec030812500c5))))) (q (q (q (q (w 0x6fc2a9801504fa 0x2640c182150a92 0x10cc01381a9032e 0x4c15f81c90086) (w 0x132013c0d70382 0x19ac32482bf0392 0x29c01381910b46 0x1d3424a803302c2)) (q (w 0x95c009808d082e 0x34062800d0002 0x43c00f80388027 0x1b457381b906ba) (w 0xdec07f40278606 0xcb466485cd140e 0x10c604805309aa 0x5840098027011a))) (q (q (w 0x4c06d8001001a 0xbd2000c00d018a 0x223c3f8400d852a 0x84016836d06de) (w 0x13b414184c08027 0x3ac03e8cb51246 0x1ee43f281f90006 0x43ea87450efe)) (q (w 0x1e04536877c804f 0x2009c0270026 0x6a2013c0230116 0x2dc3f940338c72) (w 0x19c56b818302de 0x2e5c192403782ba 0xb3417182a90e56 0xf8c05e81350376)))) (q (q (q (w 0xc7201cc1310cfa 0x23c02e8247172e 0x2f401c80f307be 0xe6098813707c6) (w 0xe40c9818907bd 0x49c07d4039826e 0xe405b80bd152a 0x123426a8b19044a)) (q (w 0x10e4fc81808077 0x32bc13582e3064a 0x29ac0f540478cf6 0x2a5419086390cd2) (w 0x1d84167812f008e 0x123426a8b19044a 0x6240c98039017a 0x28c3dc403b8076))) (q (q (w 0x1f543ec87450efe 0xec51280478002 0x5a409f403b806e 0x5bc386812f0ec2) (w 0xb1c05b8a9513be 0x10c171404b80de 0x19ec657870d0d96 0x1852021c2c702de)) (q (w 0x1b2c0d889f903ca 0xcfc0ab842d0066 0x2894041804b0086 0xdc01d806500de) (w 0x4d406c83788077 0x190407d404b81a2 0x13605e80c30342 0x28a025c04b01f5)))))) (q (q (q (q (q (w 0x6140c1818d0df6 0x217c02580d10002 0x123458c834502f2 0x98c52c405189aa) (w 0x8b414980df1686 0x13540bc804b037a 0x1df40fc80010b32 0x402680510f02)) (q (w 0x98c4aa803e809b 0x1bec2cc81050572 0x614663818d0f0e 0x2b9c06881b9037a) (w 0x123426a804d0606 0xd540a3403f8002 0x37c1038023009b 0xdc01f803a80a3))) (q (q (w 0xee0c7809e806f 0xd1442f8a6d0fc5 0x4ec261403b8076 0x336c037822906ba) (w 0xfe1858143031e 0x1d04058403b8076 0x12340c78a330f72 0x27fc23f8a5880bb)) (q (w 0x14202fc0010b32 0x1860a182070192 0x7e400185e100be 0x426a805d1676) (w 0x128c43a8c9e80bb 0x282036c6670202 0xc2c0908097040e 0xcbc67080718002)))) (q (q (q (w 0x1c203ec1210f72 0x28043a287e5035a 0x135402e806d00fa 0xec246818f021a) (w 0x224c0a9403b806e 0x4cc32082cd0292 0x14410985ff055e 0x14603080df0046)) (q (w 0xde01b80c50075 0x6640ab80391529 0xe601b87b90052 0x14d43f98cb100e9) (w 0x173413e819902ae 0x21401484330c0a 0x1efc05240298f92 0xa4369803b8e82))) (q (q (w 0xa601b80390346 0x402084710fc9 0x51c0198a948073 0x11c03782c70086) (w 0x21404186050fc6 0x332c01b8029043e 0x30420540298052 0x19ec0198ac08087)) (q (w 0x21416081470cfa 0x632019c605053e 0x1ca023cae701a2 0x59427f801903b6) (w 0x9f426182af0a6a 0x17840ea86110c32 0x18140bc885f0006 0x404283450866))))) (q (q (q (q (w 0xdc01480490066 0x69413e8a188033 0xbc219860502f2 0x21e2014c66b094a) (w 0xbc2198179012a 0x8640048219094a 0x6425280850052 0x27e40a04009806e)) (q (w 0xb04011831f0642 0x19ac0fc81128033 0x1ee43ea87dd0efe 0xa600080090976) (w 0xbe52c8ba513fd 0x174c134817303f5 0x39c155814f04c6 0x54406385cd0052))) (q (q (w 0x5d433584d51686 0x1d143ea87dd0efe 0x57424680090fb2 0x292014c0010ca2) (w 0x12340148c7b0042 0x1943dc402982ba 0x13544ff8a59174a 0x57400487dd0efe)) (q (w 0xa60ae8d150052 0x85c3dc81f900bd 0x426a803f1676 0xa6014815d1a2a) (w 0xc5c00981d701ed 0xa41a2820701fa 0x3da009c0091232 0x8c06f82c7009a)))) (q (q (q (w 0xa400982070386 0xa8430180508027 0xa4103806101be 0x21c3dc40138026) (w 0x29442140298026 0x1962019c81d0eb2 0x52c34984b102b2 0xfcc2e686130bc2)) (q (w 0xcbc342895d1806 0xde000864b0cd6 0xaac073860518f6 0xfc590825e807f) (w 0x1f22019c0090066 0xcc3a087bf014a 0xda019c0130052 0x20ac3e580e70556))) (q (q (w 0x40421c806a806f 0x282c06e85390616 0x181400481670f92 0xcc01b84a1033a) (w 0xa601480130c0a 0x92019cb21084d 0x2fb413b82e10d1e 0x1f743bf87d5073a)) (q (w 0x2422d88a50c96 0x29421f40258002 0x1a4427889250fe2 0x17342ec86130bc2) (w 0xcbc65889ff1806 0x192c33580250042 0xaac36980010c0a 0x10fa012c01301ce))))))) (q (q (q (q (q (q (w 0x1a142e985d91af2 0xcbc658839d014a 0x1f0c3a087bf0cd6 0x192c00980250f72) (w 0x24014845b114a 0xaac37b40258002 0x4fa01bc7b900f2 0x183c1bd80d5072a)) (q (w 0x107c29683b5054e 0x57c27285330a6a 0x173449287bb0616 0xe744ff84cd12ba) (w 0x59c25d87c3090a 0x18140ce8009065e 0xa40128001006e 0x41c0da40258026))) (q (q (w 0x199c30282c70602 0x44c0f781f90faa 0x243ee87e50efe 0x942cc866b0026) (w 0x83c3c240298002 0x946658028806f 0x21425585388053 0x107c01784cd0c0a)) (q (w 0xe743bf801305b6 0xa422d80250fba 0x9466580010012 0x14cc266805e8053) (w 0x18140ce84a1006a 0xbe00087d503f2 0x1f941ac862b1335 0x1f743ea81f9005e)))) (q (q (q (w 0x181416180010012 0xa740278230805f 0xfe00081f908d2 0x260c30282c30569) (w 0x94009802f0396 0x4c04340258052 0xa400981168053 0x8640cd81cc805f)) (q (w 0x1340e18026809b 0x94014802f0386 0x18dc0e640278026 0x44426181470436) (w 0x940ce82190046 0x14d2009c013004e 0x3445b540258466 0x4c004830f11fe))) (q (q (w 0x17c2688122804f 0x12ec00185e302a2 0x1f0c0fc8759103a 0x235c0008009004e) (w 0x243fa80130012 0x2b5c1b982088053 0x63416f80d90c82 0xbe00980d10372)) (q (w 0x1363358013001e 0x4c0268311005d 0x44c3c7402f8cd6 0x166c335805f09aa) (w 0xd1442f81f90052 0x30c2014c001005e 0x34406c80050176 0x4c0628028800b))))) (q (q (q (q (w 0x2401387c28053 0x2b043078024804f 0x19f433d801f038e 0x77c0a3831d0c72) (w 0x1f2c01a82c10222 0x18143be87c917da 0x4c59d8009053e 0x40138029010a)) (q (w 0x1e2200fc013018a 0x9600087590146 0x248c64d880f0cc9 0x940898739007e) (w 0x114269814f0826 0x19ac009860500be 0x7e400480370b32 0x217c00080030bc6))) (q (q (w 0x7e00f8029068a 0x7c012c0c50025 0x3c0dc8018803f 0x3e00f82070026) (w 0x52200cc0310025 0x88c31c86030bfe 0x62013c19b00b6 0xc82007c01f001e)) (q (w 0x81c16080230282 0xc2f0801f0026 0x7c00c8001001e 0x154009400f9676) (w 0x2982007c00f003e 0x1e1c3918105174a 0x2b9c0dc818515ae 0xc0c004804701a2)))) (q (q (q (w 0x943358013001e 0x26009800f00b2 0x240098049001d 0x1d3401687d68013) (w 0x47a007c009100e 0x2404682570c3a 0x135424a80048027 0x23400984170186)) (q (w 0x2412b80530012 0x660df80ce800b 0x32c033800b02ae 0x7e004801301ce) (w 0x10ec0c3867d0415 0xdec00a845711f2 0x60c0ca81a9039e 0x12540bc80cf026a))) (q (q (w 0x105c00980a3045e 0x23400f819f0e9a 0x40048257100e 0x18bc05f80f48027) (w 0x2a44b0839d0aea 0x2654006817f132e 0x7dc0f989a71692 0x194400981910226)) (q (w 0x28c2cc866b092a 0x67c3a68417000a 0x95c403808d003e 0x3a2002c0090002) (w 0x3615287c7032e 0x39c00780c30095 0x24046800900a6 0x360e8800c801f)))))) (q (q (q (q (q (w 0x84c03a81c50365 0x81430c81990016 0x744219800d0c36 0x27ea006c009000a) (w 0x340c882431142 0x2343eb815b065e 0x4004800503a2 0x3405b82ac8027)) (q (w 0x2400c400d8012 0x17f40cb8080802b 0x1405a81d10426 0x1fbc5f681868033) (w 0x7c400c828b0036 0x90c00a81570016 0x32c061800d0322 0x2343c180e70026))) (q (q (w 0x4002800f03a2 0x1d403140138012 0x2a4c1198042802b 0x84c15880af002a) (w 0x74410086110422 0x56004843302f2 0xa2c29a8213032d 0x66400581f100ea)) (q (w 0x10cc00a827d02ae 0x56004800503a2 0x6610881dd0515 0x6e00480e30235) (w 0x10c469888a30015 0x6c29a82b70872 0x90c14b81970032 0x70c00a8191007a)))) (q (q (q (w 0x4c3de80a30fde 0x2343c1874d100e 0x24002800f03a2 0x5dc08f400b8002) (w 0x240058069011a 0xcb4081808c801f 0x32009c0090016 0x2f400780c30196)) (q (w 0x71c09a809c801b 0x4c00580e7001a 0xd0a006c00f0186 0x5f4499807b0006) (w 0x10ac3708013000a 0x300c1e9872f0df2 0xcb4226878516de 0xc8c47d814d011a))) (q (q (w 0x2c034800d0efa 0x9a001c0090002 0x2724100819f0186 0x5c297816b04fa) (w 0x66c19681d10866 0x11d46048a550066 0x2c002808d0006 0x434001c009001e)) (q (w 0x145b68a9a800b 0x1f5c00387b8800b 0x1da003c0090006 0x232005c0010b32) (w 0x128404d400d8012 0x66c020400f8006 0x10cc252802b0a5e 0x4e001800103a2))))) (q (q (q (w 0x17a200ac0a50019 0x34e437e800504f6 0x20743f885970922 0x541b6836b07a2) (w 0x8410f811d0c96 0x802002c00d0002 0x25400987c704fa 0x14009c00303a2)) (q (w 0xea002c11d065e 0xe2005c00d0016 0x2b40aa819b099a 0x74421984a502f2) (w 0x1f9200ac003001a 0xf43ee800f08f2 0x2dbc0a680b3002a 0x5ac47d844d1806))) (q (q (w 0x1f64003829b06a6 0x41968011003a 0x240b14007801a 0x3e4002800a801f) (w 0x16004800f003a 0x11ec06680ab00ad 0x34085830d0026 0x4400580030002)) (w 0x74002832d000e 0x3140014001801e 0x2 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  intro h14 h22 h28 h56 h58 h60 h62 h64 h74 h93 h94 h95 h106 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4044,(R u1 Z6 1),(R u1 Z6 1)⟩,Z940,(R u101 Z1937 101),(R u120 Z2891 120)⟩,⟨⟨(R u7 Z314 7),Z4157,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1148 7),(R u60 Z2229 60),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z529,(R Z1393 u95 95),Z2414,Z3635⟩,⟨Z785,Z1727,(R Z2620 u179 179),Z3943⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4082,(R u1 Z45 1),(R u1 Z45 1)⟩,Z973,Z2022,(R u57 Z2922 57)⟩,⟨(R u7 Z339 7),Z1199,Z2256,(R Z3260 u95 95)⟩,⟨Z577,(R (R (R u93 Z1496 93) u94 94) u95 95),(R (R Z2459 u64 64) u176 176),Z3754⟩,⟨Z806,Z1788,Z2663,(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4104,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1013,(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨(R (R Z410 u10 10) u137 137),(R u121 (R u93 Z1268 93) 121),(R u101 Z2313 101),Z3327⟩,⟨(R u74 Z685 74),(R Z1577 u29 29),(R u57 Z2497 57),Z3899⟩,⟨Z866,Z1865,(R Z2722 u181 181),Z3986⟩⟩,⟨⟨⟨Z185,Z4123,Z185,Z185⟩,(R u22 Z1090 22),(R Z2191 u171 171),(R u121 Z3038 121)⟩,⟨Z493,Z1341,(R (R Z2376 u106 106) u126 126),Z3469⟩,⟨(R u71 Z740 71),(R (R Z1655 u94 94) u95 95),(R (R Z2567 u58 58) u178 178),Z3920⟩,⟨Z894,(R u101 Z1899 101),Z2806,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4066,(R u65 Z22 65),(R u65 Z22 65)⟩,Z947,(R u101 Z1941 101),(R u120 Z2900 120)⟩,⟨(R u71 Z319 71),(R u71 Z1161 71),(R u60 Z2233 60),Z3211⟩,⟨Z540,Z1425,Z2424,Z3651⟩,⟨Z791,Z1734,Z2644,Z3948⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4086 u106 106),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z980,(R Z2035 u56 56),(R u57 Z2926 57)⟩,⟨(R u7 Z343 7),Z1225,(R (R Z2272 u106 106) u124 124),(R u120 Z3298 120)⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R u22 Z1511 22),Z2465,Z3820⟩,⟨(R u1 Z825 1),Z1814,Z2677,(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z157,Z4108,Z157,Z157⟩,Z1020,(R u121 Z2106 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u65 Z424 65),(R u121 Z1276 121),(R u101 Z2322 101),Z3359⟩,⟨Z705,Z1609,(R u121 Z2516 121),Z3905⟩,⟨Z873,Z1870,(R u101 Z2742 101),(R Z3990 u106 106)⟩⟩,⟨⟨⟨Z189,(R Z4133 u106 106),Z189,Z189⟩,(R u22 Z1096 22),Z2217,Z3105⟩,⟨Z499,Z1358,Z2385,Z3501⟩,⟨(R Z754 u95 95),Z1659,(R Z2591 u122 122),Z3924⟩,⟨Z906,(R u37 Z1906 37),(R Z2830 u56 56),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4070 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,Z954,(R u37 (R u7 Z1971 7) 37),(R u120 Z2906 120)⟩,⟨(R u71 Z327 71),(R u71 Z1174 71),(R u60 Z2237 60),(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1432,Z2432,Z3666⟩,⟨Z797,Z1751,(R u60 Z2649 60),Z3952⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4090,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z995 u28 28) u148 148),(R u120 Z2051 120),(R u121 Z2935 121)⟩,⟨(R u71 Z365 71),(R Z1229 u86 86),(R u37 Z2278 37),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u93 Z635 93),Z1558,Z2483,Z3825⟩,⟨(R u65 Z843 65),Z1822,(R u120 Z2685 120),(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z161,(R Z4115 u106 106),Z161,Z161⟩,(R (R Z1049 u5 5) u29 29),Z2128,(R u57 Z3010 57)⟩,⟨(R u74 Z472 74),Z1288,(R u62 Z2332 62),Z3385⟩,⟨(R u7 Z716 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2529 121),Z3911⟩,⟨Z878,(R u37 Z1883 37),(R u22 Z2760 22),Z3994⟩⟩,⟨⟨⟨Z288,Z4140,Z288,Z288⟩,(R (R u22 Z1100 22) u150 150),Z2221,(R u57 Z3116 57)⟩,⟨Z514,(R (R Z1365 u28 28) u155 155),Z2394,Z3525⟩,⟨Z768,(R u37 (R u1 Z1678 1) 37),Z2600,Z3928⟩,⟨Z919,(R u37 Z1911 37),(R u120 Z2839 120),Z4036⟩⟩⟩,⟨⟨⟨⟨Z35,Z4074,Z35,Z35⟩,Z964,(R u101 (R u71 Z1997 71) 101),(R u120 Z2910 120)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1187,Z2241,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u74 Z573 74),(R Z1445 u124 124),Z2439,Z3696⟩,⟨Z801,(R Z1763 u106 106),(R u60 Z2656 60),Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4094,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1000,(R u120 Z2057 120),(R u121 Z2939 121)⟩,⟨(R u71 Z370 71),(R u57 Z1245 57),(R u37 Z2290 37),Z3321⟩,⟨(R Z647 u69 69),Z1563,Z2487,Z3895⟩,⟨(R u65 Z856 65),(R Z1842 u164 164),(R u37 Z2703 37),Z3981⟩⟩,⟨⟨⟨Z181,Z4119,Z181,Z181⟩,(R (R Z1072 u69 69) u86 86),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u57 Z3014 57)⟩,⟨(R u74 Z483 74),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u62 Z2346 62),Z3424⟩,⟨(R u7 Z725 7),Z1651,(R (R Z2562 u58 58) u178 178),Z3915⟩,⟨(R u22 Z882 22),(R u101 Z1892 101),(R u62 (R u22 Z2773 22) 62),Z4020⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4147,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1137 7),Z2225,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z522,(R Z1389 u95 95),Z2408,Z3611⟩,⟨Z778,(R u101 (R u65 Z1704 65) 101),(R Z2615 u179 179),Z3938⟩,⟨Z926,(R u101 Z1933 101),Z2858,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4045,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z943,(R u101 Z1938 101),(R u120 Z2892 120)⟩,⟨⟨(R u7 Z315 7),Z4161,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1149 7),Z2230,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z532,Z1421,Z2415,Z3641⟩,⟨Z787,Z1728,Z2641,Z3945⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4083,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z974,Z2026,(R u57 Z2923 57)⟩,⟨(R u7 Z340 7),Z1213,Z2258,(R Z3261 u95 95)⟩,⟨(R u74 Z588 74),(R (R (R u93 Z1497 93) u94 94) u95 95),(R (R Z2460 u64 64) u176 176),Z3756⟩,⟨Z811,Z1791,(R u60 Z2667 60),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4105 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1017,(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨(R u74 (R u65 Z415 65) 74),(R u121 Z1270 121),(R u101 Z2316 101),Z3328⟩,⟨(R u74 Z691 74),(R Z1579 u29 29),(R u57 Z2499 57),Z3900⟩,⟨Z868,Z1867,(R u101 Z2729 101),Z3987⟩⟩,⟨⟨⟨Z186,Z4130,Z186,Z186⟩,(R u22 Z1091 22),(R Z2193 u171 171),(R u121 Z3039 121)⟩,⟨Z494,Z1352,(R (R Z2380 u106 106) u126 126),Z3470⟩,⟨(R u71 Z742 71),(R (R Z1656 u94 94) u95 95),Z2586,(R Z3921 u106 106)⟩,⟨Z899,(R u101 Z1901 101),Z2817,(R Z4025 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4067,(R u65 Z23 65),(R u65 Z23 65)⟩,Z948,Z1957,(R u120 Z2902 120)⟩,⟨(R u71 Z320 71),(R u71 Z1165 71),Z2234,Z3226⟩,⟨Z541,Z1426,Z2427,Z3661⟩,⟨Z794,Z1735,Z2645,Z3949⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4087,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z991 u28 28) u148 148),Z2048,(R u57 Z2927 57)⟩,⟨(R u7 Z344 7),(R u120 Z1226 120),(R (R Z2273 u106 106) u124 124),(R u120 Z3299 120)⟩,⟨(R u93 Z628 93),(R u62 Z1513 62),Z2470,Z3821⟩,⟨(R u1 Z827 1),Z1817,(R u120 Z2679 120),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z158,Z4109,Z158,Z158⟩,Z1021,(R u121 Z2109 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u65 Z431 65),(R u121 Z1277 121),Z2325,Z3380⟩,⟨(R u7 Z710 7),Z1614,(R u121 Z2519 121),Z3906⟩,⟨(R u22 Z875 22),(R u37 Z1873 37),Z2748,Z3991⟩⟩,⟨⟨⟨Z190,(R Z4134 u106 106),Z190,Z190⟩,(R (R u22 Z1097 22) u150 150),Z2218,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z503,(R (R Z1362 u28 28) u155 155),Z2388,Z3505⟩,⟨Z758,(R u37 (R u1 Z1666 1) 37),(R Z2592 u122 122),Z3925⟩,⟨Z910,(R u37 Z1907 37),(R u120 Z2833 120),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4071,(R u65 Z32 65),(R u65 Z32 65)⟩,Z956,(R u37 (R u7 Z1973 7) 37),(R u120 Z2907 120)⟩,⟨(R u71 Z328 71),Z1182,Z2238,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1434,Z2434,Z3668⟩,⟨Z798,Z1754,Z2650,Z3953⟩⟩,⟨⟨⟨Z88,Z4091,Z88,Z88⟩,(R (R Z996 u28 28) u148 148),(R u120 Z2054 120),(R u121 Z2936 121)⟩,⟨(R u71 Z366 71),Z1235,(R u37 Z2281 37),Z3317⟩,⟨(R u93 Z637 93),Z1559,Z2484,Z3854⟩,⟨(R u65 Z845 65),Z1825,(R u120 Z2686 120),(R Z3974 u14 14)⟩⟩,⟨⟨⟨Z162,Z4116,Z162,Z162⟩,(R u93 Z1060 93),(R (R Z2138 u58 58) u170 170),(R u57 Z3011 57)⟩,⟨(R u74 Z477 74),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u62 Z2335 62),Z3386⟩,⟨(R u7 Z720 7),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2532 121),Z3912⟩,⟨Z879,(R u37 (R Z1888 u5 5) 37),(R u62 (R u22 Z2762 22) 62),Z3998⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z4141,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R (R u22 Z1102 22) u150 150),Z2222,(R u57 Z3117 57)⟩,⟨Z515,(R (R Z1366 u28 28) u155 155),Z2401,Z3608⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),Z2606,Z3929⟩,⟨Z921,(R u37 Z1913 37),(R u120 Z2841 120),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4078,(R u1 Z38 1),(R u1 Z38 1)⟩,Z966,(R u101 (R u71 Z1999 71) 101),(R u120 Z2911 120)⟩,⟨Z334,(R u22 Z1193 22),(R u60 Z2242 60),Z3251⟩,⟨(R u74 Z574 74),(R Z1446 u124 124),Z2444,Z3743⟩,⟨Z802,Z1765,Z2657,(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4101,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1005,Z2064,(R u121 Z2940 121)⟩,⟨Z386,(R u57 Z1250 57),(R Z2299 u173 173),Z3322⟩,⟨(R u74 Z679 74),Z1571,Z2488,Z3896⟩,⟨Z859,(R Z1843 u164 164),(R u37 Z2710 37),Z3982⟩⟩,⟨⟨⟨Z182,Z4120,Z182,Z182⟩,(R u22 Z1081 22),Z2170,(R u57 Z3015 57)⟩,⟨(R (R u74 Z488 74) u106 106),(R u74 Z1317 74),(R Z2351 u14 14),Z3427⟩,⟨(R Z728 u143 143),Z1652,(R (R Z2563 u58 58) u178 178),Z3916⟩,⟨(R u22 Z883 22),(R u101 Z1895 101),(R u120 Z2780 120),Z4021⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4148,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1139 7),(R u60 Z2226 60),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z523,(R Z1390 u95 95),Z2409,Z3613⟩,⟨(R Z779 u14 14),Z1712,(R Z2616 u179 179),(R Z3939 u14 14)⟩,⟨Z928,(R u101 Z1934 101),(R u120 Z2887 120),(R Z4041 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4049,(R u65 Z19 65),(R u65 Z19 65)⟩,Z944,(R u101 Z1939 101),(R u120 Z2896 120)⟩,⟨(R u7 Z316 7),(R Z1151 u151 151),(R u60 Z2231 60),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z535,Z1422,Z2418,Z3644⟩,⟨Z788,Z1729,Z2642,Z3946⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,(R u65 Z64 65),(R u65 Z64 65)⟩,Z976,Z2029,(R u57 Z2924 57)⟩,⟨(R u7 Z341 7),(R u120 Z1215 120),Z2267,(R Z3262 u95 95)⟩,⟨Z597,(R (R u93 Z1498 93) u94 94),(R (R Z2461 u64 64) u176 176),Z3757⟩,⟨(R u1 Z814 1),Z1799,(R u120 Z2674 120),(R Z3967 u14 14)⟩⟩,⟨⟨⟨Z141,Z4106,Z141,Z141⟩,Z1018,(R u57 Z2080 57),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u74 (R u65 Z418 65) 74),(R u121 Z1271 121),(R u101 Z2317 101),Z3351⟩,⟨(R u74 Z696 74),Z1606,(R u57 Z2503 57),Z3903⟩,⟨(R u22 Z869 22),Z1868,(R u101 Z2734 101),Z3988⟩⟩,⟨⟨⟨Z187,Z4131,Z187,Z187⟩,(R u22 Z1094 22),(R Z2194 u171 171),(R u121 Z3040 121)⟩,⟨Z496,Z1353,Z2382,Z3475⟩,⟨(R u71 Z746 71),(R Z1657 u95 95),(R Z2588 u122 122),(R Z3922 u106 106)⟩,⟨Z904,(R u101 (R Z1904 u69 69) 101),Z2824,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4068,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,Z1958,(R u120 Z2903 120)⟩,⟨(R u71 Z321 71),(R u71 Z1167 71),(R u60 Z2235 60),Z3227⟩,⟨Z546,Z1428,Z2429,Z3663⟩,⟨Z795,Z1737,Z2646,Z3950⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4088,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R (R Z992 u28 28) u148 148),(R u120 Z2049 120),(R u57 Z2928 57)⟩,⟨(R Z360 u136 136),(R u120 Z1227 120),(R (R Z2275 u106 106) u124 124),Z3300⟩,⟨Z629,(R u62 (R u22 Z1515 22) 62),Z2479,Z3823⟩,⟨(R Z833 u145 145),Z1818,(R u120 Z2680 120),(R (R Z3971 u14 14) u106 106)⟩⟩,⟨⟨⟨Z159,Z4113,Z159,Z159⟩,Z1022,(R Z2112 u106 106),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u74 Z467 74),(R u121 (R u93 Z1279 93) 121),Z2329,Z3382⟩,⟨(R u7 Z713 7),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2523 121),Z3909⟩,⟨(R u22 Z876 22),(R u37 Z1879 37),Z2753,Z3992⟩⟩,⟨⟨⟨Z247,(R Z4135 u106 106),Z247,Z247⟩,(R (R u22 Z1098 22) u150 150),Z2219,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z509,(R (R Z1363 u28 28) u155 155),Z2389,Z3506⟩,⟨Z764,(R u37 (R u1 Z1672 1) 37),(R Z2593 u122 122),Z3926⟩,⟨(R Z911 u86 86),(R u37 Z1908 37),(R u120 Z2834 120),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4072,(R u65 Z33 65),(R u65 Z33 65)⟩,Z958,(R u37 (R u7 Z1974 7) 37),(R u120 Z2908 120)⟩,⟨(R u71 Z330 71),(R u22 Z1183 22),(R u60 Z2239 60),(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z571 u28 28) u140 140),Z1437,Z2435,Z3670⟩,⟨Z799,(R Z1759 u106 106),Z2651,Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4092,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z997,Z2055,(R u121 Z2937 121)⟩,⟨(R u71 Z367 71),(R u57 Z1239 57),(R u37 Z2284 37),Z3318⟩,⟨(R u93 Z641 93),Z1560,Z2485,Z3866⟩,⟨(R u65 Z847 65),(R Z1839 u164 164),Z2689,(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z163,Z4117,Z163,Z163⟩,(R u93 Z1064 93),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u57 Z3012 57)⟩,⟨(R u74 Z478 74),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u62 Z2341 62),Z3388⟩,⟨(R u7 Z722 7),Z1649,Z2541,Z3913⟩,⟨Z880,(R u101 Z1889 101),(R u62 Z2770 62),Z4017⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z4142,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,Z1129,Z2223,(R u121 Z3142 121)⟩,⟨Z519,Z1369,Z2404,Z3609⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),Z2610,Z3930⟩,⟨Z922,(R Z1931 u166 166),Z2843,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4079,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,(R u101 (R u71 Z2000 71) 101),(R u57 Z2919 57)⟩,⟨(R u7 Z336 7),(R u22 Z1194 22),(R u60 Z2243 60),Z3258⟩,⟨(R u74 Z575 74),(R (R (R u93 Z1494 93) u94 94) u95 95),(R (R Z2456 u64 64) u176 176),Z3746⟩,⟨Z803,Z1773,(R u60 Z2661 60),(R Z3962 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4102,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1008,(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨Z387,(R u57 Z1251 57),(R u101 Z2304 101),Z3323⟩,⟨Z680,Z1572,(R u57 Z2490 57),(R Z3897 u14 14)⟩,⟨Z864,(R Z1844 u164 164),(R u37 Z2712 37),Z3984⟩⟩,⟨⟨⟨Z183,Z4121,Z183,Z183⟩,(R u22 Z1087 22),Z2185,(R u121 Z3036 121)⟩,⟨(R (R u74 Z490 74) u106 106),(R u74 Z1328 74),Z2359,Z3430⟩,⟨(R u71 Z733 71),(R (R Z1653 u94 94) u95 95),(R (R Z2565 u58 58) u178 178),Z3918⟩,⟨Z884,(R u101 Z1896 101),(R u120 Z2791 120),Z4022⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4152,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1143 7),Z2227,(R u121 (R u93 Z3150 93) 121)⟩,⟨Z525,Z1391,Z2411,Z3632⟩,⟨(R Z780 u14 14),Z1724,(R Z2618 u179 179),Z3940⟩,⟨Z935,(R u101 Z1935 101),(R u120 Z2888 120),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4065,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,(R u101 Z1940 101),(R u120 Z2898 120)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1158 71),Z2232,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z538,Z1423,Z2420,Z3645⟩,⟨Z790,Z1732,Z2643,Z3947⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4085 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,Z977,(R Z2034 u56 56),(R u57 Z2925 57)⟩,⟨(R u7 Z342 7),(R u120 Z1217 120),(R (R Z2270 u106 106) u124 124),(R Z3263 u95 95)⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),(R (R u93 Z1499 93) u95 95),Z2462,Z3767⟩,⟨(R u1 Z823 1),Z1813,Z2676,(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z155,Z4107,Z155,Z155⟩,Z1019,(R u121 Z2102 121),Z2999⟩,⟨(R u74 (R u65 Z422 65) 74),(R u121 (R u93 Z1274 93) 121),(R u101 Z2320 101),Z3352⟩,⟨(R Z702 u94 94),Z1608,Z2511,Z3904⟩,⟨(R u22 Z871 22),Z1869,(R u101 Z2736 101),Z3989⟩⟩,⟨⟨⟨Z188,(R Z4132 u106 106),Z188,Z188⟩,(R u22 Z1095 22),(R Z2195 u171 171),(R u121 Z3041 121)⟩,⟨Z497,Z1355,Z2383,Z3500⟩,⟨(R u71 Z749 71),(R Z1658 u94 94),(R Z2589 u122 122),Z3923⟩,⟨Z905,Z1905,(R Z2829 u56 56),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4069,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,(R u37 (R u7 Z1962 7) 37),(R u120 Z2904 120)⟩,⟨(R u71 Z322 71),(R u71 Z1171 71),Z2236,Z3231⟩,⟨Z551,Z1431,Z2430,Z3665⟩,⟨Z796,Z1750,Z2647,(R Z3951 u106 106)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4089,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R (R Z994 u28 28) u148 148),Z2050,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z363 71),(R u120 Z1228 120),Z2276,(R u120 Z3310 120)⟩,⟨(R u93 Z631 93),(R u62 (R u22 Z1518 22) 62),Z2482,Z3824⟩,⟨(R u65 Z840 65),Z1819,Z2683,(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z160,(R Z4114 u106 106),Z160,Z160⟩,Z1023,Z2122,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u74 Z469 74),(R u121 (R u93 Z1280 93) 121),Z2330,Z3384⟩,⟨(R u7 Z714 7),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2525 121),Z3910⟩,⟨(R u22 Z877 22),(R u37 Z1880 37),(R u62 Z2758 62),Z3993⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z4139 u106 106),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R (R u22 Z1099 22) u150 150),Z2220,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z512,(R (R Z1364 u28 28) u155 155),Z2392,Z3524⟩,⟨Z765,(R u37 (R u1 Z1677 1) 37),Z2594,Z3927⟩,⟨Z917,(R u37 Z1910 37),(R u120 Z2837 120),Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4073,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z961,(R u101 (R u71 Z1988 71) 101),(R u120 Z2909 120)⟩,⟨(R u71 Z332 71),(R u22 Z1184 22),(R u60 Z2240 60),(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R Z1444 u124 124),Z2437,Z3689⟩,⟨Z800,(R Z1760 u106 106),(R u60 Z2655 60),Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4093,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z999,(R u120 Z2056 120),(R u121 Z2938 121)⟩,⟨(R u71 Z368 71),(R u57 Z1244 57),(R u37 Z2287 37),Z3319⟩,⟨(R u93 Z644 93),Z1562,Z2486,Z3868⟩,⟨(R u65 Z849 65),(R Z1840 u164 164),(R u120 Z2692 120),(R Z3979 u14 14)⟩⟩,⟨⟨⟨Z180,Z4118,Z180,Z180⟩,(R u93 Z1067 93),(R (R (R Z2141 u10 10) u58 58) u170 170),(R u57 Z3013 57)⟩,⟨(R u74 Z480 74),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u62 Z2343 62),Z3390⟩,⟨(R u7 Z723 7),Z1650,Z2560,Z3914⟩,⟨(R u22 Z881 22),(R u101 Z1891 101),(R u62 (R u22 Z2771 22) 62),Z4019⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4146,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u7 Z1135 7),Z2224,(R u121 Z3143 121)⟩,⟨Z520,(R Z1388 u95 95),Z2406,Z3610⟩,⟨Z777,(R u101 (R u65 Z1703 65) 101),Z2613,Z3937⟩,⟨Z924,(R u101 Z1932 101),Z2850,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4080,(R u1 Z41 1),(R u1 Z41 1)⟩,Z970,Z2011,(R u57 Z2920 57)⟩,⟨(R u7 Z338 7),(R u22 Z1196 22),Z2254,(R Z3259 u95 95)⟩,⟨(R u74 Z576 74),(R (R (R u93 Z1495 93) u94 94) u95 95),(R (R Z2458 u64 64) u176 176),Z3752⟩,⟨Z804,Z1787,(R u60 Z2662 60),(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4103,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1009,(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨(R u1 Z401 1),(R u121 Z1265 121),(R u101 Z2307 101),Z3324⟩,⟨(R u74 Z683 74),(R Z1574 u29 29),(R u57 Z2493 57),(R Z3898 u14 14)⟩,⟨(R u22 Z865 22),Z1845,(R u37 Z2716 37),Z3985⟩⟩,⟨⟨⟨Z184,Z4122,Z184,Z184⟩,(R u22 Z1089 22),Z2188,(R u121 Z3037 121)⟩,⟨(R (R u74 Z491 74) u106 106),(R (R Z1336 u94 94) u122 122),Z2370,Z3446⟩,⟨(R u71 Z736 71),(R (R Z1654 u94 94) u95 95),(R (R Z2566 u58 58) u178 178),Z3919⟩,⟨Z892,(R u101 Z1898 101),(R (R Z2804 u86 86) u126 126),Z4023⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4153,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u7 Z1146 7),Z2228,(R u62 Z3178 62)⟩,⟨Z526,(R Z1392 u95 95),Z2412,Z3633⟩,⟨(R Z782 u14 14),Z1726,(R Z2619 u179 179),Z3942⟩,⟨Z938,(R u101 Z1936 101),(R u120 Z2889 120),Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
