import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (lf 286739) (lf 26940786663461) (lf 1728595) (lf 999532)) (node (lf 2214731789) (lf 26941055115281) (lf 123709890863261) (lf 3178801)) (node (lf 396334361072533512) (lf 549471593488007194) (lf 4353927054535982366758) (lf 94568200896536)) (node (lf 106113677893785) (lf 1613893) (lf 140203773485231) (lf 13087752250))) (node (node (lf 1409392645) (lf 8560118005452542083208) (lf 8117540287063797563540) (lf 9445881521099734106334)) (node (lf 1543675923) (lf 11879653521) (lf 1843297) (lf 3244363)) (node (lf 120409073885339) (lf 35738356211743) (lf 7047258185) (lf 12483526714)) (node (lf 11476983971) (lf 3837319124235667931144) (lf 1007699) (lf 126456722931776))) (node (node (lf 1122313) (lf 26941055131685) (lf 6510288969) (lf 3293443)) (node (lf 86321931657363) (lf 837769598262853778) (lf 9445746396616225063072) (lf 3318163)) (node (lf 4228112407) (lf 106115691405471) (lf 7449960491) (lf 11274879016)) (node (lf 88255274378863047984037892) (lf 6241787981) (lf 1859795) (lf 1736783))) (node (node (lf 1207006482650996740) (lf 7449468967) (lf 16846135515) (lf 3211543)) (node (lf 10671562903) (lf 135802505322663) (lf 486445941139456068) (lf 11275395112)) (node (lf 53328528793625) (lf 9371806279240076607646) (lf 15906676909) (lf 123156845821996)) (node (lf 56628540153895) (lf 778319) (lf 16577781943) (lf 139653010145376)))) (node (node (node (lf 1335429) (lf 468396903785332744) (lf 14698586323) (lf 2089087)) (node (lf 3288604689) (lf 11215908654132681342992) (lf 69825498701855) (lf 3326257)) (node (lf 6789122479188201341064) (lf 12953542813) (lf 9076870068535266394278) (lf 13087473688)) (node (lf 123708011454621) (lf 1459221259950268420) (lf 17248919785) (lf 14228602938))) (node (node (lf 9463472261) (lf 32438613270563) (lf 9003002018649834291348) (lf 9445881518900173848766)) (node (lf 1812127763) (lf 450611) (lf 436900847076180000) (lf 3178833)) (node (lf 981886983952629915) (lf 34638576148527) (lf 15638257893) (lf 1278031)) (node (lf 24741763391523) (lf 1486246157188972620) (lf 2023669) (lf 1736899))) (node (node (lf 22541666230281) (lf 216197523944275980) (lf 15101272277) (lf 3227913)) (node (lf 117108525703317) (lf 3355738132) (lf 6913024035) (lf 3178861)) (node (lf 10805829787) (lf 140200686117047) (lf 9224444023324234498218) (lf 123156577386536)) (node (lf 125905692598437) (lf 7315628109) (lf 16443547861) (lf 15301640271))) (node (node (lf 385055) (lf 12819243183) (lf 14698569883) (lf 3244315)) (node (lf 12282224791) (lf 9076626847213796245654) (lf 128108474425541) (lf 12886007872)) (node (lf 53330676293657) (lf 4362584096) (lf 1957999) (lf 102266795671606)) (node (lf 10847144907794660253730) (lf 1827023) (lf 1007723) (lf 10847144907794660253730)))) (node (node (node (lf 1335443) (lf 92919941079177) (lf 14698569875) (lf 572024230804963390)) (node (lf 14026940557) (lf 11879702697) (lf 140202833862875) (lf 3178821)) (node (lf 7969822190145161576584) (lf 12483657884) (lf 9076870067985174806694) (lf 14228324376)) (node (lf 123708011454609) (lf 1026932878448541828) (lf 1153052362329948336) (lf 139650460008506))) (node (node (lf 13221601413) (lf 129205167038635) (lf 14966907031) (lf 141304358772929)) (node (lf 10403111059) (lf 3959873587) (lf 141302345490653) (lf 3342675)) (node (lf 1302559) (lf 69823216705567) (lf 128108541542568) (lf 15302099044)) (node (lf 3020234789) (lf 1925325) (lf 2007219) (lf 17047249022))) (node (node (lf 9740061028098951421956) (lf 8707655931444491223180) (lf 123159866671256) (lf 3211535)) (node (lf 1237015) (lf 279253416822489110) (lf 15369789603) (lf 3285391)) (node (lf 10671579287) (lf 105015911309471) (lf 7315693645) (lf 100067101294636)) (node (lf 1026915284316102818) (lf 14832771277) (lf 974903) (lf 17046683727))) (node (node (lf 1433745) (lf 16040452263) (lf 6510321755) (lf 3277089)) (node (lf 13745439023113) (lf 106115288719513) (lf 8707908163813707907236) (lf 1695879)) (node (lf 10625756967207516225552) (lf 141300197744825) (lf 13503584176538449985582) (lf 12214460470)) (node (lf 127005338443943) (lf 53331750363153) (lf 8255266875) (lf 127005338443943)))) (node (node (node (lf 1089541) (lf 128105521160359) (lf 121510599237829) (lf 141304358985951)) (node (lf 11879587985) (lf 12953460909) (lf 140202833862815) (lf 3227975)) (node (lf 87421711769747) (lf 35738356244527) (lf 57731273498665) (lf 139648178307096)) (node (lf 6644080675) (lf 1035941177349128326) (lf 974947) (lf 13893107776))) (node (node (lf 1122439) (lf 1053937981860438178) (lf 1108004269683425430) (lf 3195139)) (node (lf 1220629) (lf 12282388643) (lf 8302034753247350751392) (lf 3342685)) (node (lf 6375612447) (lf 96114251527134608856825886) (lf 8255283307) (lf 100066832859176)) (node (lf 6778331173) (lf 1925315) (lf 2023603) (lf 15033172040))) (node (node (lf 92919001325701) (lf 7449485359) (lf 6241869851) (lf 3326223)) (node (lf 87421443301523) (lf 531458844581478422) (lf 1876069) (lf 3187075)) (node (lf 14966841503) (lf 140200551833775) (lf 15906726117) (lf 11543314476)) (node (lf 30239321546787) (lf 15906611405) (lf 17114783975) (lf 15436775526))) (node (node (lf 1433759) (lf 26941189365801) (lf 123709890977949) (lf 3227943)) (node (lf 18143619751945) (lf 105565532782744) (lf 1892455) (lf 15436144742)) (node (lf 106113677910169) (lf 1614019) (lf 17114718439) (lf 125356540198966)) (node (lf 6715398561535624495238) (lf 123709085556881) (lf 16846250171) (lf 6715398561535624495238))))) (node (node (node (node (lf 141839281831940) (lf 26940786647049) (lf 6107586579) (lf 999516)) (node (lf 2214731785) (lf 35737416605713) (lf 121510330736797) (lf 3244337)) (node (lf 101715094462613) (lf 12550824107) (lf 131407277777095) (lf 100065759117336)) (node (lf 123705863938201) (lf 55530505183301) (lf 140203773452463) (lf 12482838586))) (node (node (lf 2483200005) (lf 8560118009301034123400) (lf 9003002018649834406036) (lf 9445881521099734106302)) (node (lf 1812111379) (lf 12953460881) (lf 53332690051153) (lf 3260747)) (node (lf 120407194820755) (lf 69823350956087) (lf 7047258153) (lf 12886179904)) (node (lf 12013854883) (lf 3837319128084159971336) (lf 1007667) (lf 139650862661696))) (node (node (lf 22541666164741) (lf 59926672416811) (lf 53332287234073) (lf 3326211)) (node (lf 117108257235091) (lf 3422855189) (lf 1859683) (lf 3342687)) (node (lf 6375596055) (lf 140200686117051) (lf 16846282987) (lf 11274936360)) (node (lf 95119098552483) (lf 7315529805) (lf 1859763) (lf 1736911))) (node (node (lf 95118293082253) (lf 7449600047) (lf 14967070931) (lf 3227927)) (node (lf 12282175639) (lf 7010591510958326464662) (lf 486445941139456036) (lf 11543830572)) (node (lf 53330676293663) (lf 1581121) (lf 15906480301) (lf 125355869110316)) (node (lf 56628540137507) (lf 909391) (lf 2023607) (lf 126459138850916)))) (node (node (node (lf 1597573) (lf 468400752277372936) (lf 14295916691) (lf 69826438225983)) (node (lf 5436088337) (lf 97318524526761) (lf 12913153249393756454942) (lf 3211583)) (node (lf 7969714099905612644488) (lf 12550774941) (lf 8781695141208057757862) (lf 10201137176)) (node (lf 106113677861009) (lf 125908377247941) (lf 1153052362330144976) (lf 123157785346106))) (node (node (lf 10000343173) (lf 10994736874783114616866) (lf 14967054535) (lf 9408965512754617893054)) (node (lf 5570224147) (lf 483379) (lf 436900846807679008) (lf 3244369)) (node (lf 981886983952621714) (lf 34638576148511) (lf 128108608659625) (lf 1695900)) (node (lf 2751766563) (lf 1695949) (lf 2056437) (lf 15033983072))) (node (node (lf 40133852274697) (lf 486415151055323172) (lf 14564368537) (lf 3178765)) (node (lf 117108257235077) (lf 294932) (lf 13060772241828668530722) (lf 3244397)) (node (lf 10805829783) (lf 140200686117039) (lf 1941613) (lf 125355600674856)) (node (lf 125905424130181) (lf 6241755149) (lf 2023543) (lf 15302516836))) (node (node (lf 1216014783430770704) (lf 11745452199) (lf 16846119067) (lf 3326235)) (node (lf 6715326495144419672198) (lf 9076653869361651826838) (lf 130307497435301) (lf 1597575)) (node (lf 53330676293649) (lf 4362469408) (lf 69826438324327) (lf 105565330604086)) (node (lf 100616656707747) (lf 1958095) (lf 1007707) (lf 100616656707747)))) (node (node (node (lf 1597587) (lf 128104447402149) (lf 119311307530389) (lf 572024230268092478)) (node (lf 10805715081) (lf 12953460911) (lf 123710025195679) (lf 3227973)) (node (lf 7969822190145161560200) (lf 12886311068) (lf 1908841) (lf 123155503644696)) (node (lf 1335331) (lf 1630279) (lf 1153052362061512880) (lf 13087801408))) (node (node (lf 11074183301) (lf 129205167055019) (lf 1108007568621060294) (lf 17248821441)) (node (lf 12013723795) (lf 3691405331) (lf 123710025179345) (lf 3178845)) (node (lf 2214846491) (lf 69823216672815) (lf 1925227) (lf 15436316774)) (node (lf 24741763391493) (lf 1794255) (lf 2056439) (lf 647240))) (node (node (lf 9740205143287027277828) (lf 3288719403) (lf 1794139) (lf 3244303)) (node (lf 30238247673875) (lf 531458844581576742) (lf 15772475619) (lf 3309935)) (node (lf 12819095707) (lf 140200551866551) (lf 7315693613) (lf 102266124582956)) (node (lf 1026915284114751620) (lf 15906513101) (lf 8523800679) (lf 17047347326))) (node (node (lf 1695889) (lf 16040583343) (lf 6510321741) (lf 3178789)) (node (lf 48929945346069) (lf 101717107875993) (lf 9003056068993060733092) (lf 1736839)) (node (lf 88521357631641) (lf 17248559289) (lf 16040943847) (lf 13893025846)) (node (lf 127005875314855) (lf 12396576851988690042896) (lf 17114816747) (lf 127005875314855)))) (node (node (node (lf 872488965) (lf 6789194545579406164104) (lf 119311307415701) (lf 141304358756543)) (node (lf 14027071633) (lf 11879686289) (lf 17114587355) (lf 3342663)) (node (lf 102815008792731) (lf 35738356244511) (lf 7047274569) (lf 11275567144)) (node (lf 2886000675) (lf 48933166964805) (lf 974931) (lf 14228652096))) (node (node (lf 1237127) (lf 1053944579064430763) (lf 1108007568620961942) (lf 3227907)) (node (lf 1677893651) (lf 12282388627) (lf 9445746397716005191840) (lf 3211615)) (node (lf 2080595991) (lf 96114251522628260181950494) (lf 7315742763) (lf 102265856147496)) (node (lf 3020201989) (lf 1925339) (lf 2056419) (lf 15301640264))) (node (node (lf 92919001391241) (lf 4228243499) (lf 6376087579) (lf 3178773)) (node (lf 100615582834835) (lf 105015642841255) (lf 59930162520101) (lf 3219847)) (node (lf 8191210140627843104918) (lf 140200551833759) (lf 15906726061) (lf 11543371820)) (node (lf 56627600613411) (lf 1695823) (lf 2089207) (lf 17047388286))) (node (node (lf 1695919) (lf 35737416622125) (lf 121510733455517) (lf 3326247)) (node (lf 396334361072549908) (lf 1531963) (lf 4353927054535982596166) (lf 17046757502)) (node (lf 123705863954585) (lf 1630403) (lf 16040911023) (lf 126456051843126)) (node (lf 8486285992611741450374) (lf 14027432081) (lf 16846119099) (lf 8486285992611741450374))))) (node (node (node (node (lf 1106053) (lf 216195324652584968) (lf 185823505571858) (lf 8188166236)) (node (lf 3288473609) (lf 35737416572945) (lf 1008927827197264028) (lf 3260721)) (node (lf 88520954929289) (lf 9224227823600260169882) (lf 131407143297191) (lf 102264782405656)) (node (lf 106113677893777) (lf 55530236715013) (lf 9372022478413690945710) (lf 12482895930))) (node (node (lf 4630683653) (lf 8560118009301034107016) (lf 9002984002601856041108) (lf 9445881521099733975230)) (node (lf 3422724115) (lf 7084346957107568115856) (lf 53332690051105) (lf 3293515)) (node (lf 120409073868947) (lf 69823350956079) (lf 57731139051561) (lf 1597596)) (node (lf 8338730055520019054755) (lf 3837319128084159954952) (lf 811059) (lf 1597512))) (node (node (lf 40133852209157) (lf 59926403964965) (lf 6510288921) (lf 3350935)) (node (lf 117108525670547) (lf 409636) (lf 6913040483) (lf 3228003)) (node (lf 6375858207) (lf 106115691372719) (lf 16040943787) (lf 13892911144)) (node (lf 125905424130211) (lf 6241755205) (lf 1728691) (lf 15033172047))) (node (node (lf 918820095555379332) (lf 11879702699) (lf 16846151899) (lf 3277079)) (node (lf 100615985488019) (lf 9076653869361651925158) (lf 468429893160960036) (lf 12214919222)) (node (lf 35736342700049) (lf 35738356162593) (lf 130307497500845) (lf 126455380754476)) (node (lf 56628540203047) (lf 1712335) (lf 2056315) (lf 139653278580836)))) (node (node (node (lf 1204359) (lf 468400752277356552) (lf 1794259) (lf 572024230805094494)) (node (lf 5436219409) (lf 11879702701) (lf 12913288357382577569822) (lf 3277119)) (node (lf 7969822190145161576596) (lf 12953428125) (lf 9076843046387410583718) (lf 10201194520)) (node (lf 123705863905425) (lf 125908377182341) (lf 1153052362330144944) (lf 125356808634426))) (node (node (lf 11074084997) (lf 102815948431523) (lf 14967054487) (lf 17249067233)) (node (lf 10134659219) (lf 417827) (lf 436899747296051232) (lf 3227987)) (node (lf 14832345237) (lf 69823216705591) (lf 15638257833) (lf 1736860)) (node (lf 3020202019) (lf 1679555) (lf 2007267) (lf 15302418532))) (node (node (lf 40134926016521) (lf 486415151055323148) (lf 15101272217) (lf 3195149)) (node (lf 117108525670533) (lf 1499191) (lf 15504023779) (lf 3211631)) (node (lf 12819112095) (lf 140200686117023) (lf 7315742821) (lf 126455112319016)) (node (lf 125905692565637) (lf 7315496973) (lf 1040503) (lf 15435874383))) (node (node (lf 1187975) (lf 16040452267) (lf 9224371956933029675162) (lf 3178785)) (node (lf 1253401) (lf 9076653868811560468630) (lf 9003074085041039229124) (lf 1105992)) (node (lf 10625612834976808763408) (lf 12953575601) (lf 69826438291503) (lf 13087719478)) (node (lf 127004935774371) (lf 1712209) (lf 1007675) (lf 127004935774371)))) (node (node (node (lf 1597603) (lf 97318121824393) (lf 121510330785941) (lf 572022031244836926)) (node (lf 11879456905) (lf 97318390276241) (lf 17114603743) (lf 3342661)) (node (lf 1269787) (lf 1564735) (lf 7047274597) (lf 125354526933016)) (node (lf 2617548835) (lf 179225630408775) (lf 1153051262549885104) (lf 12885491776))) (node (node (lf 13221666949) (lf 129205167022243) (lf 999917878626533526) (lf 141304291655872)) (node (lf 12013756563) (lf 3959840803) (lf 141302345490641) (lf 3244381)) (node (lf 2214846487) (lf 69823216672799) (lf 7449976939) (lf 17046929534)) (node (lf 55528357437477) (lf 1925327) (lf 2023651) (lf 1695816))) (node (node (lf 84122371432581) (lf 3288719399) (lf 6376104027) (lf 3260687)) (node (lf 30238650343447) (lf 531458844581576726) (lf 15504007331) (lf 3342703)) (node (lf 14966579355) (lf 140200551866543) (lf 7315497005) (lf 105564659515436)) (node (lf 1026915284316102788) (lf 15906480325) (lf 8523800631) (lf 15034122336))) (node (node (lf 1302663) (lf 8781505959783715651750) (lf 1567305453124927564) (lf 3227941)) (node (lf 18143619768329) (lf 106115288604825) (lf 9003074083391570215076) (lf 15033491552)) (node (lf 106113677910173) (lf 17248559281) (lf 17114718443) (lf 14228570166)) (node (lf 127005875298467) (lf 12396644407632502292496) (lf 17114816731) (lf 127005875298467)))) (node (node (node (lf 1409359877) (lf 8560118009301034123428) (lf 134704738771093) (lf 140204578693311)) (node (lf 14027202705) (lf 106114751733905) (lf 17114587295) (lf 3162443)) (node (lf 102814874558611) (lf 69823350956091) (lf 7047274537) (lf 11544002604)) (node (lf 11208532131) (lf 40136939708425) (lf 974899) (lf 123158187999296))) (node (node (lf 1368199) (lf 1053944579064422562) (lf 1108007568218308758) (lf 3252619)) (node (lf 1677893637) (lf 12550824099) (lf 9445746397716005126304) (lf 3244383)) (node (lf 4228112411) (lf 106115691405495) (lf 7449960547) (lf 105564391079976)) (node (lf 6778363941) (lf 1053962173398220994) (lf 2056403) (lf 15435874376))) (node (node (lf 684626317392527492) (lf 7449468971) (lf 14967087323) (lf 3227925)) (node (lf 10268893331) (lf 100617327796375) (lf 59930430971941) (lf 10201653272)) (node (lf 1318945) (lf 7084410014100092207262) (lf 130307900350637) (lf 13892943916)) (node (lf 30239724216359) (lf 663631) (lf 17114783927) (lf 125359358771296))) (node (node (lf 927837191354318982) (lf 35737416622121) (lf 123709890928845) (lf 3162411)) (node (lf 396330512580509704) (lf 549473243359494186) (lf 4353927054535982596134) (lf 10470227992)) (node (lf 123708011454623) (lf 1728707) (lf 17114718383) (lf 139650191573046)) (node (lf 8486322024707295297670) (lf 15101206673) (lf 8255283293) (lf 8486322024707295297670))))) (node (node (node (node (lf 1204357) (lf 468400752277372964) (lf 1745107) (lf 884828)) (node (lf 5435957257) (lf 11215841098488869093392) (lf 1826911) (lf 3309873)) (node (lf 119307817394327) (lf 12953542829) (lf 9076870068535266394310) (lf 105563317338136)) (node (lf 123705863938193) (lf 1459208065542299652) (lf 16040960209) (lf 13893058618))) (node (node (lf 4630814725) (lf 1400875) (lf 9003002017000365523092) (lf 9445881521099197104318)) (node (lf 5570207763) (lf 1466419) (lf 436900847076180048) (lf 3342667)) (node (lf 981871590655615122) (lf 69823350956063) (lf 7047028777) (lf 1278024)) (node (lf 1351717) (lf 876635) (lf 549504032302579762) (lf 1597519))) (node (node (lf 40134925950981) (lf 59926672416805) (lf 5973286937) (lf 3211529)) (node (lf 86321931657349) (lf 409620) (lf 7181492323) (lf 3309923)) (node (lf 3468267126628559306774) (lf 106115691372703) (lf 16846250155) (lf 14228455464)) (node (lf 125905692565667) (lf 7315497029) (lf 9224480056518695862450) (lf 15034081376))) (node (node (lf 253969) (lf 11879702695) (lf 14967070875) (lf 3195163)) (node (lf 12282159251) (lf 9076653869361651925142) (lf 486445941139210276) (lf 12483354682)) (node (lf 53328528744465) (lf 4362584112) (lf 1067481769849749676) (lf 139649520484396)) (node (lf 10846928735012546469922) (lf 1695943) (lf 1040507) (lf 139653412798566)))) (node (node (node (lf 1335431) (lf 97318121824421) (lf 1728659) (lf 572024230805094462)) (node (lf 9731940489) (lf 106114751783081) (lf 15101321435) (lf 3350935)) (node (lf 7969822186296669536392) (lf 12886425772) (lf 9076870068535266164902) (lf 13892780056)) (node (lf 123708011454617) (lf 954875284410613892) (lf 1071986469257216176) (lf 126456320278586))) (node (node (lf 13221568645) (lf 129204227498147) (lf 14564253847) (lf 17249067201)) (node (lf 10403094675) (lf 417811) (lf 123710025212113) (lf 3277139)) (node (lf 8117288054694580748428) (lf 69823216705583) (lf 15638241449) (lf 15033663584)) (node (lf 6778298403) (lf 1794253) (lf 2007251) (lf 15436636262))) (node (node (lf 40134926082057) (lf 11611234469) (lf 123709622493337) (lf 3162383)) (node (lf 702645114753925252) (lf 34638307581975) (lf 15772459235) (lf 3244399)) (node (lf 14966595743) (lf 105015911309487) (lf 7315742765) (lf 139649252048936)) (node (lf 774711505958748292) (lf 14027432133) (lf 974951) (lf 15436734566))) (node (node (lf 1302673) (lf 12819226791) (lf 1810525) (lf 3244321)) (node (lf 18143619768341) (lf 106115288719529) (lf 9003074085041039229092) (lf 1105999)) (node (lf 10625756950164884619280) (lf 17248559295) (lf 13503516619794991923246) (lf 12214403126)) (node (lf 100617059377319) (lf 53331750395977) (lf 8523833403) (lf 100617059377319)))) (node (node (node (lf 873787397950718084) (lf 101716168335497) (lf 117112149942421) (lf 141304358985967)) (node (lf 14026940553) (lf 11879686313) (lf 15101321375) (lf 3211591)) (node (lf 1270064574955216914) (lf 35738356244535) (lf 57731273498697) (lf 126454038577176)) (node (lf 2885984291) (lf 179227241070663) (lf 1007735) (lf 12885549120))) (node (node (lf 13221798021) (lf 837765199746654370) (lf 1108007568621060246) (lf 3162371)) (node (lf 7748434236364146507923) (lf 12550856883) (lf 9445746397716005191888) (lf 3277149)) (node (lf 4228128799) (lf 96111964126363120197550110) (lf 7315742819) (lf 94569274638376)) (node (lf 2751766533) (lf 1794243) (lf 2023635) (lf 1736776))) (node (node (lf 92918464454789) (lf 4228259887) (lf 6241869907) (lf 3293455)) (node (lf 1252030385236402194) (lf 531454995955236886) (lf 15772442787) (lf 3252619)) (node (lf 12819095703) (lf 140200551866527) (lf 13429720636300764741676) (lf 13087637548)) (node (lf 1368103) (lf 13758931085) (lf 7986798647) (lf 15302557796))) (node (node (lf 1433735) (lf 1450033) (lf 123709890978005) (lf 3211559)) (node (lf 48930482233367) (lf 105565532897432) (lf 9003074085041038983332) (lf 15301927012)) (node (lf 123705863954589) (lf 9445602264933327044768) (lf 16040943791) (lf 123157516910646)) (node (lf 127005875364007) (lf 15101206733) (lf 17114816699) (lf 127005875364007)))) (node (node (node (lf 2483101701) (lf 8560081976655523119240) (lf 9003002018649834406084) (lf 140203773386943)) (node (lf 1204243) (lf 12953460905) (lf 9371954918371161129118) (lf 3195211)) (node (lf 120407060603027) (lf 35738356211759) (lf 57731273269289) (lf 12215091254)) (node (lf 11476967587) (lf 3837319128084159971396) (lf 1007715) (lf 125357211287616))) (node (node (lf 1630343) (lf 1417261) (lf 1777753) (lf 3285391)) (node (lf 1243006692703223812) (lf 12550824083) (lf 9445746397715736690848) (lf 3277151)) (node (lf 6375596059) (lf 106115691405487) (lf 8255299691) (lf 13087604776)) (node (lf 6778298373) (lf 1679437) (lf 2056371) (lf 17046683720))) (node (node (lf 756683911430455428) (lf 4228243495) (lf 14832853203) (lf 3326229)) (node (lf 100615985504407) (lf 105015642742935) (lf 59930162274341) (lf 1278087)) (node (lf 35736342749209) (lf 9371810785588751483038) (lf 15906676941) (lf 14228488236)) (node (lf 56628003282983) (lf 647239) (lf 2023655) (lf 126458870415456))) (node (node (lf 1187857) (lf 35737416605737) (lf 123709890928797) (lf 3309867)) (node (lf 396334361072549896) (lf 549473243359494170) (lf 4353900032388126785574) (lf 92369177608216)) (node (lf 88521223381137) (lf 1859779) (lf 140203773485287) (lf 105565599039546)) (node (lf 1384489) (lf 1008921229322190992) (lf 8188166236) (lf 1384489))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x78427e85a505a5 0xee61dc80168fd3 0x88a3f5c19f0472 0x1f23f6c52d03e6) (w 0x1a020bbc18702ee 0x1ac143864f0db2 0x1fc62f686008fdf 0x190e00186450c85)) (q (w 0x1fce1fe82a10b25 0x1a823fac54b0c01 0xc1d4863b0dae 0x1fe615482c68fef) (w 0x18ea3fdc2ab0589 0x18f6001863b8c7a 0x1ac31c86db0ca1 0x25c2ca47fd8006))) (q (q (w 0x1ffe29782a1044a 0x171a400c1b509c5 0xff425e44118822 0x20160b483689007) (w 0xb12403c2ab058d 0x158427748098372 0x1fa62eb87e89017 0x874406c1a70589)) (q (w 0x20460f082d2901f 0x204e0be819100f9 0xb1240ac1a103f9 0x6c41624817837a) (w 0x1ac32286589033 0x87a32cc69b0c8b 0x11bc303481b812e 0x14bc3dd481d8a96)))) (q (q (q (w 0x13f42d282d6903f 0x14743de48218bae 0x30c20584229047 0x209e2038432904b) (w 0x3aa414c1e109f9 0x1422415c1510162 0x10e2416c4cd0a56 0xc8c1b3482f880e)) (q (w 0x20ce23f84229063 0xea432886db0d3d 0xcb4308483580d6 0x20e60aa8126906f) (w 0x163240fc81f0e81 0x1b9c00b483b853e 0x102c05b47818f02 0x1bcc3e1807c907b))) (q (q (w 0x1ea63d48016907f 0x210614b829f0ea9 0x10da333c6db0ccd 0x102421148438bb6) (w 0x88c0ce81d2908b 0xa3c03e41d3844a 0xa3c0f78222908f 0x212e1a282e29093)) (q (w 0x9a40a6c14d00f9 0x213e2dc82ea909b 0x212e0f7884b068a 0xb221a0c34100f9) (w 0x177431148518552 0x145427248538692 0xae41744855898a 0x17b4301485783d6))))) (q (q (q (q (w 0x179c2a9860090b3 0x21762fb830490b7 0x89242fc4cd09d9 0x1f2430c2970392) (w 0xcf4173486383de 0x88c0ce822490cb 0xd2c1a6807c90cf 0x21ae2e0842290d3)) (q (w 0xd02436c35305cd 0xcb43d1433f867e 0x12542ed86248683 0x21c600e82ca90df) (w 0x21ce1aa835700f9 0x20f243ac69f0751 0x3142134877823a 0x21ee237842690f3))) (q (q (w 0xb5243ec5a30c05 0x1e7243fc5d5065a 0x1842440c1810306 0xbf2441c59d0b46) (w 0x165c30948858bde 0x23c02e46138c2a 0x87410f82f30052 0xe84043839e8053)) (q (w 0x554233849e810f 0x18562f38600811f 0x138a443c6db0c71 0xa4c03e4889898a) (w 0x7cc284488b8546 0x32c212488d8af2 0x22460f9850c911f 0x224e2ac84cf09d9)))) (q (q (q (w 0xda244ac29100f9 0x63c260489782ba 0x103421948998c66 0x134c283489b891e) (w 0x38421b489d8ae6 0x72c1c684f2913f 0xe2c20f48a18b92 0x18dc36c865a9147)) (q (w 0x1a3232dc003017e 0xcec346c6550da2 0xbd41bb433b80d6 0x752452c18b053a) (w 0x8220e8c1d10012 0x49a0eac1e10a3e 0x171c182840902a2 0x22a62cf8600914f))) (q (q (w 0x175c40848ab89c6 0x22b607182e89023 0x13cc1ea802f071d 0x22840e5822109de) (w 0x22c61558818915f 0x22ce027844701f9 0x8f245ac1510255 0xb4a45bc26b0342)) (q (w 0x1a8a0eec1dd0652 0x1adc194c3a90c7e 0x1a8e1c584f48c7f 0x86a35bc1eb05c9) (w 0x69c3fd48b9820a 0x22f629584ee9177 0x22fe07182f305cd 0x402460c5cf0fcd)))))) (q (q (q (q (q (w 0x38c17348c3809e 0x22d605888b4918b 0xea2463c0e30871 0x17443be46a18d42) (w 0x232e07382e89193 0x233615883171021 0x832467c52909dd 0x7cc17248d184fe)) (q (w 0x13041e7841e91a7 0x235e0dc87fa91ab 0x23562de85ab11a9 0xdaa46cc1bd0ff5) (w 0x2e416348db84fe 0x13ea46fc42711bb 0x194403548e1898a 0x238e40387908ca3))) (q (q (w 0x1ff2472c1b90fc9 0xb12473c0d501a6 0x13243fb48e98552 0x16bc21448eb898e) (w 0xc5417644218842 0xb9c137814c8853 0xfc41d1414d85d2 0xb9c10b82ec91db)) (q (w 0x23c615482d691df 0xea2479c1d705d9 0x101c21346a78d4e 0x10ec206849e91eb) (w 0xbbc42548f78872 0x17642bc85069097 0x192636b864891f3 0xa349c6d70d25)))) (q (q (q (w 0x184247dc6d90c6e 0x16b444848fd8bce 0x21f416348918b52 0x7c42bd850891ff) (w 0x692480c5a90b5a 0x151411c4903845a 0x133426785848a8b 0x3442438436920b)) (q (w 0x17742778778920f 0x1f2484c5b50b52 0xa7c1bb46e78dce 0x23e2486c2ef1217) (w 0x179c301490f899a 0x244e2ce82c69223 0x206248ac8b10f15 0x160c284491790fa))) (q (q (w 0x16b4278491983e2 0xf942c944f189ee 0x16cc31344f787d6 0xd6c03e46278c52) (w 0xa74423462986b2 0x246e4588704908f 0x1d0248ec1b111d1 0x149c38548239046)) (q (w 0x146c3a6491f8dfe 0x1c7a411c8230a4e 0x1882490c7690612 0xc243b449238b7a) (w 0x249639c871f1162 0x249e0de81b10e95 0x1f3c31383151021 0xfac1f487730e8a))))) (q (q (q (q (w 0xaa415589209253 0x1f2495c2c51243 0xbaa1a2c347068a 0x2302496c31501a2) (w 0x117421948c18b9a 0x15a4307445f88be 0x2e4165492f862a 0x24ce18487349263)) (q (w 0xb9c17280df10c5 0x24d6237891090c7 0x155a49bc0dd086d 0x8bc2a449398d96) (w 0x24f60d388e89277 0x164249fc2a91011 0xaa416949418ac6 0x251615488109287))) (q (q (w 0x23224a3c1b90ec5 0x1b4432a48c98b9a 0x1a36346806a8cab 0x10ea4a4c0410215) (w 0x188a21ac4350b6e 0x724278443b8afe 0x1b64336494b8ac2 0x1ac0b6866d8c9e)) (q (w 0x19b6336806a82db 0x253631785790b19 0x42a4a7c56109e1 0xd0c31348b5916a) (w 0x254e0d185c692a3 0x16424aac3090ea9 0x1c521e8c3d107b2 0x188a1ecc6ff0372)))) (q (q (q (w 0x11bc42c49578aea 0x1b9e3c386e692b3 0xbb24adc0e30869 0xec01e86fb0bba) (w 0x118422e862492bb 0x257e2df862488c3 0x25862f180e905cd 0x19c634286d10ce1)) (q (w 0x15bc34f86db0d99 0x121c30846858752 0xc31d86688d3f 0x8bc0d2463b822e) (w 0x258e08b83008da3 0x259614d828d00f9 0x259e18588070efd 0x1a7436c86c90aad))) (q (q (w 0x1b64339469d8752 0x18de00181c10c6e 0x14224b4c0e705cd 0x13440d2496b8b76) (w 0x26604c884c92db 0x822426c56909f9 0x18e4001496f83c2 0x16d42d484f48c73)) (q (w 0xcde346833692e3 0xabc15681b70c79 0x17742fb862a8d1b 0xc443866092e7) (w 0x195632a806a910f 0x18c44bac4950975 0x25e626284fc92ef 0x25ee1a4862f06ed))))))) (q (q (q (q (q (q (w 0x23a415c03b1055 0x9b42a2408f87d2 0xe661bd83988a8b 0xe422c2c3eb0b09) (w 0xfa424f439186f2 0x7f601e81fc893f 0x7ea0fcc03d03f1 0x9ac40a41fb807a)) (q (w 0x3ae01d80ea902b 0x1721ffc3e507fd 0xe402f405d8072 0xe3e1bc838e80bf) (w 0x24124b9c35312e5 0x14b4480490587d6 0xfd61ee83f49203 0x1232245c3e10915))) (q (q (w 0xf8c2b7448d87c2 0xfce1ee83f28adf 0x21222b8c3e30ae1 0x14bc430484985de) (w 0x21fe158887e90c3 0x2462444c5151111 0x11f446a49198bb2 0x1a161f1868491ab)) (q (w 0x218a457c00b115d 0x1904001486385e6 0x1906329806a8007 0x1aa327c64f00d5) (w 0x1a941d4406b8cae 0x194e35784048753 0x101232bc6b10809 0x1b1426544058d5a)))) (q (q (q (w 0x132e36384ca8d4b 0x193a33ec6d90cf9 0x1b6c326464f8db2 0x18e636d86388c9b) (w 0x1a62356c6db10e9 0x1b5c32e46998dae 0x198e36b86628cbb 0x19e233ac6d70ce9)) (q (w 0x1b5c20246798dae 0x1a9636b86a4880b 0x1aa001c6c10005 0x1b041d4406b8d82) (w 0x197e347865e8753 0x19ea335c68f0cd5 0x1a3c344467b8d1e 0xdfe1bf80168d13))) (q (q (w 0x5a1bcc379002d 0xdf400b43ad875a 0xdee1bd801686fb 0x5a1dbc3b7002d) (w 0x1e9400b468f8f4e 0x1ac63ab80168d5f 0x5a360c73f002d 0x1eb400b46c58f62)) (q (w 0x1b5e39280168d8f 0x5a36cc7af002d 0x1db400b46db8f26 0x1c2638480168e4b) (w 0xef200bc7ab002d 0x2c1de40138026 0x5600a83bc8017 0xe521dec6eb0779))))) (q (q (q (q (w 0xf7c1cb439587be 0xe661f38398872f 0xdea375c03d1029 0x1bbc347437b807e) (w 0xef637883bc8d1f 0x1ac2357c6ed0d5d 0x1b8436046b18dc6 0x1b1637d86c48d83)) (q (w 0x1b5a363c6f70d8d 0x1be436c46d78dbe 0x1b7e37987a88db3 0x1c9236dc6e90db5) (w 0x1b7438446e38dca 0x5e37a80168dbb 0x19cc35085510381 0x109a339c8fb0c7a))) (q (q (w 0x171415e86f186f2 0x4c36f46f38b62 0x1c2609283b68deb 0x142e28585b50a1d) (w 0x1cc2287c2a905a9 0x44a392c71b0372 0xafc41e473f8896 0x1db62e484f48eaf)) (q (w 0x1e4e15682af0c79 0x1e9615f82bd076d 0x1e9e15b835310b9 0x1ea62e484cf0b8d) (w 0x10d421b85df0731 0x1114220870a8f57 0x1c4c22387b88f5b 0x111c3df47ad8f5a)))) (q (q (q (w 0x1c0a3d8c7190f5f 0x11b240ac76f088e 0x111436e485d8bf6 0x11143f04875802e) (w 0x11043e3497d8e32 0x16b4435497f8f6a 0x260634787fc90d7 0x260e2bf84d30a91)) (q (w 0x122c04486450d85 0xd9c301813908aa 0x1b0e2f388fd06d2 0x85e08582170219) (w 0x26161fe862d0b29 0x261e1fe862d0981 0x108a4c4c7c50ff9 0xb4a4c5c5ab0b7a))) (q (q (w 0xf541c7498d8baa 0xe5a4c7c4f309de 0x8221cbc3df0cb2 0x18920d4c1d90352) (w 0x1afc2454659890e 0x1bd600a86f48917 0x264600a80130dad 0x264e00a80130f01)) (q (w 0x1ac24cac27f06cd 0x8aa4cbc013002a 0x1504001c0030cfe 0x2666068887e8cff) (w 0x54009800b0db5 0x265e00589969337 0x13fa4c9c00b1325 0x78428c899d898a)))))) (q (q (q (q (q (w 0x127c219499f8bae 0x4c37149a181d2 0x268e3b980150016 0x269605c80d101f9) (w 0x138e262851909c5 0x269e19283270c81 0x251a4d0c9a10871 0x2c4c849478362)) (q (w 0x266e3cc899a9323 0x184237ac00b0de9 0xdc417649a98662 0xfcc255437185d2) (w 0x5400986c09357 0x15a428449ad8016 0x26b63a289ac935f 0x26a62f784891351))) (q (q (w 0x26c61f183e10c19 0x26ce09b81390c21 0xd9a443c88701ad 0xda24dac27d0632) (w 0x26e60af89b78636 0x35c3308667022d 0xf8425549bb8152 0xdfc2e349bd87ba)) (q (w 0x13c10449bf86fa 0x81c00f820a9383 0x23ce18a88f29387 0x1a824e2c14101f5) (w 0x5a41b549c78f26 0x272e1ec82c49393 0x13d237ac7c30de9 0x59432049cd89a2)))) (q (q (q (w 0x274620685c6939f 0x20d24e9c31d06d1 0x3c410449d58eb6 0x276602783a293af) (w 0x1eda31fc63f08e9 0x18b43f249db888e 0x5941b549dd8fba 0x22408049df850a)) (q (w 0x278e343828893c3 0x18e24f2c31d11f9 0x27a632889e78356 0x194405d80bd13cd) (w 0x26e44ef8807058a 0x14224f3c2ab136a 0x27ae2f084d503ea 0x27b613e832506cd))) (q (q (w 0x1882167c2cf0415 0x7724f7c5750be6 0x96434241dd8562 0x4ce09982fe93e3) (w 0xda24f9c45511f9 0x12a2099c31b0266 0x1e6a0a1c1350286 0x1cb24f3c7c113ce)) (q (w 0x279c458875f061a 0x18324f3c7890e22 0xc5431349f58ad2 0x148c29387ba93ef) (w 0x27ee2d784ec93f3 0x27f6458830d0ebd 0x264a4ffc8b10ebd 0x169a500c55f0ab2))))) (q (q (q (q (w 0xc34397453d8a7a 0x1a9a502c7611407 0xbfc29d81170cd6 0x9c40fc4a0785fa) (w 0x20062a988009413 0x282e19185d50c21 0x255a2c0c5810c45 0x17e431683530bba)) (q (w 0x283e24a8826941b 0xa6e14d83fb1281 0x250615c82bb06f1 0x163a508c2350349) (w 0x68c0fc4a1387da 0x108c01a8390942b 0x3242114a17883e 0x17142d88a1988fe))) (q (q (w 0x6dc4f44a1b889e 0x219615b886493d3 0x2876154832305a9 0xb2244ac2a11129) (w 0x1a5c1ca4a1f837e 0x58c1b44a218c72 0x49a512c3211447 0x108a093c3050612)) (q (w 0x121c3d54a278b8a 0x13342864a2981a2 0x71c0e683b89457 0x28be01984f2945b) (w 0x138a518c037071d 0xbc08744e38372 0x171a519c0cb084a 0x101c20f4a3589a6)))) (q (q (q (w 0x28e61c28792946f 0x192e327864b00c1 0x2582518ca3109d9 0x10e447b85c502b2) (w 0x7d41764961886a 0x1e0251dc2b90bc2 0xb9a51ec1c7039a 0x9432d495f92be)) (q (w 0x29062378602947f 0x88251eca3d0ea5 0x3fa521c02b0066 0xb1a496c369125a) (w 0x20d2346c2cb0d1a 0x24c2522c325064e 0x6e42734a47834e 0x52c0a7895e89cf))) (q (q (w 0x1e4c05d82c6829f 0x257e32886410c72 0xb14524c0bd0f25 0x11bc2114a4b8596) (w 0x167c2704a4d8172 0x29460b5836a949f 0x5ac41a4a53850a 0xdac512831f14ab)) (q (w 0x8041624a5786ce 0x11c43504a5985a6 0x180c30083c914b7 0x297e2f5860294bb) (w 0x297c52b4a6188e2 0xaa452c836694bf 0xb3e16780fe94b3 0x29361638a4d0c05)))))))) (q (q (q (q (q (q (q (w 0xa1a531c4731069 0x17a42f588350aaa 0x193c34086030c0e 0x17a42a7860094cb) (w 0x11cc353828714cf 0x193c3408a6508e2 0x1a0618f83210c8a 0x1632532c1950589)) (q (w 0x1e1c5004a69852e 0x18840ac86229403 0x295a535c5790bb2 0x297a536c47108e6) (w 0x180c30385e90aaa 0x188252fca6714da 0x1802536c4950c5a 0x14a44874a4f949e))) (q (q (w 0x29be0ba807c921f 0x29c62b984d30a11 0xa1a537c18514dd 0x6bc31e4a73837a) (w 0x29ce0dc8a7294eb 0x29de16285a509c9 0xb9253cc5a51011 0x29ee0f985e105e6)) (q (w 0x29f612c825509f9 0x29fe24a85db0865 0x12a404681450c81 0x23f2540c257095a) (w 0x5142554a838646 0x23ec3488386950b 0x2a262ba8852950f 0xb14545c5a30c01)))) (q (q (q (w 0x20ba546c1bd0aa6 0x2a3e07185e30896 0xd1403e80df05d5 0xbae17a829d051e) (w 0x2a462a981bd1155 0x2a4e2f4854d0c01 0x6e415780bb0591 0xef416089be952b)) (q (w 0x1ce254bc0130016 0x33a54cc7510362 0x2a5a54dc0130016 0x11340754a97802a) (w 0x12542ed843d0866 0x4c00a837d06f6 0x248c21e40eb877a 0xf9c1f483eb0bb6))) (q (q (w 0x17d42ed89d09247 0xb8e42782e293a3 0x1432395c72b1321 0x13340e581c506f6) (w 0x232e15d88ca909f 0x25610e80950441 0x7ea4c8c2b906f5 0xac0884a9d8012)) (q (w 0x17c088402b821a 0xae40fa82e8953f 0x12442fa86249543 0x2f402281009547) (w 0x65c12987fc808b 0x2a960b5836505fa 0x2a9e1f583e90c41 0x188a554c4c30b4d))))) (q (q (q (q (w 0x2ab61a58aab8afa 0x2abe01c803d0445 0x183a558c1cb0449 0x2ace2e983250ada) (w 0x33455ac5c1084d 0xae435b4ab79142 0x87401682228d6f 0xec01e82e89573)) (q (w 0x120c23d800a9577 0x22841c68ab7099e 0x1c7c1868750956f 0x17dc1a98622957b) (w 0xf4c04d83fe957f 0x1832560c58d0b26 0x56421e4ac38bce 0xba40ab82e4958b))) (q (q (w 0x2b261f883a4958f 0x12aa565ca9314b9 0x5ac2564acd87e2 0x39c21e4acf87e2) (w 0x145c4ce4ad1881e 0x13540f685088a2f 0xa7402b8224933b 0xd4056837e80af)) (q (w 0xb9214ec41f0846 0x2b4e15b81ef069e 0x88604a805d0441 0x2b56038805d1091) (w 0xa3c56a802d0439 0x28aa016c84903de 0x16a427748498a56 0x118c24f4a2b8b6a)))) (q (q (q (w 0x5440934ad582b2 0x16a450c4151860a 0x4c3624a198b6e 0x139256bc7d3002a) (w 0x521c2c385037e 0x1ff256cc47708fa 0x196a56dc04d008e 0x24c02f4add803a)) (q (w 0x16a42da898e95bf 0x2b8e0d081fa95c3 0x2b5e3e9800b15ad 0xdac18c816b0c81) (w 0xfc1cc4ae586ce 0x264e3c389928733 0x260a4cbc75d132d 0x178c56849838be6))) (q (q (w 0x232e2f188ca95a3 0x284250cc44f1431 0x13344674a11857a 0x231e2f188c6919f) (w 0x2ab2536c5db14d9 0xafc3794aad8c5e 0x53e1ad814e8de7 0x2ada016c2ef0059)) (q (w 0x14ac4274ab78b92 0x53655d814c909f 0xa724d0c5e31341 0x26f4540429d8b82) (w 0xf9c1f5850a9503 0xf401f850a95cf 0x17cc2fa899295d3 0x135c5084aeb8bee)))))) (q (q (q (q (q (w 0x53e2ee814e9423 0x42214ec5ad0539 0x27ea576c2f500b6 0x48442e49fb8b82) (w 0x156c2b9854895df 0x75c4d742318462 0x2bc62be858c935f 0xb5a50ec5d51439)) (q (w 0x2bce15485d703c2 0xaf426a81c31205 0x2bd644188109207 0x12ea336c66d02dd) (w 0xb9a57bc495089a 0x6ac31e4af985e2 0x29245654afb836e 0x20d2524c2cb058a))) (q (q (w 0x1854301855108e2 0x181a57ec5e71526 0x2c062a88aff88e6 0x29240dc85a30589) (w 0x2002581c7c10372 0x199406b48018a32 0x6e433946558caa 0x24de20789368ccb)) (q (w 0x11ec4d14b05892a 0x15642774b078906 0x255e2f989569613 0x1832585c06b0da5) (w 0x189a586c61104c6 0x15543504b0f8af2 0x14bc10f4b118c7a 0x2c562a586149627)))) (q (q (q (w 0xc0416282450c01 0x172447a42458556 0x164c1e9858c962f 0x2c662df8aac87a7) (w 0x40258dc3cf0841 0x2c1c2134b1d810a 0x263258fc40b018a 0x134476498d865a)) (q (w 0x2c862cb860091db 0x2c8e2ae85650029 0x1a8e0e385650d45 0x1842481c1ed1205) (w 0x287650e8907920e 0x7d451d810305c9 0x167416841038bc2 0x6e43f142d185b2))) (q (q (w 0x2b1c569807c85b3 0x2c9e30a87d2964b 0xb5a4c6c2b11319 0x2542594c2b301a6) (w 0x2c9a4a8c3e907d6 0xa7c27b4b2b8c5e 0xf2c3254b2d8a5e 0x20409b831f0366)) (q (w 0x92c12686070ee6 0x1f4c4b9836b06ce 0xfac300827f0bce 0x1f1a040c3db07d2) (w 0xfac313862d14be 0xd9a126c3db07d2 0x1f4c12683cb862a 0x2894531424d9062))))) (q (q (q (q (w 0x1f4c2f5862d0f8e 0x1854303860114ce 0x9dc13d82830b26 0xf6c1f283eb049a) (w 0x20604087450a5e 0x2a9a126c1bd1111 0x189c3e9464b8bba 0xfac1b38615062a)) (q (w 0x176c3e94a6387d2 0x2cb2597c54b0c2a 0x202595c54b1656 0x25cc1b387730482) (w 0x18ac1628993062a 0x1f4c2d185e50bda 0xeac1f586150c02 0x152c1d983b507d2))) (q (q (w 0x159c5958799165e 0x2063ae83b50756 0xc5418b8aeb0c55 0x2cb614188349657) (w 0x173c3e9890f0f9d 0x1d12597c3e70b9a 0x28416b40818102 0x2cce2f188269663)) (q (w 0x1f4a59ac3071325 0x17b42f3899312e6 0xed41f483ab07d6 0xc2c3954b378766) (w 0xeac30085ed1326 0x2042a583b3076a 0x1dcc15889288103 0x254431387870692)))) (q (q (q (w 0x18543e9890f0c5e 0x7fc1f383e907d6 0x2cdc52f87729673 0xf6c31687c70c02) (w 0xa9427b8b2704fe 0x15843ae8b390f32 0x7fc2a5807b00e6 0xd7431540738102)) (q (w 0x7e459b8600854b 0x1f3c47c8ae709aa 0x1ec58a87d309c6 0x1f2c0ff854b07ce) (w 0x1e1a039c08100e6 0x1dcc4a889290562 0x13de27187ce80f7 0x248c2dd82df0a21))) (q (q (w 0x1f3c3b986270c96 0x17342e785d10fa6 0xf9c1f483eb0b96 0x2a9c2f286008c97) (w 0x152c27b8b270bb2 0x2043e580730b12 0x248e13f8a6289ef 0x18043e98b3700f5)) (q (w 0x1d7449187990c2a 0x162427b85610a52 0x152c04081ff00e6 0x1d74458878680e7) (w 0xeac395830d0612 0x271a03dc3b3076a 0x2064533847108e6 0xb2a040c3db122e))))))) (q (q (q (q (q (q (w 0x1ec3cc44f78362 0x177c225882680f7 0x19ca2c4c3e707d2 0xb142d381af014e) (w 0x2b2c54986010f26 0x173c1ed8a91070a 0x24443c3c471098a 0x1e4c16349238bce)) (q (w 0x1d72494c3db1596 0x248c5488807166a 0x1e641d983b50756 0x18bc31987d30f8e) (w 0x1f2c3e787b50b22 0x1d14297852d053e 0xf941f5879900f6 0x1f2a03dc51300e6))) (q (q (w 0x1f3c41a890f0aa2 0xd9c408816b04fa 0x28941f383db06d2 0x25460b586449247) (w 0x164431382770795 0xf941f483eb0c5a 0x18b43e943cb80e6 0x20d2325c5cd0c96)) (q (w 0xf2422a89b30112 0x24441b4853504b2 0x20c4308860f0c2a 0xf2c3e985e70646) (w 0x24443e949c787b6 0x2843394a638796 0x250c2878923032a 0x18aa491c02307b6)))) (q (q (q (w 0x1dcc49183150bb6 0x17a459b87d3058a 0x244443e85e50bd6 0xfac47f86070c06) (w 0x248e53187c707d2 0x248c531c5970c05 0x2a9e0dc8a489247 0x14b42c487450e1e)) (q (w 0x173c59787cf0f96 0xb122c4c3db0b2e 0x29e41c28ae78f26 0x1f2c3da8acb0372) (w 0x144c3e383db0a52 0x5a4027892c964f 0x2a3c2f1870f05f2 0x13f40eb81e10ee6))) (q (q (w 0x136434e85370a6a 0xf6c3da897f0a62 0x16241b1851307ce 0x16263e781ff0f8e) (w 0x1622496c0250f25 0x18042398471164e 0x1ec3e389230f86 0xe143c389288b13)) (q (w 0x1f2c3e787b5098a 0x16243a2852f0a5a 0x1ec28987c71246 0x1e1e18589928b13) (w 0xeac39585890bda 0xece11f83b3076a 0xed647e831d0f0d 0xf9c1f484491665))))) (q (q (q (q (w 0x40400f82ca8b13 0x16243e147cf817a 0x248e54787c28b13 0x271c2c4c5890ee5) (w 0xece03d83b30c96 0xd9c106832715b5 0x206413f82ad055e 0x1d143da89ed0362)) (q (w 0x2a343e987cb0a5e 0xf2e28983db0796 0x9fc04080470419 0x14bc3a287b50362) (w 0x1f1c2898a8d0f96 0x1ec1d9875d0796 0x2061418a5080f7 0xba21d9c5e31189))) (q (q (w 0xf9c49143cb81b6 0xeac1f58b2a87cf 0x69c51543ab87d2 0xeac49f88e90f96) (w 0x1e6431a874506ce 0x1dcc13b8299052e 0xfac2c7858b07ce 0xeae03d807307ca)) (q (w 0x1f1c13b83db14bd 0xdd43cc43db8eba 0x1dcc1d583db06eb 0x1ec2c5858f07ce) (w 0xeae1f583e500e6 0xdac237815d0971 0x9dc1f283e91222 0x1f0a1edc7d30f32)))) (q (q (q (w 0x18cc31683db089e 0x1ec2c5858f0756 0xeae1f583e500e6 0x1e6413b88310b11) (w 0x162c31687d30c66 0xf941f5807b0b1e 0x9dc4e443db80e6 0xf6c3e3870f06ea)) (q (w 0x1cc03d858b0b1e 0x1ce1d583eb07ca 0x1ff203dc1a103f1 0x2f432141a1832a) (w 0x1a641ca43758176 0x178c15b88be8757 0xf9618b836687b7 0x12aa1f3c2b705d1))) (q (q (w 0x3fa1f4c4a90782 0x103457743eb910e 0x192e05d86428b13 0x8c626985f90461) (w 0x88a232c4650b8d 0x882387c097013a 0x1d16266884f115e 0xd620f80350845)) (q (w 0x19ca3a2c52b0e89 0xe04210475d835e 0x5de03981768ee7 0xcfa03ec07300f9) (w 0x1cc409433f80e6 0x1ed6039888a8f33 0x5323e1c07311ed 0x1cc4b2414d80e6)))))) (q (q (q (q (q (w 0x1f2e03988628f8f 0x21ca3e9c07310d1 0x1cc31447fd80e6 0x26603980988c53) (w 0x521a2c0730689 0x1cc009401580e6 0x2e039800a8027 0x29ba409c0731129)) (q (w 0x1cc4b0486380e6 0x21ce0398ab690d3 0x3aa445c073152d 0x1cc54d40eb80e6) (w 0xbae03982ea912b 0x2c8a45fc07315b1 0x1cc42348c580e6 0x1ce0398b24908f))) (q (q (w 0x202e0e484cd1015 0x724277854b1641 0x152c27748f78b76 0x12b422a848c9247) (w 0x258615f80169253 0x259649389470e6d 0x25fe2cb859d1499 0x23424e3c5790a11)) (q (w 0x6740fc4a518362 0x29be08f846c94bf 0x257a491c1a71245 0xc541b44a9784ae) (w 0x2ade0a080fe9537 0x2b663a38b030fad 0x2b6e01d803d05c5 0x1f2581c3990865)))) (q (q (q (w 0x188c24e8b238afa 0x10e2592c6290c4a 0x257a593c03b007e 0x9f4595c1ab0282) (w 0xdac16289df06d2 0x1efc02780ff008a 0x16743f0897d02d2 0x17343d187d101da)) (q (w 0xb142e488e492fb 0x1674203844912fe 0x1d3c3ed85cd12fa 0xb6416248e58b9a) (w 0x2cbe46e842492fb 0x109a599c2b70b8d 0xaec357838d019a 0x17243b787270572))) (q (q (w 0x5041cb83a0966b 0x109c1b480ff0702 0xb1c142827d0172 0x1674293804f06d6) (w 0x543574b378b9e 0xe341c580131673 0x17cc48980b9084e 0x2cdc59a85c713a2)) (q (w 0x11142e485d10b96 0x298a59ac40702d2 0x2cd62668b3508de 0x298c203846f166d) (w 0x173c0b48b350f7a 0x2cca531c4450b92 0x152c4674b338bee 0xb145908b35834e))))) (q (q (q (q (w 0x167453187a1166f 0x298e2e485cf11ca 0x26d416281ab1311 0x2f405d813313be) (w 0x101c599878b058e 0x1e743ef8777099a 0x16742e585c914c6 0x17442e788e50b2e)) (q (w 0x2cee06880fe94c7 0x2a9e3dd87b3154d 0xb1407f89bd1655 0xdac142827d06d2) (w 0x244c05e8aa7009e 0x165c2ce844502d2 0x2cae40487dc954f 0x2a9e531859d154e))) (q (q (w 0x298c55388090f3d 0x172459b4a638b3a 0x173c3a68aa78b3a 0x292453a8aca966f) (w 0xb1c05e80bb167b 0x1d2459b874b167f 0x165c2ce8a630e86 0x158450983a294c7)) (q (w 0x236c1b5875f04ee 0xe4c3db8527009e 0x1f6448785790a52 0x11142e78a6311ca) (w 0x1d1c5318ad902d2 0x1f54531879b14c6 0xfb41d14a1394c6 0x14a4487858b0726)))) (q (q (q (w 0x15e43ec4a638af2 0x11242e4897e95b3 0xa6c37a4b37880e 0x17cc2fa86290ebe) (w 0xfc536862714a2 0x243c2bc8527009e 0x2cdc3ec87750f6e 0x125431685d10b9e)) (q (w 0x29b42d5897e94a3 0xe645a0c579166f 0x172c2038449104e 0x20243eb4b43892a) (w 0x16745288b43168b 0xe82528ca1311ca 0x2e4391847f0ee6 0x1dce02785271166))) (q (q (w 0xfe61fc847d096d 0xe4c06887730f29 0x101c22488271086 0x21b23b9c4950b96) (w 0x1dcc3cd486d856e 0x1dce50988e514a2 0x1edc3de84071681 0x10fc2e78a1311ca)) (q (w 0x26b23b9c773088e 0x17cc2fa862907f2 0x18b42bc8a6d0c4e 0x172c2038449164e) (w 0x174439c85cf0e9a 0x284c4728773092a 0x23962bc8a6c87f3 0xfe63b983f90e8d))))))))) (q (q (q (q (q (q (q (q (w 0x1dce41789a50849 0x26961c5856509e1 0x171c28488531429 0x18bc26685790a52) (w 0x13442e34a13955a 0x33423788f4942b 0x1e443628859071a 0x171c15b82bb0572)) (q (w 0x1f92528c5c9099a 0x172c39a8a511012 0x101c46088c90b3a 0x2cd43004a518b9a) (w 0x2cd62cb859d058a 0xc343b34b419182 0x2d043f285231522 0x1f6c52885ab0e6a))) (q (q (w 0x284a528c3f90b9a 0x15fc4294a13880e 0x5400586d89683 0x15e44294b438026) (w 0x172c5094b478c5e 0x1d92509c5c907f2 0xb240d88b49861a 0x541bc42c98b3a)) (q (w 0xe341c583bd0026 0x23d42418b429697 0x126c16480b91696 0x18bc42986250aea) (w 0x172c509877b0692 0x29442e885cf07f2 0x2d1c38f42c98b92 0xb242e885cf0e66)))) (q (q (q (w 0xfe2164ca5107f2 0x2a4455e4a13968e 0xfe450987790a46 0x25f41648a510ba2) (w 0xb2616485cf0b3a 0xb243ec8b470ee9 0x29442e885cf07f2 0x25f600581ce8593)) (q (w 0x15e42af856113d6 0x284e28984f309da 0x201c42c80b910f5 0x298a43dc5bd0b56) (w 0x1e0c3178a01009e 0x16ec1fc8a1310f6 0x17d45a585f70b56 0x1da2500c4450be6))) (q (q (w 0x17dc2e88a0110f6 0x28062f985f51696 0x17dc500887b0f15 0xb242f985f51696) (w 0x21ec3c74a0194a2 0x17dc2e78b4b1402 0x294416485f50be6 0x284e1f685909403)) (q (w 0x1d8c2a583a50532 0x15e402786010702 0x1eec43d88b10c5e 0x27e42fb85970f1a) (w 0x2d362ce880894c7 0x2cac1fc844514c6 0x280452882c90b3a 0x298c5a687e294c7))))) (q (q (q (q (w 0xb12500c5cf1402 0x27f43c44a638e4a 0xb242fb8a010e5a 0x5a164c3f914a2) (w 0x27f6009800b002a 0x109246ac44911a9 0x14a4362838d145e 0x11242e382bb0572)) (q (w 0x23242e585c9080e 0x28062e688c1099a 0x28be2248b4b146d 0x11245a588950849) (w 0x2d025a7c47d08fe 0x160c3cc4b418be6 0x18c422488d51606 0x62444a85bd092a))) (q (q (w 0x17cc4bb8b271316 0x21bc20384490c4e 0x172c55180ed092a 0x125458748958c62) (w 0xb241fc8a510c62 0x29442e788950fb2 0x1f4a44ac3f90592 0x1b9424a87991006)) (q (w 0x22541a4834b0ba2 0xfe41648a510c62 0x4c1bd88268f33 0x11f422488bf0016) (w 0x189c2f98ad9112b 0x172c551849510de 0x188245fc5cf0c62 0x11dc44a85f30afe)))) (q (q (q (w 0xd243bd8775092a 0x1e642e785d1117e 0x172c1648a510c62 0xf3c2c842c987f2) (w 0x26b43da887b07aa 0x17d424e895d0e76 0x2d0431385bf0bee 0x1d1c3178579168e)) (q (w 0x1ce41a485cf0e9a 0xb243a783f90ba2 0xaec4c842c98b9a 0x2d2c2fd823a87f3) (w 0x213c0d284f304da 0x150c07388f706f6 0x22841fc85c70a12 0xb240f988490a56))) (q (q (w 0x230426685c91192 0xbb23ccc4070b96 0xfe43cc88bf9536 0x21243d181691142) (w 0xb2446481f30a56 0x173446084cd0b96 0x2cfa46ac5cd0fb6 0x1f943e885970b3a)) (q (w 0x17343f085cd11aa 0x23de2e4874491ab 0x2a44420852d101d 0x167447b87e50a42) (w 0x1efc465836301da 0x23040f985cb05de 0x173446488d50592 0x2b42407c5cd0fb6)))))) (q (q (q (q (q (w 0x2d2c27948d58936 0x1f24aec5f511ef 0x14ec180497783de 0x7cc1fc88489323) (w 0xd4c15b82ec94a3 0x2c3e40b876495b3 0x13344508a510b8d 0x10bc45f4b3f8a56)) (q (w 0x101c2e5816912fe 0x87c02083a0917f 0x18040d384df1683 0x2a443b08297058a) (w 0x22fc3dc87dd0a42 0x16b42e184cd0726 0x7cc284850b0f5a 0x3b42cb859d0b96))) (q (q (w 0x203c2bc82c90a5a 0x260c15f8236917f 0x260e2f987a90ab2 0x2d2c21585f514dd) (w 0x260c5838b1f0846 0x246428481ed0dc6 0x1334487880b10e6 0x17242bc852d080e)) (q (w 0x2f405d8b3d0ef2 0x1dc438f89130172 0x165c2e588bf0eee 0x22fe2e8880f0592) (w 0x2d2c48cc5f30f51 0x126c301846f084e 0x165c2e582bb15a2 0x2d2a4c1c5c9080e)))) (q (q (q (w 0x13cc2e389d10a8e 0xae426881c5034a 0x21cc4c186d903d6 0x2cf43f185c90a5e) (w 0x244c05c80bd0176 0x1f3439984070732 0x172c45f877b0fbe 0x173c40782c90b2e)) (q (w 0x13344e345478ba2 0x260e0f988bf8a56 0x19ca537c569157d 0x2a4c05d81af08e2) (w 0xb1c16286010c06 0x1e7c2908a91070a 0x1e843b587951306 0x17442a387970f3a))) (q (q (w 0x165c2ce85cb0b9e 0x203c16481ff0b32 0x143455c83f88a8f 0x2d1a4c1c5c303e6) (w 0xbbc1728ab98b7e 0x222a583c1f30692 0x172c5834b1f8936 0x248c3004b078592)) (q (w 0x248e2cb859d058a 0x268a58fcb1f0c41 0xc242ac8b1f0bea 0xa7c2bc894d07a6) (w 0x172c29585c90c5e 0x14845484b1f8ba2 0x2c7c3bc8abd0ede 0x203c1648b070e3e))))) (q (q (q (q (w 0x218a55ec5d10a8e 0x25ec2978aaf005a 0x203c0768733053e 0x151c2e8877b05de) (w 0x2abe55e85cf0592 0x1f8c399830d161d 0x151c55e85cf155e 0x4ec4dd45478b3a)) (q (w 0x17442a387749377 0x2cf445f87d6955f 0x1f0448980bd0176 0xb242cb85cb03e6) (w 0x1f645578547101e 0x151c3ea85cf0a8e 0x137c1c98b408a8f 0xb145908891034e))) (q (q (w 0x25fc3b3852d052e 0x16743f285211522 0x28ba407c40703e6 0x150c3d5848f169e) (w 0x28042e487990a12 0x1ec4407852b099a 0x172c22484070f7e 0xb240f9854701da)) (q (w 0x17343ed85cd0df6 0x203e4b58a6c8f33 0x224629685790a15 0x203a44ac4771129) (w 0xb242a3880f8a5a 0xb240f985790b96 0x141459b47998f32 0x172c2248827080e)))) (q (q (q (w 0x15e44074913892a 0xb242e58913101f 0xb263cc88c90a8e 0x1e6416485d10ee9) (w 0x11241cc88268593 0x151c46084950b96 0xb242e787d90592 0x151e29a89f08593)) (q (w 0x1e661b388f30409 0x43c04c80330435 0x22ba460c0590056 0x26408448af8a56) (w 0xb8c17489831486 0x26602c82f303e6 0x1f2479c1631549 0xb9417381f701be))) (q (q (w 0x2d2a489cabb0c52 0x18a43e5496b8f52 0x17d45a549f19576 0x27604e858c9403) (w 0x17cc5a54a438b16 0x2abe40987ec954b 0x16f4173861d086d 0x2c0754abd8b7e)) (q (w 0x2c1e23d8b4a81d7 0x2c00980150d8d 0x2c7e051865a961f 0x44c070805b00f9) (w 0x4c36e4b21821a 0x162624d8588966f 0x87c18585050549 0x7c403e4295852a))))))) (q (q (q (q (q (q (w 0xa54218821683e3 0x85e037805b02fe 0x85c1ff84831635 0x126c31042178192) (w 0x14b453442958bea 0x18842158506854b 0x2c6e071886494d3 0x1f259ec3ed0749)) (q (w 0xdea5a0c18b02f2 0x7343b64b4f8186 0x126c3154b51871a 0x18aa5aac5f516a7) (w 0x127403e4b578862 0x10ee2f9843a96b3 0x109421184611695 0x7cc17544618b92))) (q (q (w 0x223e1c6888e85d7 0x2d6e17981f305c5 0x21a45aec3f905d1 0x21265ae884896bf) (w 0x232c17482b90d89 0x1f6c2e4892296bb 0x2d8629484cd0b9a 0xbcc0f980991091)) (q (w 0x2d8e2ce82c49093 0x2d7a5a6cb4d0fc9 0x2d325afc52d0132 0x2d725a6c5cd16c2) (w 0xbcc0f9852d0132 0x1d3a5aec0e30df6 0x23242e58b5d169a 0x23262e682c90e32)))) (q (q (q (w 0x2cba5a6c0c10e69 0x20bc2e383f9071a 0x23242ce85cb157a 0x101c26685d10e06) (w 0x21ea55ec5c90592 0x1b7416f862b071a 0x243c4f585090862 0x2af407385790a52)) (q (w 0x101c2e48b330e0a 0x174438188c90b96 0xb2438882c9099a 0x2d8a487c1ff05f2) (w 0xb244878abd87b2 0x1724447490f83fe 0x118451d8b4e911f 0x171c2f986190c3a))) (q (q (w 0x38c547843707f2 0x101c44785c9099a 0x1724203897e88c3 0x163c1f6839e8c33) (w 0x152c4a787c70702 0x206430081a70ebe 0x11042bc8529058a 0x1edc1c9849d0a4e)) (q (w 0x16bc59388c7086e 0x1dd43ea80e3166a 0x165c2ce85cb0c32 0x187648788c90ba2) (w 0x31c02a817f0215 0x2cbe04b858e80ab 0x1a7405189910f19 0x11cc3e4865b0616))))) (q (q (q (q (w 0x251c0db81ab08e2 0x206430086030372 0x165c2ce82c7058a 0x16745a249918592) (w 0x16744c88a62966b 0x26462ce8b2b03fe 0x2642531c8090ef1 0x16f4472461d8c3a)) (q (w 0x125407189919086 0x17d400a4b2b9192 0x1a8c4728b4f8be6 0x101c2e4888f0dc6) (w 0x13342e588c9160a 0x7fc2e88b631532 0x243c30e8b2b0eea 0x2cac5314a998ba2))) (q (q (w 0x243c2e8859d1532 0xb2455e461d8c3a 0x2a9c228490f83fe 0xc043c44a998c3a) (w 0x28c34e853b0616 0x1cb432d847108e6 0x180c0db81ab0ebe 0xb1c16288190c02)) (q (w 0x165c2ce87d50f82 0x2a6422584d90592 0x112c59a4a998c3a 0x243e30e8a99121e) (w 0x1dfc54cc30b0ea9 0x11243884aa78e46 0xb2430e890f089a 0x2c00a8b368c3b)))) (q (q (q (w 0x17445a38702921f 0x2af616488c90c3a 0x17d42f98b4b10f5 0xb2446485f70e0a) (w 0x2af44e582c90e22 0x21ee0ff82c90b3a 0xfe2230c44b08c1 0x38c2258a8f0056)) (q (w 0x38c55c8af89397 0x187446485cb0692 0x112c30c461d90f6 0x21ec30e877514c6) (w 0x23ca30cc5d10b3a 0x22bc528461d8146 0x21ee2d885c303e6 0x112c5478a3306f5))) (q (q (w 0x16455748af81c6 0xd6c17986df000a 0x171415c88af1192 0x14b404c48f38b62) (w 0x1892519c6db000a 0x11843a34a5196b2 0x232416486ff0b96 0x21c02844618c32)) (q (w 0x2b2c26f86490742 0xe4c16283850c02 0x1d2c2908747151e 0x16743a0844108c2) (w 0xb2437f85990b2e 0x18643a486190e86 0x23242e588be80a3 0x18ac21882ec810f)))))) (q (q (q (q (q (w 0x152c014825088c3 0xb14300823d034e 0x1c041a983590542 0x148454884610c52) (w 0x142438585bb0b86 0x29c42858ae913d6 0x21c38a85790a5a 0xb242cb859d0b96)) (q (w 0xa602881f31192 0x2d6c46588f305d1 0x172c01480e305e6 0x1dd2014c05103e6) (w 0x14ac2e889230b92 0xa430c8739099a 0x85c2c740518ba2 0x1c7c2a588f90a12))) (q (q (w 0x16b42d58901034e 0xa5c4bf82c50c02 0x112c20385790a5a 0x148454887750ea2) (w 0x1ce43b785970b3a 0x232416487030c32 0x21e2e880290b96 0x1de208ec11d016d)) (q (w 0x1744014808700a2 0x29a40198b20810f 0x156c1a5822503a6 0xffc04b85f309a6) (w 0x164c14a89a306ee 0x14b44a683d31582 0x1443178579053e 0x1ce4372808705ea)))) (q (q (q (w 0xb242e580290e06 0xa630c88c90ba2 0x38c24a844d1321 0x186446482c90dfe) (w 0x7cc40740518052 0x172c464802900a2 0x9bc44f807c80a3 0x203c3f986270b7a)) (q (w 0x15e4296862d11ca 0x1ce4372844d092a 0x186401480510e06 0x174416485cb1192) (w 0x1461cc8a8e8053 0xa43bd82c90e2e 0x173c3ec85cf0ba2 0x23c56840298052))) (q (q (w 0x21e20780e7016e 0xbfa0e9c17f0299 0x85e2f782ab063a 0x17840fb834f05d9) (w 0x11e0238792847b 0xb2615b80db10ed 0x1b7a230c40915dd 0x74a2cbc0c1018e)) (q (w 0x1a143064107820e 0x178455041d3961a 0x167640387808b33 0x18722e5c0c90b2d) (w 0x201c17f8367036e 0x17bc18e89d30ff6 0x18663e087890556 0x1d1a324c4a503a5))))) (q (q (q (q (w 0x129447e46198c32 0x18623f9c31d13a6 0x172446748778896 0x69c0dc854b0fca) (w 0x1e442f687fb0c02 0x21de43b874f0fb6 0x299c23884730c91 0x1d7c2f3891111b6)) (q (w 0xc2c27c844b0e8e 0x11cc02386a08c93 0x6c440c820d08e2 0x149c48b8a6704fe) (w 0x1f443a787bf0ece 0x11e43b830b0c92 0x11c324c44b0e59 0x21de1938a22808f))) (q (q (w 0x1d8244fc30b0f15 0x13343b648bf8616 0x69c0dc83810fba 0x134045820d074a) (w 0x26cc2a5866d050a 0x149c3e285e70c2a 0x1363f089ed0f72 0x3b402688db117d)) (q (w 0x224336404d8e92 0xc744e9813306ce 0x1343c582ab0bde 0x1d244f687c501da) (w 0x11c3ea872f0fc2 0x112c3cd4047887e 0x260a023c047009b 0xc541b382770a5a)))) (q (q (q (w 0x17840718b5b05d2 0x2c7a464c2f303e6 0x232402348e58046 0x232c2cc8a329193) (w 0xbcc0f985e101c6 0xdaa023c8c9008e 0xabc56e48c98506 0x2064165820d055a)) (q (w 0xd9a479c27f0362 0x4cc336831d0112 0x17bc15589d3136a 0x248e041866c9203) (w 0x236c4f68327041a 0x25fe13f89950362 0x24043c588bf917e 0x1f7c28e87c501da))) (q (q (w 0x264639787e10e92 0x299c4d1ca5511b5 0x28ce185875e9447 0x21dc23984711446) (w 0x1f04488861913da 0x1d1a52ac44b0fb6 0x29563248a550896 0xd9c1b482850cd9)) (q (w 0x11c52a899094c7 0x9ac5714991809a 0x29a6252836894ab 0x2b1403e4a7191fa) (w 0x42402c805b06fa 0x41c04381eb04de 0xbcc55d82e705d2 0xb8a083c0e30bc6)))))))) (q (q (q (q (q (q (q (w 0x5cc03e81ef1536 0x164084815d02fe 0xd4424f4aa1800a 0xdf41db859d087a) (w 0x2aec17382e903d6 0xadc2ce42e98bc6 0x30406382e90572 0x225c08442e98172)) (q (w 0x168434f843c8b3b 0x25dc17144018802 0xaec043469f95b6 0xadc4f28788810f) (w 0x112c42b8597020e 0x42244bc2f30bc6 0x1bc24bbc05b02fe 0x220c16346f186fa))) (q (q (w 0x17142cb810693cb 0x178c225843d10ae 0x18741b3410785e6 0xc742f782ff13a6) (w 0xb1c16280230556 0x121c44b45978556 0x11c1cc8649020e 0x1f2083c0e31322)) (q (w 0x31c4bb810902e6 0x41c026461d80b2 0x192642d87e2820f 0x201c17e819711c9) (w 0xc7415587fb05fe 0x19dc0f348978bde 0x9ec33648e58c72 0x2abe1b483670112)))) (q (q (q (w 0x86a55cc85b0fb9 0x2a6c34f4abd83de 0x1874084807902ba 0x21c4bb86c500b2) (w 0x178c07188570df6 0xbcc39a82e905e6 0x11c4c8839901c6 0x15c2023c1070f46)) (q (w 0x2a7402f40878d9a 0x5cc56a810b05da 0x10d42e2807900de 0x178c1cc88c70f86) (w 0xfe4463410781c6 0x5744a442e98b8a 0x6c446d879907f3 0xfe4106479984fe))) (q (q (w 0xfe613f81b111b6 0x41e02384f9020d 0x1cb43e1c399105d 0x11c08385e309f2) (w 0x23cc3af48c781c6 0x23ce07680c90616 0x6dc31c8a530ca1 0xb2c39482ad055e)) (q (w 0x23cc4f68877058e 0x231e28e88c70172 0x1c6a479c08d0955 0x1c6a083c8c7020e) (w 0x1d1c08389498192 0x178c3e14107918e 0x186407184f90f87 0x1c82083c107008e))))) (q (q (q (q (w 0x186406488c7900e 0x25243a349918172 0x2a1e1e38a869293 0x11cc23889a30d39) (w 0x27b42f389110c02 0x38c3e149a390ee 0x1e6c27c87c3808e 0x24c0a64107820e)) (q (w 0x178c071810f021a 0x38c1cc88688127 0x131440048698bc6 0x3b445f872e9003) (w 0x1e743a4851d0f8a 0x24043c548bf820e 0x1f143a4879d117e 0x1392083c0ed020e))) (q (q (w 0x25944fc88bf94f2 0x108c2e4830b0ec6 0x28cc21084070702 0x38c3cc891108de) (w 0x1e6615b80470bc6 0x149c4768afd0e61 0x108c39385c90882 0x20bc203846f0726)) (q (w 0x1cb443b89ed1222 0x1ccc39485e101c6 0x1e6608380470f32 0x23b2511ca230ebd) (w 0x1e0c3c68afd13f2 0x17242f387f31362 0x21dc488846f0846 0x101c417839313da)))) (q (q (q (w 0x165a3f9c5e301c6 0x1fcc22087830f66 0x18663cc80470c32 0xc2c3a58a8d0e6d) (w 0x11bc20384230b92 0x1cec48887470e36 0x18643a180470b2e 0xf242388a228c33)) (q (w 0x244418589ed10ee 0x1e6639687c10c2a 0x2444081831514e1 0x32c06187330dae) (w 0x264415b87990192 0x1862081c619020e 0x1e6c081c1031292 0xdec02a807c8c33))) (q (q (w 0xc5419b8a3b0262 0x149c3088b0d11da 0x10dc3ca84870882 0x20bc203823d0726) (w 0x1ba43cb82cd01c6 0xb2415b82fb0bc2 0x1e8402385e70192 0x89c0d240558e46)) (q (w 0x250436d830103ea 0x1e7c1c6809f0146 0x6e443584210cb6 0x8c23781a70356) (w 0x201c42c82c50172 0x1543bf85ef0556 0x1cf402380ed0c32 0x40c37481070f42)))))) (q (q (q (q (q (w 0x25fc29387b880ab 0x24043c5830b0ec2 0x1d243e280ed0e5e 0xb1202ac0550f3a) (w 0x2c1c741039106 0x2b6c1f3835e820f 0xec01e807500ee 0xcde1798868847b)) (q (w 0x178417980e316bd 0x11c434435f83e6 0x108a1c7c05505e6 0x8f41af43e7926a) (w 0xbcc023838f0bc2 0x58c4db405580aa 0xc2c42c8790847b 0x18664da89e8871f))) (q (q (w 0x1e4418584f70ecd 0x1543ed4799900e 0xe3e237838e8fe7 0xb2c15682af147d) (w 0x1f0c3f94869858a 0xda42d884288f87 0x1f422e81f70846 0x5740b9817f093e)) (q (w 0x38c203810b086e 0x3242f087a30df6 0xab4157865a83ef 0x29e416282cb070a) (w 0x11c0fb44298372 0x10820fbc0550fe6 0xe843b38381071e 0xe4c220852707f2)))) (q (q (q (w 0x1f840718a8f0f7e 0x1cd40fb80410192 0x1e8c3f980470f86 0xcda020c0550e9e) (w 0x11c02086fb06be 0x103c08e404180aa 0xc8c18e8768808f 0x47604488f280ab)) (q (w 0x28220fbc08b0cd9 0xcde2868507033a 0x1dd21afc2bf008d 0xe3e3cd804114b2) (w 0x1dd2023c0dd008d 0x1e6c1c780410646 0x11e15f8046871f 0x29621c7c38f0e8d))) (q (q (w 0x1ddc3a483a18646 0xe421fcc79d0082 0x2d2c21340318062 0xe3e225838e8a1b) (w 0x11a3e1c16312a1 0x1043ba40478182 0xda42528a828fe7 0x1e6c3f983231222)) (q (w 0x23b60f089788fe7 0x10d2208c2bf0821 0x17241f348f381c2 0xb2c49684e487cf) (w 0x18042a68a5d058a 0x1de429181b914f2 0x179c38f80c907ce 0xe8620383a10ee2))))) (q (q (q (q (w 0xc8c4888a691415 0xe8439c892d8bce 0xe8602087f3071e 0x24d616a8a2911f9) (w 0x196a4a4c3231439 0x101c52640218042 0x172449f879e92a3 0x1dac2f382a912a2)) (q (w 0xe843f9838f0e7a 0x28a4308438f8082 0x241e483850e8743 0xb121c7c38f07f1) (w 0x19421fcc793035a 0x28aa040c6390102 0x1454470497f8392 0x26460de88e891c3))) (q (q (w 0x1de4546830b0ea1 0x165c064876907ce 0x24b43b884070e3e 0xf9e3f980410896) (w 0xaa420386e91269 0x14845488a98925b 0x1c8c4a885c90f3e 0xcb43bf87950bce)) (q (w 0x1fcc22582a9125a 0xf9e02083e70ed6 0x22412c89b30cd9 0x3b4307883106d2) (w 0x1ddc2f383230f8a 0xf9e1f3879d0082 0x250c04482550341 0x2020d0c36706d2)))) (q (q (q (w 0x155452b4081835a 0x2840d047f3848e 0x295a0d0c0230a1e 0x20c65128a67165a) (w 0x16f42fd85f90a19 0x1d9c18587348a1b 0x1e442f485eb0fe6 0x23a442c86030c0e)) (q (w 0x1d9a3f9c7e10fa2 0x20c4496c7910616 0x23a40d0831f062e 0xaa43e882c7144a) (w 0x1fcc23984710e6a 0x1e8c020877d0fc2 0x9ec418404187ce 0x111438843e794ae))) (q (q (w 0x24d626784ee8fe7 0x25460dc81b10d39 0x163a4dbca671659 0x97c27e49e98ad2) (w 0x9b613685849413 0x287602785270419 0x288e20780e7086d 0x183a514c5610b29)) (q (w 0x19424d7c98d135e 0x9ec4db4a3382ca 0x234e2f088d2936f 0x44a51fc0af0609) (w 0x46405b4a6980b6 0x4e453140e581ca 0x82a08cc9ed06d2 0x66c0f44a63809e))))))) (q (q (q (q (q (q (w 0x57c4e7419b85fa 0x4e609c866c939f 0x29c6009800b1671 0x2bba519c15f1465) (w 0x178c4564a9988f2 0x46608c86109537 0x1b0a54ec5e105c9 0xabc16346c384b2)) (q (w 0x2b5602d821a958b 0xc203dc26b00f5 0x176421d403187ae 0x10ee2ee886c87af) (w 0xa52436c5dd15b1 0x176c5aa42958bb6 0x2b6e0ff882295b3 0x250a511c5e31445))) (q (q (w 0xa428749438052 0xa7601d829c8a1f 0x2bb2351c4d10d45 0x17745994add8316) (w 0x202e294880a95c7 0x21ea574c2f11635 0x314164487b8b72 0x39615d80e48593)) (q (w 0x203a478c02911e1 0x1724517480f8bb6 0x260e2dc8982945f 0xbaa489c5e11225) (w 0xbcc4f842eb8bc2 0x23b628c88ec93e3 0x1ca30ec0050c39 0x14ac42440739576)))) (q (q (q (w 0x26600280989093 0x22ba55dc5dd1649 0x178459f48af880e 0x230600288c095db) (w 0x29620fbc3dd03ed 0x166c2004a598052 0x166e01489488803 0x1a8a483c029120d)) (q (w 0x178c57446a38b92 0x27c62ee89f09293 0x1ca2ebc5d711d9 0x17844244073856e) (w 0x2662f080989093 0x912476c5c915d9 0x6ec04042458bda 0xd9c04481388103))) (q (q (w 0x220c16a413986d2 0x263209dc13f0276 0x66e15885ef0336 0x4d44d985a305a9) (w 0xd7e073835e9107 0x2ba60058015137d 0x66c2b7867b0da9 0x221430782610a82)) (q (w 0x1b720cdc2b1131a 0x2d2a33dc0c5019a 0x1b5621184210812 0x17e42fd8b4b083d) (w 0x1a8c00a4aed8b7a 0x2d2c21080cb06fa 0x6b43fb4afd8812 0xde01b8378960b))))) (q (q (q (q (w 0x139a584c4cf1611 0x139e29283830aa2 0x107c01a80c506f1 0x2c6e23f88330a4b) (w 0xe862f783a110fd 0x2c7e06280cd002d 0x1a32292c5250845 0x292c590cafb0176)) (q (w 0x26be2ea89ae964b 0x101c44d87a9145d 0x14d426384fa9137 0x2cae59289ce945f) (w 0x171a596c5fb1695 0x157c2764b338bf6 0x1ea62fc87a8966b 0x2cde2aa854f0d4d))) (q (q (w 0x244453383c90c7d 0x11c459b4b398c2a 0x2d562298b4a967f 0x11542a34b5989e2) (w 0x151e30a89110792 0x2d7621e882b08d9 0x239a5afc2bf06f5 0xb4c16a81e503c6)) (q (w 0x1ef453d874085a7 0xadc28a85230a42 0x1c0418586fc94f7 0xc2c3ac4b618e0a) (w 0x22fe0dc88be96c7 0x29ec21483db0e8d 0xc5438887890f6e 0xc2c38f43db863a)))) (q (q (q (w 0xf6c02a84298ea2 0x1563eb832310b6 0x6e41edc869117d 0xd8c020871090d3) (w 0x1b725b2c5cd0c12 0x5ba5b3c00d000a 0x2244d982870ce2 0x183c1b3836904b2)) (q (w 0x12842f3811882df 0x17345b287c100aa 0x19c642d87d68233 0x128433885cd02dd) (w 0x179c08c805516ca 0x4661fc863c80ab 0xb2a0b7c9e90c19 0x2d8c3c149e98376))) (q (q (w 0x1c9c185878296c7 0x28c42774b658eb2 0x2da6130860e9463 0x2dae4d389cf1191) (w 0x8a615a82291109 0xdaa15ac5e71361 0x155430349b1963a 0x20e62338838963b)) (q (w 0x18aa5b6c1691379 0x12645914b6f8af2 0x2dc631686250c46 0x12060bb84811005) (w 0x2ba24e2c1371389 0x1dda1dec3bd0026 0x15d40754ae98c5a 0x5dc40184790902)))))) (q (q (q (q (q (w 0x12061a982e481d7 0x2dce3208b250fdd 0x1e3c5bac30b0ec9 0x1d8c185878c96ef) (w 0x161c0bb84bc96f3 0x126c5ae41778afa 0xaac3b4440d881a 0x61c40145878552)) (q (w 0x17743148b709007 0x18a42c1862296bb 0x164a5bdc5dd00fa 0x15e429688130e1e) (w 0x1f43fe8aaa96fb 0x261e4c38b5c9557 0x2a62228c4511605 0x231427a4a998922))) (q (q (w 0x29d60df8a74918b 0x2c0e47481bb12bd 0x2612507c449141d 0x20fc37a82a10abe) (w 0x2c0a5bfc57d0aea 0x23a2581c8e9035a 0x13442a24b81835a 0xb1c05d81189707)) (q (w 0x168c23986a1170b 0x2e1e53386010c0e 0x2e0c3d34b898bd6 0x1724204812115c6) (w 0x2f45c486009707 0x180a545ca8b058e 0x292c2d186a108e2 0x153c1238b89858a)))) (q (q (q (w 0x1e4c5c24b8b8aaa 0x1a842f58a5c970b 0x2e3e24d8b4a971b 0x2e46241847b13f9) (w 0x25762e485bb12b9 0x2a2e5458b8b1391 0x22425c5c1c50439 0x2d2c59a489183e6)) (q (w 0x13c41c6805c966b 0x158429788610ffe 0x11244ba47ff8392 0x65c22c863a92eb) (w 0x115435e848c9727 0x35c08e84ad0cc6 0x25a2079c08d01e6 0xafc51f46638576))) (q (q (w 0x24d62ae893492d3 0x28fe2128b070845 0x20fc03680eb0e59 0x21bc536835506ae) (w 0x2012075c5f7092a 0x5a41b582830d02 0xda407782c6907f 0x3ac3c4831705aa)) (q (w 0x1f543ba82a90ba2 0x1d7c3e08775107e 0x21be2af859481d7 0x188c551849916fd) (w 0x17742fb83530c4a 0x155431f4a6d8a5e 0x91442c860108b2 0x1e22551ca670bda))))) (q (q (q (q (w 0x1f042508aa314da 0x29b63af8a8d0fae 0x3ac5368a8b0fa9 0x1f52075c75f0f82) (w 0x1d7c3e0883f0c5a 0x2ec2388b04907f 0xfa42548b89017a 0xfa60b48145138a)) (q (w 0xcec5c280bd100d 0x201453383e90c82 0x5a41b5828304f6 0x18b43ea83e9888a) (w 0x1f043af80eb107e 0x7c440740eb8c12 0x12dc0a5839907fa 0x283c4f7889512ea))) (q (q (w 0x101c42185db164e 0xd9a0a5c449092a 0x203e18f81f184f6 0x21418f83210fdd) (w 0x20fe07f836b06d2 0x9ec1b483211605 0x292a44ac36b0506 0x3aa4bacb850376)) (q (w 0x29c2d34a6d8296 0x4742fb86589517 0xc5418b86810ea6 0x1d843ad88051392) (w 0x22563e288948cb3 0xa0c44a89bd0d01 0x1f14581489586d6 0xc8444a816502d2)))) (q (q (q (w 0x25d44e74895901e 0x203c40283690f8a 0x196632c8895912a 0x3de1b480f70a1d) (w 0x176c07687ad0cb1 0x594464465994da 0x1d441f487769193 0x29b430486590ee2)) (q (w 0xf8c58585708cb3 0x10ac5b7839894db 0x1eb444a4b038bb6 0x225632c80ed0c5a) (w 0x121c4218b030879 0x3443a9811d0bee 0x20fc18a83170d02 0x5a4222836b100a))) (q (q (w 0x22543ad862d0ec2 0x3ac20385db0cb2 0x18241f48ae88eb7 0x19643ad87510ee2) (w 0x1d6e09b8ab68cb3 0x20fe0c68b410081 0xd9c12982430fdd 0x17b430082fd0266)) (q (w 0xd9c40286c28487 0x1b0e2f380290c1e 0x28d244ac5f508d9 0x299c3b14a358be6) (w 0x154c4554ae99526 0x6d629181b51607 0x109c48c8a010b8d 0x23e629688f89233)))))))))) (q (q (q (w 0x20d2500c1ff0cb1 0x181c30183c30bd2 0x12a40a289bd095a 0x2232582c169088a) (w 0x28a2446c5dd0a5a 0x299c52e4a298a5e 0x2c2e2248a36960f 0x15762b2855d0025)) (q (w 0x14b42b2c5d9138d 0xbf412e860e938f 0x2954436425d865e 0x200c5ae432f8f4e) (w 0x200e2fa84790922 0x6bc32d84db1515 0x1fec4038601037e 0x2a2e01482ab0bda))) (q (q (w 0x1a8255acab50ed9 0x2dbe3038b2788e6 0x19ec2134b7f94ce 0xbfc09f86108cf7) (w 0x28bc34e413f8662 0xcc630086030792 0x1202517c1371245 0x165c48044818bba)) (q (w 0xc2c3804b858e1a 0x216c53389a29713 0x1c3437e830b0e02 0xadc54e49a38dfe) (w 0x2e144d18704953b 0x9a38dfe 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,32038231518424479794610180),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(16,153135582879563789),(20,119),(21,7969822190145161576581),(22,8560158545546373832856),(24,15302434957),(26,9003002018649834406021),(27,887299847174111366),(32,1144037463540572278),(34,396356901530705925),(35,102814874542227),(38,119309897769024),(40,126458132881561),(42,1026937271796375576),(43,70124818809616195195641989),(46,83572548509828),(47,92368641532036),(53,1824000733125787664),(57,74355837817346209709605008),(61,100067035119783),(62,95668115996806),(64,240183944073130178505932521490),(67,1765480330611736622),(71,139653010940059),(73,7969822202791223042196),(74,8560118005452542083217),(76,70126220757662196756037765),(78,9445804952208547651729),(114,7748456757111532191891),(117,77076843194631911740080153),(121,171518430912973324084053405130401209532433),(123,400856105125077017),(129,69825297104932),(131,1053962173800874181),(140,218256078159876),(142,436900846807425041),(147,5071142201107727433211534411808914),(153,549474892626935839),(156,29017724903441614231683096),(157,4686004453566807531547),(159,4686022498751911182367),(161,436899747295649815),(165,1153061707440627881),(166,74355727132375418508853392),(167,9445881484811621900447),(168,5071142201107727433211534411751570),(182,23576414872910430543740944),(183,584377823914875376269286883422),(187,5192928280196925664567703113015430),(205,314473646569875838660472397864),(208,292177425723188213143291805717),(212,3837170490052855488520),(218,6778363945),(232,125355869667493),(233,314473646569893875051563532364),(234,3800358072196287201288),(238,531457195314110505),(248,35738289037357),(251,3542139679013033197592),(252,819750800968704162),(253,1035923583082487970),(254,1035927981531652258),(267,69823350923290),(272,70124486700667224745771140),(276,571991241496305699),(280,129208119943341),(286,53330676506655),(289,23576451838470466994241552),(290,3959791642),(294,59380540940333),(302,4686022498751911182383),(310,1144045712696983723),(330,140754603065563),(333,1153052360249286801),(334,8375812720143709257879),(338,9445804952208480247977),(346,8523792463),(356,7859155249146438557843),(359,2109588495269298967992738181750792),(360,34088551759894),(361,2393579372455331024838282736435204),(364,1035953265466220581),(369,855785096552431766),(372,972878136839708804),(373,69822587350213336656715910),(404,1806001730732277836),(407,77077507344980263189037206),(408,2474746156930646931135429555568684),(411,609136625549358428175966994597),(413,311984466277949306299178270736),(415,869299743993495686),(416,9371810715761507786807),(418,869299743725060230),(431,842273746169528467),(440,77682560577619534917451926),(442,224852409786389),(444,887298196832829572),(445,109412279795844),(446,950348591616016516),(447,1022406185653944452),(450,468429893161000965),(455,76775054551657472173531254),(456,125358017388676),(458,21878079559),(459,459406197741830160),(460,1884359),(464,534853570521113480570276896823),(468,1824016129241759820),(469,26642808903),(470,923326993851793540),(473,855785096552530073),(474,4746623650773219385934072639111233),(475,986377388634980484),(476,1058434982672908420),(478,75566940623005555088785586),(485,74355727132375418844422291),(488,1153052361323290800),(489,1153052362061488304),(491,1153061708111863998),(492,1026913084218056728),(493,468429889335492632),(498,35738087776304),(499,262472608100391528860559532077),(500,38084742337527627343306777),(501,1784985752922640011843846539378692),(505,1513254010118275088),(506,1513262256791060496),(508,218256078299140),(511,123159329734800),(512,9076689879463214342206),(514,218259098591250),(518,631424986976058851114905682072),(520,75566940623001157109244051),(528,990910679573102740),(532,102816551452716),(538,122060287819926),(541,1148520721666203798),(552,74357424417501977188647064),(559,1108007019066622150),(560,8191345281055881388189),(562,74357940935343790536409266),(576,9408681751889541742758),(581,1801492633882411038),(582,1576329145188302878),(591,1144037465621479582),(613,14905446649199623692322),(625,59380540940329),(627,55530505183273),(632,1062977070777794724),(635,3020234772),(645,1071984270166769830),(646,75869098223371226216620180),(647,4161200150),(651,4353895527687310065702),(658,604181238061297200778131513478),(670,4501537039771236974642),(674,131403183644834),(675,572018182417276977),(686,1067479020399337619),(690,1148545463832297638),(695,1648378493627318318),(696,1648386740300103726),(704,77380661420849021597499567),(706,1144045712696983726),(707,12483739699),(708,1148538865956905117),(715,572010484225024059),(716,1040432681274597526),(717,74356907845565285694709815),(718,55616233081580814252646462),(741,89070979195029),(747,495452590638030889),(777,69826371108926),(778,1040492),(780,193138293349988529233780162576),(782,55617007930405251917725829),(787,1153061708313116862),(788,1148522920622030982),(795,30224768984008544149979140),(796,216056316706820),(797,3320567072149536391172),(798,218255339962372),(799,3911142140323983638604),(800,1783468336479453200),(801,224852409729028),(802,1842015131635269648),(804,1035953267144441901),(805,1841990940970098692),(806,3219725),(807,1751943139087859728),(808,1765453937969971216),(809,219908366032914),(810,23576045938027306615455760),(811,224306412544018),(812,77075736389987489166983193),(813,153135582879563780),(814,3252501),(815,3350805),(817,1107989974287310995),(818,18112881628078557489857708516551311364),(819,3219739),(821,3350811),(822,29017097570010325697363984),(824,125358553686061),(825,18112881600840248593723887170487468036),(826,3252517),(828,3252519),(829,4949452701291341560548644437032984),(830,3186987),(831,33549388792942766262992900),(832,240183944073206745197961347088),(834,4095654622005155168302),(836,3350833),(838,26642554900),(839,89070240825423),(841,3252549),(844,3252551),(846,32947139744651717431099436),(847,57430765657765662059315344),(848,1783483732595425356),(849,1031441426414936227),(850,14647192232167689969698),(851,1837526928123871308),(854,1769972933713313868),(855,89070240825416),(856,774708206148550700),(859,9076653869361651851427),(864,756693807639068712),(865,572000037992120345),(866,1144003375592931454),(867,1026909785281298532),(872,71032730632416633300484259),(874,73753109104164151171391636),(875,89070912028804),(876,1035916984536039526),(877,864780198695960640),(878,729666712316706840),(879,116559105376388),(881,819744202422255670),(883,837765198806908986),(885,126456052408487),(888,604181237950387018668943917188),(889,66498779234051551420006532),(890,128657491919052),(900,8080516166485946712196),(903,8560230603689764896913),(914,125355601133605),(917,128657491853468),(927,7859141725702904250504),(930,4990076947061397710151019712938130),(939,7859155233203050152083),(941,396351403905458184),(942,18112881628078557489857710166020079620),(950,8707894651364685938852),(953,40878710313183934119078599435185496072),(960,837758600931737658),(963,8634058123376634077242),(969,26642636804),(972,1144000625470939156),(978,986391134744920196),(979,1148520721598988442),(980,74357608907455764484284594),(981,999917878626140294),(982,15033630809),(983,139646433173529),(984,139648178307161),(986,106114751643782),(993,15089873544343584096289),(995,97318390186118),(997,609123930057148854766536884358),(999,48380659310597),(1001,1148524020670529670),(1012,4058752127206357917737),(1013,52594619603403980974112900),(1014,8523224525002375504008),(1015,23575861470594267242283024),(1016,884795),(1017,116558433886297),(1018,1941626),(1019,32039854985043495507607556),(1020,450580),(1021,483364),(1022,1148522920890466438),(1023,77379702023489913466724504),(1024,56631627194409),(1025,77380661308244184016330886),(1026,53330676531225),(1027,483348),(1028,6778404905),(1029,1099005318040756393),(1030,1351730),(1031,35737819275309),(1032,463904850171019305),(1033,97318121750662),(1034,100065759404086),(1035,6778404909),(1036,3355811881),(1037,70125409069397757016703121),(1038,1941725),(1039,128099816112168),(1040,4058752127205888016406),(1041,15436415081),(1042,9003002018649833939091),(1043,1108007568621084870),(1044,35667370430758769427669033),(1045,100065961246871),(1046,9076870067985375895718),(1047,1108004269884752022),(1048,240187571330339487295050465325),(1049,73752777004220180549836948),(1050,32039854985043496313012240),(1051,4686022498754260066359),(1052,122606016749714),(1053,9445804952208547520681),(1054,7859114700806403817619),(1055,76773209737630265895862390),(1056,97318120980524),(1057,1148539965267394710),(1058,9003002020299303198868),(1059,869292046204256390),(1060,69823915515782244624154758),(1061,869295345141883030),(1062,8818075149170713051174),(1063,74357461333478982599090322),(1064,3691282452),(1065,9445881521099196866743),(1066,56631627382820),(1067,9076626847213192241302),(1068,753723),(1069,8523653165),(1070,8191345281055680061594),(1071,9003074085041173471428),(1072,1031425481348817032),(1073,869290396399935622),(1074,9076667381809868628118),(1075,8560118009301034098824),(1076,57181382975512),(1077,1022438076189417620),(1078,1148520721598955670),(1079,9445777926760882086064),(1080,2415992837),(1081,8560320691625230835845),(1082,8264871011734195830873),(1083,69825498456095),(1084,73752592523266994365243539),(1085,8523427187535832834217),(1086,753715),(1087,69822948237334),(1088,725165861937872960),(1089,4686004453566807547935),(1090,571991241496346666),(1091,1992401498842180239364),(1092,59380540940324),(1093,619044377583661507287331586230),(1094,1148544913740587177),(1095,8449581680390569140357),(1096,1148544911861538985),(1097,1099007517265797316),(1098,9408839397670125191322),(1099,69823350923288),(1100,8302025743848535761049),(1101,5071211536631551211763432313897138),(1102,1108014716520554694),(1103,1008901434823671866),(1104,8560320698775009304709),(1105,73752924596188818204934349),(1106,9445602264932320223377),(1107,2787928028211416319570259757664395228337070226),(1108,884835),(1109,59380608049188),(1110,9076626847213796245657),(1111,73752334138230727549067410),(1112,3959791657),(1113,328785314464317460),(1114,539807145985594446414204797064),(1115,128655344099495),(1116,455615133428830169469295992983),(1117,1351739),(1118,73753182900152593737392292),(1119,57181383196713),(1120,534847829968333896031388483717),(1121,3246955742287815188500),(1122,604183958513348725470259347619),(1123,12483526676),(1124,35737148006417),(1125,101167352037523),(1126,463906499706937385),(1127,1099008066954502308),(1128,3837215526049129201672),(1129,8523251547150365376681),(1130,1148538314791772307),(1131,6778478633),(1132,6778478637),(1133,35737148137504),(1134,1220658),(1135,9003002017000365522994),(1136,531485236082286662),(1137,139650460008468),(1138,16322195845417702990692356),(1139,193135270555792614949463916548),(1140,450596),(1141,31133492715770148257153028),(1142,75566387153117803982545065),(1143,74355948493304303560343689),(1144,3691298838),(1145,999917877820907673),(1146,1098999269653250196),(1147,604185469892033728732838142116),(1148,1148544913740710057),(1149,213857293451268),(1150,69826907979838),(1151,753684),(1152,38386936898943137553391640),(1153,1040434329870999715),(1154,1144045712361414830),(1155,74356907845565285694685239),(1156,77078134754982088820949046),(1157,9445602264933326987424),(1158,9445602264933259878560),(1159,1053962173263577112),(1160,1040476),(1161,77077544224957612397109392),(1162,1008908577555193897),(1163,6174384169),(1164,42374132442590650273090883088098410644),(1165,837753096594858008),(1166,3691356201),(1167,92369178140696),(1168,12953501747),(1169,29017097570010325697363977),(1170,869294794915364909),(1171,125355600224293),(1172,866596112242180293896524005406),(1173,12953501732),(1174,1144000625471078444),(1175,1076465322825826422),(1176,1220644),(1177,139650930270334),(1178,9003069581441411424420),(1179,1108007568620593299),(1180,14610312257018176045100),(1181,75566645439072129009426595),(1182,1351735),(1183,6778445865),(1184,887309743919513732),(1185,4161200166),(1186,56629010030633),(1187,125355868626981),(1188,106115422937241),(1189,1044961020786090153),(1190,9408902454662783312048),(1191,1044961020786090148),(1192,32947139699609123953123365),(1193,75566940623001156505100451),(1194,842267698854887468),(1195,1153061708850094270),(1196,1810491),(1197,999917877821104281),(1198,77078282319927483605622948),(1199,23575750736078931868385284),(1200,8264983616569360810080),(1201,698235057715132394369278263314),(1202,125355869667365),(1203,864786246747553812),(1204,9224227823599723126931),(1205,619044377030187124733630783666),(1206,8449410519962276364451),(1207,3837386668332527419400),(1208,1112518865702125732),(1209,1148548761762881719),(1210,26642587673),(1211,55616823408919120069165201),(1212,4353927054535982620710),(1213,9408708773487305949344),(1214,70730204146700837344026786),(1215,9113754549483296104617),(1216,3286111874179291240596150509764612),(1217,70126220762173494709846185),(1218,9408902454662380519569),(1219,631424986201295598368830259334),(1220,554626153516774707917492453380),(1221,1130524467246309524),(1222,69822948237350),(1223,73753035317191154599231620),(1224,6778445869),(1225,1053962173263855674),(1226,35738289020969),(1227,1053962173263740972),(1228,83021651206199),(1229,1053962173263904832),(1230,9076870068535265927331),(1231,463926291654434857),(1232,76775054668777454590017719),(1233,6198790625735268114456),(1234,8560320691627646886052),(1235,14610393306415957008400),(1236,572022030372134943),(1237,831925026319285443900576366608),(1238,1053962173263708200),(1239,4990047236500343923828955613192247),(1240,3246919708542524096529),(1241,572024230804463647),(1242,35738087710761),(1243,27203708975713964217704478),(1244,35738087579673),(1245,49481647349783),(1246,53332220174368),(1247,619044377583409274917980520580),(1248,3837251552646923583513),(1249,468400752277372933),(1250,396351403905458196),(1251,1148544913740472486),(1252,53330676416537),(1253,7859141738349032898713),(1254,9003074083389556687011),(1255,14610172622886114959385),(1256,1148552060566462642),(1257,69823350923296),(1258,425883413369146834369548369936),(1259,31433584114150981452881941),(1260,31435318297265438485454873),(1261,14227808281),(1262,1157550457016320096),(1263,35736879570961),(1264,3246847647099859902472),(1265,14905257468874591666192),(1266,69825297104916),(1267,116560716038185),(1268,3020062725),(1269,1071984270166646947),(1270,69823350825001),(1271,1153061708850094302),(1272,9408663734191557648528),(1273,572022030103961662),(1274,1076430138118160478),(1275,1153061708313116735),(1276,15301681193),(1277,1062977070777917636),(1278,1053965472738410592),(1279,116559775752233),(1280,9408659227293394673689),(1281,123158255738976),(1282,123158255108140),(1283,20272937941219549022894557490112086034),(1284,35667370430758769427734575),(1285,572024229194113079),(1286,1148547112696766647),(1287,1148553160010932422),(1288,1058448727910678691),(1289,1153052362329686097),(1290,75566940623002805772632227),(1291,73752887702700670785831116),(1292,1112512817314111641),(1293,1013427026160492697),(1294,328789163828871193),(1295,55528692809733),(1296,324298208115310596),(1297,122060287697043),(1298,53330676473887),(1299,9003002018649834152084),(1300,9445764404414980137129),(1301,1112518865903722660),(1302,8671001134076987064454),(1303,29017097646578666389569545),(1304,73753182904656193365115084),(1305,14462598670296438546457),(1306,77078097897524392185446578),(1307,1098999269854716100),(1308,1787984582302801971),(1309,1040435979809480854),(1310,8449446546009173213228),(1311,604185469781294710348062105748),(1312,1810554),(1313,1153052362330144913),(1314,314468809833471633321965903888),(1315,1351829),(1316,4501460470879043747865),(1317,26642513945),(1318,9002984002601855434802),(1319,59380608049220),(1320,633902378359595160186630832262),(1321,53330676359185),(1322,126455314186407),(1323,262472608100391528860559532080),(1324,35738289102889),(1325,14610298741271021862988),(1326,1783492529762345038),(1327,819750800968704165),(1328,794715),(1329,3837251556495415623705),(1330,3355762723),(1331,876589),(1332,65288783422205408773832849),(1333,1153061709118496927),(1334,4649079464410648657936),(1335,9445881518896750977135),(1336,128657491853384),(1337,11216075287318893994000),(1338,218259836411922),(1339,57181383196708),(1340,6778806313),(1341,7010605021755530354789),(1342,4353900032388126613551),(1343,1148541614534836422),(1344,119687235224578136406892576),(1345,572022030170857527),(1346,3579064711051554848799),(1347,4021714505177285935108),(1348,9445881521098995540151),(1349,6778478616),(1350,827437),(1351,117111277412505),(1352,6980149293),(1353,876645),(1354,55528088870931),(1355,193137688518112311398983925764),(1356,9408852907918647320733),(1357,828762948696850585),(1358,8523251548799699968166),(1359,534845713757813220527953805444),(1360,3732416504209194652677351039606849),(1361,52781793108013),(1362,9408970007007054176453),(1363,105557411708972),(1364,1022384193541914674),(1365,633902378359595158536289648774),(1366,1148555360443310255),(1367,29017097655594662542688280),(1368,70126146975193350909526149),(1369,572024229798092847),(1370,604186074244222532060219474068),(1371,3246910701343672049672),(1372,1026943868866396205),(1373,9445881521095505477766),(1374,55617340003333672759754888),(1375,9445881518900173562039),(1376,9445804950008987254945),(1377,69826908110942),(1378,163859),(1379,9076626847213796245663),(1380,31435650374687562141933576),(1381,1783492529426800718),(1382,3579091737048036671505),(1383,3579082729848782200849),(1384,122059079737491),(1385,9076640358562769789097),(1386,55617081717386495296479377),(1387,1144042962843959422),(1388,140203706245310),(1389,15435898921),(1390,7121204404911619604625),(1391,92369782382724),(1392,9113736533434378256516),(1393,9408938480159858057399),(1394,119687235161515096971542558),(1395,26642513924),(1396,15302230123),(1397,140204578537530),(1398,75869098223371226418159803),(1399,8191345281055680061597),(1400,9445881513402212679855),(1401,56628540153878),(1402,4685936917165052977193),(1403,9445881507354093289625),(1404,74356059205296692592320662),(1405,218255809880082),(1406,38884564093266932654053281404462186630),(1407,7248552013),(1408,6778789965),(1409,57181383008292),(1410,240188176235921611682650202128),(1411,1783492529158209581),(1412,1099007517265797284),(1413,1099002018902220996),(1414,572024230804963375),(1415,1053967671761666148),(1416,269902968419197926381086457860),(1417,8449401512213265809544),(1418,1941631),(1419,1031445275242692756),(1420,1148553157863170223),(1421,604182749218571719064599896198),(1422,6174646317),(1423,8265100700813488201824),(1424,218255809880089),(1425,1148549307223376006),(1426,26642554905),(1427,14610298741271021961294),(1428,531454995149824019),(1429,2877984834765988306969),(1430,9261319493223376789691),(1431,8781713156152967176329),(1432,4353679326865300561939),(1433,74357940935341590908985522),(1434,604185469892033728732838142157),(1435,1837528577391312941),(1436,572009935274623021),(1437,680091924392255496),(1438,7711207445555250233352),(1439,15053034109838933213229),(1440,869290396399902854),(1441,1053968771273293926),(1442,125358553055273),(1443,1148555359436677303),(1444,1035934027704221740),(1445,1053968221517553861),(1446,1143998427992055934),(1447,140204578537635),(1448,8707894651364685750405),(1449,9408965512754617868478),(1450,1053968221181878363),(1451,77078245480485828236394647),(1452,71335257478450639304687707),(1453,8523251546599669833878),(1454,9408965501206054174854),(1455,896319142197739652),(1456,83566776385560),(1457,86316495093804),(1458,4832313388),(1459,89070643503128),(1460,4686022498752112484391),(1461,980486897386778786308576092185),(1462,436897547668693017),(1463,14610307753418347462734),(1464,77078245480478680806457478),(1465,23575861470594266571153424),(1466,1035930729169338412),(1467,1035914232803573804),(1468,1026907033414615084),(1469,633902378359527602342855835782),(1470,5192928277777118418234261931958406),(1471,14610307748470075277357),(1472,3691356195),(1473,5172606253489038176089293144293533),(1475,32644576203312137807011844),(1476,842259452181970968),(1477,70126146975193350909771939),(1478,1783483733065187404),(1479,9408893445813724422341),(1480,8634085154322931490912),(1481,28109111892680148032569348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472822 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9c09c82010205 0x236c517820c8207 0xc2c38081b104fe 0x27b408186fd0e1a) (w 0x40e37f89a30e1a 0x247c08189010e09 0x40e4d186ff0e1a 0xdaa100c5211155)) (q (w 0x299c4db81d3094a 0x11cc2f388770b9a 0x24445c481d388e2 0x1c342cb87050dfa) (w 0x1bf2480c4f90e26 0x179c2cd491f88fe 0x10fc38185df080e 0x151c1b3459b8e22))) (q (q (w 0x179c2e688fd0c1e 0x2bb420385c68a8f 0x1c045468715099a 0x2e224d1c43f0616) (w 0x268c2e4871510b6 0xc7438282b70bc2 0x166c27c87110a8e 0x1c44480891f0dfa)) (q (w 0x240618e85468b37 0x250a48fc5f91659 0x147c53149a3862a 0x2cb63fd877e94c7) (w 0x2e16025816701fd 0x169a5c4c579157d 0xe342104b958bda 0xcb41d04b97819a)))) (q (q (q (w 0x2e66011895e8743 0x19fa2c0c5f30b01 0x221430780a1032a 0x8c196887f131a) (w 0x28c001467f84ba 0xbfc3078541032e 0xe12e8023110a 0xdda12ec59b0e2d)) (q (w 0x2a7a2cdc0df0f6a 0x166c0884a9f8056 0x10e202fc05f068a 0x234a21cc40f01ba) (w 0x15a2cdc52d1306 0x17bc2d340578396 0x22f24c1c0290556 0x115c2d348bd899a))) (q (q (w 0xf2431f84db1737 0xa442c8a930c02 0x1e6a5cec5ed0556 0x2c0c3aa4b9f88fe) (w 0x2cb40dc85230616 0x17745374ba18372 0x2e7c3168af694df 0x1522440c4a11102)) (q (w 0x8d4488845513ea 0x108443586db1696 0x113c164898b172e 0x114c3b580b90a96) (w 0x23a416586150f36 0x2cb418587551672 0x1e5c44087a30bce 0x1e7c2508b9f0052))))) (q (q (q (q (w 0x17243cd48819742 0x1d543cf8561119e 0x286c4c5889a93eb 0x2e43cd8a19089e) (w 0xc2c3bf879f100e 0xe645cf87070eaa 0x22040d381b113ea 0x2b12440cba10e0e)) (q (w 0x1724286489b8176 0x101c22488328a1b 0x1e7c4fac5c91067 0x2e44b34a199742) (w 0x27cc59c49679432 0x12043ad87a31222 0xa0412a81d712be 0x111c0278a1d0412))) (q (q (w 0x3b417c80290f2e 0xa9c474876b03fe 0x1e5429381b1058a 0x259c3aa81b1165a) (w 0x259e3cd88810942 0x27ce0d582ad0589 0x259c0db80bd0595 0x2b8a440c88113e6)) (q (w 0x1b6c2688967880e 0x2f438380410592 0xab415787f70032 0xb141658a670ed6) (w 0x245c239847111d2 0x17240d880290f2e 0x6c4596879d0f36 0x22045d0879f0eaa)))) (q (q (q (w 0x195c29b85a68033 0x1c1c44d86430fee 0x1e5c20384230896 0x11bc23984710052) (w 0x6dc0d586010172 0xaac2f6880710b2 0x17243ce877f165a 0x2e843cd830b0f3e)) (q (w 0x28d200cc0191102 0x17b43fa48818bb2 0xe5c0f086549433 0x2b2c53a8a48872f) (w 0x29d45254a1b8bce 0x29264ba8b74946b 0xdac1d382470aad 0x1ad436589cf08ea))) (q (q (w 0xf2426c87cd1492 0xdac1418b769493 0x1f3452589a7139e 0x1854524831d064a) (w 0x1e3c19284a11222 0x29263998547063a 0x2b163c7830b0e65 0x22ac2a9876511ae)) (q (w 0x2bde3f1852305b2 0x83409b825f1245 0x1802491c367040e 0xdf2596c603167e) (w 0x17242e0840b118a 0x11bc21387d8918b 0xb2c30183810172 0x17942de85ab117e)))))) (q (q (q (q (q (w 0xb663f1852305b2 0x29c22b86430cad 0x24e232bc1ab036e 0x195c2d385370d4a) (w 0xf2426c82ab100e 0x18040d581b10c06 0x2b1416c80290bca 0x1cca32bc1b10eca)) (q (w 0x14343ec46a596ea 0xb2c15580b90f1e 0x180c2378657058a 0x2d0a16cc2d90bca) (w 0x1fd232bc5fb0bf2 0x203427749398bca 0x14bc2d585bb1272 0x24e615582d90e9a))) (q (q (w 0x14bc2d585bb1669 0x1e3c2fd85f90cae 0xb6616c874d1272 0x23a432bc1a1058d) (w 0xc5c15885d10266 0x2b163e689398bda 0xa418b8a250341 0x7ac56a89f0967f)) (q (w 0x231256ac2f30572 0x2d2a462c409082e 0x2dde211842508ee 0x1f9a5cbc0d11165) (w 0x17b42f3878f0686 0x20de2f78836973f 0x2e862f584710bfd 0x2d2c2a5845316fd)))) (q (q (q (w 0x7a427984ef0cf2 0x28436c82d709a2 0x21cc1638081013e 0x6b43a6852f1612) (w 0x1f342e488e90362 0x1f8a5d1c2a90052 0x203c49e8ba31322 0x1e3c3ec8a2516ea)) (q (w 0x1ef25d1c733158a 0x7c54b4ba58882 0xda41b58141010a 0xb2c0b480fb0202) (w 0x19a200fc2c7055a 0x29c08b80bf0cba 0x14dc29d85a70602 0x11cc23882470d3a))) (q (q (w 0x17b430186011516 0xaac07680290f9a 0x3ee40387fb0046 0x3ea334c3690636) (w 0x3ee3c7866902c6 0x2a2c2d385370995 0x405385ed0c02 0x2b94035865d017e)) (q (w 0xd9c0b1816b0632 0x1fec01180fb06d6 0x1f343c782ab100e 0x1b6207dc0ed0052) (w 0xbcc29786b710e6 0x6f43a687e30997 0xd4c2ee8b750362 0x208c468465d8592))))) (q (q (q (q (w 0x2a343f184cb0e9a 0xd4c2ee830b0eca 0xabc32d801d0592 0xb2c16282ad01da) (w 0x1ccc07d87d90cba 0x2dd207dcba30ef6 0xb2638b87cd07d2 0x2dcc04280f301fd)) (q (w 0xb243c789b907d2 0xda41b582570e66 0x1c5c0b4889b003e 0x1f343f38ba501f6) (w 0x74c5ba40f39746 0x1ccc2cb878f1222 0x1862079c0f30f9a 0x2f44f440fb94a6))) (q (q (w 0xb264ba8b0683a7 0xc343c787650bda 0xc021f4c7cd0612 0xfa438b44cb8556) (w 0xfa607987a10e66 0x2c2230cc0510ef5 0x14451f877b127a 0x3242e484070896)) (q (w 0x22c45a440518a5e 0x19763a683090f1e 0x14607987a100a2 0x19a6203844b0845) (w 0x1ccc3f1805107d1 0x7ac5c540518fb2 0x1b6602c8ab087d3 0x22945a08b1913e1)))) (q (q (q (w 0xa7c317897b0bba 0x23643b248d185de 0x1ccc184830d0f1e 0x14607987a100a2) (w 0x3ce2ed87d314a1 0x1a824f4c30d0e65 0x17bc0014a5194ea 0x19fe2f7867e952f)) (q (w 0x261e5ae8187130d 0x1ccc1848aa30f1d 0x27a402887cd0eca 0x2a8e18e8a9693d3) (w 0x1fec5ce87ff0fc5 0x1f9c3b287cd0c5a 0x1f6402887df1202 0x26123ffc9e90f42))) (q (q (w 0x1f9c5ae82a10fea 0x1be416c852f1492 0x2ac638b80510fbe 0x1ffc55888170fc5) (w 0xaac56285ed0ef6 0x1ffe4f487a10fb2 0x1e3c30085530d49 0x205c5ba46a58ffe)) (q (w 0x1e3c35285a30e66 0x18b40a546a58ffe 0x1a943f18a490fce 0x1f7c4f487a10e2e) (w 0x1d32352c7d900a2 0x19723ffc6a515ee 0x2dd232ec7330d4a 0x2e44194ae58362))))))) (q (q (q (q (q (q (w 0x1f7c3998ae50596 0x20ce352874d00a2 0x1e3c4da89b90c81 0x1e8459289df1066) (w 0x1d3438b87cd0cba 0x1f643ff85c90d4a 0x22ac29087bc8cbb 0xb12352c1bd0aa6)) (q (w 0x1f343dec2ab173a 0xc2c3c747ff80a2 0x1a9635287650ffe 0x2614506855f1685) (w 0x2d743c788030542 0x2ac43f385ed0c5a 0x1f8c16c852f1492 0x1443ef86f90d4a))) (q (q (w 0xbdc17c87d90e2e 0x1ccc4f487a10cba 0xa361468af085b3 0x1f3456d892306d5) (w 0x9fc02882d901da 0x1d343998b750362 0x1ccc5468b748cbb 0x2614591858c8d4b)) (q (w 0x188238bc62d1026 0x11e424885b702ee 0x15642af8b431532 0x1f7c31685f70df2) (w 0x72c3f5417780a2 0x16e451580d9060a 0x126408d8b7102b6 0x1c5c03c806f06ae)))) (q (q (q (w 0x14bc5ba823f02ee 0x17dc32e86a50fc6 0xb6439981830df2 0x27d203cc0510fbe) (w 0x1f7c16c87d90192 0x1d94324873300a2 0x1ccc03c87e70616 0xb64562861880f3)) (q (w 0x1e63ec80790f1e 0x1443ef844f0fb1 0x66c3f340d985b2 0xc541a287d30ef6) (w 0x1be40ff82f506ee 0x1e43d0818f0052 0x46e02887df05b2 0xa7c1bb8b9f0c05))) (q (q (w 0xc1c3b2415b85ea 0x21f442c88190f1e 0x5de03c87a108de 0x11bc0bb815b0e99) (w 0x1f7c31982d9031e 0x56e03c87a100a2 0x2e7c19f811b0f1d 0x1be417a829f06ee)) (q (w 0x56c06c889907fa 0x1e43d0818f0c66 0x46e16c80510fbe 0x22fc3f185c90cd1) (w 0x3643ec84210702 0x1d3416c815b1046 0xbc402f41778236 0x2e406587f90ef6))))) (q (q (q (q (w 0x22641fe811b02ee 0x63c37c863302b6 0x1f7c16c80790f42 0x1463ec80d900a2) (w 0x7a02fc30d0d61 0x178c37240798172 0x2a3c3618b6681b3 0x1b7c01f86ef001e)) (q (w 0x3c00680050db6 0x3641768315067a 0x1b9c15b886d0df6 0x1d4036803d0076) (w 0x2dca06cc6e500ee 0x20144e48319023a 0x1bbc16482ab0266 0xc34374411b8bda))) (q (q (w 0x1b5c16486b10236 0x2d9c21e8017090e 0x2a3c203843f0892 0x1401d800d105e) (w 0x1b9401f86ef001e 0x3436f80d90bda 0x1b5a08dc00f000a 0xb1c05c810b0306)) (q (w 0x1b5c458805e8267 0x1400682ef0dc2 0x17e06c86e5001e 0xbfc09f8b930ff5) (w 0x244405e80bb05fa 0x17b40078b67058e 0x1b5a0adc2ab0052 0x3c002800d0302)))) (q (q (q (w 0x66e2e586d682ef 0x4240078005001a 0xe401d815b02ee 0xb8c18a83490df6) (w 0x1b9401e803b00be 0x1fec120800280bf 0x17bc163888506ce 0x362001c5cd063a)) (q (w 0xaac001405f80be 0x1402f86db0007 0x1bec06c800f001a 0x17e372811b0bba) (w 0x3c002800d0dbd 0x34154813281b3 0xe400780050076 0x1bb208dc43f00be))) (q (q (w 0x3c08d8b67088e 0x11740cd86688237 0x10d42d485db093e 0x36408d8875105e) (w 0x1401d800d087e 0x36603a803f001e 0x108a08dc0b90ff1 0xec203882f0b52)) (q (w 0xc1c11c4133807e 0xc5419186e9060a 0x16e402f8077001e 0xeec37388fd0b66) (w 0x1bec24f808f106e 0x1d4036882f0bb6 0x10d4243805f00ee 0x3436f803f0076)))))) (q (q (q (q (q (w 0x1892036c00f000a 0x174403640758c5e 0x2f450f406d80be 0x2ec532898080ef) (w 0x5840b380fd017a 0x174416a82d704be 0x3400b8b6700be 0x56e06c800f000a)) (q (w 0x17c0ad80f90ff1 0x1fe20adc00f16ce 0x3c5b3815b01de 0x13c4b7415b80be) (w 0x1bdc14b8b1282c3 0x1a8457d8a750dc2 0x2e1c2f484730d62 0x345d086010c0e))) (q (q (w 0xe4377800f000a 0x10f201cc89b007a 0x244424386c50bb6 0x1401d800d0952) (w 0xee06c803f001e 0xc2c36d8b3f0f01 0x17f416486b1061a 0xb1436b803b0072)) (q (w 0x1bb4022880d058e 0x3400b86ef080e 0x3640078b67000a 0x3436f815b00be) (w 0x17c154800f000a 0x1436f806d0896 0x4ca01cc00f001a 0x3400786d708fe)))) (q (q (q (w 0xe201dc039000a 0x46c01d40398892 0x1436f805f0072 0xda2002c00f001a) (w 0x14bc2ca400d826a 0x14a4028400f853e 0xee3f680508073 0x161201ec4f90731)) (q (w 0x1334028403f89f2 0x1b6269805080bf 0x14206cc57900a1 0x142402841338a0e) (w 0x5de285805082b7 0x7f20cdc51100a1 0x13e40fd41fd89f2 0x90627c86ea83f7))) (q (q (w 0x14c216cc5e100a1 0x14ac028435789f2 0x10d629680508733 0x14223cc5df00a1) (w 0x140c02844cd8bb2 0x7ce0f9805089a7 0x14226ac4d500a1 0x15fc02845038ae6)) (q (w 0x14262c180508a0f 0x142285c57b00a1 0x7b402841f583ea 0x1416282805083db) (w 0x142288c4f91045 0x2534028452993d6 0x14b653580508a57 0x142298c8cf00a1))))) (q (q (q (q (w 0x213c02845739476 0x15ee48180508af3 0x142118c23100a1 0x13e452a457f8e8a) (w 0x161642480508b07 0x14204cc09900a1 0x23b402845b3968e 0x177e42f80508bb3)) (q (w 0x1421ebc3d700a1 0x202c02845e196b6 0xa9615280508c33 0x142324c87b00a1) (w 0x244c028465d905a 0xbae17580508d4b 0x1422ccc59900a1 0x234c0284337866e))) (q (q (w 0x1b864ce80508d87 0x142372c89d00a1 0x224402846e7935e 0x1bae5bd80508dd3) (w 0x1142376cb7d00a1 0x1594028445189f2 0x1bbe4e380508acb 0x14237bc88d00a1)) (q (w 0x2204028459b8b36 0xcbe27c832e8df3 0x14237dc8bd00a1 0x2e24028471791f2) (w 0x14654e80508e67 0x189a136c4f904d9 0xb2227cc57d0696 0x2c6c06742c98bce)))) (q (q (q (w 0xee41be85c916ee 0x10744c34745800a 0xb1c15486e315c6 0x2bac05c837d06fe) (w 0xeb41db899308fe 0x1b5c36f80050772 0x1e400b441d8d8a 0x24442378b0b0de2)) (q (w 0x1436f868f06f2 0x18fc22a83b480f3 0x226c35886d71436 0x216c54985511222) (w 0x1e42e486c70c2a 0xeb434783b70772 0x1e600285cd0dbe 0x1b1c2a9893f0eb9))) (q (q (w 0x17a42f5854b0eda 0x180c30380bd034e 0x1b8c47f88e91136 0xde43788ae308de) (w 0x1b7c1be837f0d1e 0xeb41db89930d8a 0x21d21dac0050772 0xdf41bd843f14fe)) (q (w 0x6bc33246e3800a 0x181c16280770bd6 0x226c546887d0c06 0x107400b46659526) (w 0x1a3c05c8807003e 0xe0c2a88a4e883b 0x1a3c35785210c7e 0x1bc42e486c71526)))))))) (q (q (q (q (q (q (q (w 0x1b7c2378079083a 0x2a4c3478b27000a 0x1bc42e486c7146a 0x1b7c2378079083a) (w 0x5a1c1c0051136 0x16a41c18471141e 0x1e4362841d0de2 0x1423786df06f6)) (q (w 0xee440387868707 0x1ac400283ad076e 0x1b1405c86c710b6 0x1b8c36b84210e8a) (w 0x11bc1c1843f10ea 0x1436f80ed06f2 0x1b8c48886c48707 0xed21d6c38301da))) (q (q (w 0x199442c86c70b92 0x1a3c03c88ff0172 0x1e61d683830dbe 0x7c21c1c4290ed1) (w 0xb1c4dc8b990632 0x7c615582c5035a 0x21641228459166d 0x7c21d6c5ed0c02)) (q (w 0xbc401541f19192 0x1f21dac2e901c6 0x1419f407d800a 0xee600287b4867f) (w 0x1f2a20ec0050f8d 0x143e94429800a 0x1b1e00287fc8d1f 0xd12314c0050c51)))) (q (q (q (w 0x143d54345800a 0xdf6002837c8dc7 0xdfa1dbc005076d 0x141bc437f800a) (w 0x1bce00286f286f3 0x1c223a2c0050f49 0x144df4709800a 0x1d7600288128e9b)) (q (w 0x25023b2c0051459 0x14431477b800a 0x1e3e00288468f0f 0x2aea2c2c0050b09) (w 0x145a047a1800a 0xbae00282ea8f4b 0x2bf2378c0050de1 0x1429247ab800a))) (q (q (w 0x1bae00286ea8a4b 0x2aaa376c0050dd9 0x1401b47b5800a 0xe8600283a0806f) (w 0x23123e3c005107d 0x1446847cb800a 0x1600280f28f9b 0x3ce20384790b8d)) (q (w 0x682172c92f05c9 0x37c03e400d801a 0x7cc17988ac8343 0x248a3e9c5b1099a) (w 0x25823ecc36b0362 0x37c17147df857a 0x18432686468fc7 0xd243e6405380a6))))) (q (q (q (q (w 0x191e1a2837680c3 0x166e2cd805b0689 0x1b1c134862906b9 0x18842c68a4302b2) (w 0x23643c5435d8c46 0x36421a835c8c9b 0x117622e89fc86bb 0x2a3a3e6c5dd157d)) (q (w 0x36431047e7807a 0x1fb622580928fd7 0x188a3fec3090e5d 0x2c5a3ffc4cd01b2) (w 0x200e4fe8b4b0906 0x185422a83c90d09 0x23f43078a671222 0x1592342c0290bce))) (q (q (w 0x1d222b2c03900be 0x1f72405c761123a 0xaa42b28813902e 0xa45b486849047) (w 0x75c41187e10bce 0x15f41e989fc8d0b 0x16062be82950b02 0x17cc4ae849d08a1)) (q (w 0x176c002807d0b7a 0x18bc2ed868f0b02 0x13c4017805c800b 0x143f086150a96) (w 0xbd438982d300fe 0xa7c297821d043e 0x26443ee81d70f8a 0xa415489430d0a)))) (q (q (q (w 0xda409a8656800b 0x69c0dd80050f3a 0x1f1416a880b11d2 0x1615487610052) (w 0x1d82169c4d106fd 0xaa44094451923a 0x27445a545818ec2 0x2c2427987df0caf)) (q (w 0xeb42e488a10f16 0x6ec0d686430faa 0xb5c47480a1034e 0x1f142b281d7058e) (w 0x17c29782a90052 0x14c42e487d48d0b 0x23a430081a70a96 0x160434287e10bce))) (q (q (w 0x1a1622887490ec2 0x1f7e2e488dd0cd1 0x202e17a818106ed 0x176c212845f1695) (w 0x244416387e10172 0x1f7c0d3846f1612 0x101c225803d11d2 0x1f7e2e4852f0552)) (q (w 0x1f52409c2630ae1 0x1e2a3efc7490fbe 0xcb43ce87fd8ffa 0x200a411c0050646) (w 0x257439780750936 0xb1c0d380b91612 0x176c2e482a911d2 0x208c3f086590f3a)))))) (q (q (q (q (q (w 0x1a143ea87df0e26 0x11443a485810a5e 0x161668005062a 0x1e9c00b80b10875) (w 0x1e1c2a280570622 0x53c0168ac100fa 0xa7c317897b07d2 0x14bc002877705de)) (q (w 0x152c5ac8b3680af 0x6ec30086431612 0xb2c2d182ad034e 0x2c62e4889b058e) (w 0x53e1a98b8315b1 0x13b420581c5006d 0x156426787a91612 0x200a228c5c90a5e))) (q (q (w 0x2c405c8451029e 0x7c43c582b70e5e 0x177402b879d01d6 0x143bb87610f8a) (w 0x15e29781ff0e26 0x1e2c5b583090f39 0x1cbc47e8b0d048a 0x1554350845508b2)) (q (w 0x179c488861514ce 0x1f144ba80570fc2 0x15e38987610052 0x1d8402b8a8d0fb9) (w 0x2c612f820480af 0x25d416589cf01f2 0x1f1413f836b132a 0x22c43fe414f8362)))) (q (q (q (w 0x1d24389814f0f3a 0x120202bc76100ae 0x2a3c3ea414f856e 0x1ddc02b8205807a) (w 0x9fc3ec4581800a 0xbc4179879d0e92 0x93232cc0ed0f8a 0x6b458846858aa6)) (q (w 0x1fc405184590376 0x216440387fb14ce 0x196421d878b048a 0x10ec32647878f8a) (w 0x38c3dc85210cb2 0x1d2429387868c9b 0x19343ee85850f72 0x1ddc3b0858101c6))) (q (q (w 0x1dda2c0c057000a 0x24543a44205840a 0xbc416c858510ca 0xa402080e3040a) (w 0x1402b85810eee 0x16043f08ab90ec2 0x99c52f40058ec2 0x62e0c58a6880af)) (q (w 0x10cc313803d01b1 0x13540f686ee840b 0x1606191854684cf 0x47c41e842d08d9) (w 0x13441bc8525163e 0x2d2c2dd85c10b86 0x253c27788731722 0x7242978b090ac2))))) (q (q (q (q (w 0x1cbc3ea85c9000a 0x196618580048c9b 0x1f1418587bd0f15 0x1cbc002864d0fba) (w 0x1d8645d878a8c9b 0x10ea1e5c2bb0795 0xc2c397478781b6 0x3416a47a7800a)) (q (w 0xaa401488e9058e 0x1f7e1798786801b 0x25c12888b7043d 0x166c01d40918122) (w 0x7bc45c884a8077 0x280c002421f8f4a 0x8fc50280408b37 0x1e9c3c54041800a))) (q (q (w 0x7541ce899e8f4f 0x13ec537804083ab 0x173c027839d0e26 0x7543bb87fb0f16) (w 0x6e428c84c509ca 0x19343a487dd0f72 0x1e841fd89fc8083 0x19921fdc5f70aea)) (q (w 0xfec3f0860d08aa 0x2a543fb84530bd6 0x16542b48a8f0e26 0x82413b81db0b1a) (w 0x7543bb8041041a 0x1e2c2a585510a9a 0x1fec271838509ca 0x1f142e783570372)))) (q (q (q (w 0x19343a485190faa 0xf43dc87dd098a 0xd5e58f872e8083 0x176c41e808f0dc5) (w 0x10e406e80c30b72 0x1e2a047c44b080e 0x1f841c7898d060e 0x2d2a06ec0050c9a)) (q (w 0x273414a8b4f1276 0xe1635181c70b92 0xe144138575171d 0x15842e489cd0bb6) (w 0x5c06e84d1038e 0x112c3bb888f011e 0x101c0208005151e 0x284a047c03d0faa))) (q (q (w 0x298c1d1856904ee 0x1042b087ad0a02 0x23c389804f000a 0x173c3dc864d0e92) (w 0x17244b88772870b 0x18343f0438f880e 0x20bc24385db0747 0xfee3ea84070dc6)) (q (w 0x117c2e38aa51341 0x2e42f1877b0846 0x34416b80fd0eee 0x13f42d2859f07f6) (w 0x16442ca856909d2 0xe041c683a507da 0x82413b81a7071e 0x1c4c3d6804f14c6))))))) (q (q (q (q (q (q (w 0x142b087b9011e 0x173c3ea84070b92 0x10428e83850726 0x25b2047c64d0e92) (w 0x150c136803f04e2 0x24642e380170b22 0xe943bd80e707da 0xe041c684190eee)) (q (w 0x130c2d2876d05ae 0x101c2e480050ac2 0x8240d38a6304ee 0x10fc06880fd0172) (w 0x13c020851d0b9e 0x19343a4844b0e26 0x9b63ea808f0f72 0x11bc31089110fc1))) (q (q (w 0xe043b688f50b76 0x15a42c883ed074a 0x3f405c826d09fa 0x142b080d1085a) (w 0x69c53182770b92 0x14742e7843f0412 0x112c389804f0082 0x1d243ea808f0f72)) (q (w 0xf4422e426d8c9a 0xe043b688f5099e 0x15842c883ed074a 0x13c3ea85c9000a) (w 0x1ee432687490e26 0x1dec48c83a2871f 0x1ddc3b6838d0832 0x13f441084c30b3e)))) (q (q (q (w 0x3f405c838f0ad2 0x9dc2e480050ac2 0x10fc10481a714c6 0x112c389804f0b9e) (w 0x10f4243808f0f72 0x14741c2839304da 0x101c32687490082 0xf0430243a38faa)) (q (w 0x23ec35483f50786 0x23416380a10046 0x13243b68381074a 0x158426185a50b3e) (w 0x8240d38a63000a 0x13c020851d087e 0x23c3dc844b0e26 0xf0632687490faa))) (q (q (w 0xe3c20d89cd06ad 0xe8c1e084fd0ad2 0x142b0826d087a 0xe141c984070b92) (w 0x8240d38a6304ee 0x10428e85cf087e 0x1ee42258713009e 0x19343a487d5011e)) (q (w 0x1ddc4c687a6811f 0x23c2ed85e30fc2 0x3f409a8654811f 0x24643f0426d8202) (w 0x16541e184e90c2a 0x4c4354841d07ea 0x9b405e895f11f6 0x172400285610f8a))))) (q (q (q (q (w 0xe343bd85e3080e 0x226c1f687770faa 0x22c02283ea8263 0x1c4c44d813100ce) (w 0xe9420c841b0896 0x4c63ea87b90702 0x1db447a84cf1721 0x1fec40381a70172)) (q (w 0x1f542e480050ac2 0x143978131113e 0x38c07e87128263 0x1e2c3f0886d01a2) (w 0x2e423788071222 0x1f542038425146e 0x13443688a3e84db 0x5c39780b9038e))) (q (q (w 0x1c4c06880e701fa 0x1dec01e8a8f105e 0x101c2e48005071a 0x1ddc2f181d70faa) (w 0x77c0ed81e10262 0x19343a4851d011e 0x1724098826d0082 0x76c0ef81d70faa)) (q (w 0x147404781e10eee 0x5e32687490082 0xf40278a8f0e25 0x1ddc3ea80170f72) (w 0x19343a4808f03c2 0xf454787ac802f 0x7843bb80170083 0x1f543268749011e)))) (q (q (q (w 0x23e0ea8854802f 0x1d243bb87b90372 0x176c06e40fd8c9a 0xf43ea844b105e) (w 0x78415482d701a2 0x173c3bb864d0e92 0xf1c1e2860681bb 0x1a4404683a50712)) (q (w 0x6ac12b88fb1312 0x58453180d3036e 0x37438987ad009e 0x250c15482d70282) (w 0x173c3bb81e101fa 0x1ee432687490a3a 0x1d6c1b4828881a7 0x3fc443806900ce))) (q (q (w 0x1a0c4e7828881bb 0x9f40b840fd8112 0x37404480fd00d2 0x2ec57d866f0d06) (w 0x221a034c1ab036e 0x22cc08081351136 0x1f140db81ab00d2 0x1041668005047e)) (q (w 0x13c28e820914c6 0xf40698a8f0e26 0x19343a487b90faa 0x166c595879c80d3) (w 0x34c54787130f8a 0x1a40ef87d5007a 0xb8a098c64d0e92 0x1f84317861b05f2)))))) (q (q (q (q (q (w 0x221c243875b11fa 0x40406880a1087a 0x76c098804501fe 0x1c4c027806903ae) (w 0xb342f18a8f0082 0x101c3dc803d01a6 0x19343a485cf0faa 0x1d842984017802e)) (q (w 0x142e480170ac2 0x5e39786590faa 0x1cbc18588d70f15 0x1f743268749000a) (w 0x294434e4005802e 0x11cc43b89b6802f 0x1c12020c91108e2 0xfe44af40698616))) (q (q (w 0xa0c4de801f017a 0x2dac0b4844506d6 0x201412b8877137a 0x34e0b4844506d6) (w 0x12b2098c32d0dcd 0x2dba0b8c3ef08e6 0x123408e41d59526 0x1afc343828700ce)) (q (w 0x2e3419483a912ea 0x201412b847308e2 0x5a422289bd06d6 0xf0c4ba869c84db) (w 0x12b454086650bd6 0x201413686070c06 0x11140b489bd06d6 0x2a042398a5a84db)))) (q (q (q (w 0xf8c27d4357937a 0x111c4ec438587be 0xe8e2228b6c871f 0xa41c2851b0f65) (w 0xea601482b4870b 0xf42ed8a0f0f81 0x237a1e0c3a90fa2 0x11bc3e085c9080e)) (q (w 0x1f241f083dd094e 0xf7c1cf83810882 0x1ecc220851b07ba 0x169426283c1000a) (w 0x149c1c74385870a 0x12543168204871f 0x38c3b8850f062a 0x11e424a86e301a2))) (q (q (w 0x1f42102c385080e 0x143e08205056a 0xe3c386843f0882 0xf0601483dd07be) (w 0x11bc21080c90e51 0xf841ee844b094e 0x14227820487a3 0xe041d487d107a2)) (q (w 0x1c341e0839f0f82 0xf7c1ee8527071e 0x14ac50c8784840b 0xe1421a829f0612) (w 0xe8c1e8870c871f 0x1f04394838f0f2e 0x110410287430fa2 0x2d2c4d18ad8871f))))) (q (q (q (q (w 0x1bdc0eb87710f82 0x1d0c02f85650ab2 0xe1406c838f040a 0xf741cf43a38fa2) (w 0xe3c1c0844107be 0x17244068530871f 0x1bdc3b882a90f82 0x14843e4805f0746)) (q (w 0x8143a18385071e 0xad601482b50fa2 0x1f44316814b0f81 0x1410287430752) (w 0x72437d414b856a 0x62400242058b92 0xad631880048313 0x121c2c44f0009))) (q (q (w 0x61c002438f8c66 0x60e0c18004830f 0x121d1c47f0009 0x11f400243a98c5a) (w 0xf461fb80048783 0x121eec4b10009 0x124400243e1892a 0xfbe249800487c7)) (q (w 0x121fac4990009 0x125c00243f7896a 0xfee257800487f3 0x121fec3fd0009) (w 0x113400244198966 0x11262248004889b 0x120c7c18f0009 0x123c002444f88ee)))) (q (q (q (w 0x5f60be800488bb 0x120bdc17b0009 0x63400241918322 0x117e2608004831b) (w 0x1223bc4b70009 0x12f4002447d8976 0x123625c800488ff 0x127a002c4bf0009)) (q (w 0x12841ff448f8942 0x1216250848487ff 0x252a248c4a10c69 0x1c43e344938a5e) (w 0x118623d8460892b 0x20da24bc62f09f1 0xbd40c544998baa 0x110e2218b848317))) (q (q (w 0x87a01dc2f50075 0x175409d421f85ea 0x127e1d78b348277 0x582037c06f0dd9) (w 0x4dc44141618a3e 0x4fe2f7813e826f 0x19fa1cbc3df072d 0x142c2c943df8baa)) (q (w 0x1882250c07d0772 0xf844f744af87c2 0x26c23b44b18bb6 0xf0423b409b88fa) (w 0x101c50b44b387a2 0x52e0a587b2896b 0x195a25bc18f0219 0x12e620386f900be))))))))) (q (q (q (q (q (q (q (q (w 0x171a25dc03909e5 0x1192234c46908d6 0x544be446388c6 0x11ae0f9865c88cb) (w 0x73a25ec1f31195 0x117a25fc0070022 0xe409844c187a2 0xcee0a5833a8263)) (q (w 0x23aa271c14b11cd 0x52c33944e58296 0x13e60a5864089d3 0x193a28cc14b0d41) (w 0x52c035451f8296 0x166e0a5865080d7 0x1a9a2dcc14b0c89 0x52c35645d58296))) (q (q (w 0xca60a583288c0b 0x18fa30dc14b1069 0x52c34e462d8296 0x18ce0a589a68c63) (w 0x1a0231ac14b140d 0x52c52b463f8296 0x19160a5895e8c83 0x2b2a326c14b14b9)) (q (w 0x52c336464f8296 0x165e0a585968ca3 0x1f0a0b6c14b02d9 0x52c55746558296) (w 0x19660a588308caf 0xf9a32ec14b12a1 0x52c3f743e78296 0x2060a580808ccb)))) (q (q (q (w 0x273a09cc14b0271 0x52c519466d8296 0x19ce0a58a448cdf 0x1fda33fc14b1671) (w 0x52c59b46818296 0x90e0a582428d23 0xcc234ec14b145d 0x52c5bf43318296)) (q (w 0x7e0a5801e8d43 0x7c207dc14b01f5 0x52c16441f18296 0x1a8e0a58a1a8593) (w 0x24e21d6c14b0759 0x52c49146a78296 0x1ab60a58b728d53 0x1f6235fc14b1659))) (q (q (w 0x52c3de46d18296 0x360a5800c8dcf 0x5a07ec14b01f9 0x52c02040178296) (w 0x1bb60a58b8c8083 0x13e20a5c14b03a9 0xfd44fb41d58c7a 0xea413b841d06ce)) (q (w 0xe1c34985188df3 0x1faa349c473070f 0xe8c39a470d899a 0xf042278ad68e27) (w 0x172458488f68e53 0x6440be84a08e5f 0x119c24744a1871e 0x1c4e38987da8e87))))) (q (q (q (q (w 0x8c425f819f006d 0x224c2ac85f90a92 0x17e602f85031612 0x18ca3a4c5270f6d) (w 0x1d862a389df164a 0x1e243b8c30b0e59 0x1c423bbc31d0ee7 0x1b423b0c79b0ec2)) (q (w 0x1dc43af478584fe 0x3b418e87890f0a 0x1d243cd87610a8e 0x9644d986ac8ec3) (w 0x179c1b383690112 0xf2429a86308f17 0x179c22a86010f2f 0xc7418587888f3b))) (q (q (w 0x8fc3ce872d0c22 0x244426c85e70052 0x1543bb878a8f3b 0x1dde014823f0f3a) (w 0xb1a235c2d908d5 0x136c15785a7014e 0x1d1a3c5c02914ea 0x10743ae875f132a)) (q (w 0x4f4051863a8f3b 0x197429d84cb05fa 0x1dca09ec0230356 0x1f5c2a6826d1516) (w 0x10a23b9c7470a5e 0x16c36f86290576 0x2b54179822500b2 0x26ec26547a18bba)))) (q (q (q (w 0x5c04280ff0a76 0x11c423980bb0cca 0xb1c1b583190636 0x1fcc0b488050c06) (w 0xaac2f687a10e22 0x69c3b987710f12 0x18243a38297047e 0xf8431247718eea)) (q (w 0x17d437a47738bb6 0x18a431089ef0536 0x90a14dc6270bba 0x1e9e1f283690112) (w 0x1eb62b1855b0de9 0xfc3d9c07107fd 0x9e414084e28f73 0x58453181a90366))) (q (q (w 0x120b0c1e1009e 0x96430d400587fa 0x22430789b30a6a 0x179c2e6836906ce) (w 0x1e6c30a86030792 0xc8c07b42798bce 0xc5c04280dc8f7b 0x26e41b486650d06)) (q (w 0x6e40d78a7d14ea 0xb141b580bb017a 0x1b9c3f98169058e 0xa40768515098a) (w 0xc5440247c18556 0x17d438687ff07c6 0x3ec18b87708f87 0x26e41b487fb0fe2)))))) (q (q (q (q (q (w 0xaac0b482c70176 0x242431240fb8ebe 0x1d1c18a83170a5e 0x1fc41e4813d0c6a) (w 0x1fec0d385ed0c06 0xaac4dc889b100e 0xf8c3af87d70ac2 0x17d43e187c101f6)) (q (w 0x9e207dc4530fb6 0x114c1b180fb063a 0x5f40c8807c81f7 0x64620e859082fb) (w 0xa9213cc5cd11f9 0xf8421942a581b2 0xd6c1fa86248c6b 0x290c24e807c86b7))) (q (q (w 0xf5a146c0d9051a 0x164c2b383fd0d1e 0x14ae29580d907a6 0x1c322b3c1ff01d5) (w 0x9c4482477187c6 0x1e22138c4ef0b1a 0x1a4457f47c18d4e 0x1f1e4e487108f8b)) (q (w 0x1f2627683cf0b15 0x263a3e8c1f10e21 0x37c2e185b10c3a 0x17743e8842905e6) (w 0xc5418e81a70fb6 0xf941b387fb0eea 0xa84148875d0ebe 0xf962978277052e)))) (q (q (q (w 0x3e42ba89d30fb5 0xfb41e783a50dea 0x124c514858d0702 0x7c43af80fb0ac2) (w 0xb1c3db852f13b6 0x195c54b40fb8556 0xa418e813f0b2e 0x1a9c3ba413f8556)) (q (w 0x1c4409f87db0f42 0xb1c3fd81a701f6 0x14bc15587b70a36 0x1f6a07dc72d07ca) (w 0x29c5ca413f8b2e 0x1e2415580290cb6 0x1b9c549826c87cb 0x1d1c07d87d70c12))) (q (q (w 0x165c55187da8b2f 0x236401181af07ca 0x1f5c26282c70ff6 0xaac014874701f6) (w 0x19f411540fb8f12 0x11642ab84cb0d92 0x1fc41e4813d074e 0x235c0d585ed10b2)) (q (w 0xb1c4da87fb1032 0x3ee3c482ab01f6 0x27bc115c3f50321 0xff431443e58aea) (w 0x26443eb45978c46 0x11ac338875e8caf 0x1dd430785690eee 0x1d8418e8747001a))))) (q (q (q (q (w 0x19c62f683630052 0xbcc2e1806f0d49 0x3aa037c6f703e6 0x1c441ae87c30f5a) (w 0x1d1c37b806f0b76 0x1642075c4cd06c6 0x26543ce875f0f5a 0x1ffc375831507fa)) (q (w 0xa6a1aec0d90a5a 0x1bd2115c7ad0456 0xd7411585f307a2 0x22c43af829b07c6) (w 0x364353877501d6 0x2d12075c6710fb6 0x1f5a115c28d0072 0xa6c115856111ae))) (q (q (w 0x27fc115c0d90556 0x1d1a037c06f0e8e 0x1d7c11587ad054a 0x1bc38887c303e2) (w 0x3ac09f86a70eea 0x19b4011863c80df 0x201c44d8253032e 0xbf41b383690ff6)) (q (w 0x3ec03740eb8556 0xaec362406f8f12 0xc7c1b340fb8572 0x289452984f904fa) (w 0x31c06086c4827f 0x9c01282ca8457 0x25dc072807c804f 0x21a072c0db0182)))) (q (q (q (w 0x2f442840878c0a 0xe3c41d4253836e 0x29dc51c86ec851b 0xa6e455854d058a) (w 0x3217ec3290915 0x6a431c435d8646 0x6a610182890366 0x1d8a0d9c05f09dd)) (q (w 0xa263cf8731061a 0x12a4253808b02d9 0xa3e14787a48117 0x1c8a245c5350c01) (w 0xf1c1c440198032 0x4d433243898c02 0x14b606888f0826b 0xdf2338c2550cc9))) (q (q (w 0x5ec03e437d8816 0xe3455a417b831a 0x18d233ec5c90396 0x18d622484070bb6) (w 0x153414d878b0c99 0x180c29084730c02 0xee175803a8d4b 0x16401d87e70dbd)) (q (w 0x1cb2175c2bb0572 0xaec2e586d70196 0x87c16e81090572 0xbcc175829f0436) (w 0x172433e86f085bb 0xbcc1b783b285d7 0xbcc54d436f85ba 0xd2445243b385ba))))))) (q (q (q (q (q (q (w 0xb761b782dd13e2 0x1f210fc28f043d 0xa3e06f82df114a 0xb7e3c7836d0fc5) (w 0xecc0f7836f051d 0x16c10a8646851f 0xecc10f836f05e6 0x10044c1878886db)) (q (w 0xf43f387d7098a 0x89429782e1062a 0xdb414f8377067a 0xdbc10f83b3051e) (w 0x1f6a10fc2f30076 0xb7401d821f0fce 0x16c1a282e2843f 0xa3e10f82f30422))) (q (q (w 0xbcc42587a50211 0xee3f3803a85bb 0x1f6a170c2f31195 0x1d7c3eb806110b6) (w 0x87c36f81c3038a 0xcc07182dc80c3 0xec17080610067 0x1f8a030c21f0426)) (q (w 0xb7c43341c3868e 0x67610f82f3033a 0x1cb2019c033043d 0x1b7c06d82dd0182) (w 0x1840ce803b0066 0xee1fe845e8067 0xce01980e3051d 0x16a41a88b090475)))) (q (q (q (w 0xa5c06f8ac705c6 0x25b41f482650eba 0xbcc15c81eb038a 0x2b8406180b680c3) (w 0x85456381530b6e 0xaec02c82f30eba 0x7bc03e419d81b6 0xbcc0ce8153043a)) (q (w 0x48c397419d80b6 0x674477869f0b6a 0x16c17980c3107a 0x1abc3db80db0576) (w 0xbfa091c05900c2 0xd3c3c182ab0bde 0x20f408a815300fa 0xb8c18a87b70186))) (q (q (w 0x27c43df81230422 0x16c35782bb01b6 0x48e03082f300b2 0x1f43c187df0929) (w 0x88c0d381ef0ff6 0x4240a4875d044a 0x173c17980c3107a 0x36c15d85130246)) (q (w 0x1edc28d85150f76 0x187439341238a36 0x1b643ae829101be 0x1eec03081230d5e) (w 0xbcc289851b0a2a 0x1fec54b88068247 0x6761458abc8293 0x16720f5c8070f05))))) (q (q (q (q (w 0x3044634211862a 0x84417342138172 0x36c15d82f30bba 0x12545a681088423) (w 0x84c10842158b9e 0xbcc02d82150f0e 0x7bc072421181b6 0xaec1798a9b081e)) (q (w 0xaec10889f10e6a 0x1b141158aa08423 0x1cd407185e310ae 0x10ec094421385e6) (w 0x2b440a984670e86 0x38c20780e5016e 0x3961798093089a 0xbcc02c804d021d))) (q (q (w 0x392026c03301c6 0x198c0f781f3007a 0x13436d82bb1196 0x178c07188570066) (w 0x304391404d85e6 0x1c8a060c04d0066 0x13406086db018e 0x178c07188570066)) (q (w 0x1874396404d85e6 0x198c42b86df0183 0xbcc17181ef0bc6 0x31e07185e10fce) (w 0x23040c682db0299 0x178c07182f30056 0x442094c44d018e 0x256a0a6c05b031a)))) (q (q (q (w 0x54e03e8159007a 0x2a6c0f781f3029a 0xbcc226812905d2 0x7ca094c0c701c6) (w 0xba454d81ef02a6 0xbcc088802b00b6 0x132015c0c701c6 0xac0ae831506d2)) (q (w 0x7bc060402b818e 0x215c2de874d1536 0x103c2f182f301c6 0xac22585c50b5e) (w 0x72c02a82128223 0x7bc1ac82690436 0x31c02682f301da 0x30402c802b0896))) (q (q (w 0x38c015844b05e6 0x25dc05c88068057 0x1b5c21d86290f02 0x215c01583b7091e) (w 0x10f40ac812905e6 0x31c07185e30222 0x1344f282108057 0x44421e8487062a)) (q (w 0x2e40f980e30bc6 0xbcc46581ef01ca 0xae01580c70576 0x232c1bd84350131) (w 0x215c015803d03e6 0xae17980e30bc6 0x1efa026c25f06cd 0x62418840598a4e)))))) (q (q (q (q (q (w 0x1124417409986ee 0xdda072c0e70183 0x4a61c7811182fa 0x1012088c2b50221) (w 0xe1425b40ab8156 0x54e1d487fe829b 0xcea0e5c3a90ee5 0x95c02782850eb6)) (q (w 0x846015873683df 0xab41578027150d 0x84e1628a771156 0xf2c03985790129) (w 0xbcc16c839903e6 0x14bc439871c80e7 0x1c74062835e812b 0x25403c830f0ebe))) (q (q (w 0x1c043aa87370ebe 0x102439740958422 0x25426881c515c6 0x172418787370a5e) (w 0x299204ac7670ebe 0x85644d88e5055a 0x178c577896b084d 0x2e43068487080e)) (q (w 0xa4238801f0f2e 0x1d7c2e484d9056e 0x2444237871d0bce 0xc3c10887010c2a) (w 0x149210dc755012a 0x178c22485c709a2 0x86c10fc5c9080e 0x25438e891108de)))) (q (q (q (w 0x86e18782b70ebe 0x10244fd84511695 0x13b2115c52f0b6e 0x152c10d85bb123e) (w 0x14bc3af85c90c2a 0x25618780950e6e 0x25410dc4470eb1 0x79a04ac2110e02)) (q (w 0x86c380423b84c2 0x8ec27f421b8422 0x1a5c33b839509f6 0x6fc0d7889b0c72) (w 0x1454223802910aa 0xe8c38e423b898a 0x98c12c836684cb 0x21459d82ec84b3))) (q (q (w 0xdac1b48287062a 0xc3c15b87550cda 0x1a0c10d82110e02 0x54e2fb815284d3) (w 0x372145c449146d 0x11404285a7055a 0x19b431984c506d6 0x183458688fd0ade)) (q (w 0x154423a845508ae 0x179c30a89110d46 0x1b3c35a86831526 0x376014889b146a) (w 0x7ca12cc2590ae1 0x132147c1d712f2 0x13626284fd14fa 0x13437480d916ad))))) (q (q (q (q (w 0x964147886d04d2 0x1b3c54985210e6e 0x1774014889b146a 0x3743b385f706a6) (w 0x2543b1821b0eb2 0xb343aa82110e02 0x2adc1b44095861e 0x1e4c13e80fd0c8a)) (q (w 0x111c0278a1d055a 0x277c10982c5004e 0x1d5429181b9117e 0x148c43440dd812a) (w 0x37606e80950423 0x3f210dc9df0c89 0xda41b38b2504fa 0x13f4261896684d3))) (q (q (w 0x1ccc3e6851d0ad2 0xadc24081d70bba 0x11cc1f98a84851f 0x2a0413e81ef0d5a) (w 0xea422281691392 0x1aac3198767051e 0xb3413489df164a 0x7fc07682f90052)) (q (w 0x3743b185c9012a 0xa3e17d87550ebe 0xc644ef8b2509f1 0xa3c3a982690636) (w 0x19a204ac0950eaa 0x1c04134c71d0192 0x37404a87630b92 0x1f9c298428f88de)))) (q (q (q (w 0x181c162854b034e 0x172404a870110fa 0x1d7c14780dd0ec6 0x17d424d8624812b) (w 0x25431785dd0692 0x216422b801681bb 0x15342d380a70ff6 0xaac01482c70c02)) (q (w 0xa3e3a980178bda 0x18bc3ff84c50612 0x265c148c71d077e 0x172442987630aea) (w 0x25431783490b56 0x2541a4829085b7 0xa442fb828e8523 0x2a22147c4c5077e))) (q (q (w 0x5a148c62f0be6 0x1d4c37b873714f2 0xa3c2d987330b76 0xefc04a862f0bba) (w 0x2e42378ab4802f 0x1fec4038859034e 0xb76184871c851f 0xa3c3a942df812a)) (q (w 0x1d8c5a5855f05be 0xa444cb82db002e 0x5e3af80dd012a 0x189206ec54b051d) (w 0x49c432815506e6 0x17741a4830502a2 0xae450a4151856e 0x216423788de8523)))))))) (q (q (q (q (q (q (w 0xadc3588753071a 0xa9c2e282bb0572 0x157c27a42db8b92 0x8d40cf8b4b132e) (w 0x5c30a876685bf 0xb8e293875885c3 0x1fec3a9891f01e5 0xe429884ed034e)) (q (w 0x3f2173c5c900be 0x3fc05e80bb0c7a 0x77c17680d11166 0x287410481d703b6) (w 0x178c3808447009e 0x1fea07ec0951292 0x2ec0ea42fb9642 0x11244598443017a))) (q (q (w 0x121c176843301a2 0x75c0ed81df028a 0x14d427e860f0c1a 0x101c2f380290a6e) (w 0xf0c1d241d58bc6 0x2aa427a41db878e 0x2bec5a587930806 0x3f43d481a7036e)) (q (w 0x114c36582fb0ea6 0x7540ed86310aae 0x2a3c3808447009e 0x1d6401e84070bc6) (w 0x152c17185e70052 0xb6c17385c909b2 0x25207ec54b0e6e 0x1fec38e87530612)))) (q (q (q (w 0x1d9c3af80fd12ca 0x1d8a07ec2e1002e 0x2164352846f05d6 0x1c7418480cd0ea6) (w 0x2620eac6b1012a 0x7541c7812915a6 0xbbc2f186630d6e 0x3f44208759012a)) (q (w 0xd8c2f382e10a96 0x5c3b380950ebe 0xaac01481488133 0x1d4c18a876701fb) (w 0x5c04c8095067a 0x25616e8752802f 0x20a204cc5271381 0x1c72094c5d10a3a))) (q (q (w 0x17b43a941498306 0x76e1598b3083ab 0x77e00e80230411 0xace2f485eb0a31) (w 0x1fea16dc05f0975 0x5c3a882a907be 0xb862ed80c085bb 0x10d410e852b05ed)) (q (w 0x25940768a011082 0x65405085650cb6 0x1d444a1850f03ae 0xea401181a7002e) (w 0x2594215871685c7 0x16ac2de898b1232 0x1ffc31385bb0b7e 0x133406c82e3062a))))) (q (q (q (q (w 0xb8e1d480b90ebe 0x1d7c224898b0ee5 0x34417042e78172 0xf417383150a1e) (w 0x1d7c1d183a905c6 0x188a171c0170ea2 0xc542b48b0912ba 0x13f439b85c90a5e)) (q (w 0x6640d587631286 0x1d442e881af032a 0x13f20ccc1a7002e 0x1bb430084c70a6a) (w 0x18f407781710566 0x8c0ed88f10cb6 0x146c15485d1058a 0x1a9418481d485cf))) (q (q (w 0x2ec50086370eaa 0x75639b8023002e 0x17f42ea86550951 0x169c2f584e10aa2) (w 0x202c3aa84c505d7 0x38424383150eba 0x143c3b18ae90702 0x1724210882f104e)) (q (w 0x19a422580a1014e 0x1cdc0ea87010cb6 0x66417381e103ca 0x1d7c01e851b0bb6) (w 0xb1417180230172 0x5c3a885d10552 0x10ac38641998eb2 0x1bbc2f2817710d6)))) (q (q (q (w 0x1d8c4b286a5086a 0x5de06c87590aca 0x179448c86a50ec5 0x16ec2df85ab0b7a) (w 0x75c4a183150ffe 0x1d7c0cc84cd02ee 0xaa416282e30172 0x5de3ac80170ea2)) (q (w 0x2c244ae8b530e5d 0x13342e4803900be 0x13a40a5419981b2 0x6bc3528a750bd6) (w 0x6643b1894715d2 0x8c0ed8943062a 0xaa42e882c70ebe 0x52e0d380170ea2))) (q (q (w 0x3640ccc3e10c4d 0xf417041d58752 0x23c418a80d103aa 0x75600b87511286) (w 0x11040a582e7058d 0x1d44154875f03aa 0x265a0a5c1af002e 0x27bc06c84b3052a)) (q (w 0xf42ed83e10752 0x10fc1f085db104e 0x9920eac75f0882 0x32438e42658882) (w 0xb8e1c78754852b 0x108c2d489070646 0x7543b385e7052a 0x110421f80170ea2)))))) (q (q (q (q (q (w 0x99420384470e02 0x2594047819a85cf 0xbd421881f90e6e 0x49c39f810b0466) (w 0x15a40038009005e 0xf3c30689970722 0x117c243845d07f2 0xc8c3aa818f08fa)) (q (w 0xe844838753062a 0x16c42d485c90ec6 0x262c211886b0842 0x7543b385e7052a) (w 0x10fc00b87510ba2 0x101c22387010882 0x1d52047c26505ce 0xf840c787671506))) (q (q (w 0x174423b845f090e 0xb8a085c0170ea2 0xf843b385e71416 0x49e00b8751090e) (w 0x42c09381490919 0x49e06c862a8217 0x5263b385e70d49 0xf42878315024d)) (q (w 0x101c371882701a2 0xbaa093c0170ea2 0x167c2d0800d04be 0x2a4c352814b0eaa) (w 0x49c243862f14ee 0x16a42e8898b0292 0x148414a84230552 0x101c225808f0ec6)))) (q (q (q (w 0x1d9a093c0170ea2 0xb1c1ae871d02ee 0x5c3a882a90eaa 0x1f40c587368293) (w 0x1d4424e8aad127e 0x4bc38e414b802e 0x52c247817902aa 0x134c2ca414b8292)) (q (w 0x38401e83b90b22 0x5240a586e3104e 0x108c2d4810b024e 0xf541e782951316) (w 0x112c20383810062 0x52e1d7808f0ec6 0x112c0a582950841 0xe8411987528297))) (q (q (w 0xc54149857704ea 0x1d9c0a4899703ae 0x1174478850f00fa 0x34407083e107ee) (w 0xe7c1c9882f0866 0x101c08583ed07fa 0x5c3a885d10b52 0x12d414a84210702)) (q (w 0x23c3b185210296 0x24fc39b40e18896 0x5c3a8811305ea 0x42c0c0871c8217) (w 0xbc07081270292 0xa5421083810722 0x23c3b1844b0296 0xbc2e48268805f))))) (q (w 0x3860bb871c805f 0x1592085c5b1144d 0x12e405a86b10346 0x176c236840d007a) (w 0x172400b802f0936 0x2d62fa8409071a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8523358267),(2,9445732883614561083488),(5,128657491853445),(6,4362584119),(7,9445795941159391469737),(9,128657491853459),(10,128657491853475),(11,12282331180),(12,12885426217),(15,436897546728841236),(16,153135582879563789),(19,565253),(20,119),(21,12282306713),(22,8560158545546373832856),(23,8117526753721100869676),(24,15302434957),(25,106115154387097),(26,9003002018649834406021),(27,108312969625746),(28,15638241382),(29,9445723876415306342496),(30,1630311),(31,1144045712696524903),(32,572010483352477741),(34,396356901530705925),(35,102814874542227),(38,35667370430758769629077551),(40,7010605022307299934310),(41,22972247011919756517253124),(42,1026937271796375576),(43,819752450236145829),(44,139646433304617),(46,83572548509828),(47,15369789542),(48,8560320675132556468377),(52,779209057398898712),(53,222654191878160),(54,15772442726),(55,140751716958273),(57,8449451059505949515878),(58,9408965512753543913662),(59,55528692850693),(60,729663412841750553),(61,100067035119783),(62,11678236816),(64,29318849409574664082276370),(67,4649079464413601824814),(69,240188780772721978633261137944),(71,959361284603191340),(72,39216972533969624207014347936112083089),(73,7969822202791223042196),(74,106114415280172),(76,328785315336847385),(77,9445732885817342435424),(78,9445804952208547651729),(85,218259098591255),(88,2324505951910792298504),(90,5172581491968169374356376337850412),(96,1108002619610284128),(99,104465886945433),(105,572010483352444953),(108,17114718310),(110,9003042549396071620667),(112,77380661285700340979957781),(114,9076757459849662586976),(117,549474892828336153),(121,9224471039422963794022),(123,400856105125077017),(125,1144014922679615614),(126,69823149596716),(129,6198790625733120417816),(131,1053962173800874181),(133,990910679572963476),(136,77076142299430157857177696),(140,218256078159876),(141,1220663),(142,436900846807425041),(145,824251650809864295),(148,495452590436704297),(152,609135718670080378317069312055),(153,9076870068534930620518),(154,14811038588914364720537616),(155,572022027553349663),(156,3542202739855123136536),(157,571991241227755547),(158,2474723869777703116789721506029589),(159,1783478783115190313),(161,436899747295649815),(164,9445723863221971648556),(166,64382421166437909583265888),(167,1148520721666203814),(168,631424985942919568204039012498),(169,1148522371134308448),(173,9076870068534930358374),(176,257522660704686531363129729047),(182,2361390425161636970512),(183,584377823914875376269286883422),(184,436897547534540832),(189,95668317397088),(190,106114550341728),(193,88521223381088),(195,88521223315552),(196,106113677893728),(197,7969862727489610219665),(198,88520954880096),(199,106113677860960),(200,9445804952206936744094),(204,1153061708312854624),(206,55617339998828973620756616),(208,824254399589310608),(212,534974393573084163096935488125231522005008),(217,9003074085041038721126),(218,6778363945),(225,7121271975399778410649),(229,140204511314016),(232,125355869667493),(233,3020103685),(234,1148512468952752172),(237,531454995149791251),(238,531457195314110505),(239,468396903785209861),(245,12482838548),(246,92919941062758),(247,20937125966416439450017518172783321113),(248,35738087694361),(249,100616656707686),(250,100616522457190),(251,3542139679013033197592),(252,819750800968704162),(253,783718705347706983),(254,819750800901554279),(256,59380406493220),(258,8707894644215175782502),(264,6778331160),(265,57181383229476),(266,1992455547536340623364),(267,69823350923290),(269,19646741853858783801057284),(271,619039238763389834739907272800),(272,70124486700667224745771140),(276,571991241496305699),(277,71335072925431611939766441),(280,129205167038566),(285,31133566498237344433635353),(286,53330676506655),(288,100067035111527),(289,2398355985198087471120),(290,3959791642),(294,59380540940333),(297,30239321432069),(300,1648386740300103745),(302,5608382211641445982232),(307,140199075274854),(310,4649056941465984630809),(312,5192925805827967506366335093629092),(316,8523595838),(324,125351036977196),(325,1098999269653250144),(326,8781713156154108223584),(327,9003074083390697799739),(328,75566940623002805772673187),(333,3837377684225365975076),(334,8375812720143709257879),(338,9445881513398253199462),(345,26576117836),(346,141304358510688),(356,69825498292249),(359,2109588495269298967992738181750792),(360,34088551759894),(361,125909316288644),(364,16577388646),(365,1099004216314462310),(366,774688958855872533),(367,40546099102853962429409323903584854060),(368,1148535016256618592),(370,4990064553454429348398346990993526),(372,972878136839708804),(382,3911142141423495249950),(404,220459195646028),(407,77075920906967278381351015),(408,302093036734698111710867800108),(411,609136625364764877852272533606),(413,38083487868852574695440400),(415,106115691405456),(416,9371810715761507786807),(427,119687567288489461315674144),(429,77380661420849018107584608),(430,8523358263),(440,77682560577619534917451926),(442,224852409786389),(444,108312768168068),(445,109412279795844),(446,117112149655684),(447,124805442584708),(449,100059450884140),(450,119311307055200),(451,3911115109379162546180),(452,1459233356188786692),(455,17248559200),(456,125358017388676),(458,21878079559),(459,175801389738258238195053510672),(460,128108473950310),(464,7969939265591181795383),(465,121510330343520),(468,17249067104),(469,26642808903),(470,27380899885),(474,7969862735187936542873),(475,120407396073604),(476,12953460894),(478,75566940623005555088785586),(480,121510330736736),(488,14027432032),(489,1153052362061488304),(491,1153061708111528038),(492,1026913084218056728),(493,468429889335492632),(494,141302211256416),(496,17114587232),(497,140202699612256),(498,633902378211976196341974278240),(499,32040113293503725050454061),(500,70126146975197199670255779),(501,1784985752922640011843846539378692),(503,122610244640864),(506,140202699120736),(508,14966579296),(509,122610379268192),(510,14026940512),(511,114912656490593),(520,75566940623001157109244051),(524,122610110832736),(526,11879686302),(528,990910679573102740),(532,74355948493304303560368272),(538,15637749862),(540,1108004268877750419),(541,1148520721666203798),(548,14564368480),(550,14563876960),(551,121510733455456),(558,14967070816),(559,9445723876418527690848),(560,999919528095211677),(561,9076897086833958805682),(562,8634058123376567058597),(564,9076897086833690034331),(565,1071982617677865062),(572,2023526),(574,9445732885817342558304),(575,9445732885816805687392),(578,995415378107793505),(581,8188190827),(582,8191345279406278180960),(583,1144036915529629793),(584,141304291393633),(585,125907236135081),(587,140202632290479),(588,69825297080375),(591,73753109117679898526916813),(592,8560226105037402456160),(599,9445881521099734106208),(600,140754603040864),(601,9445732883618118344800),(606,828762948092715110),(607,94569275629715),(608,9445723876418326364256),(613,67074169061402),(614,17114783846),(618,15235047526),(625,16624427273292065200537604),(626,3800475185030400983044),(627,55530505183273),(628,2211045117288815011800500217724932),(632,1062977070777794724),(635,3020234772),(636,217706389553168),(641,16040943718),(642,131404995551334),(643,140203773485158),(644,140203772993638),(645,16040452198),(646,9261296970277437530260),(647,4161200150),(648,11275149415),(651,4353895527687310065702),(652,217710416576588),(655,213858098855952),(658,73752592536779443454361757),(660,1071984266945257574),(662,10133889062),(664,1099008066819752038),(670,4501537039771236974642),(674,131403183644834),(675,69825834000446),(686,1067479020399337619),(690,140203101831270),(691,9408794335282215788569),(695,1648378493627318318),(697,855784545454309478),(700,74357387276285060783947878),(701,842268249416818790),(703,4990076946455274525821426648367206),(704,69825834000439),(705,94019519832167),(706,8449433037409784873062),(707,12483739699),(708,1148538865956905117),(715,633902378359595186577259028576),(716,828762947690086502),(717,215507366297616),(729,1148555356886458470),(732,224853215133712),(746,224307486343244),(747,495452590638030889),(748,75566313294082264026914918),(751,9003074085041038983270),(764,73753146011168043328405606),(770,216061149134924),(777,69826371108926),(778,1040492),(780,1099004214770999398),(781,3911115109377417396240),(787,1153061708313116862),(790,477434343301267532),(792,4021867644610805334060),(793,1783495275789672464),(794,140202028351584),(795,30224768984008544149979140),(796,216056316706820),(797,3320567072149536391172),(798,218255339962372),(799,29318849486141356111101968),(800,32040113293503725050454064),(801,224852409729028),(802,1697253593662961614852),(804,8449437548707738624102),(805,1841990940970098692),(806,217711490449505),(807,217711490408545),(808,3541982045879048273936),(809,219908366032914),(810,1842025578270933025),(811,125358553096237),(812,29319771881897334705340461),(813,153135582879563780),(814,4021867639112307384357),(815,3350805),(817,1107989974287310995),(818,1807988108998335512592),(819,3219739),(820,1098999269652897940),(821,3350811),(822,1783461189653897241),(823,1765446791144415257),(824,1807979099599990407184),(825,38387305887873854989656080),(826,3252517),(828,3252519),(829,4949452701291341560548644437032984),(831,69825431552045),(832,3911115109376611991556),(834,6913040429),(836,3350833),(838,26642554900),(839,140200686117008),(840,224307687669805),(841,32040113307022220983836676),(844,3252551),(846,3542058614219740479497),(847,57430765657765662059315344),(848,1783484832576913453),(850,67076988084297),(851,4362559543),(852,257520544789322773185970839576),(854,1807988108997664382992),(856,774708206148550700),(863,224308560142381),(864,756693807639068712),(865,7010591510958326489190),(867,140200551866512),(872,31435613377602877854654488),(874,73753109104164151171391636),(875,89070912028804),(876,70126146975193350909665413),(878,729666712316706840),(879,116559105376388),(880,9076870068531105128550),(881,122060287918230),(882,1108014716520284262),(883,6778781755),(886,217710416633932),(888,73752592523240602864861316),(889,8117526761969183522948),(890,128657491919052),(891,1148542162075721830),(892,9408911431621575180353),(893,9003074083387744747622),(900,986391133604241540),(902,1153061709118423142),(903,8560230603689764896913),(905,139652808818784),(914,125355601133605),(916,9371999953267587006560),(917,128657491853468),(919,8560320698775345209508),(930,120409074065540),(932,14227939369),(939,7859155233203050152083),(941,396351403905458184),(942,11879653534),(946,1058471818124632210),(950,8707894651364685938852),(952,9445881521097921052768),(953,1153061709118160992),(957,108314177724548),(962,3837355148632962441240),(965,1787996129591074853),(969,26642636804),(971,4095668131704727093292),(972,1144000625470939156),(978,106114550341785),(979,2398355985198423097384),(980,74357608907455764484284594),(981,4746650890291373614996738452693138),(983,139646433173529),(984,139648178307161),(985,114912656744545),(986,77380661420849018376011920),(988,76775608143153411220365409),(990,572006085306015769),(992,116560715325495),(994,1837521980321538093),(995,954846690396348464),(996,633899053370824349284533289165),(997,69218862436267560658968708),(998,1153061708312830135),(999,48380659310597),(1001,9408942960117233688678),(1007,9408681751338846199955),(1011,117110270533735),(1012,4058752127206357917737),(1014,7859141738348965732500),(1016,884795),(1017,116558433886297),(1018,1941626),(1020,450580),(1021,483364),(1023,1153061709118160998),(1024,56631627194409),(1026,53330676531225),(1027,483348),(1028,6778404905),(1030,1351730),(1031,35737819275309),(1032,463904850171019305),(1033,1648386740300103743),(1034,100065759404086),(1035,6778404909),(1036,3355811881),(1037,70125409069397757016703121),(1038,1941725),(1039,128099816112168),(1040,4058752127205888016406),(1042,9003002018649833939091),(1043,1108007568621084870),(1045,100065961246871),(1047,1108004269884752022),(1052,122606016749714),(1057,1148539965267394710),(1058,9003002020299303198868),(1062,8818075149170713051174),(1064,3691282452),(1066,56631627382820),(1068,753723),(1069,8523653165),(1070,8191345281055680061594),(1072,1031425481348817032),(1075,8560118009301034098824),(1077,1022438076189417620),(1078,1148520721598955670),(1079,9445777926760882086064),(1080,2415992837),(1081,8560320691625230835845),(1084,73752592523266994365243539),(1086,753715),(1087,69822948237334),(1092,59380540940324),(1093,619044377583661507287331586230),(1095,8449581680390569140357),(1098,9408839397670125191322),(1099,69823350923288),(1101,204819),(1104,8560320698775009304709),(1105,73752924596188818204934349),(1107,2787928028211416319570259757664395228337070226),(1108,884835),(1109,59380608049188),(1111,73752334138230727549067410),(1112,3959791657),(1114,539807145985594446414204797064),(1117,1351739),(1119,57181383196713),(1121,3246955742287815188500),(1124,35737148006417),(1126,463906499706937385),(1130,1148538314791772307),(1131,6778478633),(1133,35737148137504),(1135,9003002017000365522994),(1136,531485236082286662),(1137,139650460008468),(1140,450596),(1144,3691298838),(1145,999917877820907673),(1150,69826907979838),(1151,753684),(1152,69825834000443),(1157,9445602264933326987424),(1158,9445602264933259878560),(1159,1053962173263577112),(1160,1040476),(1163,6174384169),(1165,837753096594858008),(1166,3691356201),(1167,1130529414847176891),(1168,12953501747),(1170,869294794915364909),(1171,125355600224293),(1172,866596112242180293896524005406),(1173,12953501732),(1174,1144000625471078444),(1176,1220644),(1177,139650930270334),(1178,9003069581441411424420),(1179,1108007568620593299),(1182,1351735),(1183,6778445865),(1185,4161200166),(1186,56629010030633),(1188,106115422937241),(1191,1044961020786090148),(1193,75566940623001156505100451),(1194,842267698854887468),(1195,1153061708850094270),(1196,1810491),(1201,698235057715132394369278263314),(1204,9224227823599723126931),(1205,619044377030187124733630783666),(1209,1148548761762881719),(1210,26642587673),(1215,9113754549483296104617),(1221,1130524467246309524),(1222,69822948237350),(1224,6778445869),(1226,35738289020969),(1227,1053962173263740972),(1228,83021651206199),(1229,1053962173263904832),(1234,8560320691627646886052),(1236,572022030372134943),(1237,831925026319285443900576366608),(1238,1053962173263708200),(1240,3246919708542524096529),(1242,35738087710761),(1244,35738087579673),(1245,49481647349783),(1249,468400752277372933),(1250,396351403905458196),(1252,53330676416537),(1253,7859141738349032898713),(1254,9003074083389556687011),(1257,69823350923296),(1258,425883413369146834369548369936),(1259,31433584114150981452881941),(1261,14227808281),(1262,1157550457016320096),(1263,35736879570961),(1264,3246847647099859902472),(1265,14905257468874591666192),(1267,116560716038185),(1270,69823350825001),(1272,9408663734191557648528),(1273,335907),(1276,15301681193),(1280,9408659227293394673689),(1284,35667370430758769427734575),(1285,572024229194113079),(1288,1058448727910678691),(1291,73752887702700670785831116),(1296,324298208115310596),(1297,122060287697043),(1298,53330676473887),(1300,9445764404414980137129),(1304,73753182904656193365115084),(1306,218259836313618),(1307,1098999269854716100),(1310,8449446546009173213228),(1312,1810554),(1315,1351829),(1317,26642513945),(1318,9002984002601855434802),(1321,53330676359185),(1324,35738289102889),(1327,819750800968704165),(1328,794715),(1329,3800358068347996520473),(1331,876589),(1332,65288783422205408773832849),(1334,4649079464410648657936),(1336,128657491853384),(1337,11216075287318893994000),(1338,218259836411922),(1339,57181383196708),(1341,7010605021755530354789),(1342,4353900032388126613551),(1344,119687235224578136406892576),(1350,827437),(1351,117111277412505),(1352,6980149293),(1353,876645),(1359,65288783417701809146478736),(1363,105557411708972),(1366,1148555360443310255),(1369,572024229798092847),(1377,69826908110942),(1380,31435650374687562141933576),(1382,3579091737048036671505),(1383,3579082729848782200849),(1384,122059079737491),(1387,1144042962843959422),(1390,7121204404911619604625),(1391,92369782382724),(1393,9408938480159858057399),(1395,26642513924),(1396,15302230123),(1397,140204578537530),(1398,75869098223371226418159803),(1401,56628540153878),(1402,4685936917165052977193),(1404,74356059205296692592320662),(1405,218255809880082),(1408,6778789965),(1409,57181383008292),(1410,240188176235921611682650202128),(1412,1099007517265797284),(1414,572024230804963375),(1415,1053967671761666148),(1418,1941631),(1419,1031445275242692756),(1422,6174646317),(1426,26642554905),(1428,531454995149824019),(1431,8781713156152967176329),(1433,74357940935341590908985522),(1438,7711207445555250233352),(1445,1053968221517553861),(1448,8707894651364685750405),(1450,1053968221181878363),(1455,896319142197739652),(1456,83566776385560),(1457,86316495093804),(1458,4832313388),(1468,1026907033414615084),(1472,3691356195),(1483,680083678659026964),(1485,4501537032623471943730),(1488,7248552027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472822 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4c07ec32d01f9 0x49e00b87510e8a 0x10f401e805f0261 0x21fc24c80d1090e) (w 0x4c600b87510bce 0x180c30087970c19 0x1344384885d090e 0x4c43a9891f0b8e)) (q (w 0x5c3a885d10bce 0x49c22985c909b2 0xe3420480b50ece 0x1b8c415885c824f) (w 0x4c6204844908ba 0xcd42b583f113a9 0x23f4586860d0956 0x5c438e8461090e))) (q (q (w 0x1d9c2f384530ba2 0x52e00b8751011e 0x52c0b489550e39 0x5c01787010262) (w 0x5c07e87508263 0x3f4098875281fb 0x2d409384790ece 0xd743aa40b59696)) (q (w 0x5c3a8871d0612 0x134415e85c681fb 0x33406286b1024f 0x172420385db084e) (w 0x3f43b385f7016a 0x1fd414740fd8e3a 0x2d4098c5ed0b92 0x1a9205ac0fd0ea6)))) (q (q (q (w 0x34428740fd8bda 0x141c31541098212 0x4ae003812a8297 0x5de00b86a70ea1) (w 0xb4424380d10dc5 0x5e60f0832315ea 0x1c720cdc53f0a79 0xeec3ac80b508f6)) (q (w 0x8ce22087588347 0x1db20d1c1a30ebd 0x1ac2132c4cf101a 0xb7c132838d008e) (w 0x15d426785490e02 0x5c44cb848502d2 0x17942f58631077e 0x180c2a585390ece))) (q (q (w 0x1d4c303891110fa 0x17240d184d902ee 0x11e23787590ebe 0x1d9c5928a010e6d) (w 0x5c440286ed0646 0xbc299870102d2 0x1d443ac8047016a 0x11e119875f002e)) (q (w 0x1d4205ac3a90961 0x108a0bbc0170236 0x5dc0d1c4070892 0x1d7c2e480470746) (w 0x22409a40478e3a 0x143c1b3836904aa 0x11c3b1893f1286 0x5de00b8751026b))))) (q (q (q (q (w 0xc843b1893f0cc9 0x1d440238177063e 0xbc3ac4233802e 0x1cdc500802f8e02) (w 0xc8c3b38233050a 0x1d7c00b875102ee 0x11bc25683a284ab 0xd94119808d04aa)) (q (w 0x8ce0bb875f0e3a 0x190433783a3005d 0x181c2f585510c0a 0x1d7c38e87630c06) (w 0x11c5748177063e 0x5c3a8823306d6 0xd8c1d48148805f 0x1d440bb83230ece))) (q (q (w 0x526017846f002e 0x52423984710c81 0x11c5748233005e 0x1d62017c0170ea2) (w 0x4d2017c02f03aa 0x1d4401787670646 0x2e6c28c402f802e 0xb14488878b09b6)) (q (w 0x179c30a854d0aa2 0x1fe416e8094808f 0x5c3a8802f0eaa 0x1d5442c8094826b) (w 0x18bc070846f005e 0x4d43b3802f0eaa 0x1d443ac808f0ff2 0xa4200bc75f002e)))) (q (q (q (w 0x6ec31d402f8bc6 0x26a416280a908b6 0x21fc17f82290c22 0x23e2f782a90052) (w 0x43a04ac8b10f11 0xffa054c10d15be 0x6ec162409d813a 0x1a8430081190b46)) (q (w 0x43e22483a081c3 0x282209ac25f03cd 0x1154255414984c6 0x66c3024177895a) (w 0x1bfc54787468337 0x8a6224882683ab 0x56a087c407021d 0x8ce2a2823704d6))) (q (q (w 0xf9211bc3ab09f1 0xc1c00b42558ab6 0x15d42cb825484cb 0x9a614c801684ab) (w 0x9ae25e81f30afd 0x2c7213ac94f002d 0x203c32c828f88e6 0xb9214cca61052b)) (q (w 0x11ac16c81f30c92 0xb7632486c285a3 0x25c0fec86703f9 0xb7e1ff870f00e2) (w 0x5a171c59307a6 0xf3402941c98392 0x6e124824b0036 0x1afc2f587c50c81)))))) (q (q (q (q (q (w 0x13e44388ae680a7 0xdac0b18a530362 0x149c00d424b84fe 0x97c12d81b1040e) (w 0x9fc4e48a5306ce 0x247419d401b8496 0x58c52983671162 0x14a0b1c27f06d6)) (q (w 0x4c1bd405394ce 0x5a125c0150016 0xfbc1dc41c7838e 0xe3c250859508fe) (w 0x4ec09b814684b7 0x4de24483350286 0x238209dc52f12fd 0x1d142e341438b9e))) (q (q (w 0x97e2b08016828f 0x2d82172c5e30451 0x154c2e680470556 0x290451b42e78c2a) (w 0x2c22175c5c9087e 0x39c48786dd038a 0x178c413882f08ba 0xe2c385803d0882)) (q (w 0x14bc2e4843f071a 0x243c23d86fc85db 0x1c0c17682ea85f7 0x1c5412e871106ba) (w 0x28da173c5e705ce 0x1ea438242eb887e 0x1174308890f063a 0x1dec2f18827090e)))) (q (q (q (w 0x110420381790e06 0xe341c5870b007a 0x1c44488846f05d6 0x1bfc2e685e7087e) (w 0x21520bcc25d05ce 0x145a175c71507b2 0x40c10982ed8736 0x1c5428e85cd09be)) (q (w 0xb9c0bc82eb0dfe 0x22fa0bcc61504ba 0x6e4081821305da 0x14740bc85c90e2a) (w 0x1c442e682e70dfe 0x2d54340410384ba 0xb2c0d381bb1612 0x293405c82af055a))) (q (q (w 0x5e62e4841f0846 0x1c44115852f0892 0x299c2f3860308de 0x15542a5885b0e2a) (w 0x225c38282b70c2a 0x69c4e6867a8457 0x149c1d286a90702 0x179c301846f0e16)) (q (w 0x216c38a85c90a96 0x7dc37e827f0e22 0x236c30a869d064e 0x101c081899513da) (w 0x40e388822b0dfe 0xc8c505880f0271 0x40e2f381030e06 0x179c55983250a8d))))) (q (q (q (q (w 0x173409c861083ef 0x1a618e80688273 0x179c0fb86fd0272 0xdaa081c103002e) (w 0x179c02086bf0caa 0x14d4561404183ee 0xdac0b584a50ce6 0x4e623985cd06ce)) (q (w 0x17341b284a50c21 0x5ac034836882d7 0x1bf402080170272 0x40c53086030c2a) (w 0xf8438640698bce 0x157c3e441038752 0x4f2115c03902d7 0xc5c3d3413d88e6))) (q (q (w 0xaec2e3425d8562 0x1a438342e786fa 0xbb60ed865a85d7 0x132432d42ff83be) (w 0xb1c050812903be 0xaa40f0851d15e6 0xb3c12b84e28143 0x3be07880ef03be)) (q (w 0x3c653189c31441 0x115431a860d0fc9 0x167c31887d708e2 0x8da183c3c9098e) (w 0x95c18381610502 0xe4c301860101e2 0x14042cf84c901aa 0x4a42eb87e91042)))) (q (q (q (w 0x78428e85d11652 0x1ac4f142378142 0x190c34a83888503 0x23446183a503be) (w 0x230a183c04f0112 0xc1c077828106ca 0x3540f0851d02c2 0x77c4f040ef84ae)) (q (w 0x1a6c31c85b90086 0x35407783950d2e 0x14740f080f104ae 0x121c30687b08087) (w 0x10fc20386e305c2 0x13241c9804313b6 0x14043f480d10b3e 0x174459488210252))) (q (q (w 0x8dc26c81e10a3a 0x136402140d58142 0x13243f4859f046e 0x11142808b290252) (w 0x208405085d101aa 0x20ba021c1e10a3a 0x112c2ed80d5807a 0x76c57d864c81df)) (q (w 0x7842e887f9058a 0x4a4263859f0b4a 0x4a649484aa81e3 0x10e02180ed0141) (w 0x5a050c3170681 0xad40cc41df8616 0x176c1f084368333 0x1e6c11bc4070892))))))) (q (q (q (q (q (q (w 0xc5446685690332 0xac416b80d11022 0x58400b419983c2 0x1cd428e87bf061a) (w 0x10c0cc87190142 0x20440f082d7131a 0xbb2050c5d10562 0x201c3fd81b70356)) (q (w 0x78405080ed02c3 0x47416740a18ba2 0x18bc00c41998092 0x15044b14281919a) (w 0x29b433383a70be2 0xcac15881990b36 0x82434381a88333 0x3d4035859b0416))) (q (q (w 0x121c0cc80f582ce 0x2ca422282810c4e 0x77446680430ad2 0xcac18a82d7131a) (w 0x78405082b11022 0x82a0d4c5d10a3a 0x20e0b680830112 0x5820b6c30d002d)) (q (w 0x6a40b0c1e10ba2 0x78428e80f48353 0x11cc055819a81eb 0x12b40bb86bd0d76) (w 0x23416740ab8252 0x17fc29a8a6d0092 0x3d40cc80ab0946 0x1c6459484450bda)))) (q (q (q (w 0x77446680430352 0x204419582d7131a 0x14740f080a10562 0x3b40b040a18ba2) (w 0xac39e40a18142 0x197c05f40ab8ed6 0x3d628a8212817f 0xe542f580870285)) (q (w 0x76c34c878b03ca 0x154432d80470dda 0x2a4c0df81af0552 0xa4220844501ea) (w 0x13845d08692810f 0x131454980870c0e 0x110407a81bf0a2a 0x9841318942810f))) (q (q (w 0x209401a837881eb 0x4a62258407146e 0x192a047c32d011d 0x201c1d681ad0376) (w 0x1a440704161858a 0xb1c0d680bb06ea 0x5de15482c514c2 0x5820ccc3cf0bbd)) (q (w 0x116431641618556 0x180c2a78555048a 0x210a0cdc5ed0fe2 0x46415941a98892) (w 0x176c25741dd8aaa 0x82611f830e83cb 0x5a130c23f0625 0x93c00b4263852e))))) (q (q (q (q (w 0x7360e68016849f 0x5a140c563002d 0x8fc18842978ab6 0x74611f81d0859f) (w 0x8e2128c251002d 0x8fc0e74239847e 0x8b61168016839f 0x5a117c22f002d)) (q (w 0x218400b406380c6 0xb8620e801685af 0x5a176c765002d 0x269400b43078c32) (w 0xc363d580168617 0x5a187c493002d 0x8fc5004311926a 0xc6e51480168627))) (q (q (w 0x5a191c55d002d 0x15ec00b42318462 0xcae3e58016864b 0x12fa102c205002d) (w 0x8fc232432d847e 0x2460488016867b 0x5a1a0c23f0acd 0x1be400b42a5854a)) (q (w 0xd1e5a88016868b 0x5a0c8c191002d 0x8fc119419d833a 0x8fe12a80168467) (w 0x1b7200bc13b002d 0x2e009800b00f2 0x2c22032c06504a1 0x8bc2a440798a5e)))) (q (q (q (w 0x343b4413b89ae 0xda42c380890486 0x8fc18a86c706ce 0x16441fe85f30c46) (w 0x8be2ba8345052e 0xe5a005c0150015 0xda407f875b13be 0x13f4337839d042a)) (q (w 0x964223804d0286 0x18e4367865b0426 0x9c15680a50f26 0x23a442a82cb058a) (w 0xa428a8a93098a 0x204c09a84fc802b 0x29f40448a72804f 0x9c026c36706d2))) (q (q (w 0x18e434186cf0cee 0x145401482af0f26 0x6e40d781bf098a 0x1454262804c8113) (w 0x29c329404d8052 0x29e29d84ca814b 0x83209ac1fd0445 0x2441ff41438036)) (q (w 0x724185825f0636 0x1954029409184c6 0x1d5c092896a80a7 0xaca092c91f057e) (w 0x28d40fec64f1602 0x4f43f842239136 0x17b43fd880710b2 0x94653082438556)))))) (q (q (q (q (q (w 0x1cd43738a8d1259 0x9660b6873484ab 0x4044e2804b0cc9 0x68a025c2571186) (w 0x2e439a81018746 0xdac1b4804b0567 0x1efc3d782590f46 0x96612a87e50b92)) (q (w 0xafe2e482b31389 0xafc19d8b810c89 0xa0c13d8369008a 0x1efc3d7836b03e2) (w 0x11612c82550fca 0x11602289330f45 0xaca12cc3d110dd 0x1e4415582c70b92))) (q (q (w 0x1f6c12a87e5008a 0x6c41328790808b 0x1fea159c2cb100e 0x1fc42f68859027a) (w 0x774326413d8556 0xafe0708a670232 0x2f409e879104ca 0x26aa1a7c89b0566)) (q (w 0x4fc239814503de 0x94458284f90d56 0x201413e8285164a 0x29841a787a306d6) (w 0xd5a09fc0450f5e 0xffa1a7ca670232 0x97c1c582711036 0xd3c18781c90636)))) (q (q (q (w 0x1f9405e85c90a5e 0x88c00f849104ee 0x1d3c1b1836b100a 0x11444d813f0fb6) (w 0x464376413f8f5e 0x1efc0b8816d14ce 0x226c09f87a30f9e 0x1163d780450e6a)) (q (w 0x4661be84490a49 0x1fe409fc0b90345 0x5c63ed85c90e26 0xa2c22f83811679) (w 0x17ec47142718892 0x2d2c0d1821f0172 0xdfa10fc7350b92 0x13cc2e084d110f2))) (q (q (w 0x17243898079043e 0x1cd43ed887301f6 0x3ee0b8877d0a5e 0x21cc07d81c50231) (w 0x1f6c2e487130a5e 0x17240d140fb8e6a 0x46405c87988233 0x1c4c39a80fb0e9e)) (q (w 0x9543f240fb8fb6 0xc243c840fb81f6 0x1e8c0b681610233 0x11407d873502d2) (w 0x3ee3d9858e808b 0x181c2f4865d0589 0xd6a0b8c60310fa 0xf440c8421f8bba))))) (q (q (q (q (w 0x17d439583f50502 0x3643ff83d70c4e 0x15bc30641918752 0x19cc03584550da6) (w 0x17340fb8911064e 0xd7439a406b8bce 0xc74075425584ce 0x115430640eb8bde)) (q (w 0x19fc48885e706a3 0x3ac39083250082 0x1cd4014802b0dfa 0x1c7c294856904ce) (w 0x3ae21a872304aa 0x172412ac25f0a61 0x1fec39881a704cf 0xc9639688b111ae))) (q (q (w 0x23a4133c2670e49 0x8b40d281f50e3e 0x1c8415e84d50e5a 0x8b6075871b064a) (w 0xbe412480ed0041 0x7d40d28051044e 0x247415783150e3e 0x13dc40c827f132a)) (q (w 0x13540c9822d0362 0x1c6c1928721057a 0x229a010c72301d6 0x15cc16c833d0bf6) (w 0x17e418a871f093e 0x265448e85c90072 0x1354008872d03a2 0x1c6c1928721057a)))) (q (q (q (w 0x840cf872301d6 0x67e224842080a3 0x2e414d838108de 0x84c2738a7710fa) (w 0x1cc416282cb0a46 0x840d38051038e 0x86075871b0e5a 0x7415780f90cb5)) (q (w 0x13dc40c88db041a 0x7fc133401d8362 0x51a028c1a70e5a 0x1cd42f28721099a) (w 0xdf430a86010fe2 0x2284185854b0e56 0x17c1cc82050622 0x3ae010872d0b92))) (q (q (w 0x19e453a81e903b5 0x15bc1a884e881f3 0x179c0fb86151222 0xd4c0a941478052) (w 0x2a4c11181470e6a 0x29d436781bf035e 0x87417986fd1136 0x7cc0d3843504c6)) (q (w 0x88c37341478e36 0xbcc37e81470e42 0x98c12a821d0e62 0x69c39181f3086a) (w 0x7f20d2c0510e36 0xc7c0d7819101f2 0x3439a8731062a 0x69c014858101d6)))))))) (q (q (q (q (q (q (q (w 0x1c8c3fc80510e36 0x3e60d2871f01d7 0x1bdc39089010e69 0x1cc4075871f028e) (w 0x1c6c07c85ad0b92 0x146391872d00a2 0x152c2e3834706f9 0x2e4300846f0a1a)) (q (w 0xb2c15385a310fa 0x1cb42e4805f058a 0x1fec39084790042 0x1484393402180a2) (w 0x3e61c0819e81d7 0x1cb41098a770d4a 0x11bc16580b90b46 0x1cc407582c510fa))) (q (q (w 0x8613080510042 0x13e2028c9f30039 0x51e32880eb92ea 0xdac00f80bd069d) (w 0x226c0b4844506d2 0x14613f80508323 0x14b20cfc03d0c69 0x1c8431b812503c6)) (q (w 0x13441bf86a7013e 0x13bc1c680230b82 0xc3c00b88e90ff2 0x1364010825f0a5e) (w 0x7fc391872d0b92 0x4920d2c2610392 0x1cd2092c72d01ce 0x494390800311aa)))) (q (q (q (w 0xe342e084d106fe 0xf400b84ef1696 0x97c2978079061e 0x1c8c39685c90042) (w 0x69438f82610392 0x1fe40f082fe802f 0xbfc4ef84e2824b 0x2bcc18f81ab036e)) (q (w 0x1fe447481e1001a 0x1ab20d2c51d0b9e 0x1f9c37e41d182be 0x9f414281d103c7) (w 0x984396836906ce 0x5c38d81a50e3e 0x1cb20f4c7230042 0x25ca106c71f0fce))) (q (q (w 0xa4441c81fb0afa 0x160c18284070cc6 0x1cd42fb85dd029e 0x1bf417c8b250c66) (w 0x1c6c39685c90042 0x83418a82b70e46 0x1c8c01081a50e3e 0x53e00b871b03d2)) (q (w 0x1cb40a789df03c5 0x5c38d81a50e3e 0x3ba0a7c7230042 0x26e410d40ef81c6) (w 0x1fec0db81ab136a 0x6dc07786fc836f 0x53c39080030e6a 0x1cb401081a50e3e))))) (q (q (q (q (w 0x5e39180170e36 0x1054209830d019d 0x102c19582ed0816 0xd1c403872115c6) (w 0x3be05c872d0b92 0x864278841b01a9 0x93c21d886d065e 0x1cb44b480af015a)) (q (w 0x23fa056c3530bba 0x7c22440af88de 0x1bf40578035087e 0x1c8405686d70196) (w 0x16ec2e084d1100e 0x1cb42e4802101de 0x5c05c82610e46 0x183c5298632815b))) (q (q (w 0x155c1d3853508ea 0xf2434686b50d96 0xf414e882e8197 0x32c38d830f0836) (w 0x2bc30a85e71222 0x842e785b509a2 0x984391872d09b2 0x2be39a80170172)) (q (w 0x32c277852f0e35 0x179c48882cb034e 0x136401085cf0c2a 0x984391872d0b92) (w 0x2bc39a80170172 0x9e422a8796815f 0x32e30a85e70c1e 0x5a056c0ad015d)))) (q (q (q (w 0x97c056871f0236 0x19b44d8401784c2 0x137c0dc823b015b 0x13431981f70c02) (w 0x2241578a750d06 0xb2c1638a930b46 0x5c39887230ff2 0x31c37e40af8042)) (q (w 0x1a0c0268315015e 0x1c7c157872514ea 0x843fc82c70596 0x2be39180170e62) (w 0x3e442a40c78172 0x11bc22b85a70586 0x173c39685eb0c06 0x5c3988021098a))) (q (q (w 0xc543b940d5815e 0x179402683a901df 0x180c3448735002a 0x154431685d51222) (w 0x1cc43918a930042 0x3e606380d5002e 0x138430383c50c59 0x131428a80d501f2)) (q (w 0x1cc454980c70042 0x112c21040d5802e 0x145439684e10702 0x5c3988021098a) (w 0x46e3c5821281f3 0x11bc07c85fd0d4a 0x1bf40fe80210a2a 0x3e600b87310446)))))) (q (q (q (q (q (w 0x21c256808d0c7d 0x52401386550c82 0xb140dc81af009a 0x1b3407c891110fa) (w 0x19e42ea86050d12 0x3540fe8a611602 0x1c8c06380af1526 0x8426285150b9e)) (q (w 0xafa00bc0170e62 0x382010c89b03a6 0x49c09486fd1136 0x1cd42f2846f0bb6) (w 0x185430086070e42 0x101c53085c90fe2 0xfb400740278e5a 0x121c0b884a70e36))) (q (q (w 0x17f439083430c4a 0x15542a585e50bda 0x542026c0170c5e 0x5dc213871f12d2) (w 0x4a424d86fd1696 0x49c4ab86250472 0x1cb420385c90686 0x5c2ed8aad0c5e)) (q (w 0x2d2c0984087859e 0x17dc2fa85f30e42 0x134301846f010e 0x9c530872d0bb6) (w 0x14bc346871a809b 0x112c33481790172 0x299c2e482c90dfa 0x11bc2f3872d080e)))) (q (q (q (w 0x146402687351222 0x298453380270aaa 0x9c2208726804f 0x9c1328016804f) (w 0x1341288720809b 0x29c33a864c809b 0x17b400080a30382 0xca2000c0230fe2)) (q (w 0x65427e80a50a6a 0x427286370b4e 0xaac53080230792 0x201c3fd87f110b2) (w 0x81428d87210bda 0x9c26c872d0e36 0x9c12f804d0e4e 0x6013801704ca))) (q (q (w 0x5c167834302a5 0xaa416281a704aa 0x439685c90e3e 0x9e00b85b30052) (w 0x18043908b4b01b9 0x17942fb85f50be6 0x9e39685c9004e 0x1fc40d3854b0a61)) (q (w 0x1c8439685c90ff6 0xa342fc8b4a809b 0x183401c85690bbe 0x99433f845308aa) (w 0x244430a854b009a 0x5c01387350bce 0xa4000872d0b92 0x171c2f18920804f))))) (q (q (q (q (w 0x101c2248303149a 0x183426785690a92 0x247c22984551696 0x172400b82cf0cfe) (w 0x24442f380290002 0x13639686150a96 0x994390813f100d 0x1cb42e48017009a)) (q (w 0x244423780290002 0x1724488846f0516 0x13601480010e5a 0x1cb4026819f0e69) (w 0x601380290002 0xfd4313880101b1 0x9a414f83b90e36 0xd2431780010e62))) (q (q (w 0x1c943fd4027802e 0x4442fb82ef0e42 0xd24000849700ea 0xf8401385dd002e) (w 0x189c0cf80d8804f 0xf8400b862f0e5a 0xb540688236809b 0xc541a187210562)) (q (w 0x9c38f85d1009a 0x1cc2013c0170e5a 0x13613280010d0a 0x1f3438f899104c9) (w 0x5c31780010e62 0x18043c581fc80eb 0x1c84043c7fb0bda 0x43988075014b)))) (q (q (q (w 0x13400b4075804e 0x9c052807501b2 0x11a013c0010e62 0x1cd4026c5cd0556) (w 0x1d60008731004e 0x1cc400b885b04c9 0x1c8401387350002 0x11438c400180ea)) (q (w 0x9e0c48000802f 0xe8c1c2810b0125 0x1d617882b30172 0x4159813d0231) (w 0x1c643ed807514c2 0x1df43d18001008a 0xab402c801c80eb 0x7603a827f1032))) (q (q (w 0x16600080c90201 0x24b203ac7db0b92 0x1d6000807504a2 0x3b403a82110fc9) (w 0x200ec017003a 0x16c0d0407582da 0x2960bd8113021a 0x2053c1830001)) (q (w 0x77c00040af8746 0x34620385d8818f 0x1d3c022802b0e31 0x19200ec77d003a) (w 0x5b412f830b0482 0x75c0ed82bf060e 0x1b64112821d00b6 0x298416682f5053e))))))) (q (q (q (q (q (q (w 0x69c29782c70046 0x17241548029058a 0x1163f2801d0fb6 0xc2c18d87b90b19) (w 0x14bc183826304be 0x124414a85c900f2 0x69c3ed80450f46 0xaa43f28a61058a)) (q (w 0xa6400e4045803a 0x4353892c80cb 0x196032801d01ab 0x14843c88a9104c9) (w 0x1943d187bf01fa 0x16c0844045808a 0x326064800080cb 0x37600e899100e9))) (q (q (w 0x9bc0ab833f06c1 0x2e410e810d0316 0xb3416287f9034e 0x14bc17a801d0552) (w 0xa7c1bb80dd0fca 0x211456b40dd85ea 0x744c880d481c3 0x1ca426080e081ab)) (q (w 0x1f943ed85c900f2 0x1fe40d380b901aa 0xaa406e87a3058a 0x1f6a06ec045003a) (w 0x29c02280dd070a 0x3543d140dd808a 0x35606e8045071e 0xe141d180790da9)))) (q (q (q (w 0x3543f287db0b92 0xaa416281a7008a 0x400e87f90172 0x149c0928254808b) (w 0x69c48e80ed0052 0x172415482c50356 0x1d3c00e893f0fca 0x763ed87bf008a)) (q (w 0x76442889d711e1 0x7400b40458356 0x761be8524802f 0x35623780c90841) (w 0x5a06ec3090001 0x36c05440e18ee2 0x6600c873c8153 0x184a07cc2990ee9))) (q (q (w 0x2c342b6859f0292 0x182c4a2408b8116 0x22e09b80f10116 0x1b82078c06f0f35) (w 0x61c22f410188f2 0x2bc0d1410987fa 0x141c0f2410d8172 0x142431341118be6)) (q (w 0x26c23e868f02fa 0xf04538409b856a 0xf4088809b089e 0xad41f089db0c6a) (w 0x26e2238445087e 0x4462e483c11145 0x15a42c785130425 0xa042f385cd0c1a))))) (q (q (q (q (w 0x137c11d411390b6 0x5bc0dc84350c02 0xf4408981b90e82 0x216c3de82e10502) (w 0x276c20381110f76 0x17341fc8487087e 0x11141f080170bce 0xe3c013845e8227)) (q (w 0x10fc22283c107a2 0x274c3c1411993b6 0x1ebc0ae885b03be 0xf44259848d0752) (w 0x4443dd83c10002 0x10fc4ed8407088a 0x44608c87950226 0x10fc089c5250001))) (q (q (w 0x208cc9db080e 0x85c3ca40cd819a 0x40c00b881702da 0x409087830556) (w 0x11b41148115007a 0x178c203844508ba 0x4642e487bb0b56 0x1345b1411593b6)) (q (w 0x4642e487bb10b6 0x111405a411993b6 0x5c08c8000816b 0x44408a8a71016a) (w 0x201c5468b62816b 0xe4421080b9019e 0x4444ed843f09b2 0x2d4004801101da)))) (q (q (q (w 0x43448f81ea8013 0x1eec2e4802f083e 0x101c222843f0012 0x3da004c0b513b6) (w 0x29c42f9814b062a 0x1e5401e882b112a 0x176c1f086350352 0x276c20384450136)) (q (w 0x3b400488150222 0x26e2e8810e8023 0x1fe205ac0470f75 0xaa405a85c9021a) (w 0x20542e889db088a 0x4400b80ed0012 0x2622289db015e 0x1dba008c1810001))) (q (q (w 0x24043c140b58a4e 0xd1c3bd80f3123e 0x172400b825f0bbe 0x17ec53840cf80be) (w 0xadc2fc80f3093e 0x17c0ff88b10f06 0x149c28980cf0b92 0x149c3dd87490a3a)) (q (w 0x11ec00040cf8a46 0x2d42c0801681ef 0x2cca05ac51d019e 0x1fd429840cf856e) (w 0x1fec1848782821f 0x1724000810f034e 0x14744fc87490f2a 0x5c2f380b50a4e)))))) (q (q (q (q (q (w 0x1ee03d8548816b 0x15e02b80fb14bd 0x1f41f7844908f9 0x2d2c227825b07fa) (w 0x177c285850302fa 0x288a07dc38f0b92 0x11a423180b70836 0x162a088c0e7080e)) (q (w 0x3743c6409d813a 0x4661f08016822b 0x154426d8b9b0c59 0x48654986030c02) (w 0x4960d781b909d1 0xf14270852116c5 0x17ac09286070c5a 0xb1403b81210b3e))) (q (q (w 0x2a4c546889b0dce 0xf444d640778052 0xa9411783450b22 0xea404484cd01b2) (w 0xaa45498a8d0c12 0x168c30081b90a96 0x9e405686328113 0x1154044801703ee)) (q (w 0xb0c51a84e908a6 0x2a3444d81b9037e 0x180443e82ad1526 0x2141f540898b46) (w 0x28d4322866d06d6 0x7dc16580bd1136 0x161a056c279064e 0x2bac005823f0462)))) (q (q (q (w 0x3641a2859107a2 0x5c00a83a9099a 0x18b42298455015a 0x18042a585510112) (w 0xab415482ab10fa 0x2a4c54680ed0b46 0x5403b8000802b 0x262238008802b)) (q (w 0x1ab200ac223002a 0xe9c2ab407781d6 0xea400b408988ea 0x15426c80ca815b) (w 0x17bc301831d0b9a 0x19941b340eb8f12 0xda40fb816502be 0x279c0758789063a))) (q (q (w 0x1e22092c0eb01da 0xd9c18e8131818e 0x180c09c867e826f 0xac3a341398bce) (w 0x4e453086d1027f 0x179c3008069026e 0x4e613f813e826f 0x4dc09c80c701d5)) (q (w 0xd743ba40eb80d2 0x48c2c240eb81d6 0x9dc36c86df01b6 0x1dd4179806106ce) (w 0x2d43a3851306ba 0x48c16e40db8c12 0x1dd417980db062a 0x182405a874706ba))))) (q (q (q (q (w 0xda2034c06901d6 0x277c592866d0c66 0x57c0a340b583ee 0x180c1b480cb01b7) (w 0x222075c5e70b9a 0x147c4ba86b30d92 0xf2407583270c66 0x2262f386010c06)) (q (w 0x40ef88c900d1 0x5941b4831d0f12 0x36c1b440eb80d2 0x25d431940db80d2) (w 0x49206dc06901b6 0x36e07580db018e 0x179c2e680cb0c05 0x40ef806e8197))) (q (q (w 0xd8c06d849101a6 0x1a60fb80690c12 0x1a43eb801500a9 0x1a600a87d680ab) (w 0x4c2037c1df0f11 0xac3ba40d38d4e 0x1a6034871101a6 0x1d1c3eb88d700dd)) (q (w 0x1c42034c00100d2 0x15400b802b0682 0x195c03440d380d2 0x1d1a069c0d30eea) (w 0x1a43eb80d3036a 0x34e0d8814280d3 0x81a06dc3a901e1 0x9dc10787470a4e)))) (q (q (q (w 0x1edc0d383cf0b1e 0x157c0eb81b30bbe 0x1bd430b85650072 0x17cc2fb85f501e2) (w 0x15400b83630b56 0x157c29840eb80d2 0x3c60348207034e 0x97c01c81990b1d)) (q (w 0x48e034827704fe 0x15400b81d70ac9 0x149c09180f100d2 0x36606c801681e3) (w 0x1624000412380aa 0x181c37a878908de 0x28c42a585590fe2 0x5c09180f10072))) (q (q (w 0x1edc034805f00aa 0x203c029836a81e3 0xa0c31f894280a7 0x1bdc0eb877500a6) (w 0x15400b8565060e 0x1a4078874700be 0x3ac02a80170206 0xd043e9871080a7)) (q (w 0x1a9c3ba8055002e 0x142029c0530f12 0x23a2028c7b70a4e 0x76c4078a250102) (w 0x159408181d7058e 0x1cc3ba82a90052 0x1d1c1a080530e22 0x3ac02a801700a2))))))))) (q (q (q (q (q (q (q (q (w 0x1bdc3a3405380d2 0x1a9c403813d0eea 0x3ac0818a6100be 0x1bc0348055002e) (w 0x36a029c0530002 0x1be02a801706c6 0x1bc2fb83530395 0x14a039c055002e)) (q (w 0x1d1c0398775034a 0x17dc077800c80e7 0x15400b83a900de 0xf8c12c86f4801b) (w 0x255c10f86250eba 0x17741a9852f0752 0x17dc039800d0eea 0x1a402a801700de))) (q (q (w 0x1541a08016801b 0x18436c86de80df 0x18629787df05e6 0x184388806f018d) (w 0x1860348055002e 0x9dc15089f10f8d 0x3402a801700c2 0x2145644055856e)) (q (w 0x14bc13a86650702 0xc643db81ff0a36 0x14c1b5823d06d2 0x72400681690f12) (w 0x1fcc388805500d2 0x1c44037800d0056 0x1443a340538056 0x9443c4405180a6)))) (q (q (q (w 0x14c3a3800d00ab 0x32028c051018e 0x40ef805101f2 0x3602887750f82) (w 0xe4267850302b5 0x17241d8849e80a3 0x32c193866480a7 0x3fa030c0b503ee)) (q (w 0x65c04283011376 0x1fec18b863700ee 0x17b411e82ab036e 0xdac402825714c2) (w 0x7c05e889b02d2 0x45bc8015088a 0x19ac35c4069802a 0xc0422c8475022e))) (q (q (w 0x2f431b83c9032e 0x6dc3fd88590fe2 0x17b415589b9100e 0x1a444d81df0f1a) (w 0x10da034c001002a 0x1be2f180e907f2 0x1ed2039c1f100d1 0x20610f81090bba)) (q (w 0x5c4ee87790bee 0x5943368633101e 0x25d400683a306d6 0x1cc3c680690002) (w 0xa0c04440cb86ce 0x36e03480cb04f6 0x27742fb80810625 0x9fc3a580db002e))))) (q (q (q (q (w 0x1cc3c680690196 0x1ce000800d0746 0x64403984490019 0x1db200ac01500d2) (w 0x207a034c5c1082e 0x13bc5718017016a 0x1ce00685c909b2 0x44a040c3e3002d)) (q (w 0x69c034807309a2 0x152c3fc876f0596 0x1e0c16385a30c02 0x2bc00a85c9100e) (w 0x21340fa4069801a 0x8d4508854903ae 0xe34538851306fa 0x108c42284ef0716))) (q (q (w 0x2bb4034886b0842 0x3405780150b92 0x69c40387830b4a 0x152c3fc876f0596) (w 0xa416385a30c02 0x2034c00d0892 0x4340344073818a 0x1a600680150b92)) (q (w 0x91c034804b06d1 0xb1c2d186010596 0x5400685c9021a 0x5940e8404b8012) (w 0x16941238a7d0096 0x69c087851b0c02 0x43416385a30596 0xa400680150b92)))) (q (q (q (w 0x22419d404b80d2 0xd9c0b2815f0292 0x43c28d804b06d6 0x1fe42d185a5034e) (w 0x43416388070596 0x542e484d900d2 0x122a025c029001a 0x85413684fd0bd2)) (q (w 0x184190875b0406 0x201412b84d900ee 0x17240d382551392 0x2f415f800d002a) (w 0x2444d8a61003e 0x9b2030c04b0052 0x1e5c30586010bd2 0x18dc256819509fa))) (q (q (w 0x184142808d023a 0x9544e4880509b2 0x3400a85c9034e 0x298400f80bd057e) (w 0xa4004889b02d2 0x18f432640618096 0x1842cf84c9098e 0x542e481a704aa)) (q (w 0x7c05e82bf001a 0x12c004889b14c2 0x2d40f7839480c3 0x95c19884fd03ce) (w 0x1e5c2d288e90ff6 0x292c54085a30c02 0x298415f88051392 0xdd434d801509b2)))))) (q (q (q (q (q (w 0xb1415686390cee 0x5a400f80bd00c2 0xa4004889b0096 0x444217833680d3) (w 0x1de08f8479016e 0xdf4378801d0016 0x7340e3849f0bbe 0xc1c12a803900be)) (q (w 0xa9c237853300d2 0x292c1628a8106ae 0x342e480ed00c2 0x2e400089c9100a) (w 0x7c05e82bf04be 0x2444d816914c2 0x2d2a030c0150096 0x11bc299801d00ee))) (q (q (w 0xdf45408357054e 0x71c01b8a4b058a 0x17c2ef81a7039a 0x342e4830704aa) (w 0x2e400089c9100a 0x7c05e82bf04be 0x2444d816914c2 0x18428980150096)) (q (w 0x198406b80fe803b 0xa1c31c8067010a 0x23a41628683055a 0x272440282571496) (w 0x298400f80bd057e 0x12c004889b02d2 0x19e030801d0a3a 0x244236849b0921)))) (q (q (q (w 0x144423d81df023e 0x2d2c2dd85c106f2 0x2c242778193071a 0x19c0d3863709e2) (w 0x184289801d0a3a 0x172426c836304be 0xafc000800d002a 0x226c530801f017a)) (q (w 0x2a200ac04b0012 0x106450b401d8186 0x7e2db85a907f6 0x70a025c00d0f35) (w 0xcc016406185e2 0x19e131831a805b 0x8aa034c5fb0821 0xbcc052407780be))) (q (q (w 0x22601c85f8810b 0x72046c02b04d5 0x17343064007800e 0x24615d8110803b) (w 0x11a052c0150f09 0x17dc00b40478b9a 0x2d62ee80168153 0x5a062c5db002d)) (q (w 0x17d400b40cb8be6 0x36e266801681af 0x5a074c62f002d 0x187c00b40eb86a6) (w 0x3c62ba801681df 0x5a07cc57d002d 0x126c00b40ff8692 0x4261ac80168207))))) (q (q (q (q (w 0x5a088c34b002d 0xd5400b4113869a 0x4762838016822f 0x5a091c2b5002d) (w 0x189c00b412587ea 0x4de31180168263 0x5a09cc625002d 0x18ac00b413d8c42)) (q (w 0xfe304803e802f 0x124209fc609091d 0x47c00041438c12 0x51e2418000823f) (w 0x20a4c17f0001 0x4b4000414b830a 0x18e0318000825b 0x20a7c1750001))) (q (q (w 0x4bc000415182e6 0x4be44480d88003 0x4da0a9c2010f29 0x2bc210415781f2) (w 0x3ac09b415d8192 0x59607b884482bf 0x5a608b80eb03f1 0x1b8a0b6c0c90cd1)) (q (w 0x5be20384490232 0x1f20b8c4d512a5 0x246c37f414b8296 0x5d6125813282e7) (w 0x36c2dd80d70196 0x2d407f813882f3 0xed4096809282fb 0x2c4cd4093831e)))) (q (q (q (w 0x38406d81748017 0x1f2096c0ad02f2 0x16c088c1130222 0x16e139803f026a) (w 0x8a2089c0b502bd 0x4f209ac119018a 0x4da0afc119018a 0xdda0bac0d901d2)) (q (w 0x1de20bfc2a301d2 0x46409c41818d4e 0x113409288f28307 0x4440bc8174830b) (w 0xbb20c3c0db01b2 0x133c0e3834705ce 0x64605a81368313 0x3fc0c8419381e2))) (q (q (w 0x6c05881628323 0xd9a00dc99504fe 0x2c652c89430ce2 0x44a0b1c2990ef1) (w 0x1403e411381e2 0x26c3eb417b82f6 0xff40c3409b8f1a 0x65606c859307a6)) (q (w 0x11fa0cbc38f0f3d 0x2040be40ef81de 0x666047878c82fb 0xa220cfc2cd0301) (w 0x67c3c641a1801a 0x20cfc289018e 0x1f40318097116a 0x56405380810212))))))) (q (q (q (q (q (q (w 0x117c0cf87790006 0xe14063878d08fa 0x29c0d080af0192 0x18e14480150e2a) (w 0xc0408193161d 0x1e34031819f0ef2 0x117c4c583cf018e 0xe14064815d08fa)) (q (w 0x1c5405381a1015e 0x65c031c289002a 0xbcc5348428812f 0xc4ee806282b3) (w 0x18e04b80c70f1a 0x60417982510e95 0xa2400a871500c6 0x1fb204bc0c70f1a))) (q (q (w 0x32404b81811396 0xa2400a8715001a 0x6720c9c0c70f1a 0x69c3a5869f020a) (w 0x60408487fb04a2 0x1f403180c70f1a 0x1c540c9814902a2 0x25e04b8289002a)) (q (w 0x2b0c4888a610f2d 0x38c21b84870c2a 0x1de42f184070896 0xa404b800d06ba) (w 0xa2400a871500c6 0xc54032811080c7 0x1d2c17a829f06ee 0x18c00880e9123a)))) (q (q (q (w 0x46423e40658192 0x29c1c280af13ba 0x1943cf81630fae 0x1963bc80630fae) (w 0xb1204bc1230329 0x25a082c2a9124e 0x4d20a4c29f086a 0x4140a48151807a)) (q (w 0x543cf80630fae 0x19438a81770e2a 0x1de2032c77900c6 0xd743cf4105820a) (w 0x3244cc814c82c7 0xbd406e878d0fae 0x1de4031810502c6 0x37404d410580ca))) (q (q (w 0x41438a80150f3e 0x66204dc0650ef2 0x19404d816301ba 0x822032c0630ef2) (w 0x13040408b0f0226 0xe144c589dd08fa 0x29c3eb80af0192 0x18c3cf80150e2a)) (q (w 0x22c408a409b80ca 0x18c3a5809b020b 0x9c07f890c8137 0x4240ac41138246) (w 0x3241c2810b010a 0x540578715014e 0x26c089879f0fae 0x1d2c00d8065016a))))) (q (q (q (q (w 0x1e32042c063124e 0x26e49380dd0ff6 0x216042879f00c6 0x1e7c00a802b0e29) (w 0x42e042810980ca 0xcc38a81610229 0x19403180850216 0x1e7c4fc80a4810b)) (q (w 0x1d2c082874b00c6 0x1043cf40a580c6 0x26c052808500c6 0xb2438a409b80c6) (w 0x416084809a814b 0x41406e819b0f19 0x104031410580c6 0x292020c105010a))) (q (q (w 0x414020879f0066 0x19403180850136 0x2a408b81568083 0x31c095800080c7) (w 0xc41c881250102 0x29c05684c108fa 0xe140ae80c9015e 0x7c031807c8003)) (q (w 0x117c23e83fd024a 0xf6a00fc0ad0982 0xc629181b9002a 0x18e06580f102bd) (w 0xaac2f681210ff5 0x31c014c0290efe 0x264402040658082 0x154c0de81528103)))) (q (q (q (w 0x12032c04100ca 0x10d42c94005831a 0x4025408581b2 0x2bc00f82088003) (w 0x40258385014e 0x7e3738b608003 0x7c54885210e15 0x192000c0410002)) (q (w 0x1d4000c001002a 0x44408c8004803f 0x47409b40058246 0x2be2032c0db0196) (w 0x37c03081fb0572 0x1040da801e80c3 0x144c28a80968137 0x25e09283b91156))) (q (q (w 0x6f404b812f0261 0x26c040873901fe 0x48c020801f0aa6 0x9340a4401f8002) (w 0x7c02080750aa6 0x3140c140018002 0x2060068018803f 0xabc01280bf0ba9)) (q (w 0x20241658a7714c2 0x6e4455854d0aa2 0x402080258a46 0x26e063873a812f) (w 0x29639c899104ba 0x3ac0638a7b1521 0x1bfc05280870e76 0x6400080970082)))))) (q (q (q (q (q (w 0x25c00a8018812f 0x31c043877e812f 0x2962fe86a4810f 0x21e00080870081) (w 0x13841c0844b01a9 0x2d82053c6071152 0x29e05380af8fe2 0x2894058831f0c35)) (q (w 0xac3b440b194c2 0x153442c80b1018e 0x2942208acf0aa2 0x3f45b040a7814e) (w 0xe1c27040a7814e 0x11cc238859f0bd2 0x22ac3038601037e 0x2fe42c8b648163))) (q (q (w 0x2fc2fe811b03f9 0x29e00680a70162 0x1fb2058c7f116c9 0x1fec153838305e6) (w 0x2c426e88e9058a 0x2d82058c0c90a42 0x2c405784dd0ff6 0x4020800d014e)) (q (w 0x21c00a8087012e 0x25e5468040810f 0x543814087810e 0x5fc030807c814f) (w 0xbc407f80b50f4a 0x1f6149837680c3 0x4f2057c6850081 0x5e456e818b085a)))) (q (q (q (w 0xa7c04283d307fe 0x4074843501b2 0x21605780db010e 0x2c63a380330ee9) (w 0x1d043db80c90109 0x6f458180410a42 0x5dc3b740858082 0x36407481910e16)) (q (w 0xf4c14f8740816b 0x144c29080b502f2 0x454880d901d2 0x21402080af010e) (w 0x52a000c041036a 0x403a4085829e 0x4740ad4001810e 0x4e2036c0db00da))) (q (q (w 0x21e06280d70206 0x2a7a057c6150001 0x25c03a403b8076 0x10400a8028816b) (w 0x25c063800105d6 0x1345534029816a 0xa60158028809b 0x10402380c70b0d)) (q (w 0xa4023c001012e 0xa405a873c8053 0x25c001809a817f 0xe0148001017e) (w 0x402080970099 0xc0188029816a 0x51c17d40038082 0x33403986dc8063))))) (q (q (q (q (w 0x1040528740809b 0x46c28c40978006 0x179c020854d014a 0xc23984710002) (w 0x25a04dc0011222 0x244403f82a70852 0x151c18a806b058a 0x942a8854d0002)) (q (w 0xb640208003002a 0x26c28a804109ba 0x104014801505d6 0x2bc05a80470002) (w 0x1c2cc88ae8003 0xcc178844b01c6 0x297c081872e8007 0x5e40ad813d00e2))) (q (q (w 0x36c06c80e9030e 0x402f803900a6 0x9a407d858c800f 0x41c7803904be) (w 0x364372812c804b 0x36c02f803900a6 0x52400340298002 0x14c02b815a800f)) (q (w 0xe412f80d904aa 0x406d805f0b92 0xb64177808c8083 0x102406740478002) (w 0x202bc0010b92 0x35c0be406b962e 0x55409f407f8246 0x25e2e48000811b)))) (q (q (q (w 0x204dc52f0001 0x133c00040a584be 0x2d62688000815f 0x205fc4f50001) (w 0x13b400040cf89de 0x37e1c6800081ab 0x2075c4eb0001 0x157c00040fd8716)) (q (w 0x4260e28000820b 0x2085c4f30001 0x2284000411585ae 0x46e3b68000822f) (w 0x2090ca3d0001 0x2d2c00041258af2 0x4be44780008257 0x209bc30f0001))) (q (q (w 0x25ac00041398622 0x19e0338000827b 0x209fc3230001 0x14340004147923e) (w 0x52e29880008293 0x201cc0390001 0x17c000414d87d2 0x53e37d800080bf)) (q (w 0x2044c0890001 0x11ac00041538e5e 0x55e0b5800082ab 0x20acc2db0001) (w 0xb440004127824e 0x586183800082bb 0x20b1c1c70001 0xd1c000407780ee)))))))) (q (q (q (q (q (q (w 0x5f60e4800082d7 0x20bfc1cd0001 0x344000418184b2 0x60e12a800081a3) (w 0x203cc0790001 0x144000400f801e 0x3ee07d800080a3 0x2017c02f0001)) (q (w 0x43c000405380a6 0x61e0c48000821f 0x46a000c2d30001 0x2e095800b0502) (w 0x52a08dc5fb024d 0x62604b86150a96 0x6260c481a71255 0x620b6c46f02d9))) (q (q (w 0x2c540a7418b82c2 0x6449e814f812e 0x62417580150ed6 0x25c0b686028313) (w 0x6262f3818902db 0x1620c6c0970305 0x3640804059812e 0x10d408b809f0dba)) (q (w 0x6ec53086ff057e 0x634474891d02ee 0x11b2080c18900be 0x3dc1db811f0206) (w 0x1b20bbc37d01ae 0x4ac065811d00f6 0xcdc1bd813f01aa 0x5f406d805f012e)))) (q (q (q (w 0x40203dc17f02c6 0x29840104101927a 0x1dac08ec0750043 0x4060808703014e) (w 0x4fe0808189000d 0x5bc0bc80b30b8d 0xdf41bc80290a0a 0x88408581ed01fa)) (q (w 0x17c04b8435022e 0x247437f402981b6 0xbdc0148019002a 0x4040c4818d027e) (w 0x29c003876a8053 0x4040c48029000f 0x1ec0bc80e08053 0xe402980d9015a))) (q (q (w 0x18c096407b80be 0x17c02980d9015a 0xa449e8006814f 0x632003c1890202) (w 0x22ec090402980f6 0xaec3bd82b7017e 0x2640eb837080f7 0x1fec39d80e70f06)) (q (w 0x69c0b18147006e 0xb6401c818301aa 0x5ac03d80f3008e 0x4aa04cc05f012e) (w 0x140c01b80b38122 0x60c04e80d502c6 0x25c02f803900a6 0x244035409d85b2))))) (q (q (q (q (w 0x25c1db80f700e6 0x1c04c809c8123 0x37c066806a8133 0x2660528098817f) (w 0x39c568808d016d 0x23615d84070122 0x246044833d02a5 0x62a04cc2c90131)) (q (w 0x25c00a80990042 0x1c140a385c68133 0x69c0b187fb06fa 0x25c01c818301aa) (w 0x5ac03d805f02d6 0x1ee04b82d900be 0x1fc448780570e09 0x1ec2a58281052e))) (q (q (w 0x243a066c2d900be 0x15c01c80530112 0xbac02380cd02e6 0xb6404b805f0132) (w 0x940c54057800e 0x22600a8057012e 0x354294832d006d 0xe407d810f006f)) (q (w 0x26604b804700be 0x352066cb150bce 0xb6404b805f0166 0x4942a18b150167) (w 0x55421a814f01a2 0xb64066801903e6 0x15c0038089002a 0x9601282ea8113)))) (q (q (q (w 0x94300854b0131 0x15c04482eb0bce 0xdc0a54025800e 0x25c02f803901f6) (w 0x1b406b800a806f 0x7cc21a80d102fa 0x64012800700be 0x84005c01500ea)) (q (w 0x25c023803680af 0xcf40ac4037800e 0x1b4082803680db 0x3fc09180650256) (w 0x1c023802500fe 0x2e0058057012e 0x6401bc0d902a9 0x1c00a800b008f))) (q (q (w 0x1ec003400b804a 0x5e202bc00b014a 0x36401c817500ee 0x19616c80ff01d2) (w 0xde0128037000d 0x29c00dc1b10035 0x1c1c01b86ff0072 0x25c005805700ca)) (q (w 0xc003c025000e 0x272001c189012e 0xc0c48143014a 0xf741fd85948007) (w 0x58c21b82e10252 0x60c071840700de 0xb6404b8039014a 0x6240018007070a)))))) (q (q (q (q (q (w 0x2e01580068007 0x142012c44b000d 0x54c12581cf03ea 0x10dc09782e908c6) (w 0x25c54780e3080e 0x14c00582d9000e 0x2e012803900be 0x17c01c80530121)) (q (w 0x2c0014025812e 0x2d7c07940038312 0x25c0b08040806f 0x4bc1db40418006) (w 0x25c20480690236 0xc020802880a3 0x45c37080368053 0xde02f8133012e))) (q (q (w 0x1440b4842b002d 0xdc01284090236 0x36401c813302b6 0x36c003809700be) (w 0x3ac2a440178152 0x109408181531116 0x8cc16080c3126e 0x112c20380f302e2)) (q (w 0xe4029815b02f2 0x1c04b805f01b2 0xa4001801701b6 0x61c059837a800f) (w 0x14a4099817902d6 0xe402980a50306 0x36c04b805f01b2 0x1c00580070006)))) (q (q (q (w 0x1e01087108007 0x2e3ba808f0f11 0x1e2200bc0030095 0xafc05180dd048a) (w 0x298416382c50046 0x1dd400182a900ea 0x9a42c640238006 0x36401c80e9014a)) (q (w 0x5e0118016804b 0xc03a819b0f11 0xc02580dd002e 0x364056815e802f) (w 0x2b40ab81788047 0x8c2d5805f01b2 0xbbc0ae40238072 0x173400189e70e8e))) (q (q (w 0x12c00b80dd0bce 0x1c01240298006 0x1e01480230006 0xa400b800d008d) (w 0x2c2003c003000e 0xb3400180dd012a 0x36003801700ea 0xac00680030101)) (q (w 0x1c12001c017000e 0x2bc1de40078042 0x5ca006c5bb0b86 0x2f40ee40178042) (w 0x181c30186ff0176 0xce2011c91711fe 0x1a2c10583570ad6 0x18e431e804902ce))))) (w 0x2ca407a814109c6 0x784021894515e6 0x173c28e8253008a 0x258006)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15234908292),(1,102),(2,7969862739584237944928),(3,837753100084658221),(4,729113),(5,7822257256847622545453),(6,1108019663987228876),(7,1153051260939149481),(8,12953329817),(9,128657491853459),(10,532505),(11,837761899868987437),(12,12886278208),(13,567506883725074473),(14,69827176546398),(15,1153058956312035424),(16,6509928473),(17,92369178034221),(18,29319698040873996047949849),(19,12953329760),(22,1044941228704391337),(23,1126034061355573411),(24,1053963823134998552),(25,106115154387097),(26,9003002018649834406021),(29,5192841617440896613553261090357344),(30,1630311),(31,1076488965479981159),(33,60480052191273),(37,1736896),(38,959355791273533464),(42,116560715587625),(44,14295441504),(45,325348827401290810495617364372725725077607),(46,83572548509828),(48,58337423088455539783352423),(49,140753259970656),(51,140751448383532),(53,120960574849172),(57,14295408787),(58,1581100),(60,134156190556324),(62,9445602264933327036576),(65,257510872681758054504749842456),(66,12953436321),(67,140752186753150),(69,172883050618400210696231867072896055975960),(70,334875404061727897069066616214671869337697),(73,66801121396443999863251040),(75,2007253),(77,1908905),(80,56628808704041),(82,1941548),(84,16845856894),(85,864775245390069800),(90,1859747),(95,14765695109),(96,1108002619610284128),(98,2023550),(99,1531948),(100,14295441557),(101,16846250110),(103,1099008067021586596),(105,3837359652232791171113),(110,1581243),(111,14295801989),(114,9076757459849662586976),(116,17248559230),(119,633897541549340921010334974048),(120,16040943742),(124,16040452222),(126,14295867589),(127,106115691372670),(131,1053962173800874181),(132,11342749859),(133,1099005867595432100),(134,134154713563157),(136,106115691053182),(137,869295344738877536),(138,101166412267564),(140,14966308960),(142,12952805401),(143,14698111123),(145,141300197212256),(147,9224480056517621932195),(149,128657491927237),(151,972894631594500229),(152,1153052361390276734),(154,117111276945504),(155,13154721836),(156,1099007517265264684),(157,9224444023324233981996),(158,75566940505900419368132786),(161,141300130111585),(164,1130524467044769940),(166,8560118013149794607267),(168,117106444918880),(169,1044959372995371172),(177,11074297900),(178,1098998720098902164),(182,14295441530),(185,837761899868561432),(187,986405427255214206),(189,77379443782578181850210400),(190,11342749740),(192,1153049061714428000),(194,891800147662454880),(199,106113677860960),(205,6442934317),(209,1098999269652856928),(234,891813342807916568),(289,53332354228265),(290,3959791642),(305,11879653420),(312,42540245317818597429393599748219936776),(327,6510190637),(351,436898644898234372),(356,69825498292249),(367,4706036548645614849227783704207457),(369,5192886188118014228760866107220065),(370,999916228553662560),(373,105563317854232),(382,3911142141423495249950),(444,108312768168068),(450,119311307055200),(455,17248559200),(499,32040113293503725050454061),(510,14026940512),(511,114912656490593),(540,1108004268877750419),(548,14564368480),(550,14563876960),(558,14967070816),(648,11275149415),(778,1040492),(781,3911115109377417396240),(813,153135582879563780),(864,756693807639068712),(888,73752592523240602864861316),(889,8117526761969183522948),(957,108314177724548),(1011,117110270533735),(1020,450580),(1021,483364),(1027,483348),(1030,1351730),(1036,3355811881),(1038,1941725),(1086,753715),(1112,3959791657),(1135,9003002017000365522994),(1140,450596),(1157,9445602264933326987424),(1160,1040476),(1166,3691356201),(1168,12953501747),(1170,869294794915364909),(1176,1220644),(1186,56629010030633),(1188,106115422937241),(1196,1810491),(1267,116560716038185),(1315,1351829),(1328,794715),(1331,876589),(1382,3579091737048036671505),(1384,122059079737491),(1431,8781713156152967176329),(1483,680083678659026964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472822 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1f2014c11d0e21 0xbc4019806101d2 0x2015c00301fe 0x11bc067809f017e) (w 0x2444163854b0cb6 0x18540d381bb035a 0x24840108097058a 0x5b201bc09b00ea)) (q (w 0x37400540398bce 0x1d2005c03700ea 0x9201bc0dd002e 0x2c01b40258142) (w 0x20c566861a806f 0xccc2b5847108e6 0x10c045860b066a 0x1d1c220894503c2))) (q (q (w 0x144401c87b70eea 0x3b400585d306c6 0x2cba005c003006e 0x1e406f805d007e) (w 0x5f409b8115014a 0x1c1201bc003012e 0x47c05b40418592 0x1dec1bc80e70026)) (q (w 0x25c05f88df01fa 0x69c03c8959080e 0xaac40382c50172 0x53406e8041012e) (w 0x26c14f802d006e 0xa4005803305de 0x2da009c00b0066 0x39c568800d08ce)))) (q (q (q (w 0x1bc407e877b011a 0x25c01e80bf00d6 0x3600185e3080e 0xce05a8163019d) (w 0x2fc00680730d81 0x340d88930806f 0xb2437f400d806e 0x5c05c8148806f)) (q (w 0xbc01b81b10596 0x101c0098097001a 0x11bc011400d8016 0x3603a8013001a) (w 0x2c00687e70005 0x152011c029001b 0x343a380231292 0xa005c00b0026))) (q (q (w 0x28c122400d804a 0x8415f87050027 0x6ec06e802394c2 0x1d449082c5058e) (w 0xddc0168084804b 0x5c177809b053e 0x2c07f80e901ba 0x16a00bc02500ea)) (q (w 0xa7c1bb82e301e2 0xc07482f50136 0xafc009873a804b 0x298440c82c70376) (w 0x4401280dd058a 0x5c00580751242 0x4c008802a8027 0x54a005c00b002e))))) (q (q (q (q (w 0x51417e40118212 0x15a400e860f08aa 0x299c1e4854b0b1a 0x173c2f386030c2a) (w 0xa7c04d838f0006 0x66c06e873a8027 0x4e03a800b0026 0x9c200bc0090e21)) (q (w 0xc28e89e7012e 0x965cb80c0803b 0x5cc3c1804f0039 0x76301846f03fe) (w 0x9c06e81730012 0x261c785e703fe 0x22014c0970219 0x4c00580751162))) (q (q (w 0x38c049803a8013 0xbc41c7818f089a 0x1d40d882c51242 0x24009800b03fe) (w 0x164c40e80ee8013 0x3e08883fd001e 0x16ec2d581070215 0x4d400f8063010e)) (q (w 0x26c0c08003007a 0xb140d3829f0246 0x48c00740139242 0x4d400b400f853e) (w 0x4a00bc003007a 0x2404d8027001e 0x2400581130016 0xf409a87468027)))) (q (q (q (w 0xc009800b0012 0x168c06e801c8027 0x48c03a88b11032 0x2c0098027002e) (w 0x3c48540138012 0x63c091809b05ea 0x11340c2817a801f 0x7608c8130802f)) (q (w 0x7407c8119002d 0x5e0918003007a 0x5c00283850e8d 0x24940078075123a) (w 0x4c004800f00ea 0x4c0c7802b0016 0xb7a002c00b0012 0x19c09b8263079e))) (q (q (w 0x1e52004c0030136 0xbaa005c005002a 0x1cf2007c005002a 0x14222876b001a) (w 0x50c1648009001e 0x2600282f705d6 0x5401487f90ed5 0x12c00282eb0012)) (q (w 0x1c401f4009800a 0x3f403c858d07fe 0x19c09b817d04c6 0xc04d8097014a) (w 0x540028018801b 0xbac0a18021001a 0x40a9400d800a 0x39401a845d148e)))))) (q (q (q (q (w 0x101c17284490346 0xc01e80970bc6 0x2404d891108de 0xa4012400f801a) (w 0x2c01e873d0bc6 0x3c00a80050006 0x1400482eb001a 0x4aa004c0050096)) (q (w 0x4e401980df02ee 0x2404d817d026e 0x64005c097014a 0x36002804b000a) (w 0x3400280210e0d 0x36001800902a2 0x34007c0050095 0x1c12009c015001b))) (q (q (w 0x1bfc53080c70486 0x240a880130016 0x5dc09e400b8006 0x49c21380bf0de6) (w 0x25c00480c50152 0x203403c4015880e 0x25c237803110fa 0x49c0268014802f)) (q (w 0x2406280970152 0x6ec0114015880e 0x5400387fb100e 0x1e009800b002e) (w 0x4c003801b0dfd 0x1e005800d0012 0xc003800902a1 0x3b4003c0050096)))) (q (q (q (w 0x2e01c80068013 0x23a400081a702a5 0x2ac097843902ca 0x25c06284070896) (w 0xc0028007007a 0x14005873d0136 0x3c4065813a801b 0x59421283790256)) (q (w 0x101c225812f0872 0xf40528097018a 0x4e0058003000e 0x1094000801106f1) (w 0x112c097843902ca 0xf404b80c5080e 0x604d8003000e 0xa3c1f381d50e71))) (q (q (w 0xf45308a670002 0x4c00580090006 0x9fc0694001801a 0xc28e81ff0032) (w 0x3240008013000a 0x3c0038059000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h26 h28 h33 h42 h56 h58 h60 h62 h64 h94 h100 h107 h120 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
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
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z971,Z2064,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u7 Z336 7),Z1194,Z2370,Z3545⟩,⟨(R (R Z572 u28 28) u140 140),(R (R Z1472 u30 30) u157 157),(R Z2619 u179 179),Z3941⟩,⟨Z796,Z1712,Z2847,Z4052⟩⟩,⟨⟨(R u1 Z40 1),Z1020,Z2165,Z3258⟩,⟨(R u1 Z389 1),(R u120 Z1227 120),Z2435,Z3665⟩,⟨Z635,Z1559,(R u60 Z2661 60),(R Z3964 u14 14)⟩,⟨(R u65 Z849 65),(R Z1842 u164 164),(R u57 Z2924 57),Z4074⟩⟩,⟨⟨Z141,Z1077,(R u60 Z2240 60),Z3325⟩,⟨Z467,(R Z1282 u90 90),Z2487,Z3756⟩,⟨(R u7 Z722 7),Z1582,(R u37 Z2716 37),(R Z3987 u100 100)⟩,⟨Z887,(R u37 Z1907 37),(R u121 Z2942 121),(R Z4114 u42 42)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u7 Z1148 7),(R u101 Z2310 101),Z3424⟩,⟨(R u107 Z526 107),Z1385,(R (R Z2562 u58 58) u178 178),Z3900⟩,⟨Z765,Z1605,(R u120 Z2792 120),Z4010⟩,⟨Z926,(R u37 (R u7 Z1973 7) 37),(R u121 Z3040 121),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z994 u28 28) u148 148),(R u121 Z2096 121),Z3211⟩,⟨(R u7 Z342 7),(R Z1206 u56 56),Z2392,Z3551⟩,⟨Z593,(R u94 Z1529 94),Z2642,Z3947⟩,⟨Z800,(R (R Z1737 u33 33) u42 42),(R u120 Z2896 120),(R Z4056 u42 42)⟩⟩,⟨⟨(R u65 Z62 65),Z1028,Z2169,Z3262⟩,⟨(R u1 Z398 1),(R u57 (R u26 Z1239 26) 57),(R (R Z2458 u64 64) u176 176),Z3689⟩,⟨(R Z649 u69 69),Z1564,(R u120 Z2674 120),(R Z3969 u14 14)⟩,⟨Z865,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u121 Z2930 121),(R Z4086 u42 42)⟩⟩,⟨⟨Z158,(R (R Z1097 u30 30) u150 150),(R u107 Z2250 107),Z3353⟩,⟨Z479,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u57 Z2503 57),Z3810⟩,⟨(R u71 Z733 71),Z1586,Z2748,Z3992⟩,⟨Z903,(R u37 Z1913 37),(R u121 Z2980 121),Z4120⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z1163 71),(R u101 Z2320 101),Z3445⟩,⟨(R u107 Z538 107),Z1391,Z2570,Z3910⟩,⟨Z777,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2806,Z4034⟩,⟨(R Z940 u3 3),(R u101 (R u71 Z1999 71) 101),(R u62 (R u57 Z3110 57) 62),(R Z940 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z999,(R u121 Z2109 121),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u71 Z364 71),(R u120 Z1215 120),Z2411,Z3632⟩,⟨Z597,(R (R u94 (R Z1551 u90 90) 94) u126 126),Z2646,(R Z3951 u42 42)⟩,⟨Z804,(R Z1761 u100 100),(R u120 Z2909 120),Z4064⟩⟩,⟨⟨(R u65 Z68 65),Z1058,(R u107 Z2214 107),Z3300⟩,⟨(R u65 Z424 65),(R u57 Z1248 57),Z2464,Z3706⟩,⟨Z705,Z1569,(R (R Z2697 u100 100) u124 124),(R Z3974 u14 14)⟩,⟨(R u26 Z875 26),(R u101 Z1892 101),(R u121 Z2934 121),Z4102⟩⟩,⟨⟨(R Z162 u3 3),Z1125,(R (R Z2275 u100 100) u124 124),Z3384⟩,⟨Z493,(R (R Z1362 u28 28) u155 155),(R u121 Z2523 121),Z3823⟩,⟨(R u71 Z742 71),Z1591,(R u62 Z2770 62),Z4000⟩,⟨(R Z912 u90 90),(R u101 Z1933 101),(R u60 (R u57 Z3003 57) 60),Z4130⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1174 71),(R u62 Z2332 62),Z3472⟩,⟨Z548,Z1426,Z2590,Z3920⟩,⟨(R Z782 u14 14),Z1639,(R Z2830 u56 56),Z4039⟩,⟨Z950,Z2029,(R u57 Z3123 57),Z950⟩⟩⟩,⟨⟨⟨Z35,Z1005,Z2154,Z3240⟩,⟨(R u71 Z368 71),(R u120 Z1223 120),Z2418,Z3645⟩,⟨Z626,Z1555,Z2651,Z3959⟩,⟨(R u1 Z821 1),(R Z1814 u100 100),(R u57 Z2920 57),Z4069⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1072 u69 69),(R u107 Z2220 107),Z3319⟩,⟨Z440,(R u121 Z1276 121),Z2483,Z3749⟩,⟨(R u7 Z714 7),Z1577,(R u37 Z2708 37),Z3982⟩,⟨(R u26 Z879 26),(R u101 Z1899 101),(R u121 Z2938 121),(R Z4107 u100 100)⟩⟩,⟨⟨Z181,(R u7 Z1139 7),(R u37 Z2285 37),Z3390⟩,⟨Z520,(R (R Z1366 u28 28) u155 155),Z2541,Z3866⟩,⟨(R u71 Z751 71),Z1597,(R u120 Z2780 120),(R Z4005 u100 100)⟩,⟨Z919,(R u101 Z1939 101),(R u121 Z3036 121),(R Z4135 u42 42)⟩⟩,⟨⟨(R u71 Z330 71),Z1183,Z2359,Z3501⟩,⟨Z557,(R (R Z1446 u90 90) u124 124),Z2594,Z3930⟩,⟨Z790,(R u101 (R u65 Z1692 65) 101),(R u120 Z2837 120),Z4044⟩,⟨Z964,Z2052,(R u121 Z3149 121),Z964⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z982,(R u57 Z2083 57),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u7 Z339 7),Z1196,Z2373,Z3547⟩,⟨Z575,(R u94 Z1478 94),Z2626,Z3943⟩,⟨Z797,Z1724,Z2850,(R Z4053 u100 100)⟩⟩,⟨⟨(R u1 Z43 1),Z1021,Z2166,Z3259⟩,⟨(R u1 Z392 1),(R u120 Z1228 120),Z2437,Z3666⟩,⟨Z638,Z1560,(R u60 Z2662 60),(R Z3965 u14 14)⟩,⟨(R u65 Z851 65),(R Z1843 u164 164),(R u57 Z2925 57),Z4078⟩⟩,⟨⟨Z155,Z1080,Z2241,Z3327⟩,⟨Z470,(R u26 Z1296 26),Z2488,Z3757⟩,⟨(R u7 Z723 7),Z1583,(R u101 Z2740 101),Z3988⟩,⟨Z891,(R u37 Z1908 37),(R u121 Z2943 121),(R Z4115 u42 42)⟩⟩,⟨⟨Z287,(R u7 Z1149 7),(R u101 Z2313 101),Z3425⟩,⟨(R u107 Z529 107),Z1388,(R (R Z2563 u58 58) u178 178),Z3902⟩,⟨Z768,Z1606,(R u120 Z2795 120),Z4011⟩,⟨Z932,(R u37 (R u7 Z1974 7) 37),(R u121 (R u107 Z3041 107) 121),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z995 u28 28) u148 148),(R u121 Z2100 121),Z3231⟩,⟨(R u7 Z343 7),Z1209,(R Z2404 u43 43),Z3608⟩,⟨Z594,(R u94 Z1534 94),Z2643,(R Z3948 u100 100)⟩,⟨Z801,Z1755,(R u120 Z2906 120),Z4058⟩⟩,⟨⟨(R u65 Z63 65),(R Z1046 u5 5),(R u107 Z2201 107),Z3263⟩,⟨(R u1 Z402 1),(R u57 (R u26 Z1242 26) 57),(R (R Z2460 u64 64) u176 176),Z3691⟩,⟨(R Z651 u69 69),Z1565,Z2677,(R Z3970 u14 14)⟩,⟨(R u26 Z866 26),(R u101 Z1889 101),(R u121 Z2931 121),Z4090⟩⟩,⟨⟨Z159,(R (R Z1098 u30 30) u150 150),(R u107 Z2253 107),Z3372⟩,⟨Z481,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R Z2511 u33 33),Z3813⟩,⟨(R u71 Z736 71),Z1588,Z2753,Z3993⟩,⟨Z906,(R u37 Z1914 37),Z2999,Z4121⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u71 Z1167 71),(R u101 Z2322 101),Z3449⟩,⟨Z540,Z1392,Z2586,Z3914⟩,⟨Z778,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2817,Z4035⟩,⟨Z945,(R u101 (R u71 Z2000 71) 101),(R u62 (R u57 Z3111 57) 62),Z945⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1000,Z2147,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z365 71),(R u120 Z1217 120),Z2412,Z3635⟩,⟨Z598,(R (R u94 (R Z1552 u90 90) 94) u126 126),Z2647,Z3953⟩,⟨Z811,Z1765,(R u120 Z2910 120),Z4066⟩⟩,⟨⟨(R u65 Z69 65),Z1064,(R u107 Z2217 107),(R u120 Z3310 120)⟩,⟨(R u65 Z427 65),(R u57 Z1251 57),Z2466,Z3742⟩,⟨(R u7 Z707 7),Z1571,Z2700,(R Z3975 u14 14)⟩,⟨Z876,(R u101 Z1895 101),(R u121 Z2935 121),(R Z4103 u100 100)⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1132 7),Z2276,Z3385⟩,⟨Z496,(R (R Z1363 u28 28) u155 155),(R u121 Z2525 121),Z3824⟩,⟨(R u71 Z745 71),Z1592,(R u62 Z2771 62),Z4001⟩,⟨(R Z915 u90 90),(R u101 Z1934 101),(R u57 Z3010 57),Z4131⟩⟩,⟨⟨(R u71 Z322 71),(R u71 Z1175 71),(R u62 Z2343 62),Z3488⟩,⟨Z550,Z1428,Z2591,(R Z3922 u42 42)⟩,⟨Z785,(R u94 Z1645 94),(R u120 Z2833 120),Z4040⟩,⟨Z952,(R Z2034 u56 56),(R u121 Z3142 121),Z952⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1017,Z2158,Z3247⟩,⟨(R u71 Z369 71),(R u120 Z1224 120),(R u107 Z2420 107),Z3651⟩,⟨Z628,Z1556,(R u60 Z2655 60),(R Z3960 u14 14)⟩,⟨(R u1 Z823 1),Z1820,(R u57 Z2921 57),(R Z4070 u42 42)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1073 u69 69),(R u107 Z2221 107),Z3321⟩,⟨(R u26 Z443 26),(R u121 Z1277 121),Z2484,Z3752⟩,⟨(R u7 Z716 7),Z1579,(R u37 Z2710 37),Z3983⟩,⟨(R u26 Z881 26),(R u101 Z1901 101),(R u121 Z2939 121),(R Z4108 u100 100)⟩⟩,⟨⟨Z184,(R u7 Z1143 7),(R u37 Z2291 37),Z3412⟩,⟨Z522,Z1378,Z2548,Z3868⟩,⟨Z754,Z1598,(R u120 Z2783 120),Z4006⟩,⟨Z921,Z1958,(R u121 (R u107 Z3037 107) 121),(R Z4139 u42 42)⟩⟩,⟨⟨(R u71 Z332 71),Z1184,Z2362,Z3506⟩,⟨(R (R Z569 u28 28) u140 140),Z1447,(R Z2615 u179 179),Z3938⟩,⟨Z791,(R u101 (R u65 Z1698 65) 101),(R u120 Z2839 120),Z4045⟩,⟨Z966,(R u120 Z2053 120),(R u121 Z3150 121),Z966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z991 u28 28) u148 148),(R (R (R Z2086 u33 33) u42 42) u43 43),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R u7 Z340 7),Z1199,(R Z2379 u126 126),Z3548⟩,⟨Z577,Z1499,Z2639,Z3944⟩,⟨Z798,Z1728,Z2858,Z4054⟩⟩,⟨⟨(R u1 Z44 1),Z1022,Z2167,Z3260⟩,⟨(R u1 Z395 1),Z1229,Z2439,Z3668⟩,⟨Z644,Z1562,Z2663,(R Z3967 u14 14)⟩,⟨Z859,(R Z1844 u164 164),(R u57 Z2927 57),(R Z4080 u100 100)⟩⟩,⟨⟨Z156,Z1083,(R u60 Z2242 60),Z3328⟩,⟨Z473,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z2490 57),Z3769⟩,⟨(R u7 Z725 7),Z1584,(R u101 Z2742 101),Z3989⟩,⟨Z894,(R u37 Z1910 37),(R u121 Z2944 121),Z4118⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1158 71),(R u101 Z2316 101),Z3427⟩,⟨Z531,Z1389,(R (R Z2565 u58 58) u178 178),Z3906⟩,⟨Z775,Z1614,Z2798,Z4012⟩,⟨Z935,(R u101 (R u71 Z1988 71) 101),Z3105,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z996 u28 28) u148 148),(R u121 (R u107 Z2102 107) 121),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z344 7),(R u120 Z1212 120),(R Z2408 u43 43),Z3610⟩,⟨Z595,(R u94 Z1540 94),Z2644,Z3949⟩,⟨Z802,Z1758,(R u120 Z2907 120),Z4059⟩⟩,⟨⟨(R u65 Z64 65),Z1054,(R u107 Z2203 107),(R u120 Z3298 120)⟩,⟨(R u65 Z415 65),(R u57 (R u26 Z1244 26) 57),(R (R Z2461 u64 64) u176 176),Z3701⟩,⟨(R u94 Z697 94),Z1566,(R u120 Z2680 120),(R (R Z3971 u14 14) u42 42)⟩,⟨(R u26 Z869 26),(R u101 Z1890 101),(R u121 Z2932 121),Z4092⟩⟩,⟨⟨Z160,(R (R Z1100 u30 30) u150 150),(R u107 Z2256 107),Z3373⟩,⟨Z484,Z1341,(R u121 Z2516 121),Z3820⟩,⟨(R u71 Z739 71),Z1589,(R u62 Z2758 62),Z3994⟩,⟨Z909,(R u37 Z1915 37),(R u60 (R u57 Z3000 57) 60),Z4122⟩⟩,⟨⟨(R u71 Z319 71),(R u71 Z1171 71),Z2325,Z3469⟩,⟨Z546,Z1393,Z2588,(R Z3916 u100 100)⟩,⟨(R Z779 u14 14),(R u94 Z1634 94),Z2824,Z4037⟩,⟨Z947,Z2011,(R u62 (R u57 Z3112 57) 62),Z947⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1002,Z2150,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z366 71),Z1220,(R u107 Z2414 107),Z3641⟩,⟨Z599,Z1553,(R u60 Z2649 60),Z3954⟩,⟨(R u1 Z814 1),(R (R (R Z1787 u3 3) u33 33) u43 43),(R u120 Z2911 120),(R Z4067 u100 100)⟩⟩,⟨⟨(R u65 Z70 65),Z1067,(R u107 Z2218 107),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u65 Z430 65),(R u57 Z1253 57),Z2469,Z3745⟩,⟨(R u7 Z710 7),Z1572,(R u37 Z2703 37),(R Z3979 u14 14)⟩,⟨Z877,(R u101 Z1896 101),(R u121 Z2936 121),(R Z4104 u100 100)⟩⟩,⟨⟨Z178,(R u7 Z1135 7),(R u37 Z2278 37),Z3386⟩,⟨Z499,(R (R Z1364 u28 28) u155 155),(R u121 Z2529 121),Z3825⟩,⟨(R u71 Z746 71),Z1594,(R u62 Z2773 62),Z4002⟩,⟨(R Z916 u90 90),(R u101 Z1937 101),(R u57 Z3012 57),(R Z4133 u42 42)⟩⟩,⟨⟨(R u71 Z327 71),Z1177,(R (R Z2351 u14 14) u42 42),Z3491⟩,⟨Z551,Z1437,Z2592,Z3926⟩,⟨Z787,(R u94 Z1647 94),(R u120 Z2834 120),(R Z4041 u42 42)⟩,⟨Z958,(R Z2035 u56 56),(R u121 Z3143 121),Z958⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1018,Z2159,Z3253⟩,⟨(R u71 Z370 71),Z1225,(R u107 Z2427 107),Z3661⟩,⟨Z631,Z1557,(R u60 Z2656 60),(R Z3961 u14 14)⟩,⟨(R u65 Z840 65),Z1822,(R u57 Z2922 57),Z4072⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1075 u69 69),(R u107 Z2222 107),Z3322⟩,⟨(R u26 Z454 26),(R u121 Z1279 121),Z2485,Z3753⟩,⟨(R u7 Z719 7),Z1580,(R u37 Z2712 37),Z3984⟩,⟨(R u26 Z882 26),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),(R Z4109 u100 100)⟩⟩,⟨⟨(R Z189 u100 100),(R u7 Z1145 7),(R u101 Z2304 101),Z3415⟩,⟨(R u107 Z523 107),Z1381,Z2554,Z3896⟩,⟨Z758,Z1600,Z2786,Z4007⟩,⟨Z922,(R u37 (R u7 Z1962 7) 37),(R u121 Z3038 121),Z4147⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1187,Z2366,Z3517⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1469 u30 30) u157 157),(R Z2616 u179 179),(R Z3939 u14 14)⟩,⟨Z794,(R u101 (R u65 Z1703 65) 101),(R u120 Z2841 120),Z4049⟩,⟨Z969,(R u120 Z2057 120),(R u62 Z3166 62),Z969⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z992 u28 28) u148 148),(R u121 (R u107 Z2093 107) 121),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u7 Z341 7),(R Z1205 u56 56),Z2382,Z3550⟩,⟨Z579,(R u94 Z1528 94),Z2641,Z3945⟩,⟨Z799,(R (R Z1734 u33 33) u42 42),(R u120 Z2888 120),Z4055⟩⟩,⟨⟨(R u1 Z45 1),Z1023,Z2168,Z3261⟩,⟨(R u1 Z396 1),Z1235,(R (R Z2456 u64 64) u176 176),Z3670⟩,⟨(R Z647 u69 69),Z1563,(R u60 Z2667 60),(R (R Z3968 u14 14) u100 100)⟩,⟨Z864,(R u37 Z1885 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4083⟩⟩,⟨⟨Z157,Z1089,(R u60 Z2243 60),Z3352⟩,⟨Z477,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z2499 57),Z3773⟩,⟨(R Z728 u143 143),Z1585,(R u101 Z2746 101),(R Z3990 u42 42)⟩,⟨Z897,(R u37 Z1911 37),(R u121 Z2945 121),Z4119⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1161 71),(R u101 Z2317 101),Z3443⟩,⟨(R u107 Z535 107),Z1390,(R (R Z2567 u58 58) u178 178),Z3908⟩,⟨Z776,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2804 u126 126),Z4016⟩,⟨(R Z938 u3 3),(R u101 (R u71 Z1997 71) 101),(R u62 (R u57 Z3106 57) 62),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z997,(R u121 (R u107 Z2106 107) 121),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u71 Z361 71),Z1213,(R u107 Z2409 107),Z3613⟩,⟨Z596,(R (R u94 (R Z1548 u90 90) 94) u126 126),Z2645,Z3950⟩,⟨Z803,(R Z1760 u100 100),(R u120 Z2908 120),Z4060⟩⟩,⟨⟨(R u65 Z65 65),Z1056,(R u107 Z2205 107),(R u120 Z3299 120)⟩,⟨(R u65 Z418 65),(R u57 (R u26 Z1245 26) 57),Z2463,Z3703⟩,⟨Z700,Z1568,(R u120 Z2686 120),(R Z3973 u14 14)⟩,⟨(R u26 Z873 26),(R u101 Z1891 101),(R u121 Z2933 121),Z4094⟩⟩,⟨⟨Z161,(R u94 Z1107 94),Z2262,Z3382⟩,⟨(R Z487 u90 90),Z1358,(R u121 Z2519 121),Z3821⟩,⟨(R u71 Z740 71),Z1590,(R u62 Z2762 62),Z3998⟩,⟨(R Z911 u90 90),(R u101 Z1932 101),(R u60 (R u57 Z3001 57) 60),Z4123⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1172 71),Z2329,Z3471⟩,⟨Z547,Z1425,Z2589,Z3919⟩,⟨(R Z780 u14 14),(R u94 Z1636 94),(R Z2829 u56 56),(R Z4038 u100 100)⟩,⟨Z948,Z2022,(R u57 Z3118 57),Z948⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1004,Z2152,Z3239⟩,⟨(R u71 Z367 71),(R u120 Z1221 120),(R u107 Z2415 107),Z3644⟩,⟨(R (R Z621 u5 5) u14 14),Z1554,Z2650,Z3955⟩,⟨(R u1 Z817 1),(R (R (R Z1791 u3 3) u33 33) u43 43),(R u57 Z2919 57),Z4068⟩⟩,⟨⟨(R u65 Z71 65),(R Z1070 u69 69),(R u107 Z2219 107),Z3317⟩,⟨Z436,(R u121 Z1274 121),Z2482,Z3746⟩,⟨(R u7 Z713 7),Z1574,(R u37 Z2706 37),Z3980⟩,⟨(R u26 Z878 26),(R u101 Z1898 101),(R u121 Z2937 121),(R (R Z4105 u42 42) u100 100)⟩⟩,⟨⟨Z179,(R u7 Z1137 7),(R u37 Z2281 37),Z3388⟩,⟨(R (R Z519 u3 3) u43 43),(R (R Z1365 u28 28) u155 155),(R u121 Z2532 121),Z3854⟩,⟨(R u71 Z748 71),Z1595,(R Z2776 u56 56),Z4004⟩,⟨Z917,(R u101 Z1938 101),(R u57 Z3014 57),(R Z4134 u42 42)⟩⟩,⟨⟨(R u71 Z328 71),Z1182,Z2356,Z3500⟩,⟨Z553,(R (R Z1443 u90 90) u124 124),Z2593,Z3928⟩,⟨Z788,Z1657,(R u120 Z2836 120),Z4043⟩,⟨Z961,(R u120 Z2051 120),(R u121 Z3144 121),Z961⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1019,Z2164,Z3257⟩,⟨Z387,(R u120 Z1226 120),Z2432,Z3663⟩,⟨Z632,Z1558,Z2657,(R Z3963 u14 14)⟩,⟨(R u65 Z843 65),(R Z1839 u164 164),(R u57 Z2923 57),Z4073⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1076,Z2223,Z3324⟩,⟨(R (R Z462 u14 14) u42 42),(R u121 Z1280 121),Z2486,Z3754⟩,⟨(R u7 Z720 7),Z1581,(R u37 Z2714 37),Z3986⟩,⟨(R u26 Z884 26),Z1905,(R u121 Z2941 121),(R Z4113 u100 100)⟩⟩,⟨⟨(R Z190 u100 100),(R u7 Z1146 7),(R u101 Z2307 101),Z3420⟩,⟨Z525,Z1384,Z2560,(R Z3898 u14 14)⟩,⟨Z764,Z1603,(R u120 Z2791 120),(R Z4008 u42 42)⟩,⟨Z924,(R u37 (R u7 Z1971 7) 37),(R u121 (R u107 Z3039 107) 121),Z4148⟩⟩,⟨⟨Z334,Z1193,Z2368,Z3524⟩,⟨(R (R Z571 u28 28) u140 140),(R (R Z1470 u30 30) u157 157),(R Z2618 u179 179),Z3940⟩,⟨Z795,(R u101 (R u65 Z1704 65) 101),Z2843,Z4050⟩,⟨Z970,(R Z2059 u100 100),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z970⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
