import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2019193 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125354526933016) (lf 155653) (lf 155653)) (lf 128105521225897) (lf 119311441764553) (lf 1153058410315055288)) (node (node (lf 1695919) (lf 109963645616186) (lf 1695919) (lf 1695919)) (lf 855785096552431766) (lf 121510330736797) (lf 3408153)) (node (node (lf 10805780631) (lf 138553498501216) (lf 10805780631) (lf 10805780631)) (lf 125907571875973) (lf 1044961022799544484) (lf 3342667)) (node (lf 1008894837821505680) (lf 647239) (lf 7449960551) (lf 3473785))) (node (node (node (lf 1122437) (lf 125354795368476) (lf 1122437) (lf 1122437)) (lf 1053944579064430763) (lf 123709622395033) (lf 8389615709)) (node (node (lf 14027202705) (lf 14228676692) (lf 14027202705) (lf 14027202705)) (lf 1531963) (lf 1008928926708908190) (lf 3408169)) (node (lf 120409073868947) (lf 1646665) (lf 9076870068535266164902) (lf 3539287)) (node (lf 55528088969221) (lf 101553310987325458780586000) (lf 974899) (lf 3506559))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (lf 1360147563759878182) (lf 14967070875) (lf 210014640652382)) (node (node (lf 14295474329) (lf 123158724870216) (lf 14295474329) (lf 14295474329)) (lf 105015911309471) (lf 141302345474265) (lf 3359035)) (node (lf 6375612447) (lf 8560262142083443769480) (lf 7449976939) (lf 3514795)) (node (lf 15369281669) (lf 1531274456545771588) (lf 991351) (lf 1597575))) (node (node (node (lf 9887797121270329483268) (lf 138550008840236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3691405347) (lf 105181121531399715726983244) (lf 3547567)) (node (node (lf 84023517438318590189256710) (lf 16912449615) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 46734412161093) (lf 15772459235) (lf 3195205)) (node (lf 6509830175) (lf 6241787981) (lf 130307900350637) (lf 3285391)) (node (lf 127005875298467) (lf 12618104419007622332438) (lf 2039929) (lf 16644104312)))) (node (node (node (node (lf 1335429) (lf 92369446043676) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 136904298930391) (lf 1024123)) (node (node (lf 5435957261) (lf 117660227125306) (lf 5435957261) (lf 5435957261)) (lf 1107989974220062870) (lf 9298154428528259072156) (lf 3522841)) (node (node (lf 12416458905) (lf 136354877866086) (lf 12416458905) (lf 12416458905)) (lf 8412634141899923931268) (lf 61029808136231) (lf 3342673)) (node (lf 11208532131) (lf 1695943) (lf 131407344681134) (lf 3219847))) (node (node (node (lf 1351813) (lf 94569274638376) (lf 1351813) (lf 1351813)) (lf 130304007577771) (lf 8265118743802991411352) (lf 141304224768221)) (node (node (lf 10109185075051814371347) (lf 15033983072) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 104466155389082) (lf 53332690051105) (lf 3522857)) (node (lf 1286173) (lf 1477224663142154308) (lf 128108608659625) (lf 3195229)) (node (lf 125905424130211) (lf 1728595) (lf 811091) (lf 10469212167))) (node (node (node (lf 22541666230281) (lf 102266124582956) (lf 22541666230281) (lf 22541666230281)) (lf 16040468655) (lf 1810525) (lf 17249009888)) (node (node (lf 1745053) (lf 138551887888456) (lf 1745053) (lf 1745053)) (lf 105015575691422) (lf 9445746397716005191840) (lf 3244349)) (node (lf 10551960966121102983190) (lf 1695949) (lf 15906726059) (lf 3391845)) (node (lf 56627600613411) (lf 186923151433796) (lf 974951) (lf 1695879))) (node (node (node (lf 918828891648401540) (lf 109963377180726) (lf 918828891648401540) (lf 918828891648401540)) (lf 1515685) (lf 139103322218715) (lf 3211535)) (node (node (lf 100615985504407) (lf 125358553464916) (lf 100615985504407) (lf 100615985504407)) (lf 46734143692805) (lf 15772442787) (lf 3227975)) (node (lf 2214830097) (lf 7315628109) (lf 130307497500845) (lf 3457393)) (node (lf 8486322024707362447494) (lf 119311441649815) (lf 25233924214) (lf 92369177608216)))) (node (node (node (node (lf 1335443) (lf 10469531676) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 136903762043033) (lf 1007707)) (node (node (lf 10035389081661512712200) (lf 136351925076026) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 101717107875993) (lf 53332690001951) (lf 3522845)) (node (lf 50031738707987) (lf 56630687899719) (lf 13208400242012120989734) (lf 3473749)) (node (lf 15235113123) (lf 53331750395977) (lf 24696963180) (lf 3441021))) (node (node (node (lf 73735) (lf 13087604776) (lf 73735) (lf 73735)) (lf 130303739076749) (lf 6241869851) (lf 140754468946140)) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (lf 483373) (lf 12986944728738600452128) (lf 3522861)) (node (lf 10805813403) (lf 1477224663142137864) (lf 136904835899593) (lf 3277151)) (node (lf 11611218085) (lf 6107619411) (lf 2056439) (lf 11543085063))) (node (node (node (lf 92918464454789) (lf 11543371820) (lf 92918464454789) (lf 92918464454789)) (lf 12819226791) (lf 53332555767885) (lf 3252619)) (node (node (lf 17044108140563) (lf 14362992726) (lf 17044108140563) (lf 17044108140563)) (lf 581699) (lf 1859683) (lf 3375425)) (node (lf 14966579355) (lf 1794255) (lf 7315742821) (lf 3539301)) (node (lf 56628540137507) (lf 14832836821) (lf 7986798647) (lf 14362402902))) (node (node (node (lf 1187975) (lf 117659958689846) (lf 1187975) (lf 1187975)) (lf 1396180759362289702) (lf 139103053766813) (lf 3326223)) (node (node (lf 6715326495144419672198) (lf 123159664394326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 55531042021381) (lf 59930162274341) (lf 3424585)) (node (lf 53328528744465) (lf 14832738501) (lf 1135037413930401964) (lf 3359091)) (node (lf 162730472685604) (lf 122609976533143) (lf 141303956299961) (lf 10201096216)))) (node (node (node (node (lf 1089541) (lf 13892812828) (lf 1089541) (lf 1089541)) (lf 129205167038635) (lf 136903762026697) (lf 16980598971)) (node (node (lf 11879456905) (lf 1695811) (lf 11879456905) (lf 11879456905)) (lf 16711622825) (lf 105784551419033653416149022) (lf 3227943)) (node (lf 102814874558611) (lf 127008023060679) (lf 9076870068535266394310) (lf 3408215)) (node (lf 55528088969251) (lf 6510223433) (lf 24696946768) (lf 3383707))) (node (node (node (lf 1122439) (lf 116559507521576) (lf 1122439) (lf 1122439)) (lf 1062944631225090188) (lf 14967087323) (lf 1720442135784570974)) (node (node (lf 1286291) (lf 16913031292) (lf 1286291) (lf 1286291)) (lf 1024045) (lf 141302345490653) (lf 3424567)) (node (lf 14832378013) (lf 8560262142083443769540) (lf 1117020816129425576) (lf 3408225)) (node (lf 125905424130181) (lf 14698602707) (lf 2056403) (lf 12482723847))) (node (node (node (lf 110512261243017) (lf 123156845821996) (lf 110512261243017) (lf 110512261243017)) (lf 97318390276241) (lf 68725987057693) (lf 3416479)) (node (node (lf 47830836387863) (lf 15435874383) (lf 47830836387863) (lf 47830836387863)) (lf 1630403) (lf 7181492323) (lf 3506497)) (node (lf 8191210140627843104918) (lf 1925339) (lf 8389501005) (lf 3457383)) (node (lf 100616656707747) (lf 1761367) (lf 16712130743) (lf 15301927012))) (node (node (node (lf 1302663) (lf 136351656640566) (lf 1302663) (lf 1302663)) (lf 11437512780695877238806) (lf 139103322218701) (lf 3211543)) (node (node (lf 153933775577110) (lf 138552827412566) (lf 153933775577110) (lf 153933775577110)) (lf 125907840344261) (lf 1603340847750348836) (lf 3162443)) (node (lf 123705863954589) (lf 14832738445) (lf 7449960495) (lf 3375481)) (node (lf 101716168335525) (lf 9076770979996205891734) (lf 141303956054201) (lf 13892780056))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126454038577176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6789194545579406164104) (lf 136903762043093) (lf 1121531562716496056)) (node (node (lf 927837191354318982) (lf 12482895930) (lf 927837191354318982) (lf 927837191354318982)) (lf 1107989974287311014) (lf 139103053717661) (lf 3424537)) (node (node (lf 10268893321) (lf 126459138850916) (lf 10268893321) (lf 10268893321)) (lf 125908377247941) (lf 1062975421309026468) (lf 3178833)) (node (lf 1335331) (lf 778319) (lf 7449960495) (lf 3506553))) (node (node (node (lf 13221568645) (lf 126454307012636) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 136904298930329) (lf 8389501021)) (node (node (lf 1204243) (lf 14362001475) (lf 1204243) (lf 1204243)) (lf 11585104749883086422042) (lf 1004422578034032798) (lf 3424553)) (node (lf 981871590655615122) (lf 44535120453701) (lf 9076870067985174806694) (lf 3359067)) (node (lf 55528357404677) (lf 123709085556937) (lf 1007715) (lf 3539327))) (node (node (node (lf 22541666164741) (lf 136350717116456) (lf 22541666164741) (lf 22541666164741)) (lf 11879702699) (lf 14698569883) (lf 141304224751841)) (node (node (lf 1253509) (lf 125357748158536) (lf 1253509) (lf 1253509)) (lf 105015844192430) (lf 141302345441441) (lf 3391803)) (node (lf 2080595991) (lf 8560262142083443753096) (lf 7315742763) (lf 3539297)) (node (lf 8412490009117514285188) (lf 186923151433810) (lf 8121147495) (lf 13422878792))) (node (node (node (lf 95118293082253) (lf 102266795671606) (lf 95118293082253) (lf 95118293082253)) (lf 3691405331) (lf 105180088500219139439820828) (lf 3383707)) (node (node (lf 84023517546408279781031942) (lf 16913129596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 55530505183301) (lf 15369789603) (lf 3227973)) (node (lf 18143888220177) (lf 7315529805) (lf 139104127639725) (lf 3375473)) (node (lf 127005875364007) (lf 12618104422856248573974) (lf 25233924214) (lf 16912449543)))) (node (node (node (node (lf 1597573) (lf 94568469331996) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 123709622509721) (lf 8389615723)) (node (node (lf 2214731785) (lf 123157785346106) (lf 2214731785) (lf 2214731785)) (lf 12416639145) (lf 1826911) (lf 3195163)) (node (node (lf 14564139161) (lf 138553901154406) (lf 14564139161) (lf 14564139161)) (lf 8412670170696942895236) (lf 13208400242012121219142) (lf 3375445)) (node (lf 11476967587) (lf 1827023) (lf 131407076245678) (lf 3375485))) (node (node (node (lf 1613957) (lf 100066832859176) (lf 1613957) (lf 1613957)) (lf 130303739125925) (lf 9150562459341049888920) (lf 141304224653533)) (node (node (lf 1237139) (lf 15301640259) (lf 1237139) (lf 1237139)) (lf 137451705688234) (lf 53332689952801) (lf 3195179)) (node (lf 2214830107) (lf 12101424440460528091144) (lf 136904835915977) (lf 3277149)) (node (lf 11611185315) (lf 5839167571) (lf 811059) (lf 10470088732))) (node (node (node (lf 40133852274697) (lf 11543273516) (lf 40133852274697) (lf 40133852274697)) (lf 11745452199) (lf 53332555817045) (lf 3187075)) (node (node (lf 1745029) (lf 14227767375) (lf 1745029) (lf 1745029)) (lf 2621472) (lf 9445746397716005126304) (lf 3277117)) (node (lf 12819112095) (lf 1679555) (lf 16040943787) (lf 3424613)) (node (lf 30239724216359) (lf 119311307530437) (lf 974935) (lf 14227767303))) (node (node (node (lf 385041) (lf 12214460470) (lf 385041) (lf 385041)) (lf 1507492) (lf 123709890977949) (lf 3244303)) (node (node (lf 118209782161559) (lf 126458065109076) (lf 118209782161559) (lf 118209782161559)) (lf 55530236715013) (lf 8634112179769926238370) (lf 3342663)) (node (lf 53328528777233) (lf 14027432133) (lf 139104127393965) (lf 3482023)) (node (lf 1384489) (lf 122609976631495) (lf 3080313) (lf 94568200896536)))) (node (node (node (node (lf 1597587) (lf 13087506460) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 123709622493385) (lf 1007675)) (node (node (lf 9731940489) (lf 138550948364346) (lf 9731940489) (lf 9731940489)) (lf 136901614297257) (lf 6510338079) (lf 3359007)) (node (lf 10404224882845128286226) (lf 98530627489893313900199942) (lf 128108608643239) (lf 3490133)) (node (lf 1017906985415508131) (lf 5436448841) (lf 202317522370640) (lf 3473789))) (node (node (node (lf 188423) (lf 109962437656616) (lf 188423) (lf 188423)) (lf 792728653582860428) (lf 6376087635) (lf 139105000063196)) (node (node (lf 14161240211) (lf 16643981379) (lf 14161240211) (lf 14161240211)) (lf 483357) (lf 1585320401457348640) (lf 3457327)) (node (lf 10537361549) (lf 128107668906183) (lf 136904835899561) (lf 3318163)) (node (lf 125905692598437) (lf 14430150867) (lf 2023651) (lf 11543830572))) (node (node (node (lf 110510650499205) (lf 13892943916) (lf 110510650499205) (lf 110510650499205)) (lf 16040452263) (lf 68725987057749) (lf 3285391)) (node (node (lf 30238247673875) (lf 15033172047) (lf 30238247673875) (lf 30238247673875)) (lf 680003) (lf 6913040483) (lf 3408193)) (node (lf 12819095703) (lf 1925327) (lf 8389501029) (lf 3359079)) (node (lf 56628540203047) (lf 14564368581) (lf 7986667575) (lf 15033171975))) (node (node (node (lf 1302673) (lf 123157516910646) (lf 1302673) (lf 1302673)) (lf 1396180759362289686) (lf 123709890928845) (lf 3490065)) (node (node (lf 7895918115861830975622) (lf 125358687682646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 97926090784102505085681668) (lf 1603340847750594628) (lf 3457353)) (node (lf 6509830169) (lf 15906480325) (lf 1957999) (lf 3391859)) (node (lf 1333088032240467976) (lf 9076798002144061571270) (lf 136905775456473) (lf 13087473688)))) (node (node (node (node (lf 2483101701) (lf 116558702215196) (lf 2483101701) (lf 2483101701)) (lf 102816082649251) (lf 119311307448473) (lf 16846250171)) (node (node (lf 14026940553) (lf 1597519) (lf 14026940553) (lf 14026940553)) (lf 16711622809) (lf 123710025195735) (lf 3309863)) (node (lf 120409073885339) (lf 7896134315035445444742) (lf 9076870068535266394278) (lf 3424599)) (node (lf 55528357404707) (lf 53331750363153) (lf 1007735) (lf 3408255))) (node (node (node (lf 1237127) (lf 117659019165736) (lf 1237127) (lf 1237127)) (lf 1062946280693858444) (lf 14832853147) (lf 210014909153390)) (node (node (lf 1745043) (lf 13893173320) (lf 1745043) (lf 1745043)) (lf 1024029) (lf 141302345490649) (lf 3473719)) (node (lf 14832345229) (lf 7969930299079227113608) (lf 1049465172316979368) (lf 3440993)) (node (lf 11611185285) (lf 14430134419) (lf 1859795) (lf 12483354682))) (node (node (node (lf 6198790635083801870468) (lf 125355869110316) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318457409680) (lf 68725718556749) (lf 3449251)) (node (node (lf 47832447000599) (lf 15436734566) (lf 47832447000599) (lf 47832447000599)) (lf 1728707) (lf 6913024035) (lf 3522881)) (node (lf 1318945) (lf 1053962173398220994) (lf 8389500973) (lf 3506535)) (node (lf 127004935774371) (lf 52232641372183) (lf 16577781975) (lf 15435874311))) (node (node (node (lf 1433735) (lf 138550679928886) (lf 1433735) (lf 1433735)) (lf 135802505339063) (lf 123709890863261) (lf 3227927)) (node (node (lf 153933305790472) (lf 125359358771296) (lf 153933305790472) (lf 153933305790472)) (lf 112713432342661) (lf 130307766132901) (lf 3195211)) (node (lf 123705863938201) (lf 15906480269) (lf 909415) (lf 3408249)) (node (lf 128104447402149) (lf 9076798002144061472918) (lf 136904835801273) (lf 116558433779736))))) (node (node (node (node (node (lf 1106053) (lf 136349643374616) (lf 1106053) (lf 1106053)) (lf 8560118009301034123428) (lf 119311441764505) (lf 1153058409375531192)) (node (node (lf 1187857) (lf 13893058618) (lf 1187857) (lf 1187857)) (lf 1107989974287310998) (lf 139103053652125) (lf 3473689)) (node (node (lf 14563877015) (lf 136354743648356) (lf 14563877015) (lf 14563877015)) (lf 125908377182341) (lf 1062977070777794724) (lf 3211601)) (node (lf 2617548835) (lf 909391) (lf 7449927727) (lf 3539321))) (node (node (node (lf 1155205) (lf 136349911810076) (lf 1155205) (lf 1155205)) (lf 7315234853) (lf 136903761928345) (lf 1711436586065690716)) (node (node (lf 1812127763) (lf 14362894422) (lf 1812127763) (lf 1812127763)) (lf 105015911211163) (lf 1843297) (lf 3457321)) (node (lf 981886983818403986) (lf 44535120453641) (lf 136904835916005) (lf 3490139)) (node (lf 95119098552483) (lf 123709085524113) (lf 1007699) (lf 10200743943))) (node (node (node (lf 40133852209157) (lf 138549740404776) (lf 40133852209157) (lf 40133852209157)) (lf 11879702695) (lf 16846119067) (lf 17249042680)) (node (node (lf 1745049) (lf 126457259802696) (lf 1745049) (lf 1745049)) (lf 105015844192414) (lf 9445746397716005191888) (lf 3522875)) (node (lf 6375596059) (lf 745539) (lf 16040960235) (lf 3195235)) (node (lf 1368103) (lf 186922681647172) (lf 8121147479) (lf 1695751))) (node (node (node (lf 112711552966797) (lf 12214362166) (lf 112711552966797) (lf 112711552966797)) (lf 3959840803) (lf 105181121531399715726917660) (lf 3326221)) (node (node (lf 100615582834835) (lf 117661971955796) (lf 100615582834835) (lf 100615582834835)) (lf 42336097181701) (lf 15772475619) (lf 3162439)) (node (lf 2214830105) (lf 6241755205) (lf 139104127590605) (lf 3408241)) (node (lf 6715398561535624495238) (lf 119311441748167) (lf 25233924214) (lf 16912539772)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 10994736874783114616866) (lf 136903762043081) (lf 8389615707)) (node (node (lf 5435957257) (lf 125356808634426) (lf 5435957257) (lf 5435957257)) (lf 12416639129) (lf 6510338139) (lf 3244315)) (node (node (lf 7969822190145161576584) (lf 138555109113976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8412670172895966150788) (lf 13208400242012121219110) (lf 3391829)) (node (lf 15235063971) (lf 1958095) (lf 7449976913) (lf 3391869))) (node (node (node (lf 13221798021) (lf 102265856147496) (lf 13221798021) (lf 13221798021)) (lf 130303739125901) (lf 1794139) (lf 1153060609606910172)) (node (node (lf 1269907) (lf 15302418532) (lf 1269907) (lf 1269907)) (lf 137451705688218) (lf 53332555735073) (lf 3309867)) (node (lf 6241394717) (lf 1477220814650114056) (lf 136904835915945) (lf 3211615)) (node (lf 125905692565667) (lf 6107603027) (lf 679987) (lf 11274616839))) (node (node (node (lf 40134926016521) (lf 13087637548) (lf 40134926016521) (lf 40134926016521)) (lf 12819226795) (lf 68725718605909) (lf 3195139)) (node (node (lf 954848893111255172) (lf 14228774996) (lf 954848893111255172) (lf 954848893111255172)) (lf 1597507) (lf 9445746397715736690848) (lf 3326269)) (node (lf 10671579287) (lf 1794253) (lf 9224444023324234498218) (lf 3457381)) (node (lf 56628003282983) (lf 14832804051) (lf 974903) (lf 14228185172))) (node (node (node (lf 385055) (lf 13893025846) (lf 385055) (lf 385055)) (lf 1499191) (lf 139103053766869) (lf 3260687)) (node (node (lf 118209782145171) (lf 136353669906516) (lf 118209782145171) (lf 118209782145171)) (lf 55531042086981) (lf 1876069) (lf 3375433)) (node (lf 6509830173) (lf 14832771277) (lf 1135037413930598604) (lf 3506545)) (node (lf 22542605918217) (lf 122609976631447) (lf 141303956300009) (lf 100065759117336)))) (node (node (node (node (lf 1597603) (lf 109961632350236) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 136904298930389) (lf 16980599019)) (node (node (lf 10805715085) (lf 13422362691) (lf 10805715085) (lf 10805715085)) (lf 136901614297241) (lf 6376087639) (lf 3178785)) (node (lf 10404368998033204142098) (lf 98531217785703672605851654) (lf 128108608413863) (lf 3539285)) (node (lf 1351717) (lf 6510223437) (lf 202317522370640) (lf 3539325))) (node (node (node (lf 319495) (lf 11274936360) (lf 319495) (lf 319495)) (lf 1062946280693907620) (lf 6376087579) (lf 140754468831452)) (node (node (lf 10537345171) (lf 16644595832) (lf 10537345171) (lf 10537345171)) (lf 1024059) (lf 1585320401457250336) (lf 3359031)) (node (lf 14832345243) (lf 128106595147913) (lf 128108474212521) (lf 3342687)) (node (lf 11342749829) (lf 14698586323) (lf 2023635) (lf 12214255623))) (node (node (node (lf 92919001325701) (lf 116559775957036) (lf 92919001325701) (lf 92919001325701)) (lf 16040583343) (lf 53332555767837) (lf 3326211)) (node (node (lf 47830433718291) (lf 15034081376) (lf 47830433718291) (lf 47830433718291)) (lf 811075) (lf 7181475939) (lf 3440961)) (node (lf 14966579351) (lf 1794243) (lf 7315693645) (lf 3408231)) (node (lf 88859811084653856798556166) (lf 14832804037) (lf 16712130791) (lf 15033491552))) (node (node (node (lf 1433745) (lf 125356540198966) (lf 1433745) (lf 1433745)) (lf 11437512780695877238806) (lf 139103322218709) (lf 3490067)) (node (node (lf 1253401) (lf 126458199326806) (lf 1253401) (lf 1253401)) (lf 97926681079912863791333380) (lf 1603340847750594596) (lf 3490121)) (node (lf 6509830161) (lf 13758931085) (lf 7449960551) (lf 3424627)) (node (lf 162730472685576) (lf 8191327264458147414166) (lf 141303956185305) (lf 109961363914776)))) (node (node (node (node (lf 4630585349) (lf 117658213859356) (lf 4630585349) (lf 4630585349)) (lf 129205167022243) (lf 136903762026649) (lf 16846119099)) (node (node (lf 11879587985) (lf 1695939) (lf 11879587985) (lf 11879587985)) (lf 136901614182553) (lf 123710025195679) (lf 3326247)) (node (lf 102815008776339) (lf 8486430125394151096454) (lf 8781695141208057757862) (lf 3473751)) (node (lf 24741763391493) (lf 5436416017) (lf 974947) (lf 3441023))) (node (node (node (lf 1368199) (lf 123156577386536) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 14967070931) (lf 210014909153374)) (node (node (lf 10537345157) (lf 116561655005256) (lf 10537345157) (lf 10537345157)) (lf 1423205655862673436) (lf 141302345490641) (lf 3506487)) (node (lf 990879889489084556) (lf 8560226109437932765320) (lf 1117020815994978472) (lf 3473761)) (node (lf 15369347237) (lf 8043744303020015894674) (lf 137455464104146) (lf 1597447))) (node (node (node (lf 7379382255801213173892) (lf 126455380754476) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 97318457376912) (lf 51132995575837) (lf 3482023)) (node (node (lf 47832446984211) (lf 16643981391) (lf 47832446984211) (lf 47832446984211)) (lf 1859779) (lf 106993846205060452603936802) (lf 3547567)) (node (lf 2214846493) (lf 1679437) (lf 110016824868412175078228012) (lf 3539303)) (node (lf 100617059377319) (lf 12618104422856248672326) (lf 16577781943) (lf 15436144742))) (node (node (node (lf 1433759) (lf 12482797626) (lf 1433759) (lf 1433759)) (lf 101717107859607) (lf 139103322218653) (lf 3277079)) (node (node (lf 1261025489527685128) (lf 126458870415456) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 125908377215173) (lf 1062977070778040516) (lf 3244363)) (node (lf 123705863938193) (lf 1695823) (lf 7449927727) (lf 3424633)) (node (lf 101716705222823) (lf 9076798001593970114710) (lf 1153058410315186392) (lf 117657945423896))))) (node (node (node (node (node (lf 1204357) (lf 138548666662936) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 123709622509769) (lf 2056315)) (node (node (lf 1140957193) (lf 116560715481146) (lf 1140957193) (lf 1140957193)) (lf 1107986675685179542) (lf 8265136760400524181660) (lf 3490073)) (node (node (lf 119307280507017) (lf 138553766936676) (lf 119307280507017) (lf 119307280507017)) (lf 7822338331541218279556) (lf 1892455) (lf 3244369)) (node (lf 2885984291) (lf 1712335) (lf 131407411994799) (lf 3187075))) (node (node (node (lf 13221601413) (lf 138548935098396) (lf 13221601413) (lf 13221601413)) (lf 11068532857727317475340) (lf 9150593986187843240136) (lf 141304224768237)) (node (node (lf 5570256915) (lf 15033172035) (lf 5570256915) (lf 5570256915)) (lf 138001260044443) (lf 53332690051153) (lf 3506473)) (node (lf 981886983952621714) (lf 44535120437257) (lf 128108608659657) (lf 3178845)) (node (lf 11342749859) (lf 1008921229322190992) (lf 1007667) (lf 10201653272))) (node (node (node (lf 40134925950981) (lf 100067101294636) (lf 40134925950981) (lf 40134925950981)) (lf 12819243183) (lf 9224371956933029675162) (lf 17249042656)) (node (node (lf 1286277) (lf 136352864600136) (lf 1286277) (lf 1286277)) (lf 105015844126878) (lf 8302034753247350751392) (lf 3195197)) (node (lf 6375596055) (lf 12175328519692063703106) (lf 15906726115) (lf 3375461)) (node (lf 30239321546787) (lf 1531274456545771588) (lf 8121147447) (lf 1105999))) (node (node (node (lf 918820095555379332) (lf 13087719478) (lf 918820095555379332) (lf 918820095555379332)) (lf 3959840787) (lf 123709890978005) (lf 3162383)) (node (node (lf 118207768879251) (lf 123159530176596) (lf 118207768879251) (lf 118207768879251)) (lf 55531042054213) (lf 15504007331) (lf 3211591)) (node (lf 53328528777241) (lf 7315497029) (lf 139104127590573) (lf 3441009)) (node (lf 8486285992611741450374) (lf 122610110881943) (lf 25233924214) (lf 85772107743256)))) (node (node (node (node (lf 1335431) (lf 102265050841116) (lf 1335431) (lf 1335431)) (lf 96218878664867) (lf 119311441666201) (lf 1007723)) (node (node (lf 5436088337) (lf 126456320278586) (lf 5436088337) (lf 5436088337)) (lf 16711622839) (lf 6510338135) (lf 3391773)) (node (lf 1269787) (lf 1630279) (lf 13208400238163494748198) (lf 3424597)) (node (lf 11476983971) (lf 1712209) (lf 202317522370640) (lf 3416479))) (node (node (node (lf 1105927) (lf 11274838056) (lf 1105927) (lf 1105927)) (lf 130304007577765) (lf 6376104027) (lf 140754468946156)) (node (node (lf 1728659) (lf 15435874371) (lf 1728659) (lf 1728659)) (lf 137451504222362) (lf 1585320401457348688) (lf 3391789)) (node (lf 10478164982626875817996) (lf 1477224663142154248) (lf 128108608430249) (lf 3244383)) (node (lf 15369281699) (lf 5704933395) (lf 13651140118577370775602) (lf 11275395112))) (node (node (node (lf 40134926082057) (lf 109962706092076) (lf 40134926082057) (lf 40134926082057)) (lf 16040452267) (lf 51133398294557) (lf 3227907)) (node (node (lf 1237015) (lf 14362001487) (lf 1237015) (lf 1237015)) (lf 565315) (lf 9445746396616225063072) (lf 3350935)) (node (lf 12819095707) (lf 1925325) (lf 1941613) (lf 3506533)) (node (lf 56628540153895) (lf 14295916741) (lf 7986798679) (lf 14362001415))) (node (node (node (lf 9961593105864873607174) (lf 116560447045686) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1396146124410372118) (lf 121510733455517) (lf 3293455)) (node (node (lf 118209782210711) (lf 138552693194836) (lf 118209782210711) (lf 118209782210711)) (lf 46734412128261) (lf 55531981545509) (lf 3408201)) (node (lf 2214797329) (lf 15906513101) (lf 1067481769849749676) (lf 3539313)) (node (lf 1333088032240467976) (lf 118211661586583) (lf 141303956299993) (lf 102264782405656)))) (node (node (node (node (lf 873787397950718084) (lf 10469629980) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204227498147) (lf 123709622493337) (lf 16980599003)) (node (node (lf 14026940557) (lf 13423370312) (lf 14026940557) (lf 14026940557)) (lf 12416524441) (lf 6376054815) (lf 3211559)) (node (lf 102815008792731) (lf 98531217821735768159698950) (lf 127008828350631) (lf 3359063)) (node (lf 24741763391523) (lf 5436448785) (lf 24696963152) (lf 3359103))) (node (node (node (lf 581639) (lf 13892911144) (lf 581639) (lf 581639)) (lf 1062946280693907596) (lf 104576584825608357357961242) (lf 8255299679)) (node (node (lf 1253523) (lf 16912449603) (lf 1253523) (lf 1253523)) (lf 368669) (lf 1585320401323032608) (lf 3408183)) (node (lf 10805813389) (lf 128107668971721) (lf 136904835670185) (lf 3375457)) (node (lf 15369314469) (lf 14295916691) (lf 2056419) (lf 12214919222))) (node (node (node (lf 92919001391241) (lf 117659287601196) (lf 92919001391241) (lf 92919001391241)) (lf 97318524526761) (lf 53332555702301) (lf 3350935)) (node (node (lf 30238650343447) (lf 15302516836) (lf 30238650343447) (lf 30238650343447)) (lf 1614019) (lf 6778806307) (lf 3473729)) (node (lf 14966841503) (lf 1925315) (lf 7315693613) (lf 3424615)) (node (lf 88859811120685952352403462) (lf 990910679573217476) (lf 16712130775) (lf 15301640199))) (node (node (node (lf 1695889) (lf 126456051843126) (lf 1695889) (lf 1695889)) (lf 1396180759362191382) (lf 123709890928797) (lf 3522835)) (node (node (lf 18143619768329) (lf 136353804124246) (lf 18143619768329) (lf 18143619768329)) (lf 117111747322053) (lf 1603336999258325028) (lf 3539273)) (node (lf 87046200935750735069642768) (lf 15906611405) (lf 909419) (lf 3252619)) (node (lf 162730472669192) (lf 9076798002144061571222) (lf 141303956185273) (lf 10201194520)))) (node (node (node (node (lf 4630814725) (lf 123155772080156) (lf 4630814725) (lf 4630814725)) (lf 1053937981860438178) (lf 136904298930377) (lf 2072701)) (node (node (lf 14027071633) (lf 14227767363) (lf 14027071633) (lf 14027071633)) (lf 1116994424628641944) (lf 123710025162911) (lf 3375401)) (node (lf 120409073901723) (lf 8486466157489704943750) (lf 9076843046387410583718) (lf 3490135)) (node (lf 55528357437477) (lf 6510223377) (lf 974931) (lf 3473791))) (node (node (node (lf 1630343) (lf 125355600674856) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 16846151899) (lf 210014909087838)) (node (node (lf 1286297) (lf 117661166649416) (lf 1286297) (lf 1286297)) (lf 105015911309487) (lf 141302345490593) (lf 3522871)) (node (lf 2214846487) (lf 8560262138234951729288) (lf 1925227) (lf 3490145)) (node (lf 125905692565637) (lf 1744981) (lf 2023543) (lf 1105987))) (node (node (node (lf 1155085) (lf 136350985551916) (lf 1155085) (lf 1155085)) (lf 3959873587) (lf 68725718556701) (lf 3514795)) (node (node (lf 47832447049751) (lf 16644694136) (lf 47832447049751) (lf 47832447049751)) (lf 1613893) (lf 15504023779) (lf 3178821)) (node (lf 2214846489) (lf 5436448837) (lf 139104127639781) (lf 3195245)) (node (lf 127005875314855) (lf 12618104422856248672278) (lf 16577650871) (lf 16643981319))) (node (node (node (lf 1695903) (lf 13087752250) (lf 1695903) (lf 1695903)) (lf 105015642742935) (lf 139103053717709) (lf 3375385)) (node (node (lf 153933775577096) (lf 136354475212896) (lf 153933775577096) (lf 153933775577096)) (lf 117111478853765) (lf 1062977070778040484) (lf 3260747)) (node (lf 725166411895472272) (lf 663631) (lf 909359) (lf 3449251)) (node (lf 128105521160359) (lf 123709622509781) (lf 1153058410315186360) (lf 123155503644696))))))
set_option maxRecDepth 524288 in
private def p2019193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b2e2ba892a89b7136426d892a9593114c1e14ac7927a1a22302c41f0c092ae61a0852100822ae2562c5a507852b0e06b80d312692b060e28286951b0b9c5464abf8b5a0f0a55ec7170d3d2aee2048600957307140fa4ab783b2261a344c0db0ba609ca341c77f0d05198633086888cd319a40374ab586222ace269850a924f0b7c19646638cc6174c06d8926956314ac2fe4aaf80ca08e2352c41f0c01197632e86a4955b01bc38187870ccd2aae0ef8282955306244c34aa786de0db431a4aa58b8a0eac2f48aa393560f0a550c5b709fe17dc13546a38efe1a8a54fc3750a052a764c084b6953707dc1658937926e1a8a54cc39902e60cc41658a97926e1bc254ac399096d2a4e07682868dfb1bf41a349af935e29e2548c17312a3013c0fb80ff0d4a1dac342470d92a21c32547c7490d412a3626984f2947718542db85b114752a2e07583f8951310943014a8785ce13e2542c17301f129760588a5c9507115453c4a818aae13d253fc4f714fb16a41e24a7b85ce26da53cc2e7079129de0b38a6c94eb0b7c1e44a738b6229c620f8a6f8a6217f2536c04f01fd29ae14a8a6988461802533c0eb05220a12532c1d90505298e0ce81f68dff1cac329c3470ca61bfa530c0650475297e0e5827094bb05340934a5b809e17ac49680fa94b317ac07c892d8f061a1e3a086868c5b16dc270892d0c59295e49b868294ab086411c4a5387320cba528c0eb050d293e26f85db0632149c28f4a2d8baa14ac5164a4d8ba2073c1384a4b806600d413a4a49879e0c1a523c1cf03e12916292851a9487173c2bd848f0b2e0f743b187178f321c5a520c0ad147f10ec0914a3d89be0bf429385009477146428f82530b1128e624d83b907e528de1da83d68df30bdc1eb464b8c961be41a34a358af6123c31f4a3389a613d2518c39f0b3128be18f852f0635093e2a2858904aa093c1554a2d863227842dd851e945717342bd891e9453022c1654a2782a211042504a2587560f7a320c32d011a0ca231fc6410b3618fa511c5a10b4e18f2510c5c10bcd0826129824904111c3e3bf870e943f17341394a1d908a0aec4874a1b87520fda507ca0f0106045c16082ac941f08445074a198b6e18ca50bc31907f9285623e87e69427138c27f4a119382166237dc6fb068d283e15f82aa941b0ac44494a0b92020ae442c4a098c9218c2503c215055d281616482ac9407123c31e49f3855a0abc0a589f29403095c04149ff83ba0afc14049fd853a14dc4fa490f817e2022450c8a10f9a243a4fdc7e1116a243a1d1c3a3099d263e2e285e68ea7263c3a949f983ba020a4fbc5d90c0527d6212860493e7093404149f18352081a4f7c1bd13db159c27f468f8f1e1a3a492c7a70fe6249232cc6590ef6179a4f5c1df040d27a60db826a93cf108c4d249e58cc61d4c2bd850c8e9b1d342f2865d0f01278e15b885893c30c642ed83f893bf17542eb831e93bb16c415649db85fa14024ecc1d9050d275e30c82ac93ab005c4e9c2d705b20cfa4e8c233046a0dec03349cf8e9a1dac38849cd83b20a024e5c2471393052c04149c7870e0e241a046918cc21a424e2c5990e1a1e3c3b249c38b3213e44e0c7650e931e3c3a4490f852e243a4dfc1a704d526f60d5826a86d70d0419f836b061926ee15d8844937311544d7465b8cb61cea4dbc3ab078926d614b89b3836209aa49cc939059526c632d877d0bc9253e16586db929e1b6a345c7890d151abe3c786ae935f12dc4bec97d0e1926b62b3862e8d571e24355449d893a111a4d5c92f0ef526a606288ec934f228400b49a58c8618124d1c7cd119a020a3a5c77f0e9521fe43f87bb002d268614d82971085267e212840f11ed267629a8297036e081a4cdc28f0bb218024ccc5d50a4a17f24cbc9750e6d2636067898d04e9265649d869e9327054409149918bae100c300498f8f321d8a4c6c0f90d6b1ad43cc867e931701bc1a3866913131e2437d498785060a1c0a980f2879716ec1e58500930b120c31849838baa14942ff49818db21cfe3a0873e92ff1074301497d8f1e1ce24bdc3b307f125e64ba876292ab0b2c3cbc9550f2d259636d89650c791d5e3bf87568d7f198435f497788aa05b425949758f321e5a492c26b017624924b9c7570efe1e724b8c6190b7925be3bf877c92db053405880f092d7153c4b4c57b0b21259e24784b292cb19843d14963890618ca4b0c79d0d731dfc35c495f83be0a0c28f852109ca09542c4495d87be256e3ce89598efe1c6a4abc173059525563cc86d092a70ecc1f949518f1e1a023b8c7710b5d19c6375865780de195c338494f8bd219843c2471385be0f1232fc65f0e2525363c7878c92970a544a4c41d0c01251e49d8778928b0a3c2ff4943853217fa4a0c747127f1e643a9493d8da224ee3cc86b492731df449bc77f0da924d6001806f0c9a1e2433446518006193e328864e92671dac3a649318cc21b6a497c78f0e1924b6234847906b524ae00183470c9e1ddc37e49298f1a1e3c3bd49278d6a09ca0bcc17d02f2020a492c1a7036a005a491c881111a221c17383c09243062c10f835786ae005a48fc1cf0a1a16ac138491d8ba6246e06d83e09233074c2be850c8923037c248891787be16b41394457872a115c25b491585fa0f5a489c89112230ac442f490f84d602dc06181a7002d) (ReplayFast.packedGroup 6 0x2cf600a801310fd2cee12f82b3104e2ce4321881f02e6173430982cb0da21b5449d89750de21a245268a1f04e218f440e8823019e07142458a2d07ea20541878b22967318c431a86150c2e15ac59bc01500261d1257ac0ff01f2010c0248b3708aa12dc1e4837f059e28bc57a8270966f229c4698a2f11352cd645885fd1662242c599c52b11912cc631886350b72185430b856b143e005400980cf0ebe0b641fc4b2f910e2cb6159881a9647013c5294ad18c6218d430a86170ad61f0600a87c095870acc4044a2f839628ba524c01500261daa517c1c713a5277e1cc89c98d062b424d3c5990d461d9a4afc3810ce20c5a45cc89d07e922a6454880b116b0ac440748b18baa175c47a48ad8a4a137c28084ff06e60c1a454c2b3056e2122452c0cf038a28b244ec0cf143d226e2e68270912f195c39a46cf859a1b3c49a4867842a06940ec81930b660a1c14180e9057e020c02b825904050a0614082850b621774155821503cd213610a864f002920c630e844690270fd41fb85db06391fce27085bc8fb318743ec82ac893b0ed430e811f08ce127221dc43b0c3a0aba28ec51d0b6614823ecc12106a91f3646682150432002c3e0c0130f1d1ef610882150e46020a3d5c5dd12bd1e662e98b22802f1f5400b47758fca1dd23b9c7a70ee51dae3f0876a8ed31edc3b4478f8f9a269a3afc7d10ebd1d663ee87588e8b1eac3a247418fb21d02399c7af0e651ca63d987288e4b1f0c39247898c2e27223c3c02b14911c7e1c48a2e86b71f241ad46cf8f8e1c7a017c02f0d9d0b6601f82d8859b1efc166477f84aa2b0a3bbc38913bd0c7e1c4831e86370e2418d431d87120c72391c7c90e450c5e1c08316862b0e0418a431387020c4a18bc2d1062d0c56168831486270b44189435b8f820d6a00ac01506b5002e005835a8027004c1ad40179152005a3bac8b9002d1dce3f980168ed722d400b476990ce005a3afc8a5002d1d6645880168e8b204c00b4741915a005a399c831002d1ca642680168e4b225c00b4723913a005a38fc89b002d1b3e3de801686ab0d5400b42d985b2005a166c2cd002d0b6e16d801686970d2c00b42d785ae005a16ec2dd002d000e36780028d9b1b3c366469d8d9e1a72332c6cf0cc901be399806e8d331ddc34c467b8eee19ea374c7770dd113763c484dc8df71e2437d464d8f12193237ac7890ebd1b963c487288dc31e2437046c78f121b1a333c7870ccd1b763c386e481531b7405446a98dba1aa2358c6dd0d6116be3bf85ae8de31dfc37846738f1e19ca361c78f0d8519be3a0866e8cd71d0433540918e820242379c7410e3d1ace3a086f484831dac12046938ed61da233bc76b0eb119d63b586f2886f1e6421b41498f3205222d7c7750b5d19ce3b985ae89bb1d1426e44378e4610da337c725086d0906359824082931a4c0a440a98cee02a2335c67501510246339809080df19bc03746678cce01ba32ac66b00dd000e32a8002958715142c4495f8516257a4fcc29113f1274e0198ac28923174c24844db85aa136a127c38d049d0dae4e9836a8c5b0b7431649198ba2246256fc5d715bd27261da89c894930b5c5244a2d881a28b252ac56314a928be16c8a2e943f097c50f499d80b226720ebc03503ad075601a81d489bb0b5426e42f5859e0bd224cc38309310bce16782f2862f00dc18b4315806e0c52189c03706250e861bf83a081c700cc07140e18066038256cc5d915b1277e16c89de860f0b5c183405b8072016a02ec03900b90e9e1c383a681e700ec07940f1807603c20f4c03d03d1079e01e81e683cb00f40f244a1871612821dec2db07790c2616b830886170b5c1854589871a16222c5c38d0b1513ae16e84ea89470e2c251431f85b20c7a18dc2d906350c7616c831c948304d45204a278716289a4b6c03b12d92c761c5838716392cae2bd8b2989a61432593c3fd11a12c962ed83190a312c8e1d580db07bd19b6336806e96430ff42d98502963f0c64444498989320d1e1a389890e5919363268002963b131c46a4b1b85ce0cb232cc4530cb11b1636e86c48d831e6436049cb813a272a58cc4e30325196632c86248ee31e643b8468d842a0aaa327c61b05550b1610b8192822b0454001864f0d190b0e162807d05852c5e4ba8778962b177c0778284962703ac1fa4b11807600f41404aef910a2bba587c61b04320aaa494c609144224a43124b0d8b861792585c497092a262a584c2e709e51a5634a806e960f12bc19183dc960b15cc29146958cce1e1c34a4b038af6223a1fdc38b070e13321fac3f50b6a0fea3b0c5db06320fea336c7610cd92c061ed850e95ff222c2478888861b0b5c18649ab875626ac2f34afd81ce0fda57dc3ab07852be61c683890a4127e6142828301d227e257bc21d055d2bd62cf83c295e70eac1f04af189be1462577c7bb01052bb6067848b07ed2bae0d2821504652ba610a819295cf182431e46e38eee1b8a3bec77d0efe1d9a572c0cf061e0f82571c5270a3126ae4d583c08e37139c2de465b8cb61c6a570c3f907f60ee42504adf88120fda1bcc37900cd1c06380834695bb0a643014adb8c8e180256cc28f05092b5e2698a47151e13d256ac54f0c65272623684468f1b0a1c14282511391196632c878c95a716ec2914ad18e7612da567c3ab159b0b9c1e289cf09e5)) (q (ReplayFast.packedGroup 6 0x158c2a64b1d86ba04f403183c900b60e9c16f82e106861fd2362c63b0af6190c3ff863d091e22c4401857301721dcc4de84e70bee146a2a1c6130b9a190c3ff87f70f4a1fc412f8223149a287c1388803019e07140e581c7163a1e8c3d0879f12621b1435986f30d260b2c0ba816100de19b432b86550d5a19f4375854307560374247865107ba0c541cc804705d20cc22a1c0cf0ffa038451680a50fea0a8c1cc820d0a86166258ec5d50c861ffc31d863d0ae6122c24787fd07ea0fdc2dd83bb0a362c7416c4ac796c62d1245ccac7018e190c45c85f9164e05cc16586d112762c9c0b982cb04be1a2436a868314da2d9420689bd01721d7a5b2c9bd01721c92593c9bd0172005a57ac9bd149702e43c748b98c86097c1118af50d12292c468838b071222e257ac6b70d761af449d86b90d86197433a86f30da21e7457a85cd0c2618ec31e8957070a184c2e687d3114e15fc2bd85770596057c0b7806f0cda195c35687310dd6061c24c87010756036c1f08315009e0b841c98330830f097c21a82a3041a071c0c381f095eb255c4734a4b84be293434486430b9a184c50f82711496033c06b81c503962bd4593895704be173413881cb038a287c06b80cf1496184c5268689114e234c47888fd145a2304165804f16c305bc59c866d12be0ba4398832d0dda1bbc4ba892f0c7a0f242178498964f22c436886d50dae25d434186930c7618f42b9848b164e05cc2468b610c6616dc2dc83f711ea29b428d852b117d2d861c288b10a9e158c2b58577165e228c2cc8a3116630e544c54b2f87ea0fdc01f83b90776005416d4b279162190c3ea88f111fa0fdc2dd83bb05b6146c58ec5f713792bd647388e511d605cc51682cb117a1b4436a804f12ea1bc431e8a5309160c3c1fa4ac78c6218d42db85b90b62181c30a86170a9e15ac58e8b6315ea2b1a58ec25f07160e1c1c484cb11aa05cc16586d11276287c34480cf164d2bd62e68013002a2cbc16c85cd04be287c3448a4d04e2033c3af8759038a10241fe8523094201f42c44ac784be2bd41c58389163a0fcc0b988d1158e0b2a57ac5cd0026005457a8b2f8d7624ec35c86930da21e742cc82cb0c7a0e3c0b9848b0996005a57ac25f0d122cc255fc22116c2203c44288870fde05945978b630c86222c22a82cb0da21b4c36a86d9127624bc341873f157e2bd25b0cb4716c2190c12f82b3103e05cc2e682cb0da21b5449d86830d12293450f827114da207441180cf038a28b440a4b6184422d845978b638c6218d430a86170ad6002a5b0c2b31031088611080c711512a462ea8ab0844322a4110834900ee01fc1a880690f6704f405c8126844308843d988490fde2a44321888b02e6173416586d10daa24ec49f89750d0628ac536888f110210344528aff14452a4631886350c0e185430b85cd167a15941b7837b111a04f40cf80b9024e0544265888b02e62a4416588810da210344ba8aff0c791ece3d98b5585621faa3d9c2210f66190c5a986d10daa24ec3418b550562213c42c8b5f82e629b23d9c6310c6a181c30a86170b9a1ecc49d86b90da21e74158863d09162d741b784cb16a52d7600980150e511ece12f86890562215c204885902e610345a9884f07471b543418a6c84430e8c11087b305621eea1d1c7eb05621fba110c3a30c86088444581730b9a0b2c36886d5127624fc4ba86831456223c2ea8a6d110214ac45285a7144618ec2458aff0ae62d6618c851916af16ec1f948a58d1209c413988a5111108865a986d1127608845aac25f149a1a242e68a1f04e2033c0e282b110ae28b442e422196a61b4449d822116912d4e158895710b108862e6825f143e1a245268271019e22c40e28b5516ae16dc2dc86150c2e204c51384a1027a01f403980b9044201a45a9834a96af18cc2a78b590b760eec16d8b570a92157c0c981950562213c42d8b5b809e2a1c54781f696b30fe418e80b90e360b625abc5bb07720eec16d801506f604f4093807d04422d4e0c981950562213c548885887472d4413686310c6a16e42d886070c2a185c2fe85cd07462d5c440804f16a6222406d8b590d7a1a1c07d4b5981b618d42a7868904ee16ac0e7888f13322b3c4464b5396a62d640aa80b901e10e8e537852b0ade0dcc1b783a306f604f405c8a5d024e289c1fb8073063e016c19d4b578b9a09b45ab893b0d721b443ce863d091613245ac8b5b091e0ac442c4b5b92ae23c25acc63507ee0fcc4b6831d027a26641bd856e96af097c3448a1f019e2d4c5aac2b110ad2d4e31a83f907ee0c744cc856f06de0dec2678a2702792d464438b49856221524efc16708aa277c53b4b3b8c6218d430a86170ad6292259cc5cd04be287c5178270965f2cec5a68b49165e2ce441382b311252d3e47c840d11912ce659c880f02ca2cfc2fc864311161154165826b0db2065439f8a91096622042068afe9673097c59c86430566207c0b982cb0da21b5449d86830d1229b440e840d10292ce61598b3896772cbc59d8b4d91222d2e159882496772cec5a4c7ef168f0acc3f34b458c6218d430a86170ad62d0e00a80130ee52cee59d880f1126059459f86431116115416586d10da61b5436c893b127e24bc341873f14560f2453b80ff096e12cc44782df110201041c78aff16830c6419d4b3f8c6218d430a86170ad6) (ReplayFast.packedGroup 6 0x1b444ba863e977b14c42928881111e15ec5de4a778c961c0a340c4550d0229da377c7490ddd1a063408965925e29e2362c965030e1b125e5c57b0622173c1d586f70e421d74197832d07ba0f84285839305d2125406a84da96a71aa43308bd0964f176414785ff0c6a18c45d186150c2e13ec014856f03860dec0088189019a0a1c52e813c8d8b1b14593886316a62aa62ec828f0bfe1eec110863515522e8a5a9c5d9051e1804204840d11162afc4404b278d8a2f2c5a98b2697a7067c27a4bd183ea071414380cf01f52c9e31a85d9051e2e8c30085ff032a13ec0148b270daa1a8c0f88bcf838a2f36141828702a62d9e05580f2964f18c430a86350a9e2c9c15882b3083e2d9402781f70d421d24543885b0ad62d9a5b2c84f16ca20525d4c17302ca207a5a9c5d9051e2e8c3008195081210340148b270daa1a0c35181f703e2013c0e28ba911812c9e16582b316a605cc593881e979718d431886150c2e2f1c2b582b1108d2f1e43680150016004c3b44a818bae2cd24b2c643030e1b144b2886311162a044448aff0b962f1a5e4c73f09652f1e0b9828f0bb22e8c0ca8bc5019e24de14381c5059624dc0f84bc587562a141ef8bb18e2e19fa540c643111605cc14785d91762223c2bd8bbd11022ecc446888f09a60a3c2ec8ba3032a00a45408bc3850a0a1c5e0c251177f06240f34a81819e03b4542887f0d0226f43a48a8110912ef61cc85970ede19845364bb1911605cc14785d9170622045d882ca92cb061c4b24bb781de12841f94b8d971a165a5d6c73f0ed92ae622a83c292cb190c36289650baa176443b887302e625545da49658d8a2ae44b28bb6975709440f34965974a25925d3c61314052b9626f852509fd25965d3828f175a25942958bab0da21b5438b89750d462ef41d586130b9618ec2b981f1038a0a1c572851c977b1f440f881c5130e2eee055828692cb190c45f88c10c26172c247896517552ee61478602974f2e9c5dbcba5051e190c5d586d10daa25d434186a303e2071414380cf176a2a1447e4bb58c262dfa5d9c531081a180a5d3cba5174d2ec636a868316bd2e9e3218bad174e17dc2958baf918205cc16586d50d061a8c0f881c517530a1c0678a84974f2ea45d34bad809e07dc32e86d71757190c5a982cb056605cc40f828f018e2c9a5d4c28f17052e9e460828f02e6180c16586d50d4607c40e28287050603bc1f482c704aa14725d2c19517470a3c1354ba1837a09aa55cc64310e605cc30982cb0da21b5436b89750d061a8c3498b7f14da21dc4348ab9173f280c4384ab98a56103418c8ab90a9e18cc2db8615173b146428f82530b112ae62c885990ae60e3c55c4b9b83e207dc0e280410a3e0cfc26882df09ed2e6618c84df149e1464129858903ca15140c484fe972f18e45cac95b07b9270e2ab839913852e4e22584510e012aa601484fb038600445544b91871e132a5c7c7490eca25a25c6c76d0e7e12da362c7ed0d8a1fba5c5c5770df52e2626f86750d2616642cb854f0ae613f428c82df061e0ca2362c28f0d89280e2e58a02970f06541354b8588aa05b425b4b83881a2e06295860296ff17242bd863a8d8b0ac43f582b304d606ac0dd86c50fcd2df632a86e906292de62e881cf16f12dee378876696f3134c2874a6f881a29ba5bbc2e714fd2dd6378879c967b002c59e4b738a56146a524c00b14912cee46f8b6316752dc6246849313152dbe024817101fd2db602781f696d7237c530801516392b4e56983fc96d303fc07c804913a52b465b18ad096bb002c5ae4b678c62185c46b8b63002a004c3a04b61875e0f0a5acc5cd039615fc13889610c75061e0c388911222061c448826d053e2d2c5a2c9bd163b031c05c876a8443221458e41878442224c0c382b110c12cfe2ab8a86830f061c3564b358a561b0e20685fc830f031c477825f100e061c361868911f2103420488c9157e2402597c04f15312afe0b983a291730b2c36a868301fd1b0e40386bd0d0e22e44808409083e23e446480db009e03ea0c3c18704be201c47188e1116e1f8c55f8689149a2cd4485804f1332241c1738a9912021324245825f149a1a242e68613143e09c40e586c312ca0b2a55fc6b90f3a173430988b90c7a240424584c8830f061c356c2b3104d061e06381870bf202e44de8774830f088c403818704be2934485868911f2238445b87e30b9a287c13880cf038a072c51688c90d5a1b0c1d1c3a305951b0e02780d70c2617345b046ad894a191a0c3c6b90f3a24ec36886bd0de61aec33a865d0d6e1b0c40388e1116e1f8c2e686130c7618f424588b91202131c1c7857f0af615dc165815f02de01bc33686570d5a1cc4375818709321c041d580db07c20c5402782e1066122e649d86d112ae201a2a1c0b90ee908861108abf0a8622143f788b9163b2d8c59f48b98c86222c0b985cd05961b4436a893b127e25d43418a2b14da223c44085d5114a14ac2d38a230c76122c57f8573081a2d622a1c8b90ff6031c3fc8ac70a8617e44de86c581721dca2a1c6130b9a190c3ff87f90fee1e943f8825f04da150c35b893b0d721b0c49786d10f3a0b2c31d863d02ea05842b9857f0af615dc245848f091a12a432b88030e021ff4458835d0d8a2cbc58e80b90bee26f43b94b2f821e25b415183f507ee2cbc10585170b72))) (q (q (ReplayFast.packedGroup 6 0x57c3338703014e2db427c835f0741029e33687310cd21aac32a86990dd2184c0d08199167219440eb820d04ce07d4151804f01ee0444053831507c21262071c4dd01c61fbc3fc8ac716a9194e30b86150ff2002c5a140e389ba061c07188850c6216dc2d886150c2e2cf42e085e70f021a4c3bd87490f0a1aa43bc87170c6a0884553854f0aca2124446819f17c216445b681f109ea223c2b98881038a16a45a28523061e0c641998889099e2bfc1ee41638092058c07f419d8b8a2892071c5c10bd61de44ba8613181a1e143308c1b17ba301c0ce86570e6a19a43bd892f01c605c4606863d0c76304c24c857707561caa071c5eb0ef225d42e08c070f0a198460d8613181a06743bd892f02e21d240b980e289bb061c26e8652987b066427a4b8b8172031c43f46538fde28843c2866118421e04349877b125e1de44ba85c1110621f43dc85e10c92129460a815f02ca194c2a786330c0e18f431d857f0a81194e2e085990b2230a42bb857f0cd2150437d86110c7913760c384dd0ca52d0e3fc86150c2e2d0a530c59917160e7c334472f8356298400a46538c2617043fb87a50fe2178432485e5094a1de44ba8bb50c76301c2bb85c10bca1e1449882b30c261de44ba82cb181e18f43bd892f0d5224ec60986530a8230ec24c8a29075e1cbc0fb81f50cf61a640c281d701c2287a61dcc130786157636f855c987307c400d81f4986f02e406387728af315e437e4c3590b206f447d4b7596ea097c4324c33889612ca618c4a50bc21922617c033006203f226ec4dd030d30b61bf83850b2d30ae0af8c1498530d841af83c8982b24e42f54c0385b60b742de477183e213c42c8472d8b2e166411f84f103e11cae36f86fa8deb0e5422884ae89bb170430985e70ef21e143bd8975126219844978bdd183605c431e863b1832304c26e46df87860d941e2465382e20eac4db83c306ca1576329872b08c9150660986670cda1c9c3988499075626dc1e1836508c913762e08613182906762e085e70f0a198402480ff011e03ec5b7806b0ef624bc0b8877912ea306c5ee87810d261aa42cc81f50b2e07dc2a0857b030a06742d6825f04ce0f140eb801f0c9a1a5a0cec18502e225d449d861309ba1b7c37a8c030c9a007c0ce83c906d2157236fc6970e5a1b7c0eb44dd830a0ebc06983c50ee2075c27884dd0d2d309e09683c28dbf184c344863d05eb304c24c417185a60b3c1e240e381fe010c5368bdd0cce1b7c334893b0c2617040b88b3901c62a9417a89b6984b176c2938b989847159c3194c218092307e0b780fe983b1cb424c4c1b8c26303c60880f8983305bc1654c1782be051c07c4c15981a17845fe8c070aee19a433686fb0e6212645528365136d304e1d6842f07852ff6252864882e32fac5fe409182e2024221bc3ad0896123421b4c118c26051c31e4c0f828218f2606c385070618e25bac2d305aa1dc2048c049073e0242071c0f901fe2fac5b780430cd219b43708bfd0cfa2dd40714c0b8c263026249863c971716642c883951715301e3098c058afe18ea5fecbfd0b5a099413383c505e219325fecc0317e22ff453f4c038332068432683af0ee213bc1e24c0197e213e45fec2ed0df52dd61d783c3078a0bd622882f4943328642814187830e20b441c884510862ff44158b7517ff18d431886150c2e1b142b582b110511b1641b86c49577175c55d4b758c8620f41598bff056217c42fc85f710522a8441f87e90566202430985cd178a300c41d80cf180220cc1cc82e7180a0ea41fc83f7061e122c1948b750c79301630985cd04be0f14385893b12ea1dc41388bb50c7613440e288410ae6146a600c5cd18020ea42d483f913c20c3c4208bb50af61e7c33b850a954306f42b38aa10c65300e50f86b51509300630985cd04be300442084d3176a16be2d7879c9803173418c8c0105be0f14385893b12ea1dc4138863b09a22c160e28b0498030cfc19c809b018e016a5ffc809056220a45fdc9bd04d606ec5fd4bc58b9a036c2478bc497fb20b414782b105662e8c4148809005202e44de873297f702e439946c5801600540098732830f061c362890d10f62fe44494b8d82ce11541cc8b8c935f0e644d74b81883e2e025fcc2b105662e8c43088270a8706ec0d5854297ef0624014854294bb1a640eb46c5830e1b1452e4bf58af6172431c4bf3918e0c642914bf18aa2135427a4bef819e03e25f5c3ad08960f0a5f4c597095618fa5a5c5770aa2164252ec89114ba2cec4884a5d90f22244488889114ba2d2a5b5c5cb11ed2d1627a81f109a2071428d4a5d91222d14319854f14ba17745f4890894bb2d144488a5d17d52d165a288df0c2a185c3138a4900ca04f413480b9024e2dac5f6c07d00e609725f5c9090c66153c5f4c57b176a2f9e4bc859094bb237c5f386150c2e2924032813d163a02e452e812703c2053c1444be7968a237c31985630ad629241348b1d09ce07840c985bd045a110c09e4be5808203fa593c6150abe18ca362c1870d8a2c9c43747c180161f02593c8870ff62f9459388cd15a12f9614785d90c86239c0b982cb0da21b544ba86830d462e9c5da88e511d62e0c45e804f17a12f8e1f4828697c325ac31a4bdf8a46236a59bc00b166d2f76019803101f52ede5db83f897b7112c4c54bd9861e2f5e2b9851897ab) (ReplayFast.packedGroup 6 0x2b2a258c90108aa059c4c689070962211429b89af119112c6258887b051e24042f984b110f626344838681119214ac485816708aa17644958ab90e1e1cec38a866101f2033c25b80ff0e2224cc385893f0b920e3c02084d317920b7c19d830f1582143a5e4c4d309ee13cc0f6858d0a1924ae26988e1116e1f8c1d4859f075a0ebc1d588f915da1d6c3a78acb09ee13cc0d081990aaa15444954acb89a60bc41768acb06261b9c326819915592b2e287850b03922b2a576c6870e7e03e457684b2931b263448044b1920212c4483898d8a6214cc46489df108912c6480816708aa17cc47087e30962211434088c90a56242c26985d1039e2d3c55c8afb075216b447c898d0bae073c2e884d307f20fdc187848b0a1e2f243ad4b4f839e17443858715127e198448c850f01f2058c06d80d70ce319c418944b18fca14dc29688c9063a0e6453c87150e1e198439d80f90962033c06d848b07ea23e22f9c9010be621ec65388450a662d3c4834ca7969e241c29889df11912d3e22a8ca7169d17ce07a88071202059c22a8ca9108a32ac2fd85f311c222dc3f184b707320e7c464852b0a621034485890711f2134c5a785cf0e161c5449f866101f2327c0678285050e0714128850d03ce15f40c18c9299571d0c39c8661125e29b45a788c90a62241a654c90108aa201c0b385370a6623244d78906994f1c54330816701f21c3c39d845501b623e42068a9511912d3e57d8a79169d329633b86ba99470f5c650c02b0611327e02180fe993b169c31d4c9b851a0a1a64cc21d0325324e06c80d5126932460cf855715ad31ce13082630c992b260cf8ad68c1b174430685ab0b52293464283dc8c1b17440e7850f0eba1d6c35f86f3149a16b41ee460b8c4a182c3068700938b1fbc4e2888b18ea0a3c2fb85fb10c61324267838f13921a7c3b185990aa6223429885251102223c02781cf03e9272624589750c12173431e49c5910e114c0b989c5111a14c44408399139229b24e2c88718ea0a3c431845309da154c63985a30b4a2b24447852b1102248c1cc89c49593154c0b9888310fa2b5c0d0819915921c2c38a893f0cc2324263ac2b9057621244078c9304d531ce63a8c73192f2204295888e992b2e8c649c1ab171531ce269855302e6114c441887d18e61894431878b0f2a2b5c49f866103420664648c91916d1323e5d181ab149518e62e5848f0c712f662e5871712ea0f745ec8638991b175428f851904a7094c0f24c8b8bae10242fe49458bb22512644c3c50e1a03ea3d9c2e7093f13cc2d483c0812705945364023880e0c64263833914720d0424f87b30046024a302c5310c09321e298841f1771321637986bc990725e42cb4c81837a07040d78c7e9767175c5d94c7f901602e43944c5d9046031c62e4c7d901a031c3b44bb98bb22ee263dc0ed07762782636c45318da189263cc37f070230b45bd832e98eb154c02782e718e931de4b0868898e7114c31287910e1e1d2c6394c7588a60e6431283310de21e42639cba3032a13d42d48ac898e31c3c3a58a7d94fa13ca637c25f149a25845da433789960cdc2644c6d8f221c3c1e44c4f91a6313a635c8c1063223c2049c09300b5317641180b90eb1314624c863c988f122c573462198ba061c44385eb0ef624bc6288c470b4a18841e14c4798ba221c2f587810d2616641c7877b129a1de44ba8c47030e1894229888b0996122c2e0863c98d32c5c31e4c67827e051c2594a4b818e292a132c26509ae19ca133c267075e19ca632c23f03e1318e26a84f298c3097c52f4c5f84be035c1394c5d856a061a62dc6fd09ae194262cc7a91022262a62bcc051315315606b80f898a331442a9888c98a30ae442482bb101e06f46288b8a98a71d2449782f1034229fa628c4e314e9313e3e988a71315311e62381868dff15dc31d44638dfe118a626c81f189702e4063801688b7116c2ac862498930b4c16783c0987b135c61e4a758a9e188c53a8502988f178430f8644988b137c29384fe90a32f740b8898a906b21443d8884b1315061e053882d106a061a60fcb270c2e15943624bff877216f25aac6170d8920d641a8bff108920d641a8838942f176c50b48358fd217ac3bd892f0f0a1984498877912ea1eb441a85e10b82184c6038b550566192431e84a50a8228a460f4c438aea142a531c25f04e21a240e28a4f11f1065e0cb86510086298a0cbc197038e07c25a1c271145e09ca053c187014e2d0c4774c4182de195261fc4e305b930ae27185029687201c44982b3185617ac3bd892f0f0a19843bc897511c21f8c61085c10c26301c6008b429837010c0d081f6980305cc60a418583ee06140fa4b558f0a19843bc89750b82306a5a1c5410c792b460248ac783ae07d2556cbf11802155437d4aa781a229623e0c5550aa213c43808003075e0f12395c5910b3208fc355caad0741038e47180150016004c3ba40a7830e038c44387fb014e23345688b488ccf25bc51044dd8ae62c92106c6170221029e44380a7110e2d2431986150c2e221c5968111119a019409e80b9018e049c3c7807d00e6097439740a7814e23a42b38b48814f2d242a788cb113e1f2c11180a6822323343e040a78b8217943bc8975180e1e04349877b0e921e1435489310e2e1b0449d86130bc22ed4324894f183218f42cc8b4b094a)) (q (ReplayFast.packedGroup 6 0x151e2ea8419156108862f988631552222c4ef8a8711020884407816d0a8e159c446870d0a56223c269874e8e1b1b0c44483ab13ea1fbc06d8ab90e1a2a124fac29b13e9151e4548221950e22044ef8c97111a151c55e8885044215ac5f04abd93be2a1c440888d0a8e17cc4318aa9111621242b78c9106ee223c31885d50a562cd42db86070bfa2224247842507561fbc5ec86d112ad151e2f988630a8a158c2a38849033e324444785d50a562cd42fe85190a362224212830f038a0eac3f781f1157a2472543c9df0a9e2aa44458399175a16644078765192e24bc3a4888d0f662a1c224819f044221224efc3bf0be6218c554888b0f7221f444186350c5e32dc22486070c2e203c24385cd02da0d7416586d10db225d439f863b0c7a15dc2bf8b71073e12da3adc92f078517ce2ec85f30fde0a544a488870c02104444483ab1552222c2128881073217fc5d2854f13be165c31a875b08921ce42bd892f111e149449149df9552222c3b6873f0eb718d4224848f095d17ce5d2854f0bb22aa444581730be61dbc3b686610e7e18d431784490b7229b4259888115fe103457645f39552222c0b98ba50a9e17643dc887d1106330431a862f196e221c22485b9101e277c4408945177a14ac446888f0af617242f984d30b2e12cc1cf8aff091e124c206867115da1d6a5d2c9450bb22aa44458cc910922e943f782950c0225242128411110e22044448bad0732203c2cc82210eca325c2248c8a974b2aa44458ccf110214c4295888d111e134c4b487650e922e9427a4ccf82e60e640278599199b1dbc665c66101fd33266658cc91101332e298852b111a223c2698b8f17a53326554888b073216643b787650cc21aa43a48cc9111a14946658b5f0fdd332e44783990bb20a543008a439292104444388890756290a664c5d9033e2a1c4438b6d12961fba663c50b0eb61d5c379879d07ba169431c4cb7910a18d43178471090a331a64bcc970c6218d430b8cb2992f2214238848519662cf430a862e8d87175c3614c8b925e33325f0c47116792aa63218cc91552325c4434aa99552190c5f0894510c52f86554864317c2223c2ea85fd083e220421187ef1916222406d8cb7111a0b9c3218c8b0baa17f420f888108461fbc2ff888907560a64416804f191132de3218aa919162f8444785d50bfa1eec20f831b1992157c26f8b9c97c3190c5548c8b111233242a78be1083e22046688cb711192f8655486430bfa16c46648cd70c612aa6664854f0c8622145f08abb1112333c4438cb7111a2aa44478cd11102107c30085b119aa18c24e7c4f3139e0f02554c643196e223455d888907561754295852d0c022204416842305ce1fbc665804f1552218c06d8c8899a3134c5674ccf9992190c64bc415199d2f863218cb719b23344443888d0bf633242a78643110a088431886170c2a2cf41b784cf02b60b2c36986d70e921a4c6698be105ce325a669ccd3109133666648cd7910a335623c847d08d22cf42b188a899a713e40cf8299105933462fd8cc90c86333e23a8631110a16e430b861507ae0dcc59e4cc98c863322665c8810c862aec444888d089211f4666880f0e2a19846658593111d33361d583bf1245332e2ea852b0a5a1804440882d0846024c3f74cc9910a18bc31a86170c2a11e459e4cc78c2a2cf2662c0bb019621fa5d6c455073205b45d64cc386222e5a655ccc10442158c6554cc18c5e18d430a8caa997f190c6454cab910a11b4655460d8622183265eca4d127b24f4165474f8af61d3a65dc6f30eb532e65d58ad894870c445214a69853629a265bc885196e185c30a8cb3167a11e431a4cb78c6218bc2348cb2996b11d43218630975b12dc5d685988e7b19d439e4cb3910a157c2b28b3c9963191c4cc4caf89be147a656c0cf0916204a655c47f167931d615a8c7495bb14dc56e4ca98d261b5a653c93b04e132162eb840312a52f2614c89b296ef1b9c1894a7985ce29e44e784f8948f092c5234b4f82320ab2565c689190a1e62523c18f043d279614c8aba8b270b9c26985cf06222b3c4db870b0e2224fc33a850b0b1a0ca2258c4b1108a14dc4648533120e14b448584d30b9215ec0b282cb0da21b5436b893f0d061a4c28580ff064a165a258c4b10bda17dc2c988c90a5614c4485890702ca134c2bd874f10f617242ba8bef12551d3e2e481cf0e9d1a9635282ca92570a1c0e2874f85961434352c6770dad164e0b280930aeb1a0c36a82ca896312c44838531119215d435384b1120e14c4464804f0a4a242c0b2895103ea06540e78ba310f512c647088b70fc612c4485852b119215f62ba874f0afa1c5433080928afb0b9c1e483c516ee113c2d481a1125515d63438092896313b40f584b10a0e14ec352887b083e0c842ba82ed05e2134c25288e1116e1f8c0b289e5033213c42be81cf0ba219fc342893b127e197448c81f50092274c13b457d96d2058c07c89190afa034c49f80030ec61c241d0859293cb073c2e884d3148e279434f46a5851e1764352498d927624fc515457591c222dc3f181650aea266c43d457589a617440e78b4f079226dc22e844f131a1434287857506262b0637486fc931b1d743aa86a90e92314c0f8892b89e61a060cc87c08ce3143428581cd0ce117ce22a87370e7224fc497874907922ae45f58afb075e) (ReplayFast.packedGroup 6 0x218c0b985cd05961b4436986d50dae24ec49f8975125e1d24351869314561cf4447895d17322294443888d0b4e288c1308b9b183618ec249848d0f8215fc530495d87660fe4642815582aa02ac078473d861e0c64447857b0c732dfc2d1850a8be7220431c830f1112172c5548aff11161ee443e88830be6221c1d583dd12b20da22f9c88915522bfc31c830f0b962aa444587b910fa220c1b4895907ba169431e87a3126217cc165463984422aa457f80c10bf217dc14d863886d31b5439d87670f3a0b2c31f8a0302c205d42bf85770c22262c53085ef06d212ba345c6bd0d721bcc3ce89428c73222c3f7817305961fbc36a86d90d061cfc25a838f17ca0d022f6c3f515c2055c58a4595850e033c4ae863e89fb137c1a7855f005b2b9401684fc82270b2c654859481830304554888b0f7221f444185ed0e7a05840b9816d02ea1fbc2128411083a2204444888707320eac37a897d0cd21a2c31c81130df525f62bf8c830c7d1bd622882e10dea10de4be83c08227172c308844b095e1cdc38b8437144a029408946398732183c2bb8c830c711cf654c873d15631b44165473d8732220420688890b96106444384250fde0e7c3dc88830e2e25d439e8a2501b22ac451a83148d8f183c3634ab18dd6195c2bf863e9533260425a473d881a106444488870b961a961d583dc8bdb2aa4445822101822bfc20688810806221c20887ef02e617b42fa86a50e79248e576817312451bb649f86ec8e7b220c43e87b90e7a0e64529caed12471b5c165473d8732124c247857b0afe15dc4af8b7108a20b8425b873d06511a961cc8173009633342cb857b111e0b2c54c86d705ce2e2444640c184422aa42f6860311161eec060882d0a5a14dc299888f063a22042e486a515611db61d983d68d4b22041cc857b0b2e1d8c3b7876512ea24c44978b7f0c7e0b2c2d2848b0952321449140c1957a218c1108aa90bda180c44587bb018222342928531111e0c74440857b0b922ac44a487630ede25d4498863f12ae122c58987ee8183088455e8863155217b4301888b0c3e1ee443e8883166a1a942bd857f0aee223c29588810732030416586d50dae1b6437886930e7e166425b84b50aaa10bc247849314a62e92363c611131503064418aa91116058411085ed0c062af4431861f166a1a942bf87b902ea19a4363816d0af6223c2958881073215dc5818aa9111605843dc888302ea1954374816d101e05cc3f7839910fa1d943b3876d0e921bc439f8ba5095e112406083171406181c2d186110c66262c2a782e309e5030619482e70182221a5d2c48f16e2257c17183288d4b222c31f848b15fe1a94440839912921dbc3b389310de2255c16587ef02b603ac1fa810d061e010419746a58926123c3dc8883064214ac44785c909a61a942cb87630ede24fc4988671171b05d416546a5873e12ac3528670966b1e8c3cf89310d260b2c0b0816d02ea203c59a85910aae32544244b358f72220c2bd857f111e19a429586c711020e64581c5990aae0af255ec221155217b4301888b157a141c292852b0a5a20b45818b350f452c0e4458881111a2c0c2bb83990b9a1ee443e8883171a18f45018493091a2cd41cc85cd0dee1dbc2cc855518ae294e37e804d0dd20c5c5294b8d8aee15fc3dc887d110618dc3088b350e861dbc25a859902c205d42aa898a966b24c44ab82cb0fde05b405f880e9607222c44083990b9a1eec2cb863f0c761d8c3b7876509162bfc2d385a5127624c449782730596033c25488130766248a55ec2210b9a2aa42f68603111e15ec55e8b030a6e20b40e7850d0eba1d5c35f879d149a169c5bf4b038442223c2bd85cd155217b4301888b0f76220418e839915622cd458180c5190a1fbc24581730c7e265c25a4b358af617343ae87570d7e1e745bf863f0b4e122c1398b31819e0fd2581c88711020e6455e857b0b9a1ee443e8883123214340e7882d0a6622341738c8316fe18fc2d385a50c1e122c1fa80cf04e61adc35d893b125e19d43688923066211445148b7095db1a4c2cb4abd8b46134c5bf888d0f461e7c29986bf0cee28ac4164ab18af6222c4448aff146a0c443d0879f0de619dc5584a8789ca16f22f7c39f166117b644587bb0b7e17642ea85d70eee17b42f78863111e222457f8a350f461e7c35f8677145620b44458a350f461afc3d086f314861fbc3cf86930cee15ec5438ab187ba16a42854a878622220402c8341071e165a521c0db13fb1a242d683de92870f7c2d28a028f2f1e5c4ab46c38b5a167c5a1402d805a0c1a110c221105a2aa444586c311020e6414c89f5111e250c2eb88890af6165c4bc8a3492871b0c4408221105a0a644fa888f1552222c1cc89430a66223452187ef02e627f42cb87650eda1d2439f84b515fe26444438b8d151a203c2a78cb693fb0884416829913f9290e110882d053227d444786010d862204554888b0732290a4fecb0313eb175429685fe9303260416546c3844220b4554888b0a6e27f436187ef111205cc4fa85fd0bfe10641498887178a218a4fac5d5111e277e1658797146925261cc85968e1b155c2c845f382e605b43f780c1101d08862f988631552222c1108887195633042a7870d111a32cc30b846d0c611c36424819f1922223c2ea854711020e642cc876f0d522db43f7829b1291)))) (q (q (q (ReplayFast.packedGroup 6 0x77c57c8287166e041c1f487aa820f077c143803b0a5a180c4c38a89020e0c6c49a851f036a069c2db8c02966f077c5dd4a3b90322cda2fac6350c6617d451d4c89886e12ba5cbc5d50a5a180a2d4c3110b96123c66385a30b522e5a634c5c118d2288262dc3b307fe11d46514b9991be157c2b28a489707186430e80e2963f09341288192953f0dec54f4ae1835e09aa554cac50c4927ae1cc84ae938b135462d4935852227aa381c6990ca91b7636e8702911302342cc4883811a022c25a46ef8b4e1a22060c4030c05008e011882d0182224c14c8c748a43072c0e38934897b17545c142758ba2036c18884bd07c216b42d48275194a143a25ec5d10e421c7435f867704ea16ac2874023897a221c011830f0dde220464a8aa910c6030444987b910fa220c304852115c2223c18c89c511112b865bf8973145527162e6860901b62bcc13b87210e3225640e58931129a1e7460c845b0c762b9c2bb8b0a8a432aa443185cd0182224c30484bd110e008c3778881192a1ee443e88830d6e24ec35c894d0da21e7422d8c190c762b9c5bf85770afe223c5858b1e897b03044e28892864b1e8c3cf86bf0cee28aa011c6ef11020c9464a80f515521484444840d097a257401144bd9552218c2e680c1112618242eb86b70f3618ec573857309160fcc1fa85bb019e146413b81cf111d008e4438aa910c6173406088930c1207ac29088890bae0c9464a86ef110210342fe874900460fcc1fc848b019e18f43d187a10d7e1cfc13b82731912073c2d5888b111e12f45cc8339111a0b7c2a984f28047221c55488630b9a0304449860903d6148444485d7064a325407a86ef110210342fe8ae1091618f43d187a10f3e1afc39f86771912222c25c84bd097e28ac15d888f0046203a644c17319112b8629088890b76030444986091552175c19286ef1102103443183f5019e173457089270f46223c35f851f038a09da644c45309652e2e63986688a432aa44318c9501b6174c19280c111261824493888f0baa2e2c13b81c50a3e148426f8573111a154c5bd4b8b9552325406088930c120c9443185d301b6249c44785d50d721e7457082bb09ce2e2c4074927839e249c5bf49fd94061e8c3d086bf0de627f25f0c173140603f433087a2939316b41f049978c7a265c259495d8766100c2eb8154924f258413b47bb8ba2036c1888af28ddf2aa443185cd064a325402786ef110e2aa4431895d039e223c2ea87bb038a03044498609124e1e8c31d85730a36139c6624927809e198407d47bb8182224c3048321192a2aa443187bb019e036c44483b3080625ec40985fd061e122c323863d09721e841eb86b3124d257664a8aa910c6030444981f5131a1a7c35180cf01b625d436a888915ce255c1d9848b15be222a377cc95009e0c9455488630182224c43e88830c1217344e488890bae1bbc0fa898d0d3e1a8435386a3127625d449786870d661b54138863b12ba3064130857f13a51bbe4e488890bae2aa443185cd0182224c3048c95009e07140e7888f0dde153c2a9855b111a21240de8ae48ddf2dec2b985210a360c3c26884df111a0b9c19686ef09e52dee5f3863a93932aa443185cd0182224c3048c95009e0c843dd83d901b60c6c4c681c5039e223c2ea851f0a42134426f8573111a18ec2a982e7132b1e6c3a484f2931b07d44ca827692bb325417480fb065a0f145f089b7019e0c3c1d483f911111ece2cc8b7b06610c96192888f0182224c292888d0aa632542958881009e2aa4431887d110626340fa8c1b12ba1b4c36a86d7125e1d2434186930b320e7451787b3110e271606482bb101d1ece06088930aa6325402780f5077e1ecc07e844902b627124aecc95064a223c2958881009e2aa4431898d03ea072c292888d1836061406088930f7221f44418c19059628bc15d815f101e19a44ae864d0192221c1d78c88931b0c9444780c1112614944468553192a2aa4431869f0d461b543b382cb12ae166463a815b11160e3c2fb85fb13921332192caa910c6073c64a83251102013c0fa898d0d3d0c96298888d09a6030444985531552218c0e785d1192a330c2d38a4d197a1adc35d81730e92197433b8693111607d428783250b31330e06088930a622234660c553196f2dfc2bd8be6996725343504b038bae2c0a655c5330c0532563f7829b192932a63aa892f0781325e2a984f8992b030463a889299231754292860295ff15ec57f4c8b8cee1c424a5c5d912952f9614989f497c3030444989b707922224229840911150ec61d884950b9615ec6614bd98a6e2f5e20c8602977b15fc2bb898a974b25d45734b9b89ca16225c4c0210052081a59ac97516fd2c562968520960f0954163475b8eb61ce2581c40d0a6e180a57fcb7f12e61442576c73f160e0f02559c5c90af62aca570cb7f0c762f5c4474ab58b9615ec55a4aa981822aa44494a5d83ea061452e4a8985362a2255ec1bb10fd0f8e573895b07c50c961878041071e0c944408531083e223419d82df09e52aa61478c74953317740f0828892bb0b9c0648886914b0c1c2b283710e7b18cc2db84fe84430e6425a40c19552222c060822105320a6c39e415587f205541f9473d905a2afc3f745f38c7e25e44a442219102088406085f10bf217dc554888b0f7221f444185f305320a6c147882d0fde) (ReplayFast.packedGroup 6 0xb7c19e8b2b12150cf6273852b0326091412e80a116820cf447c830f12370eac48d46c9916e1f8c13882630ca21b2415e42d39a66068419088b70fc61a7c49d893f05a6242c26981cf0ba22934287827718e6036c5bb42d38d421d2434f8717127634cc0d081eb11c2139c2958193038a091412e8085013202841698d3109e60b7c5a0833d11f20c3c48e4d3395ae242c2738193038a07c434f86a112761d2427a8d318b5616741384d2f842a01942c4c1ab0471092612485889a5b200446188fb157e20fa5a0c40d168134ae2ec829514a12fa636a876717d20b2a694c1ab0465349e0d58a07042a019411c854f1a3617046938845140233b408b890b055e15ec3038b7a9a4f170445b88e10fc617943bc87850f0224ec35486930b3216442bf857b1216139c0c981c503c207d461c887b011a09c413b894f18e604fc3344231876616f2032ca0700ca08c44264ced83b633b2500c00f15d60964500474d8e9a28ca692c6191309348e41f8bbb108106b60d68a0f0471348632385fc9a3318245014a0f8ac23462118c215001e281c0328063002a13a467f861b029e283c1648b1f04aa08c42a64d1f8b52242a68ec9751469346e2b5856300290f8e41e88331076211441588410fd2123c18880db07c534662b480149a2f20f4419883b0b5221025cfcb9f10e5345612382c89a272c7c164432b8822109410242eb8342011c17581f70d421a9c3a486b309f216341954d11853227d2687c62f06ee18c2686c005001e1c92685c5670c2e18ca503c11b0c3a281a684c535060d2aa62f58aa90ef5270e17389c29a0f087467f4d0585ce29f2681c11b0279340627089da955324bc4a68aa899ff186c1574cfd8c3a046c156464f8a92193a57ec3bb15f933ee064880c974b0aec4064a2f974a1b4237bc45902da123c4cb4695999e0a0c0c9824d058d05de34a81768dd706243ba46b591922afc02783bf11c21f8c45b887b0b9a0e8c0af816f02ca33ec0e586570cd21bac35a82e9039e2324027890b19fa2db435486a70dee1a1c19680fb01b60c5a35aca2f18e603ec35a827299fb065400c81a1115a241a67dc5cd03ea1a7c350893b12ea24bc13885a70b5a288c67cc63b0aee2ef267bc0b9137e33d6063877499e706ac0dd877499e3134c2e681cf0a1e1d743ab86bf0f3a33be5118a4c99db139c0d28ae899d703f435a827699a30ecc0aa4831823620c2495c28f125530ee2e68c3a8e5700d43954bbd82e22ef2016c5d50059270e0cf89c290cf003c43349ab8b8a26aa0dcc52d037104860068120820f17740834c9989d23262649c03d007e147262bc389071a14721b4c48f06d124ae2ec892a9877303462b472b985a1caa2a0c3830a8116562e58594977b0e0c61d4a638b9a298a5c5c031171516be2e585ae914b172c668430b914a0c2a48bc385177917be1bf85ee8d87174c48b4521806a1482169c2d30d85290e2e98a42923f174448f4b0b8066324a367c383161500be01786ce96e30e0c5b84cd98b7633621d8c6110761316640b8c58814f07ac0534bb78bbe2eda433c29110cd1e36662878c83730a4c0dc41a98a5206a255bc00f156d33a62e385e4824318740904cd585262e5a0a6c5cd0299041e14981069517177c5454b158baa2c525c0c5d517012fe615a8bf892bf00dc4af4a938bbe2a4a621c5df19a9292e0648a4a986f02fc61b4a6f8bae29ba5aec85316b92cf64428b3c9493237c5244b838c362e0a38fc03f0e3d1dde01f8776863f00fc18f431d807e0c72448c0231121000e1d683af00061bac380831318852e2e0248b8a991703ec6108b8b80862e2a251c43909450f1626983ab06220b9c2878c8b0789339e02c836a99cb1aa40f84ce381860daa670c219055d337e2b1862e94af295c07c4c95839e09d23ecc46708e60052250c8c30b5223ca1f8c8ed076623da1f3c5630c690cee1f883e70675055e0ab843d094104860908011000e0d643ec8c95055d32be56a8590983f14a465749878c6a307c318431b8abe18ba103ccc5130d00b626f8519173a0d3c2a2802c840b00fc18d405d840a017410341dd83ba0afc1414cdd8c3218ca66dc73f044133661eb802b01560b722d4c57b0b51335e27381db0a3503062eb80c0956f004455b4cd5877603b41fe41b98bb206e4301439b873605d425b4cd3873612d2668c48f140616941ee4ccf850e054c1414ccd925e2a0a664c821018e330a663c1a7036a0b6a662c03b007a0a1a3a9c7530b2103ce0ef8286816302c4079420983be146c1048282998317242c2863a8eb705b422a875a934b107c4d24bbb8c1233020b3c81b11ce059c5dd4cc38e8202e441045af8c262e9c12f85ae997b11243184ca586e60c322e7c3ab0b9e123c652857b038a1652652c57b0b962ca43ab879d1469328e1eb80bb05ad3256126821e9813173460486688eb71d6c2594be38b922caa5ddc5cb11ce23bc40d848f08b2265a13cc455132d053612f827881e7053407943338a360ccc2914b0783c20a1a102c2050132081a104c28702a62c1a028c1df152614b430181b900a208240ef8b3797362be65f1851e8373077c5f18b148353137c0dc81a905b2147a544c2e70b2e1d941f4c92f0e9229fa028c52d0c06077c5f1803903be14b457c8b150a3e16dc27382870506300c0a9825500a2020a083c52d0c06)) (q (ReplayFast.packedGroup 6 0x1b4449d8717148501360bd88d1091e22643e2837d084a107445d88cd073216a42f983ab12fa0da446d85770d721bc44ac877d0922235c173833119121bd40268bda92a302fc4a2828f02722354652813911aa1fe40b9828f099622ea0bdc17b081a104445d8799957e1fe20bdc5d707120e2c30083f3051e0a6c627413987120e2c09c828f053605ec46885d708120d0e62783f282f704e414d87f9051e21b40f5817b083e17ec45d89a1192a236a0bdc0db11320df41c3838b099a13140ad84770596233436886d512761c5c341826f0d121e6407e81cb092e2e2a09cc38707160d0c0bd87f912a222ec20f8139098925460ad84cb84d606544a84343957623441c3838b07f6132c20f8415084622ec46687f9089209ac0ca8b6d06862bea652c5d9081a106429588d1119a236c2e7853111ad31b60c781e4989f0e2403f838b189d314652086308efb14943be4c4f87ea0eec0784c4786a20d4c1a482bb04d628ec05c8a10816b1f2403f8077017a02d452087bd055d2f7e1a883530692214c15b8b9f817e28ea503c389071616e42d886070c32280c44288d1140e287a5c7c07f14820ab25bbcc4311a12dce1c4838b071a102c1fa80cf04de07140e788db0bb62d065ab852295e308d4575c0c70f792b4e0ba8656959b073c1374a858b6216dc1c4838d038a073c5ef4a7d87120e342db85b10a45226e12f889a9467013c45d4a2f87120e2c1c68a4d04e209cc46d81c5019e162a508c1ab03761c8a13fc27f0a45281e06783fc940311d426249c78e922a324d0c38901020e342ea851918ae139c0f242a9810201fc15482c9128f0a2c4d9484d80b2271a3bec389071a175457846b5850e02ac39145d18176032c39145a1827a046406387228b17176c56944e9928e1792256c48508e20052250c64308fa18c21bbc39914210d7642b85a9109d0bae48184a111f508de2ab8968845f333c0ee8082835b107c204820481330a644df40658012281c10a8065035a0324169823706ba045c2738ced150a0ddc2f0822f105e1eb441f8839105606ac1198239032609ac2a78ca506de07144d082eb0fd2021404c85cd16e609bc698827101b616b441d8b41159a20ca117c117045e34ba1bbc117150a33b40d580bf053e09aa19ec77d0b2106965c78a32822f019410a8117046e0b4c30f80c9035608e45d1854f06ee0dbc32281a4848f056c16541a58c1232dc47589090b8217944a786590ef2056c47e89750b41045e11b82d3001e281c10a8065035a12b4274858b1396091c0d28a010472045c19e458b95d6348a274c4ad05a6281c10a8065035a0aa408b8a011a4512b60f58247842a01940d5823317da091c0c985b70ba1091e12281e8846f281c10a8065002a2134274861b095a08dc2a682470b1612b410a8a07002a33fc08b8a850d69197e2d38270895b281c00a8065042a33fc08b8a01109a13a40d682d3095a348c54281ab1a2512b6503801500ca085467f811714022134274822f095a06ac0c98b1f174607a2256c22f140e0054032821519fe045c50082d3035a153c10a8cff022e13a430f81ab04660bac04e80a1010a191452084ad120a2eec48444ad8b8217943bc87850f0225d44988693059616642c885a10a7e1824494863d0afe303c1b084ad085e313a2d0cc4709950d0e32f86a684ef06841788c9684df09dc2d0826e845f33b42738065042a08bc0d582eb8466064c122825c845f0024503821500ca06b40648ca505a62b7c5428ced00ea01cc164868d109a181c1ae836f1a5202142a984e7030608bc04c8193038a0bac437826b017e1fb414f834310d21e5e02782e703ea1a84497874914f90d0e5a08343173e1e5c439460b9262255a175c55305d61adc35d893b0d7224bc4a6865d0d261b443ce862503ea164416580310b9a18f4607842f122e05c444f43458afe19b2175c5530a0e0d1444f88cb0b9a2dec13580bf04ee15fc14f87fb145e036c4e988e512be2d0417588bc868b1734698855304e209dc0198b7b145e182c1c2857f059e0d1433684f3017e1cc43a387f112ea036c6368c508c1700cc5bd83850afe28bc48b86690cae1134639860b196630e2517c13f028e28bc1654adf950a33b427382d301920024503821500ca06b400888ab0fae23a443a81ab046608e40c9854f194a07141228bed04ba021404c80a11a261a3442682a90b9a16e41ae810f04d602fc078829f16e609c413b85ad15bd2dce30486b712761ae44a686d10f3a1894165863b089a303c48b4adf9002173430488e90fae22ac06b80db11e62d044618d2d16f6013c56f891703ea122c226866f0d4d162610a85888687107c2958342950b085427381e10356064a48ec61b0a8a16f4291831907791b262ea8b728d6b08540328237140e345442645d19a2a0aaa169c21500ca34a4004800f140e085403281ad019234bc6528d271a3624342a7822f05a62114500811705520abc4e58b83067b0ddc09e42d3920e23bc10a8223001204a40f58ba310f602fc40386b505a6174404c805a85a72e8c35a887b03d60cf448584d3039e0b4a19ec4e70a56064c122825d0132028419e8b4106861c8447c841f0cc2036c54289008ba3174c2e888f91216103418c852b06d50b4e5d1887b0d6a0b4c0fa80411a6606840f582a103061b2435b86bb0d7a1d2433b86f309e6) (ReplayFast.packedGroup 6 0xe2c2c580ab017602bc1be88cd0a9e154c2ad8afb11ae214c1e488d1037a0b7c59045c585da13ca2c5c17f0c460df61a88353069202ec05c88cd0be228ea153c3890716171c43685c516ed04660bf86b5017e046403f8351015a049a152c04d11be05fc51087810d261e1435485b10b6e187c1c483530692153c2b685910af6236c53e8b9d038a149c51981f48233013446f87f902fe0a942c585b70c0e0a9c51087850d521d3c08c87570192233406381330e46064c0e281f5009e01241be854f0ab608e4429437d82fe013446f8a210ef6253422d87810d26170444c837d125219642c88599089a0e842bb8a768eaf013446f817f14421e0434987850d52065450888530ab607c42c881c50af629f446d474f82fe1ad61a4835106a60aec51d45f1809a237c0bf845f1551162e155817f06a20d4c1a482bb14762d3c0bf835100fe048c26582b910a5132e3e4807f00ee2baa152c04d11be1fe40f5808100ee0a9412e84cb0cce1b52265c17f06a20d4c1a482b90596214c0b28a3b02322844099823287bf0e241c5838d0b150bbe2b7863283d3123c512417f91c607a443682ef094a013446f889906fa0d441a9838707160d241ef86190b8205fc3fc85eb182a1de43c2878102b6057c0b7816512ea1aa43498a3b08fa131c35a88cd0996234420388bb009e07d40c285f10c7616442cb863f0e07183c3088363131117c63e2837d0be11ad602688df0bd61e0434987850d521f141be84130c6622ec2a7804f0b2207d40c285f18af615fc38181d689970f641c58387009a237c0f4886d11c60f7c0bf87f9182a056c177834906a20d4c0b28a3b08fa131c2f587810d260e3430c8389077e10ac26588d70c66153c2c8857b11b6177426f8ae28997013446f88e303d221b4177834906a20d4c1ef817f0ff230540b28a3b08fa05bc0af861915aa013446f85eb0ef6314c3c086930e9224bc3bc87170b820bbc25288990f8a0df42c88c3d0afe2c2c2a08a2482ff013446f838d0c320bbc0f583890bd630543bc877b127e1d245ef84cb082e102c21088cd11a222ec2f88c2311ae14f455a82e711b6177428c84d102fe13ca2f8c04d11be13a62248aa48997056c02688df070e0e2c26584c711a2112423a8aa51199132e1c4838b16250f7e44288e305de013446f835106a60d2460a815b056628ec23e80bf0192029a177c04d11be0d441a9834911aa17ac3c2893105de0b2c0b68b9e85df013446f88d518021fe20f4c04d11be238c040807f04da171c16481e90c9213a446a804d11be171c44c87c506fa0f7c46685e5182a1de43bd896f02ea05844ba892f17d20da4503857f0aee23443188669145e11242d68a2318e60f041778b7087bf235402688df06a20d4c1a483df14760fee0b68c1487bf013446f85c7130a3494542888504be09c20f4c26d009a07ac1c3838b03d21de43c2893b127e24c43548a2b0596236c0ad83df119a11d4263841708260a7c265826a87bf07a43bc893b0f0a24c4165815b127e28ac46d86a904da0e1c1c583bf07be131c1fd8421099613ee085826a899701340f5819503e207145428c570c6613ec29e43fb82b6013446f81eb06a20d4c1a487f9053e18840b2861914760aac1358b4f0052062c39143df809a237c1a883530692112423e8a3b02ca2a943fc8b7311a107a60268ce911bd02f65a780bd0e4505fe2a785530c66238a0bdc3a907bd04e61c4838b08222c4a026c17f10a6013415c88e2809b04e40f5808103d21df4026828f17462b840e0817a809b07a43be88db009a190c46a817f0bc2020403f886d059231bc4488bdf0c322e3c3fc863302e6153c3a785a3196d07a6026864311aa05fc429813903d6235c2ab81e910da2b2446d89a10a5622ec1cc85990ede24c44ab8bdf0ff107a61a983490ade020403f828f174600a40e1818b03120a0c1638619055e2904319417f809a0e241a8835307160d240bf88e30c8623540f48ba3142202ec62180b9119a234451d83a38756123c3ad41e9809a05fc471864311aa1784040807f10da0b242e681e911b6073c637857b1122186415683a311ae2ca43ab879d17d10e8e5208aa083d301340bf88e30c8623540f589a10bee14ac45d826b142202dc3cc417f8bc207ac040817f07461df40f481bd0f920d4403f807706a60d2415d82b51476224405c80c70e461ef458c43a3809a05fc436861f00ee07ac040825d0bc21f241a8807f06a60d2446b856d0aa60ad444882bb188e28ec2fb89a111b62b5c0ca80b915e105fe1478c4682f7079c35a41398bb221b42ea88db009a17c42d885e10f92020403f8077059231bc448826b13ba0aac01480ad0f7a2482026c5e106a2020403f8353069204e451d84cb10da0b2402685b10baa236c63782bb1122238c62889dc809b132c436817f11aa05ec468848f17b61fe414d804d0c0105fe1a4835106a604e451d807f00ee29a43fc817f02ca0fec20f83a31175132e147894b11aa2aec265494b82f6132e1a4835106a604e451d894b0ff205942ec828f128a07ac040807f1746132c5b388bb050e25462958bbe92971764147860106920d441a98a3b14d2252c21288d5119a121c45d8bad0a9e0aec31a88e2827325444cd813911aa05ec468886d091e2f6c627c0bf0ff1254609c88d502f623444a8886d091e01343fc8bdb92ae))) (q (q (ReplayFast.packedGroup 6 0x1d0248ac1e10a3d238e0ec89f0830301d40c048df8b92173443b43a780ea0e9a46dc5cd0b9621c246bc5cd0fd90a0e28f851d050609545cd45159a56145454548d58cba07d2468c5cb0ff923362e485cb11e91c7e2e4880288e7148c38f851a88cf119c23948bb880e14bc18c8b570a3d22662b5821e910b0dc431a486d88e2121452448678abe140a429c47f106d02061df807f01011e361dd85bc88e711cc1ff878d0016004c16c8952909b0ffc181876c906f004c0058015002d0c0e182830310330d6c009801505ad1fe627185bc85ff0bfc16b47d983c2081a1fcc03b007e0fe23e4c8fb151a23f23e2c8e708fa206a3dec6310ac617d62388110898b153c22485f4895b0ecc262404d809a12b2117c04d045d01960268064822f013408b47bb809a2b7a3d5c04d1a351e660268a0e8f1b01343ec42d3809a0b4a2fac04d0be917b602685ec8e5f0134397400b809a002a009c04d00251df60268b628eaf01344334015809a00523a7c04d13951c8e02689f88d6b01343c6462d809a18b2345c04d13e517c602687aa810701340414179809a05e22e8c4df09fd16be24582208b430ee45cc458f8c9232f22c5c02b07ad0776236847f149106e60ef8293037214b40ee8b368adb1594319455b8c2a2a1a13ec31902a901de03b831904f9131620089148903185430b8a4884fb25ec13e851e87bf0ee4418438d8b3a155c5e9438b967611e42348a490713185466f438788063482016c52500590d4e5478b6c86930dcc31a42a98c32308a153c90d1202102447c42a586b211b4040414d887e16f2099c90911ee231c5278904817b12cc1b084b4816b10343b0408191de209c240846f01c501fe241846d08fe28ea03bc4e70b760c6420089e112a62edc01d843919b10136026807711be17242e688db054a21b203bc5c1009b013446f81330bcd013603b88e3070e0e2c03f88d50c86013446684151401013603b88e300fe2354321804d069227d446d80b500fe235405e857b01021fe403b88e30c8617fc4d285d9117621b418880e78f761c8438e86bf0cee1a242d5850a817b0134299853711ae164c45d408180ee238c321804d070e0e2c14e842301ce279c4fa84c5117614cc46d844908ea0c4446b88cd15660b9c1d58ca880ff02d40268389010201fc1c6848f0552236c3be82a5162a1754296851911ae21b416481db09a216dc0a687f901ce0a9c45d88cd07320b9c1d58c890b5e115444280bd1031053615488db054a21b405a80db02990a9e29685d5053a25fa0a6c2a911b60a94436804d07120e3458a81c5016a0d44153814d11090d46247868a855302d42d488bb01ce1fe40b989de82730a4c4fb40e7809a14dc212884c816b01dc471804d07120d44040807f0716234464285d7119a0aa414e813908222c0c16486011956180c1fa83f31176190c46b852d01ce16e446a88db073215ec6418bb5110a0d0c2a7855710a60ab431980b502450d0e54689c10b1d0aa6468807711c601341c682a903720a4c46d8b0311760d0c46a864315750d0e2bd83de85530aa42a787f911a2175c1a1840d1176102446a817307320d4c265c57b02250d0e1c4838b06850aa646885d7009a0e241c582a909960a4c2fc8342899701dc47188d10552190c46a83530af601dc471864311aa013458188bb07bf0e6449187f886a71fe41c4838b11a205cc2eb804d071a236c1528b150a5a21b40e285190b760ff4067893d04dd0aa6026835311aa0d2415489f511b50d4e2eb804d07120e2c55d840905260d0a154c04d06922c0c15488ba86930a6402642a9873215ec03b88e30692320c5da8885170618ba153c07706922e0c471804d010201fc164829905522e3c319422d884605fe321860082670a9c099886d02fe221415888530ef224ec12f8271038a09cc0678975009a2ed446d83df11a21a244da87f882ff04cc03b88e306a2020403f8349170618cc0bf82c905560ab4346822d015a048c09885a082ff153c1a487810d260d4c2b7807706922e0c040807f06a60b241558a4702fe25a446d417f82fe0132154c04d06a60d244d982a8826701dc471804d06a60d2414589b3026622145c18633055309ac0db856e82670134145877912ea0a8409942a78996221415382b110a504ce442808100fe2ed416388db0bba04ca153c04d0996221415488cd08921dec497877912ea24ec4d9828b10da2bec12f88d104e609c406781c507be0a9a265c7851262132c429807706922e0c026808100fe26cc1458a411409132e03b88e305960adc40c847d11aa05cc62742a980ee238c241881905520acc44242a980ee238c241881905520adc42942a9809a01fc2e88a41042a0aa21cbc6490c5d0df62ef8a6683fb2fbc1fa41339556013203bc1fd06a60d2430f856d056a0ae415d888510a6206402681b10f9201fc03b80b9018e1ef41548133047107f615a8885009a1f2403f807705720aec4298819036e26cc05c80c70f7a1c8c15484e30266064c0fe8232809b013441b42a7976a236a152c04d106e077c2968c5682ff14a462b4119872e1662026c07703d6020412e8119009a05fc1a8835306920aec15a82b914762cf442980bf14221fe426582a504690466026811902fe0d441a9834905760ad415c8a3b167a214c26582ae809b05fc02688df054e17943bd892f0712) (ReplayFast.packedGroup 6 0x34544de8c829903184c18e8c33144a123c50187a10de61cfc6408d2182da25dc68ec4b5073222f2640c81b16e61a92513cc8117452896159881c9437176414a8a2715c6186450d8011174606340c58a249a37208c2d488149a2b239447988bf1386215a689c5cf104130ce2ec82950bdb03ac2f6445f8c3201946628c0282f709e422f817b11fa03146194cff8356005a619cc331855339615d881e98670a3451380b7018630cc4454cdf851a177407585ed150a2c1e05b8aed81860b620bdc45f04f205ec48480c514fb29f447b848f11da02fc412816d08aa12cc39b8975174e22445138d19121929f614680eb150a299a513c28d0bba2b8c30c826b00220024273818b14fa28962de82af10ff110c1de41e9874620ea0bdc45f04f20a3405b80bf018603140bd8ca514fa28843bc871703d2033c583417b82f6288414687790e2e25d45138a7d173621fc2478ba7019e28944434a7d8bba03ac2f68a8505b1289e41182b3111d05ee5108619051a1de43c187170e7e289c2ee8a7d15c6033c07584e7173616f4247817a944f208c4758a1b12ee0ab624788f482af289c0ab82ac88bf2bb422f888b051a02dc0618c33802e0ac44de885888bf2bb447f828d017e031440f88e718662a94224845f16ae2402619c507143623c2576c0c515d92f7e15d882497570aec40d4aed851a141c50d8aed11ee23b424783ab017e1d6c4124aed851a2f7c283828d143602dc06180bf0a0e17945d58b9a9437177c0758b7d050e062413549ff91220ad4486407f80fe206a376ca1b07850e462468c32850b1bb41964279850a0a4457683910bb209e447e8cdf13b227fa66fc41111e210944608311083a239c3e988a7019e2bcc38e89590cee1a4c3ce857b0a16165c2d184d9073a0e4c66086cf17e9336e2998ab511f509e61c8828519b6123c14885d9198a107405b80bf018604144ec878f18061d14303827899b717642088291016e030c08289d90ebd33662478ae6962b173c58a4181829606041634cd3974e0c443d086f30d490e461c88285052232ce05b8ca984d6315e0d381b5002d27fe05b89b18186005a4cfc29113fe1f5402a8057002e020c16089cc8f7325d462b4391820a0e4222cc1a7036a1e3a1c8c2850722116420d8c6f133d116622c82910bbe27645334391850a2bb41c887b9083626c447a8c6f891e02fc6374ca590460aec48549b1850a0e444d8848f19492e7e5cf8778994b0a444df8c83816e030c3af49b188362c343c1873f017e26c4637c291137e02dc061874514221e3a4d8c8e512ee20723dcc39108b303142134391850a0a4457685df080a103c4ec8cc5063a02fc1c8848b07fa310c06182da87231ee447588bd1036178c44f87cb11961de41c8897508b218f44778613171e221a3dcc7b9104605b422a89970c12184c4858b8f111d1ee63dc888193621e723dcc63d0c7e184c1c28c83171e203c44087b910fa31ba641c63f070a2b9c45b87e31192209c637c4550722178a62bc71707ba169431e4c518af618fa59bcb370bcd160631d8cc10b022dc2627c5a30c6e1432623ccdb0f412e7e4ba8bb4850b0a145cf4c2b92020aec5f7c0bf103d2e7e14680bf103e02dc0618017137a278a142caed173e1764146826b020a0a1213cc16d04f12e7e5cf828d17bf02fc5e0c0b7018603143c7881b137a0adc42a4bad91f20aec40e4b9f95da02fc5d6882507462e7a5d6c5e7173e2eae1d5848f017e1d6c59b8822971f0a341358105171d2e7e05f828d04d602dc06181051736177c142cc9b17820a125cdc81d0ebe0adc4de8856971f326c0c48ae296fb0a1c5d5828496ef209420e881a962b16a445e43918f061cfc1cd877912ea12cc257863d0c7e05841c885850d8d022e045817696272c545894b7390462d8e188881496af18645044b4f8dbe1b1a59bcd1d0ef12c862b38c2a962b0a240c782aa96270a24155824b03cd095616e825508e52bb60828aec83d307a415d881b103a123c0ce41e991f207a44774aed817e2bb41468b07950a02dc0618af18e8a0aec3ba4aed820a21fe14685dd150a2b8c43f4aeb8576240243fc0b701861d14159887e95c70a346628adf8c3202dc56bc0c318052b5615a888a95931e0c39f8a9495571de42f14aa98e9e080a0b5c16b19a51a9624786a495430e045be4a8f92ea1c5c16888a5114526ae3c1873f0ef225d438b848f140622944d584af0c1e184418a835f15812a1e47c8ba711252a162ee8b0694fb17741438619198a078460142e985d20f0253bc1610965299e05b80c30ed5293e47f8649175a153c15d82b3121a2244519c6190c5d10de0b6845505ce10dc25946f791de182437b4a2f891e2e9c4ad8a2485070a440ef85dd065614b41414a2b87561e6c3d0892f0de62bb2508c3ab0eb520c61da8830941f19244d64a07838a339438a4a058c2a0e5e2b1839694030a3c56d46958516077c27381a70d290c164df830504d52456273891493f32b844de880113861faa4fbc5cb11c91f6600887d893eb172c45f49f38b9620724f8c0b9018e27724f6c0bb0196300a4eec5cb0ebd252e00580151295272e01585029383139c291430580521daa0dfc305037e140a4d0c635131315ac32949858b9a21ea4bfc5c9121525a62e588f092a7172c47c41b3836627b24a5c0130ee5248e0058013002a)) (q (ReplayFast.packedGroup 6 0x20a414a8a83107d042e05f800302161784208842502d60c8c19586f711c90cae0b682bb145623e2191cb77104e207433a881482d70cac2128411098a28bc0b68a4f113e232c47288bd091e183447585cf11d229f436886d30db224ec38b89750e921cfc2488a03114a288c0b584b501ba168c19181a109ed29f60b682ca949f0a6c05b80c307462e6a517c16d10de21c4515c455091e28964c084b2898b0cac21284110bc220345bb87a9102e204440e8815091e0eac30688230b9e2084173839906d232242628c7089f70584569410b817e042c27d8bdf121913ee1fd84fa94230aec43d44fb94421e0c39f877b129a1de44ba87a91022206c413860908a63364573863b175a1234249840f084f20541cd867a821702fc08588ed104a109c1d188f6884f02fc085882511da103c52788c6852b06f427d410b817e042c1ec842706420a541fd881a821702fc08583fb1039042e1fd810a933f00cc01a826e8217179c3c286a90ef2267c07a87a910221b9c2078815090e202c08589b1816e26ae06189bd0e89121e41185db10360ac44e1880f1042186450484df12e20ee424386491a1d267e001887910de2034510877b0f061cfc4bb848f10e2103c4348ccd10ea042c05b80c315c21da24a1c2b51121009e0138308926b06ec3c745cf8baa14942e7434386d21c3c1e1409f908620e4190840f1076027c1a148e3856a221a000c7830e7e000233dc60908b6245a14acb37068500061cd8c670cd2195414a867b00020382129c51f0a32062412948cf811e05da3e4c93f1276073c0bd8acd1a622c023aac1c1002d1c8e158888a8dcf24ec0e78a4d02f62b341308263028e038433c8c390c991a562b1801300161c9233ac48f08a628ac68c45ed8ac6211a2e7c4df191a147c0048189115910de43888770b5221a21c0c2b111210376138827301ba14821aec573038a14721a1c3d914421de438b8975151e1a945018381062a183c30889ab0dce114437d433585e213da175c0650e490a563bd892f18922d84326427992de0da212ac6190b1d027e247882b1072027c421417b927625d4677409f944231a43bc85a712761c5c4ba82710d4a142431f40398072288202ac1c1035e1cca01cc7850d521de44ba893f1276073c5268acd1a62143c1318a2300660b4424980e10cf230e4639400384f205ec14880c50006176456e8cab19aa2ee418e8c3305d626cc05f803911fa239c46088f110b2336c2ab87550e921f2201cc5d9052a00e4247833500aa23ac46283ab086d01562ec8b14807323d447288bf0af60e642ab8342800705ec1488279000600e402a8057018a027c2ee8cdf03be1c8c64d8ccf045e0394041869504a9027e0bd8003013e02dc2ef8059017e040c1ae88ff11fa267c5868b9f11150d761ae848f0b9e250a1aec8f711ea239445f881d161a05b422a8ac8813f02dc13c817b0522000c02c831d0bda01045b9809f11fe23f447388c111e223ec18882e70bc60cb4183c6750f01027e02c805700aa00e4148809f06ba2424183876b03b208ba1aec48f119e23ac1ae88bc919f0a44467875903b2276411780cf145e223a467c3ab091e0d745c2409f80aa0a443af810313b1000e0bd8279016e0314001809f0a5e17c449a81a7036a0b6204fc0b70352337c062809f11fe239c46088f111f6263c3bd86b5925e29ea04fc5dd03be337c64d80cf016e06a40628a7d013e1ad4555409f91ca22fc50888f2800709e40bd8291016e26c404f85df0186000c4df801680070c7c061810d0a6a31bc001410d816e0cfc1b58291133a238c180803d05ad027e4d8827902f60a4405b8cc5144a0c7c04f810d11f623fc47e8c570af6178c3bc8781127e25d43498b29176a07144458203045e09642c8855710b10436001848f021a24244758c81131d043624788cf021a2cdc47648cf8522241447483ab0af62c342ca8779038a24fc4ba850d0b462fd2001c321016e23dc46787cf114623d447288f309a602fc2f1881d01861de43bd878302da11543af893f125e1cfc1e48183078612dc1af82f10005289614880eb0bda276457649b182f60a4405b89b11952177c512848f0b9e242447585e319031e0c39f89771901173e2d485ce970b02fc3ad8814944b23dc47a88e5117e2c341cc80bf0f06207439f8b848b9f123c46388bd0bc61de43c1873f12ee02fc2e749b1863a09e40bd8291016e17b451288ff11fa239c46088f10622178c3bc871715e6033c4ec89b0944b09e40bd8291063a17b45b982eb144a123c58a88eb118a0eac173839919121154640c0bf10452dce14889e8944b23dc47288bf1423178c3bd892f017e2a0c40e494391d6284441146b5891e1c5c4ba89428353077c2ee8529035224d22e7cb730f71043614885ce813f0164148853511c60d0419f830113aa0394086809f0d690d7651083110f721de2183c8c711da334c448429586ba21720c0c00b060d05ee0c0817b0bb20a5413c8ada830306040bd8279017e031440f8a1b0c030acc445418182f6176414a82790c02191c062817b0bb20a5413c80bf1772286c0118c810a5614c40c08a2505660cd640d8d13104506065dc829501d630cc56c833503020432640c17b04f2286c0118613052a02fc6408c9119be34542478a030f361e84497873f1a4202fc40d882114f6205268ac2951076) (q (ReplayFast.packedGroup 6 0x250442c8c350c2e18542b38503106e1924442458f800223fc47383a90b72163c2f249418f92283c42c47c9856e2fba373cb0d0ef21e143e486a90dcd24d6656863c923f175456d46798cf2008a338c2ab0ce20aba000c0c50001243e2738970913b0ad44164853913a0fda274c9e1063213a239bc2b914191bde4b886f58566224233ac2b310c5197e29284df0baa094c5ce855f15c912be429801115bd058629585d50d92147c2b9830f172a18fa000c001013e058425789bb053604a432f848b091e20ec2eb8afd123e214c061800f0e65197e41c864188aa05b44cb85a50eb5183648b86c70c75173e16586d50de21902257c161121d05ee31f863d0c22245a070c3ab075e03820b0c001013e058425785cf02f60aec477417b85761bd414d83a7057605ec39b860d0cea23e22e7c6f70916123c2e78a7d11ca1b5c2eb8afd0d260a6c30183a711d614ac64888bd11d20e642cc855710aa26f449a826a8b9f1bdc1d3848f11620a6c301816d08aa0b2c36c873f152a173c45f852b11e9173e0b682cb0db21cfc36b86930da225d449d848f11620a6c301848b02522bf42e7852b1a1a25022e7c8af118a173c4818b4b0cbd12a64de84a904d5197e4cf8493091a115c25b839f0bde30ec0e5865e8def05b437b8a7d0da21b640bd873f11d6175414d86030a56347237bc45502da2892257c1610002027c001886f0dee122c24788710bae2bf425785d70f6e04a414d894190a6247e159802290a7186456f826b031a062c2de82ab055e0ee4338c14f024516062bd848f09260b2c52986d107320e7c1ca893f12ea19c42d185808def000c04f8a11053611540b686f710ee1754648860310ea14ac434839905ce265c2d28c888def0a6c3db857b0c7e1e8439f860d05660adc4388023108e175c4de8ade880b15ec5ea82ca82c3000404f8405017e206c0b0848b091e20742eb8afd05360e9c4118c91097a208440a89c3092326ac40543a7874e1bdc2d38a4c82c302fc40d84050002027c0b0417583561d120b0c29b1022205c3d48161103a0eac19288230baa324430188210a560da440a86b912b212440ba41618536204440b87a907b20c9441184bd02c2205239dc2b500451bde2bd8b7f074e25cc48f46f59216175425746798c26226c4b0863c8b9f0a6c5d943a78d721e7435d8677039e313c5bf436b8bae287c44d80cf038a0fd41fb831d0b7629120bac40f07320b9c2f986f502ea32242258916868308142e741e586d60d0419f800905f60e9c0f243258af60c9431f4161881e0e642f9816102ea25f42bd857712be195c1cc8b9313d61cdc39d89750de218f419482e10d8d19d62eb8ada895f0a6c56d4487861e2cc219ac3b902450006000816d066a253c4214427993a09c219ac00102da12bc4768a2b095e121c4828001013e109c07a88f711da11543ef88b314fa1b4436986d912761cfc4bb848b09260cd4484852712ca231a306c48f12ed121e257800111da115415d890d14fa1b4c49782b710be06f45338487079112be1fd8000890f0b7c590442780060fec43c4039816e030c3b44001813e03d420280bf104a20243d48811103628843bc877b0f0625d44a6873f0002209c30484531a322b9c31d8bad0072122c24684931046149c2134001817e206c4128a210f061cfc3bd892f0ef225d449d8811080a000440e848f095d000604f8405017e202440d882514421dec4978779127603d41ec80391046121c410860d0916124c293881505ce000444d810b101d18364128a2118d2181c2d2858f8b1e2a8a243c0bf01ea1014404882510360f6401c882314421de449d8003184a205430684930002226c4078619141e121c405460d904a28843c1873f0ef624bc3bc897512762044257450f83ca146a257c99f0c7e0e1431e8a230c7e181c2d2860f0c2209c4504823f089212bc25983c106be13ec380433589a6073c1ec8a4d159a098c06780e107ea19e41878c730a1e25040d083348c0306bc0e0876a8a4f25d449d852680031dec497878512620ba462480008a4f0c643b084e9819e106a254c1bb0eb10e6e0dd872480030e0c3c289310396071c00082e989520b2a000c7791276267c3c1873f0ef624bc1cd80010cd209cc63985ad05d1107624585bb144618fc58282708837176c1378273038a169c511863b091615cc5a041578ec2055c4f04405800602fc406416b811a12da04fc0bf013e10740b5881f15d60adc42c8a05052a282430c8600852b11b4429427982da253a0b5c09f083a101420d80bf077e05ac0b68279052a05b4212c48f081f2604110429582da305447b4279982a231a0b5cb770f52205c408881d04f217aa04fc0bf0006027c40f816b15d621cc473829b107a1f5414a88fd0baa0adc42c89bd078b2b7c3004295884a230420888f1039e0a541e288fa852b0adc14a885882d7027c41e800310e602fc40f88e711fe179c3bc82b710b20aec480816b081e23c43e488fd03d2125c19188fb098b23fc2f3878512620cac46988a7057624043bc893b0ef62a94629844901ba282412f861911150cae0b482ca8647149c26f89ee83d331a430384e9141105ae47f88e70bce230415b88590ef624bc14a88fb05ce1804085c619141211241e4409f817e000c08588391012027c20881e8813f20e44218a21013e1dec419892f056e) (ReplayFast.packedGroup 6 0x210405a883a88bf008c22486190c66153c22a8173073e0b2c08986d10daa1b642bd86830e7e12d4245848f08be03fc07c8b6f0096033c0708841105620ec419840d0a4d22560b0808d10da112c228889512ab184c4ab86d10da61b544ba892f0d060ddc605863b180e15dc42842cd902202e406382cc912b112401186190c66153c22a817308be0b2c36886d512ea1a0c61780f912aa033c225845108aa05cc55f8a79178a035c08584a7115e228c44a8a7d881a055a53cc37702e62194423880d0f6e129c2c080650172031c06c88b118052556503809905322f244aa826a940f202441480650172031c399445f8bb20a3c5d189650052117c16586d50d061a8c07c80cf050e07140f8445f901220a405c845e82d71b5436c86830e7e05ac07f49f9873e2a7416540e18532026407080c701720b645b2875f081a0fd24b2c0991746251c4aac02918fd252625b83910da21b4c36a8975125e1a0c352492d806600c401a8cea90db05cc16587398da21b4c36a86d912ea24bc341873f096e0e7c25b83910d491ba61bb860c8d4b30bc1e48ac518520b3c515467998e62d0a046c16102e625543528679104a11540b087df116605cc4ab86d30daa1b6449786830e7e2b1407f83910b1e12dc522863b011a245a366cca70e151a962e781608cf3058432485cf11661f7c1c4885f02e60b2c33c844914ee0e0233cc1730db21cfc52283910da624bc3688975096e0e7c5628a2a87132cec1c4886c8b9f05cc4a744fb8c26183c30882bd0d9a1c0221dc7df185e24b42f343df88e20f7a1b3c0ab19722a4a1a1c629014d0c5e13585d90ffe30dc05c8ae1031206ac40082070fd627e42ab87f5034a1ce2186c9bf186d0b862d1863c82c300e43ff82e1068611543f3843b0fd200e43ff82e1068611543f384490f4a1fc43fb8c37018e063c400830d0fea05845d187ed0216200c2ea84e70a560d9c5ce85190c2a1514319416180721ffc35281ab031206343fe87eb091e0eac2ab8161034a200a186c44b08a20e641738a890afe15ec2bb8b930dfa13ec374840f091e2dc418b85ce831f07ac5938ae1035e138c14787ed0216200c2ea8ae50cbe22b42b283190ca6252c3fe85bd091e0eac0b08443038a063c157867883cb1fa42eb87ed0216200c295831902aa16ec646851f173a00240f2834f06191906085880286870b8401c87ff06861fa414c843b0fce05b4320848f0ffa2c0c3fa8981152910ee04c8c3686870b8401c87ff0f4a1fc43fb830b10020d0c3fe843b0fea1a945d187f70fe21e941a187fd081a175c3f6810b100614ac1b381550b760ea428f8a0707851a9601c87ff04d200a425e8803021615ec26981a50fda155c3f581ab186e1dcc3f380ab02da24aa21dca790aaa10ea1a1c3ab06850c2e01c87ff129207ac5d187ed0216200c292865f09be0c3c28082df00560f24185870b184a1c5c35287fc929300e40de81af0fd630dc15b87e68e7312f4401430d861a016c04d83388877259436987390eca1e6c5c6858f0a0a245c4a443698c3218bc3188d0f0456158c21d801286cf1e943f887f7061e0c643fe86a512b20da2170c0390ffe1e943f88649100a179c3bc878512ea24c4170844908a2112c3188607171a28aa170c8050bce1e0434987830e7e1dec49787850d5224c43bc897512de1e943f88b8d17d60f0c1e485a5075618ec5bf8a2b0ffa15cc40182ed06ce0b844008a7d0fea137c3f4852f164929f62c781f117d2166411f85770a0a17ba2acc559122d082626f820894ef18643184a2b8c7628ac31e45818b02101211ac563043208d2527c537027129362388d02848315fc1204a4588a20e5425b44a7922e129c0bd4a2f8af618fc253c4a7022528ae249891694231214507c56b0c6527162aa89c4941b18fc505c5a50c1e2ef2282c611091a18f2180c5310a0a13fc1808c3e8c7315ec49f89750c7100e601c8001052e32ca433c4e110cd2816159881e84b308fc36340678ac6086452a823504b2019a01cc0c500712646323899093d7346c40e49bb988e2e9a4d5cb0310e125f604c8c8292ef030c05b877492831a341578885963e053c16447d5817e209a3e4c87b017e2e92262c0bf10490e0e41382b9101500e601c88a10001038640a8b03103900e601c8001053a026405b80c305b202fc3a286410916123c3af84110bae0fd41f9826b0076331a01cc001114200e4000829701ea1314510877b125e0e0c0708455052e19f605b89bf017e1d140da826a81c328843bc89751276267c3c1873f0ef624bc3c2893101c10e0e05f838281c32e342c7827101c209ca2c7c49314ed13164df8a66878b0adc41243a7856e1ca21c1c297018616b44df80b7078611543a240e186ee0f0c2d280e10c7619f411f866c86ef0e141c1863e864b155c1bb8b3e8073000c0008297137e00e20f4c80d04d602e40d381b50ed100060628000813f192415b82b1103e349444540018002027c0f4829b141609ac05b80c319fd07a6000809f107a000c43987d505361f2442c89bd189a042c47e85d50789042e1d38324813f0004615800101ea229c3e9800310e620f447f88e70dce23f404f858f110a23ec08588f1017e207c262849703d1042e47f85e50ef624bc3bc897512761f5427488c105ce2504085888a9283184c50f8cad18d1221626f84ed0f92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63e01c8453051e1fb414c87e90cb2201c0f287e70216200c0468195077e30dc06382d30fd6067c4008ae50abe01340c741e588a60a64147845502da00e43f48659100e0efc1858801135e0e8c3fa87fd081a079205ac0b5089611444aa49e399ea209a4cbc6471289196622989e302e6265c15d82b90cb12a7605c8c7c952b0ae415d88471513203405c806518f9278e30f80390d9a14163f582bb056a05863f381610fdd12de282885e88a72e1c046c3bf011a114c25b829913c512de1df804308a612dc422808d1792218467b8981856e209a2a1c54304d51a960d58774896f0efc021808d08a600e4403817311c222dc3f184b708aa112c228882713f203844ab850f1272033c43d85d9050d12de1df804308a600e4403817313020efc02184530072201c0b983910d4a12da4fccbf704d524de15c82bb18ea09ac503802914bd114e1df89370576114c1df808d0bc20ae415a889113f209ac0148a5f140e2a06070894912ad297e4d989bf18fd295e410885b00ca330a4fcc3bf011a265e2f082b511220ae415d8299140e1d0c4cb460b8c161c524cbc45302e612dc3048997091a1a96352895693c70234021828f126e211443d8bc511f2278c55f810b11922a04485495b92b6288a3a1c60b0e85278e021864692731b4436a89390d06327a49cc97512762d0c44a85a704c6098431d86510af11a9636a86830da624bc368897502e6038435249378086023401c88070e570aec3f382b9056a1fac0b0802283df0aec3f382b903de31d2391c3bb01da0fda366c2b9100d196615a8939144215662ac885e8b1f173c4864559912214164128065163912d615d82b90fce07be3f5816180ca30da046c039008602340b9843b182a22cc48689570c12114c36886d3132e27e44ba894d091a116c515408d8fe21e9440388050c12114c2f386590ef21e143c1897512621cfc282863b171a163c2ac4043807205840468883008607bc15b83ee8837036c28743ef97922162191c61913ae12d415541ef83de21cc4f1883d02ca2a220f7c16502520a3c2ec883d04d600a406680ab126d010e441808d103e010c04c8c4a80870234441816100720c8c1f78723107a21cc40f841b02de057c30f810b11fa010c0e5857f0d9a1e8c35f86a904de03dc0f746cd8c7618fc2d386cd1415010e439883d0fa6229c46986550cd2010c47d855709fa2db460d81f1032e19e41d786b70d7624bc34986df0e5513f634f86a11276314c33c40438baa1864439883d0fa6229c469865f09be0c3c4b8856d09fa23c406d8a5715e6010c39086bf0cf113f62928c25077213f441b456d890a15b252bc0db15e62ec407d441b914e234c16586d10daa24ec4ba86830d46295c02480431686106c2d38c0494af03f40f780cf01b607140e788f111fa28b45b688c088371b5435186d112ea24ec3e988a711a62d0c33c8a2304c219a44e98497159a23c45b688fd118231ac206841a87df207c2ec828f174602e4626818b031206340d78287040e23ec3918619055e25c42ab813507de069431988fd049e148a287ca5705950c8e41e885911620a3c439810b11fa2a240ad816f02be0c8c2ea8873103e216441e87d3114e234c30f8a5f0c7615cc2bf866d0d960af4150818708e2121441b86150ac61394317854d0bee085c109850e8647229c46987a30f361afc3548b6d11820c8c47d8c53151f07c40fb8b4303962e2a52fc5a70b4a184c27d82bd0dbe1b2c385866d1276297a544c10b11fa229c46982cb0da61b5434186a316da230419188fb18a607c40e581c716d1220e046816111062a0e47f8a7d944229e63c28931145f05941654897912e1262441c08d11fe0584510877b125e1de44ba893b0fa6229c469861f1106160e4398c1502de057c12cc2590c7618f42a0823f0b0609c42d68bbc84b3169c2d28a0b04e21b7c12c863e9107220c14589bf1899220e47f8a210ef624bc3c286a912621de44ba87d3114e234c30f883d059605bc0af8a291416220c31d4a298c7a15762d2860f0c221574562496590e61abc445861318be226c31d863d047e25940b7854092cb1f4c07f8a290a8122c64de8c4c910731942a046af903e117e0328c4c864b20cc192883e8227044c4148bfb1011044e4b281e8811b02340b0811308bd12d605684b482270adc08985818562008a089c1130c3205cc16586d70d2624b44fc84490c66153c5184121907620cc53e884082271864111817305961b4c36a86d90d5e1a0c39f80ff01f2033c25389f9073e038444180870892123c319854f0226089c2bd820b11620abc056812101320a6462e80f318f90486090882a894f05cc36a868301f2033c36c873f148a0e4461786d112ea18644a484490c66153c2538099053207a451785d9050e077c62e44a78c321124319854f019e0ddc0b9812110ca20ac2c084a7157e21dc06c886914fa21c2090c6190bb20a3c5d18287198a00a40c481c31806157c2b281210025252636c873f02e62522496c1730daa1a0c07c80d70db21cfc52283910da225d4369892f125a18644a484490c66153c0b884a6912b0ddc5a186790b4e302225ac5d9051e2e8c66280290316300a22fc08d02c221b444a80b508bd03860b9857516dd02d6309845502e60b2c36886d512ea1a0c5d38bb50c7a122c07f80f916de012c06780e11066) (ReplayFast.packedGroup 6 0xe8e15d825b974631740d582b910b907b60f6804317f2008c12d88e10fc603d42ec85e1094a0efc1d180d1120e321c464804f16a62f2c15388f9177212c441389f915262b844f143a38bb221842a18ba3005206ac06680ab16f9096e5dd82bb0572096a19bc41f0a62180a12dca271042216c08b8cc883db010c12d81ed190e1fd446480bf057620520f6c3a3066e02fc0f6890b120e0344081c10310c107b60f68bbb057620821e0c1890e890e8e50e87e884b7010c19083a304b50ec649b884487470df405f80c3016e2b84578437d83de201a12dc5d904b6108c19bc80710062eec400405d9712017202cc53715ba01643bb8ce2821b108c06183bf063e043429b8ce685d31c342ab89c70ec905562d1893f02aa1ee212dc53b0c05086e30c89710ce2110c1574203837606ac3b541f38b6e139c56b41ed817e0aec41141a796fe2c5c586410d816e26fc39240a18c26141c0ec831f120e232444985e30ef21dec49f8975125e15ec595863f038a122c21080590c8a02dc3f283bf01862b1408687750892069c3ab8337155202820ecc5df01d607644ec8b0683cb2cd43bc41d98816177c0758a8b198a27640c7c0c3016e0b6a0aac6370a1504164de8a6682072e8c05b8cf2814714b466a81ad0be1011e3f488070bb205fc20f87f50c862aec3fe83ab13062004135819505ce1f644a28cc50fee1fc43d283bf038a078c28980af0fde184c0818ad9058e052c0c3844908f211a41e086530e161c5438885bd12ea1aa449983bd0c7a07cc27c84f70146125402389c482070efc61b802901560332057c97104d602bc01482da8203010c3218abb0ffa17640bf841f0fea0c4428383ab128a1fa43fb87f10f4a15ec31c853b0ec604141438595019e125c0808af3039a1c7433b8102820b15ec28381c502aa033c56c825115c2079a081c3110af60ec42cb85910a160d8c1ce84d9131504062bd815481430df406180b70eea076453289cd0b66041407481010206064c101821b04b6191405084cd0946133a0aac31115e632ec28840d1833e155c0d240b5901206d43a24055836e0152021c01b00721ffc05a83bf02aa2404021819501a220f40c788ff0bce0794094877b125e1de44ba893b114e1f4c469826b0516160a0f2c2b7103d063e14c826a82ab0ae405ac01b01a220f401c87ff0fa621640aa88ff0bce1de43c2877b127625d44988661125e02d44a38a8312c902d600d8ad5003602d20aac01b01a20fbc41e412182de19a2068c01b01a2055415c82b1056e2404445881f0c3204846264135826a341a0aac0390036034447f87ff0bce1e1449881eb077e21640aa890111062a0c0ca881f0d5e313409d82cb02b618820aac01b19ca0aec22f8ad481a3006c0688155033e23ec0ca8ba310e607ac15c8901021623f42ea8ae50a4a137c2af8565106e160430b8971049e110c28d89d7055e094463641558036063c480885901a206545d1887300721ffc45388d303da18640f28155175211241658cdd18461b5436b854f11f61a0c34981a1033209562c8857f16d107b600d818f120221641df80d1032a2e8c43980390ffe008c12f8a050252313408588fd0276029c0ad82cb0da21b5449d8683143e226c3448a6d019e07144788a2d1181055600d818f120221640688195174621cc30c810b11fa05540f2c12905a631320aac5d5003603440ca8ba310e600e43ff881f17520b2c36886d30daa24bc3418afb012623c44608c6b081a149c0ab83ed02a9063e00d8ce50252313400d8ce510b2019439d40d1877e006c02189010e76006c1df804312020ae4068416b835e284a068c3bf0036010c48080b599ca04a422f8858811b0344287401b82d6173c0f2808d016a05ac0c78173087622cc46e8843104a2c740c189bf051621e44ab86d10daa07b44ba86830896114407c80ff01a6006c32886fd0c1e1bfa0f6c1730e7107960f6816a831f02d40b5817308760384540844b08a2063c4ab86d10daa25d44b78a21116622443098a2a831f02d40b586590b1e0954540416b807202d4402865907f61f9c61b818f02d61fba0c7c039011a196440380b5100a0fec3f38c370bce1dec497878512621de44ba861318160ac431e863b0fd60ba40c18beb0fee1fc43d28195171a0f241e182df003e0ebc590864d0ca2200433482ed0af105ae40386190243282409a8af7009902d60c78121004621b415880b48243114c0c7828f053207944158bc50cb221140b986190a1e0b2c06786d5125a1a0c0b5839f01fe112402586330242153c26541ed88aa21b20f2c18f08a60794011861302e60a3c04683a312ae1b4436a893b0d06226c0f680fe874703843da886512ae1b444a489750896114451541e583ca063c07083a3125a255a1d1c18f08a603840f2861902e60a3c3db89570daa25243418455197a29b407f880d094e17e42fb8869008202e4063806513a9079632c8453031e0a3c43d8173116e1f8c3a1839111c2038454084511272255a0c7c03908a60a3c3f682990fd2196404681e50fce063c01188070216200c0ca83bf186e139c1d182cb0562056c3f580a7027704ec238804d0f56085c11c43a38c26097c5ac810b100617543f887a50da21b5449d89750de2287c44d8ba7181618ec31e80cf038a07b43fe85730aee123451685230bde0c2e3fa830f065d)) (q (ReplayFast.packedGroup 6 0x185430b8a3a86d711e42b5863485ab013c63c82e70c3218c431784490a9e2d6c3d981a103320e743cb83c903961c543888661126603ec16a89d283af013c07a864306d621d448185d9051e2aec0eb87d90daa0b2c0b28cc886d7190c1b583af00460acc158880d108e11f425083e70c6a185c2b58bc6875f186419686310c5e343c4068469178e0adc2f6436b974606541694285808e013c02180330c86141c29d8cbf02160a144a28874850b0b9c4a28871156a0c4414242cd88d2252a0d6c1ad133104062b184691475011e02180330c860efc0238101059a0d1619b864314d216c425089ad068318bc3188d0f0abe11a451d82b716b90cde32087ec859b0d0420489988203010c019864302020b342ea8a68865b11f453b42cd8a760a6c4f341018086190c08087ef05660ac43f387eb08fa268425041018c86186431786311a1e128423487e712960adc2b187ea808f010c01986430c3e1764166828f15760404401804717990b362ec8a6a857b258450f42678d7e033c566425590460fbc42e414782be310208bc185158d038e390871507560f7436f849508a100ce0a38033108a045c2ea85e1008612941df827710f60954483852501c61b4436a893b0e2e25d435182bd059a099c011861304be298c31d863d0d120d042b9848b054e0daa166c4df10f621140ca825316da0c3c4648c25123623e215ec3bf0086045c0198147108a09dc12a80e30daa1a0c368893b120e21ec04988c9083e309419686ef11f1038e483833701ea0b2c0ad8165104e0af439b818710c211ac23d81bd01c6158457242bd84d2099e413890709be149442285d515ca14041b9802b0172112c5c188ad0f7616f4612857106b20ef212ac0330086045c422814704ee21ec2f084a504ce0b2c36886d504aa24ec4ba86830046184c12f863d0d12122c15388f90a4e29b44644267806621140218117028e09dc43d80f511c222dc3f183bf02b605940af816f057a1adc35d86bd0d7224bc3a4865d0f3a306c1a28199059a008c0c38613180e1124334864d075e099c27783c6868b306c343816f02be07dc0f880f7039614846458669075e2d84335843115590af647088b70fc60af40118c61167219a427e8c1a857b238445b87e305420b341f4869f0d4225d43a4844d0aaa155c27d82bd0c760d14365444d89ea13e42d582f116850fa660d8a8e85a70b9c5b683e90d410b36413819f05a5095612a8827059a155c169444b8896209a166c827059a0b4e43082d3089702e44f142cd8baa067c1668b5b1665095636b869316961b543518c1b0d061b4449d88e1116e1f8c02181650126232420f82550aaa0cb42d3861104e609c437e80d3038e1942196c6d50d061b444ba893b11c222dc3f1863b0c7a15fc245852711f2036c34484971915095636a86a318361b5c34986830da61d2447088b7187a0952166c6d70d261b5435186d30e92067c38685570ae62d1213bc5d5077e0a3c19b8b81120e232402782e716a61c543a88ba3032a29fa0ebc6830d462f420a3c033100e00cc14d80bf104e0adc43080b704d6030c3524033889618241f68455022e141c02183bf05720ad4011832d00660cdc0a3854f04d22b920a3c5250baa137c27686090576010c2528b7b0ae615dc2bf85190a3607140a382cb02be05bc0eb845b0c4a113441a8c590f7602e406382d883af1e543c887930d521c3c34981f508be16620a3c60916f615fc2bb86d10da61b5436b893b12ea2534351869315ce116c31281f50b3211340188049009e10ec1d081470e0a09bc43286fa80670aec046855300650236410885b00ca3322019c60905762dec2bb857f099e075c22d8625089a0234165815f02de316413b867b006600c401a898d0f6909de03282cc811b1b44369893b0e920b54046899f0f69023636b86930b321b4c3a48c3d04ee1b54351860916f615fc0eb8625089a116c2bb8043094a023438086fb0dfa1a7438284cb15a20e820ebc043094a1e543c8879312621aa4387874b0d260b2c61e859902be05bc22f81f5006a01bc34d81d709b3128c16ac2cf05aa13ca267c84710961ec4251845b0c4a113437e870109960b2c0af816f0cad132e36886d312761d2413b8c3d0ca2034c131827289471e2c3ca893b12621aa41658c1b02be05bc33c8668865b045c22a8043077e128c15c82bb065a154c0dd885a865b0ad401182b905760bac021408d8c122dec2bf8577009e0b9c5ad87b303320e4c1ce832d0c4a113437e898b0ca2057c046432d8f161e543c8897512621bc457382cb065a1b3c0af895e85d70a3c5d18b81032a00a452b8b5b102a213c05c82ea83772e8c0dd81ab1985129e0dd80b90ed1128e14783378baa324419b81ad835a00b222fc031185210ea22ac72b08a70ae415d80bf10160a6c4d841ed806200d40fa411783da045c422890b02160a3c43d445188ca2bec24c4117822e112e15d82b9056a281c0114117822e07b2221c1f103ee073421d4211847608e4108825c8877012402786aa87db30344bc8c2c822f0a3c08b82bb10460ae415a885d07de008a08bc10b05720aec423880d056a008c08b8a9d101907b60f683ed108a242c1fdc10b10f50fb649b81ed07da0aec41182b910ba31d41f7c11718b90fb608582b9108e0fb45d0887487db154c0d2cb87034907b61d881ed1216) (ReplayFast.packedGroup 6 0x23843f184a5077e04a4096832b154a195c47c87350816126426484cd085a0db424441e587f609d430480230c8a010c0d285e50ef21e143bd878112ea1aa4497894d0d26305431d863d02b6122c0f28623189207b40b7815f182619ea221c2b9096d09d613a83fb85760ae4503889c84eb18240b080230c8a010c2528275034a17943bc87850ef61e041f6897512621aa4497869305760ae431d863d059615fc245815b181e022c0f281f7032a0ad415e84df14e90af612a888e811700c40454275834a0ad430485e505720aec3c086930f0a24c43bc897500461914021863d0596122c0ad81e50aa60af20f2c9290b3211245c841a580460ae415a82bb0ab105860118161034a21143f188b711c22434586857b0ef21e143c0893f12621a4c2cb859106c6069c2d1860f0c22143437d81cd02420b2a0d2c60900460aec15c82b5034e15620b0c1a502c22114403810b10f60a345d080bf0393260443041618c12008c0b081c9108620ac0f28ce88393008c085887905721794423877912ea2ed415d8a8910c5058601182b9039217943bc8975176a0aec0ba828d02c21faa0e4c275100906960d283fb0046010c25288450fc622dc470890d120e17942bd87790f0a1dec3c0893f0d5224bc629869316562d2c2cb8591039a07241b181a70c221bf437d87c10ca20484553844287f70ae415a82bb17760af6046888c834b069415e83fb10890af60118bbb0579112e41d810b10e10af6482883f0fae22ac3738874834b141c0118539008606944868907100e17942bd828d0ef21dec3c0893f125e1a4c5958597038a0e3c15e88f90bbe294215ecab3061e0eac55a88c908421c4c19c41a5804615ec0d28275851a05d20d2c805100217942a9833c82eb0aec15c81ef017e02dc248410d82ea202a019c2bd1769008e01180590065039e02e81c501cd01762998299036e0172073c31104ea2bfc304887a80b30a644f44047836e2e8a011c023008e016448140478086011c3218d11006501662bd80230086011c321803305322aec1f788f311860c4402c8801034a039c43a4059853226cc05f885b056e2082011c043008e00cc08680230c860a6468883ef1189008e021803300460162174c1650a1d008e07a80430c8600cc14c8d11157623d40d2887701b60ba40118a1f0d6a1ada174c6431a220cb45e4882303f70adc42e41a5853217644a2826b03f62f3202cc6430532344440189b3017e016415b8822821b011c08680430c8600cc4f2803300860694174844b05320fbc434857b08a2169c34486bb17921132228c63b0f3e26cc226c6930e1a213a225c29d117d0fbe29b89a485d300cc2c9857b05320ba422541a5808600cc14983ef089a251c42785570349113601985930af6251c226410d8086011c321803305322aec0218033008e0a74228810d0086190c18882d50c72181c3a3862f0a9e2a3214ec53705322692086c5070fea0a74086445192fa1ff2226c2e910ad112e4d98856886324bc5de4423927618e4243827287df107c52742a789e6318c26b8d310df61a5c0ea412182be0482115c70b0b56198a02cc85d00b21faa023c0470066010c11582990bc212941a28cf71216209c0518b9702ca21ec20d82a6868b0a640f5893684572f2414c81eb04560d1429b841f16062ee449b88f9104e21ec1c1c165083508ae14c812919ee0ae40638a5e808f00cc023804280b3108c5cb404785320efc023841f00b20df2023cbc90532011c11580bf172e07ac6528345868a24dc464434587060d1448382b910b50d162bd82e905762182115c29906f9011e211837c8067011c021803304560efc32183450fd20fbc0118181083e2a445378c87108220ec4158bb504be31da1f7c619130e18bc68784690abe1b121a2c643053618140c0422b808e010c01986430456008c15982b1101220a423e84a106d60f9c5aa42d596fe25cc55a422b8c320cb4115862f0c62343c23483ae84571864519836b0ac618c423486c4808f010c0198643008e08ac5388a730a6216cc4f782d5094222a2115c0330086190c023841f152208ac07a83bf068a008c30982b30562040423e84a10c6a185430b854f196e21741b5877d0f56004c3ac43e98bb20a3c0bf43458c86186419686310c5e343c23483af0ac6004c00580cc845700cc0218643008e107c548822b14e217641a28042845700cc02180470456008c32182b30202107c32184a10b6202fc2fe817f0a560a3c19b422b8c86186419686310c5e343c23483af0ac6252c009829b0ce208ac13543af8ade152415780ad0ce1011e0218033008e0d061df81818c86060416a802311520ac423e84a1164e18d430b856516b90b5630c832d068106062b381bd06d626b431685030c2a185c0c04047808600cc321804705aa008c15982b1102a213c23e84a106d61df431a83e70c2e1eac009872485ab186419686310c5e343c40a8469056e213c3d58694850b1f6405785131799011e023803300860a140eb80430066190c16a83af00460acc158882110b611f4250836b07ce185c49143af8c320cb4318862f1a1e208423482b71246158c42d42d585ce09b402780f5008600cc321861f077e31e416a80230c260acc080847d030e18d40ad854f05962d6c3d986d103420e7449d8b7516710406454836b075e18c4080862e875f))) (q (q (ReplayFast.packedGroup 6 0x24140748879050e072c2bf863b0b4e169413886b70d7624bc32e86930ee20f1a143c0230086015c0948805046a24140ae80e910f2042c48488dd11661f7c30c84a50cae037439a86b7125e1d242118c130dd2091e24c82ed07560f1a11ac619184602dc5338469042a19c206ec8b30fbe037431e817b0b4616941768555139d037646e88b30fbe129424580dd085a125447b840b0bb62bf433881a1842a299a06ec6570e6a19a4374849905da15541d583c70e2224cc55684f3034216ac06e422f852e030c4d980b7137e1ca20f9c0b701861ccc10a84e7128106ce0118057033a186407480430fda1e943f887e90fd606c411a81a5184618cc400854f0ad633a44a587790ef610b44ba892f0e920a1c374419d908627ec40241418a5206ca074c14103e603a4148867c81d303a40f98141017e067445441f3828207cc0d4c129056622a414681a88283010c02b8023077e20140a084cd0fce11f42f387ef0c3e1e144988247056208ba123c247030d13360a0828185661fba0a0c05703e60a040a0435989ca0d6203bc5dd00ed00c61bf80308413177410442318bbe08c2085c5c90215132e2ee87d884eb170413a444d8c12113206ec5d301b90d661ac891c87c7237c1f144c98c121572142c5dd050912d62e6852680ef100403b443b8b92249a018c0310875082629482088923177c57c434f86fe233a033c34f00cd12262e48638890f104428a447b83d61882239c59b189d116e2ed88ba86eb170c3a64037806e2a82186c4711a150bbe2ef8722852b11d414a42cd8bba2452152c3bf0549009e1ba80268497092c63642818fce0a2c18640e983e6015c0a080e9033b02fc14689b081d3186405f828d01d209ac05b82c101861d140c58ae1055e19c451f834d06b20bba0a0c6190046010c25288050fce1fa423e85e50ef21e143bd87810e2e25d449887490d260b2c3f387f70fe21e9430f86330a9e16442cc857b0afe233c4018c0f028204fc2ee844d033a20043fe856d164e137c5ff894a8367137c0d941f380ae0a040f9428788ba0bb424f428180ae008c15b82810bca1e1449882cd050d108e31e817b0b4615542e242cd82520a3405b89bd01862b8c16585df025a2a945cd4287856e04a414682cb016e04b40618aa50e52215c00785df095d0a0642f828d020909662ee8908845f251c3f541f3804620142f287810d261dec497878512621de44ba81290c32010c19582b705961fac096815d154a1ff42ef81ed08d206942b18219146619c426084b90e4507b63fb87f10f4a18cc2a7856b0ac616442cc894b0afe10b4614860c83bf203405f87ec806b00c401a81f50f5907662c8859706c60e820d4c9bd04d602dc55e40e98c32275c14682ab016e2c4413580c303160d54091807d01d20a0449041a588f20b320b0c5a5169d03962ae863d182e09d2050c54f0b21015e01181a5121a015c2f387851262238445b87e3014221ec51780e482ab31cc13940e58bce1e144988c190cc2010c25280e502be3152072c5e70ef624bc3bc897512760962050c161034a015c011890d0bce1e1433080f50516028448581df0bba0a1c06780d5104e03941ec80b9040d0396011890d0bce1e1449882cb02be30643c086930ef624bc3bc8975116e1f8c02180e50c7a05ec2d286de81cb238445b84a501ca18ec2c887030b2d03963f181ec814305840d28057004624342f3877b125e1e14330877912ea24fc47087e3008612942bd81a70c7e184462781c501ca23e40508a0a81cb0a2c2ef8287019e282c06ac16501f102861d585e70ef624bc3c286610ef224fc0b289b714b203fc36f80d507b6007426d850a80af05840d2880700462434021805710f6028448587d5056e0acc22d8892814315ec2f28779127625d431c863b0c7e169c245827307b623e4205842280af05840d28807052e1f94011890d0086076447c81f3131e1de43c089750d2618ec30988930142242c0ef85dd08b60a1c11780e500ae06a4386890681430a5c0ec81f312ea18fc31d893f121a23e40aa8c4f06220714464899d0141116e4308ced12ed07ce3f285730af6242c0ef85dd193611cc07281f287f714a42e841a58c120fec0d285e70ef21e143bd897512621984497894d181a2b9c31d845b0aee15fc60c846b982e304c428445596fe134c4ca44438576110a1fdc16103ca07ac14b893683cb12d415a87ee82c3008c02184a503ca24342f287790f0a1dec4ba8931125e0584165816507f615fc506863a88a308940fb43fb8fc622dc4708023121a17943c28931059605bc0af8165008612941b6c5e50ef624bc3bc89750a8228a213ac63b0c7a07b62bf854082c3008c0f2890d108a17943bd892f0f0a24c40b0890b0c8a201c165836d120e07b42d28c270fa907b626f8023121a17943c289310596201c3c086930f061acc354877912ea23843f18043094a18ec31e8c0f0afe07b4467808b0b3207dc2a781950a06311416f827486db008c48685e50f021a4c3bd874911c222dc3f1836d0b4a18441fd844d889a15542ab84fa889b168c5e9859909e60d7c27d43fb8bca1e043498b4b0f0a24c4165877b125e1de44ba8043094a04b4195815d078e2a9417686fb183a05ea1b6c023121a17943c289310596201c3bc8975008618ec31e8c0f0afe07b43ea4275866223220f6c48b02b6) (ReplayFast.packedGroup 6 0xa3c2ec8cc50b3e03d414284cb128a27c432189f311e2182c55c40878bb2233406188fd02e6143c0678bc280af021c02b85cd0b8221ec4a180570b9a021c54a887a810f015c2e08087121a250c04380570b820226221890c810f0a3c044808700da0ec2044c0570b8202245fc88908113021c033828f00ae172c04484bd0116029405c8ba3032a031c06e88c90e4a0ae4032884e81bb0a3c1df804f05a62db4353868701f6033c54282d9005a3322052c06700ae021c045828f0b96022425e8827102a0ae455f880b19ca2e840dd855305d5022e15d84b104ee265a044c28f01ea23e426582bb13e602e45d1802913b9021e02b85c9074625fa033c087014a019c2e085cd0b7e0efc04488df11b621e4208829b02fe2e5c64884bd10e620ac074887510d222444e182b3108e203413589bd094d022604380a500ce17042df828d198a02fc0448b6b098a12bc0d4408980ce029414680870b82172c2e48088810f029403385c10b9a17240438879051a022a043c0a500ce17343e480a50536019c2e48086814b019c2e085cd0fda1c7c40280dd00ce16fc2e687ed0b82201414788d101be030c052871e81bf019c2e085cd0fda2014147837c811316fc1df8cc5011202fc06f84af12f9022644885bf198a02fc159808881d316fc05f80df11b61edc25740df971e05fc50d40dd820e1fa2052c59f014a224415987e71746065418b40c3881205fa052ccc50c3209ac0ca80a509420c5a052c26b00520efc3f380cd00222a4c05785170a26310c65f848b0eb61ffa051c28319a9022e04381751219021e2df8cc5017e021c044c5bf13e6208c0758411150a180c0c78486810f0aec15b810280db028c3238d1080cf019c03686d512de2884043406d80ce022406180bf00da1fbc07487ed0046201402b80890086129403380c30fd21e9423e8a210ef21e0c3c0893b12ea1acc349889b143e301c5da81c51822200c16580a50a9e18cc2db85b10115030e3f380c3101101b606e80bf00d903760338089101201b4061c297018602dc4df874480db008c044819d0db601b2045c7f70f4a0d3c04585970ae6146c291852f061501b602b80670fce010c23e80890f4a01b4011819d0c32129416586330a9e28843bc87810d2616444ba857f014b28843bc878112761a4c06f834f0b31022603380e90086129402b83bf03d60224161806d0216041451087790f0a1e0449d86c112ea04ac49886a90d26267c1bb82cb02b6037c1a78177011603742cb8599010a07dc0c281f50ae6153c0ca81c5021202fc4cf88111046202c407810104be184c50f863d019e122c09284790c5211a451d84e50a9a082c10982a304ba10d4052823b022a00641bc41258c6602dc06185b70c2e1d14092800f0326056410780828213285423d410580ce021e01180868113019c0748043094a015c011806d010e28843bc87850ef61e0449d8975025624c435487490d26267c1bb82cb01be0d3c2cc854f0c321294044863308fa11e423480b7018628ec338821d0e89037e09f8c0f0b4e09ca06ec34f011611442cc408983d61fc414f87e704d630dc0ca8ae103ee2004045844d181d021e262880480db019c07481de80cf019c03682b3056e1fbc41689b5109101b6043806d00ce010c2528a210ef21e143bd893b12ea04ac498892f133e0ddc19582cb056604b40ae887d154a195c39a82f502c218f2043c06701d219d2036c6f500cf019c36a896f0bce008c40280e910f2019c36b86930daa1a8c369868f0da225d449d812900ae06740858909056e217c095808702ba01b406f88f70bb602dc533821509ce086a043c0230086015c0948235120a0414085890913f6186406e81690286043c043812f089218cc2a7856b0ac61664524838f073a110446384210212131a043c61900be0224043859903ee153c0ca863304762fb452041438c320684157412b92ea24ec2bf81cb084d037645987df025201ac06e411f8bb6137c3c6860081bf125c06f814880db25d449d81450286288c139406b889e1174374406782562204165816900ce04ac15b80e90086129402b82cb025a05740358a21154a01b43bd87810afe24bc349811e80db2884552877b0f0224bc349811f0af601b430c822f1052210441f81bd03e501b6510877b154a08bc3a4892f05220ddc3d6882f0cae05ec39a806c80d705741bb8043094a07ac5108aa50f0a1dec3c086a9125e1a4c01a811f0afe195c39a806a823f0ddc31f863b0b22165c2d2860f0c220d8c1e38499059e0d1a036c92f05e901ae17a8ac50c79019e09582b700ae186409480e900861fb43f5806700d601b4165857f025a07b43f481b1004a0694319854f067a33a2033c057056e1fac0958619025203a402182cb025a05740b481ed0fd206cc0d88257004a0694319856b0452252c15782ab023e0b22012ca55004a019a0f6c0570c3203a4011804303d60cdc14f8a21154a09ac4de877b0f021ff4014892f0d26176c3b981ed0776156c0d2412b856e04a40748043094a015c0118879100a1f7c45988dd10be067419582cb025604b411a8905050e1e8c3cd87a10f3e1afc354892f0e921a4c5a58291048e072c2bf827103e216442d684f1078d091e0ae82470d8e262c1d6866e85230bb42aa849e848f304c32b8735048e262a143c0230086015c0948805046a)) (q (ReplayFast.packedGroup 6 0xe445a586fb0d2e0104279868109ed010616f833f067201041c7872d022d01ae029806700ae01ac2e485cd11be236c43c8cbf0a5614940eb886880d7014c03381eb00ae187c07a83bf004621e414f810b121201ac47b85db010e209423e808b1122029c309815b05961b4436a893b12ea1a0c44d863d0c760714059408b904a176c30c826b0c66047c25b8b1d0a9e093c48284e7031202c45f940878046042c48485db00ce059416586d10daa24ec4ba86830126231c18c8407096a1074274406b80a6008c43c84a500ce015c30f80f5077e036c174882508fa01ac44880a7143e056c49e406b80ae008c033805310f2036c174882501ea07ac14f80b90756042c46e88b30fbe187c30c826b0c66180425b8b1d0a9e2414287818b0162057c0b782ab055e043c0a782c9047a04840a3866d006e1b9427e81970e62098c05480e280a7015c033808700d6167c2e485cb0b82242402988ff0c922afc4ab86d3125e1d2455c88250712217c1c680a10265014e043806b0b8217244848b6b00ce015c30f80f5077e014c448808b08fa029c48887e102f2078c1c584c3097e0bbc1018b1d09ce083c0c9408b80d617040338057010e2dac2e48909169a014e3f083bf0c32014a035c06703d6015c30f80f5077e010c252806b0bce30543bc87850ef6056c0b2815f02de25d4354892f006a022c23d847d101e184c13a408b84da010c252806b00ce30542f387850d521dec49787810d261de44ba837703d600d40458507014a153c2ee816500ae1864319844908fa11e42348a3b0ab60ea41e140a580ce057c2cc85910afe051c22f8a5c8117019c2f3877912ea1e04349893f182a05bc0af81650086015c045847d08f211a44118a3b0af6069c29f85910b2e18fc308847306c6073462c408b80ce30540ad80570c3e03d41df80a700ce179c3c281eb0d5200d43bc897506ee1e043498c1502de057c0b28043094a015c30f86190c66153c2c8857b0afe22bc1b6406b8086021c03380570c3e03d41df87e101ba177403588910c26022c052882508fa029c0ad81790596078c36886d512ea1a0c31e863b0167122c2b980b314da231a059c319080e2d02052c06b0de9022e44886130086129403380570c3e03d41df88f707560acc412847d014e056c16586d10da625d431e863b0aee10c2035c0dd010e1f84021805700ce0efc30c806b00a7029416082bf0106022c412847d02f218cc25b854f049e028402988c70162041448240b1833e2d6a029c5dd0fc20e9418c840718f6131c51c852306b216ec27382dd1492278417d8053067502860f08b1c81170afc30c85dd0252059416586d50d06024c4638319080e31ec51c8671011618bc3198479097229243b084e50a9609fa045c619049e1524524856b148e270410f406b80ae186406e85dd010e1f84021806701ea0efc47b808b05820afc041808500d6209423e81790c6612dc12780a109be2e644b88a4d087a2c7404b84c703c20ccc21540a184461864319854f0bba0efc482819f16b6231c58e80b909ce07841ac89710ade0d341de406b80ae1864033816505961b5c34986d3125e1b444ba850f01b222cc3ef805715f6112403586330afe0282045c067010e23dc02b861901ba177428388dd11661f7c07a83bf13ae0aac07580b10166082c41282890b7a05940e284df0596143c48286d701b215f4120808a81bb010c043806700ae187c07a83bf121203744488bb50f460acc4988825059611f40ad80a681bb021c48487e10086015c033861901de0f6406f82c1057e020c07480dd104a11f431981059732126c1ef40dd8c321f84094816501ba10143178633091611e423484c105de292409186011a0e0d5c081c02b10cd03a604288dd11661f7c252890501a212dc2bd806702ca15f416586d10dae122434983130dba076206fc057010e037c07440ef80ae186404389090af623744598043094a23dc077882508fa18cc2a78cb701f716443b2892f099103be03381650596143c20286d107b61222052c6190bba03d41df80ef09be029408f897107760ee40668b99139503be30c82ab13ae177448280ef104a11f467e86330a9e193c1278a491422217c523819f16b6231c18c852309ce2c72077c90511ba22cc3ef85dd025215f44638319080e31ec51c812301de05443b040b3816621fa075c9d701622a6458e408b80ce05940458661193e03aa045c06707561c54390876f0dbe0f0c5a5844f0116262c342804911a903ae33086a901aa058c0f88199161503a630c81eb0bbe2c4c07680ef13ae242448280d110be1a3458784eb0ed625c4063833481bf015c30c80a5104a0374319847908d20adc5248b0f10bd03762b380af856e217a052c61908fa33f42b68b271491022e1d58c210dbe11ac01b83dc810f019c02b85e10bb2008c147859f0b92172c04388910116029406184bd015e23044ab86d3125e2ae41588815051e213c05c8ba3137a0e6a057c5d9051e015c05280c30bc2019c01185c90b96021c44882b3157e0ac44588858814b019c02b85d900460a3c2e485e10b96021c448808b01ea132c4f882b313e5022e2cf88cd018623f455f8957118a1b4c5d9892f0e92240c55c838d1046217405c84a8810f17641478cc503d609ac0ca80870116030c25e80a509be2b8405740a5975e2afc16988fa8117) (ReplayFast.packedGroup 6 0x600c8001000623b4062880480070a6c3fd80b1053602a43ff8003100e0a643f4828f11ae02cc19b85d50a4a137c4cc808704d205ac4ed85010aca189c3c385bc81630a6c058880081670a6c14788d705321fa419b85d50bf217ec20184190ffa1fd4102848f081e17cc0b685730fce146424185b70c6102c614d80a90ffe000c40382990fd20a3c06480870fce05b446b83370596175427380b10fd602cc2dc83b5079a1eac31940b392e20a02058c6d70d261b54351819f014a1c340f887f50ae602be0e286c881530a6c0018807082a190c23a86310c6a16e4329837307ad000e14d82bb00d500060018019000226a2052c557033e1b4c36a86d70e921a8c34984f903ee0c9c2cc40018006031400c8003000202944508838814b21bc2e6803908a623bc11685d5021623aa051c10b10dd000e00080190ff6201400189250fd1000e0f788070006200c2ea80a31922180c0bf88010a561ffc3fa839901921f9c0b682cb0dae1a4c2cc85570fd626f404340a3882a100c20c87ff0ffa1fd4247840f02da01ae06487e68007235c28383368003006403589a900d6000400c80a5018a176441c88ef014608b447585c90005029649b8001803201ac4d4806b02ea07ac00c85d9015202941168001018a23ac4fb841119bd029600c8175014a01aa054c5d90b9200e411680a5818a23ba035c01902ea1fec40288070bb201ac40180a50766032404389bd121e22a2052c4cb010f032c05d877280d7015c3ff85d9198a01ac5dc80a50ffa021c2d488010a621fd2052c3b301921f9c15987ef04d602864b88619011706344f640878bb21ff451a879f0cee2f3c5f1406b880610643fe85a90fe9015e20a83e880a7176412c40518336135c27a4019803201442e080670bce1dec49787850cc22f740b880670b82179c3c2893118321de44ba83770ef624bc3308043094a015c30f80e480a300642e08067008329e42f3403585161774079401980ce015c0208051006a210c43c85cd008600cc00c806b104a014c043889108fa176c05087a30f4224c435f86b312260b2c50f889b028203dc06781c5120a022c2b1856b1492126c1dc845b07fa231c1878b1a811718cc04586150c2e2c74124872e8143019c07a80570082014401a884310f217340218033003201ac4128053010e2244309847d0bb6141c1ec84a511ba22cc3ef8c070c7618f42b9848b0702217c0a0838b120a022c2a786270ac615ac524842d0772111c4b68a1707fa231c18782e701421b4436986d512761d2437882a707260ca2050cc190596057c44b408b8c66185430b8b1d0116335a043c82508fa1f8430c84b70c66088c127808702fa04c4345408784d211f430c8633010e176c58e84e703b625c42918c9907d60f942b7836f098d01ae37a80190066010402880351086015c043806b1209024e25a84e9091616ec26e863e810f176c26f8529036e25c42d084fe80d7015c30c806702ca00cc00c85db0082014443c85cd00860ba416580cf0da624bc035862f0c66112425c84c10dd901ae03381650082014443c82cb0da61d2417480cf006600642ed85cd0086015c2a782b710be158c2b58a4909360ee450b8971118e1344584401980ae00d4020805100d6209402988790b9a010c23e8909094a019c42188dd11661f7c30f80871122097c3098bb50f461e6c49886bf125e30644898a1f18be226c05c81d103a6274c33480190dca1dac049890509a60bc4339845507920eb42aa8464812706c45938567061a1cf4045c2010e5d021e02b804100a221e42e6804300d6209423e89090af6129430c86330a9e2f9c2a788dd11662dfc2bd80fa80d70104028803307b221e448488dd1166019c0b2857b0b9a010c25282e90596035c36886d312ea24bc5bf863f0b4a183c30882f50dbe0d1a019c04100a221e42e68043094a019c01a884311661f7c02b88f701b600cc283806b104a11f4043889104be287c56586b70d7a24ec35c8495092e24bc3a486f30da21e745798c191226301c0a086e9006e24142aa8d04810f187c30c86330a9e093c41288f701b60eac2e688dd11662c740ed80870a5e147418783e10e322564497879d099233e431e408791ee231c102851d0a522414567822b14f501ae1c1806680670104028887900ce23dc06d890900d600cc448406b80ae010402888790b9a010c03380db121215ec02a867f01aa209423e86190c66153c38584a511ba22cc2648cb680a7014c42140558b9a24ec4ba8c9d0d11014601a805700ce008c2cf85cb0b9a237c46d882b0a5a0a640f489ab197e0594434808710e50106020803510860a2c02980511049014e05c830480a3010401a8843128e02ba020c26d006a015c03385d900460a3c2cf85c90b960104029806b025202e40898ba300aa065404584bd00a20c9441e408b9082026462e406b851e2ea403584bd020e20cc41e8809010f0e644dc8ab880d72104411894703f5014e41d81071199010632180c30bfe20ec29688cc806b015c30f806703d601042e085e700861de43c2877b0f0212944ba89310d5224bc3498035185a0b2c60c816502be05c426482748083014c03381eb00d6010c2ce85c90b9a237c46d88650f6a21ac43c887302e62afc4ab88690da61b5436b86d90a5630942068319125e1d2434186a30d261cfc43a8c9f148a)))) (q (q (q (ReplayFast.packedGroup 6 0x44c08080a501cf03240734101814a032406081011585051640e880d192a208a080c04f0c8622e40b28100814b029c05280ee81fb25a401188e681df037c01180ef11c9029e4fa80231179029632184a50182187c07a80df004620e447482b310361f1425080a70c6a185430b815b02220b2c2b580a510a9039e0278ba91171030630c80c1196a03d406b80e701fa22fc4608131891e2f6a07ec619018232d407a80d701ce236c098883d11e2013c06d80fd027303245d4413182e62afc41d80db091e0d44521865b044103ee68b8161021605cc156840e81cf21a443880e710e5035e2ec828f174633145e6818913d9030607a80c111b6008c41c88e510de22f406d804f01ae03be47380e782e6109206bc6190942206c0b280fc818318642ec8323051e2e8c1608cc5179a00a45b3818918062df40e1828506d22ee43218428816702cc4ae831d09be25c2059c3b30806175c30c897109be0c740b48475029102a62e6811501de0c44484405981760c12013c02700b227fa036c16500bb032441240598112009e000802700b2232405489010166017403680c1130a008c4778299132103061498991041223bc4bf802280db05cc47c8a87091e311a02ec53300ba175c03689850046039a036c5d70a6604e40dc80c080bb240407a895311f201b443d80db06a201740e2826e8167016405489011192009c00080f5108a02cc06b889117f203ea06bc8451202232407a80d701f7261401188ef12ba0c3c08f40d781ae0302073c38711dd035e26f8525051e2ee45d0849113f20722060c97f004623bc20181688167000402c80a9120223e424788c902e6103c48040a980b2009c00c88ef015214cc0598299018102ce02c8027015200644778001040a23e405980d7121502ce29984150baa137c5cb8c1f173a14640fc80b281af006447784150a6604e4464898501ea039a054c059003223bc20a80270002211407d887b01ae175c085890b09be266405480c90d5a224206bc87b108a232410288f9192a035c48540fb80b2006409888ee80b3009c02c80fa8287123c4fe4141819602ec00b40fb828a0504013800101f6050c4a141598bb20ecc1fc897b190a2edc0768439087e05620a1c0f50286058c1d985d712ba0c7429284df123e16f430d861d060609a42804163828632c407a83e302c218240b1848f14061e8c3d086bf0de6290c21b4143828632c40b4c5d907660fe418e897b190a2edc05584390c3a05663b6858b0b7a138c16b41439962050c15d80c913d5050e15d814281f705140a08027000203ec4a14113907a20ec0b9848f137503ee20182050226056407a83e3022618240b482bb01f505a6201811302c7236c22588f482c323044788873192a23f20acc5d50a4a137c28c825315ca0f2c28085450b7a054630e83028227100c08940eb882a03aa054c3b30b7a186c05484b908cd05261d98a390fe621320a2c02700b2051208ac0db022905164a18141004e051415c82bb19f6052412a810b140d052620a85d50a4a137c0a4814f8192202a08ac93b0e2e04520a4c1bd0a020f3c1ea80a90b79051601382b90576289a0a1c81f051e02e45d18ae10ea905064a1801905720aec0748854827f0ae442a410d803220e2036c8f9120223243238be51a3d009e036800101ea009c08684030262257418e813f108a0a645cb413f800203d4036810d004e04c44ae831d10f6261448388c90002013c20183b30fca0324413816505961b4436a80a50d4621845b681f5032a07140998891019602ec3ba84e715d104ce4ba893b0c2624d450f41318192049641382b7174602ec6798860821b009c0368125108a02640864125804e0004036812510f6232447c80db009e03f4096c1650192209a07ec57501f90496013806d000203d42ec828f04d602ec06586eb1799043605d80cb0ee9009e013810c822b2724344410d856a0ae415d808d1121009e15a8891004e0aec15c89370532281a013c2b511220aec15c806d0002043401381148247162c651411f96462a5c4ab40278766100c3048cfb019217343d488111016205c2a98b7b0afe128c31284490eda162c05d802706121d141b98588822b0aec304811501e603ee064880d102a207c02780fa822b236c10282bb057210540798cfb01b604540278c9504aa175406486090f52204440b855316f626342b9857f038a128c29186250b76139c224858b01761d1208ac0c91029043603682bb05722e8c06480bb01960432089c0f50bb20aec1478ba3019202ec10380cb0781042605d80cb0e8904162ec8a0081e7032440e40eb8bae3342071c0c9103d01b607180eb0b92173400c88eb00da21ba075c0f301c7038c075800081f7036c5f040eb803222f447788e9107203ac47383990aa6269c5b640e381c603cc2e480df08120a645cb80f7803223aa079c02311de0a6415c89b310a9038e071800081df036c49d805506ba09ba071c0e3003203ae47788e91072067c42a82b50576221c074c81b01cb019452540e3894a038c2ce8019117a23bc47488390aa60d4c27a40e38046232c44f88bd11de23a441c86090aa62db434f86a112ea1d244a68bf1192e189417182bb08c610bc57340df803227da06ec01911d9035e2ea852509be2e7428c82530167151457240b1821621ea054c5b90c361874001c30307ad) (ReplayFast.packedGroup 6 0xa3c5d18bb3097a00a403e80cd003223a44758c8f01a2215203ec28f00220d9a03bc001006203f403b88db00462394098886e80ef05cc08680f50bb20a3c5d18bcd01c2062406f802311ca1f2c44f8a4b12ae143c247881b0da21b6406c89750e7e115c0bd40318042000c20f8643152200c4086899b006500c620f8475196a16e430a8617004b162c1eb82f7103100860008077108a000c018840d0bae03d4010810510f6261401188ef076625741878319011a242c04d8906804301dc0018031000203d400c88ef00420324092802480ef01dc0018031081a041403e808d056a0ae415d8891140e000c00080f512ba0c6418783b3081a175c0648821101a208c04dccf116f2122c3ae826707ed02363238a6e80fb000c018840d00ee04142eb800101ea0ad4448807d0a560c6413e85bb0b720eec28f815701e2092c0a982aa80fb000c018840d00ee041446f8023014620e2010c40d0bae0ecc1fc852b0632278401080eb059a03b417f4077800600c400080f5056a0ae415d889100ee01f406488211012023467d810b04aa0c64075408d851e2eec25e825a80ef006415d82b910aa206c647807710dd01f62eb8531176629bc25684b908ce09a468040778b9a01f202dc2fd00430cfc19c809b0042016a018c00300ee00c404686470a8d02360018077083200c40828001011a236c480884511f2242c43d81cf01b60d44137408d91b6000430482bb01e633ec06d814301c500c60018077014e2e04018808b84d228f2018c031108a0ad415c82bb140e2242018c003014e000407a808b11b601dc01888e1116e1f8c47c890710f602c409682ca8063236c0008003094a182415a82b90576224467d808d01e6154c1f680db16f615cc2bf80310c4a1e2c3c8893b0e96267c26c40318a56324c20c844901821b240e2826f131a1aec49d86930da21664165836102be00c2060c5bb09ce048a058c6d10daa1b5c49d897500aa04ac35186930d1215dc60d82611446098c3288495092e195437e85550231029e00080f50006022c03b80250c12000415a82b90576224467d82bd01e6036c21d8a06811717645d1828f17022f3402c8bbe80ef009c03b88db00fb008c15c8855056a0aec074889080ef009c3048003000203d42ec8ba3051e00a45e6818900b2079c5c0807711ca292c0b340778046172c4ee82bb01722072036ca4b1755016614785d9179a01f41288b6715b100ce00c80a2805b14ac03b402791de254c0114025908a02c4485401b8032206a001c02d0116006c04580330006009c016861900ba04a415b885f0362282401281dc806700b400180a6803701b44484003804e006c1ec802d0fc2000407a801911da0fc423a83ff02460f5c0198b270006138c181823109361e244b68812806700b400d83d9004e00641f888ed07fe0324412847507ae316c1b986330c321bd200dc0c1112200b45b5803311fe006c159805d11d900ce0138059005a00cc47684750186217c2b381bd184628641e9800281870e04060c02d000223dc0138619018223fc0b9848f1412112451240c1805a009c02c803311da11d4154885f016b03241e240b381b602961a8868912b6290a036c2b300b90166052802d000200cc476805900da00b447b80010516106c43c40a5805a0294053c0a711fd02a60cf8a9a814f00040168843157e231a052c0a51122184c0168b6b0116241446388430002013c10288f70a7a0b5448480a700da0b2a053c6d10daa25d4351863b06ba07d2052c0270c3200b40458475120a231c4218001009e081447b8633049e14f42a780a5121214740e281f5014e1a7c0548878814f24243f08053059a27b2052cab50af61d4a045c0dd005b00b40458099853207ac5e48099019209ac05d81b5074e02d2045c02d1792026400c88551496015e15b881a805b015c0458027005a006441c800101ea032405386f5101100b602b808b004e00b400080f50192029405380b312ba0c7429284df13de22a2059c403051e0564648831c814f0ecc2eb80b2814b100c053402d8002009c02b808b014a030400c88e70732047c0b98a53061e15ec01688ea814b175c32180c3035a0d0414780a3814623aa045c0a50002009c02b87af01ea006441c808b01ae2242045c3b30bae186407d808b12e102960008057004e0294080889101de03240738112820318642eb80f501de100c1d9897107f2022c07dc4030bae0ecc1fc8619174625744f6890f063903be060804f003223a43e5889f11ce255c0b98399165e1b5c54d840f14a60b8c2788693092612345188916814b015c01380a51122102432180ef0766316c23a834907ad03be00c8643094a0acc158881b0f8a215425083e706d60832060c01911790296321832d0c3232d43188d0f0c5e006423481110ac60eba02bc02700020294060889100ae20ec2e580231072035e0648ac2814f11d465a80038b72185430b800280af015c053814900ae039c053c0ef014d015e102818100ae032432f80d710d2042c46240d785660512060c0f5018220ec2e58023107218641028cb501ae197c68b40c18c3203d406080fb117e029c460848f01ae2f6c43440fb8182081407a80ef01ae197c0b080fb086d03063218cb5068218c4687862f08d2157c08840a5804e00040608891014a04040a4c0c902270acc40a41018202)) (q (ReplayFast.packedGroup 6 0x1e1433080030fa2036c3bc893b00b62bbc00280270fca003c00680b5001e292a013c03d04da01ec03c800f000a003430c82c9015e03543a24003800601c403d8079002e268c1ff800d019200fc01d83f50066122c01e826d18d20b2430486130fca275c5774017877e02b2001c0a5007a000c2d385c70bce1de44ba863d00f201c403d803d000601f43e885c7001e009c2f387850cc21de44ba80a7000a003400b803f0076122c249801913460ecc20083fd0f86176c0508173007a098c13085a7001e001400680ff008a012c31d8585005d000e0078005001a02a4007800d000a00f401385c70bce02f403e87d1014e10043e183b30f061cfc3bc893b002e030401e803f0f7e1f1c01d80030fba176c2d783fc8183003c01e85c7004e179c6658784817b003c0138005001a05cc00b407d807a171c0078027000a003403e801681670dd400f84f2814f00f42e3800f014a009c2f380a7001e001400680170fa201f603e803c814f003c002800d015200fc01d83f509161de44ba80a712f50296052803c816303243a2403d8f6e02c4007800d000a000401e8027016629f43a2403d807600f464d40b18f6e176405840b585761d12058c00f001a001405887450167032405640b18fc2003c05680c514fa009a057c07b001e258c1558cfd0c9e22641ad40ad801e001400680a980321e3a053c5db18a20282052c5c70071028e30f8342814303dc0108909018a200c0508a7d1045014e1da83cf00a5028600c80c911d5014e2dd83b700a60b6a04dc35b002a002c00982d705b60f5a04cc61b02a1024e3718706812300643fd40218bc20082046c4830c69022e31a86310c2e1eaa016c0ad005902263a5896f071a1792042c61b0ce101de1ff876c80db28f40d781c105b1017602282e50661016e12f868880b328443de862e80a71e6428140498ba60452001c04b008a000a023c1a309e900ce22089928063013c40a402d8c363382011c0190046206c05f87fa804700643fd802310720adc11740238252000400c88e90f96232c3fd8023094a17042f287790f0a1dec3c0893f12ea24c43a48693056e0cac42a82bb11de0b2c159815b02ba221c5e0828d10de00b409588eb0cae1c24019854f0ad6158c0188599022222f41c783a108d210841af84c709e6122c17040338c3218cc23c84690f9a044433882ab055e13942a6811d0b0e0b22018c89f0f96153c2b585630b2216640888393085a245a016c0010b821b9c1688b78804f00340028772804700042e0803900861fea000c021005a008c000847f03ba11d42408049072e217a001c27104e6074c0e889d2800300b401180210006000402388790b9a009c47f807d11ee10043b682f709022822013c02d0046000c01080330c66104c023800101ea032441282b70566217c44885630ad600c45248027053e127400481ab042a1a34164807504ae2742024c021016a008a023c02100460174023802d0046008432482b710be2cec15981dd1122158c51940478042000c01680230066104c23a800102ca1f8416586d70d260adc42f86330a9e158c2b58a490b220ed42bd81231212014c38d4033882611d42dc86f9090100c605d820304d500b6010890d1286008404440278fc2048c2da85b913d9008e06e80218006008401185d7081a2b72011c02301320082011c02d11b6008c000886f11ca036c013803101fa123c052403180060a740104027804e0d14010402d8042041c00180210bb20a4c5ec8001119a008c475802d004e0fbc07e857b02e62e8c023845911d202ac269892a805b23340118003004217641498bd9000203d455b806c8043000c00080f5006200cc02c802d12ba0c3c18c8021107a05cc4208489156100860018059006610642eb83b307f200840248bb314de12b4134862b01760c02024c001006200cc001841900b203245d4802d01ea257418c807711be0c3c1d985d70092255c44886d10c2624ec4ba84890c7a21dc24588528093237c4ab86d10daa1b5c36c893b12ea12243518693115e1f6c43b8903183604ac44a80850092024451880a91536017c2a7885d032a0842016c03300b2000c018805b005a12f202dc021006601642eb83b3000610641fc8031000203241478ba30176032c02d80a11122184c06489570da225d45bf88230eb226f40fd405b802e207c0c686f680b3000c01984190062000407a805911b6023402d85070baa14ac5eb80930136022c09889570dae1a4c36a86a30da204ac4ba893b0db223cc3e788a302e6306c44a80850092024451880a91536017c2a78857032a08e411d824304b9026e000817300060c84438886b10ca123c4ab86d10db21c5c4ba873f114a18fc50180bd062a15dc3088ac08127000407a80030066106402c8031011a016c46d88f110e6024c09c82ca8127036c46988a70fa61b44058893b00aa23ec137857309be02ba046c8db107a20ec415807d891e02ca02dc0330192000407a800300660c7c02d841900b2236c0188ba900fa0234085895711b223d445787db0162240a046c87113be21da03ec8db11e21f4c45388d311f621cc05882ca80b71064298805a80ef23f4085887280b317641478ba317722f3402c8950806701f4018800300ee1034000810d003200cc473886f0a5617344ab86d1127625d4049407d800601dc086800101ea) (ReplayFast.packedGroup 6 0x1dec3a4801f0fea02d405385a30b320e3c6348083129d007e04884ed0642007c6508048803f01f400085e30f021a4c3bc897501220efc3d287f10182025400f85a309aa16442cc857f00fa0e4c1ce86cf0c79007e0488789021e037c3f3842d00fa00042f187810d261dec3a487850d22187c1df87a50fe213d4279801f05c616445a585990afe01ec037809b073a00e4332872702ba0184230812e8153308c02e40a7817a0284507854f0ac6002c27982df0091029610a868d163209ec0ff829e814302f4319409d804e02a2041c15b0105025e4df810881270ecc04940958ff6035c3fe409381ae02ba034c0130186308a01ac013006a15b403485f4811324fc49d891903a634c2041c48b0085019606b876c80bb00042e0801910aa03143f5814f02ca253c000405589c60192024c46d146d00de03387e701b628843bc893b0f061acc3c289310e2e1ea440885c70092015413786c30a1208fc24b8495183200e448b803700ba0552033c0f5018a019c40d406b80d61fea03ac9bd0211006e00d800114421e144988c19018a1f9a039cc7302aa09c406981c70c99019629a89da80af0874042404d892612345b88555013900d60098630802b005442a805700ca005442a80350026343c0264065806a0194477806980260c6a032c015027d015e15c88ee809b044402b84710c6100d6000801510aa0134443803510de171c01182b9129e23bc15b81730c3203b200ec19f0aae016451080890ef21e143bd87670f3a038435487490b3207dc5e984f907320e541cf801d0b460bcc37080a6806b23a400a8855006a20e404486d50046255c02c4035802a23a442a8557051628843c086930b2215ec13580350156116202fc26b0172116202cca2101121e143bd87670d521d242ab819f03ee13e42cc8889003a0c9c049404d9692005600a804d11dd005602c862f0c6a185430b8111090a005202cc04d11de15ac2b181110c2e016400ac81b002a0acc443404d91c60056000807d009a23bc00a86170c62016406c82791035013615d80e8807b01f42f28000802b23bc30c88ef0c5e343c2b181108013046c67e861d001200540508a4c802b00240418855057223bc01e80a5002a04f201ec8ef055e01d4066803d043e01346188630807b00f41574009810621541588887057223bc30c8009012a0282004c08310aa0ac444382b911de18641578009007b0874525400980be020c42a82b1110e0ae44778619055e093410585e1043e291c02680090316064466e826b017e153c1bd877f0ff601a40888073012e0b2413d897100ca0ee42f587850f0224c4358869312ae089c02180b1085615ec01e40a5949a04f424281108107039444382b511de031c05f8a4b15ea06ac09d82c30516020c052814b026e08cc10782c681df22045bf40ed81ba18c2075c0d901aa002a017c017076600ba00ac1351495004e00a80130c3206f400c8b5081cf039c09040b781ce051a056c0e702ed029e0738c088147039c585409d81ce298204dc0e70c9501ee07386fa80df039c380406381ce195a01cc0e70cd100ae073806e8053039c4e940158002006400a85650052004c30c8887107201ec5cf85ea805316dc00a85650a060dc417c8013005202dc30c86350146056c2f587850cc2006445e8a6d0ff500a600c80150b6e15942818371002600ac056861903d62a7c30b88870562215411d80631659005630b86150015004e30b86150b6e0c0c04d8013005206bc05d80a68027185430b80290026005401c409b8a061594005c013002a002c01c40838c3e061a032c43d0299018e271806517da026c0318015153e2abc041813c80c70b1410b82450472018c12e409b888a049a041cbed013a083c041402f805e026a073c001070a0dfc2cb86670ecd038e05e863081c317340954025816a009206fc46f1061037605e87c48087131c02140d988d2010a06bc3ff0085035623c804281a311dc02140cd82fa010a061c47d0085030625d8042817b11d402140b58826010a012c5b90c2a185c012404f809e0cbc18385e88087010c00c80c911cd010e672804281270d7c17980930741027e019819280db02ec03640438002010c44580b501922812021c0b51202010c42c85e10c320504029846d16ad010e2f089010b82010c04f88e68077100401d4025852a009205ac01911cd02c6112859080a7004410a80650ce1000e0018052815f000c09940ad80060b5a054c00305b9029e001834a814b000c3a740a180061a2a041c0030105026e20083f28073000c03b877306960d541ab807d0072026c0544077800228842f080a100ee11240524077800600643c787850cc21de449f82db05ba0d2c16b835506ae048c525874502ca0acc15b80f9167a1ca44b88b57055201dc20987410ebe1c9455a80db001e1da2052c00300321e3c3c1873f0f0a19841ab82d9052a05cc259896709161d7c1e881fc81431dd400c878f057602c204dc4a5082e0a5404d405d8726017203ec5c1000101ee1fd80a080db01b40504035806a028203cc50713d501c62ad80a0807f33b4050403d8666028201dc9e1014100ce0f080a0805f0c64050402789ce028200bc5db0141003e2ee80a0801b148c050400589be0282001c00100f601e403880171346000c06287a6800701c403d8079002e268c01e85c70bce))) (q (q (ReplayFast.packedGroup 5 0xa200dc021104a28843c28661001e001400c881b018a01dc3f381af02e603e4067801710120a2c02a89d90bbe01e200bc021104a003c00c881b018a1f9c03b81af09c628843c086930f0a19840028b5f102a0bf44b58502801f003c15c8826801f001400c8021104a004c06e857b14421e043498cae801b0064519807d14ed001600c881b00ee001415c8011000a0ac440780191036209c006807f054a015a006c01d000a0ac44078021002e337453b8bfd0c322074013801910360084412824f006e2034007828b00660034404820500b201b44104017804e006440d8017076625c404640058042209400e8a210ef224ec00c881b000a202414b828b0fce20342e380bd0036203c15a825f00b6209c139881d019e0ecc01d807700e202040458bfd0125006e01f8076800b008400e8019103607ac00280cb04d2031405d8077053e0274037809e800b203c15a8827000a006c41040058032206c0028013014e0f54054401b901e0ad44138021104a28843c086930f0a1aa4498877912ea24ec00c881b10221ea4165815b004a006c2cc838f011e1704309863d181e122c255802b007202b406e869b183601cc0218117016a00c2012c80f00422094510877912ea1704603401b8aa215542a78021104a28843c289310596203c15a88270f021a4c3bc897510221ea42e086130c7618f4607858d004a205400d804d0d9e02b44af804e804b008441285c10c7a122c00c881b005e207450180250141007600c881b00ea025c00e880880ef031405d80cb00ee021a00ec8b50042209400c881b0f52031405d826b0fce032c03b809d15c2062c410801d05722034413800f0435025e00c8097103502f60108825002e00dc40e40b9803223ba053c04900c2140a03ec07d00fd0176053805c814b029402e406980d20172058c0e500b901d603a805c815f06fc02e40038006017201fc03f00b900b6016805c8117022c02e40ab8552017204dcba100b902564a3805c81231a3402e408d844622a2041c21900b901f62b1805c80f7158402e406f842a0172035c56900b901862b3805c80a72d8c40e4049837a017200fc1e5100e007c04880010bc2012415882b70fde1f9c5fe8d2480930794403801f00021784048805d00921fbc15987e709062ff404689890c61012602e81e5100e007c00085e101221864024805308da2ff40454049810e024200fc049003e141440340498d9a007e00f86190091007e048801f100201ac2b3806100b901ae0508090803f007c0488061877e0adc035401f803e01263f7809101922d1a00fc09100ba02842b180bd141e002c2a780e300fa00042f187810d26) (ReplayFast.packedGroup 4 0x184c47785c10f96006c41c809510de00344748bfd01de33a43bc87850ef624ec4ba893118be016c44d863d180e3064031802b0e6a1a6c24c81d50866099200dc1eb01ea221c2e085e1002a0acc0018bfd0036061c0ad894e803b0adc001401b8186034405c40178186120c5fe80350045003e0648002801b2ff4034400582ca000e0018821001a003c00287810d2608da007c02114422092006c00d104e000c41085530032206c0108825001a209c0018821000a28843bd894d00ee060c03387e709a61d2427982df0166003c3c286610ef225d440887a90c123304312844906ca019440e8037101a02544048c210146296c07c82f30dc602da006c021104a28843bc8975000a003400e400f8042209400c881b018a30043f3400d801a186400c881b0ef61d243bc893f0042000c410800509a62ff402e8ab301ae02d40294003801e000c03088270032206c035807b14760ed4024807709c60ad4407861d013601bc3fc8091055e09ec4424003801e006440d8021104a001400b80af0092031403b850309fe000c510877912ea006c00ecbb5101d006e024809b013202942de40178032206c2718076801f006c4068021104a28843c286610ef2003c0028019103620440628077002e1f9c0c181af101205cc02a80ff01f22054022804b0112)) (q (ReplayFast.packedGroup 3 0x11c63940178002004441c85c1002e000c4508041003d005e00680b1110d0026006888711de00240004007836e005407580d50c56005c270886709fe001c6844011801a221c000801111d2008c2e0801300b202c40208002802700546188000802323bc000800d110e178400a8bfd0022005c66e8b270aca044400488ef001a221c00a80010bc22ff4008801d0025005e07580d90186021410e878f0382040a009c0ab016203ac06c80830109004600a80010bc22ff4477800d110e0044055802d01d5004600e80111495003647780010bc20acc1588003001a008c00980170151003600082b10566000c15085e1002a) (q (ReplayFast.packedGroup 2 0xc30f86450029000e00186d512de00f2001c8ef001a221c00188e9002220e40098007164e33742b2800b1142007c16580090009000e00888391142007c00b80010b82227c3e58557129e179415b87790ef61e04001893b0e921a4c02f8591046e0a2c2bf886f01ce02dc34c801b00a2075200dc2711a62) (ReplayFast.packedGroup 0 0x140018001018a29f400f4005801e000e00c80010bc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2019193 : (runProg 6 (evenMask 217) (s2019193,get4 s2019193 0) p2019193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h28 h30 h31 h32 h44 h52 h56 h58 h63 h74 h89 h90 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2019193 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3954,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1014,Z2251,(R Z3101 u122 122)⟩,⟨⟨(R u71 Z332 71),Z4053,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1388 u89 89),Z2373,Z3433⟩,⟨⟨(R u74 Z573 74),Z4151,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1754,(R Z2591 u122 122),Z3670⟩,⟨(R Z808 u96 96),(R u37 (R u7 Z1971 7) 37),(R u63 Z2817 63),Z3862⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3974,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1073 u69 69),Z2267,(R u30 Z3168 30)⟩,⟨⟨(R u71 Z370 71),Z4086,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1447,(R Z2432 u127 127),Z3509⟩,⟨Z644,Z1818,Z2645,Z3724⟩,⟨Z880,Z2033,(R u57 Z2922 57),Z3885⟩⟩,⟨⟨⟨Z141,Z3994,Z141,Z141⟩,(R (R Z1151 u24 24) u31 31),(R u101 Z2317 101),(R (R u63 (R Z3236 u31 31) 63) u64 64)⟩,⟨⟨(R u74 Z479 74),Z4107,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1591,Z2473,Z3589⟩,⟨(R u7 Z714 7),Z1869,(R u37 Z2703 37),Z3763⟩,⟨(R u90 Z910 90),(R (R Z2138 u44 44) u58 58),(R u63 (R u57 Z3000 57) 63),Z3914⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4015,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1250 57),Z2350,Z3339⟩,⟨⟨Z515,Z4128,Z515,Z515⟩,Z1723,(R u121 Z2519 121),Z3633⟩,⟨(R u32 Z768 32),(R u37 Z1907 37),Z2786,Z3823⟩,⟨Z958,(R Z2194 u44 44),Z3052,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3960,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1021,Z2255,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u7 Z338 7),Z4057,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1393 u89 89),Z2380,Z3439⟩,⟨⟨(R u74 Z584 74),Z4159,(R u74 Z584 74),(R u74 Z584 74)⟩,Z1761,Z2613,Z3696⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1997 71) 101),(R (R Z2856 u120 120) u127 127),Z3868⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3980,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1106,Z2271,Z3187⟩,⟨⟨(R Z410 u10 10),Z4090,(R Z410 u10 10),(R Z410 u10 10)⟩,(R (R Z1494 u89 89) u94 94),Z2439,Z3515⟩,⟨Z652,(R (R Z1839 u44 44) u52 52),Z2677,Z3743⟩,⟨Z894,Z2064,(R u57 Z2926 57),Z3897⟩⟩,⟨⟨⟨Z158,Z4001,Z158,Z158⟩,(R u71 Z1165 71),Z2329,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4112,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R (R Z1604 u96 96) u127 127),Z2484,Z3601⟩,⟨(R Z728 u31 31),(R u101 Z1889 101),(R u101 Z2736 101),Z3776⟩,⟨Z921,(R (R (R Z2143 u10 10) u44 44) u58 58),(R u63 (R u57 Z3010 57) 63),Z3920⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4038,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u90 (R u74 Z1328 74) 90),Z2358,Z3384⟩,⟨⟨Z525,Z4134,Z525,Z525⟩,Z1727,(R u121 Z2532 121),Z3645⟩,⟨(R u32 Z772 32),(R u37 Z1913 37),Z2798,Z3829⟩,⟨Z968,Z2205,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3966,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1051,Z2259,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z360 u24 24),Z4062,(R Z360 u24 24),(R Z360 u24 24)⟩,Z1428,Z2389,Z3458⟩,⟨Z618,Z1773,(R Z2619 u52 52),Z3712⟩,⟨(R u65 Z856 65),Z2022,(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3986,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1121,(R u37 Z2285 37),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u65 Z424 65),Z4094,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u32 (R u30 Z1502 30) 32),(R Z2457 u44 44),Z3534⟩,⟨(R u74 Z679 74),(R (R Z1844 u44 44) u52 52),Z2687,Z3754⟩,⟨(R u90 Z901 90),(R u57 Z2076 57),(R u121 Z2935 121),Z3901⟩⟩,⟨⟨⟨Z179,Z4006,Z179,Z179⟩,(R u71 Z1172 71),Z2340,Z3322⟩,⟨⟨Z494,Z4117,Z494,Z494⟩,(R u37 (R u1 Z1672 1) 37),Z2488,Z3614⟩,⟨(R u71 Z746 71),(R u101 Z1895 101),(R u56 Z2754 56),Z3783⟩,⟨Z932,(R u74 Z2156 74),(R u57 Z3014 57),Z3924⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4042,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1363 u28 28) u31 31),Z2365,Z3390⟩,⟨⟨Z540,Z4140,Z540,Z540⟩,Z1732,Z2560,Z3654⟩,⟨Z776,(R u101 Z1936 101),(R Z2803 u120 120),Z3833⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z2214,Z3085,Z3946⟩⟩⟩,⟨⟨⟨⟨Z35,Z3970,Z35,Z35⟩,Z1058,Z2263,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z366 71),Z4082,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u90 Z1435 90),Z2404,Z3501⟩,⟨Z631,Z1799,Z2641,Z3718⟩,⟨Z868,(R u56 Z2028 56),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3990,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1127 u94 94),(R u101 Z2304 101),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4100,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u32 (R u30 Z1515 30) 32),Z2464,Z3575⟩,⟨(R u74 Z691 74),Z1865,(R Z2695 u120 120),Z3759⟩,⟨Z906,(R u121 Z2102 121),(R u121 Z2940 121),Z3907⟩⟩,⟨⟨⟨Z187,Z4010,Z187,Z187⟩,Z1220,Z2345,Z3331⟩,⟨⟨Z500,Z4122,Z500,Z500⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2499 57),Z3618⟩,⟨Z754,(R u101 Z1901 101),(R u56 Z2767 56),Z3789⟩,⟨Z945,Z2170,(R u121 Z3029 121),Z3928⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4047,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1367 u31 31),Z2369,Z3424⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4145,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,Z1750,(R (R Z2567 u52 52) u58 58),Z3661⟩,⟨Z788,(R u101 Z1940 101),(R u56 Z2810 56),Z3858⟩,⟨Z998,Z2220,Z3097,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3955,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1017,Z2252,(R Z3102 u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4054,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1389 u89 89),Z2374,Z3434⟩,⟨⟨(R u74 Z574 74),Z4153,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1755,(R Z2592 u122 122),Z3689⟩,⟨Z811,(R u37 (R u7 Z1973 7) 37),(R u63 Z2821 63),Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3975,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,Z2268,(R u30 Z3178 30)⟩,⟨⟨Z387,Z4087,Z387,Z387⟩,(R Z1473 u31 31),(R Z2434 u127 127),Z3510⟩,⟨(R Z647 u69 69),Z1819,Z2646,Z3733⟩,⟨Z883,Z2048,(R u57 Z2923 57),Z3886⟩⟩,⟨⟨⟨Z155,Z3996,Z155,Z155⟩,(R u71 Z1158 71),(R u101 Z2320 101),Z3302⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4108,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R (R Z1601 u96 96) u127 127),Z2480,Z3591⟩,⟨(R u7 Z716 7),Z1870,(R u37 Z2710 37),Z3764⟩,⟨Z913,(R (R (R Z2140 u10 10) u44 44) u58 58),(R u57 Z3001 57),Z3916⟩⟩,⟨⟨⟨Z287,Z4034,Z287,Z287⟩,(R u57 Z1251 57),Z2351,Z3341⟩,⟨⟨Z519,Z4129,Z519,Z519⟩,Z1724,(R u121 Z2523 121),Z3635⟩,⟨Z769,(R u37 Z1908 37),Z2788,Z3826⟩,⟨Z961,(R Z2195 u44 44),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3961,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1023,Z2256,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z339 7),Z4058,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u90 Z1422 90),Z2382,Z3443⟩,⟨⟨(R u74 Z588 74),Z4160,(R u74 Z588 74),(R u74 Z588 74)⟩,Z1762,(R Z2615 u52 52),Z3707⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1999 71) 101),(R (R Z2857 u120 120) u127 127),Z3873⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3982,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1109,Z2273,Z3198⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4091,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R (R Z1495 u89 89) u94 94),Z2444,Z3519⟩,⟨(R u30 Z655 30),(R Z1841 u52 52),Z2681,Z3746⟩,⟨(R u90 Z895 90),(R u57 Z2067 57),(R u57 Z2927 57),Z3898⟩⟩,⟨⟨⟨Z159,Z4003,Z159,Z159⟩,(R u71 Z1167 71),Z2330,Z3318⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4114,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R (R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32) u64 64),Z2485,Z3602⟩,⟨(R u71 Z739 71),(R u101 Z1890 101),(R u101 Z2742 101),Z3778⟩,⟨Z922,Z2145,(R u63 (R u57 Z3011 57) 63),Z3921⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4039,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2359,Z3385⟩,⟨⟨Z529,Z4135,Z529,Z529⟩,Z1728,Z2537,Z3651⟩,⟨Z773,(R u101 Z1932 101),Z2799,Z3830⟩,⟨Z970,Z2207,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3967,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1053,Z2260,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u71 Z361 71),Z4063,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1429,(R u63 Z2392 63),Z3460⟩,⟨(R Z620 u5 5),Z1787,Z2624,Z3713⟩,⟨(R Z859 u89 89),(R u56 Z2023 56),(R u56 (R (R Z2882 u24 24) u52 52) 56),Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3987,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1123 u94 94),(R u37 Z2287 37),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u65 Z431 65),Z4097,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u32 (R u30 Z1503 30) 32),(R (R Z2458 u44 44) u64 64),Z3540⟩,⟨(R u74 Z683 74),Z1852,Z2688,Z3756⟩,⟨Z903,(R u121 Z2093 121),(R u121 Z2936 121),Z3902⟩⟩,⟨⟨⟨Z180,Z4007,Z180,Z180⟩,(R u71 Z1174 71),Z2341,Z3324⟩,⟨⟨Z496,Z4118,Z496,Z496⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3615⟩,⟨(R u71 Z748 71),(R u101 Z1896 101),(R u56 Z2764 56),Z3784⟩,⟨Z935,(R u74 Z2158 74),(R u57 Z3015 57),Z3925⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4043,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1364 u28 28) u31 31),Z2366,Z3397⟩,⟨⟨Z541,Z4141,Z541,Z541⟩,Z1734,(R (R Z2562 u52 52) u58 58),Z3656⟩,⟨(R u32 Z777 32),(R u101 Z1937 101),Z2806,Z3835⟩,⟨(R (R Z993 u24 24) u52 52),Z2217,Z3086,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3971,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1060,Z2264,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z367 71),Z4083,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1436 90),Z2409,Z3505⟩,⟨Z635,Z1813,Z2642,Z3719⟩,⟨Z871,Z2029,(R u57 Z2919 57),Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3991,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1128 u94 94),(R u101 Z2311 101),(R (R u63 (R Z3233 u31 31) 63) u64 64)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4104,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R u32 (R u30 Z1516 30) 32),Z2467,Z3577⟩,⟨(R u74 Z696 74),Z1866,(R Z2696 u120 120),Z3760⟩,⟨(R u90 Z907 90),(R u121 Z2106 121),(R u121 Z2942 121),Z3908⟩⟩,⟨⟨⟨Z188,Z4011,Z188,Z188⟩,(R (R Z1232 u96 96) u120 120),Z2346,Z3333⟩,⟨⟨Z503,Z4123,Z503,Z503⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2503 57),Z3619⟩,⟨Z758,(R u101 (R Z1904 u69 69) 101),(R u56 Z2768 56),Z3791⟩,⟨Z947,Z2188,(R u121 Z3039 121),Z3929⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4048,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1374,Z2370,Z3425⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4147,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z1751,Z2580,Z3663⟩,⟨Z797,(R u101 Z1941 101),(R u63 (R u56 Z2811 56) 63),Z3859⟩,⟨Z1000,Z2221,Z3098,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3957,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1018,Z2253,(R Z3104 u122 122)⟩,⟨⟨Z334,Z4055,Z334,Z334⟩,(R Z1390 u89 89),Z2375,Z3436⟩,⟨⟨(R u74 Z576 74),Z4155,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1758,(R Z2593 u122 122),Z3690⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1974 7) 37),(R u63 Z2824 63),Z3864⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3977,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u30 Z1094 30),Z2269,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4088,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1487,Z2435,Z3512⟩,⟨(R Z650 u69 69),Z1825,Z2675,Z3739⟩,⟨Z891,Z2055,(R u57 Z2924 57),Z3895⟩⟩,⟨⟨⟨Z156,Z3997,Z156,Z156⟩,(R u71 Z1161 71),(R u101 Z2322 101),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4109,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R (R Z1602 u96 96) u127 127),Z2482,Z3596⟩,⟨(R u7 Z720 7),(R u37 Z1882 37),(R u101 Z2729 101),Z3767⟩,⟨Z917,(R (R (R Z2141 u10 10) u44 44) u58 58),(R u57 Z3002 57),Z3918⟩⟩,⟨⟨⟨Z293,Z4036,Z293,Z293⟩,(R u57 Z1253 57),Z2353,Z3380⟩,⟨⟨Z522,Z4132,Z522,Z522⟩,Z1725,(R u121 Z2525 121),Z3642⟩,⟨(R u32 Z770 32),(R u37 Z1910 37),Z2796,Z3827⟩,⟨Z964,Z2198,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3963,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1046 u5 5),Z2257,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z341 7),Z4059,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u90 Z1423 90),(R u63 Z2385 63),Z3445⟩,⟨⟨Z597,Z4165,Z597,Z597⟩,Z1763,(R Z2616 u52 52),Z3708⟩,⟨(R u65 Z847 65),(R u101 (R u71 Z2000 71) 101),(R u56 Z2862 56),Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1112,Z2276,(R Z3205 u122 122)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4092,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R (R Z1496 u89 89) u94 94),Z2450,Z3524⟩,⟨(R u30 Z668 30),(R (R Z1842 u44 44) u52 52),Z2682,Z3752⟩,⟨Z897,(R u57 Z2070 57),(R u57 Z2928 57),Z3899⟩⟩,⟨⟨⟨Z160,Z4004,Z160,Z160⟩,(R u71 Z1169 71),Z2335,Z3319⟩,⟨⟨(R u74 Z488 74),Z4115,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1659,Z2486,Z3604⟩,⟨(R u71 Z742 71),(R u101 Z1891 101),Z2748,Z3780⟩,⟨Z924,(R u74 Z2150 74),(R u63 (R u57 Z3012 57) 63),Z3922⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4040,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1341,Z2361,Z3386⟩,⟨⟨Z535,Z4137,Z535,Z535⟩,Z1729,Z2541,Z3652⟩,⟨(R u32 Z774 32),(R u101 Z1933 101),(R Z2800 u120 120),Z3831⟩,⟨Z973,Z2209,Z3083,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3968,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1054,Z2261,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z362 71),Z4079,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1430,(R u63 Z2394 63),Z3469⟩,⟨(R Z621 u5 5),Z1788,Z2630,Z3715⟩,⟨Z864,(R u56 Z2025 56),(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3988,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1124 u94 94),(R u37 Z2291 37),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u74 Z467 74),Z4098,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u32 (R u30 Z1504 30) 32),(R (R Z2460 u44 44) u64 64),Z3572⟩,⟨(R u74 Z685 74),Z1854,Z2689,Z3757⟩,⟨(R u90 Z904 90),(R u121 Z2096 121),(R u121 Z2937 121),Z3905⟩⟩,⟨⟨⟨Z181,Z4008,Z181,Z181⟩,(R u71 Z1175 71),Z2342,Z3327⟩,⟨⟨Z497,Z4119,Z497,Z497⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2493 57),Z3616⟩,⟨(R u71 Z749 71),(R u101 Z1898 101),(R u56 Z2765 56),Z3786⟩,⟨Z940,(R u74 Z2161 74),(R u121 Z3027 121),Z3926⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4044,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1365 u28 28),Z2367,Z3408⟩,⟨⟨Z546,Z4142,Z546,Z546⟩,Z1735,(R (R Z2563 u52 52) u58 58),Z3658⟩,⟨(R u32 Z778 32),(R u101 Z1938 101),(R u56 Z2807 56),Z3837⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),Z2218,Z3095,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3972,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1067,Z2265,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z368 71),Z4084,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1440,Z2412,Z3506⟩,⟨Z637,Z1814,Z2643,Z3721⟩,⟨Z876,(R u56 Z2030 56),(R u57 Z2920 57),Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3992,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1129,(R u101 Z2313 101),(R (R u63 (R Z3234 u31 31) 63) u64 64)⟩,⟨⟨(R u74 Z477 74),Z4105,(R u74 Z477 74),(R u74 Z477 74)⟩,(R u30 (R Z1525 u26 26) 30),Z2469,Z3578⟩,⟨(R Z702 u94 94),Z1867,(R Z2699 u120 120),Z3761⟩,⟨(R u90 Z908 90),Z2112,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z3912⟩⟩,⟨⟨⟨Z189,Z4012,Z189,Z189⟩,(R (R Z1233 u96 96) u120 120),Z2347,Z3335⟩,⟨⟨Z509,Z4126,Z509,Z509⟩,(R u101 (R u65 Z1704 65) 101),Z2511,Z3620⟩,⟨(R u32 Z761 32),Z1905,Z2778,Z3792⟩,⟨Z948,(R Z2191 u44 44),(R u121 Z3040 121),Z3930⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4051,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1375,Z2371,Z3427⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4148,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1752,(R Z2588 u122 122),Z3665⟩,⟨Z799,Z1958,(R u56 Z2813 56),Z3860⟩,⟨Z1001,Z2222,(R Z3099 u122 122),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3958,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1020,Z2254,Z3105⟩,⟨⟨(R u7 Z335 7),Z4056,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1391 u89 89),Z2377,Z3437⟩,⟨⟨Z581,Z4156,Z581,Z581⟩,Z1760,Z2594,Z3691⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z1988 71) 101),Z2845,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3978,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1099 u24 24),Z2270,Z3186⟩,⟨⟨(R u1 Z405 1),Z4089,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1493,Z2437,Z3514⟩,⟨(R Z651 u69 69),Z1831,Z2676,Z3742⟩,⟨(R u90 Z892 90),(R Z2061 u120 120),(R u57 Z2925 57),Z3896⟩⟩,⟨⟨⟨Z157,Z4000,Z157,Z157⟩,(R u71 Z1163 71),Z2325,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4111,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R (R Z1603 u96 96) u127 127),Z2483,Z3599⟩,⟨(R u7 Z723 7),(R u37 (R Z1888 u5 5) 37),(R u101 Z2732 101),Z3775⟩,⟨Z919,(R (R Z2142 u10 10) u58 58),(R u57 Z3003 57),Z3919⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4037,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z1254 57),Z2356,Z3382⟩,⟨⟨Z523,Z4133,Z523,Z523⟩,Z1726,(R u121 Z2529 121),Z3644⟩,⟨Z771,(R u37 Z1911 37),Z2797,Z3828⟩,⟨Z966,Z2203,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3964,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1050,Z2258,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u7 Z343 7),Z4060,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u90 Z1424 90),(R u63 Z2388 63),Z3452⟩,⟨Z599,Z1765,(R Z2618 u52 52),Z3710⟩,⟨(R u65 Z849 65),Z2011,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3875⟩⟩,⟨⟨⟨Z88,Z3985,Z88,Z88⟩,Z1115,(R u37 Z2278 37),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4093,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R (R Z1498 u89 89) u94 94),(R (R Z2456 u44 44) u64 64),Z3528⟩,⟨(R Z674 u10 10),(R (R Z1843 u44 44) u52 52),Z2683,Z3753⟩,⟨(R u90 Z899 90),(R u57 Z2074 57),(R (R u57 Z2929 57) u58 58),Z3900⟩⟩,⟨⟨⟨Z161,Z4005,Z161,Z161⟩,(R u71 Z1171 71),Z2336,Z3321⟩,⟨⟨Z493,Z4116,Z493,Z493⟩,(R u37 (R u1 Z1666 1) 37),Z2487,Z3613⟩,⟨(R u71 Z745 71),(R u101 Z1892 101),Z2753,Z3782⟩,⟨Z926,(R u74 Z2152 74),(R u57 Z3013 57),Z3923⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4041,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1362 u28 28) u31 31),Z2362,Z3388⟩,⟨⟨Z538,Z4138,Z538,Z538⟩,Z1730,Z2551,Z3653⟩,⟨(R u32 Z775 32),(R u101 Z1934 101),(R Z2802 u120 120),Z3832⟩,⟨(R (R Z991 u24 24) u28 28),Z2211,Z3084,Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3969,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1056,Z2262,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z364 71),Z4080,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u90 Z1434 90),(R u63 Z2401 63),Z3500⟩,⟨Z628,Z1791,Z2636,Z3716⟩,⟨Z865,(R u56 Z2027 56),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3989,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1126 u94 94),Z2299,(R u63 Z3225 63)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4099,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R u32 (R u30 Z1514 30) 32),(R (R Z2461 u44 44) u64 64),Z3574⟩,⟨(R u74 Z689 74),Z1861,Z2693,Z3758⟩,⟨(R u90 Z905 90),(R u121 Z2100 121),(R u121 Z2939 121),Z3906⟩⟩,⟨⟨⟨Z184,Z4009,Z184,Z184⟩,Z1209,Z2344,Z3328⟩,⟨⟨Z499,Z4121,Z499,Z499⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2497 57),Z3617⟩,⟨(R u71 Z751 71),(R u101 Z1899 101),(R u56 Z2766 56),Z3787⟩,⟨Z943,(R Z2164 u122 122),(R u121 Z3028 121),Z3927⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4045,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1366 u28 28) u31 31),Z2368,Z3410⟩,⟨⟨Z551,Z4144,Z551,Z551⟩,Z1749,(R (R Z2565 u52 52) u58 58),Z3660⟩,⟨Z780,(R u101 Z1939 101),(R u63 (R u56 Z2808 56) 63),Z3854⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),Z2219,Z3096,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3973,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1072 u69 69),Z2266,Z3158⟩,⟨⟨(R u71 Z369 71),Z4085,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1445 u96 96),Z2415,Z3508⟩,⟨Z641,Z1817,Z2644,Z3722⟩,⟨Z877,(R u56 Z2031 56),(R u57 Z2921 57),Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3993,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1148 7),(R u101 Z2316 101),(R (R u63 (R Z3235 u31 31) 63) u64 64)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4106,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1590,Z2471,Z3579⟩,⟨(R u7 Z710 7),Z1868,Z2700,Z3762⟩,⟨Z909,Z2117,Z2999,Z3913⟩⟩,⟨⟨⟨Z247,Z4014,Z247,Z247⟩,(R u57 Z1248 57),Z2348,Z3337⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,Z1712,(R u121 Z2516 121),Z3632⟩,⟨(R u32 Z764 32),(R u37 Z1906 37),Z2784,Z3811⟩,⟨Z952,(R Z2193 u44 44),(R u121 Z3041 121),Z3933⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4052,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1384,Z2372,Z3432⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4150,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,Z1753,(R Z2589 u122 122),Z3666⟩,⟨(R Z805 u96 96),(R u37 (R u7 Z1962 7) 37),(R u63 (R u56 Z2815 56) 63),Z3861⟩,⟨Z1005,Z2250,(R Z3100 u122 122),Z3953⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2019193 ok2019193)
