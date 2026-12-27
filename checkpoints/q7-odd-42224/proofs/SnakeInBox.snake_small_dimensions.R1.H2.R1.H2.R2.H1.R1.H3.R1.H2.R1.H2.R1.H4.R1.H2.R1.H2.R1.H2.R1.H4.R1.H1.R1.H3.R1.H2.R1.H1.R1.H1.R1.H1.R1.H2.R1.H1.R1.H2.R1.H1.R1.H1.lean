import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2207824 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 139652943790294) (lf 17314234372) (lf 17314234372)) (node (lf 87046200935750735069642768) (lf 8255135803) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 139101174472891) (lf 3195211) (lf 139101174472891) (lf 139101174472891)) (node (lf 6107603027) (lf 138554572243056) (lf 6107603027) (lf 6107603027))) (node (node (lf 11879587985) (lf 196820501119046) (lf 11879587985) (lf 11879587985)) (node (lf 1384489) (lf 1720444884563640414) (lf 1384489) (lf 1384489)) (node (lf 175926222913568) (lf 3408225) (lf 175926222913568) (lf 175926222913568)) (lf 123709622509781)) (node (node (lf 99516339658901) (lf 16913375436) (lf 99516339658901) (lf 99516339658901)) (node (lf 7583703081) (lf 3162383) (lf 7583703081) (lf 7583703081)) (node (lf 15637979273) (lf 3391859) (lf 15637979273) (lf 15637979273)) (lf 68725987057749)) (node (node (lf 12483526811) (lf 974931) (lf 12483526811) (lf 12483526811)) (node (lf 3557187603) (lf 3375413) (lf 3557187603) (lf 3557187603)) (node (lf 15906513101) (lf 3539327) (lf 15906513101) (lf 15906513101)) (lf 139103322218653))) (node (node (node (lf 92919001391241) (lf 1585320401323032608) (lf 92919001391241) (lf 92919001391241)) (node (lf 106113677861009) (lf 208915598884956) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557138589) (lf 3178833) (lf 106115557138589) (lf 106115557138589)) (lf 1531274456545771588)) (node (node (lf 1220629) (lf 8389501035) (lf 1220629) (lf 1220629)) (node (lf 127555161366664) (lf 3195139) (lf 127555161366664) (lf 127555161366664)) (node (lf 175926222913568) (lf 3375461) (lf 175926222913568) (lf 175926222913568)) (lf 15101272277)) (node (node (lf 116558702772373) (lf 8523735147) (lf 116558702772373) (lf 116558702772373)) (node (lf 62126769446953) (lf 3326223) (lf 62126769446953) (lf 62126769446953)) (node (lf 1044953874766020744) (lf 3219847) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 68725718556701)) (node (node (lf 103914654638229) (lf 679987) (lf 103914654638229) (lf 103914654638229)) (node (lf 169328347856916) (lf 3506485) (lf 169328347856916) (lf 169328347856916)) (node (lf 15906611405) (lf 102266661453876) (lf 15906611405) (lf 15906611405)) (lf 9298154428528259072156))) (node (node (node (lf 1946296333) (lf 1013431976714764448) (lf 1946296333) (lf 1946296333)) (node (lf 864779649611399312) (lf 16980476124) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1135012671898730652) (lf 3473749) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 120960776315076)) (node (node (lf 46731190542357) (lf 925805) (lf 46731190542357) (lf 46731190542357)) (node (lf 1351139265060618276) (lf 3326211) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 5704884293) (lf 3506533) (lf 5704884293) (lf 5704884293)) (lf 6376104027)) (node (node (lf 153933775577108) (lf 16108085422) (lf 153933775577108) (lf 153933775577108)) (node (lf 132504104607919) (lf 3522841) (lf 132504104607919) (lf 132504104607919)) (node (lf 1786060) (lf 3441021) (lf 1786060) (lf 1786060)) (lf 123709890977949)) (node (node (lf 35736342749213) (lf 974935) (lf 35736342749213) (lf 35736342749213)) (node (lf 12617949332) (lf 3375425) (lf 12617949332) (lf 12617949332)) (node (lf 1513271052884082704) (lf 1523770) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 69825498701855))) (node (node (node (lf 1425552) (lf 23891640388) (lf 1425552) (lf 1425552)) (node (lf 2751766533) (lf 2089087) (lf 2751766533) (lf 2751766533)) (node (lf 1532079) (lf 3424599) (lf 1532079) (lf 1532079)) (lf 990910679573102740)) (node (node (lf 29139004465157) (lf 893005) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362477615) (lf 3482023) (lf 4362477615) (lf 4362477615)) (node (lf 14228750533) (lf 3408241) (lf 14228750533) (lf 14228750533)) (lf 1810525)) (node (node (lf 1269787) (lf 132507192107217) (lf 1269787) (lf 1269787)) (node (lf 132504104607889) (lf 3408169) (lf 132504104607889) (lf 132504104607889)) (node (lf 7315497029) (lf 3383707) (lf 7315497029) (lf 7315497029)) (lf 139103322218709)) (node (node (lf 35736342732817) (lf 8523833451) (lf 35736342732817) (lf 35736342732817)) (node (lf 1414197357163462698) (lf 3522881) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 15101206673) (lf 131955757547606) (lf 15101206673) (lf 15101206673)) (lf 123710025195735)))) (node (node (node (node (lf 1409359877) (lf 1843297) (lf 1409359877) (lf 1409359877)) (node (lf 123705863938201) (lf 2072701) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399665309) (lf 3244363) (lf 103916399665309) (lf 103916399665309)) (node (lf 5704933395) (lf 2064508) (lf 5704933395) (lf 5704933395))) (node (node (lf 14027071633) (lf 16175145129) (lf 14027071633) (lf 14027071633)) (node (lf 1333091880732491784) (lf 17114710238) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 21475369008) (lf 3490145) (lf 21475369008) (lf 21475369008)) (lf 14564384981)) (node (node (lf 117108525703317) (lf 69826572574827) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362477585) (lf 3211535) (lf 4362477585) (lf 4362477585)) (node (lf 1044953874766020804) (lf 3252619) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 53332555767837)) (node (node (lf 1286173) (lf 974899) (lf 1286173) (lf 1286173)) (node (lf 3959840787) (lf 3391797) (lf 3959840787) (lf 3959840787)) (node (lf 14832738501) (lf 1245208) (lf 14832738501) (lf 14832738501)) (lf 139103053717709))) (node (node (node (lf 10268844169) (lf 123710025212121) (lf 10268844169) (lf 10268844169)) (node (lf 123705863905425) (lf 1711436586065690716) (lf 123705863905425) (lf 123705863905425)) (node (lf 139101174472885) (lf 3211601) (lf 139101174472885) (lf 139101174472885)) (lf 1531274456545771540)) (node (node (lf 46730922074131) (lf 893035) (lf 46730922074131) (lf 46730922074131)) (node (lf 127555161366664) (lf 3227907) (lf 127555161366664) (lf 127555161366664)) (node (lf 175926222913568) (lf 3391845) (lf 175926222913568) (lf 175926222913568)) (lf 123709622493337)) (node (node (lf 1761433) (lf 69826438324271) (lf 1761433) (lf 1761433)) (node (lf 62126769446929) (lf 3178773) (lf 62126769446929) (lf 62126769446929)) (node (lf 1044953874766004360) (lf 3375485) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 105181121531399715726917660)) (node (node (lf 8117414157133615939732) (lf 1666398940255895602) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1387137825643986964) (lf 3522869) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1712209) (lf 1474612) (lf 1712209) (lf 1712209)) (lf 1826911))) (node (node (node (lf 9887797112474236461060) (lf 1013431976714698912) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3557105701) (lf 16980476092) (lf 3557105701) (lf 3557105701)) (node (lf 1581231) (lf 3490133) (lf 1581231) (lf 1581231)) (lf 990910679573102740)) (node (node (lf 29138736029701) (lf 8389533805) (lf 29138736029701) (lf 29138736029701)) (node (lf 1351139265060569100) (lf 3350935) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 5704818693) (lf 3539301) (lf 5704818693) (lf 5704818693)) (lf 6241869851)) (node (node (lf 1261025489527668744) (lf 1974385) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106114751733905) (lf 3195163) (lf 106114751733905) (lf 106114751733905)) (node (lf 5436448837) (lf 3473789) (lf 5436448837) (lf 5436448837)) (lf 139103053766869)) (node (node (lf 35736342749209) (lf 8523849851) (lf 35736342749209) (lf 35736342749209)) (node (lf 1540277) (lf 3408193) (lf 1540277) (lf 1540277)) (node (lf 132506252353741) (lf 131954281152576) (lf 132506252353741) (lf 132506252353741)) (lf 69825364451415))) (node (node (node (lf 1187857) (lf 23891640356) (lf 1187857) (lf 1187857)) (node (lf 3557072901) (lf 1720444884832141422) (lf 3557072901) (lf 3557072901)) (node (lf 2089147) (lf 3277149) (lf 2089147) (lf 2089147)) (lf 1761367)) (node (node (lf 46732801187861) (lf 8389501005) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622121) (lf 3514795) (lf 35737416622121) (lf 35737416622121)) (node (lf 1630279) (lf 3482023) (lf 1630279) (lf 1630279)) (lf 53332555817045)) (node (node (lf 32437673631771) (lf 1085498367650955440) (lf 32437673631771) (lf 32437673631771)) (node (lf 1080969475564880040) (lf 3457321) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 5167947789) (lf 3408255) (lf 5167947789) (lf 5167947789)) (lf 123709890928797)) (node (node (lf 53330676293661) (lf 8523833435) (lf 53330676293661) (lf 53330676293661)) (node (lf 1414197357163462682) (lf 3547567) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 16174948497) (lf 1753174) (lf 16174948497) (lf 16174948497)) (lf 140202833862875)))) (node (node (node (node (lf 4630683653) (lf 1585320401457348640) (lf 4630683653) (lf 4630683653)) (node (lf 106113677893777) (lf 1711436586065690716) (lf 106113677893777) (lf 106113677893777)) (node (lf 139100906021045) (lf 3260747) (lf 139100906021045) (lf 139100906021045)) (node (lf 5839151123) (lf 2080894) (lf 5839151123) (lf 5839151123))) (node (node (lf 14027202705) (lf 16108036264) (lf 14027202705) (lf 14027202705)) (node (lf 11812544648) (lf 3162371) (lf 11812544648) (lf 11812544648)) (node (lf 21475368992) (lf 3514795) (lf 21475368992) (lf 21475368992)) (lf 15101272279)) (node (node (lf 117110136316053) (lf 8523751535) (lf 117110136316053) (lf 117110136316053)) (node (lf 7583834161) (lf 3244303) (lf 7583834161) (lf 7583834161)) (node (lf 972891882010476680) (lf 3449251) (lf 972891882010476680) (lf 972891882010476680)) (lf 68725987057693)) (node (node (lf 51129237069845) (lf 1007699) (lf 51129237069845) (lf 51129237069845)) (node (lf 1482805) (lf 3424565) (lf 1482805) (lf 1482805)) (node (lf 15906480325) (lf 1277980) (lf 15906480325) (lf 15906480325)) (lf 139103053717661))) (node (node (node (lf 11342585993) (lf 123709890961617) (lf 11342585993) (lf 11342585993)) (node (lf 123708011454617) (lf 208915598770268) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472861) (lf 3391829) (lf 139101174472861) (lf 139101174472861)) (lf 1531270608053633044)) (node (node (lf 46731190509587) (lf 8389501035) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959808043) (lf 3252619) (lf 3959808043) (lf 3959808043)) (node (lf 106115489988768) (lf 3424613) (lf 106115489988768) (lf 106115489988768)) (lf 14564368537)) (node (node (lf 1753240) (lf 8523735087) (lf 1753240) (lf 1753240)) (node (lf 106114751783081) (lf 3424537) (lf 106114751783081) (lf 106114751783081)) (node (lf 181426532859980) (lf 3391869) (lf 181426532859980) (lf 181426532859980)) (lf 123709890978005)) (node (node (lf 6375612447) (lf 1040503) (lf 6375612447) (lf 6375612447)) (node (lf 1387137825643986964) (lf 3359035) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 62128917192781) (lf 123157785346106) (lf 62128917192781) (lf 62128917192781)) (lf 69825498701915))) (node (node (node (lf 148437157003280) (lf 1013431976446263456) (lf 148437157003280) (lf 148437157003280)) (node (lf 335909) (lf 16980345020) (lf 335909) (lf 335909)) (node (lf 2089153) (lf 3539285) (lf 2089153) (lf 2089153)) (lf 120960776315028)) (node (node (lf 46730922074117) (lf 8389501005) (lf 46730922074117) (lf 46730922074117)) (node (lf 3288719403) (lf 3416479) (lf 3288719403) (lf 3288719403)) (node (lf 1459212463857246212) (lf 3539303) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 14967087323)) (node (node (lf 14563877013) (lf 1657386792662171696) (lf 14563877013) (lf 14563877013)) (node (lf 132504104607913) (lf 3391773) (lf 132504104607913) (lf 132504104607913)) (node (lf 6241787981) (lf 3539325) (lf 6241787981) (lf 6241787981)) (lf 139103053766813)) (node (node (lf 53330676293663) (lf 8389615723) (lf 53330676293663) (lf 53330676293663)) (node (lf 12617949332) (lf 3440961) (lf 12617949332) (lf 12617949332)) (node (lf 123709085556881) (lf 1572928) (lf 123709085556881) (lf 123709085556881)) (lf 69825364418591))) (node (node (node (lf 5435957257) (lf 23891312676) (lf 5435957257) (lf 5435957257)) (node (lf 434213) (lf 1720444884832141406) (lf 434213) (lf 434213)) (node (lf 2089135) (lf 3277151) (lf 2089135) (lf 2089135)) (lf 1540295950055694418)) (node (node (lf 46732801122309) (lf 139104396091597) (lf 46732801122309) (lf 46732801122309)) (node (lf 62126769446959) (lf 3547567) (lf 62126769446959) (lf 62126769446959)) (node (lf 1753287) (lf 3539313) (lf 1753287) (lf 1753287)) (lf 68725718605909)) (node (node (lf 10404368998033204142098) (lf 1085497268139327664) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1080969475564830864) (lf 3522857) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 6241755149) (lf 3441023) (lf 6241755149) (lf 6241755149)) (lf 139103322218701)) (node (node (lf 35736342700049) (lf 8523833403) (lf 35736342700049) (lf 35736342700049)) (node (lf 1414197357163397146) (lf 3178821) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 132506252353681) (lf 1835104) (lf 132506252353681) (lf 132506252353681)) (lf 140202833862871)))) (node (node (node (node (lf 1122313) (lf 1585320401457250336) (lf 1122313) (lf 1122313)) (node (lf 123705863938193) (lf 208915598884972) (lf 123705863938193) (lf 123705863938193)) (node (lf 139100906021021) (lf 3342667) (lf 139100906021021) (lf 139100906021021)) (lf 1744981)) (node (node (lf 7674638256168252833928) (lf 1941613) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 15570698409) (lf 3187075) (lf 15570698409) (lf 15570698409)) (node (lf 175926222913568) (lf 3539297) (lf 175926222913568) (lf 175926222913568)) (lf 14564384921)) (node (node (lf 117110136348821) (lf 69826572574767) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416572945) (lf 3260687) (lf 35737416572945) (lf 35737416572945)) (node (lf 1044953874094915720) (lf 3187075) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 68725718556749)) (node (node (lf 10478164982626875768844) (lf 1007667) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 169328347856932) (lf 3473717) (lf 169328347856932) (lf 169328347856932)) (node (lf 13758931085) (lf 1376296) (lf 13758931085) (lf 13758931085)) (lf 139103053652125))) (node (node (node (lf 11342651529) (lf 1013431976714764496) (lf 11342651529) (lf 11342651529)) (node (lf 123708011454609) (lf 139104127525053) (lf 123708011454609) (lf 123708011454609)) (node (lf 139100905971869) (lf 3424597) (lf 139100905971869) (lf 139100905971869)) (lf 1531274456545656852)) (node (node (lf 29139004497941) (lf 8389533805) (lf 29139004497941) (lf 29139004497941)) (node (lf 7181131819) (lf 3285391) (lf 7181131819) (lf 7181131819)) (node (lf 1613893) (lf 3457381) (lf 1613893) (lf 1613893)) (lf 15101272217)) (node (node (lf 1253401) (lf 140203907735727) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 3490073) (lf 132503030849705) (lf 132503030849705)) (node (lf 1794253) (lf 3416479) (lf 1794253) (lf 1794253)) (lf 139103322218715)) (node (node (lf 1318945) (lf 8523800663) (lf 1318945) (lf 1318945)) (node (lf 169328347742228) (lf 3522875) (lf 169328347742228) (lf 169328347742228)) (node (lf 62128917192721) (lf 131953878499386) (lf 62128917192721) (lf 62128917192721)) (lf 69825498701911))) (node (node (node (lf 1433745) (lf 1013430876934635680) (lf 1433745) (lf 1433745)) (node (lf 3557105701) (lf 139104060407996) (lf 3557105701) (lf 3557105701)) (node (lf 17114341551) (lf 3359063) (lf 17114341551) (lf 17114341551)) (lf 118761551593620)) (node (node (lf 46732801155093) (lf 1024109) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 3449251) (lf 1450033) (lf 1450033)) (node (lf 14295867589) (lf 3285391) (lf 14295867589) (lf 14295867589)) (lf 122060556427418)) (node (node (lf 972865490711117960) (lf 1657386792661942320) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 132503030800529) (lf 3178785) (lf 132503030800529) (lf 132503030800529)) (node (lf 6241755205) (lf 3359103) (lf 6241755205) (lf 6241755205)) (lf 123709890928845)) (node (node (lf 35736342732825) (lf 8389615675) (lf 35736342732825) (lf 35736342732825)) (node (lf 1482900) (lf 3506497) (lf 1482900) (lf 1482900)) (node (lf 16175079633) (lf 1736788) (lf 16175079633) (lf 16175079633)) (lf 12913153249393756520478))) (node (node (node (lf 5436219409) (lf 195720318058532) (lf 5436219409) (lf 5436219409)) (node (lf 3557072901) (lf 1720444884832075870) (lf 3557072901) (lf 3557072901)) (node (lf 1581121) (lf 3375457) (lf 1581121) (lf 1581121)) (lf 122060287959238)) (node (node (lf 83418980732527781374738436) (lf 16108069068) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477609) (lf 3178765) (lf 4362477609) (lf 4362477609)) (node (lf 14027382981) (lf 3359091) (lf 14027382981) (lf 14027382981)) (lf 53332555767885)) (node (node (lf 120409073885339) (lf 1007735) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959857203) (lf 3522861) (lf 3959857203) (lf 3959857203)) (node (lf 14027432133) (lf 3506559) (lf 14027432133) (lf 14027432133)) (lf 123709890863261)) (node (node (lf 53330676293657) (lf 8255266875) (lf 53330676293657) (lf 53330676293657)) (node (lf 12685107355) (lf 3162443) (lf 12685107355) (lf 12685107355)) (node (lf 5839167571) (lf 1966192) (lf 5839167571) (lf 5839167571)) (lf 140202699612375)))))
set_option maxRecDepth 524288 in
private def p2207824 : Prog := (q (q (ReplayFast.packedGroup 6 0xf5608783d4852f078414b4439820a03d221bc2f9060110d606183ba87230e4410d4433812e10241c8c39106850956062823104aa0a2a1cdc12307360f1a218c24507090cee19d821a88530d6c14d441d86fe08bc1c142b5805e01dc15a42ab883a0a4a143c25f050d00e601c82aa869f00dc0c5434780560d1a19dc24504a90b5e15b83510675026e04d82aa851308dc04e80ef056e0d441504041808210a2040c2d7010103760e9829081b70704139828906960ec41a7403f81b6005c06e4003800600fa217c17d042a083c01083fc852f041c14b442d87620faa042c10d01090ffe118809d07fd10ae0e881b6849b09b4126829a825b01ec0e1812c8853040c07a44278062072419c429f82fe09c40f78245053d04b609682048157003c05543bf865a086a183c1c506410bf61398306854b06a41df428b84620fe213ac09d0515099e04e823704ce039a09ac2a505fa04d212dc17704b508a613a8228884b0d5c18943af875e0bca18fc29d063e08121f0c02b006a00021dcc0470771099e1338286875f0e641d7403381de039c01982aa875707041a6c037069a0d541a882eb061e09a21a6c03707c20a241a082650755090e123824307750c861a68288825b04b4190422184da0882211c1b9051110860af840e875f08bc1504221848a088214fc3af053d107e0e98194883b05a414a412d861a062a069c1b9052902161ca808501a604b220dc037083302740774417843e0b9a20ac2f906250fb6062823307d9033e06b80ce845708ac17d43b7876e0a321a9c40f046e0e3c1a98286881f08dc17d439d83820e721f7c0bf07dd04ce05f840e817702ec09140998266026410e422984520a1a125c24b05350b461cc82d088270344096441182ae0532207c07f02551036064812286e7054411e8372863705cc10942af82ee084a0e5c0bf025501260318048837701ec092418d82ae072a0aac1bb0409054e0aa8153031d055e0c581570319072e157831b0395102e0398124880f01cc02841b1830206c40c543a3806e0e8a201c32b06ae049215fc1810376062a137c26f06f50a9e049840301cd02c61e280e6802702cc0588013015e0a9c15f430581260c121d1c4070745102604b821a880f0f14092440581260ad2195c27d069d09561958254869309f41a4440385ce0e3c1ebc3dd04350d660878048869f09bc1eb434984da091414d43478306062a1a0c03701d10c0605f812285f7025410d42ab81c20aaa16fc349060100061a48000802b0d1c00a42dd85f60b72160c2fb05bd09ae1a7834104d500561608014858b0b1400a42c7858e0052154c037074500061548000843f0e3c10f42ef85f60bba176c35905d910060fe8177034a083a164c359059109a613480e886730ce414443f387e6015a0fac1f503e60eea16bc01505820d1c16b433784e60a22163c337058d07a603181e887ff0e4c075414382fe062a09dc13b02850ff612e816902a10e560898018828704bc0a1428b85160e52066c0d301990fee08e801887f3027410d43e384c609841f143f784e60a72152c347054a00021fac23d05210f8e07483ab8756062a183c1c505110536183814c865f074c0db41db83b606a40c9428b84ce0a2c197821a862306341888218868b09940c5426984d2062a19cc3e303150a16142832f86720cba168c22f050d0b361a282cc857b0af416842c38586005216dc04501e90ae615c82da87e7001c051432580fe0142182c23104350abe0a682af06090b3e19282ce87e30ae4197821a87930f2414343ef80fe0fb61db8286862f00dc07742cb86b20c5a01fc001007e0a941a382ca81b307e410740cf819e0062068c0d901a2006217fc23d02a10a9e15382ff02990fae12281ef053d0a861398286833b05fc0ce429f8542097c14f43e984fa03e21f3c26304ce0a721f2c09706d50f8e1a8830f868a0c3a1f0c26705110c06180814c87bf011c17143dd844e0a421edc0df01d90f6602182e287af07bc14e43d5808203d21e9c1e507a3041c14a43cf846e0a321e6c10f05290f2e0f2810d05290f2614e83b106950ed608b801885c707940ca42d5869e0b520b2c3c501dd058e0b2816305210ad607782e3056a0ed21e3c273067708dc143433986760d4a188c32f06760c42066c0cd00310cae19c815f869e0caa0a3c149028e057c09c42d386920b4a1cfc39f06550f161c582f2878705dc0a443c1835a0dda1dfc177042d0cb61a2832c877b042c14a4199808a06620d3c1a706f50c7e1d8831e877700540a682c306920c021dcc1db03290ede1cd812a86470c94191434d840a0d341a78320876b0bcc09543ad82520d5e1d683568767042c07a405980b203ea1d8c35906ad0ebe0ce835d06330d1418c43ad86b20bc2175c2bd05d50eae15d82e8867f072414442c9867e09aa159c01505660b221d4c09d01cd0e9e06f83a5812e039a189c07f02490aee15d83128747037c07443a1873604921cfc34f05e50e7603f812505120e6e1798399869e0d321cbc17d04250c5603081b6855b0c540c542ab80020ab4155439581ce0e4e10d839185ce0e3e19d832e8687037c0734315862a048417cc2bd05f10c361a7830c860700040a682ab06860c0a172c1d905210ade15b82e4871b05f406b825a8563000415982b087170d3c1714389810e00621c3c0c50245) (ReplayFast.packedGroup 6 0x32e20e82a0818f101c0d883ba817b0314063406d84f209ec00ac265002900e601c806c803b01cc00e403985f20bac0918125019602f401c40d3813a031415a408183c20f42036c27306960d541d882f905360fdc0918125048e01b40658080818f0ebc09140bb8176049403680c6819f09cc1a940b186b203ca04fc223019e029a03ac10500cf0a5414981cf05fd014e11183c28087025408c40358172036a008c01106f9007603e82c280230a6408f8187000200441b1838304e60e72008c01106f900560c683448023038400a80e7021e0d940e18010802b00741b281c301ce0046018807f03760bc417982f707620b54186832300ce063c1a2815500ea08240ad8011013e005200ec0e101ce00741bf80c500fe04a4021807f05ee0c8c058815505e60c3417883b1041205bc04f826504f20d1c0c5814d006a0ac200ec0d301ce109407380e1025a01fc129815500ea082418982f305ea0c34166801d01e2054a00ec07f002a007402980f1805203c200ac17106160c2416f801504f2092a096c415064d0386070836a823308c419d40ed85e6048a073c00106c503860388374813f0a6c04f829c81b708a421a40658392019205ac09d0685026e1a0809b062d02c60df816d0411027e0f8824280e30ddc038800106fa0d8c1d5838280e300041b1837d06ee01fc1d1837100e206e40e1809387a20d92038c00106c60df41bb803704d20bcc189403980e200e4162407583e201d202fc10700bd01ae0b5813a80cb0e8419b405f80be01aa021c1b90799001607780e7043a086c07080050269000e1cf828a80030e14001800f0002010c02dc04501ed010e0968003009604f4021837d06f60ddc14f837e8087088c0a3400186fa0dd40008003025a0e0c025837b03de010c130836480870e0c06d83770086016c007805680b70e0c06d837703de09cc03780b1064100060008374803f091412a400186d604b4001800f0326012c09e837b06ca01ec0f7809306e209f406f832b063e0d841ad835f05f20bac177826b0646049c07d83e9030a081c02d8065016a007c07682c3013e0002049c1190032024c1bf842d06520a2a049c2230125064e001812d00960f641bd8377053e05ee137837e82b302fc1cd4149824a0bc417983b107160f9c073409382f60522001c37d06ea067400183710126010c16b836481270dc4096804b06f60cac0c381ed03260e0a001c19d0006011402181cb06cd000e0ce804b06f6024c1c1800300820a1c1b24003800605641b2400380c6061c0278002812704b40258367033a061c21c809284bf0414079419d86ee012c1b3837b03de0674165825e83db0dc40f682d783760bc41d8832b040b012c1bd41ed86ee0a0c1a741cb86ca01ec1b5802903960bcc1c583e501dd064e1ad839901620cda001c36b06ce0f1c1aa82eb05ba000a0acc07b07420bf2049c3d306ca01ec0e582f305ee057c191837b01260dda09ac1590269024e03d81ef040a06e40c9812f07ca0872001c0bf01260e9405180ef01c2000a0aac1ed02a9069e1388124825b0e141be83c1025a069c0f7819d06320d7413783eb06fd09be00780a98446033c054412d870a0dd41be836707820d5c13783d506ca01ec0d381ef02fe0b5c07a8029025909be1ba826f06f90e36124826b085109be137836a86af0e0c06d81a684df0e14137836684d30e2c186826884df069c0f780bf04dd031e0918125018e0202183c27d01be0b22035c1d500d50b8e0e1803b028500e604e803901cd01d603a820485af04141b880bf075a0caa143c1ef04c301ec1304271878a0d0a137c12305e20bcc1d8838b07ce0e92131c1bb06ae0caa130c273060d097e05f82f10245096e03d803b017e10120f1c0bf0145076e13783848113022400c411583fe0a8a06ec29101ba078a042c08506c6012c10f40e983ae0542005c00b003102c60dc81c5032a010c1b24085810a09b41c2821f03fa097c1318261070602c41bb8341056e0d44143837f034a05dc211820e81630454130808504da0e1410f81fd01620684074824f044605dc00c842f039a083a08ac2610706021413683850162098c0ed837706820adc1a8828706fe088c08a41db84c2021405880e9019e088c12d40e987060214131837f083a0a1c1aa835105d60cb40748219005200bc09781db06c90986042826d070a087c0fe83fb034a05e40b0c20f03ba073c0a84115871a0fea06bc389047e0584109408581ae02c41be8377006e04541ba83e30382070c1c1808506c9045606b837706fa098c1a082e9059e0c9206bc261022a035a10fc27106f504de09b815081af098c06b83a904be0b5a06bc38304c209c41bd837507ae0dfc1fd80b101ae098c0d18223001a05ec171825d029603a4113812f05ce027410f43d788820df21a7c43d032909861368384821b04341b240eb822a0e12058c26d070a0454058838304c603941b383e501ce0b9c1c7840f06cd02c61b380b101ca0f9413183f106ee00dc07582e7071e098417482bb07ae0d3a1f8c26305ca0fc407340b186ce0dd41be807f01ca0f9405f80b087e30b9c11383f0888301fc22043d783720f5a220c0c5013a02c2192c03706490b8e014802f05c60d9221fc1d303c7078c0a840b184c602c4095443d86ee0d940f28382850f08bc1434039807203ba21dc3ad0691)) (q (ReplayFast.packedGroup 6 0x2141834059881e08dc14240478282065a00fc22f012e007a020c07b025500e600a8362806f053c120403384ee0d4a00ac06b006600441bb8037002a068c08e801106ee10fc02882510229005621f8014806f0e0c008837706ca01dc08f804f006e0314119812b05e60e6414681b9038a0df40d081fd041e08440118090806f0d941c1801106fe00dc1be81c5023e00e41b5823704e900de01b8376807303cc08d8110806f0104200403380220ddc01981e507ba03041b5809d006e00441e98376806f0e441b84033870600cc01ac02b06d500ce008804706ed00ae11b809d003f086c1c9832d06a2099a00ec2e7071e08dc1fc4011803a00cc0084015852a0a4417f81ff036e03fc0304011802200d408d801505520ba4167832506f900561b6807f00b900461b28035006e00ac040801106e20aa406f82e105d20adc17682bb05ea080c14180c5024201bc039807d003e0dec0bf814302ae005407c80fb015e02b40d983ba803f0784101828303fa0fec109817502a2005402c842a802300ac040803500220b8417482bb0102080c01b8085050600e400f836f06f2037c0bf82c9002b09fc1408014803f078400f815107f607ec04383968073078414881fd023a0a8c06b81e100720a42008c0e50552004202ec3a306e100d601a836a8073093c12c8389042500d61b280c100570e0c01a836b00560bcc1c582a9007100ae1a681bd038e00aa01ac0f307060d94081837104ee0e741be804f023a00d40cd804c806b0d941bd81fd003200d41bf80c5017900e608d8370806b0e241cb81d102a2077c18d401f847a079c148401d80020e12008c41b06d1000e01d84188003007c1be800100fe0074001801106ca00d41b5809d034e0f4c1b8403580220d9400f837d003a000c00083d306e202c41bd81a307bd007e00e80030506061c008843d06ca00d41b5803900ce007c1bf4039800606a400e810706e202ec1bf807900d20a9201ac003035200d4008c01100720dac04e805f000100e61be800100ee018c01c80f3003a000c082812506e20bc413e83b104da0a740f58061065e10fc028c137032100e600e800303460dec131825f06e1004600e8003035200e41bf817700ce0b94008805080a7105c077405180d6000201cc0010072034c1b54039818a007412f8371000201dc21d401185fe0a3c06c400386ee000c1bf801d00020a6408f801106d602140388037040600e402f831706ca0b8417482b703c20ec415d82f500da049414e806f03d60aba008c37700060dfc00e805106ca043c033826d00210146000803380ee00c409282f5059a014200ec383000200741be807f04e60f1c029835506ce0be41f6812706fe02dc11180a6803b00041c1801d00660daa00ec383078e0d5417c801d035200040928077006b0ee41b2402b824a048c039807d017200d4162835505d6026a00ec377070600741b58001006e0a2200ec377070600ac0cd837704da09cc00083c7073602e41aa82f9024a02a400e81bd0302036a015c3830532076c1bd817f000209cc213836501e6040c1b883c7073602e41a5835506a2030c17683b105f20af418783f7024a102c0f9801d05660b4c074805d01c60d1c01580e7038e031a074c17f01fa02bc1f0841081b70f8419c40cb86a202541df40bd82460b4417940bb813a09c41c340b180fe100a054c273073a0494091807300fa02e416382b3063a02a40fb83c8815308ec116814c808f011c07b406b809e0132019c3c7013a0e6c1aa80b900660be42054033878e030c1aa82c505d600ca02fc077005e05940924053846e0fba020c1cd01d100060008041007302741b5400186c6000400780a906fe010400f836a800301041b5805f010a0a6408f8363000200e40ec81ab00a60dfc0bb82a5041e01bc0f5814880a70d9c064804106d60d8c02f80850532047c00081ab081a0be419e83350666094c14c8431044a088412b806b043900e60588363001e01041b580850532047c000805f035600e4029804b027900e61c1804106d6021414c811f06c60004101803881630e0c0ac8366807300e41bf405f86ee000c1bf836304de0d8c020836b010a0a6408f800106ee0d9c04b81af00060dfc067838300be0b9c15c838f043a04bc058804b06c502c6020836b010a0a6408f836300020ddc001837f02ee04f40a2800703c5017e1a180ef06e200a401d836501060a5c02f82fe80f3107c17f82e480cb10fc14a404181ca01041b1805b06ed0106136804106e201941b1800302f609f41b1800306fe00441b3830105e20ec414e81eb02ee06bc0b0406586c608140208363000605ec1b8827d07060194008836700f20a7421b836080f30d9c10180bb00eb1084179406580ca0cfc03c834b06a20ec4196829b053a093412481f5026208d410c404186d6000c1bf8011008201d41c1404186d60d8c139800300820cfc0bd8355086e0d9a020c04106c9000e058800306d600dc06540b1800602f40278187016203da060c10f01e502f612980bc80070d8c0608253017a0d941ea836b00060e1a060c25301b60e1c17883b106920dc2021c0c10085039e13c80e681af078406b406d84e601b2073c26d0719036e06d80bc81c3002405240db81c203cc06d40e1820a036e1b5803b01970e1c179838b083102f61c180bd06fd00e6065803906a9) (q (ReplayFast.packedGroup 6 0x9cc00181c900b20022001c001001a0174001400f800200340018363011a003c1bb80790026011c030400f8002000c00780a5000e0d9c002827300d9003e000806101560082006c08f0009002e0008017000a029c01080ab00e600dc0618137002a0202003c01100030dfc003800100160022000c003000a00041ba808b01e5001e003800500020dd400180e50706042c04f80490019001e1bf800707060074002800106ea0d9c06a8070800f00140008375000e000e1b5802b00060e0c1b5800500020dd41bb801b02020dc4034800880070e0c1b5800f06fe005c004800305d20b9c15d838f05c60bec04c822b06f608e4025801906c5003e1b5802b001d00760678004803701941bb400f800a00041ba800f070500660e18031005a00ea007c10d06fe0036149829500720bfa005c2370035001e085806a800b03ac0058367000a003c1ba400586c6001402d836306ea00340028377009602fc1bd817f000e070c03d80f700520ab2006c019000a003404880ad052600e400e400d803200141298091013900161ba8019003e001c1b5825b06ee00141b1837f01ba025411382ff035a107c0068029025e014a00fc36b0032007c1488295044e026c013401f803200e40428150803b0bfc1bf4005812e010400282f280330d9c1c1801906ea0154003401986ce0e0c00c83628037071406583ce803300d41ba8019000e00cc05f8237007a019c16d401980120dd41bb8007070607041e7843706a9004e0438088800f03ac003800b81420022003c36706ea004c003800b00230e0c00b837e8017002c0038011008a0e0c011807700ea058c0a8401186ea002c003836b012e0e0c0788227077e0bd420640078506002c1ba80070022011407a801b00c50046008836b003a0dfa008c0790192007c1b58045012a108417982d900de04aa005c37506ee002c0088362801700bc1c18017007e005c057807d01f2002c00c80a9044a0092017c377000e072402c827700360dc2003c02f06ce0dd402f807f003a01fc003809306e202d4173838f060a0dfa003c0af00fe020c1c0800704620ccc2044007817e025417582dd01de028c014800700ad01fe1b5838300fe02b6048829480bf0dd402f8366812701fc049406f80de0fca055c1690155011e0538017011a02bc05280d7036a03440f483fd008a011c07d40ab802e0902052c08d0116104a02ec08b00b9012602483b2813f0dac0858064813b0aac11f829280ff01fc1b2409b820e0d92048c10f06c9022e0848364810b079c1b240818532080203ec11d070901d603c819880d3037c21f82a680cf040c1b2405f817e1084076402380f2008a02ec0c7082500e60ea8364803b023c1c28009002e0e0c08d801d06e100be1ba808f00720e12011c0b90329005e00b838500be0d8c017837700ea02ec01183bd06d6019c1b882a905c2029c02e817f00d20dea033c0750176019c0114069817a02c202fc07501760184011402f804601d405d8061004601d406d810107960d94078822701760ef41b1836b06e200bc04e806907b5008e00b808f0709008606a80e2802f021411e80c10046005c05580208047021411e80e0802f008c0748016804708f400bc01702a2026c05d8022802f005c04d82ff002e01f41484017802e02b415182590521005e1fd801700be039c06980810236039c1298291062a0dca02fc3fb00be0044045836280bf0fec02f808b8116039c069405f86ee017c026408f80020dd2031c0630221020e041836480bf02dc02f400587160012013c43306e100960128026805b060c016818a8047008c1fd408581ce0a4203ac151010a0fd2030c0a701b1017e03b81910122067c09f80c280ab01d4099403d838a01ec1db403b857e0c0a012c05f029500160af80048043045c04780d2802b02dc0c8400d83a60642004c009001a0d9a004c3750012004e1b1800f800200541c2400986ce002404f837e80130d9c102819b027a087c066837500420dc4007817f00020e141fd8009018a08c4009836b00c2009407b802900aa05140978310804303341ba80010037046c1c24013846202741458333058202cc19882bb0652006c06f80fd059200f401d8281002604c40ae8188801f03341ba8001070a0fec0048377014a046c0108371001e016c01480fd06d500ce019837081fb037c1ff40fb811a01e402b40cd819a0294004839481f3022c00c400f801e06b402b40f180ee0a42040c081003103a60428290816302c4061408f811e006200ec01d074d038e11180e28183026c0a8408981120302063c08f072900361ca80cd001a0292055c0ab0769008e06380230185039e04280e081c7029c12e40e18176054206dc07705290366057808d0181035e10a837c81a7084c1be40c784220df2061c20f06f9030610b837c8117022c1be408f811e0df205ec1f906f902ee0e7837c817307341be408d811a0df205bc1a106f902c60d2837c815f06bc1be40ad841a0df2055c17d06f902a60bc837c814f05dc1be409b83f60df2048c1fd06f902260b9837c810f075c1be408583ba0df2041c08306f90206043837c80ff07841be407d84160df203cc1ab06f901de0ec837c80e706a41be4071844602aa036c1c900b101ae2098113011101a604e839280830324020406782020a52030c0e107f5017e0b3813880bb) (ReplayFast.packedGroup 1 0x140008043001100061bf800700020034001837700160d9c007804f000a09cc02c81b9009a029c03980c3017a0142001c005000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2207824 : (runProg 5 (evenMask 217) (s2207824,get4 s2207824 0) p2207824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h22 h27 h28 h30 h36 h44 h50 h52 h58 h60 h64 h66 h73 h92 h113 h124 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u91 := (R (R (R Z4047 u27 27) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u100 := (R (R (R Z4111 u36 36) u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u95 := (R (R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92) u123 123)
  have u75 := (R (R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92) u123 123)
  have u31 := (R u95 Z1553 95)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have u11 := (R u75 Z493 75)
  have u79 := (R u95 (R u75 (R u71 Z748 71) 75) 95)
  have good : Claims4 f s2207824 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R Z2434 u79 79) u103 103),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨Z780,(R u57 Z3124 57),Z780,Z780⟩,⟨Z1530,Z3663,Z1530,Z1530⟩,⟨(R u57 Z2070 57),Z4163,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R u51 (R Z2615 u49 49) 51) u52 52),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z970,(R (R Z3236 u31 31) u64 64),Z970,Z970⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),Z3759,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,Z2250⟩,⟨⟨Z478,(R (R (R Z2804 u86 86) u114 114) u117 117),Z478,Z478⟩,⟨(R u22 Z1195 22),Z3382,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u100 Z1860 100),Z3835,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2341⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R u57 Z2921 57),(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,⟨(R u57 Z1245 57),Z3563,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u101 Z1934 101),Z3886,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2371⟩⟩,⟨⟨⟨Z184,(R (R Z2461 u44 44) u64 64),Z184,Z184⟩,⟨Z801,(R (R (R Z3181 u30 30) u58 58) u64 64),Z801,Z801⟩,⟨Z1538,Z3689,Z1538,Z1538⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨Z440,(R u50 Z2758 50),Z440,Z440⟩,⟨(R (R Z1021 u83 83) u92 92),Z3319,(R (R Z1021 u83 83) u92 92),(R (R Z1021 u83 83) u92 92)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z3775,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,(R u100 Z2260 100)⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R u51 Z2817 51),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨Z1200,Z3390,Z1200,Z1200⟩,⟨(R u100 Z1869 100),Z3868,(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z2348⟩,⟨⟨Z690,(R u57 Z2928 57),Z690,Z690⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3569,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u101 Z1939 101),Z4018,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2380⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z2484 u128 128),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z805 u79 79),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R Z1550 u86 86),Z3712,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z453,(R u50 (R u22 Z2766 22) 50),Z453,Z453⟩,⟨(R (R u22 Z1098 22) u30 30),Z3327,(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨(R u50 Z1729 50),Z3782,(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R u37 Z2278 37)⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z2855 u103 103) u115 115) u117 117),(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨Z1217,Z3439,Z1217,Z1217⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3876,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117)⟩,Z2359⟩,⟨⟨Z761,(R u57 (R u51 Z3013 51) 57),Z761,Z761⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),Z3614,(R (R (R Z1335 u82 82) u89 89) u92 92),(R (R (R Z1335 u82 82) u89 89) u92 92)⟩,⟨(R (R Z2034 u36 36) u39 39),(R (R Z4062 u60 60) u124 124),(R (R Z2034 u36 36) u39 39),(R (R Z2034 u36 36) u39 39)⟩,Z2392⟩⟩,⟨⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103)⟩,⟨(R u50 Z880 50),Z3211,(R u50 Z880 50),(R u50 Z880 50)⟩,⟨(R u95 (R u91 Z1590 91) 95),Z3719,(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,(R Z2169 u122 122)⟩,⟨⟨Z457,(R u50 (R u22 Z2772 22) 50),Z457,Z457⟩,⟨(R u22 Z1184 22),Z3335,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z3827,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,Z2329⟩,⟨⟨Z599,Z2888,Z599,Z599⟩,⟨Z1228,Z3509,Z1228,Z1228⟩,⟨(R u37 Z1911 37),Z3881,(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2367⟩,⟨⟨Z772,(R u57 Z3116 57),Z772,Z772⟩,⟨(R (R Z1469 u30 30) u31 31),Z3619,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u100 Z2055 100),Z4143,(R u100 Z2055 100),(R u100 Z2055 100)⟩,Z2409⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2435,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z797,Z3158,Z797,Z797⟩,⟨Z1532,Z3665,Z1532,Z1532⟩,⟨(R u57 Z2074 57),(R (R Z4165 u60 60) u124 124),(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R u71 Z369 71),(R u100 Z2692 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3762,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,(R u100 Z2251 100)⟩,⟨⟨Z479,Z2808,Z479,Z479⟩,⟨(R u22 Z1196 22),Z3384,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u100 Z1865 100),Z3854,(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2342⟩,⟨⟨Z652,(R u57 Z2922 57),Z652,Z652⟩,⟨(R u57 Z1254 57),Z3564,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u101 Z1936 101),(R (R Z3957 u60 60) u124 124),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2372⟩⟩,⟨⟨⟨(R u100 Z185 100),Z2462,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z802,(R (R Z3183 u30 30) u58 58),Z802,Z802⟩,⟨Z1539,Z3690,Z1539,Z1539⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨Z444,(R u50 (R u22 Z2760 22) 50),Z444,Z444⟩,⟨(R (R Z1022 u82 82) u92 92),Z3321,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3776,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2262⟩,⟨⟨(R u91 (R u75 Z529 75) 91),Z2821,(R u91 (R u75 Z529 75) 91),(R u91 (R u75 Z529 75) 91)⟩,⟨Z1202,Z3412,Z1202,Z1202⟩,⟨(R u100 Z1870 100),Z3873,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z2353⟩,⟨⟨Z701,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z701,Z701⟩,⟨(R (R Z1312 u28 28) u58 58),Z3570,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2011,(R (R Z4031 u60 60) u124 124),Z2011,Z2011⟩,Z2382⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z2485 u128 128),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u22 Z875 22),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u95 (R u91 Z1584 91) 95),Z3713,(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,(R Z2165 u105 105)⟩,⟨⟨Z454,(R u22 Z2768 22),Z454,Z454⟩,⟨(R (R u22 Z1102 22) u30 30),Z3328,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R u50 Z1732 50),Z3783,(R u50 Z1732 50),(R u50 Z1732 50)⟩,(R u37 Z2285 37)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z2859,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1225,Z3443,Z1225,Z1225⟩,⟨(R u37 Z1906 37),Z3877,(R u37 Z1906 37),(R u37 Z1906 37)⟩,Z2361⟩,⟨⟨Z764,(R u57 Z3106 57),Z764,Z764⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),Z3615,(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨Z2051,Z4075,Z2051,Z2051⟩,Z2394⟩⟩,⟨⟨⟨Z334,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z334,Z334⟩,⟨(R u22 Z881 22),(R (R Z3233 u31 31) u64 64),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u95 (R u91 Z1592 91) 95),Z3746,(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,Z2170⟩,⟨⟨Z459,(R u22 Z2773 22),Z459,Z459⟩,⟨Z1187,Z3337,Z1187,Z1187⟩,⟨Z1765,Z3830,Z1765,Z1765⟩,Z2330⟩,⟨⟨Z602,(R Z2910 u128 128),Z602,Z602⟩,⟨(R Z1230 u86 86),Z3512,(R Z1230 u86 86),(R Z1230 u86 86)⟩,⟨(R u37 Z1912 37),Z3882,(R u37 Z1912 37),(R u37 Z1912 37)⟩,Z2368⟩,⟨⟨Z774,(R u57 Z3117 57),Z774,Z774⟩,⟨(R (R Z1470 u30 30) u31 31),Z3620,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u100 Z2056 100),(R (R Z4144 u60 60) u124 124),(R u100 Z2056 100),(R u100 Z2056 100)⟩,Z2411⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z2458 u44 44) u64 64),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z798,(R (R Z3179 u58 58) u64 64),Z798,Z798⟩,⟨Z1533,Z3666,Z1533,Z1533⟩,⟨(R u57 Z2080 57),(R (R Z4166 u60 60) u124 124),(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z2695 u114 114) u115 115) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u92 92),Z3317,(R (R (R Z1017 u82 82) u83 83) u92 92),(R (R (R Z1017 u82 82) u83 83) u92 92)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3763,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,(R u100 Z2254 100)⟩,⟨⟨Z482,(R u51 Z2811 51),Z482,Z482⟩,⟨(R u22 Z1197 22),Z3385,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u100 Z1866 100),Z3861,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2345⟩,⟨⟨Z659,(R u57 Z2924 57),Z659,Z659⟩,⟨Z1288,Z3566,Z1288,Z1288⟩,⟨(R u101 Z1937 101),(R (R Z3977 u60 60) u124 124),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2374⟩⟩,⟨⟨⟨(R u100 Z186 100),Z2472,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z803,(R (R (R Z3184 u30 30) u58 58) u64 64),Z803,Z803⟩,⟨Z1542,Z3708,Z1542,Z1542⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨Z447,(R u22 Z2762 22),Z447,Z447⟩,⟨(R u22 Z1025 22),Z3322,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R Z1658 u92 92) u128 128),Z3778,(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,(R u100 Z2264 100)⟩,⟨⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u79 79),(R u51 Z2824 51),(R (R u75 (R (R Z541 u67 67) u73 73) 75) u79 79),(R (R u75 (R (R Z541 u67 67) u73 73) 75) u79 79)⟩,⟨Z1213,Z3434,Z1213,Z1213⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3874,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,Z2356⟩,⟨⟨(R u7 Z714 7),(R u57 (R u51 Z3010 51) 57),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z3589,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2025,Z4058,Z2025,Z2025⟩,Z2385⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z2486 u128 128),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u50 (R u22 Z877 22) 50),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u50 (R u22 Z877 22) 50),(R u50 (R u22 Z877 22) 50)⟩,⟨(R u95 (R u91 Z1586 91) 95),Z3715,(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z455,(R u50 Z2770 50),Z455,Z455⟩,⟨(R u7 Z1132 7),Z3331,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1734 u33 33) u36 36),Z3792,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,(R u101 Z2304 101)⟩,⟨⟨(R u75 Z576 75),(R (R Z2881 u52 52) u64 64),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1226,Z3452,Z1226,Z1226⟩,⟨(R u37 Z1907 37),Z3879,(R u37 Z1907 37),(R u37 Z1907 37)⟩,Z2365⟩,⟨⟨Z768,(R u57 Z3110 57),Z768,Z768⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z3616,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨Z2052,(R (R Z4076 u60 60) u124 124),Z2052,Z2052⟩,Z2401⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u50 (R u22 Z882 22) 50),(R (R Z3234 u31 31) u64 64),(R u50 (R u22 Z882 22) 50),(R u50 (R u22 Z882 22) 50)⟩,⟨(R u95 (R u91 Z1597 91) 95),Z3754,(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,(R (R Z2193 u11 11) u44 44)⟩,⟨⟨Z460,Z2793,Z460,Z460⟩,⟨Z1191,Z3339,Z1191,Z1191⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z3832,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115)⟩,Z2335⟩,⟨⟨(R Z621 u5 5),(R Z2911 u128 128),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1234 u86 86),Z3515,(R Z1234 u86 86),(R Z1234 u86 86)⟩,⟨(R u37 Z1914 37),Z3883,(R u37 Z1914 37),(R u37 Z1914 37)⟩,Z2369⟩,⟨⟨Z775,(R u57 Z3118 57),Z775,Z775⟩,⟨(R (R Z1471 u30 30) u31 31),Z3632,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2057,(R (R Z4150 u60 60) u124 124),Z2057,Z2057⟩,Z2414⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z2460 u44 44) u64 64),Z141,Z141⟩,⟨Z799,(R (R (R Z3180 u30 30) u58 58) u64 64),Z799,Z799⟩,⟨Z1536,Z3670,Z1536,Z1536⟩,Z2117⟩,⟨⟨Z386,Z2753,Z386,Z386⟩,⟨(R (R (R Z1018 u82 82) u83 83) u92 92),Z3318,(R (R (R Z1018 u82 82) u83 83) u92 92),(R (R (R Z1018 u82 82) u83 83) u92 92)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z3764,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,(R u100 Z2258 100)⟩,⟨⟨Z485,Z2815,Z485,Z485⟩,⟨Z1199,Z3386,Z1199,Z1199⟩,⟨(R u100 Z1868 100),Z3866,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2346⟩,⟨⟨(R Z678 u30 30),(R u57 Z2925 57),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3568,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u101 Z1938 101),(R (R Z3996 u60 60) u124 124),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2375⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z2482 u128 128),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z804,Z3204,Z804,Z804⟩,⟨Z1545,Z3710,Z1545,Z1545⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨Z452,(R u50 Z2764 50),Z452,Z452⟩,⟨(R u22 Z1032 22),Z3324,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1712,Z3780,Z1712,Z1712⟩,(R u100 Z2267 100)⟩,⟨⟨Z546,Z2841,Z546,Z546⟩,⟨Z1215,Z3437,Z1215,Z1215⟩,⟨(R u101 Z1891 101),Z3875,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2358⟩,⟨⟨Z758,(R u57 Z3011 57),Z758,Z758⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3596,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2031,Z4061,Z2031,Z2031⟩,Z2388⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z2487 u128 128),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u50 Z879 50),(R (R Z3209 u122 122) u125 125),(R u50 Z879 50),(R u50 Z879 50)⟩,⟨(R u95 Z1588 95),Z3716,(R u95 Z1588 95),(R u95 Z1588 95)⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z456,(R u50 (R u22 Z2771 22) 50),Z456,Z456⟩,⟨Z1182,Z3333,Z1182,Z1182⟩,⟨(R u100 Z1749 100),Z3823,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z598 u92 92),(R (R Z2884 u52 52) u64 64),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1227,Z3469,Z1227,Z1227⟩,⟨(R u37 Z1910 37),Z3880,(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2366⟩,⟨⟨Z770,(R u57 Z3112 57),Z770,Z770⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),Z3618,(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u100 Z2054 100),(R (R Z4137 u60 60) u124 124),(R u100 Z2054 100),(R u100 Z2054 100)⟩,(R Z2404 u39 39)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R (R u50 Z2567 50) u52 52) u58 58),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u50 Z884 50),(R (R Z3235 u31 31) u64 64),(R u50 Z884 50),(R u50 Z884 50)⟩,⟨Z1606,Z3758,Z1606,Z1606⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z462,(R (R (R Z2802 u86 86) u114 114) u117 117),Z462,Z462⟩,⟨(R u22 Z1193 22),Z3372,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u100 Z1845 100),Z3833,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2340⟩,⟨⟨Z635,(R u57 Z2919 57),Z635,Z635⟩,⟨(R u57 Z1242 57),Z3534,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u101 Z1932 101),Z3885,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2370⟩,⟨⟨Z777,(R u57 Z3123 57),Z777,Z777⟩,⟨(R u95 Z1476 95),Z3661,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u57 Z2067 57),(R (R Z4162 u60 60) u124 124),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2420⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2207824 ok2207824)
