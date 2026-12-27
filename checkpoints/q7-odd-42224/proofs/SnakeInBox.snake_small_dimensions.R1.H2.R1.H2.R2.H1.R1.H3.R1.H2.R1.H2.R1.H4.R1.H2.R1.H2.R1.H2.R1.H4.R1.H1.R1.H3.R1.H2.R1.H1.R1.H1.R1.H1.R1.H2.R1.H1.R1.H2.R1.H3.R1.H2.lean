import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2216566 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102264782405656) (lf 155653) (lf 155653)) (lf 11879653513) (lf 46734814781461) (lf 2072701)) (node (node (lf 3288473609) (lf 14362787926) (lf 3288473609) (lf 3288473609)) (lf 169328347856916) (lf 51132995575837) (lf 3424537)) (node (node (lf 32437673631771) (lf 138552693194836) (lf 32437673631771) (lf 32437673631771)) (lf 140200551866551) (lf 1892515) (lf 3424585)) (node (lf 53328528744465) (lf 1695949) (lf 1957999) (lf 3342703))) (node (node (node (lf 188423) (lf 102265050841116) (lf 188423) (lf 188423)) (lf 1351139265060618276) (lf 12617996332616565440534) (lf 69826438225983)) (node (node (lf 1812127763) (lf 138550948364346) (lf 1812127763) (lf 1812127763)) (lf 12953493673) (lf 139103322218653) (lf 3162407)) (node (node (lf 51129505521685) (lf 139654889193596) (lf 51129505521685) (lf 51129505521685)) (lf 12953575601) (lf 13208400242012120989734) (lf 3375445)) (node (lf 8265006124671624773784) (lf 14027432133) (lf 140203773485287) (lf 3416479))) (node (node (node (lf 79790579942186610048679940) (lf 11274838056) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452267) (lf 123709622493385) (lf 3285391)) (node (node (lf 46732801187861) (lf 14362001475) (lf 46732801187861) (lf 46732801187861)) (lf 103366643761306) (lf 69825364418591) (lf 3391789)) (node (lf 1302559) (lf 13691846853) (lf 1925227) (lf 3211615)) (node (lf 2751766533) (lf 1695943) (lf 132507192107241) (lf 12080021511))) (node (node (node (lf 385041) (lf 12080242740) (lf 385041) (lf 385041)) (lf 62125695639569) (lf 14832853147) (lf 3326221)) (node (node (lf 118209782210711) (lf 14228774996) (lf 118209782210711) (lf 118209782210711)) (lf 35738356244511) (lf 1585320401457348688) (lf 3375425)) (node (lf 12819095703) (lf 44535120437257) (lf 893035) (lf 3506533)) (node (lf 127005875364007) (lf 132505178579089) (lf 1666398940255895602) (lf 14362001415)))) (node (node (node (node (lf 1327238) (lf 10201194520) (lf 1327238) (lf 1327238)) (lf 7181000739) (lf 1531270608053633044) (lf 208915598884956)) (node (node (lf 82209907429036952849055752) (lf 16912924796) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12685058197) (lf 105181121517887267174711324) (lf 3195163)) (node (node (lf 50029859659795) (lf 131955757547606) (lf 50029859659795) (lf 50029859659795)) (lf 140200551833759) (lf 23891640388) (lf 3162443)) (node (lf 106113677910173) (lf 1925327) (lf 69826572574823) (lf 3457393))) (node (node (node (lf 1237127) (lf 13892812828) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 122610110881991) (lf 14093884496544365527102)) (node (node (lf 15944596496403) (lf 12885549120) (lf 15944596496403) (lf 15944596496403)) (lf 1581225) (lf 139103053652125) (lf 3326247)) (node (lf 10478164982626875817996) (lf 581699) (lf 131407277777063) (lf 3490133)) (node (lf 2886000675) (lf 14832738501) (lf 9372022478413690945710) (lf 3539325))) (node (node (node (lf 110512261177481) (lf 116559507521576) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 15101272265) (lf 3416479)) (node (node (lf 117110136316053) (lf 16912449603) (lf 117110136316053) (lf 117110136316053)) (lf 103916399665309) (lf 140202833862875) (lf 3375413)) (node (lf 2080595991) (lf 56630687899719) (lf 13355992209000642732074) (lf 3342687)) (node (lf 2751766533) (lf 53331750395977) (lf 132507057856721) (lf 12482723847))) (node (node (node (lf 1187975) (lf 123157382692916) (lf 1187975) (lf 1187975)) (lf 132504104607913) (lf 53332555817045) (lf 3260687)) (node (node (lf 18143619768341) (lf 15435874383) (lf 18143619768341) (lf 18143619768341)) (lf 69823216705583) (lf 1585320401457250336) (lf 3506497)) (node (lf 18144022470681) (lf 1477224663142154248) (lf 925805) (lf 3424615)) (node (lf 26940786663461) (lf 132506252353681) (lf 1684415537855905878) (lf 15435874311)))) (node (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (lf 102816082649251) (lf 120960776315076) (lf 16980476124)) (node (node (lf 11879456905) (lf 109963645616186) (lf 11879456905) (lf 11879456905)) (lf 104465886920854) (lf 139103053766869) (lf 3391773)) (node (node (lf 10404369013426501148690) (lf 131956428636256) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1581121) (lf 195720318058532) (lf 3293515)) (node (lf 106113677893785) (lf 5436448837) (lf 69826438324271) (lf 3359091))) (node (node (node (lf 13745036271621) (lf 126454307012636) (lf 13745036271621) (lf 13745036271621)) (lf 7449485359) (lf 122060220711062) (lf 17114710206)) (node (node (lf 46732801122323) (lf 123158187999296) (lf 46732801122323) (lf 46732801122323)) (lf 1531963) (lf 53332690034775) (lf 3457321)) (node (lf 86322065875085) (lf 5167980613) (lf 132506789404873) (lf 3424599)) (node (lf 1368227) (lf 15906480269) (lf 62129856716849) (lf 3441023))) (node (node (node (lf 1946296333) (lf 131952670539816) (lf 1946296333) (lf 1946296333)) (lf 62126769446959) (lf 1794139) (lf 3547567)) (node (node (lf 116560313385109) (lf 116561655005256) (lf 116560313385109) (lf 116560313385109)) (lf 139101174472885) (lf 140202699612319) (lf 3506485)) (node (lf 6375858207) (lf 127008023060679) (lf 1958123) (lf 3473761)) (node (lf 1368103) (lf 62128917192721) (lf 1085498367650955440) (lf 1105987))) (node (node (node (lf 1433735) (lf 139650057355316) (lf 1433735) (lf 1433735)) (lf 3959857203) (lf 51133398294557) (lf 3358995)) (node (node (lf 1261025489527685140) (lf 16912449615) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115691405487) (lf 123710025179297) (lf 3195205)) (node (lf 53330676293663) (lf 128107132035269) (lf 8389501005) (lf 3359083)) (node (lf 10920688686960707141640) (lf 6107603027) (lf 8389615723) (lf 16912449543)))) (node (node (node (node (lf 4630683653) (lf 139648178307096) (lf 4630683653) (lf 4630683653)) (lf 3288686605) (lf 120960574849172) (lf 139104060407996)) (node (node (lf 14027202705) (lf 117660227125306) (lf 14027202705) (lf 14027202705)) (lf 1581239) (lf 139103322218709) (lf 3178785)) (node (node (lf 102265185861787) (lf 138553901154406) (lf 102265185861787) (lf 102265185861787)) (lf 175926223028256) (lf 1612353545167495238) (lf 3244369)) (node (lf 123708011454621) (lf 6241755205) (lf 132507192090855) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 98967321215016) (lf 22541666230281) (lf 22541666230281)) (lf 7449468967) (lf 123709622509769) (lf 3187075)) (node (node (lf 29138736029701) (lf 139650862661696) (lf 29138736029701) (lf 29138736029701)) (lf 105016045559963) (lf 53332690001951) (lf 3195179)) (node (lf 8117288054694580748428) (lf 5704884293) (lf 16175145161) (lf 3359067)) (node (lf 2751766563) (lf 647239) (lf 13577312605488510795824) (lf 10201653272))) (node (node (node (lf 9887797112474236461060) (lf 102266661453876) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4362477585) (lf 6376087579) (lf 3326217)) (node (node (lf 47830836387863) (lf 131954818023496) (lf 47830836387863) (lf 47830836387863)) (lf 1135012671898730652) (lf 9371954918370892693662) (lf 3277119)) (node (lf 14966595743) (lf 1646665) (lf 7584194667) (lf 3375461)) (node (lf 10847144907794660253702) (lf 123709085556937) (lf 974899) (lf 1105999))) (node (node (node (lf 927837191354318982) (lf 13423263816) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840787) (lf 68725987057741) (lf 3227927)) (node (node (lf 10268893333) (lf 117661971955796) (lf 10268893333) (lf 10268893333)) (lf 140200686117039) (lf 1013431976714698912) (lf 3227975)) (node (lf 35736342732817) (lf 8560262138234951729288) (lf 139104396091627) (lf 3211631)) (node (lf 1333091880732508168) (lf 6107586579) (lf 8523833435) (lf 85772107743256))))) (node (node (node (node (node (lf 286725) (lf 105563317338136) (lf 286725) (lf 286725)) (lf 1400875) (lf 51132995510293) (lf 68727732019293)) (node (node (lf 5435957257) (lf 15033876576) (lf 5435957257) (lf 5435957257)) (lf 1387137825643986964) (lf 68725718556701) (lf 3473689)) (node (node (lf 32437539397651) (lf 139652204838996) (lf 32437539397651) (lf 32437539397651)) (lf 140200551866543) (lf 1925283) (lf 3457353)) (node (lf 53330676293657) (lf 1794253) (lf 62129856929895) (lf 3375473))) (node (node (node (lf 319495) (lf 105563585773596) (lf 319495) (lf 319495)) (lf 1351139265060618252) (lf 12618104422856248672278) (lf 14093884496544902529118)) (node (node (lf 5570256915) (lf 139650460008506) (lf 5570256915) (lf 5570256915)) (lf 1581237) (lf 139103053717709) (lf 3211559)) (node (lf 51129237020685) (lf 12953575585) (lf 16040927463) (lf 3391829)) (node (lf 8265006124671490523280) (lf 14832771277) (lf 140203773485231) (lf 3441021))) (node (node (node (lf 79791760533807327459983364) (lf 109962437656616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226791) (lf 15101272277) (lf 3293443)) (node (node (lf 46732801122309) (lf 15033172035) (lf 46732801122309) (lf 46732801122309)) (lf 104466155389082) (lf 105785658228184424664121374) (lf 3440941)) (node (lf 2214846491) (lf 14228717765) (lf 7449976939) (lf 3244383)) (node (lf 335909) (lf 1827023) (lf 132507192107217) (lf 12080701492))) (node (node (node (lf 253959) (lf 13893009460) (lf 253959) (lf 253959)) (lf 62126769446929) (lf 14967070875) (lf 3162383)) (node (node (lf 819742003801809030) (lf 14362001487) (lf 819742003801809030) (lf 819742003801809030)) (lf 69823350956091) (lf 12986944728738600452128) (lf 3408193)) (node (lf 14966579351) (lf 1477224663142154308) (lf 8389501035) (lf 3539301)) (node (lf 6715398561535624495238) (lf 132506252353737) (lf 8523800679) (lf 14362402902)))) (node (node (node (node (lf 872488965) (lf 13892780056) (lf 872488965) (lf 872488965)) (lf 7181131819) (lf 12544200348022960848916) (lf 1711436586065690716)) (node (node (lf 11879456909) (lf 17047142526) (lf 11879456909) (lf 11879456909)) (lf 103366241058964) (lf 123709890978005) (lf 3244315)) (node (node (lf 50031738740763) (lf 138552827412566) (lf 50031738740763) (lf 50031738740763)) (lf 7084410014100092207262) (lf 23891640356) (lf 3195211)) (node (lf 123705863954589) (lf 1925339) (lf 62129856897071) (lf 3482023))) (node (node (node (lf 1368199) (lf 116558702215196) (lf 1368199) (lf 1368199)) (lf 3288719403) (lf 122060287959238) (lf 14093884494345342271550)) (node (node (lf 29138736029715) (lf 13893107776) (lf 29138736029715) (lf 29138736029715)) (lf 1581209) (lf 8265136760400524181660) (lf 3375401)) (node (lf 10478164982626875768844) (lf 680003) (lf 16040911015) (lf 3539285)) (node (lf 10699336765825203077155) (lf 15906480325) (lf 1974385) (lf 3359103))) (node (node (node (lf 756688309946753158) (lf 117659019165736) (lf 756688309946753158) (lf 756688309946753158)) (lf 4362477615) (lf 15101272217) (lf 3449251)) (node (node (lf 117110136348821) (lf 17046683715) (lf 117110136348821) (lf 117110136348821)) (lf 139100906021045) (lf 140202833862871) (lf 3391797)) (node (lf 6375596059) (lf 98530627489893313900199942) (lf 16040960235) (lf 3375457)) (node (lf 3557072901) (lf 62128917192781) (lf 1085498367919587536) (lf 12483354682))) (node (node (node (lf 1302673) (lf 126455917625396) (lf 1302673) (lf 1302673)) (lf 132503030800529) (lf 68725987057755) (lf 3293455)) (node (node (lf 18143619768329) (lf 15436734566) (lf 18143619768329) (lf 18143619768329)) (lf 69823216705567) (lf 1585320401323032608) (lf 3522881)) (node (lf 35736342749213) (lf 1477224663142137864) (lf 68727060930637) (lf 3457383)) (node (lf 22542605918217) (lf 8855378520966094717072) (lf 1908953) (lf 15436144742)))) (node (node (node (node (lf 1409392645) (lf 126454038577176) (lf 1409392645) (lf 1409392645)) (lf 129205167055019) (lf 990910679573102740) (lf 16980476092)) (node (node (lf 14026940553) (lf 12482895930) (lf 14026940553) (lf 14026940553)) (lf 12953510069) (lf 121510733455517) (lf 3490077)) (node (node (lf 102815008792731) (lf 138553498501216) (lf 102815008792731) (lf 102815008792731)) (lf 35738356162593) (lf 195720318058532) (lf 3342667)) (node (lf 123705863938201) (lf 6241787981) (lf 69826438291503) (lf 3228023))) (node (node (node (lf 22541666164741) (lf 131951865233436) (lf 22541666164741) (lf 22541666164741)) (lf 4228243499) (lf 123709622509781) (lf 17114579134)) (node (node (lf 15944596496389) (lf 126456722931776) (lf 15944596496389) (lf 15944596496389)) (lf 11585104751532957909034) (lf 69825498701915) (lf 3506473)) (node (lf 103914386186389) (lf 5704851525) (lf 132506789404841) (lf 3473751)) (node (lf 1400995) (lf 8707854109071898083468) (lf 62129722499121) (lf 3506559))) (node (node (node (lf 42333143965709) (lf 138549740404776) (lf 42333143965709) (lf 42333143965709)) (lf 4362477609) (lf 6376104027) (lf 3178761)) (node (node (lf 1237015) (lf 117661166649416) (lf 1237015) (lf 1237015)) (lf 139101174472861) (lf 140202699579551) (lf 3522869)) (node (lf 86441664369572614550798358) (lf 963883583378350214) (lf 16040943787) (lf 3490145)) (node (lf 56627600613411) (lf 101553310987325458780586000) (lf 1085497268139327664) (lf 13422362631))) (node (node (node (lf 1433759) (lf 12483739706) (lf 1433759) (lf 1433759)) (lf 3557187619) (lf 53332555767885) (lf 3490067)) (node (node (lf 1261021641035644936) (lf 16913129596) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115691405471) (lf 1013431976714764496) (lf 3227973)) (node (lf 18143888220177) (lf 8560262142083443769540) (lf 1024109) (lf 3391851)) (node (lf 1333091880732508196) (lf 5704933395) (lf 8389615707) (lf 16912539772)))) (node (node (node (node (lf 4630814725) (lf 92369446043676) (lf 4630814725) (lf 4630814725)) (lf 7315267627) (lf 990910679573102740) (lf 2089087)) (node (node (lf 7674638256168252833928) (lf 123157785346106) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282306713) (lf 123709890928797) (lf 3359011)) (node (node (lf 119857371906203) (lf 139653412798566) (lf 119857371906203) (lf 119857371906203)) (lf 1441187619047604256) (lf 1612353545167495206) (lf 3260753)) (node (lf 123705863905425) (lf 7315497029) (lf 140203907735787) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 12215189544) (lf 40133852274697) (lf 40133852274697)) (lf 7449600047) (lf 15101272279) (lf 3195139)) (node (node (lf 46730922074117) (lf 13422362691) (lf 46730922074117) (lf 46730922074117)) (lf 104466222637226) (lf 69825498701855) (lf 3244331)) (node (lf 8117414157133615939732) (lf 5704818693) (lf 16175145129) (lf 3195229)) (node (lf 3557072931) (lf 778319) (lf 13577312605488510795824) (lf 10469212167))) (node (node (node (lf 112710479126669) (lf 105565196386356) (lf 112710479126669) (lf 112710479126669)) (lf 7583834161) (lf 6107586587) (lf 3178765)) (node (node (lf 10256524826167014998022) (lf 138551887888456) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1135012671898681500) (lf 9371950412022486253726) (lf 3309887)) (node (lf 10671579287) (lf 44535120453701) (lf 68727060930667) (lf 3391845)) (node (lf 10847144907794593103878) (lf 132505178579145) (lf 1007699) (lf 1695879))) (node (node (node (lf 1187857) (lf 1491023) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 53332555702301) (lf 3277079)) (node (node (lf 14563877013) (lf 123159530176596) (lf 14563877013) (lf 14563877013)) (lf 140200686117023) (lf 1013431976446263456) (lf 3342663)) (node (lf 53328528777233) (lf 8560262142083443769480) (lf 139104396091597) (lf 3244399)) (node (lf 1333091880732491784) (lf 102157552558725185994768402) (lf 8523833403) (lf 92369177608216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201096216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959808043) (lf 1531274456545771588) (lf 1711436586065690716)) (node (node (lf 5436088337) (lf 15436529766) (lf 5436088337) (lf 5436088337)) (lf 1387137825643986964) (lf 105180088500219139439820828) (lf 3490073)) (node (node (lf 50031738724379) (lf 123159664394326) (lf 50031738724379) (lf 50031738724379)) (lf 140200551866527) (lf 15705358498) (lf 3490121)) (node (lf 53330676293649) (lf 1925325) (lf 69826572574827) (lf 3408241))) (node (node (node (lf 581639) (lf 109961632350236) (lf 581639) (lf 581639)) (lf 1351139264657915916) (lf 12618104419007622332438) (lf 14093884496544902529086)) (node (node (lf 82814444134824463330082835) (lf 12885450816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1482921) (lf 121510330736797) (lf 3227943)) (node (lf 10477894764999764770828) (lf 869299194305052832) (lf 15638257863) (lf 3424597)) (node (lf 1335331) (lf 15906513101) (lf 140203773452463) (lf 3473789))) (node (node (node (lf 79791760605864921497911300) (lf 11274936360) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452263) (lf 14564368585) (lf 3326211)) (node (node (lf 83418980732527781374738436) (lf 15435874371) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106115557187741) (lf 105785658223678075989245982) (lf 3457325)) (node (lf 2214846487) (lf 14228750533) (lf 7315742763) (lf 3277151)) (node (lf 29139809902597) (lf 1958095) (lf 132507192107185) (lf 1490951))) (node (node (node (lf 647215) (lf 116560312827956) (lf 647215) (lf 647215)) (lf 132503030849705) (lf 122060556427418) (lf 3211535)) (node (node (lf 963857191877664902) (lf 14362992726) (lf 963857191877664902) (lf 963857191877664902)) (lf 69823350956079) (lf 1585320401457348640) (lf 3440961)) (node (lf 14966841503) (lf 12101424440460528091144) (lf 8389533805) (lf 3359079)) (node (lf 8486285992611741450374) (lf 123709085524113) (lf 8523800663) (lf 15033171975)))) (node (node (node (node (lf 1409359877) (lf 116558433779736) (lf 1409359877) (lf 1409359877)) (lf 58827831861283) (lf 1531274456545656852) (lf 208915598770268)) (node (node (lf 14026940557) (lf 105565599039546) (lf 14026940557) (lf 14026940557)) (lf 12819292327) (lf 139103322218715) (lf 3277083)) (node (node (lf 10404224882845128286226) (lf 139652339056726) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9371810785588751483038) (lf 195720318058532) (lf 3244363)) (node (lf 123705863954585) (lf 128657491869900) (lf 69826572574767) (lf 3506545))) (node (node (node (lf 1630343) (lf 117658213859356) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 122060287959190) (lf 140203773386943)) (node (node (lf 46730922074131) (lf 116561118134336) (lf 46730922074131) (lf 46730922074131)) (lf 1384601) (lf 9298154428528259072156) (lf 3408169)) (node (lf 88521223397525) (lf 1613893) (lf 1071984270166769830) (lf 3359063)) (node (lf 11476967587) (lf 13758931085) (lf 62129856946257) (lf 3383707))) (node (node (node (lf 900812294652502150) (lf 123156577386536) (lf 900812294652502150) (lf 900812294652502150)) (lf 35737416622121) (lf 14564270233) (lf 3482023)) (node (node (lf 98966516727957) (lf 13422420040) (lf 98966516727957) (lf 98966516727957)) (lf 139100906021021) (lf 140202833862815) (lf 3424565)) (node (lf 4228112407) (lf 98531217785703672605851654) (lf 1941739) (lf 3408225)) (node (lf 434213) (lf 62128917192777) (lf 1085498367919587504) (lf 12885426183))) (node (node (node (lf 1433745) (lf 131953475846196) (lf 1433745) (lf 1433745)) (lf 132504104607889) (lf 53332555816989) (lf 3326223)) (node (node (lf 18143619751945) (lf 16107044943) (lf 18143619751945) (lf 18143619751945)) (lf 11732696719070832476190) (lf 123710025212113) (lf 3547567)) (node (lf 35736342749209) (lf 119311039013063) (lf 8389533805) (lf 3506535)) (node (lf 26940786663433) (lf 8855446076609906966672) (lf 1900760) (lf 16107044871)))) (node (node (node (node (lf 2483134469) (lf 131951596797976) (lf 2483134469) (lf 2483134469)) (lf 129205167022243) (lf 120960776315028) (lf 16980345020)) (node (node (lf 11879587985) (lf 13893058618) (lf 11879587985) (lf 11879587985)) (lf 1499317) (lf 139103053766813) (lf 3522845)) (node (node (lf 120407194837147) (lf 139653010145376) (lf 120407194837147) (lf 120407194837147)) (lf 1441187619047604256) (lf 1892455) (lf 3178833)) (node (lf 106113677893777) (lf 7315529805) (lf 110621361578709332567638062) (lf 3252619))) (node (node (node (lf 40133852209157) (lf 138548935098396) (lf 40133852209157) (lf 40133852209157)) (lf 7449468971) (lf 119311441764553) (lf 140203706269886)) (node (node (lf 29139004497941) (lf 131954281152576) (lf 29139004497941) (lf 29139004497941)) (lf 11585104751532957909018) (lf 53332690034719) (lf 3522857)) (node (lf 121506572230805) (lf 46734143692805) (lf 15638257865) (lf 3490135)) (node (lf 2751766563) (lf 1695823) (lf 1657386792662171728) (lf 3539327))) (node (node (node (lf 1946263557) (lf 139649252048936) (lf 1946263557) (lf 1946263557)) (lf 3288670225) (lf 6241869907) (lf 3211529)) (node (node (lf 17044108140563) (lf 123158724870216) (lf 17044108140563) (lf 17044108140563)) (lf 139100905971869) (lf 8265145767599913156766) (lf 3359035)) (node (lf 10805829787) (lf 1035941177416278150) (lf 1925291) (lf 3514795)) (node (lf 56628003282983) (lf 101553901283135817486237712) (lf 1007735) (lf 13422878792))) (node (node (node (lf 1695903) (lf 12886392896) (lf 1695903) (lf 1695903)) (lf 3557187603) (lf 68725987057749) (lf 3178773)) (node (node (lf 1261025489527685128) (lf 17046683727) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 140200686117051) (lf 8302034753247350751392) (lf 3162439)) (node (lf 35736342732825) (lf 7969930299079227113608) (lf 893005) (lf 3539307)) (node (lf 10920688686960707141640) (lf 6107619411) (lf 8389615675) (lf 17046683655)))) (node (node (node (node (lf 1105927) (lf 98966515908636) (lf 1105927) (lf 1105927)) (lf 7315267621) (lf 1761367) (lf 69826975227967)) (node (node (lf 1543675923) (lf 126456320278586) (lf 1543675923) (lf 1543675923)) (lf 1499305) (lf 139103322218701) (lf 3424547)) (node (node (lf 119859250970779) (lf 138554572243056) (lf 119859250970779) (lf 119859250970779)) (lf 1441187619047604256) (lf 1612349146650951718) (lf 3342673)) (node (lf 123708011454609) (lf 5167947789) (lf 140203907735783) (lf 3375485))) (node (node (node (lf 40134926016521) (lf 102265856147496) (lf 40134926016521) (lf 40134926016521)) (lf 12819243183) (lf 14564384969) (lf 3227907)) (node (node (lf 46732801155093) (lf 1695811) (lf 46732801155093) (lf 46732801155093)) (lf 104466222637210) (lf 69825364451415) (lf 3309867)) (node (lf 8117414157133615939724) (lf 97926090784102505085681668) (lf 15638012073) (lf 3277149)) (node (lf 3557072931) (lf 909391) (lf 1657386792661942320) (lf 11274616839))) (node (node (node (lf 13691388045) (lf 12080144436) (lf 13691388045) (lf 13691388045)) (lf 35737416572945) (lf 104576584825608357357961242) (lf 3195149)) (node (node (lf 10256777031044682629126) (lf 139651399532616) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1564735) (lf 1843297) (lf 3326271)) (node (lf 12819095707) (lf 40136939708425) (lf 7584194667) (lf 3424613)) (node (lf 127005338443943) (lf 132506252353741) (lf 1007667) (lf 14227767303))) (node (node (node (lf 1140957193) (lf 1695926) (lf 1140957193) (lf 1140957193)) (lf 1387137825643986964) (lf 68725987057693) (lf 3375385)) (node (node (lf 10805780617) (lf 126458065109076) (lf 10805780617) (lf 10805780617)) (lf 105015911309487) (lf 1013430876934635680) (lf 3375433)) (node (lf 53330676293661) (lf 8560262142083443753096) (lf 131957302051020) (lf 3285391)) (node (lf 11879653543) (lf 1744981) (lf 8255266875) (lf 98966247473176))))) (node (node (node (node (node (lf 1335431) (lf 109961363914776) (lf 1335431) (lf 1335431)) (lf 3959775267) (lf 1531274456545771540) (lf 208915598884972)) (node (node (lf 5436219409) (lf 16107618416) (lf 5436219409) (lf 5436219409)) (lf 169328347742228) (lf 105181121531399715726917660) (lf 3522841)) (node (node (lf 32437673615379) (lf 126458199326806) (lf 32437673615379) (lf 32437673615379)) (lf 140200551833775) (lf 7315431461) (lf 3539273)) (node (lf 87046200935750735069642768) (lf 1794255) (lf 62129856929839) (lf 3441009))) (node (node (node (lf 1122439) (lf 10469629980) (lf 1122439) (lf 1122439)) (lf 1351139265060569100) (lf 12618104422856248573974) (lf 14093884496544902398014)) (node (node (lf 1220629) (lf 109964048269376) (lf 1220629) (lf 1220629)) (lf 1482905) (lf 139103053717661) (lf 3309863)) (node (lf 10478164982626875818004) (lf 565315) (lf 131407277777095) (lf 3473749)) (node (lf 2617548835) (lf 14027432077) (lf 8855513644349823500462) (lf 3506557))) (node (node (node (lf 110511187435657) (lf 13892911144) (lf 110511187435657) (lf 110511187435657)) (lf 16040583343) (lf 14564368537) (lf 3350935)) (node (node (lf 117108525703317) (lf 16107044931) (lf 117108525703317) (lf 117108525703317)) (lf 139101174472891) (lf 123710025195735) (lf 3522861)) (node (lf 4228128799) (lf 1630279) (lf 7449960491) (lf 3318163)) (node (lf 3557105701) (lf 1712209) (lf 132507192074449) (lf 1491079))) (node (node (node (lf 9961593105864873607174) (lf 117659824472116) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607919) (lf 1810525) (lf 3244303)) (node (node (lf 1253401) (lf 15033172047) (lf 1253401) (lf 1253401)) (lf 69823350956063) (lf 12986944728738600452128) (lf 3473729)) (node (lf 1318945) (lf 1477220814650114056) (lf 7584194637) (lf 3408231)) (node (lf 1384489) (lf 132505178546321) (lf 7986798679) (lf 15033491552)))) (node (node (node (node (lf 2483101701) (lf 117657945423896) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318601250) (lf 121510330671253) (lf 139104127525053)) (node (node (lf 10805715081) (lf 12482797626) (lf 10805715081) (lf 10805715081)) (lf 12819292311) (lf 123709890977949) (lf 3326235)) (node (node (lf 10404368998033204142098) (lf 126458870415456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9371806279240076607646) (lf 23891312676) (lf 3260747)) (node (lf 123708011454623) (lf 1679437) (lf 69826438324327) (lf 3539313))) (node (node (node (lf 1122313) (lf 123155772080156) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 118761685827734) (lf 17114710238)) (node (node (lf 29139004465171) (lf 117660629778496) (lf 29139004465171) (lf 29139004465171)) (lf 864791196094234776) (lf 1826911) (lf 3424553)) (node (lf 121506840682651) (lf 46734412161093) (lf 16175145191) (lf 3408215)) (node (lf 11476983971) (lf 15906611405) (lf 62129856946225) (lf 3408255))) (node (node (node (lf 1155085) (lf 126455112319016) (lf 1155085) (lf 1155085)) (lf 62125695688745) (lf 8265118743802991411352) (lf 3514795)) (node (node (lf 116558702772373) (lf 13893173320) (lf 116558702772373) (lf 116558702772373)) (lf 106115557138589) (lf 140202699612375) (lf 3473717)) (node (lf 6375596055) (lf 98531217821735768159698950) (lf 15906726059) (lf 3440993)) (node (lf 3557072901) (lf 53331750363153) (lf 1085498367919390896) (lf 12886007872))) (node (node (node (lf 1302663) (lf 138550545711156) (lf 1302663) (lf 1302663)) (lf 864788446912512144) (lf 68725718605909) (lf 3490065)) (node (node (lf 10330320810210796666888) (lf 16107823216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115691405495) (lf 123710025179345) (lf 3178821)) (node (lf 53328528793625) (lf 128107132035271) (lf 7584194637) (lf 3539303)) (node (lf 26940786647049) (lf 5839167571) (lf 8523849851) (lf 16107233392)))) (node (node (node (node (lf 4630618117) (lf 138548666662936) (lf 4630618117) (lf 4630618117)) (lf 128654538793122) (lf 118761551593620) (lf 139104060407996)) (node (node (lf 14027071633) (lf 116560715481146) (lf 14027071633) (lf 14027071633)) (lf 12953510057) (lf 123709890928845) (lf 3440927)) (node (node (lf 120409073885339) (lf 131956831289446) (lf 120409073885339) (lf 120409073885339)) (lf 175926223028272) (lf 65428391780391) (lf 3211601)) (node (lf 123705863938193) (lf 5436448781) (lf 110621361574202983892762670) (lf 3449251))) (node (node (node (lf 40134925950981) (lf 139648446742556) (lf 40134925950981) (lf 40134925950981)) (lf 4228243495) (lf 14564384981) (lf 3162371)) (node (node (lf 46731190542357) (lf 138551351017536) (lf 46731190542357) (lf 46731190542357)) (lf 11585104749883086422042) (lf 69825498701911) (lf 3162411)) (node (lf 103914654638229) (lf 4899512325) (lf 15638257833) (lf 3539287)) (node (lf 29139809902627) (lf 663631) (lf 1657386792662171696) (lf 10200743943))) (node (node (node (lf 5167620109) (lf 12215287860) (lf 5167620109) (lf 5167620109)) (lf 7583703081) (lf 6241869851) (lf 3227913)) (node (node (lf 47830433718291) (lf 126457259802696) (lf 47830433718291) (lf 47830433718291)) (lf 864795044787683484) (lf 9371954918371161129118) (lf 3244351)) (node (lf 12819112095) (lf 1035945575865442438) (lf 1941613) (lf 3539297)) (node (lf 10846892702916925472774) (lf 101553901350691461298487312) (lf 974931) (lf 1695751))) (node (node (node (lf 1695919) (lf 1491011) (lf 1695919) (lf 1695919)) (lf 3959840803) (lf 53332555767837) (lf 3211543)) (node (node (lf 1261025489527668744) (lf 17047347326) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 140200686117047) (lf 1013431976714764448) (lf 3211591)) (node (lf 53328528777241) (lf 8560226109437932765320) (lf 8389501005) (lf 3162479)) (node (lf 1333088032240467976) (lf 5839151123) (lf 8523833451) (lf 17046757502)))) (node (node (node (node (lf 73735) (lf 12215091228) (lf 73735) (lf 73735)) (lf 1351106279309082636) (lf 12618104422856248672326) (lf 69826975096895)) (node (node (lf 3422724115) (lf 131953878499386) (lf 3422724115) (lf 3422724115)) (lf 1499289) (lf 123709890863261) (lf 3457315)) (node (node (lf 1286173) (lf 139654083887216) (lf 1286173) (lf 1286173)) (lf 175926222913568) (lf 1612353544697462822) (lf 3227987)) (node (lf 7084274890716363292816) (lf 7315628109) (lf 140203907735727) (lf 3391869))) (node (node (node (lf 40134926082057) (lf 105564391079976) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 14564384921) (lf 3252619)) (node (node (lf 29139004465157) (lf 14227767363) (lf 29139004465157) (lf 29139004465157)) (lf 855787295844155546) (lf 52232909938719) (lf 3375405)) (node (lf 8117414157133615890572) (lf 117111747322053) (lf 1080992019110232232) (lf 3342685)) (node (lf 3557105701) (lf 1712335) (lf 1657386792527724592) (lf 11275395112))) (node (node (node (lf 253969) (lf 109963242962996) (lf 253969) (lf 253969)) (lf 62126769446953) (lf 14967087323) (lf 3244301)) (node (node (lf 118209782161559) (lf 14227767375) (lf 118209782161559) (lf 118209782161559)) (lf 35738356244527) (lf 53332690051153) (lf 3350935)) (node (lf 14966579355) (lf 44535120453641) (lf 8389501035) (lf 3457381)) (node (lf 127005875298467) (lf 123709085556881) (lf 679987) (lf 14228185172))) (node (node (node (lf 2214731785) (lf 14228570196) (lf 2214731785) (lf 2214731785)) (lf 169328347856932) (lf 68725718556749) (lf 3408153)) (node (node (lf 1269787) (lf 131955623329876) (lf 1269787) (lf 1269787)) (lf 105015911309471) (lf 1925351) (lf 3408201)) (node (lf 35736342700049) (lf 12175328519692063703106) (lf 138554371817676) (lf 3309935)) (node (lf 11342766217) (lf 51132995625029) (lf 8255135803) (lf 12215058456))))))
set_option maxRecDepth 524288 in
private def p2216566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17642eb8ad495cf2b9c1404ae98f9601e2573c6cd03461822572c3010c652b8e06984af08592b862a9821695bf0fd4258841e95bb17bc31346378f3218dc00246f38f2a1bca32bc7950cad2b6e21d842c95b325743ce4ad792ba1aaa56ac28115a725f4203447d88fa1822389c71306fd2b4605e8684959f14e4566c4490bd92b2e0e88290959303d4538831e958f2a3c28546af8dca1e5c3578ac5838e07ea342c68501ed2b0e14e888a8d0b1a143aa86d1050107fe0ff829095830f3c1b44a41956e29043044abf8bba182c55ec75f0a152aee1f7833308122ae64f78508956f11d42034ab58bb6101a391c72306ce1e8437f4ab386661422558c283155f177c20349e794d61ac64f386b0955b29042034aab8c0e26542df4aa98ebe14224f9c6050ebf27cc3af4aa793d61a12343c5650c0d1a063cb86808ca3194434346658cca019a552c98301ed2a8e1a48518954314d42f646498ad21924371464d8c9a1ac23adc0670e2a1e6433146498c921d6a54fc95b03f52a763cb86ae953702dc53c4a9983f60c744adc95b0d5d2a5e1e6818306d60c744ad8700952b0f34275470d8e1a0dfa549c17506312a46358878b0d0526064c08722951f277c3564a8d8666144a545c02f03f52a260c180f0950f0304542c47714f92a0e2b4850a9503097c18f4a7f8666276a53ec333081929ee12d831e94f305dc53bc03f01ed29d605e84088e1f07040fd464186fe19043874a738eaa1a12538c95b0d0129be326875f0a151d6e3ad850a937b17742ec89bc94db060c4cf860688371264221841a94d702f4143472d8f5a1cb2534c461023518e604281f303f608dc03386630c721a6438a8187007e0f4a33ac06705da19a43be86d8818b001406286370f3219d2533c59b0af2172a263c4c708552996264862e8f571eac3d686c884cb099403c4a638a020022133c26d04ce01e2530c2f90c61297e1f3807894bb0d4421547098c721c241bf4a5b8b1212dc3144a598f3618ea52bc26307a216fa52ac5ef0c0d294e138828512de181a0d1c7970f4506860d0806b034529460af846309ad293e1f78422949b0d9c04183628c5702f414085df081118a631585d50c51292e2fd82b2949317642ee8626948f1774522c50f1487253c13f4a418f461c963cb8724947f177430442ff82260bfc15e46c58c9a1b142b98226947b0fc4237840a9477080c15d4a398aae1862385c70b06fd28de0658a10946b089c349c5570c21193e3278692946709c41424a3186060c1403c4a2f899618ca179c21105750bc617882f2945b12dc3134a2b894e1d7616686148c97192c3ae850e945315cc3064a27843e089c2a2820e944b14e42f64a2389421852510c4a1143f0b5430a431b85ba0c6a50eca030689286e2538a1985a6185217dc2f905f601e24dac9b50ec9285e4be8408942b10f420483ef101d284e16682bc9423129c20a4a0f92fa0a12506c50f0ebe1934505c6cf050d1a463d086909413272c1434a078aae119c3084a0589e613f40ac819e94070eac1d48610940316743184997850e1b2e4cb86ca93ff0d4421749978c92265a4fec5ef13f715cc303496792ce144a4fcc48313ef17d430449f58bb618224f2c22713ca181a4f9c78b0f4927c617b863085e70bcc03c49ef8ebe1e2c39349ed805600224f5c7550f4d27a611e815700f1279e32686ce8d2b194434a49e58f4a278e3c586c493c31e144efc7a10eb527761bd837907420d124edc3ef0811276633b86898f361a22360c7a10d8127564ea86cc93af1fbc00449d58f2e1b0a4e9c4670829259e4b3875a93a30a0c4e7c6cf139b19343af850e84fb0c5413e89cb926a1b8a35cc79b0d7127263ef88e100f1271e3e78008938b1e5c3ae49c385a218524e0c64b0e4a10324dfc64b0eba14424dec991062d26ee4c6874a9373057c08d49b787520d024dac7ad0f0526ce033837f0cca1e6c38549b18dd60c7a4d7c32d082d26b622189ab893610524d4c4431341269e2538614934b0b744d1c4af0c65268624c8414933f258c18f499d89ca266e37487538eaa1d4a4ccc4e50f3f1e7c3d0874c932f1b8c18f499592c21e124c9c98d0f0526463128987930e1eaa3b4c7970ed1263e23b817d09c926363d687aa9317045c232498982ea0c7a398c7970e61261e3d686e08da71944369498581e6260e36589818f4219fa4bfc2f70c6525f64b686d08f23120c30445e18f22178237dc067008a198c3cc86528cdb1bec323c0670c8e19b24bdc1cd04fd25e61388977838e09fa4bac5730a1525ce21f88d292e3060c18c496f92761e8a4b6c64f0e5125ae138828092d3258c18c49678f421b8a4b2c183063218244b1c6e312c31e843cf495f87d213e24aec7ad0ec9256e3cb86e492b304ac0938055020604044abc00500ce18ec3cd866492ab09c4448830110f118fe002863d8c7e18f24a9c27f12a3142c4a7c6cf129b1e2c3af494b84e209fa4a4c72b062a1bae32886ea928f0bdc18082d6928b1b8c4a1c7a10e452506035806d061524fe002837f0c7a1e54386493d89321842256c38b095924ee32586cc927317d4303493787d209ac2e84645800a191c32249358f421b2a499c197031601e2498c59f0c6124be4488897125b0ccc202492b835a0022494c49509520e32493c3cb08f613aa492c46d09621392491c25b062d) (ReplayFast.packedGroup 6 0x17ec1718a2c973b097c18b831f05ba0b8c0c1887110d218c430886330b02152c2ab84c917ae0e9427e84490386217c5ce85b697af218c1c64bd58aae2d525e9c0d301e52f4630885570dc6277c5aa4bcf863e0c5c0c182dd05c621a45178870979b145429f4bcb830605d44174b5984be215c30a82d5103e2d3e5ac8175016e0c7c37186e513be1a045a78a7710f12f2643e838c978f097c0c18b6306392d86396867c8f1b0f342de878f0f0e1e343288b60947327842db44d79472142a070c0e109ae10aa5e2c0b708ee101a5e1c03f114d2f0637f8bbf93be143a5dec5fb172d2d8e37487530dca1c043408b62977728b44404bb9805e2ede1bc8bb5865a143a5d9c801174a2cbc4a58bb18d9e25345d7c6930a152eb6367894d175e17b429c8bac975f10f45d6cb8f100d2eae23484730e252ea62fd82e3062e261c5cb4ba7965e252a5d2c7ff17470a543fe41238ff2048c1134ba1879e2e7e1e48b86973b27845464b9b8b1a190a5ccc5850e1528b62f28a2c972f178c2c48624972b14e45b44b9389a618ca5c8c1c7171f0ccc2874b8d926a25e25c5c64d15892e26341869d0b7d2e1e25984bb13652e1601c818101ed2e0e01f81fa9703081c0d54b7f84aa01441134b7d92221e844874b7b87e6101a5bcc43d114d2dde2978b75887617b25b9cb5d16e31b8c49a897696df02f41404b6d8ad22a325b5c53516d310f42f64a97807e097c54b4b67887a29725b2c5010e8d2d86380875316c12d8e0c18b61807e0f3453b836b080613aa5afc3550dbf140436f4b5d84a60c5a5adcae309c92d6605b825302ea0c7c37186e512861a0407b803f10f2112421e8883110211dc5864b5785ba18ca4e1c9c310e92d560e1850a96a7095c2df4b518b7e2a743c3434f877219b41a74b4f8bda14e44438b0b83862a0a529c53510611f7e12d85be8fb7155c28547ad94e203da3d0c52f0bd9022602883cf01111e6e0e181fa8f33211442089568f2f230c47387e512ad1e561f484fc8f2709442ad89b28f170fa42e947898c8e1d223bec30105851dde13982750c7d1dd62b288508ee7071c40d46498386192231cc1470c711dc62fa8a528ed71f9c00447558fe600223a3c7b900111cee3e380088e731f7c00447358fee002238fc7bf00111c6e3ed838c8dbf00b4004435787820d5a1a9c3c106a50d561e08354869f0ee41a7434d87720d321a5c3b906950d3e194834e869b0ca41a6434b86520d2a36ec6df0db91aa636f86a88d1f1b7c34746618dbe198232cc6df0cb10dfe3a3837e80cf1d1c03340058e8e0012388c77d0e3517a63ca85e887f71e541fd46a58f2a1a9233cc7950cf11be63ca86f88e171e6c385463b8f3618ea382c79b0e751bc63cd86f08cbb1e6c32e46638f32198a37ac7990eed1ade3cc86b68d431e6435046ed8f321bd235ac6ed0d691b1e37686c68cdf1e5c33747018f2e1c02338c7a10ce1199e3aa866681131d5404447038eaa1cd234fc7550e0919ae3c5866a8d3b1e2c3c4469b8f161daa34bc78b0e0515263d6854888bb1eb422e41ab8f5a06aa052c7ad014917a63c985e88a931dc42a446738eea1522338c7730a91117639c845c87f71c7c1fd437f8e220dfa0d5c69b035519be34e81aa8cd71a7c0d541538d2e054a052c6710149199e33980a4811319bc04440678cd6019a331c66300cd190e3338066800b190c0024639876e18e257bcaf7161528562268a148df7007c37d41db8046076a0ebc02303ad036e01080da83b3008c0ec43fb86560fea2cac3bd0b290f561db83d48b2f0ef42cb44c587761312261c3bb09850cf6193833c808b007c0224043803e010a020c01f00810d3e012834e869b00941a6434b804a0d2a1e9c3b707a50f5e1db83d681bb008406e404b804e012a1f5c3bf07d50fb61df83ec81cb00a407240e38052038a0f2c02b03c9169e1e285a683c700ac0f144d78786135a26dc3c309b513561e184d489b30f0c26c45a9878a16a2026c02700992b861208ae0826b04d45344a51878629425a6c3e500f12d2e26584f68cd319a40334a59800a296433b4b498f462d1e23a8608968b09d413981c50c7d2d0e05e896a8c7718ec00246cd8d9a155c3cb87a30c0d2d0613885f5056a09fc36486d58f5a1b524f4c09513d12cfe2648632967b043c15b4b3b92d61a2e36485e18f5a178231ec0050c7a1a2a59cc4af08552cde22f8632955f2abc1404b35805200ac1484b33955a18223b2c7ad0eca1462574c89515d1068e0d186cc9663166c3184b2f838e1fea596c54b0c612cae17a82ba9653130425e89b2964f155c5594b258b0216d234cc69900cd0d6e270835b083d1a6633187990d310c3e036806b061d2c8e2d08630964316042de4b1f87860efc27d4b1d8b12146a58dc5ef0c112c6638486ee8cd31df433441a3834627da58bc46105792c5644d88a3096e2262589c5310b3a1742588c95105052c3e14186b103e51006200850e961b0fbc2034b0b8ba2174c1d7854b07192c2622f842a960f034c21143a387520e8c1b94b05865a0dca581c2c5103d2c0655f895295ff00ac016852c95fb0bd416282bd064a044c1334afb899610aa57cc307061201e2256c38509592bde1e283bf0ba127ae0e6850a8e531ca44f5860c95eb18242ed840495e70fbc2124af180520022577c3cd0b7d2bb63d1860895d7)) (q (ReplayFast.packedGroup 6 0x33460e38286999f094c64b4ccd999626cc0b682e70631332e12682e5062d332635c8664998f097c2db8cb50c0e183418f83170be217cc23f816d047626ca662c33b0392143a661c6d312f1330613886eb0da6310c6228cb512d609fc33280ab017206dc31d4cbf81ba03d265ec55f0c0d32ee2c8862499731fb446389b2996f1f9446189b2996b0974659c17f063d32c64b08686995f00fc1b34cad807e0da2655c47f0ad61812654c32b064e1012653cbf5188e26ca652c17f17d5328e0de8558994305fc3214c9f98ee0c72387c0330e1d32762ed85fd0bfe313c3894c9b82da0c6264cc1fb034e07e264bc183063d32560ed81f8980b30140fc4c938442088c0e080588ab3159c2ac85070e2619141f980ad08111d6e3ad83d28eab140c3aa4c9191e60e32647c98d09ee12bc3134c8d85c6322e12f831689eb0f1c27a4c898de6190a470c8e10719321e597827e990b071c5354c83980215ec45a4c8187ba13e20b9c03902e603da63fc9df17a931f621c8b4a98f7094c18f4c7985ba2d7263bc2dd0c6131d6257862e98e71ddc3864c718372142a637c27304ea07146354c6d85ba2b2a635c63f169d31a601c817f01ed319e0d381da973316fc5cc83d10cc931960be831898c71bac18b4c61987e101c626cc4f1899161e31d863f0cca161c3864c5f85c62d7262ec46909c9316e010801f01e9316616882d51045315e1db83bd0b7931561c983910819093e1278237047607cc28385b698a7093c2de85bf0472141c0f94c51876e0eec2744c4f880e0e642044c4d8c821cf42434c4b8d46076a624c3f1020a11c461f845c988f0cac1938408988b05b417083189887093416f8316988305b40a780f0987f0fc42298406987b0fc423484b308b930ee1f783f314b3296406e4c39877a0eec3114c358656178260ec5fb09763072618c1b9080217825ccc5bf0b6e0f2c5cc469398461a4c2874c2f87e61782349c3390e15083610688530d2620ea592c8470719270e34d8518934b02f45f44693907a1a4c14a88388d2721243fd80bd053220fc4b586cf129a269442889c310860ccc3498508938702f44b589350dc61b444b68a7304e221141ac85390bda10f4224884b109a0fbc0c18a8908122fac568831901b2004404082df0df5269605e8299107e25ac368896d10821ef442289c3108626944268b2509ee12bc6188855099630ba618c0bd12d624d437186d112da1b244c686d504e217ec1718be9062e189c31482b502da05fc12885d715d6161422b866508120cbc3854b259862210a4e1c0bd053220fc4b586cf0d3a1b244c68847108a1efc1ac89c30bda14d44278c35109a13f41e383e5186e215457c86110c62155c5924c3785c62ef261ac0bd12d624d437186cf129a09c40c18beb15a20c64131825105c21bec0088c33839e143a618c43b185f29fc42549a5817a25ac49a86e30da21d4c0c183cd17d20c6427489a510a9270e05e8449109a060c12d8bea850b02f40e6833317f20a1228bc1cd050908364e188891202205c4508517041a30b614a886e98572f64335c9870631083605e8299116e25ac367894d041a2e4446d420d923a14e42f680bd12d61b444b68a730d9e09c447888c90fe210f4224890b12260fbc0c18c2115122e142038beb01ee036406b8473049a00cc0f681ef0cca18ec385820d0cd5145e44482950a2d2d8e12f818316c60c7a587c1c303e5145e44488a1102e23c43f8890110de02f41388299116e097c4b58beb0d921b3c49a818302da05fc396864d129a1a74371831705c60b7c323871d0f02248448980bd038e2b145c18c23161e03ac46d850f08920ce427b83d3095e132c2de890b0b2e145c5274c2984be060c5f54c278d4a076a612c5890bc6188a2d8c4e90b6218a2611c5590a1530861f88469080d307e2c285590b6d3076175862698370cb41d94c198ea61aca4e1c9c3112e21fc14a886504e2305e0df8bb104fd30560df856912a5304e4e5827e95270b8c5494c118b6e2ece16e85810c612e365c686e296332c6419e49c39766270a607c50f0ec61d84369896d0506177c53a4c0d844e088402c820b0e12196a5fec6cf129a2e3a5d9cbfd1765302e0df8a6b18131b3c4a68c07837e2a0a602c1d101a60a42601c6f30cbd3006455838c97ff227c29c889097fb071c5d88a6a97f729ac4c18a7697d325ac1718be897f31b444b68a7497ef18442ab8bf297eb008400f80f297e7071c2854bf18d6207ea5f7ca75002e0e7402c4bed837e2e0a5f5c6cb12d52fa64e5831881c303842174b5b96b603c25f3c6e1131a18a25e7c1bf132d2d3e17282e70c85270e5d989c3169e216442b8be510da2f3c43383ef17ce14e4297885f10d600fc19985e706920d9c37e87070dfe1cb44ae86eb1286277c212851f0812143c07481e9063d2f9e2f6825303862f9c224886903060c7c37189df175d2f9e42f803f17c30ccc0fd8bbf977e1ab25e7cbe10a722f3a5f0c5ed087a2f3e42f803f04a6070c54f8bce969f2d3c5f04be397820d9a4e6c9cd0e4d2d3e5d98295169d2d6654d80b708ee19fc4a18a7c969f185416a881f04a62d3a4e1cb5913862f8c5f2c29910b52f8e5ac8be1852a270a5efc5e70ede14624e1c9c310ad2d665ac8bdd90e62e7614a885896b32ecc5ac829517392f6e42f803f0f352e763248b9c97b3) (ReplayFast.packedGroup 6 0x9fa6e4c1831b8f0c6453880f49a7318ac45088a30bde34e43cfc79f0c112e7e29b852c86cb226c0c188a30bde371c44b803f112a1f244478893014e02d420a84171042119c1d48493065a1824070838d0f521e8c3d383470a821bac380875306ca332c65a8b9f09c9371e23a80bd0c122d6c3d34ce199c20daa6becd7d0e992bae05e8aea93cf279c69f4dc58ebe2aca56ccad914a9370e302879f09c1370633c80da9b53178c6d4431b8aca0c6a6dfc38308be341a6dec31f0b7e05fc1e94a8183062a026ddc0a7082936e64b0841508ce18226dbc5430b2936d64ef8cea9b6700fc1a485e70f92223c449818301ea19f433f86830e5a25744b0869715be109421383690bb612e426f83c9079e14644d9862b0a8618144504d5790e6074c0ea83cf06921f2444788931aae060c01f89571b660d9c383865101ee02e45ce4db383a607541e787c9111e224c19b89569b6312dc25c86749b5f159452a431b8892097c18d89c50a16071c5ce431b8dca1e8c3c385b70b7e16042c483c71146183423384fd0c62059c18d41df83be0a4268cc3f11a3136b61e684e881c710bc071842a9b57361c4b840e382c6038a6d4c5890a31369e4cd84e89b4b0d5c21e83549b47226c223843710022c540c184e89b43198c32d80589b3f098c18f4ce385ca16341288ce30c5136562fb8d949b3b0fbc20f4d9b86c614644ae86fc9b330b94128831c936326c43ab4d97830a0c7a6cac5f913650d3e25b8b87069e0cc41b14c6398c61ed26a8c491082918ae6a8862a9b2707345464d91846619d26b3c1c717f535563b2875897f702f45fd462b9ace2234315889b107a3554400818318f621cc14a8859107a355440086e3126a277c5fb81c7050e29ac05a8897094e20826c0c5391b01363e3178631095e0b742748d8d93360c726c5c1cd132d36261e685bc9b0f272c1404d858ad216da6c1c4451541360622685ec9aff0ebc30a4d7d9286101a6bdc183063935e614f88009aef2b1c0fd49b5936a14626bac4670c29260e143898314f135ce0e68d129ae31cbc39989df0d2e1a6c287836703d6147a3d8c5190eda1da438187b1083e176c6764d6f886e17b26b6c3ef080e35ae20f89430e5d18ae3158d67853221ca315c62b1ace225c6b4c4430bd9359e31585ed08961124400889110e60a7414a883d10b235961998c0e9ac7272c5b74d61926a2dba6afc50917f327bc2024bdd92a20a1a315cbf9112e18ac2ab8d5f0ec61b4c5ee81cd14d6355a6afc5090666224429e8b551079357605e81cd050d356e06082869aa70cb42084bf9893218545fc828913512fe624c85eb0c560b5c5fc8d5309fa17246acc54d0af9354e09b89a897f312641d583a5083604dc27e462b8c5624f444b462b911a2fe43158bdc981f02f4607462b9aa6071c6ac889f0a722244199850f0ec61d84369896d0c56355a6accc0b1aad344e68982869aaf20046aac29f10e52fe63098bf9159a22426a7c175080e26064c080f097f32dd444c8bf91a9e20025fcc33307de2fe441080b713b61cac3288ce71aa720f46a8c29d10e52fe616a8859039a2fe45354d4f889617b26a6caad0b6d352e2118b6101e13526381876c9a8f1b9418a4d4589321852548c03f03f62a4407a4d438aa218c26a0c6970ea134fe12f8b829a7b2ab418f49b7936e105269dca03068133ce679862e953f2a7c18f4d39913610dc58a84e49a6f21cc2fa88889a6b05c418c4d3383062b42556c69d0dcd27e605b8483155a27e2698c9630c0d34be21b842a848b090c12286308f5b02e44cb831f001e1eb2695c23f1a5534b605c8d1701ee19fc49a89430506006c53a4d17801e004468b4d2b835e085a132c26b04c934a62f6852f0a720d52684cd091a4f214c692c29d1111348e21d8afa9a430ccc2f383491576276c390872712ba1a5c28c85ad06c5347e49a89430c55347667386810dca262268dc16301c934662ac85089a2f285c1414d099a1224744448295181621ba68aca6b1a271b3c4a68a829a2321bc687c2951111343637c870c9a1706e42ac4d098a7614e442988db11120ccc05b829510de303e0e38c0e8cdb146c28c81d50cd92d6e539875316b519b6336834a9a0f0d042084d05892e0f7427e4b4d89ee13f42668b4c9a07122c26484f6816700cc05980f69a0315845aa4cff87ea0fdc49f4cfd884a109c1fb863f097f1c3425f864292af036406b895699f7267c3064cf98b4618c267bca5519eb26542db4cc78aca071c53586cf126a24ec34e86e30f46331a679c5810a3133c6675857319df25343d2860699db179425b862299cb181c4ca85b4986315940e38a7d8c0e25bc13f440188ea18243d189c50e4a1e741998a7d1566339420285710abe177c2eb83f308021c4c61881c90c89068e0d18b4299d715cc5aa4ce987c6112427e468f85660ad42a2810f0d1e1c4a673c0b702ea29da672c3f108de33643044b4b88762d2a671c9930b79270623a89c10c091c8e194832b064e21743918a7499c31a5c393498984be26220b4c10102d2049a66fc85f0a6a21aa4b2c47512c9337612f8a6c938327043d14cdb80ba04fa66cc7a30e4a101265bc8e7196d335e46a8351120933361298a6c829f32d46664145828a053c272414385c2050c18c4cd5847208c40f9414382860ad2669c59b0c5d2cf62ef83f31679))) (q (q (ReplayFast.packedGroup 6 0x6fc41d4e15838e09d405582829c2711b425984e49c230f342704e0d88b23832707c56913d5383631e81109c172af44fe4ab9839a15cc55c827e9c13155c49e4e07976a1042702c9af0a1d380e31b86ef0679344e0e38d1294c316945304e018a1e142c1cd833c9bff1264506c4150822029c1968a0c9bfb08bc27584e5010e05443214dfb8d4a190a6fcc231045a146a6fbc0af0501144e0e385129beb12a42bd86189be316746f84189832a062403c4a5f962637bc52f4df38af2184a6f8c4cb0c5d37be2ce862f02ca18c26f0c08300fe13a26edc3cd0df5374621b8414997b17c465e44c58e8a13123afc75f14a927d64b0894308ea27d455b4dcf95ba261c4b84dc9837a09fa5c4c46b08f21c2a130c18104c22e2407a49d38502274c3044db38a5e34e26d1c56519f524be49786e29b2f060c6abc47509c9023e22483e306f6012c047809119d213ec22f8af69a731674500852d0a02090c0f149bb8c4e26ec2724d05886e038a681c55f037224fa679c0f319ab02b405d863a973b11bc4d94b158aca2aca56cc0cb13552ae62ee860686370c6c43947cb8be62b7c3e5860895530ccc23a8aa90c19291e4f78ab2925f25846d748978ad6183244ac6090c0e0e7c235870c91231d9c4a184048803071c1998a470801223e12e8d968f97258439744b1897212c44d947c98d361c9a18dc31b173918ae4a68cea86cb12bc679431b957218ac4508299111a0a7c40083650636227a398c2e71af10d9631588a1053222343e588a30bde24bc44b829f10021f24447889306ca14bc2f684370886226444d81831a7211ac23c8dcf1b460f1c39885570ba6172c1248581063e261c67647318bde29b452a82490f3a17444c6858119d90d964978897053e20046f48891007e18ac4508299111a1f2c45187c9111e224c44e85e3112a226c0c18365086e34e444c8b1508d611e41a48dcf1ba2368c07a8d57079e1cc46ed8ad90a3d0d9649788971bd2224414f8801112a226c14c888d0306227401f862b11421f2c3e4888f1126378c126825d038e2a9405c836511320d246d98df112ae09cc13f4895925e225c6f48891053e200414c888d0886225401f81c71bce20842218aa5014e26aa44ac16702ea3414410849b1a0d1f2e4978897053e20043e5829d107a225444c84370bda378444f8de90a5e0d546814895853a20f414c888d053e200431588a1063622540b3829d107a24bc44b829f10020a64446889f1b9237a429785eb1122335444e48959bc20a7441e892f112e0a7c40087cb113e37a46e4852f0bd60d5444a88991a0710bc215828f099637bc44d4895913e37240e3852f113a24bc44b829f100237a4448803f0532223444a87cb1bce208466a81831136340c24d879515f1335601f81c70bce0d2430d87c9111e224c55280a7017237c413f87770ef637cc3b686b30ec21464285854319aa16526f9c69f135e0d9a6f8c5e70d921b44367895d14e6193428c851f01ea07ec66a81d304ba255a6f3c0b502ea2a9655282869b9324bc44b829f1002227c6f48891007e0a6444687c9111e224c2f684370886226444d8def0306379c16e824d04ba0c646e481c70dc6036449a8ded0c8537be4978897113e37a44488299111a060c30d87cb007e379c126825d1bde14bc44e8355038e37c444c8437085e10ac06984af01ea19fc34089350e9e0a1c27289d3814e274a6f8c1830f92224c6d983490bce036433a864706321e0437086e312ba277c6dbc5191b6e142a6f7c299111a24bc44b8de9112200fc6f3825d049a060c30d87c9111e224c2f684371132071c500889d1b66036433a864306321b8c49a8ded850e09fc6f5c0b90eed37a62228a249bcf0a644468183053222346f1c1c7153d340e44a84431a0a340c598838c9bc30a64446862b11420a7414f883d10020c6e12f831b112200fc5634d798cca190c31d877701560a02563c565038e2b1c562431b925e225c6bc889b053a20f414c888d0c5622846c1831b113935e614c888d053a20f412f829f100218ac4508183063e1b8c4ef8bff8aca2fca4e0c47515a524be5ff889f1bc218ac4508565125e224421e844d08922264400889b1b9a11d4394492f8c5622845ff889f0aca37841998d79087e10ec400889b017a24bc2ed89c09af32ffc44f862b1142378444c83ef125e226c22588011aca2ae614e883c925f0ccc1ac856507fa11d455c892e97ff35e46f0862b11422ffc569c0bd15a61ea43d186d30e4a2aba569c0bd147e18245b785db15a52ffe5ff80bd0c5622843e4888f112611bc23f8de311220ccc6f3872b0e4a1b4c3d182870502073c2ee87770c0e157c3864de78c5622844ed840d113211d421d889a9bcb1ddc2f04bff8a762ffa6f0cde10bd9378e31588a108ea2b3444d4de1853e200414e8bff907a18ac45081c714d61b3c4a6850b172215945ff4ddf838e144c5238cee9bbb071c0f94a17942e0a1a398c70b0e621b9418c876985ca0b9c4d947318bca1cc43b4842701b214842c986649bb718ac2af88a09b9f17bc3a587570e9a263437589611b9e33b26ecc3490bce147a6ebc55b1bad1e4e12887931366375e2f886069bab16342c289b29ba70a1c5a28280948311d45204dd18bde19f433f8681131a258437286231b9f29542a1814e9b9b0fbc05e8ab6933326643044dcb8da6) (ReplayFast.packedGroup 6 0xc94134883b014e070c2b98770822b185c5c9857b1792017408a813c8d8b044c66d86c51111336e04e8e930c2d1b1643e87c715fa222c053812f05e315cc0e68287023b24ec3d18a548227027409d87c710fa0474178811300f20bce179873a823b336c04e813f076239a44448873013a04fc66d8383009e04ec08e815d064a0924134883b0546215c4bc8e170d8a1b3a742c2470b9d336e04e8cda972715e430b460b80ce1dfa0c8c03f10f1027604e812f8546215a04ec1911d3604bc43f8e8505561ffc1548b93064a0b7405e883b0c02119c08f87c710fa21ec3e288771c2e3a84535888b0d921b4457e86d514e625b44398d37161a103420382710c160acc440839b07e20fcc2b1820716ea2da4389868f110621e40b7809c972702f423387c710fa099c1908e171d4229ac44586d112da2c345c988809d0b0aa441d853910f23594519c2ab0ffd25be43f81959aca21e20c8ce9b08ce25bc0ca8a33163606443d4824904d21ad470b883b1bd20aac43c8b830ffd28ce3e3887d11160bec598419584da064609782a910760aac19282dd1d36126c44184670f8e21f40c8879d131a065457e888b0bde28b444082bf886e34146f48e84832b1ea4369897910e506463e3887d13ee2c6c5198872825f3a6c3e3887d031204bc0ca846703220afc439827113ee1ea4369897a857f0bc410982be83233a6c4b7887f03221ffc2338ad29d43119c58d87a90da60aa470b82869d3f250c5584e9d83661cea74dce8f11113a66281873a9d2f15cc0e6860a94672bf4445496f894a124c5e4460b8bea28cc4b7860a9d2b153c15d4e938af615e45e48e91892a1852747c6131bea12542bc8bc89d1b19a433d80dc9d1733c441d4e87944a23fa62ccc59038e177413f893b0dca333a6f5c57108f2183262cc1c7117e237c3ee89f10dc6333a546c5ef197a2954304857114c311ac4d949f1926a2584143827f1bd6398a34cc1c5036e18fa0f1c52d0a0227c453081e2830f1a640c34a0b8b0a31623a8ca8f1519037e2f685390a5e0d5406f886f054e0a5407140df8bda14bc29d88530a720d5446d8e87038e222406f88171aca240421582991d160a3c45b85c70ea22534287832d082213b422f863101c11d461e384af0ea2282c053841508ce13b4489818309c53a2e4448299053e17b429d885304f614bc29c835511b63a1c157828f102e3594480842b007e071c13d8e8b141619344a681fb17e6143c1248557065a173c20b84110aa2117c64884a501993a2e21580a7016a105c20a88350752117c24d8c911a860382744c1c70c9a25345f9850f0aae0cb42e9837d04922a2a743ca25085e3a163d083549d070a744294e8188ee03041f78ad49cc317b429d82ae9a9f12443084c618aae27aa256c06d0959098601c826098b3311c62c4c3b816e353a59ec3f116791be61958c3a86b711d42f786090f3a2634676872d07de179425b841f0f461c9420287a70ea60d6c516823b149e05341de802109ca138404286430df20d341c886630e2a16241ea479384c61e4a256c02d095909861e8826098b30eec6304587877a161a28bcc590a2d37f66288dfc967b176c59e4e5f864e39825d0c3bb174137562f28e5e9b630eec6d84d17877a3752258c3bb0961255e0108956969b030c68b44bf877612fa594c3bb16512c7e58f8b4c989317fc6244b8787762e1a701c3271c0533fe1958cfe9877008461d4cb991da32e2694c1e7041902260bd80888f331ef43cc408f8a72023a5c0c02d1a5109de13b8b80987b17e461e4da5805a36921abc02d06ad0d5601683549cff0c5c18f82df030a190a73ec1af03c939ee12f81f29a9f120c6a74e798d6209fa3e4c3ef06920ccc28f87c9081139de35a81f29ceb0b2c30a4c33866e30ca739c8f7071939c62b28dde895b169c1aa83e509f613cc0cb84ac813b00fc53b80f5003202743224dc394d218621a7c34f10a6124425184ff16490d3e1e685ef0aca18146e187a30f4a1e9c25d87010d3a1d4c2da84eb0b0a16340c0834e9cdf00a4016842e86a700b41a94e6d859a1862670cce1080939ae25b8dac9cd30b4c25486169b7f34bc6df80e08f6316243d84e2d849638b2733c3cf030a13aa732c3cf09d1398e65e88949cc30cc419b893e9cbf12dc51685db083d39762f786229c5f174c71785d09cb70c043184e598c6618bc12385a7070a0e2c2a586110c260b542554e578956184228bc51710b513c627884ef013531d6396895d0a32109c2c08c749cab15a40e68b109ca710a43174e51891e11924dac9b50b69352620f8d490a312bd64a1896115e926de4db84169c9f15442d349958aca11d42db89950c0916ee2ab85ba87db0e941f64e4d868a0eac2e94d7d82fa11dc6be4e4b8aca33da724c0b71c8f120c5994e4585960af2721c46708ee287c40f49bf937e1e8a720c3771c7f0eac1a24e3d84b622ba71dc25b115938e612d88b29c6f15943af8e3485f30be44984b07895e2c1a71ac5650a1535f66be84e49c67178c58e4e3192862c32717c54b0b5138b6334868d1366043c2fe82b49c57060c53b4e2982b60392713c0b9006a03da4d0c433134138960638dd09c4727142854e2189062c3270fccd7102223ec70ecd651099386e06080b5101938662f7847c905320a41c647b18692179425b87b09a0f10cc24c8d069c2f)) (q (ReplayFast.packedGroup 6 0x1e8429a88d895d700fc57587a116fa097c6c3cd6511fd2bae57588fc96fb1e8458481e704f61dcc65f8bba9613176473c81fa885b23cc0f385e50bc6186c073890f120a244c44187a116fa2b04584803f085a32fc41784a7120a387c0704cbf8bb202d46c38988885b117c24a842d1796034c5644b0991e6220c2f289050bc6243c30d8cd716120382609c5d912ed23ce0e388f296e3241c6e888fc93bb060c2eb82f30e561c94375874f13b923ce0c188f313612bc621b87a093ff222443f84a7103d2776272861f063926c62ec8c13063d23de2ea85d9186123ce47981830bb209fc368893b0ea61b944b8861f072713941c984e891e7097412f824d030617942ec827f0da224ec53987530dca316c628897105ce187c5a7866309d219e438a83d514ee00fc0558cbe91df19e406e48eb920220d42528493192123962538491094620a2467c90b1ba2240245ec501086a2bc44ff48ab866629d2335c1830cd6296a1e0c3c10639003675e800c90fb277c70748638d4a2d3a423c2631965202e3bb8dc88faf06146cf400d801a211a3c1c25b1c9512f61a4841e878b15941d8432386460a1a0edcdfb03b50efe34c877701620a021dac2d5134d0e260c1825f136236b21c3c3ef096e35f2006c00d077e218a03bc67f00eb250c53f400d90fa003414c88aa801b23dc006807500ee097c2c48381937a2dc418b407580ee00342c4887d04be0e1c1c4838105c60c6c25e88f3053e202c03a85b70aae184c1668829037e16b203ac87d05ba0b8c18d84bd11e601d414f880b04060b9c172807704be1f5c1da878f0d8e1ad43c183c5006606fc10f856f0b5a36822b7c56f1d750f1601c83c48f0701dc12f8ac4897b01dc006858904be392a229c5ef0f061e144c689610c46114c30443c1955a16f2006c07704be22f43eb83b5078217bc7388565158e30c4555800d00221ddc0418b4e8783071c03b887d04be0e1c1c4838111e60034171831b078220a42d683c5853e202a1e0c0770b560e241c082cd13b900360e3807704be22f43eb83170dc61b9449a8a9d04fe0a1c5628ddd04e609d44de800d0c761634625407780ee202c14f887c877f0a5443e407780ee23bc45e87d7076a0efc1e285cb0b9e14ec29785390492211c47588cf007e0f0447285e7069221f414a8863038e07ec35586ad0d661cb44ae893513be1a7c28f85191c2a2fcc2878c3306d207540e9863f0a860e5467f8e5f0ef6107c25e8594878317ac1e04ed393322d162338a0c87872d1453543c187820f0c2154ed183aa07e2736c4a11cd93b3e0d6828a9d9b010c32b86429d931bac5ae4ec5858e184a03bcec500ee155c1c483810afe21f414a8ec89d9706c40f24ec990c62fcc3b186eb0da625e418d807505ba0bbc5ae88aa80eb0e1c03a82bb05860b3408d4cef99de2fca763c2e306313b1675e88469d8709644d94ec184e23afe0e689529d7b0a7443e407780ee0e240d982169d77094c0df82209d73258c52a4eb7838e2fcc75ac94f129538fe0e38a4317e527762be861287db12544c540939c7e0dcc4ee809307d93ace12d8a3891ef0f141e1862f11ed3abe7578d249d63383c0e68a429d5f0b342d584db0c26140c2be4a398ad228e47074ead889210ec1a94eab862e3aa64b189fc9d4f05340784ea590d621c42b2809d813a142a751c8ff10da20544e089109d431d7c5f94e7b9cf239ea74dc1c710d53a4e07581f89d171bac6bd437d889214d41be49918bde26446454e85866621e2734c5e510cd36a64ae898d1b5230941a38b389aff32a4058863a984f309c5a74cdb8b12392a5ddc851038e21b25c9c85310a238dc42a437586fa0dd429a8356968321b412f88389583213412f891094fb1ff442f8b83107127ee2f78a2c930721b45cb886a92eb2eec4414771850e265c49d8171030a060c37287a3100a1edc40488190ff6332c54646c5867e129420845ad816a05d44cb45a9887e11341a944db9afe184a1d8c5d50c0d0e9e01e8ac0870b24d44b08a3f05010c9624884a317910c8e05f8776861f02d44c142f3817a101a0d1c0ad16f5044e2fc84b30c4616b4270409d8b1228e2046c08d0646044c439809d0546215c13882a91c2e068c30b88891a6e09fc49d87a313f5068e43982710aae18544448d3714f904f623a81a2822b17441d285cc82271f1c43e808d05e60622046c08d1116044c04e8115027621f43e38afd10e6336c4448d3704da0c9416e80ff027a215c1508e8a827b07345a0408d8226027408a813f00b604ec136861b011a22245c983251792045c187408d8c36044c04e8115027e023409d806b027a257c27e84630876136a09ec5ef0c36044c04e8115027e016c09d826d10f61f1443b888305520c9441d82dd061e0a8c155811710ae1ffc5e48e170a8204f43da87af070a1b4c4b080b912ee1ddc44a413d8bde28b44fe88810f5237443698a6b10fd04561518cdb1112215c08a813d11150e163da87af0da625841438281112a0bc60e58776827b215c05382f0825f24ec3d189fc822b336c05387c710fa2bf4439896b0d9e25340e689751111044e09786c510e621f43e3811505f6222c2fd832105ba044c053809d04e225ac36486d5056a03fc09e805d070a0ec41d385cf0ba63a1429785a8822b044c3628873064a027443e87c704ce045444482a310ae) (ReplayFast.packedGroup 6 0x24c367893b0c9a253434e86e50d421fc447888530c56097c65a8c8b038e1c3c6ee816d1a7e380411b8c888d4329ec2da855704b6304418b45b58c2224f42538bca8b67071c69f451d8bb225ec0c183fd01261b2436886cf127625743a9894d0d3a1b9418f831904be094416e8edb0bda147414e853d17a9147642986310c66160425785b30b6a142428583cb079a006c0de8edd067a213c37785e70dda1a841a581d70a3916ce2ab85b30c22139e23384e69db7111476d829d17ab2f5443c4edb90862f564d18dac96730d4459c4b1188ce3742561c5d9158624ec4bd4ac38baa1e8c3434929997a26ca315cb111239024e04985d9158621544bb89290d9e18ac490492981263b6c48a85d912ee1b3c4a68bd51206024c585892897ab2f5449e4edb81263b6c76fcac310a93b6e04985d912ee24ec44586e50532333c45c4ddb8532222a23ec5d508f924a66b2891f159e2372006c00d1251297e0068a5e831300340c44265801a09921c6c00d071927a600689e895f3003457c4a31801a28c217dc00d05f52bf60068afc84cf00341334079801a01e2499c00d126536663098d3b8aae38fa588c25f038e26c2573c91b0a021cd2571c0bd1621291e05e8a88948303344db497d92fa22aa4eec0f115c636b208ecd3b0821024e08e80930bca220421b887f087a0a165738878823b0a7408e414f92da22aa08ec093029e17942eb85d9109610dc21e82851091024e0a785e50bc636644428881107614dc5ba811d1b3221fc05e85d70baa220c0498a411111024e08e8d9910fe220c2f18885029e20ec29b85e5110221ec2eb87a10552221c43a818313ba269423384770636207c16686190aae024c52388788d97096c3658b6e81270d440494d998bc636640a78ee0850b0a144214a47948e22aa6ccc5e5029e3b6c5b5811d053a21244218ae78bae176414249dd8bae0bcc392874f0e56194437580bd029e17640c18d991512277469680f709d605141318dda823b178c08e8885069f140439d411d829e178c770814f023a0a743d08850823b04740a7883b0bc637ec442411d8bc6053c770811d08ce053c2ea85d9053a0d3c24c849b10a6206c05a8ae6869f0a742f1814f0bca3b6c76f811d08ce053c2f1884510821ef41a7884c823b178c0a7811d110a20ec6fdc5370bd904762f1814f1dc23b9407385e3029e179476d8dd11dc60d640538dfb0bb217b429b88530aca04741404ee58bc6053c77085e30bca053c76d84110c36039c771835906820e0c07085250bd93b8e76f888510f20d440714edf9dbe3b8614e884e9dbf0a7445e88429dbb14dc29a88429db7212c6b7c29d11012bc62ec828313a318ac36748f38bb21044479841492df10dc2ec8dd1082223ce053832d13a1053e4b7814f0bca178c76b8d6f15e223cc2978e798532221a578c8af15e222d26fdcdfb082135be4b7814f0bc63b5c73c803f038e361a479cd6f11e53b5e4428ed5853222ca73ccd831cdb229c6e5c29910f1361e12b8b0899af25844e9496f92de32fe65f8763161532fe0e385d91b952c462ec81c70aca2c424b7c14f0bca178c4b788b3115e22b465f843d1aca229a65fc7a1116925be2f18b7d0bca0a644b74bb9838e175c2ec80bd1aca0a0c46d88d50da225b455b496f91022dac4b74b7d853222124eccd8711b123ce14c8880885b028408789d901b9053e479814f088610b449d8c12885b053c21687a316362bb62338a8b838e2832479c14f085a23cc2f285d50bb2241421b8a53838e09fc50685999276119c576414f94a623cc0a78d6511f5053e5458a53007e10b42ec81c711ee359413f895111be1f7445f88ff161224ec2ab855f0ae214bc12486e5029e17342e984510b320f744704a8b94a6178c6b288fc94a710b447985e314a6243c46b8acf11ee245a529c42d11e6179430d85d9038e23dc13f893b0dca1e8c52a8cbd0ae2294c48287e51186239c44188d519ae053c21e845101c1294e58d85e514a623043f088e31212234c0a78de908de23e2529cb770d61275e1a8808e8d6314044eb442d91e617942f185d9085a2a2c485891914a6037c48e825f038e233c14186b10d9e236c326894d06a214d45dc8ac4919f029c05e88ce951710b42f185e515162df42ec81c717620a0a5bec0a7017a2dc2545c8f303ce179407385d91cf23b543d0841116fa23ec56080bd1c3e071c6b2828311aa1b3c29a83790c9a2a2a5bece790bca23cc76a8ed708221e845b58b7c8d63176414186b11a7d2df62f185d9038e3b645be88d1017a32fc14188250d9e24ec4a686e50a1632342ab8e6d06353b660e3803f1aca23fc12f8b089daf1e842f2890904be17b429a81c711a600fc5844ed59b923b5273cc8f31cf23b5c6e4c43b1b913b5e2f28ed5920a110c2248ebd91f235944694e79865a17943d08e79121217b429a81c70a1e234c547ca8f1a7d39e619685d91cf202f40e389d09cf31e8419688f319222dac6fd88ff11a2097c01f81c7177e2b126fdca031a0d3246280876a885b10b447985e5192224146e4c437087a23ec6b288d49923119c2eb85d9088610ec47c80bd15a9294e489843b121510b62f285e3085a294c485891901be247465f8835093e123c27f8c9095d7037c48e4a5388ce126425085e30bda2bac5be8cbf14a620925bec5ed16fa235c567891696fb)))) (q (q (q (ReplayFast.packedGroup 6 0x175c2ec8aed017a2dbc56a86d10d9e119c4b6894d11ca35940e388a7089222c455b8baf116d239657680df0bae02f42ec8b6f12761b94367864d0d921cb456a85eb0a3a024c07388e50c0211d45718bf71c0216741a38ead1c3e10740e38bb906da172c2e88249193e18bc257842101a603ac0f881d109fe0a4418484d5070615fa5fbc0e704f63a8c22489d891cb037c2f5851d01262fdc75684491c0223925fbc5d70bb22bb405e80df15aa119c5b786cf129a24ec3728bf70da229cc634896d14ea313c62389e30bd6024c13d8c311226244447381c70676184430a8dc9140216746f7862f0aae0c044a384d50636094c08f8451181930c605e85d916de175c49d86e50d9e253456a846704f6060c6188e010b3a31841b68e5306a531862ce85d10492327a618c91d17762eba5fbc0df0a3a16ac12f8c9717ee11244724bf797ee244a576c29901be17ac28e8093115a2bb447b88ff1c023ab45dacc5911f52bb62ec851d038e09fc49d86e5053222b406f85eb0126039c57688ff1c021674500802d1d5a18bc16e830711f610a40c1844f062a092452f4aed8bb214740e3827f12761b9414c88ad01be16ac12f88e5192e112447d4ac384b6325a520c8fd0bce23e2115c43d0892318206fc0df1076039c13d80df055e0c442f6851d0bb221fc5b78d65038e1b3c736894d0a72142c2b48aec81bf17b428e85d70bb20a6406f88ad107e2dbc36886cf12da25346b281c7114e142c29c855715da23dc56188b681bf17b428e80930bae17542ec80df108a212405e8b6f0d921b4449d86d512da1b943d188ab1dba210c6d3853910a20bcc42684cb15f600b41b784f309f6119c0b3840b067208ac30488528457369c26587bd108221142ea85d9145e18bc16e8301060e2be418d85a700f6128415982b50a82206c18a822b020204144d942f38bb22dbc49d86e50da229cc05e85d7030634cc5448d2d06321f5c18f814d045e1bea06fc5ed0a3a024c073827b176a037c30088f705e629041aa8af115f62ee2578cd651dd1290630085391d463b8c57d802d099628bc31784ad15f10bce47f853906aa316447e88fb0bce2bec47c40df8bae176465f8c3116de1b44367896d129a2bc406f82f314812bc62ec8b6f0da225b42eb891d15e238fa618c51d1d0e2f5646881c71dc11a860e3850b0aae18443504bb58a3a17542ec852f0a6a276461888e495e3155c561c61105e7119c17948e59db2175c2ec88d111b602f45b781c70d9e2b544a68467175d147628e88e5053a0aa443a48e58a3a024c2ec8ac30bd610dc22283531cda25bc609803f038e09fc367864d129a07dc28581d10a5a1674472856515d9239628e8ac3086e304c2228e6d12de071c2ec827f0d9e2534285855709fe2bc45ea8889061e23943084af1812614745618437182617ac22283531cda25bc01f81c70bb209fc367864d03ee0744296859d16120a6412b88b4958714744b78ac30bb232fc6c381c715e209fc05386cf082e25345da4d878a3a304c2f6809301ce09ec6c380e306aa14e44434d8798260a6476d88b51bd23b9a66bc4a31801304e6098299191330444424c13915e179c4594ac38bda14742978ac315db39e445a4ac38bda14d428e8e6d12de00fc0e38d8712dd29864588a538532220a4b7c83f0b930a6441d451d81262b0c2e485eb086e11141a9851d053a32244438c11110a28042ce82dd173e18bc0fe84af0ba20f1c3ed451d8b92111422184370bd62b0c28e80930baa17644b78da71dd2318401f8183038e09fc4d886d10d9e24ec4a8825d049a29cc3a9894d0dca1e8c2b8855f18b603d4628850f06321824193814d14c125be18880e704f60abc1a985d51c0223b446387ed10a2244448488d9030600fc5dd8c1313e226c449d89510cfe097412687a30ae2157c07a860901b211ac65c45c995860c44073827b12de0a742e4496f958614740498aed12de37a41aa8a531b4e10bc2158cd701a612bc265867f0e9a21340c180f109ca2c460538b1094a7294c28e45998baa17640e3859894a717542ec8a529dd3235c2f388d292df09ec2ea85d917763b8c2ccc27f0b3225ba576c5ed1586147413d85d50bb214bc4288bbb04fe24ec3d18aed0c112b0e561851c99af17542ec8cd697671b3c49d869d0dca16f45d9831699af24d466b4ee786aa18ae315842f051e18c2772c49102393b8e48b85e712113b8601f8253161139861478ada9b4f213c2f3884a98c3243c2f389048b6b126408e451d8622024c073827b0a3a16d414e85c90bd610dc4438c11110a28042ce8def05ba2bfc3178265095e17441e38bd50fb7060c6d383188b93398444345b58a3a0c4404980e704f60abc76d8c610b6a17ac21b8443088a0d4c48889050bce380448745b5812609ec2ec897b0bda039c367893b129a1b943ed862b0c620b7418c831702ce05d42da85c90af2239427e825310991f6e4888bbb0fb624f276dc91d1bd2037c2f5843712160d4c2f389191c0328042ce828d0a59037e2f680df0a5e1a86350890a98c3060c04985d912f61b44367893b0ea62534372831905ba18cc25784e508ce290663086108c5717b46f485c10c22129c520451d81261474315829d19132f542f685370a7a0d54441888515f630462f3888097ab110c441462b8bb218ac4bd46a18bce2462315c5ab07fa) (ReplayFast.packedGroup 6 0x2b6a28ec5cb11ee2bc421f8aeb0b9623dc21f827b0bb2147449d827f0f422eea28ec43f0f461e842ea8c86878b23cc0458b4915e2172c47b843f0bb216ac28e885310861dd41e287a90f461b4c4e282810a12029c1968333082e212228ec8f301162d245788515038e2d240458c6d04be23cc47b841d0c36176413f8b090d9e007c01e864d03e6176413f893b0dca1b3c34e89b118ae0c5c0a382370a3911f60be899f08f92bc62e588f7087e1e84358883b11ee17645d981c704fe1b3c4a6850b0aae184444184cb0c5e123424e8af09767176443c8bb312ed320e2ea8b469693022c41d88f311ee172c21f8875038e176413f86cf0d3a0d642f68539148a221c641825f00462c24008825f038e315c5a44c8788fa1824419846708ea389447f4c838bb2071c73d48f78b9620ec47b844d088e21e4643887e91ef20ec6448c8310f20d4c6d984ff110e23dc2ec81c7148a09fc19986cf10fe25342858557197f18446a78bb499072a8464448f791ee22222e5c0930ffd02662e580990b992d2612f8b09148a176413f893b0dca1b3c34e864d012626c4645807f028e093c766462b80fe07e2045c29d011502565038508811723cc045862b01292bee21d8b8115f518ae315843b0996024c2ec8b75053e28bc3fd880315f60b745c0835506de205427d825f165e059c13f8a1593960c52315c43b09962dd4317852715f502560498c8311e6022c14f862b142a0252315c29f01262cbc3154a158a5e2b3c1a98e008c57024c2ec827f0d9e25342cc8807171e142c704880c8b3314d4566408b91e6022c65f862b053e024c2ea85d90ff6204440b8b2f04fe166449d8b49101918ae65f809304f6176414f87fb165e285471f8a450ad2205429c8355100e0ccc4068437053e18aa65fc09319070a7c366c80f0bce204a045c0930d9a23cc045852f0a6a320a045c08b142b024c2ec8b690bda0a7c21b8b2f197e201a045ca15011614d429788f319070a7c6414c87838e0ccc522c5d91489320e04985d90ff6204440a8b2f100e09fc5d9c25f079a2eca045c08b142b024c366c29f1005022e4798a150116024c2ea85d90bda0a7c7008817165e0d4c1b6827f0d9a14c2023c04700f12856479808b142931b642188f711b52d3667a860694bf097c6c44a15853e025604987fb1906205a045c09304f6175c2ec85ed053e20244028811101e2d3440a859d140238046f78aff0c5e0c04183835306da01e426a831b14be1114298807b012a022c228845f08c609244068557165e185416b8e8104fe04e436886cf014e25b44f18a15189e0cec6064b4d81260a7c40887fb0bda176412f8b4d100e0f345d98c86969b024c3fd825f0f6e20242eb85d906b211144068b2f04fe26c458486cf127605c40c28b4d0c9a1b940218ddd1916194c11b866291e723cc636492d8bae24b2636c34f18c3222c2f188849863222c2f2888091e70a7447941f1862e31b40f84bfd8a02271a479c8f30126176414f87fb103230c440b85e5101e2dac4038b2f04fe16645fe48f398c2024c2ec829f103230c42f2880f16d6201c59788f3197f09fc5fecbfd1019320e47b881498c3024c2ec829f103230c42f2880f16d6201c63087a1086e20345978c8298c3024c61888190bca203c5b58807100620443fd85d9102a097c597827f0d9e24ec34e86e518c1327e66c8b1a99070ccc5224c619b12187464540df81be178c2f28906986320642f188129807300c19e4c178a8226ca609c6eb12452fde0a8867497ab12542548bc8885b05242164bb9899e0e325dac4a307192ebe18082908d8b0cfc1c64435886a1b1221cc43909f523ce24c843311e52bc62d0838c95db06940044ae38b360e3255bce5b063514c62ce85310b9529be45a85791905290657c86330c62134c4e8c59f00f112b6256807892df22ac46c48e58d42236a0cac19511b91a866b289008bd327444bb45378a96395a142c8dd0a7a21520cac19510a9090e47d84a1105508ae367855714dd037e06f891a832b359448140df8bce2432049c0df053a06542eb80bd0bb22dbc368896d01262adc11585368127037c14e8093045617642f48194845714f411585ec8127037c14e8093055217640ca8b6f12761b942eb86d112da2f1405e8ad508ce090c14245e996de1b444b685378bae22ac43c451d8bd2190a179c5371109090e29e8b690bda3044444881f110a185416688751586221c2ce8a011bde2bfc132830b1626090c1b68b9e832b037c14e82f2829f12541c640df81ce09ec0a782af062225bc2eb85d90a3a02f45b786d112da037c55b86a081bf14740a780df04560652350c51d017a17645b786d112da175c56a846701ce09ec0a782af178a222450c881e8a3b053c179c51d10fd08ae2248882829f037c2f5851d0bae1764179822b1092369c5b78b690da2053c421422b85e60a6406f85eb0a3a08ac4568c1316d23594736422b85e6037c2f586a10c0223944e0822b15e22dd45dc48e58a3a29045ba8bb48d430bcc06f88e50d4210ec2248af08d43175c47285d916de1b3c4a680bd15aa119c3508c1717711a8621e86a091cb17ac28e8a4116d22f52179c29901be17ac28e80930bae1764472883f108a21245b786d1127625b437288ab10861124426818305e62144700859d14020db416e85d104920c52472c29901be)) (q (ReplayFast.packedGroup 6 0xa7c00187c510ee21ec4448e19103d000e160809f07fa0a7c073811f018a0b8c17382e511123aa443d88770f8a000c63d893b030a0d6e3d18a8c818b031404f80c705820d6c14f8889110217bc4fd8db90f5d031604f80c7023e0b041fe829f01ce37442338e9905c60b9c17288890bde18243d486eb0da6000e43d88770f8a385c4bb8003018a0a1a74cc09f018e3744160829f08ce22247648b1a85830a7c74c883a82370aec08d82c09e3f0eac2be4f1d8dc226344ba4e99854e0a7c42b829f06b6027c0e38a0d1d320c9204fc09f1abd29be16686150c261254537409f853e027c41d4f1b8c52189c2fc8d168b6316c418e4b7b81622dea78cc7531e2f2a5442f409f813e0a7c78b887e8237057408d466d8b12097c25b84bb063a0f0437083cd07a225743364f17853e33647864be784be16245f3831c9cfb185426d8613092a15e44704d7f90d61e8443647659bea185430984950af22f5a04fc29f10fe207c6bf829f013e3c3444484750bde21ec43b87c50c121ea43758ccb0ec90efe2f784750c121ea43758ccb0da6190c1df8c6c813f0a9c42b84b3013e39f443d88770f8a0ac41668e8f110e097c5ae8ed916e60e0437180c304e61ddc2c685850d821aee35d870d041e15ba6bfc29f1e2e35fc786809f838e3c241668e8f110e21ec43b87c5013e1d8c7074e8f9d1e185278bcd871e1935fe786888908ea17bc17282e710f621dc3e2860913321e8c0c28725169e199463681b7038a1a643bb8d7f1e2b0fcc56a4f13896e263a788c08309d52ed62488bb486b7111c1ad4f0f84be36346d6435b96120a7c43a835b053e10fc40f887f110212dc1f78b911e1b0a9c42b435b888e0d6a764cec90f51027e37586d318f609fc1438185013d357e14f887497f3184c30a855708ce2fe4289435b86b62c2614f88828277045c09d435b853e10fc22682a710ea2c24424884b10720fbc1ad88531abe0b3418d81cd0bf63bda6afcd5f10852c2643f8f0d1e12215c440887906b612dc4448b09059a1d3430a861308ce2f547088579110d357e19983ef0c2a184c23385571abd3c3642b887916121b8c5ae4f0b8a8e2e1a784c2e310e52e265c486649b830e9c2584019850e09fc287850b04e609d400c8dc0818b09cc13a80c49e0f17d477b4eb38b123aca782c48300261ea458d4ef784e23bda4a9c5dd12a53c0e67888b69e030c6437086e3131a24d4524827e9dff097c5d44cd78922335a77ec14d08453bee0ef89c69c333864191c7a900271bac3698322800706fc1298c7b030a199435c80030f5227f2001c0030da61b1c00982869db306fc5048b5c9bef21645ec8866864705e419182751bed05e6665817906323b6418f4eeb872624944d9425584aa3baa62fc6eb18bd3a1e4b5888c944f0d241ea40138026289a6e0c39b1c0531760be8c868ecb17bc23a86090f521bac0df8c7b030a31b233bc4b318b911ee55786e282f7382476341298b121d9206dc1bb039618fa029c17d096e0d2402987b50f661bac381875306323a1c213841f02f63702029c17d096e0d2477d842715be107c6ea85db07ee0b9c1728ced01b6163c33b867b0d121c2c334811108f6014c1c981290d2a1d5a77dc17d096e1cdc39686eb0e960c647438e1302f60e4c17289b31b2a163c6764ef987de0d246b8841e968f17bc5a34ef78d16252a77ac91115822ea2779c579029d3bc64328d71866635c2777c333039a143a4c3c9871d8d3bb65f4831a955f24d44a18aae9b0f094c6c34e7d85fa0c6a11fc23f1cf937061fb8dc1169d3bae6f081fa9dd30ca419588c1096e107a773c5fb04e21782218c35508613b8e03f81869dbb12a47394edb9dba3b6a023c021004a109a013c027008d3b862bd8bd69dbb0a440d782ba8277125409d4edb85220aec11f81e49ccb11dc0608b0c82f705ec7324ed984ba2d3a0bcc16b02f2190a191c699064500f612e803d15893b36272839308d21c2a743c2e71a6939ee25b8d9c9cf3263439683291baa2302579c021004a2bcc3f04e6d839a0c8e191827e9cd3094c0df82269caf05c42724a17838e0ccc50b4c6b896e31aa712c5ef19e2213270fcc8d1c13272c4a54bab8b0a2eaa6e4c9091b132e346464d87862e1b84371898d126a29244bb4d4f82fa094c0df831f132e1b8437186e9017e263449a875312ee13a45248777079e2d3a635c3ef1721027e04f8273018631aa66cc17d0182321e1298bce85fb06fc17e4c6d8bde11d430487a90da61e744c6827f050e027c13980c30c7618fc3328b4f09762b7217ec94b1396317a0f0c1e105fa0a423c6c1830baa11d44b2861f133118760c1808b107221b45a08bc70c3a1e325ffc9030bca23e25fec8dd0bca234a5d9c08b1cd221c2020c367149a01021b7c36f0c652e460608d7c9693016c09f4b0993be2e42578c4ff07192b6e20a846709c9291627f8bd483b7008c0ed49b187ce2c4a1b7c4d300f1024e27d836f06a9022e04580930b9523de48f85e5121123ce48a85e512091d7e5ff85650ebd176649085e51215172e155851d85321ffa1e2c4cf0c5d022e1e2808b01260ab43ff43c5811623cc2e588f716920f1443c8355107610fc0e38a45065a0ccc43f842f01f2105a1e2cbfd169223cc04583c50b9623dc21f851d0f4210fc13d88d91776244452284cb065a0ccc47f841701f2) (ReplayFast.packedGroup 6 0xe025ceccbd1d85296662c890086b717bc6f68b4f196a1b8c4b08e62846324ec1ad414f8276053c5ce89130462220c52c888314d624ec3728c6d196a0a744264c6d92761e8c58d846f14aa0e7c17282e7197a32da118c0bd18da2dbc1398a6b0bde1f9446188e705e2072c569846f08fe1c3465e879d0f522634375865115ba189418c8317188208c40bf8d7898db17bc364893b131a1b943d1862506320c5c52a8b1b046205fc0b6839f0a8611bc65b4c6b8bde1b2449d898d0dca1e8c3128319199632d452a8b1b02da19941cf854308de1c2a5cec13b029e27044448e83017a060c6434b7b806603da0a7c0031022205c5bd82e705ca1ffc14e847516361ea437587b7100a20243fd888f029d2dee23a8b1b0f4e1d4c3d187250f521bac3ce898d0bde1edc402880915ba189425d831716f636341188c6d1cda19925b9c3bf036e071458c8a550f521bac3698cb51af12c6605e856b0ab61cfc3718cb51af226cc49d846f0f462c6a39fc935070a0a042378c72877f17bc05e8a6b132e24ec0bf87a3163632ac6eb8b9c829f31b40e283be8277000c09d880d11f6060c0a788ff0e7e0c6c470cec70dc624d444dc1cd12951cfe47d8487105602d40c18c870d75121e1668e7c829f04ec001880d029e121c1668e3b1056226c2d6414f8276000c0a7882b101a38ec39f489b838e1aee424856f853a21fa244c66d17cd0bfe37487530dc226341c9848909c9084e2fc850f0a16159c58c414f8276000c4068e3b029e0b7417182e705ca21fc18d82ff057a0aec08b8381040623ec56186e30d82047c0c188df0fba06fc6438ebb0ade087c05c85571b42186403d84a91392084c470414f8276053c243c31b10fe0a7417e8848829f04ec43f82b1000604ec406814f07030a74424414f91f62b0c37189350d8238ec46f88bf0fba06fc1c085850b1a2dcc6c38ded04e612cc35d413b800604ec2438811113602f40a78bcb11060a74643884c987b094c5cdc1bf14120c52505c3f107e6043a44dc25b0d960c6c166882f0e7f07342d646cb96860b8c49d86e51245121e001813b0d9620440a78bcb17360b74171831b0c2a136c61e414f9222047c0a7889b05c609c42fd8811017a073414386c90daa0ad452582050e7e121c426473f853a220a243c0bd039a0a1c49d86e50da225b453987e511ce18041298d6518d20c5446a816d0a72191c5b4873f120a0fbc5868457989e115c24346cb800604ec4088a0b05ba0b8c18d82bd01fe0b9417380bd04b631ac4178bcb0b5a1b2c18f81bb039609d437187970d2201440924c6b84b60b8c18d82dd11060af408b82bb04061f9446188e71db21b8c18f817f169e0bc436789e318d60e34254829d0c3221342ab8eba98d7155415d42f196de0bc45354a0b800604ec4088a0b17962e6e18c88830dc624d45358a59853a071c4264a0b823e180405e825b12461b84371898d126a250c5b785df1492282c4de413b800604ec05e8183134a0c6c52c82e71aea0b3476c86e30cfe1d3418f8f21151203dc6288081169e19e4635881f190e2e6a6baca5905ce04ec0c180bd000635d455786e30cfe1d3418f8f211bf93b6649a8d5c98d731ac23b8f24987b2c5c25545bb87a2378427584670c4216ec30c4b9b853a206a52cc13b0006060c05e83191b561b8437186e50bba177c1398275131a24d44a18681145a189c53a8a6b06563c8454484bb003629625a4c473079613aa2aec4bb1a2d04ee001813b0ffe0b8c18d855d059a2d222aec7ff0aba2d263fc8e1b02fa321c5cd455d8ffe0b8c18d8185102a2e6c3ff82dd057a045c17f811f01fe0aec10187b7100a202413d855d018603443a38c87000e08541088167001a0e345a480788abb06fc12d8ed90fae1b843718c3d0d8224d4110856f04fe15746394ed9837e096c17282e7169e1ddc4bb86cf13c6087c2b78da08277000c76c87f902760b34795413b800604ec795c80105fa2eaa779c29d0ffd3b6670d8ed917571ffc5cdc29d0ff504ee001813b0ff2386c23b847b18c904ee0c2881512461b8c49a825b0f6e2014404813b155e0a04143827304ea26f40e58645175506166fa86151de6184a09dc1cd0186029c3db880510123cac0b38171030a04ec5cd88150c2637d41604b9b84b6248c371893504fe1ddc5cd89bc9e571edc40283191e021b8c37484b3126a250c3a9827f0bbe1ddc30a88051012119c254849509d610141c683910a821c32338cd951366345c3384e9f926a3a7a794c6e1131a29222d8c67d0d022634372874f0b613c9e31d8655008937f654484e51bfa12dc33c8f2581ba3c8e13a8db88b231a643bb827e89133c8c244873d0c8217dc3138625097616443344f238bf212cc313432b86560c9c45f8a7510093c8601087dd148e1eda001c29f0006222a0b5c16b1c313b262bd82c0829f0b3430a8ec909b6053a78ac25b17513b266f98910825f04bc4bd47558eaa23aa754c2631c313a66442888711021ec443c4e6d8396395e0dd863a9c3339b432147df8ad20f343ef4e118976395a6dcc0b11e2936360c2831d010e13aa546c25b1b1a2a524cdc99b131d1eae4a587ab17b128e61de83bb0c5104ee166813a80070ab400149fb8b1228e2001c29f0006220a160c5790719000e14f800310e9031625b8e1080070a7c41d8003013f0a7c78640038582))) (q (q (ReplayFast.packedGroup 6 0x347c19a8ba4954f2a9c07847319072213c428858910a617bc42288410f7a186c3ba8b9319ee29540e781bd04c609443ce87a9131a1b4c3988b96974b25846eb873e974324bc5ae4b9d90da02f42f788c711da1fb45dd82871276254463586e50f46157c2b882e505ce32d4304846f19712e662f78cf096f7097c1754b19877e07140db8b1892c7258c3c8486384be332c645831f05ce061a0ebc86303ad2d1e4a88403050d2ce624e8610960b27f42b98dc495db096c6c24ab1838608824dfc9fd0ae6070c4df4a9587de12f252ec46f0c1113d62de84af08ce13d2175c1c305d528ee51d8220907b20f4164881a83eb070c6808c7103ea0884107801f199129661258b9c8f3f05fc33240878c360c441fe810f010e05ce5228868810f0c4430d83fd021e021c3cf8172813b0a7441c4087813a021a3cfc1c3010d19e63a98c50813b0a9414a81c31075021e30d831107fa021c04e420980423a32043c61b06220ff452e879f08ea17bc0c18a9509d608240438a588413365c25b8475030613ac62882e705ca17bc30487a90f461bac32886c70e4a325c62d8ca90346094c5a786650cae19e406e8a8901ea02dc05d8cd5008a0f245d082610ac608241124a958e9a25845a34a598c12258c64b479f8c360c441fe8a5914b90276087809d1a1e1e7a53ec0bb16f52976087809d0f3e000c141479f94ba215c00187fd053a21bc23a85ef0f3e20e4437847516361ea43d186510e4a068c53e86eb196929f66cb84b705ca0b9c430885d0f821f0c5a786650cf203745448aed19a92976001886f0bde25943fe499588ea17bc2b28605132a1e9c31087531b2d29662f78964829f080c110409d829e0274522c2951105122601f88d48677313455a414f813a0cec24482cb063626ec23b80b705c6053a4ddc2d511df0a5440f414f8306053a244c33b013a122416e82e3063619c615d82951d3912260c18489016e11dc0a7cc650ce2053a3b2c2a5107519b614a883a829f1ba43a981830cda053a244c2950912135e4438e8f103d12260c1825b063a1b943408c5b0dc2263451c86e313be0a9414a881f107612244428a4509ad19c637286e90d021d4c78880f68cdb12ec70889bb0e9a0e1e4a18ab4829f13ac33b86e10dc61b944c689430d02316c51c80f7081a2ad462a8327029d09860058da0829f0d840a7826087030c9c288426187aa1c5c38a870b0cc617dc65d41e184a61e6a04ec10f013a05ce41c815b853a215a04ec33b021e21a40c188610f82079c04e815b168221b418f8b630dc21b8c37286e9131a1a44340875303c20b3440e80b708ee05cc7898a890702049c7088b4f014223ba0f0c85f063637dc2fd82e3087a260c59c862682b7060c0ad881d016e0784673885f172a0e1c43341e18d021b9463d415b859a0c6c12982e316ba1b84372898d153a37dc5ca8bda813b0cec0f3810f10d2060c00181e1103a02dc23b8261168221b4336838105ba0b8c42b831b057a29441c38867087a297415e886b1db602740ad85571b850e06087838110d1098605b838716b2219c5ca885e83c30cec0f3810f10d2218442e87c10eca2d0443681e108ce11cc2348a5905ba0b8c17382e510ae0c6c30c85571d2a0aec1018d2b0522034c1308b990ce21e1252cc86d03ce2d040c188610f8235ec5e386e10dca217c396898d153a12244358cdf14b207cc0e8852d0b020f0426f862894b30d1c1a88e7b10cd0786001810f10d20cec0c181e70eca19b44368b4107020b7417188570636284c15d8a510ad202744358b671c5213fc0ef81e1042d19b64368b4110be29f460c8a94870321b40f38b410306218442e87c11af62f1c37086e30dd2217c4c689430ea619dc27584e5078e0f2c1e884b70cda053c433886b19be176c21e8351160a101219dc003021e2e92175c56901390a0e14a87fe827700bc6bb410f827622b4087828285d314f45b44283800622c440189c1116d043e087813b14b1043e09d810f080d044e3ae8822821f04ec08988b5021e180400188b1115a200c05e87cd11520e04411833b111a09c417482eb05061b44539896d0ea62e1432386430e3a19e4558846708e6200c5c288b51a52059c53b88a707aa2e5427484b7115d2ac605e8db9161a037445780f3172a2f0a1c0c8b5017a11dc74f867f14f2229c5ca8a6b115e1b444b68b0c8677044c09d8a6e822704ec20380030276200c45688b114d61b3c4a686d114e6044c23b882308d2119c08780bd0f9a22944548b850702223417482eb0d261992127c5850e19044e09d810f115a101c0018803116202f474f867f170a1ebc3c2874d0d5a1f3445288a91aca303c453833b0672093c558872b0e4e1b4c4a6828318461ddc28581130e192ac605e87cd114a22a46108ab1161a1b4436788af129a10f43498b5b02de1992087c13b14b2043a5bcc6590e3929660e38406821f04ec0018803116222b453586c90da21b544c6810f080f157441f410f94e602f43e688a5170a043c233847708e6208c3ae888d0bf609c452586270c4a08d4785410f817a29cc5c2896d18421f34454840703462c342ef85db115e189c31284bb14b2208c5bc888d056a292c08782350d1219925bcc2cd1b312966539817714f22de45ad455d853a21d21c0c2cd09ad053e312855d0c4d04ee001813b029e203447d887f14b2) (ReplayFast.packedGroup 6 0x239407e80e7125e2c645df831b0bf60b8c1388b430d921b3c0e386d5186a253470f8a4b0fda23b471f85451dee331428783f107e60ce438982070c892efe043810d163203f405e88e508922a84073892f07462efc4198175190d2efe04383a316f709ec12f8b7b1d3616b44184b19821a021c472844901fa039c497835916320c6c043844915420d645d08295110e3bfc44240fd810e239422483fd177e03f44974bbf821a021c472844915420d645f0831b177e071c70f8bda977f0c6c2248aa106b22efc5d04be187462c641298be110660bac4184be1837e030414386cf129a383c5edc81517a70a7c4434bbf977e3bfc5a34bbf854e204a5d0c86d1dfe2c025a3c2a710292c661d18b190a9f185430984db091a15f42a7811a96330b2c4368b4105d62c0666f85ec91cb2c6458088e517420c6c5a381c714d61b2436a85fb05c609c415982b50fa6233405e8c3d040a05b40bf86690d1a282c77b4b47968e23925d0cb19010e043447283a3104a2d1e0ba88e5160202f46434b1991ca35945804b05894208324f3c3fd13b207344f34b0191ca2c0401f825303862f8204ac3330746207405b8ce70cfe250c4ef809508192c0642f89cf852a21e24dfc9bf052a273c443446185ba3c2472282bb0c2a184c26d84610a9e2f224e7cd1d1442207a4dfc86d168200fc073860107fa347440e84a10eba08340b381c3153d01de03b8ce691cb021c08681b711ca0a7c43c81c70666143c3b186d3050e252c060831b0746207a472c1b7100e021c08683fd165e0ccc4e782871296386c472831a93270b2c309861509b615e4246838c91cb0e8c3fc41b7836e3c343ff43a389421d72086c087021a264c49789bf0746264c40b885307fa23924dfc3a31a21264e0c983a3810e04345cc8acf132503f65c083e3089214e41b9837b01fa0d141d18ce8937b1e743d4898d0dd62b7465a8ccb0982190a0f8c03f017a29ac5fd86d10d9e24ec1898a730c9a1b940f8464b8bde182432587a293272c14421492f88922e040474929863224a40b3848f19d107ae37086e312ba277c28f81eb0a1d24a61f18539062e0c64124816715ee33a23ccc6b504a61c3c3c1c6eb0ca21ad465a8c990cca255c67943bf82ea02dc5538790821b0434429891d0f061e641df86208e7f05b465043bf8f321e0c0868853077e2472349cc9919290efe44488f111921fc40e382e705ca0b7405e825f14d61cfc1df86c90d9e1d8c5a786650c9a1a4c38785f907e23792431c333108f2efc69f4799821a34423c1c10d0eb7205c0c9c29f111104360c9810d0d611cfe375873e8c5721b446388ed0fda21445dd8a6b12761b943d18cb51251164619989be821b04342c8866d107218ac42288410f7a17bc3ba8a550f3a1ea44c686eb0da6189418c8b6f14d616340b6817f04e61d460e78d788c570b9c172877514aa1ea437586d316de29ac1398275039e211c3cc45918bde097c4c985908c43322c3718935190916462c88ba088a71ea43d187a50d6a1c9434e81f908a616fa2dec7511a7d16460868193010e137428a845d8aca097c2f786070f521bac18f8cb50f46271439286b505ce0b946388aab08a607e40118c2688a7007c0768c550eb504362f7810d108a097c4c9410d96e604345d04187925e0c5a086c10d0f6e0a7c3e2410d821a1ffc15388570aca071c7388b471601043617382e504be064c04384dd036e0a7c4028f05021a11fc2b58cfb030e01fc563410d853e201428a8783018602c4086846f0c5624d44b08dd70b221c32086c08709ba16f478282e705c6097c2f786090f3a1ea44b086eb0d6a18ac229831f07e2188403f845d193218f40864783900a17bc28a878308de18ac49a8ba5038a0a1a315c08709ba16f4172825f0dc61ab43158453063e161403f870b1932312a3c1c6090f521b4c59782868c571b8c356862b063d16f678285ef10c61b8c4b086091bae11bc3b441b7852a0a7c3fe41938326214c3f888c911e2247448c8889052a0a7c43781b7102d0f0e01f81f8836f162412f81b7062e26f46b141b7817a162412f82dd05ca0b9c1df8b4f07861b3c34e85b70b7a0e546ca81b687870f0c5b743bf82fe32d401c86e50d022a7460280ee836f021c26e825f0b1202f417282e7077e06dc0e28783169d0efe14389351631064e2f781930f7a21044228851109e19b441c8b73077e2e5c5e1cc130f690efe12d83bf08fe2b4a1dfc0bd077e05fc51ec31f0dc61eb45d243bf85ce0b941df85890bde2d3c51e87690ab633da51ec0bd08de18243d487a30da61c945b78a3d173b006c3bb4b738ff6264614f883a8327064c27a8887053e2e7440a47838d321ddc6bc83f30d1507c65e981f08e7f1b4c65a8b6f18de29aa27ac295110d064e2f7878303260a7c27a87e911d223144358813017a2dcc6358991191629ac2c286e3038a2584655873e96e7097c17282e716e51d6e01c803f0eb52c663568785170607ec2de80390eb5264e61c899318ad1e0e14a888509eb16243c14193910a097c2c487c510f621dc42b899119ee0b941738b1910f61f1443b8f05103e162412f85ef010e1ffc225819308a61b8437186e7131a258434e8c2509ea1822229c25f19ee15ac2ad8f05010e137418f8863010a01fc2de878f0f0a114c35a870d03f6071434c80b117492e4e569847f017a)) (q (ReplayFast.packedGroup 6 0xda204ec09d17322c7441d409d97320a5404e4c5f88861e825d5c5651d722622547c4371b7d24b625b8dce8b23164404580fd12022e6435d468b811615be07e856e8cef022c6f687770d15175e19885711bbd16462c8815b054a164654780531756175c2c888650f822174430886f10be20e4434803f066611d40c1892d19c21cac3938725079219444a6874f1c5629f45c785090cee02b468145918baa014c2c8890118a721245bb88fa8b23343c2c8805297ff1e3444145918bae1644421884d066611d464f45918baa164446a8b778ae63332547c61b151e2ffc5bb80fd17c2056a613c5731c152ffe54782a510ca021c4364b77854a2192547c053151e186c5d585e317c22ecc5bb886a97c30a546308b7718612eae07e890101fa2e644244a8f951e2eac04381c310a12eae0e18848951f2a3c27a886c951f021c468890110921594547850a91ef186c5ff808711ed2d961728c268d4717ec5f041b78fda231c47685ef1755014e02982ad036d0c8e3648167191d06de19186a300a606dc639829f10760c44045861b00062d940e38dff11110c8e19182ad00a52f6614f888486471a8c0298c73053e20ec0e38053036e022c30d831100060a7c3518b65141a1f1443b887b0bde119c24d86090646207a5d5c46709361824191883281f303e421741b780a606dc04580fd16cf0a7c43f4b65887e112c5d9800280a71a8c02940e18a7617b2029cbab0ffa2d9c5cc88170ffe2d940f38b2f18a6204404580fd101a202440287b70c36204c5ec8491094e1fe40be801302f61d8c3b7878f17e6143c1cd8c5f102a37a4403835500a603844074c5f82fa097c2c48e33132e297c0e980af017e380a5ecc08b01fa2f644064c53811603f4406849917b3079c5978a0c96cf1ff404580fd101a110c21b84451022203c4038b99102e2d9c5ec8bc798be1ed25b3c4b7101220143db88011456353c3fc4967838615a44b38b5c94a3185425184911be60e32511c56903861b8c37286e713be2a7434e850d03f60d842df4025804a008c28f46cb98e61ff2351c2a705051876559821d0a1d11766da86e286f315c42844087810e1a8c63686cb0635021e0438857053a021c07e85e310d6186c5d987c110c221745118c6d0b562d0441c845d10d2060c30e8d7b19be217c37186e50dce0de4374445d810e20e407e85e30c362ecc22e8c6d0b562dd44df8cde94471a8c171831a8d47021c07e808b10ae0a7463680fd0116021c22e86a3103a0b345118869030629442d58b4110722d26324831c94a31a8c22e808718da16ac30d82dd01fa022c2f18bb3103a215c43582cd057a288c5288869053a18745b3885e8143052405082088d471a8c043815b14f7022c07e46a398da021c30d86930dc6250c07e85d70116178c5d98bc5107221a468e8cdf16e91a4e0ba8a7a8ce30aec30fc55503661412043c2950eca0a54636825f0c3631bc04385e318c230c443b87c510f6220c0c1861f178e35ec43c86e30dca1b9c374853506f310f41a8894313be1a0454e869d0ea629f45a48677183e1c2c35183790a12342c2874379865a0de41b9802f078e314c349461f88ba0a5463780871106187c40f82d505ba19c4784461f98da175c12f80b7178a35f4395861f1d1531be14a8c6d03ce09ec22e85ab0c3603f46308c3116ea14d44df88788b7b070c2de49ed82ce34a2431c0b70666339c431867f037207244a189df1a3210224cace2903be27b4148445d81fa022c6378857013a31bc07e808b10de061c07e8c6d04be022c637886110de178c4ca845c98df0a543b280fd052a22242ea8cf098db03f40458c6d18de31ce14f885698df0a9c636c0fd0ffe022c5d14c6b8666201a175c25705d531660458f0684c3007c1304c5798a23baa62acc971b7931366288ecc8f9711ac3e54be181163bda094c5e30251098603e8260890f28ac24347c98bce1f2254ac5e715292e067568b80977f0eb41a040b1816209d41404b0582ea02dc0784abb8b122bb23d7c17f04c60c720c3c25b030d0cee2ed833a8b27007c771454f88fe15c430241a78b12392c12f81a685e733c442840fd810e03f45df82f30a760a745ba85930f5e153c549c0bd110229fc39586d31ab9164e04380fd05e614ec5ba829d055a2efc2c98acf10f1164e19987ff017a347c3b3872f0dfe2bcc199887711020d2455d8a950a3229341b1858f0b260e5459442f3977e03f458282f3053a1ebe5f0808685e7021c07e829d0a9e1ebc1798b748f5f0ccc68f87af0dc602f413d888710f6220453f872b0da62dbc54985dd062e18942d78aba960b2efc5828c4b9d66221a60cc3a3105926060ba80b7130229fa609c2a502b5303e15682a50ff93016156880697c321e42248aa111092efe58280fd163b0a9442b4b05853a03f23cfc16d0f3d2a4e17282e710ae1f1443b8a6b16de073c0de87771af21cfc6cf454f81fa075e1568ef282d71bac36983170632098c128816a834f16242b285ef14aa38dc66d8ce50f3a098c12883b712ba263458e86250046069c0eb4339853a221a086c69d15d903f607e8087021a0ce4073854f10723574367894d152621444978eef10852a4e6ae893b0dca039c30083fd16320c6c4d28a9302ce2c1440d4b198746206c472c1cd04b616b22a7c0fd0cd90fce1d182cb0a9d0ce65b980fd810e) (ReplayFast.packedGroup 6 0x149419183c106c10fce07383f3086e39bc14a8b5e87e70c8c1e088ff052a2a2a1e0c03f010e097c3ee88bf11f635ec0c183cd152e1b9c54c8f0f07820cc4283869d097612cc52b8d1682f7037c04e805308760fcc18d89a10b6a13740bd832313ce26fa4d0c43b052a1eac30bc9a11a0e126420882890756185a3d5ca8b10fd0fce073861b06220fcc292856106450d864ec886c8647234404388d885fb3a6444140df82f20274029861b06c20c6c06f8bb301fa0bf4421885f11a623440e387ab11aa110c6ff42fd8c36037c5d980fd05fa212c4248d2709ba332217ec0df064627b40c182fd10d127b667988e1971a3b1a20dc61b021e21921a0c1c717e225e2191c4dd007e0c8c30d80df176603f42fd836102f6110c24c834102ce13dc2578bc70c4d0d062fd8341063105ee30080e710ca2fa40e3824313da05ea191c0df06461abc20d884b109a0f3425b87da8d5f21b44888bbb030605ea20dc03f1a52097c3578c8c8647186c06f8bb301fa17ec191883910922144221849911c2059c27b84af1786189a191c61b01be2ecc01f841b0932110c2fd8bfd10da2eec0bd832312952ff624c84430bf6097c5fe816709ee12bc6318626999b3724433441b8c362ecc07e88651b12346206fc9cf01be106c666884b1a4f2134615c183185533361da803f17962ca220dcce101bd0d0624c84430dc21b944c686810c4e03dc25780a709e6106c1ee834097fb1264221831d0dc21b944c686810c4e03dc25780a709ee13cc20d83a1012e0faa06fc0e717fa333422780de91ef23cc07e88fa81bf186c47b87a101be31b247bc8f71a3203f442488f91a4e23ea5fec61b17fa03f44684d1991ee03f447f4ccd8c3634645f080fd109200fc5108849199a20aa68cc8f718db03f4355c29510fd0d8663683fd1a320d842438d4f0d55358e05a8aa49a9f31b468c8ce106c20ff42438bcb19e633dc4258cc91036350625b80b518ca3ca46d54cf7807e2ca618c86e5153a07821b0cc6d1a32338451583610d57210c42f8825038e28221b0c361177621b4504883286c3186c5d983610d56211442088391096213425b8183079a16c46d68ce31c4e1d2c3ab874d0e5a263437589df145a18a418e87af0bb616be2d7850b084606f44ab46ab8c362ecc12f803f19ee129c30c85571a5235040b6817f030624143f288c3038e2b1435586ad153a26344ef87870a26308c2db83310b1a2ca478d4d41807e097c0e38a989a53219c4348d27896e060c7874cf784be2f2c18e86e90ea633dc4338e6b10d10d861668bcb19e633dc0e6884b10360d844264d19859631b46a28295107621e44418d03807e060c65b4c6d8c36340c5d980fd1092219463688d09a07186c509c2950dbf30c407e887e82f3027402982e302f20c6a345c3551a09118605a8c8682f3039c0bc82a508c2135c071c437053a038c36f835489af1a2c0ad446182f2118414e887888c30b740bc84610c02039c681811f059a284c26b8d0b9d5e1cea681c179054a11840ad8ce117960a744408883039a207c1b0c4b7016a2a9414386d10d9e1d4c4a684e906c2143a2b7c29d103d118630d82a5176615ba0bcc0e70c360c440bc84611a06217c04580fd0a4a2342681c17908c21584188861b01ce1492672ce6f094e0b34004861919ca1042292c4370b6a17b41578a8f0a4a0d5267bc25f007e2f2c6f14ce58a063c7a2b0c61b06221584045810f01fa0e8c424882b007e33360ba8cb698db071c6364cc999c22132636c61b06222124087803f0746379c415417988c205e441d887910ae073401f8cb71bce060c40f83a3110505e630d8461176603f416e80e702f2210c42f88d104a6071c50985ad10491586666818319e505e607382dd08c2186c5d980fd199205e450982e505ce33940c184b7008e33cc0e68c6d1082206c05a85ad1bce0a1c12c86d10d9e1d4c4a684e918ae0d842b0851098db00fc6364cf3907200fc65b4ce581ce0b74230861b176605e45098ce5109a00fc5e58cb69427129c1668a130c320aec7148e951a560a42672c4610c362ecc0bc8ce1888616d2666c83910d200fc65b83a302ea20720bcc0fd0c360c4442488650fba237c45f803f02f2043c1d1882a999323e442588670386094c2d68a2b1059118614a82cb08c1191653b8a7d015a1912662c5770ac61c4a65dc46f07e22cca64dc05315b317bc5bb42d995b20b623d9c9fd039a3aac3d4824b0f661bac64d4cb985ca0b9c4fe81cd0f521ecc37586d3063e37b439f4cb7838631b2655cbbf08313286331871507ad327e496888097d305d405a8be8992b022c0874c6f810e0a544364b4f8dd61b4c65a8699969e07166f686990156374a0bcc175016a379c34280f7038a05e2545c087110d16464328bb301f902766378d27013a31bc46d80530b2200fc54589130306323e0e38c6c9517014c01f81c71bce20d424d844315152d7e5af8d048f6727f412c87a90c861b4c6f6464b864e2d1432546798bde30e447387b3030619e2642c5ef0fc224144f886e312e131be04e8c27839a309a616c29d10a124b6045892c82f31a043bb86e502f1011e62d8b61008d0d6e0e3876906b6157c4a8423185ca0b9c0e388e311821f84118835a836f06dc5064a0982ea02d45048318813b0274616888898db094c54f4c2d813a30b258ec4e91a82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158602981830a0e0c6c1918ccc8a0f0b340e6850708c220ca12ac09503d6111414a82db00a6060c043883910ce0c8c25b831b059a2074129831f0dc21b9437386e9131a2a7434e8753124a0e4c2f68253038612dc42e87c110c20d6429c8cdf04aa21b452d8c1f0ed10b6e0ad88690bda056c04a85390a6a244456089fb121d07ae0ad81eb021f186c1888bb3021e0b6a0f5c15b03d6014c043861b05960a5418d8c31064603f447c42db8c3616420f5c61b11ed05ee0bd8848810f021c692808700a60a74152885710ee1f1443d85af0f6505e604585ef0f3a263461c87a90da6213448287e511862d3c2b04087810e056c04a805302f2111416d86171226214c48e81830a72192445e89190116321c63d8629196e029c1a38417065a07aa324c0530306242c25b8c8718f6029c374875315b518a60e38c7b196e1b8c01789df176d185e0ad805305b6389464d88450f7a21042f1c7b309af21043de884509ad17664e58c7a8b631b8c44744d79972014a16dcd1100a6056c2f782db107211f65bb886885b7056c16cc295034f014c41d8ad91105061e191888082f3056c30d8311192a056c04a80530c36069c0bc82951542318416c80fd120105e604a843d02f2061a16cc87f17fe03f20d3c86510d221bc3c680fc830f186c48085d901f905e60ad80530bde314c30d80fd0f1a23ca043c053010e05e414e8187111105e6609808782b6025402980871b0605e416c885305d624620bcc15b062216ac04a8053010e360c222835902f20c6c0d3829511123c5426b890f1c72325a0d3cba1107105e62d5861b02f20b2443788391682070c752417982f20a5430d8c611112069c44241798b5621a44378b4110d6207423e81a6810f021c48088fb109217bc2b28cdc82b7025422485b102f2025422482db02b6022c07e805304f6039c4978bbb1bfe23fa0bcc095089205e42d8c53d0bd905e604a844905b62a84029815b0b6205e418d45b1859a2dec58c450784be16b4759883085b70b6c692850685b7178c2d8815b012a141c14e827b062227f416d87a90dd624a444345e38a0e0a740ad85b58b5e014a2d8c507053a014c0ad8187830e16be43d87c510ee32e22b0c1c51379141e04a805301ce24bc0ad8507123a149646387ed11da1ecc46387ed11da32e2283c09500a6056c1ac82d911e223243f8885304be0f062b48649191632d466582e70cca191c38e83c10ec61e3c28985bf072231521e0c1c70da61ad470a827f0e1e09cc31d42d980a61d7c42287bd108232e40c3415b812a141c0ad8acf10d9056e1e0809505b2360c283886b089216240ad85ab012a0d64029883917420c6c166881d15da2ab434945078782025416c8d830932112402980e7054a0a54165845b06363c244438f15109e354c4b342d987820b640fac09500a6039c0fa886d02b624ba0fac86f02b617bc34387a3138a1ea435a86c70dd615942d587c110c2014c41c8b41196a332c66d831718e20b8c1738b6503e9135e2fd84b28977097c179c4b3062d0b66179809508920c4416c42f3859223bc029817500a6039c04a845b097624742f78887053a0bca25dc25b063e1b8c4b084bb053a27f444444bb812a096c18f86e70d3a1b8c4b089df1b5e214c2b481c3196e16fc576850d005e0f1c2c4832d06fa24621e0c0950892014c07383c10636121c22d829515162a8447f825b175223f2243c09500a6039c30d8486896732c4371445b854a24ba1e0c09508920f0416580df10c90f0604a805301ce186c1e0845b090f219442b808701fa21b42f18bb310d60a744eb445b812a0b24567882b18de207a1e0c09500a60c4408f82db054a2b3c1e08c6f15150f064808849175623fa191c2e318550bf60e68f00849f0fbc4be8b4282f30b8c0e68e091245038e1298340813b255c67e409580a6039c04a832301c6093c191809502f2027402983c105fa0c6c14e85fb11063c744b842fd87fa0bf414e8487063b215c44088831a82207a17ec2fd053a21e4443861b053a14045d98d6f0ed6060c1e684b71b5a16c43a587570e9a1cb44c68e790dd6277c6718a3912ea18a442b87af063a176c71385ae85fb0a7417e43c18646338404e4361814e26a2191c09509ae093e152809482f703f4336808b1071037e04383c101f9025606f809d00a6039c30d8311012a05ec19188390116043c21b845b01be014c04e8179012a05ec30d8311064620e4045810f086e210c426818310821ef44228851079a093c40d8a1119ca029c776424f8116060c05a8a0902d61f6c6d581cf0eae1ed425985dd0eee249c127862486470254336417b887619b441c808b01fa16d4424409581be014c073861b062205ec04a832306c210dc22dc7a1055e0d5454743618646025404e805306220d841f9818308b60c6c25d841b90ca022c20d44bb934a33ca22dc56106c10fce47d8d6510d10c8e04a817900a6273c01f8a4503062ca204ac09d02f616ac06f843b06460f0407e85b500a605e404e8361007e025418d85fb10ca1f7446f81c712f209c475b86a30d921b3c36a864d129a292c15a81f70a1e1514051845b0352397a1e0c08b0bc635fa04ac03f0746025404580fd105605d45944095812a21921b0c85f14f62342191c09d01be05ec21d861b17c2185c636417b80a6037c0bc809d02f6039c30d831107e6) (ReplayFast.packedGroup 6 0xc6418b816d02fe092c52c86430f521b4c178401380a602540738013008e0a94043829d1bd234141a8885718962212043c013008e025421e82a50a7a0c4406f8b750835011e04a810f023637a40438d450c02004c152861b008e30c407e80531102215c43d87c510ee220c44384b7025205ac0c183190fb60f4417f4129808e0254087811b1bd2221c0438d45110621dc3e2887b00260a9442b88810c02014c78481291a16207a094c2e505ce12dc0c1818704c638640ad86d10b0a1d4c62b411b80260a940238053111204a4009811b021e0a94023885718be221c2b28a550f521b4c37588770f8a21ec02985b506320c5c3d7816d04a206f4321411b812a043c0238323008e046c42b8eb31109056e17282e7096e386436486d1131a1d4c67685f718ad04a6441888910ae21ec3e288771972327a08dc2a50025043e30d86df008f0a74009c0131076014c023810f012a05e45ca801301ce34141a88883068e056c443825f1af61b8409488848027043c0bc809500262e542228047010e014c45e81a7109a213c4288183052a025402980e702f6046c18d89871779069e0298047012a004c0bc8b95021e111404380e702f60a540d3811b063617ec357825f1af61b84371898d126a25e44c1411b8236129c21a8d590c31046e0db8505036603346a8811a836f0e2c2aa811a82f70b741718671063505e602980e7062205e415781f502f205ec023884d109612dc029818305fa20e20b5c0b502d636ac3da8a48830f02d417282e70306325c37186e50dce1ba449a86810d3a1d4c70c85bb01ed05ee0fa8095021e37a402981790426060c0f581f5012a084c029825f1af61b844c68a390dd21d4c373869d0e5a060c0c3851506b2307c0db84b71baa28b473c839302f60d320dbc213012a004c08781f500a6097c6bd86e313be060c0bc844510ce06dc0e384a71c0d084e0c38047192107d6029818701ce0b74171831b010e265415e41b790ce20b40e380b5132d061e0238095021e37a40298179010e061c0db884d1096213c3358850836f014c1fe81a7030606dc0f5c90910da2eec25b8f00836f186c5d9809506b2014c12f8d7b0dc21b8c37286e70e5a26344ef8a9d0d3a28e40db8a5b145a3ba474d85f70e1e084a0dbca391182241c4338b97038e1c3c60f8212834f24444878eb310d1061e02980e705ba0b8c18d82bd1c523b6a0bcc29510760d3c0bc417b8bf234320bcc10f012a37a404a810f088a004c51b8053052a011c5e5888302b622044438885096e2f9a0adc08705ba19c4784410f808e0254188810f087a056c14a80df0835056e04a8255021f011c30d8a13021d011e0098087012a014c07384dd089224bc6a2817b0f560a5406f848711fe071c12f85ad04861852009c047012a004c0c3886f011603f448088530fe610f40bc811f038e28340ad88ea82f3011c0bc818710de014c489818310a6118441a417983d6011e0298047173221143de88410bc620e20adc5030011011e16c809500262dac04a805301ce069c0ad8013090e022c07e8849012a10f404580fd117e1f7446f809500a61d7c75088ff0aae0f8c29c8e890ba61b9c3678249196a1a6418b4013836e011c489818710de186c04a810f088a2ecc07e8d8310a6071c4858053096e060c78087f1119223c448c80130eaa2832009c2e505ce12dc0c18de70b5a004c01c81ed0eae1dbc28d858f18ad011e0c381b700a6011c42287bd108221344258839197224b2023c187012a06dc08784450c362ecc0fa8053038e011c0bc892d11c623046424179838e05e40294047838e17bc02980e70c3608c416d8183096e19e4023899908ce11e42358415014e1dc412e864b06b50b6e0e3817982f22d1458d4231838e17bc47188c10fc224144f885b1046107d62f7847d00a506de029818701ce0c4415781b703d7214c04a805301ce24bc48e818710de097c3f888c911e202541ac83c100a506de2f7809500a6039c497861b030e2ecc0fa81b7108a1ef4420884b0eea30b452a879d0f52263437586d309ae2b7431283190f5e13042c6873f037b37b40de8750836f014c3af8524834f24bc224818703ea1cc43af8bbb036d061e0ad8295034e22220adc2951076222402980e7012a116c44385651b5e1e8c0e18e22810f02540c382e9012a021c0c381eb0622056c21e80df083637a416d8053063a0c6c17185fb0d5e25c437086e3131a24d461b85070116189c257842b06a225e44274507917a21aa18ec0530306025416688bd063a141c40d853591ca214218ec86b10da2b0c5568aba85b702540c3843d05b607ae04a8187010e014c073861b05960c6c17185fb03d60a544b886e1131a0c74682835118c218944428589064737a4443431d852a061c04a8255972a1eaa0f5c15b010e0b2c18d8095030e2da429c85351dea243a0c3c08702b602541ac80530c36061c0f381eb1862095442b88830306220419184b70636011c43d82cd063a207c0e682e705ca02d46f385ad050e020436886fb0cca193c3a9800100aa1a2449281258222049212ac2a5030d07ae14e8187812a07ac222808704aa061c42b82db1076014c0c1856111c20c6a2b0c183059a118440f4187810e056c02982cb0636061c4414255812a07ac22285ed04aa02540f58445052a0b6c04385390a6a15844278eb310a1)) (q (ReplayFast.packedGroup 6 0x1f0c10e8b3f0b362f5c40e805b093e0fa412e83b310720cb4657404d80be0b745178867015a18c42ce886b0bce0d5c59f859b17ae1f0c10e83e900f618cc25787c110c2004c073804d0bea04b40a68675053a08bc047831f10be06f4370412d895e0954527881d0e6e065c24f805b0dd6194427e831f01ea092401784f0809b18c42ce886b167e166c5eb87c3043a0fa4517886707de18cc25780e71c9220740cb849f00b633a427e885f152a1cdc39786eb12c20c7c30382490aae13c412e804c815b017c16e80ad05be0b8442b8b4312761e8c13880bd04621f1443b887b13ee05ac23f812d1bae1e4c65289b2825b221c09683ef05c902b602f80ad0463215c4e08882815b08c417f85f30bb617542ee805f05ba215c43d88770f8a02f45b78a2f0c661b2436886cf12762204257872d14e625b434e87a3161a05e4178860306461e4c05643238baa0c8c1dd8a2f04450c8e07383fd065602f42f985f105ce329a17fc23100be0b74009885710f621dc3e2808b017a28bc3198631110212bc2c083ef15a632ec23f82e705e219d411982ff0e1a1a1c18ec0bd0f521e8c369872516de056c4ed42ff9bae156c2a4879c85fb2b4c23f80bd14790bc60a3814d1a950b9e569847f017a05fc1318a3c84371b943d1821a846308c42ee85db110e017c16e82e5945e18c42ce83570b3618cc2578b3f10ae04b45e4888516de0f7436486d10e5a25b454a8a7510f20cb4224853906e50b8e13282db8a76174a118c05f05ba08c411b8857110e1f1c09680bd043a0fbc59986311c92119c2ce881f110a065c67487c910f108c602f82dd110e28bc3198631095e16746448231028e053442b812d017a0fbc6a54231910e0b74009887b0f8a08c216cc867057b3af4425425d8c66133410e82650a761e2a118c7c70cea01ec10e41b799d6070c73b876281db0b7c39f86a506260fbc4fc82e10f5208c40db80bb01da1e0a118c7a90d6a156c5a68aab08a6160c633863884470ee46ce88e2843b18cc31884cd13a1086e0b582159bae05e44d987931965017e02f8213802602920fac733194204c634b836880bf017c18d829505ba0b7c17081310bea220c0c1847513462662098ca2f0c6618c42578295110217d4152883b07de27e43e2887710f6094c0fa88870ada04c20fac7c510ee21ec073845b0b3a21e4442803f152a1e6439b41bd8e5a2a520dbc1eb197626ca098c607133e17d430387a30e4a1ea4363817f0f3e19740988223042a0052098c5f50416081c66a81f480bf0b7402f83bb0262239c0c181b7104e02dc10941b78262239c16482bb03061f641dd8213014e24ac1454131802623d41dd83b9145e238c1f781b7104e02dc2418e470baa35b2067c2bd0c66018623189b880bf0184189818302fe05b40ba8013019e018c098857305ba04d415881bd0cea08cc11b83ef043605ac65e83b10c1a11fc385805f0e821afc36184c30e5a2a74749842284371ea43638ab0842b11fc1ce840482630b7409841bd8f761fd40dbc2c9035f18c415d81b315c1033e030818302ea0b7400980e7019d05061198140834f08ec2b68cf482831c2432d80150d821e1405640158446088400a805881df154c69540ad847616da030c061090602dc12e80610562004c1178255029a08c2031c2c911dd017e15882dd0576080c09a822304421c4c00a86610dba017c02c4061815a018c077831f0dc6258465e816b0dca1a04360801311de0b2403040ef88fe15dc67d406185620b7415d8203026a1c4c07786dd00bf018402f82ec826b0a5443b40ef81de1c4a098ca45014a0a54096ca2f110103be3308a7d00b215cc11140ad81de107416e801301ce02b2077c063063e1b8c4b0816b0dd21d4c16e801301ce033c23a8d5702f6054426240cf814a291451780ac80c70b7400980e704a6018c20e80ad85ca0af415d8e29014a0b6c0d78baf0ec9029614a888a80c7094c117825904b609241588013014a033c077816b197a320c30681b70aee0874031814d02a2365c109874b0eae1d3405680bb12ba19444a18af501ea32a4662870b0cb21aa43bc80450b2a0d7428c821b03b206f2077c7a90f4e19443a98c5b17ee355a067c2e505620b741fe80e7034e0b8c52282bd057619d416c8141029a029c09a82db000e084410a80cf00f2045c098812d071a0f7c04d802f01de19fc4a189610c1218342ed85571836102a052c2e5045e0ac416e847508de11fc0d382e3030e19d40a682d905ce0af405382bb040603fc078867d0cfe1b044a18573197a029c30385dd0bb6029420482f1002e006c11242f1927e069414a873a85cf0b8c16c80a7154d0b6617282bb1d9e0b9416d82ba836f05ac0db82d885cb0ac4152883c85c70a9442a42db95c218c216cc25305b2296415287bc85b30a9442041879186061c465425d863e1b8c4a18961156a1e4212ac3bf0bb630ea118c483016e0bb436c817b0cfe316c07b80810cd1084e4fa874d1aad07d665d8c4f136507ae6348a71196906f60b58a3f035624fa0dbc5710c19069e3fa87e5145e1f820c3ca2f118105ee4b0816b128618243068af5195217c41cd864082f311fc44b416b8be629720adcb9d14d504a61138223036a151c107411b9aba2162087c271167503f6281838c81bf202c31f4095873e1422043ca2b0635014e05b8d7c808f) (ReplayFast.packedGroup 6 0x15ec03587c3172a0b8c308885f107212a40a041eb85ba0b7c0f542559bea18543188b3715c507ae0f58295145e220c0c186331c8612bc12a84e48453136c309854b179107ae14a81ea843f06d40e9827683d728bc44387c7110621ec43b87c5172a060c3b286310c66390c43c859f0b36133c269803f179201e426d807b05aa207c05b8a9b04a619fc34186910c9a32644ac410f800a344202fc90b145e244a02dc05b00be219c0878858836f133c1f6410f85ba00144378a2f10d218cc25784cf021e0b3440e899b1585043e26d8613165a2f5a02fc31b052a220402f82dd036d017e002888880b70b74002805b00be043c48e886d1212227c0dbc2cb036d06f623b8126836f0aec319863109b6133c0d3c5530719043e00282dd021e0c6c14a8b950c6618c414e886f10d2217c267859b10722f5c26d82cd02832d6440e405f910e0b74002805f021d04b66268664821f242c43388990596185426d8613162e0b0202fc2dd000a016c439800505ba0ff44448857059618cc318861509b6133c2cd8bd50955016e517890b10ce24244c98898800b004c02f80050fea23d443888cb0116270405e891500b617d416f82e11686222c49d821b123e02b448683ef021d016e009800500be21c405e808b119623d43fa805b07de0974096891f05ce2b4c0d3846f08fe120c0a0412d8026001402f8871017a270448a888b053a215404583ef04ba1fdc47a87f507fa2b4c0f58467090619d441b8229126633a40ca405b800a004c4868013000a017c43889c1122a23d43fa805b015a247c14e82e510a902b621d80bd00260ff414e8855032a33441f185391d121b3a02dc0131116001602d83ef037a022c05e812d000a06f44e080ad00b60fbc14e884d011602f412e87e51186239c00981eb0cea08bc1198ad3090611bc05e81eb037e06dc6628a6b0cc21b44367896d13c62fbc10f41bd815a017c002886905ba18cc2578d970eae1bac14e8ccf1071016e00280ad037a016c5a186cf129a270414e8ceb1099016e00281bd1382016c05687e51186239c14e8cc710990b962b681b7817a004c64381b702da05fc6c841ed8a720fcc46a41b7837e3aec4ea8a6a80b700140de89c105ba02b4482805f01ce0ff4751829d109a1f9c52086310b3618cc267838d07c201ec3f288e7017a004c5698483105e016c0f6867f03ea19d411b822f036d07b65698467017a24d44a1896116de17742ef86070812155c60d41bd80be039c00283fd10ce07b4751886908ea060c430801305ca05440de831f0dc625840bd816b09890b966cb82558eae07c63758ac283db017c002886908ea060c3e180ad05ba18cc3188a41095e133c269859b17ae07b42fa899883db0f8402f82dd0c621674435807b0b0218cc257800510d2365c3a689610eae1944375874b12ba11d40c1805f0f8221843e18013192e320c306822f0aae19d4171814d107203d40f6851a830f213c48b8a77159e235a096c5f5021d019616e831b0cea2ebc03d8b35048a01e2026ca2f025a242200dc3bb0445001602680bd011602b416e83fd01ce07c40c383ef15a6119c3198631095e085400d800500ca08a411782df05fa0c6c0b38b3505ca09542248b1e84ab0a7407383fd07de006c04580bd042a0954663884284ab039c1fe83ef0036022c05e821517261cbc52780d304a90b962d58e4e8037022c1948d6b0655001604580bd042a0fbc12e841d0026069c11187370e5e1b4c4a180b114d62dbc5a189db04e60bb400d80050db5085620e8af316c22fd20d3cad308de0b9c10a4141845e15b40d38dd7028109760a882f084572e4c3978a94842b004c33a821512762d0a0c3c1f109ba0b740098187145e02b414e884b11c61f84663804c842b1b943d1821483eb051c75341f1809a02f404584dd015a017c16e81f1145e18cc3188909095e0fbc1788ad308ce11bc23f829d10a207ac0fa88d9089218ac5dd8229045e265c0b38b35163d07d648486b1007e23b446387ed122e07d454a85410e6e1c3436981c483eb23b43f689170b4e0d2454a822903e907c602680bd015a017c16e80e7167e28bc318859d0b360d5c09683ef15a6120c14e808f071a07c440d8a17104907c616e80ad009a2b4c2338a2f0c6216741ab80e7053a023c05e83fd07ba07c442187d5043a016c1a183b319a2071c11541f185ba02b402686310b3a0a7431984af039a29ac364872d152a07c4427412d853a28bc318859d06ae0ff4073808f05b103b61a485e71de1013602f885d0f822184009804d10da04b40ba816d02fe0c4c07685f10be617d433a81a70ada05e40a040ed825a0c4c02f804d10da0b743188581145e219c07681a70d0d09562958bae81db05fc0b6805f10ba1f0443080130cea03b40b58dd702f226ca076c31300be21743e0886109ba02b43d2869d053a20e42db856b01d904b602f804d10da0b745178867015a18cc257885d0f822184009812d0bba17542f885f30bea0c6c0de831f0dc21b8c372872d12c21a04527817901a6053406b8641175e1b640e8829d05da20e41198a7d127e06e433741bd80be06f2096c05f009a21b409681bd84b621b2096c4b3063d013602f82dd145e219c31984af0c622cfc2cd859d17ae21ac026816702ea207424f8ce910be2a54397873313be1a5c59386310b3a21ac51788670692))) (q (q (ReplayFast.packedGroup 6 0x3be1c782e105be09ec18882d7023e04ec25488ed0c2209842ab81cd029a0894040820b0259013618d8b430d9e253413d80ef120a383c02640ef8c6228bc31984cf01fe1f9c47384d306362d0c36789e30da229cc05e80f101ee03bc48881a7071a239c13d8311039a096c0a682d6834f152c2d1861100f2119c03d8f230411053608f838f0952098451a40ef853a2e54244884c81db043c02d8021017a0b7407680ef053a321c42540ef87fa0b7401080bd00b6043c076814d026a0b343198631099e03bc1c78537071903be02d82dd01da008405e81b705ba008402d810f034e03bc09a82cd01da18cc25780bd106611dc7918aaf0cfe1d340fa8a4701ee138c06e80830cf60a7438888511ace0f52077c63309a6133c09a82cd0c6202f42cd838d0af618442338aaf0cfe291c0698baf01de29a43be41a785ba016c1fe8021017a043c076814d034e24440dbc25b1b15069e14e8b95109a359c46a414d8c6215445178b3f04f60a741c6884b093a280c0df861105b22a941d28449005e0dd2087c02100b60b743198631017a053418d82df1686220443d88770f8a1b4451784cf09a629cc4418183021e00c4443410f8f8e167c2cd8b9500f20e3443c83e10af629dc087414d8042016c16e8633095e18c405e80ed11021f1c51784cf09a6220c11482cd103e11dc55786e30cfe1d3456184e3110e0f1c2cd8b95179221e42bd8a79021f0b8c41d40ed82ea060c0878bcb120a06dc16680ec821f28bc60c40ed89b6184c596838c80cb15ec1c64031817a03dc07881f5011600c45a1827117d61b24368808112da191c1048c9d185d00c6009867505da1f5c01886d7021e1b8a02fc52b0219016e0028021017a222402d805f00260c4c14e885301160fbc12e87f111e205fc0328675046e03b4367864d1bb903b60028021017a2224058c29d19a2214a032c2dd000a017c0c18633095e244c0ba883500b60fbc44487f3004202f404583fd01ce0ac45a182710d922b543968467149e034c0a6405f804202f402d82dd000a022c1f7825d1112232447887f100be24740768065034e08ec1178233132e1eb418f86e30dd624d44a180b116de308462785dd04e624fc2ac8672834f001446488f10fe2004c33a82ed0fae098c36b86e30f5a043e3bb8d6080cb008416e8005111202f4009805b07de017c48e80ed0116097447887f1122618cc25784cd1a96034c032829d045e2f3c429405f811618cc31884af0b3a069c6a5405b85ba001402f81831112008405e805a81db02f40028beb04be3a0a02dc29d190e214a010c05b021e008442b83ef05ba18cc25780ed10d2060c14e82e5103a02dc17e8a01048221ac06985e71a950bf65a0899b192d090602d810f0042215c14e82dd04810b9602d810f0042215c076829d107221a40c182dd0c6612bc42e87c107de047c17282fd04be2d8c564831f00721b8437186e50dd21cb436086810ea6293c2108a89072613942f3834d08ce1bdc3ae86110cba335442c8557040e324a17ec63110da28042cd813b10d62f5c2f38495149e184463f872e85cb047c02d810f0042215c076829d107221a40c182dd0c6612bc42e886105ca097c18f86e30dca1ba436086810ea629f41c984e509d2119c23483d10eba184442c855705be30340da895685cb034c16e886d04832804086413b8af612a430840ed80b6043c010885705ba18cc257841d01da21b409d881d04822c1433f827793be0a7458588388483016c087802105ba215c20e8633095e03b409d881d053a20e4436885d0f822184120886304ab166442f424180b6043c01082dd10ae069e069829d021b0434148413b90da18c425086110aae152c12d857d14060e9414e88390b7a070c42f844902760dd20a6c291053a0914499820c81db0ff45008acf053a21ac42f883901da2a5209ac6310c2a2cdc07fc4db00af184c2a5838c80a7154c12085a680a3221c2cd81411791008614a802101fe0fbc16e83110c6618c4029831b05be0b8443b87c504aa207c0ba8b050cfe250c5e28883167e0142029ce4505960aec23184db034d00861f782dd0c6218cc2578255103e0084029888280430b743188255103e05d409a814d004203fc1888b3f04520b2c18d82df00a219fc172405184aa207c05b887b0d22250c13b8467093a04ac0938bc900a2015c0828c1684ef095440f80b70c22152c5e483a504ee29fc2cc887885cb095440f80b702ea03dc017855104aa207c1888bc91406127430883a504ee0a941be883b0583339c43c4277903e02dc2d580e7110a169c690806d10f21124502425585aa287c309854b17a903fe14a80fe821b091476540ff81fe0b7420e825504ee04345e583ef05ba18cc2578d4b016e207a086c2dd021a221a13bc2dd083a09541f78633144212bc40f8175016e352a12acc891402221a07fc41d05ba00840a6887b0eca221c5008633110a322425782551106390c13b881f016e060c1f782dd178a35b439587250692194434a874f170a06f409584e301fe0e5c1ea8e450e2a0c6c16f866284ef0b54747425581ce116c77c887880b7016c4338295110107ae59f838d028315ec59c410d85aa095202dc2dd021e28bc02d81eb10d2050442b86310b0216ac14e8b41192e0434373414185ba28bc43488570f8621b452086330c62133c2cd8bd707c2) (ReplayFast.packedGroup 6 0x217c01f87c110c216ac26e800100260c6418b8cb502da0934323874915f6219c1a4815d0dfa1bfc3968961152a05ac261415d86ce0da41978ca0829b1b8c49a896114d605e40e58ba4828b065c57c412d87c6132c21c4129863a1cfa087caf90439016e00a831101ce016c11880bb000903be3d0852f0b3a394c296400580020c4407380dd01d2215c43b87c510f621e4443888117260b9c3718319062e05b41288005063a190a074c43b1bf60aba06ecb811b6614ec2ce8aff14022e7c49b81dd146237bc185405b8622039c02d8231017711242f6853d055d016e02d823100eb0d54000801309ba348c42b88770f8a21ec43c8885110e220405e8b9304562b4c371867f188211bc23f831709861e4c18e874280b708c41aa801309ba348c64480bb02da215c43b87c510f6207c43c8885110202f41f7834900b61b24368872d12da2a544ed8c4f187e130c19a87430e821ddc38585f10bc1016e05e87c716860c6c02d84af1b3a01d439740bb86aa348c64484dd0002004c42b88770f8a207c43c8885110202f405d83150dc21b8c372872d126a250c68f8681152a2dbc61f815b18821d0c26140bb817a21ec3e284dd0026092405d86c90da203743968a7318822a5205dc7c7168602ec18d853b00b604b441d40dd817a1b24368872d12ba29cc4b68a9501ee30fc01d84c31bf21e2205dc5ed06922d0c18d805b095e13bc6ce85d10e6616044e14015852a222414a80148043059c1f785e706922a542128369095e03a41e38b0d08ce13e200ac81f01ba03bc00a810f000216ac43b87c510f61f1c441818308ea259418c85d50be217cc69b86e10dc61ba44ae894312c227d457a87530346183405d839b1b2e13ac49f8709095e1c5431786330b021674518888500f6074c5138520802b037407780130002008443b887b110e097c64586e30dca1b9c3608961153a1a740b58dd702f20dfc384877f0cb604a428a81450f8e0b242b681af0b6e28c42cb807b046a0052094c17902d621ec43b8dd70e12196c1bf86bd110a04a40a2cd370d0d04a63e382b1059215b438781af0b6e28c42c5807b00b204a2010c31101ce116c3e38879025a016c3e3862f0c66166c2cf8020825b079c5c08db3110a0d2420e8c8901db12bc6b88d9c81bb03bc076888101ba043e443888304be060c23a8da281bb2e54000887b110621e40c18475007e0c646e386e30dd2250c0bd8753034619ec0a280dc81ff1e84297859d1ca634e2076c0ff110203bc1fe80ed063617d400084bb110d03fe5c08d23110103be14a876481db28bc5ba843b0996348c18283030c5e00b429384ac815b1e8c4e28cea810725a43034021861624cc0ae80211ca22f2202dc633060628c4499895f091e18bc2cd838d0043127c640400582f205ac3c9400180260004002805b10e2222c05b8175190e03fa002c001002620dc056802107de001449082dd01da21c405e80ef059a183c009800111462d0c49d86e5111600141fe80e7021e059c041410f802631ec07fc29d10a903be30a84db08ce125456a8e7304e23a5445140ed85aa287c26d84950a9a39ca056c02107de004c00280011242184c30882d5059a119c43888a3017a017e1388ad4806305d405b812680430004009890d0042001449083fd00b621c405e805f015a247c0188935155e2d0c23384771146185416688368063060c0098001119623d43fa86e30cfe325c1178030815b0a745ca819480bf004c0008021121a016c4388915015a0a7448f8c0b10a9016e14a8020809b02dc32880f7016e05d43288695160a049c095807d01410086009888b00030b740738021011602f402d8633095e000420e83ef05e201340c1805f00a20c6c16f8b4304e21b2436886cf15aa34b4342872d12da278c2338473083e088c07689da80bf000401082dd00b618cc257808b017a01340c183ef05e218c443d80ff01de0c6c16f8b4304e21b2436886cf15aa34b4342872d12da278c2338473083e017c4ed40ff8c2a2cdc11440ef8002008416e805b0c6612bc02683ef0c62043c2a580ef01fd043e31984af07de184c16680ff9722207a077cbd50eb9013600083ef083a0b7401080bd000a0ff407380ef02ce0134028831b04e22b54233808280a318cc68d805081df008400082dd00b618cc25783ef017a022c178841d1a96034c026805106360b7c5a182710d921b443678ad51a5a1a14396896d13c6119c20f822313b6313c076c61500bf18441ae855704f60c4416b811f04c2017c0e6822680bf020412986fa80a318c45d7829d00bd013601082dd00b618c44418b3f00a2073468a400185ba016c010800507fa039c08780ed06360b7c170804d02ce05d40c183130002241441684a101070a741064001830605fc0ba8b430d9e278c368896d14e61b2436a86310c6628bc26784d30fca239c5e5879f0d1207343f388e70fca09c405e8001071a152c0d3861101e6119c7918ad5081a2cf400882070f2d00061c7814d095203cc30882090aae00046d08226809b0084076831b16861b3c4f186d10ea625b4539827105c20b7c08782dd00b618cc25780bd07fa039c0268d33148e2fd4195808308ce11dc23986150c22155c07f80ef11c60a741308e69109503be16e86310a960c6c25784cf01de0e3207fc0bd17ea314401840839e46138c1db80830411)) (q (ReplayFast.packedGroup 6 0x21e439580d901ae017c56a83490ca21a541398d6d1c4e383401840b1802a02dc0ba800102b60a940ae81611a122474566825f0162236a0b0c001002a05d405b809282bb024c429415b816e2e045678d231112120c3b28881161a1cac32882c08127120c18c8093070e1b8a0abc17500020c6209dc54b0af904b603c8af90b4a18c2094ce310dc5046e50e8376808f28bc265862f048e37c408d8047061604b40b08430823705042658cd3145e0e34246846505721852058c31514e2339a049c963063100560588129012600545e58001017a0a7461e881a802b024c09480b1002a180409a811b063600045a1893b0dca25c43f288e711861b444b686c90daa02f412d815c823700540948135012602c4300831b02ae0a7407383fd16861b444b6832b0d921cb4045801b15e624ec3728a730daa09c405e80010276060c5238d3318420c54040815b07de046a0adcc3d109504ee07383fd16861b444b6832b14e61b2436a80bd000221346348c3d02da04ea0abcb430da225b453986c90daa09c405e860100020ff4073841d02b62fd4195846715aa2ad41f882b5085a291c07888e702ad04d616683010269056e3ae831b16861b444b68a730d921b54138841d017a00040ad89110306291c6108c3d085a214415a82e90bb625ba0adcb430da225b453986c90daa09c420e80bd00022e5414e81450306291c610842d056a176c61e88ab1085051670e88d48237035c06c8c4f1c59024e09480b1017a0054073811b028a056c233849d091a20a4049882d00a20fbc02f8820812702c40008a2f09960c04317829d1042168440d8b430126097c49d81671a8d056e13d831101ce18540ad82d700a30c04028415b9a4628bc265843b169600b457c809709e5051608d8129016220cc14e8acf10363594412411b89ba04a405880bd0116005430083fd01ce0e8c08d831b168609c436486d10e5a25b40a2817907de0cac0ad417981622d0c49d86e50da225b436486d509ba02f400a860100020c443f088e3118238f40aec31502af05b40bf813b84e2055c15982b5040a19a4346873d1416115c56a411b802a0e8c26e8129016202f4045860102361b2436886cf12da253418d8271028a04ec46388ed02ba242209dc14507460c6c138872d094218442ab84dd017a022c300813b039a0fbc1c0815b8036056a0a2c4a11a4628bc5a5802d028905761f7815b8bc2055e2fe85ff067504ee25086110af204ec3f1838d03d62be4264819712bd046e13d8b43023504a60588015103e056c2338129017a000455786e302ad056e09480010eba05345b7893b0dca055e4b88882825309ec18880e709420e8c308814d0aae04a45b786d10d9e25b44a680bb017a055c74289da82af364c4694129945e132c09481570c5e091c185414d84e221ca094ca2f099631f44a0862f09f2170c0a640b1816204a4434815b02f200040c1815d063105e60ad80b1025221a40c1881d002a0004436813b053a20e40bc849517ae166c6698631061213545ca8cf710bd05e614e88390002094c5e8831482d70ba415741298162207400a815b025221b412d8001062e04a4436815d84ee1b8a094c4a10c221f0c094415b8162215a0a6c3a507d504a609d857917ae1324317859f0b8624cc27c40b191de005416a8a1f0c26136c24a805b8a9a0e32023c157061500560008015008e21bc05e805b1226060c44483190dc624d4058405b90de222402d891d053a214c000862080431b24368872d0d3e25b4010405b959e236c1fe829d0d42214a023c01507fa039c02d80470252270405e88c311ce1f940ae8ea3029a27043f288e71186000418c831702da094410d873f12761c945b785df02b629d20aec129138202f414e884d02ba1b8c49a8cd082bb0ff409489c1053a21340f685ab13821f9c3f288e7118602f40008ad3196a0c6418b846f08fe05b4124824d0e7e26cc6508dd30a8217c436486d11276257434f87a30c0e155c2a185d30b9a16742cf890f02ba23541f383db15f201e41c684d10c650576045803f0a360dac0f483ff034d04a600088690306259418c85f50dd20c6c3a983011346365a023c05b002a011c0ae81291db21b8a094c04702ba000418c816d02ce0c5c14e80bd01162b4c233846f08fe2d2c0b5821502f2322c1288845108204a20bcc29d10a20934315409388762dd426580931a4505ae4848c8b109504a6094879282bb0004436815d10d60a7441c8c8b0dc6277c58a825482bb21b442e87c110c213740ae86e30dca1b9c4ef89610d022a7434e816b02f2375c38587130e2e0a7441c8b41035e159430685090b7e100c63483d2835f00fc64c81f90c8a07543cf415d80020c5c14e8b40821b2dbc4aa810c808f2e040bd8d23053a2b3c0ae808b03460fbc02386e10dc61cb449a8b4302630c6c1808633160e0432023cad308fe11bc04580bd042a000418c831702da05fc02388bb119a210c126873f13660c7465e4047811606bc02383b70772006c4228733007e04c20d7c841007e1c8a023c00115a611fc237808b017a085402341a7866a19da0d1c29d1702348c56783fd05b1057641c886702ba21aa0bdc52f1c0105761f78acf10be00fc43084dd002605741a485e70dc21b8c372872d128625843408701152a10940b5802106ce036453b84c3080605ec3a2415d959e) (ReplayFast.packedGroup 6 0x11409a80ef06360a744248839094e043613886110aae3afa07fc1cd1d6a383a022c0df0c360004086884910a6211442087bd0ae60a5441c81cd022a21340c180ff008a0c6c4258301086e18cc25789531da5045614a88390002212424d84431419043614e80de808b03fc02240e98ae602c2040c70d0be62252022c183008a020464b40458306022c12c824b01d20114364893b0e5a1b943d183190c0e36c433a85db1df903a60c1808b0bba177c303879d0f521cb437583191b623bf433a404581160a0413f80b9015606ec4ab8d790c6e12e4329804501d2181a022c79d0f521e9c39686510ea6109c07a84e906be011207fc2710bea181c536879d0f52096412586d50dd61b4c0a1896b1296199405c80ab1cad01de2b6825b158629b437185dd0be624d44b08281017201da06fc00101be03bc300811f10fe27fc42b8a2b0c220c6c2ab8ec081df287c25382a51091037e3b280df10ad03a62f98077997a181c30685dd08f201da06fc88901bb15cc0e680b18a1625444e287a3157102063718cfb14da1eb449a847908d617742f880778e1a0a0405580de809b1b3c4a6857313d5011e43f8883110e14ec6b440318b8e13ca002c5230a7d00060028013008e247c000803110e201343108854808f00140098001008e24540c1804d10aa00c443880bd187900c614a8030809b0a740184047800a004c018829510e20ff414e8acf032900c60098005111500be3ca810e803732640fc81d512ad005603c8a31126100160028031002a02dc0ba8001053a0a5400d8869187a213200dc0e7006200bc14e8015016e05d40008477008e022c5578f230dc61cbc33f831500362c1407b808100a20c6c02f8b4307de1b44425864f049a05a41044047806200bc14a8015053a05d40008867009a20e2017c031000a0054017829d0126011c0588b6b00ed024e0bd87a101de1674214828d0c6900be00a802f008e024c058c0b1087a11dc05b817502ae2d6c37440b188ee02dc0ba800106321b8c3748aaf0ea63c5c4364093808e00bc0028015016e05d40008869012621345608b9a81270a74018402f8062001400a80b702ea000414e8b95008e024c23b802f062a1b8c3728aaf0d02217c6738838805f11dc5ca80b7005e250c557840d0666217a017cb95083a02dc0ba867f160a03dc040802f10be210c46681ef049a29ac05086d10c9e06f2017c67f0ece11dc20e80b702ea339c4228839109e022c0174093828a21a2023c295006300140188015016e05d4000888308ee22040948318806300c40028015016e05d4000831101ce011c0b58075110611dc44383190dc61ba45578f1880eb14bc077859d01fe07f41e2811515e1011e018801500ea011c1528b6b10f211dc0ba8001151a2d644284075800a220a023c031054a03fa018c005002a000402380311106220442b8e65128a25c2023c031008e001400a831101ce05ac441887908ee05d40008a8d110d00c60238005002a05d400083fd006239642578075110501de46a884d1a3a244203ac477133a0c62023c31101ce011c03a82af01ce00141fe853b0bda113c1ac81e7002a02dc0ba800110ee1f14440885711063a04732827304ea1cac37586d30ca20c5453580f70102073c7934075808e0a94002801502ea00044418881107601361f7825312922f12018c0b702ea00040184047972a001400a8879110602dc0ba8001150a0ccc39587270dd6253430e83148063024c444402f950a37e4026872a800b005405b81750002039c0028047005e0a742cc80b100ea1074028831b006201dc421885f04be071c138827c81632e040bd402f808e001400a80b702ea00040738075083a0fbc06e80b101d2014418d8077021a04c412f83150dc21b8c37286e7126a250c4ef86810d3a2d0c6238b0d13b6313c6248bf5160a03dc6348a7d10be119c19680d901ae00bc224861106ea155c1e38c710b0e16e2098c3ef083a02dc0ba80010f7a211442088391b4e04c2086c86d021a2142074c1610162037403a801501d2342456640e9816e05d4000815d01d2024c46d40e99a3a339c48e867f128603a2098c05f168609c423884810d921b4449d85e114e61b942fe8b05062a1c2c06c826304a2199206ec07507de10740238005002a02dc073829d159e0374028831b00ee210c42f810d9d6e281c02f4077816e01dc127883881bb2b3c002829d008e0ff406e885311b61a8443740dd959e001414e85ab00ea0fbc0238015016e05d461d80e901a61cac3698651030e179c06e8ce7021a217a074c0b71c4103761f7883910a6120c557805f0e5e04c203ac047002a02dc0ba800100ea02c406e886710962424668825f1429037600280bb8996398451740b1853a001203ac04703460012023c295000900c605b88d900ee2142002c0150622039c00280310176011c0748881016e05d400088770f8a21ec42b8879110e260453f80d90e561bac369831504a23aa2023c0e7062200c405d8005002a0d5469180b71102221443c8d21110d00c6002801502ea0004152883b110e097c5a44005800a00541888acf008e00c442b8a9310f100c61888047159e02dc440876500ee21e2002c0b10062222407383110176001403a403181ce0c4405880bb002a03745c08d231112322405b8175090622041f78215110a2c3461d887710ae)))) (q (q (q (ReplayFast.packedGroup 6 0x51e35a86eb062e07cc0fd8147046e164a06dc0db1bd906ce0108875053e044e2b48803037e2d543b186d3182a17740898f02835f05dc6b141a388aa178207dc08b0856131c267800281f303ec07c4187875a0d120bdc08b1dcd056e297859d03c5054e675857313e504e61fb83f519fe397c1bc41378aca04960e380b0822f053413f405b822e126449e844108220cfc02d40fd88220cfc07e411787160e0c08b857d1279045e220893d028215e41c68d51088212641f184f30992222c24c86150512110424c8411065a24f41f184f30992029c30a84fd022e155c43881cd024a2154143894f0a25049614d80cc822f04dc4d541078aea089c1ce850c81a7094c04e800111361b3c4a6864d0d92257449d81cd04e2022c71f8e0f0a1e00945628d010e1e07cc1cd8327007207540e98e03067a1bbc37886f30dda1bd42ca851907720d2c331879f12ae12fc170810702a5027601f8340804302742ae883f116a21d414f8803004222b46b28125114e2b3c45840218aba20fc0e38117111a09c413f86cf129a1934364898d10ea0a7c401808b01a622d46f488a7007e07dc0e881391162056c2f581a3086e00841a988b302f613fc29688b90b0212dc2878e5d065a22dc66b841882b7157441f81c7022e2234138827f0d9e25340698e048273034c0ad41178aba20fc0e380d3022e208c43a829f100602d414381390da21b3c4538a73129a29e44588d65115a056e2218e04827322d429c815a822f045c53788b6822f157441f80d3116a21d414f88030366061c2f580211166069c0db84ff1802045c45381af1aca22b422184930832262c5df84d902b204e20c3c875053e200c2ae8187107d06ce43a829f1006157441f80d3116a06cc2f6852f0a7222cc45381c71aca00fc45684a51ba2104c457832d06922f8a0dbcacf088a05ba0d9c8b50aba20fc2f58021116621d40d38c27117106be21b843b02dd069e2ce8e5a830f034c45a85ed0a72229c6b289b71159050e6ec8ad703ed04c6098883e824b22d40c388a70a7217b4092843d126a050a0c3cd65052a216a0a1c0e709ba0ff414a814310b5049601088b30e5e21d41fe84dd116a0a5442d816f0b3a396c4468b430da225b445a83fd052a216c0b7859d017a022c07385ed0f9e37bc317812d095e024c457844f07de107c4ed89b107ce0d1c196809106ed0086010809d830e216a010c1c70bda056c45381a3013a112c2218803115a02f4010409d9abe22c40ad88a70bda068c3e688a9114a200c04e8e1504fe0a1c08985dd04e602e445b81a708f211ac49f855f19dd027601f834901161b2436886cf0e5a257434f894d0a3e14641d383690a1630cc0e981d50a860f2404e411384fe0a1c13880b5024a044c44641a7900622c445387cd115222940d3827f0ae62afa0d3c34901161b2436886cf12a21cb44ae869f129a157c2b8851f074e30cc0e981d50139068e4578437087e22b46b2880282b717b4222844d089210f44568803017a22bc458816f04f629ac43a86d112da37345868e65116e119c028815b0c2906560458d5517e50606048806d07ce38ba069c8b501a6229c29c85ed01a6229c222844d030e03420a1c16f100622b4028814282ff1b243968d9c82f3273453f40d381a621d414a829f01a1034e43a8359014e22d414f829d100620fc01f8179086e1e8414a835510b610bc0e380d3130a0a1a0bcc875053e200c14e883f007e05fc45880a711522294457818710b6071c0bc828703021b443678a730c9a25340798ac503ee271c11681a51866255a0bfcd5f02fe061e14a887482ff03442218875052a0a7442d883f038e283424d80cc804300fc143802117f505e645a829d1bd220fc45381c7028905be64a88b882d717c42af860482c31bcc38c40538576014c31840478306011a0aec17d063d056e446885b04e207345d8851682af1df411f8bae828b00fc5524143817a3a1a098c25717d904a6009890300022062092c0bd016a22b42538822822b10dc1a940ef87060e2c2be40eb938a2c2a06fc383071615fa062c9ef14fd025612b8b0e80cf12dc2f287570e6e229c0628dad02de060404a8067084502563da87630f9a22942ed84550c46345c1cc809480cf12dc3ab88a71b5a1ec4459818102de03141e685e50f6a1c1c3e688a501a603ac43a8efb05ba3c6c1cc836a80c30ef43058594808b06cc03082c2806b037c01a804501de045440d817500ce214c14a8839016a073414386c90da21b3c4ae8a73129a04945418850824b20e40e6881b016a212c6f4850b10860d4c2ab817b0c2603c4427894701a62b2c6ec4115853a00d2077c0df006a011414e8295103620e403388530a6a0a7421b8de901260d5408e842f094612441478b311649019e0228035053a206c14a80671071037e00086ba80cf02d42b981cd17b900d601a883a808f0f345908d8e807710dc3d0868a806b00d406f82a501dd00d6022881f0eca05d430d800110fe21dc3e2887b110e011c42b80e11bd2137404580b5086e21e444081cd050e379c36486d10d9e24ec01a803b12ba29cc327894d0dca03c406b80d9022a0b7418a824b12ae191c332806704e61e0434486a7025222140ec859d1bde06ac31784d5040e0864228812482530d246db41158c6228042c08aa3110903be472885681bf207c022c00101be) (ReplayFast.packedGroup 6 0x113411241e983d2004c53041e9922a244c58481e90636204452988b1006a095406981e484ab094c04e88d483d3245451581e905ea0b1c06741e9922a28ac4178b09102222c40f48035016a344a0f4c9151612204401a8a2b105e02d40f488d504a6334401f8b8b0d9d07a66f48910800f001c0f44015800e0052096c0070259094600382e28447001c1114189800e0622127c00704c9090600389e8847f001c57c4233800e28c2118c00705f508be0038afc845b001c1334079800e01e2046c875103e02344434009800e00220d3c5150c3d060628a8180801f069c007422b95e2003a114c8bd001d055e28a815680a71454029415b82b6003a096c12d001d024e049800e80eb01d400742259542003a111ca63001d087628a86cc84372c8c007420d8a62003a104ce01001d07f628a8da483eb34e400741df83be003a0f2cd83001d078e500800e83bb37bc00741d99b66003a0e8c7a1001d072e589800e838b077400741bd8a52003a0d1c5a5001d05462d0800e828b140400741418a66003a087c51503c9031e28a85a680e314b4007406f8b3a003a034c5150a09016e27f800e806314541ab402d8a2a0d52015c52f001d00a61d583af0821007617a8630800f051406382b10f8e01c4037802b0052001c30d8150800f007400389c7018e1f1c14a87c3053e0a743a387bf005a1dac0c185d912f100b6034807100de00044e480070e6a016c6b4802d0faa1fbc01f825f068100b624c86110886050401885790e35007600e81450f9d007600380130e6a01a4038806f037a1d1c00089c90fe6031c08787e30bea1f1c14a829d006a1f0c13881cb0fce110c0e887a9003a1b8c49a89d2803b031c2fa80070e8e07443d486070c120e7c38381cb00d201c40378001139209c404587d10fb200746228cb51886190c33281c50e0a1b24016898903461212016c7e7000e1d1c01687d9003a1fbc650808f18be1f540078349195907463e887d9003a33020e5c0c70f8e072c16e8b34839709c42fa87d10fb200744b886e10dc61b5449a8961056607143038545112906f614f87c682a30c34148410f8f8e001c0878739028a271c000829f0f71051614c87c6821f00b40148437085d031e3e3807100de01a4015800700522ba45d787f705220bbc00989c680ff07340624031891629942648030801f2f64007402f816a3342007c00f109e204c0e882a91165003e5be815100fe2464409800f121e076443588b3000223f40178467093620c40ba81f5122e37a4063402f83b222cc0a8886b005e059c64340c791ae3a6c0a2402f902622cc00088fd001e243c00981e703b20abc221891b02a221ac3f584fd078e00bc06389171062097c0ba898917d61b9c44e869d1642396a063c8b30026246c007890f1026000447e844303ce0764157807f12321fac08780c682a3204c0ec886b017a23f4053800f121e02d44d68830821f043c0cb802e80ff204c007890f03b22df4459800103a2004c47e81e71236016c2218499055e235c03f8361102600fc007890f03b221ac3f58287154a1b3c0b3864d005e34fc48b407f83b23a6a007c00f03c501de03f8368801f003c48c807702a20aa4063407782a2245c0ec886b11d223143f480771165003e5be800f02a2245c0ec886b1166000447e84a71062004c0e8825f037a16b2007cbd910260544007891916fa22cc0e881e7018f245c2b281ca801f07644358bd91026031c00788fd03fa111410481d11166286c41880b503f2227413888d7041a2dc2104c1fd001e23f422288d717b2204c0a88917043622cc009820904be246c373869d008d086e0fe800f11fa111446b8bd9102600fc0ec886b143620c474d81ae801f2f6440981d910d6000445981f9113a09c40078e81143220c2007c1d910d62f6440980bd000222cc0fc889d16861b444b68c210d9e253434f81fd02a2245c483843d11ae0f340ec886b11d223143f483330a1e14241b5800f194507f65ec881303fa23f40008ed6843309c4740421588ea27da0fec0c70829072e0ec886b109e3a6c05841bd83b23a6c0e541b785c20b7c5c489f681a3097c0ae40c7818e2f640ec80d0818f07f444e80a702a2245c0ec886b16fa22cc009891b037a213c12f81b717d6031c0be8830836f054448b81d910d6204c61481b6841b08341558812841b054448b81d910d605dc14088850da21d4c6d684af096e25fc48d420982a2245c54081d083fb22140ec886b03fa24640a8891717b2204c47488c50fd201dc76a41fd97b2029c40981d910d607e44598183190e07420fcc2c70c2907d60ec886b116607441c281ef8dc626220a8c1511dad03a60e380e883db071c0f541e985f60dba0a8c0131236054447e81bd109e37a446b81e9106205f40ec886b038e078c0f5c03f1ac50546000881303d220c40ec886b11d223143f481eb08ee03045438aaf0e561b8c3a686d302ba31944c78e67045e054470c41e983d22f64009891b037a213c12981d910d637a446b81ed113a027440941ed97b2004c48d81e9037a213c0ec886b1456246447488c50fd2204c66786e3126a25844bb81c50bba398a0dec1e7037907ae6c088d683d323f400081e397b2204a0ecc295110904ce598838c818b03145b6410182020ad2066c1330199074600980351235072e48d884f037b0ab40dbc0351025)) (q (ReplayFast.packedGroup 6 0xd0a1cdc9df00310dae1cd839506d50456015811503d10f4e6b88a95095e18bc2c08d9b0a32137c448422581760892060ce650182283a1e8c5690a16278457643c984e239521e2c2390b2905ee0bd831a878711344b942fd88be0c5a0c0c2fd03010dd60d2800884970e6c1ca8362831b066c0c680788377252c1ce81bb0c7e092c1ba43c185de01e212cc2ef0619092e12c824b06810efe4908359076d0ef63e581d306f90eee12f8d3c876f06641db42d585aa184430984a705a622e409483b9853e222a16ac2d510e2155c2bc83b90c2a0b3476088a285ab287c16a8df30773125476e42ed85da2bda1dbc28102390ece140861087630b8c114842a82c31a744a6850d02c216fa1d6c19700f10e8e24a8a1e86a3256c1e141b184ca077418b410f8362043a0f9c1f304172b5c6ec4139827212c419742058386096c2b48183192e32dc37086e30dce288c01c80330daa1b044ef869d0442041c2868aed040e082c1028e03067a160413c86ef0c620d441a282dd0bfe042415a4103820604141be439d85c234d21bdc30905ce18ca0cec25f191615946a6418f831e067403c418185c610aa025c2ed06f606040254399845217b21cbc6d317bd0e4e0f5882a871f0a6443f43898b8618ba1aac2e30c65042e173862d049e1742008c1c712a625e413886c90d9e1b5432689e3129a2b1411082270a26041c008820504c201f4170835502160ad21c3c0bb04520d4a1c2c013107d0e0e19e86f306850dfe16482ff179102060cc85ec8007000c04041478006051a0dbc003036d04e6001813883b7000c0ed401b8006006a1bec003127d0de60018ca08143000c0504261800609821bac0031cfd0dbe00189f086c3000c731435f8006397a1aec00311290d6e001868e86af000c4ab4355800630321a8c0030e110d3e001870a869b000c389434b8006191a1a2c0030cc50d0e001870c8683000c3214211903e030443f41f580021ffa0cfc4cf101d0556177819d02e5000e00181f482330b2418640c985fe0c540048415012e119406480cb0512055408c819f00f208445954097862a025c189433f85c6334a182c2b9060907d6430829510f501d6152807500560a541a981f4860b0c141c6433b8502185219ac003080101d60498074819f0bd4067432f8bce12f2194c5691b25090e140824286471374255431d89ba113a0d0c4dd03410c5e26e84d482e713ec0b9431589ee05ca189c4f302e50c3627e81728337066c0b9419d833a05ca0c5c18b02e506360c68172831f063c0b94305891a05ca17fc48b02e50bf6219817285f70f7c0b942f187d205ca177c3e502e50bb61f1817285d313b40b942e7899a05ca172c4c902e50b8e265817285b30f740b942c9892e05ca160c49f02e50ae624e817285370f640b9428d893605ca0cbc19702e50a162508172850312640b9422f889605ca114c43b02e506662218172831306640b94121888205ca047c22f05f20622001c003011e21141428809050222a400088df03ca233401f82290e0e1ad4146802b02410a36001828510120a04454800111be0794466801311ea023c13d82af108a0eec08a8d69041205cc1c488ec84530ee41db8368824316cc47640bb889205ca047c2ad1012079c15488a9002600d447a4003850a0484404808f02e60a0445480030002060c01a88df0452233405d84450bd908a61dd83b9076e00fc58e40bb877a0ee429c88ed0aca0652047c28110120484045827b1152004c47a803504ee0abc05d8031011e08a4466408f811e04dc47641218242237c14088a900022024142c29f10f50a0614c887a84530ee41db803f06d208a437e412191e20ef41dc83b7011604840b98443093218442ab8195136a211407088ec824304843a5895d0509048647883bb076e1384628846705020484138831b0eba07e4413817d11510a0604582290d9104861dd83b709c23144233828d104e0484140428d8eba226c449422992ba08a2142c08b04530ee41de8518836722844bc885282df38ec47f411583ca04542f64067826e247a001c0670006004c573400380ce000c0098ede8007019c00981730116000c094881902de340c46e416f80260d646f48445123e17b414281c704be16b441b81311456034c18d4131826e2482033c067004222dc09b840680cf05cc45c80210116000c0b781b3063609c42fd822900ce10dc5088009014e0a043648da90289019e253887500ce36ec14688ae80cf22bc0108803088a229c03386b5053a04c2146c4b7004217ec13882810d92263461282228453008445c8803104602d40bb8229088a10dc45388af10ea019c14e865114ee20fa114c80302ee02d413888a50f9a008445c82810d921b445398753051a08a4457428d811602d413882810d92263460e86d10ea605dc2fd84b719da1a1470983931bc2345a114c803117217ec0108da913ba08a445341b38c02008414680091d5e06cc41f428d9046022c0018803016a35cc01041e9841207d2003c2f9000d014e180805282e707a40b940cf85f20a34067416187220cf40b083d283d303740f4427d84a609f43cd428d831208ba13ecdb50d5907a60f4817284ef079c01a426783862db2132c06f0c5d098e0378141013318c431785cd01320594119823d047e0c2a12ec2310c6507a60f488fb14c20004584881084ab) (ReplayFast.packedGroup 6 0x1a7c079807706ad082e154829905560afc1c7883b1aca1ffa104c2a90b9106760ce8b8e83eb252c18d41398716059200ec02105320084154888b004204e41c782ab057e00744404139946620ec0e38d6514d621e4368896d1b9a2e54440401d9076071c3e2887700420aac6f481150ffe21e403d834902862f8c0e981d506620cdc09c8581003a07660a685e882730d240458519032a1d9c3b6855f13be1a7c38183a70271072619c885083770a540dc40618bce01820dcc87503ea21fa0bfc3ef066605fa064c2e5019105e61998178833f004c445416b87fa2d1c47f888700020a4c45a406186920fbc23a8333080a1c8439387250e5a257434b894d0f462a545268363156605ac1ca806082ff10140238720826b1aac43240518ffe003614c8051053a1fec40180131032003440a8295022a024c0158209001e09943fe880d101e0d1c40084af011605fc4bc400d90062e8c0028051053a1fec0cf880d001a034470d847708f500363fd825f0026206440287f9026a2004006855700210036308805b0019067e009881900a20a743fd800503ca201c0cf83cd04be05f406886e70dd21a743a98a5f15de16042ab862f0c2212bc273419f84be004c40c88050ff204d44008569002101460288299100501465d18013103206e414e87fb165e06ec1808e5b0c6616042cd80511bd22ed440386110aae15ec0ca838d0692067a028c013103204d43fc880d00a22eb46ad41bb853a2cbc13d87fb0026206418881b9000a200475b89790aae1b3c3098611129a143c16b8495001a129c0b2880d172a31aa0dcc2991006004c40c8815052a1ff414e87fb165e15a41e88eb70b022ada091c2571b0903b62b48b528187030c37586d3037503161758222800b3bcc002880d03320a0414187fb038628343fe40058a3a200c009881901da20540028807017617b429e85690ff62d540e187ff0ec60a5436987fd12f2356c18d81350ff101fe1d8880e800b01fc3fe835901da205428e880304b60ccc2b48005101e0fbc15287fb0386099c06287630ec21b1c4b6840508ce287c09140058a3a200c009881901da0b8c1cc862f181e001203fc51d1006004c40c80ed102a01fc407835503620c6c18087fe80ff03b440a807f0ff20a143ae880103630ca40a0c94f113501fe1fe80ed102a386c03f40ed81da2064009851d100503b60768141060a299c1748cd2828318442bd8579071a0b94132855701da050418980bb07320664403880f101a068e559819d808e1d620a0c57b0af20e34172838881db03b4308857b0af217041c682e50c5d03b61408305101a0cfc4078539100e14ec0158cd30ff608741a480ec8217078c132814102160b9413183a504550556172815481bf076403783e3172a289412a82250c6218bc1b681dd03620bf42e88321047a0abc06f8e75061506461ac83c3088a04b6407800111f103d64448013053222da063c2991111021601a87fa80f7064441d4077810a01da039c857003621c40098be4808f179c1a4872d12ba0d9454a401b8d960f5c00d885b000209dc432807303321114023885e80e701cc42d82770036011c00d807306b2216c13b80010bda2f3443680e7055e2d0412c819d0436159441c8865018e025c31882e717ae16040d1812d05920bec2db830d0f1e0eb437589891039006e63987fd076e006c639807b00e61ff441c803f07ae0bca06cc1830bea266430484af0f5218cc37582dd12e1035e12681d506a2310a03dcc73048a1ff200dc6cb07ae216c1e9886701ce0edc00082af10ca0664222885f10b600d41db800110ca045442e803f0692060c3e0807b01ae006c0a18be303a6075419b8356803700fc0dc81c906ae006c0ea820a81af179c07a8c750cf9006e06b863f003501ee03d83cf047e268c58e401b81b20d04126801a87a710dc21f886500021ff2179c27d10b5025e17282ff012e08fc319424590de0bcc1228865033237a41d98ee50af23b82179c2f310be01cc2228865048b000412243bb87de0ccc1a485e707a50bce1db82f310710ede154827710b50bce6818244808f20e40c1886d16820eec023425990de0d641eb885b18e61ff400083b710c909161eb885a8147028c1fd407380e62c02102c45d199d01ce1eb885f10b6004c4388a2510da0f945a0885700e621bc0ce8565107218c42c085b71b6a1e120cec85b002621c416e830110b217d417940c78c5e18cc2c082dd033901ce1eb885b0026215c14f87fd0002217c43883e510722894436885d0f8201cc183823f060221640638615128e08141d68258818f0f5c42d80130002219442f887107ca2894436883910ba1f04102828080e701cc1eb885b0026350c438407387ae216c0098857053e1ff4000886510be21c451283eb018e01cc12282470c660fb436283e917ad0fb626780e505210fae1eb885b0026215c14f87fd0002219442f8871144a21b41f2883910ba1f0472d862f10b20fac5eb820505c90fae50183e9894610421f2c277181d09762cf85d1047a18c20aac15504b90f5e14c885680830f5c5bc804080c3009428f851904722e1c2ca80610ef212d41a741658b36059466943e383ba01bc2e6822d01310eb60c583ac87bf38fc42143dd96a22e0a1e0c28d0619063e0c78315061a0b9c1e041658c62059418b43d9895e0cba1eac5f10be6))) (q (q (ReplayFast.packedGroup 6 0x22ec1ef81c712f2157c1b7893b0dc61e8c65a81b70631011e0c1801b04e200fc06c868508f211ac05580471182071c0588c590abe0fec1a140478692330c5ef404591b6242c0d98349072d003e1fe800d004e00742d58007004201141808e5b001e2cc43198581095e011c14a80350036060c0e6804911b600fc0f5807f154a23ac4674049840a00d2001c63f0005011e022829d001a1fec40b81c319e215cc2ee895112ee0a5400d40458ffe003400e85ab000e008413b8085040a2222014c5ab000e008400e800d004e09dc04288891822060c00d8879007e175c09281c70abe2a9405c80ab110200fc1a4814310ee1f141de400d80a216ac003802100520c6c023800d004e01941c580490596006c00e818304ee04540e6803500d20c04022863280d3207c0f5887880cb00a418d8047001a01a40328cbe80d300a418d8047001a00742cd81651cb60afa024c0290636011c528800c808f0b340c2400d800e16ac0108027011e00740dd801b039a003401a8050801b079c157800d030600041c940298b56001c010861b008e0a740068001009200a4424800101a604d2024c04700d20a540244069804e0a7408a802d086e10bc772811d051e128c0994049808e0a742d5800700420034042801b003a04e465f85ab000e008401382710aae0f7c01f80e2808f007402482bf0272011c034801a80db077408a8071038a0c2a034cbb50219011e02482bf004e00742d5800700420a9403a83b5010a094c40f817d10f21ffc43b8881007e070c0f08a9119ee07cc35982df03a629cc04480b306ad00a6013801d005607441f18265063a15e42bd8bb8804f37a46c08007004e0f9c1ed8029047e06e2014cb310c6218cc1c6859f09a201e2013cd810b56001c0108de9005201ac013831b0ae624e43d486d3113606ec00d4027804e14e46f480070466005459881e30c66058c0af84d109a600c4034838d008e174c1d5837700da055c0dc406d800e07fc0dc4047804e08cc0f180150c66134c01880690b56001c0108de9025a00a429c825d003a09bc13b804704020dda023c06b065a15cc0234069804e08cc0f180150c66134c018853904ba37a400382ad089a09bc72683728053009c29c825d00f217b4226800714ce37a401485d304de0a740dc4029800e15ec1c684d10c660c240dc40278a7237a400e8007144a113421e8139004e00a403485570af60e3403681cb03fa0ddc19681870136068474883a3059a006c18d81cd02821442036c5ab000e008400e8a25087a04e4226802900d215ec1c685391bd2009c036824904d6171404286310c5e0b742318077028a085c06f877d052a003418d801b030628544bc407783fa3902034c5390052009c5128de9041a07f408d40298b56001c010801d1bd22894226806b004e10f40c8853900d2006c0e685730052203402383ef065a31641bb831b037200c40074029800e16ac0108277005101ae40b8001120101a66f48a25089a001c0dd4047902e203423a83ef0e521012013ca250a7202440e585d10ba6155c21e844d00d637a400e85ab000e008402383170c5a118c0138049052a006c75b831b034e0b0a024c0070371011e6f485ab000e008401381b9052a006c75b8ae50635009e035806d004e0124042402981d2021200ec01d00ee001c01481e7008e0abc060806906020c6c00d85ab0042186c75b80d3000a15cc40b40c18052079c01581d1070e07a2047c8070002234203fc08b06922f7c36989770bbe3522034c007008e01dc01486330c62167c173835503ce0abc072810f052101160228068808f00a403b801b053e08bc020804716620d5431886330b3e0b94173818d00f20bc4047830c808f00a411781d1008200b414f80770036001c06480c1067e071c44080470bba0534119819b05e20c34233815311120a04142807e808f25ec71f86c90aae15cc0238889076621fa064c0fb05ca18bc2cf818d062a05cc17f82f104660c6c4bc86c910fe011c44040c181820b641c640c1808208bc14f802900ee006c060818d0482091c18185cf029a34ea060c30d02e60b8c047c1c711022f241bf82c100ff21fc108817880830a7c43c40298b56001c010803500523014421402980fe16ac0038021006a010404782ad045e21242f68029166218c431980c90b3e0b940c68119164900a606080c9005218bc0b9859f031900a6172862d164a0b24014830d0482173a064c5c705b218bc1728b248183140c38f408f901a1fec0cc80e080ff16ac0038021006a0744117810b0ff501062d58007004200d4016804100fe0ab41d8884a808316ac003802100ee006c0ce8035039e0ccc1a4817f008e068c1cf86fd149a01041b14077939e01dc15382a5052a16ac0038021010a09f401f87fe80ef343c15385ab000e008400280010d5606641d980c91d91007605d8a24800f01dc047826d046208b4319829905ce001c134801d1075023e1048077172a01dc17c80f3003b37a41c782a300360a6429c83110c3616ac440801d1112023c0df80cf011a053406040f38a7202ec0c7815505d9023e2f682d3058e02ec40f8219063501de6e580770546006a03bc2ab05320d6410583530412079c0ad83110b5622043ff8077016a207c04682d3011e076444440778692071c01f8be3066e050c0ea81d310ee0a1c55286d114e6) (ReplayFast.packedGroup 6 0x760c4800c8037095c0ae86e70d3a1b9454e86e313be1b043488001038615a43ef870f020e143404a812304422dfc19e82390352151c3778e0307061adc1a280a908da05a41074015849a3b42006c0230ff2207c14c8823000220ac14a8015033201cc2b78773001a090c50640158ff2208c039856f1036001c41987bb001f071c0c1800104be2a0454f86e3007e24d41cd400d8ade206c0038833026e20d2003c0070b56005401080131dbe001c2d580150042004c00788370036003440c8183003a01cc01281ed11b900960068015000e16ac0108de90251007600385ab002a084c010400f803616ac00a8021000e004c16a800d0042004c490881911961fd4445829d052a215403981c704a6060c64b89970dc602ac49a896101b6003a00ac0070b560a8c14c8073002a047c012831111160234169812f01e9005600e80271bd2003414c8209054601cc00d87ff002a21e2013c299103d007615180730532006c00685ab071e007418887ff011a207c16282d3063604f4444402586220534581808c803b006c14c82a300e60e3c00e800d0ffe2704444401d801a0a643ff82a300e6003470d838f0036009418d82190039009600d8177071e0034151811f00e6386c23b820905620b1c30a8ec5039a33441d78e9f035e3c8c36883230cfe007c019864f12da11440788127065600240a48111034a18f200ec01b02ee11dc10482a300e60a6418d814d1686017c5688aaf0d921b442ed8033007219fc32780f1024e05a437c86d5039a081c15981ab046e028200dc00d000e16ac013801b0042004c09483bf1bd2237200dc0250052007429c801b172a00c200ec29910f200dc01582a300e60a6400e800d110200ec6b2838e806f00942e4402b804a0a6441d82990052009c44482a300e6073443c82a300e6007401f83491aca2f8c1c7832d03320a0420840298532001c0e8822911160a8c0398029044a007401282bd00520e3c1518073003a073453586d112da1b2405e8299004e0fbc5868467111207e40bd402983320742013c0070b56037403982950546067c0104025801a001c2d5853b05520084040812880370034003801a803b00342d580071032004c28e8020803702ec0254015837e0c3a007c3611bd60f52006c0070b560aac01080130771001e003801b054e0032003c00f000e26440064007802a001c00681c7003a0ccc5c787630da625e413f8d5b0636177c5fc82cd00470a7c40f401d804e01040064015801a009c020800f000e00742d5800d0056008c14f8025002a00a2012c87708ea0ccc57a87670116009419a883a8057003c013841d06a600a4003801d01ba236c1dd88528053003401582ad03d1008e485843f15d5003e156800c800f003414f802710f2003c006844703a2009c016829f000e220407c89b6800f003c006829f055a20ec006844703a2008c153801b0b56001c01081c704a607ca011c01d083a04e400682a70036111c0e8829f004600a401b85570abe22241928610806f071c1a4850b1c7e06543ac85df0b021cb41ec862e8053003414f82ad1075008e00682ad053e0a9c00d8e17001a0ab414f883b0b56186c00e800d088e0744153801b01160ab414f804510ee0d2401b802907ee09d401181d51c7e09fc36486d10e5a1a7c197824b1b8100a601183490c7e00a43bd850b0eb225740234037866e2f8c01b883a8053008c1a4863f00521dec56f87330d36011e1e28518808b074c41d402986fa0d7c5e0824a801f003c43f40158b520742007c29f001b16ac0038021003a003c0068135002a21244068183004e023c01f8c8e801b001c2d58021003a0034007806b08ea28a400385ab00420034007806b002a000405687fa802b001c0078015005218cc18081b880530a9400d800f0b56001c0108277101a003400e806b08ea3c8c40287b70636085474b80c30f5100562d58007004209dc014800d001e01ac00e880d08ea12bc2698015049e0c6c10a87a70ea613841e3804505b500a6007880d100a00a42d5800700420074006806b004e023c030812c802b011c2cd8045099e134c1c6801507c20942022c00d0b56001c0108277001e203400e806b004e011404740478b56001c010800d001e01ac00e8277101a009c047853b013201162ab8aa88053003c0038027003a074418e80930371003e0138007001e011415f8353005201bc015806d03c500a60238045057e00a43ff4047808a0afc007831b004e00742d5800700420a9408a808504a621e43ff8877110201ec0c18ccf01ae0d245648a9f0dca06d40e08701074e0d5a022c295053a0454007831b0b56001c010800d07fa009c00e801b010a01143db8807100a205c5d385f504e2022c364893b0daa257437287a3073a310c44789f712720d041a5847908d60d342a185451546178405182b6808b00742d5800700420a7400d8085001e0c6c0138115005a003402384af1a5e18bc2c0804500921b244bc404983060124138803f0d0a02ac05a85f5095e022c36a8c3516ae17d40c1897101060ad4372845902961c041b5835a808f003400d801d0b56001c010829d010a003c18d8115004e01940238581003a16ac0038021001e0c6c14e808518ee2e344b84065830609c421b8aeb0bea012401f899916221a12023c01b06360ff40228047009317d40c182710fa6)) (q (ReplayFast.packedGroup 6 0x15cc6a9808480170024151801100e6002c00480c7039a0134535400b80e600240068015004e002c5b9402796ce203200ac193012500360038bda8017095c2b981cd157a2b1c71189530a9e1b0c113822100fa002c10180590cbe195c02181b100b60c6a004c0830012079c0068ef300060054039400d855a0026004883f0cda20e40018b728013020c0138029052a020c0138029000e13d42d58083001a013c013802900be06642f68009007e2f3444483b30676152c1448048807f06642d5803f06fe22241d9833b0afa0a245018412801306642d5806f11120a041d9800901de03f2037c09302ea21e403f8cf680bf003404180270052017c031c00709e901260908049071a1b14164841280bf00a414a8db503de1ffa014c0290122024a014c08b00e5009e01382a70106013c0148073053e097c0e388890766155c71186e50f0e322c04085b680530a9c014404f810600340078001009e01140008093090628a407587a2809f0a9c007800d00e6001c14f8887038e30246ad402980e6001c09b8bd2801b017c00680288077000c3368838801b017c0418071001a024c0018d10801b001c02f8083011601cc04b800f011a00c4012857304a6070c037831b00c6013c0b3800d00ee0c7c03c86e300761b0451d406f8ae6070c49c87a90f4a1bac03784f4809f15cc12981c300d20a2c027822713ca002436085f5035a1b8c18d8c790575025e000808c8127001440b407180e200140478091800601ca045c003026e011202fc9910116001c04f819300be0c6c44d86cf129a301c5e9408f93761852045c08b013d023612981c319d61d8c3758147063d022e003829f107604dc443405b806a016c15d405f80e2017a044c0350081021e1e683dc805700ac020405f80be1852042c1c71486144a041c875052a216c43a829f0aba20fc08980208103160403fc2dd008101ee26d8d590c2500360c5800c80ef065c0064071850a0032032c4a70019017e166800c80b70b14006405385a60032025c2cf0019008e3198022808318c4011403f82a2008a01dc303004500d617a802280570bdc0114015854a00aa008c38f001f004445640038006004c01180350002004400786cf005e25e4043800c801f004c0118035001e000c00080110766155c4a68b54801f060c0098023000600d463d86e3126a06fc0008011001e129c3ae81f4801f004c0118035001a02d462e4003802a060c0078013004600d41298ccf190e00ec02086e3017202ac13985770ac615b44b0806d002e000a00ac00f002a004c011803503ce000400880e704f60c4400381990bda01c4157803f0d8a0e345e683a907420c34189815905c6014c00483ad060e012a029c0e7000200440098023001e0664188827b006a079c00a8071007e0e341d483a1061a059c230800c807f004c011831101ce09ec01a81e7000200440cc85ed00e2001c00a805f179a016a016c2e10201005e00387ec802b005400b80b90306004c011803504a6333c01d80410dc61b942ee856d0ac62584340806d06ba316c3bb4015802a000403b8010802f00540008011002e01da00ac0a7002a005e00980230306321c01a4015802600040088007004600d40f380e704f60c440cc85ed055e005418d83011cb60dec1aa80e5175e06f402980cd02ad00560098023000200440cc800700ca01b4053803503ce09ec4b586d10d9e193c4a6801517762fcc28785710abe1044233828d001a05d4093812b020a005c1c14015814e25ac367864d0da229cc13d8013004600d40f38007007e00545dd809d007a07dc12680a701ee05b41ba81da802b00fc1ac86cf0c9a1b4434f8a730fda0004008802d002a0604484834901ee31a41b3836902da0e441bc40658026008c09b8034801f004c0118035000200443f888c9000e247412f800f038e0664032807b014e0a1c36886cf0c9a25346ee8d3f03f61c3c61188db0072079428581d503a6143c2b3833d1c060e0c377827507f20d1406a81090ccd01ee0008417002101960098007123a1fc40118035001e00040088199038e0cb403d804900be211c46d405f865a0c44073827b0026008c01a81e70002004415781990bda071c362837100ca143c3b186d3050e02d400683ad00bd01ee0098007123a1fc40118035001e00040088199038e103c50640778332105a03ac2e5004501c60cc8097055d01be65a864d04be2a0469f870f02c101b600388c6808f049c09580550205004609a806d000e23fc70787630da621fc0e683110ad205bc45f806f053e0a744068849008e0042037c0dd12010046006801104861d7418d406d96ce001c47f801300461f74406800f0069011e13d8047050d01ae1298a2302b901a609f800c80cf12540064065860e33e2030c06b116d017e0cc83c0809703940ef404985fe1052023c0b7016a2192022c0071029010601d831f0bba34c201dc5d912ed00de00381c88063032c006402b854600a61c2883f010a008a013c00717a5008e0118ede804b0a340064023814a21c4012802307722064003891f04be0004481800d119604c42b484a700221d744514025804600344458025004e2482012c8b905a6269c01240238046222a013c0a510e2001c03340259bb622e414f81288047008c367894d014a21c40e380071506247a011c0a510e2334405a829f1031) (ReplayFast.packedGroup 5 0x8005018a000a002c00100260824041400380120004009829900410006111800105460004039800f000a000c70789c50f0e03fc18d80890b02048a001c007000500160078073001a0004002800b0022383c3b186d3005e0142008c00700e620540368017005e05dc05a86c90da21b3c327894d1a022d542ab85751d8a184418d8467043e011a005c001001e01cc02980070c26002c2ab802b0112053471f400f80e6073400780370ad200440588852802301cc00780371c1e1d8c3698001000e00343fd81cd002a002c02982c700210056039802b0112045a008c0b507920c6a007c2a90001003615580008007037448e400180020a94041800100e6000c0eb4001800200745b98001801a020c000800300c601ca000c00d010600140c1825f038615a4000815d196e1b8c00f89df0702006a000c0830ad2097c0e1808703060004011400d801e0114153800c801f020c00780050ad205f40e18253063e01ac54f86e10dc61b94373801f0daa1b044ef8a9d0d3a2dfc11082270a1a041c04a85b7046a151c02a83270352010c32a86530d7218ec1a78345041e09e42ff802c801f004400680151376023c309806700ca3b240b5800e802b004400685ab137601ea006c083003200140398cd9002a003200cc073000a020c00681c304a615a471186e50f0e1b0c5ae831f01da048c1138171079608ec1308ac510fa1ab200ac1c702fa097c0688997153e1b8c37286e70dd202bc05f801f126a277c54e8e230d3a1d4c2878977184600646ee8567064e09cc3bb837d007a297c6d68239096a0d02008c011002a007601d883e802b00440028015116e1fc4464801d0036001c48e401d802a004445b800501ce0074030402395022a7c371803900661b044ef82270a1a041c6018058803b001c0e1891d0ad2094c001886f0062007428681f10ec500760e18007123a15a404388db088a26ba00ac0110106081400240118eb6004414a87ff054e004606e80728013001c443400580120a64002400b8016184a002c015000a008a005c4db0275001603a800b001200540088005000e010400e82d100a60b1c18d8073016a0f24443401d8c2a0ae402b401580120a8c0048035000e01cc0a68eb1110d004615580088017002400582971112002c00482970016002415080dd10ad002e00482991112002414c800b1076002414c82a300e6004405a81c7050e1b3c4a680071c6a221a008c5cb0011002e004801d00160094008804b006201a46558121061a0bbc14d805c802301cc0e6800b0012001c14c883b1112221c2b9801104ae388c0a686c3029e016a008c0250332))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2216566 : (runProg 6 (evenMask 217) (s2216566,get4 s2216566 0) p2216566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h27 h28 h30 h44 h50 h52 h58 h60 h64 h66 h73 h92 h113 h124 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2216566 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3944,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u92 Z1013 92),Z2126,Z3158⟩,⟨⟨(R u7 Z340 7),(R Z4042 u27 27),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2347,Z3434⟩,⟨⟨Z602,Z4138,Z602,Z602⟩,Z1592,(R u121 (R u113 Z2529 113) 121),Z3654⟩,⟨Z776,(R u101 Z1889 101),Z2806,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3964,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u22 Z1098 22) u30 30),(R Z2192 u44 44),Z3231⟩,⟨⟨(R u1 Z398 1),Z4063,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 Z1431 92),Z2371,Z3498⟩,⟨⟨Z665,Z4167,Z665,Z665⟩,(R u92 Z1637 92),(R Z2620 u49 49),Z3707⟩,⟨Z807,(R u101 Z1932 101),Z2843,Z3875⟩⟩,⟨⟨⟨Z162,Z3985,Z162,Z162⟩,(R u71 Z1171 71),Z2260,Z3324⟩,⟨⟨Z459,Z4087,Z459,Z459⟩,(R (R Z1498 u89 89) u125 125),Z2401,Z3528⟩,⟨Z705,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2700,Z3752⟩,⟨(R u22 Z876 22),(R u101 (R u71 Z1997 71) 101),Z2886,Z3903⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4023,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1201,(R u101 Z2311 101),Z3380⟩,⟨⟨Z538,Z4115,Z538,Z538⟩,Z1556,(R (R Z2456 u44 44) u64 64),Z3614⟩,⟨(R u71 Z748 71),Z1831,(R u50 (R u22 Z2760 22) 50),Z3782⟩,⟨Z961,Z2053,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3949,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u22 Z1030 22),(R (R Z2141 u44 44) u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z360,(R Z4048 u27 27),Z360,Z360⟩,(R u92 Z1326 92),Z2354,Z3443⟩,⟨⟨Z612,Z4143,Z612,Z612⟩,Z1598,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3661⟩,⟨Z787,(R u101 Z1896 101),Z2811,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3970,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1129,Z2201,(R Z3235 u64 64)⟩,⟨⟨Z441,Z4068,Z441,Z441⟩,(R u124 (R u92 Z1438 92) 124),Z2375,Z3506⟩,⟨(R Z676 u30 30),(R u37 (R u1 Z1672 1) 37),Z2627,Z3713⟩,⟨(R u1 Z823 1),(R u101 Z1936 101),Z2858,Z3879⟩⟩,⟨⟨⟨Z186,Z3990,Z186,Z186⟩,Z1182,(R u124 Z2266 124),Z3331⟩,⟨⟨Z482,Z4099,Z482,Z482⟩,Z1532,Z2411,Z3563⟩,⟨(R u7 Z716 7),Z1773,(R Z2722 u49 49),Z3757⟩,⟨(R u50 Z880 50),Z2022,Z2897,Z3907⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4027,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1226,Z2330,Z3386⟩,⟨⟨Z547,Z4122,Z547,Z547⟩,Z1568,(R (R Z2460 u44 44) u64 64),Z3618⟩,⟨Z759,(R (R Z1843 u44 44) u52 52),(R u50 (R u22 Z2766 22) 50),Z3787⟩,⟨Z971,Z2057,(R (R Z3024 u27 27) u60 60),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3953,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1060,(R (R Z2164 u105 105) u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z366 71),Z4053,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1393 u89 89) u123 123),Z2361,Z3452⟩,⟨⟨(R Z625 u5 5),Z4149,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1606,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3668⟩,⟨Z796,(R u37 Z1906 37),Z2821,Z3833⟩⟩,⟨⟨⟨Z152,Z3975,Z152,Z152⟩,(R u7 Z1139 7),(R (R Z2222 u105 105) u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z450,Z4072,Z450,Z450⟩,Z1447,Z2383,Z3512⟩,⟨Z683,(R u50 Z1724 50),Z2679,Z3719⟩,⟨(R u113 (R u65 Z853 65) 113),(R u101 Z1941 101),Z2869,Z3883⟩⟩,⟨⟨⟨(R u22 Z261 22),Z3995,(R u22 Z261 22),(R u22 Z261 22)⟩,Z1191,Z2276,Z3339⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4105,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1539,Z2424,Z3569⟩,⟨(R u7 Z725 7),Z1799,(R u113 (R u101 Z2738 101) 113),Z3761⟩,⟨Z917,Z2031,(R Z2910 u128 128),Z3913⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4033,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1242 57),Z2336,Z3401⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4128,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1581,Z2468,Z3633⟩,⟨Z768,Z1856,(R u50 Z2770 50),Z3801⟩,⟨(R Z991 u28 28),(R u57 Z2070 57),(R u57 Z3110 57),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3959,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u22 Z1079 22),(R (R Z2168 u105 105) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z370 71),Z4057,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u124 (R u92 Z1427 92) 124),Z2367,Z3469⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4160,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2615 u49 49) u52 52),Z3691⟩,⟨Z800,(R u37 Z1910 37),Z2833,Z3866⟩⟩,⟨⟨⟨Z158,Z3981,Z158,Z158⟩,(R u7 Z1148 7),Z2254,Z3318⟩,⟨⟨Z454,Z4078,Z454,Z454⟩,Z1476,Z2389,Z3519⟩,⟨Z700,(R u50 Z1729 50),(R u124 Z2690 124),Z3733⟩,⟨(R u50 Z868 50),(R u37 (R u7 Z1971 7) 37),(R Z2882 u52 52),Z3896⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4018,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u22 Z1196 22),(R u37 Z2291 37),Z3359⟩,⟨⟨Z500,Z4110,Z500,Z500⟩,(R Z1550 u86 86),Z2433,Z3610⟩,⟨(R u71 Z740 71),Z1818,(R u50 Z2754 50),Z3775⟩,⟨(R Z942 u27 27),Z2048,(R u57 Z2922 57),Z3919⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4038 u27 27),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1254 57),Z2343,Z3425⟩,⟨⟨(R u92 Z575 92),Z4132,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1588,(R Z2485 u128 128),Z3645⟩,⟨Z772,Z1868,Z2781,Z3820⟩,⟨(R (R Z995 u28 28) u52 52),(R u57 Z2083 57),(R u57 Z3117 57),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3945,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1023,Z2135,Z3166⟩,⟨⟨(R u7 Z341 7),(R Z4043 u27 27),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1312 u28 28) u58 58),Z2348,Z3436⟩,⟨⟨Z605,Z4139,Z605,Z605⟩,Z1594,(R u121 (R u113 Z2532 113) 121),Z3656⟩,⟨Z777,(R u101 Z1891 101),Z2807,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3965,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u22 Z1100 22) u30 30),(R Z2193 u44 44),(R Z3232 u64 64)⟩,⟨⟨(R u1 Z405 1),Z4064,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u124 (R u92 Z1433 92) 124),Z2372,Z3500⟩,⟨Z670,(R u92 Z1638 92),(R u113 Z2621 113),Z3708⟩,⟨Z810,(R u101 Z1933 101),Z2847,Z3876⟩⟩,⟨⟨⟨Z163,Z3987,Z163,Z163⟩,(R u71 Z1172 71),(R u124 Z2261 124),Z3325⟩,⟨⟨Z460,Z4089,Z460,Z460⟩,(R (R Z1499 u89 89) u125 125),Z2406,Z3530⟩,⟨(R u7 Z707 7),(R (R (R Z1762 u66 66) u97 97) u114 114),(R u37 Z2703 37),Z3753⟩,⟨(R u50 (R u22 Z877 22) 50),(R u101 (R u71 Z1999 71) 101),Z2888,Z3904⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4024,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1202,(R u101 Z2317 101),Z3382⟩,⟨⟨(R Z540 u73 73),Z4116,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1557,(R Z2457 u44 44),Z3615⟩,⟨(R u71 Z749 71),(R (R Z1839 u44 44) u52 52),(R u22 Z2762 22),Z3783⟩,⟨Z964,Z2054,(R u57 Z3010 57),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3950,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u22 Z1032 22),(R Z2142 u58 58),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z363 71),(R Z4049 u27 27),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1339 u89 89) u122 122),Z2356,Z3445⟩,⟨⟨Z615,Z4145,Z615,Z615⟩,Z1600,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3663⟩,⟨Z788,(R u101 Z1901 101),Z2813,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3971,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1132 7),(R (R Z2217 u105 105) u123 123),(R Z3236 u64 64)⟩,⟨⟨Z443,Z4069,Z443,Z443⟩,(R u124 (R u92 Z1439 92) 124),Z2377,Z3508⟩,⟨(R Z678 u30 30),(R u37 (R u1 Z1677 1) 37),(R u113 Z2633 113),Z3715⟩,⟨(R Z833 u49 49),(R u101 Z1937 101),Z2859,Z3880⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3991,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u22 Z1184 22),(R u124 Z2268 124),Z3333⟩,⟨⟨Z485,Z4101,Z485,Z485⟩,Z1533,Z2414,Z3564⟩,⟨(R u7 Z720 7),Z1787,(R u101 Z2729 101),Z3758⟩,⟨(R u22 Z881 22),Z2025,(R Z2906 u128 128),Z3908⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4029,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1227,Z2332,Z3388⟩,⟨⟨Z551,Z4123,Z551,Z551⟩,Z1569,(R (R Z2461 u44 44) u64 64),Z3619⟩,⟨Z761,(R (R Z1844 u44 44) u52 52),Z2767,Z3789⟩,⟨Z973,Z2060,(R u124 (R u92 Z3098 92) 124),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3955,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1064,(R Z2165 u105 105),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z367 71),Z4054,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u92 Z1421 92),Z2362,Z3456⟩,⟨⟨Z628,Z4151,Z628,Z628⟩,Z1614,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3670⟩,⟨Z797,(R u37 Z1907 37),Z2824,Z3853⟩⟩,⟨⟨⟨Z155,Z3976,Z155,Z155⟩,(R u7 Z1143 7),Z2250,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z451,Z4074,Z451,Z451⟩,(R Z1469 u30 30),Z2385,Z3514⟩,⟨Z684,(R u50 Z1726 50),Z2680,Z3721⟩,⟨(R u113 (R u65 Z856 65) 113),Z1957,Z2875,Z3885⟩⟩,⟨⟨⟨Z262,Z3997,Z262,Z262⟩,(R u22 Z1193 22),(R u37 Z2278 37),Z3351⟩,⟨⟨Z493,Z4106,Z493,Z493⟩,Z1542,Z2427,Z3570⟩,⟨Z728,(R Z1813 u97 97),(R u101 Z2742 101),Z3762⟩,⟨Z921,Z2033,(R Z2911 u128 128),Z3915⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4034 u27 27),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1244 57),Z2340,Z3408⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4129,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1582,(R Z2482 u128 128),Z3635⟩,⟨Z769,Z1865,(R u50 (R u22 Z2771 22) 50),Z3803⟩,⟨(R (R Z992 u28 28) u52 52),(R u57 Z2074 57),(R u57 Z3111 57),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3960,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u22 Z1080 22),(R Z2169 u122 122),Z3211⟩,⟨⟨Z386,Z4058,Z386,Z386⟩,(R u92 Z1428 92),Z2368,Z3477⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4161,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R (R Z1630 u30 30) u64 64),(R (R Z2616 u49 49) u52 52),Z3692⟩,⟨Z802,(R u37 Z1911 37),Z2834,Z3868⟩⟩,⟨⟨⟨Z159,(R Z3982 u27 27),Z159,Z159⟩,(R u7 Z1149 7),(R u124 Z2255 124),Z3319⟩,⟨⟨Z455,Z4079,Z455,Z455⟩,(R (R Z1495 u89 89) u125 125),Z2392,Z3521⟩,⟨Z701,(R u50 Z1732 50),(R u124 Z2691 124),Z3743⟩,⟨(R u22 Z869 22),(R u37 (R u7 Z1973 7) 37),(R Z2883 u64 64),Z3897⟩⟩,⟨⟨⟨Z288,Z4019,Z288,Z288⟩,(R u22 Z1197 22),(R u37 Z2294 37),Z3372⟩,⟨⟨(R Z514 u27 27),Z4112,(R Z514 u27 27),(R Z514 u27 27)⟩,(R Z1552 u86 86),Z2434,Z3611⟩,⟨(R u71 Z742 71),Z1819,Z2755,Z3776⟩,⟨(R Z943 u27 27),Z2049,(R u57 Z2924 57),Z3920⟩⟩,⟨⟨⟨Z334,(R Z4039 u27 27),Z334,Z334⟩,Z1288,Z2344,Z3427⟩,⟨⟨(R u92 Z588 92),Z4133,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1589,(R Z2486 u128 128),Z3651⟩,⟨Z773,Z1869,Z2793,Z3821⟩,⟨(R (R Z996 u28 28) u52 52),Z2086,(R u57 Z3118 57),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3946,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u22 Z1025 22),(R (R Z2138 u44 44) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z343 7),(R Z4045 u27 27),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1313 u30 30) u58 58),Z2351,Z3437⟩,⟨⟨Z609,Z4140,Z609,Z609⟩,Z1595,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3658⟩,⟨Z778,(R u101 Z1892 101),Z2808,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3968,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R u22 Z1101 22) u30 30),(R Z2194 u44 44),(R Z3233 u64 64)⟩,⟨⟨Z410,Z4065,Z410,Z410⟩,(R u124 (R u92 Z1435 92) 124),Z2373,Z3501⟩,⟨(R Z673 u30 30),(R Z1656 u128 128),(R u113 Z2623 113),Z3710⟩,⟨Z811,(R u101 Z1934 101),Z2850,Z3877⟩⟩,⟨⟨⟨Z164,Z3988,Z164,Z164⟩,(R u71 Z1174 71),(R u124 Z2263 124),Z3327⟩,⟨⟨Z462,Z4093,Z462,Z462⟩,Z1529,Z2408,Z3531⟩,⟨(R u7 Z710 7),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u37 Z2710 37),Z3754⟩,⟨Z878,(R u101 (R u71 Z2000 71) 101),Z2889,(R Z3905 u27 27)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4025,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1215,(R (R Z2325 u105 105) u125 125),Z3384⟩,⟨⟨(R Z541 u73 73),Z4117,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1562,(R (R Z2458 u44 44) u64 64),Z3616⟩,⟨(R u71 Z751 71),(R Z1840 u44 44),(R u50 Z2764 50),Z3784⟩,⟨Z966,Z2055,(R u57 Z3011 57),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3951,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1041,(R (R Z2143 u44 44) u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4050,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u92 Z1372 92),Z2358,Z3446⟩,⟨⟨(R Z620 u5 5),Z4146,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1603,(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3665⟩,⟨Z791,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2815,Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3972,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1135 7),(R (R Z2219 u105 105) u123 123),Z3257⟩,⟨⟨Z444,Z4070,Z444,Z444⟩,(R u124 (R u92 Z1440 92) 124),Z2380,Z3509⟩,⟨Z679,Z1712,(R Z2645 u123 123),Z3716⟩,⟨(R u65 Z843 65),(R u101 Z1938 101),Z2862,Z3881⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3992,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1187,(R u124 Z2269 124),Z3335⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4103,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1536,Z2418,Z3566⟩,⟨(R u7 Z722 7),Z1788,(R u113 (R u101 Z2732 101) 113),Z3759⟩,⟨(R u50 (R u22 Z882 22) 50),Z2028,(R Z2907 u128 128),Z3909⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4030,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1228,Z2333,Z3390⟩,⟨⟨Z557,Z4124,Z557,Z557⟩,(R Z1579 u27 27),Z2463,Z3620⟩,⟨Z764,Z1849,(R u22 Z2768 22),Z3791⟩,⟨Z976,Z2061,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3956,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1067,(R (R Z2166 u105 105) u122 122),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z368 71),Z4055,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u124 (R u92 Z1424 92) 124),Z2365,Z3458⟩,⟨⟨Z629,Z4152,Z629,Z629⟩,(R (R Z1627 u28 28) u30 30),Z2594,Z3689⟩,⟨Z798,(R u37 Z1908 37),Z2830,Z3854⟩⟩,⟨⟨⟨Z156,Z3978,Z156,Z156⟩,(R u7 Z1145 7),Z2251,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z452,Z4075,Z452,Z452⟩,(R Z1470 u30 30),Z2386,Z3515⟩,⟨Z685,Z1727,(R u124 Z2681 124),Z3722⟩,⟨(R u22 Z865 22),Z1958,(R (R Z2880 u52 52) u64 64),Z3886⟩⟩,⟨⟨⟨(R u22 Z264 22),Z3998,(R u22 Z264 22),(R u22 Z264 22)⟩,(R u22 Z1194 22),(R u37 Z2281 37),Z3352⟩,⟨⟨Z494,Z4107,Z494,Z494⟩,Z1545,Z2430,Z3589⟩,⟨(R u71 Z733 71),(R Z1814 u97 97),(R u113 (R u101 Z2745 101) 113),Z3763⟩,⟨Z924,Z2034,(R u57 Z2919 57),Z3916⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4035 u27 27),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1245 57),Z2341,Z3412⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4130,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1583,Z2483,Z3642⟩,⟨Z770,Z1866,(R u50 (R u22 Z2772 22) 50),Z3809⟩,⟨(R Z993 u52 52),(R u57 Z2076 57),(R u57 Z3112 57),Z3937⟩⟩⟩,⟨⟨⟨⟨Z88,Z3962,Z88,Z88⟩,(R u22 Z1089 22),Z2170,Z3229⟩,⟨⟨(R u1 Z389 1),Z4060,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u124 (R u92 Z1429 92) 124),Z2369,Z3481⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4163,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2617 u49 49) u52 52),Z3696⟩,⟨Z804,(R u37 Z1912 37),Z2837,Z3873⟩⟩,⟨⟨⟨Z160,Z3983,Z160,Z160⟩,(R u71 Z1163 71),(R u124 Z2257 124),Z3321⟩,⟨⟨Z456,Z4082,Z456,Z456⟩,(R (R Z1496 u89 89) u125 125),Z2394,Z3524⟩,⟨Z702,Z1734,(R u124 Z2693 124),Z3746⟩,⟨(R u50 Z873 50),(R u37 (R u7 Z1974 7) 37),(R (R Z2884 u52 52) u64 64),Z3899⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z4020,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1199,Z2299,Z3373⟩,⟨⟨(R Z519 u27 27),Z4113,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1553,Z2435,Z3612⟩,⟨(R u71 Z745 71),Z1822,(R u22 Z2757 22),Z3778⟩,⟨Z950,Z2051,(R u57 Z2925 57),Z3921⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4040 u27 27),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1309 u28 28) u30 30),Z2345,Z3432⟩,⟨⟨(R u92 Z589 92),Z4135,(R u92 Z589 92),(R u92 Z589 92)⟩,Z1590,(R Z2487 u128 128),Z3652⟩,⟨Z774,Z1870,(R (R Z2802 u86 86) u114 114),Z3823⟩,⟨(R u92 Z1001 92),Z2117,(R u57 Z3123 57),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3948,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u22 Z1028 22),(R (R Z2140 u44 44) u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z344 7),(R Z4046 u27 27),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2353,Z3439⟩,⟨⟨Z611,Z4142,Z611,Z611⟩,Z1597,(R u50 Z2560 50),Z3660⟩,⟨Z780,(R u101 Z1895 101),Z2810,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3969,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R u22 Z1102 22) u30 30),(R Z2195 u44 44),(R Z3234 u64 64)⟩,⟨⟨Z440,Z4067,Z440,Z440⟩,(R u124 (R u92 Z1436 92) 124),Z2374,Z3505⟩,⟨(R Z675 u30 30),(R u37 (R u1 Z1666 1) 37),Z2626,Z3712⟩,⟨(R u1 Z814 1),(R u101 Z1935 101),Z2855,Z3878⟩⟩,⟨⟨⟨Z185,Z3989,Z185,Z185⟩,(R u71 Z1175 71),(R u124 Z2265 124),Z3328⟩,⟨⟨Z479,Z4095,Z479,Z479⟩,Z1530,Z2409,Z3534⟩,⟨(R u7 Z713 7),Z1765,(R u37 Z2716 37),Z3756⟩,⟨(R u50 Z879 50),Z2011,Z2891,(R Z3906 u27 27)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4026,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1217,Z2329,Z3385⟩,⟨⟨Z546,Z4118,Z546,Z546⟩,Z1563,(R Z2459 u64 64),Z3617⟩,⟨Z758,(R (R Z1842 u44 44) u52 52),(R u50 Z2765 50),Z3786⟩,⟨Z970,Z2056,(R u57 Z3013 57),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3952,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1049 u5 5),Z2161,Z3204⟩,⟨⟨(R u71 Z365 71),Z4051,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 Z1373 92),Z2359,Z3449⟩,⟨⟨(R Z621 u5 5),Z4148,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1605,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3666⟩,⟨Z794,Z1905,Z2817,Z3832⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,(R u7 Z1137 7),(R (R Z2220 u105 105) u123 123),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z446,Z4071,Z446,Z446⟩,(R u92 Z1441 92),Z2382,Z3510⟩,⟨Z682,Z1723,(R u124 Z2678 124),Z3718⟩,⟨(R u65 Z849 65),(R u101 Z1939 101),Z2863,Z3882⟩⟩,⟨⟨⟨Z247,Z3994,Z247,Z247⟩,Z1189,Z2271,Z3337⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4104,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1538,Z2420,Z3568⟩,⟨(R u7 Z723 7),Z1791,(R u101 Z2736 101),Z3760⟩,⟨(R u50 Z884 50),Z2029,(R Z2909 u128 128),Z3910⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4032,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1229 u86 86),Z2335,Z3397⟩,⟨⟨(R Z567 u28 28),Z4125,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1580,Z2466,Z3632⟩,⟨Z765,Z1850,(R u22 Z2769 22),Z3792⟩,⟨Z982,(R u57 Z2067 57),(R u57 Z3106 57),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3958,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1072 u69 69) u86 86),(R (R Z2167 u105 105) u122 122),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u71 Z369 71),Z4056,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 Z1425 92),Z2366,Z3463⟩,⟨⟨Z635,Z4158,Z635,Z635⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2612,Z3690⟩,⟨Z799,(R u37 Z1909 37),Z2832,Z3861⟩⟩,⟨⟨⟨Z157,Z3979,Z157,Z157⟩,(R u7 Z1146 7),(R u124 Z2252 124),Z3317⟩,⟨⟨Z453,Z4077,Z453,Z453⟩,(R Z1472 u30 30),Z2388,Z3517⟩,⟨Z690,(R u50 Z1728 50),(R u124 Z2682 124),Z3724⟩,⟨Z866,(R u37 (R u7 Z1962 7) 37),(R (R Z2881 u52 52) u64 64),Z3895⟩⟩,⟨⟨⟨(R u22 Z267 22),(R Z4017 u27 27),(R u22 Z267 22),(R u22 Z267 22)⟩,(R u22 Z1195 22),(R u37 Z2285 37),Z3353⟩,⟨⟨Z497,Z4109,Z497,Z497⟩,(R Z1547 u86 86),Z2432,Z3609⟩,⟨(R u71 Z739 71),(R Z1817 u97 97),Z2753,Z3764⟩,⟨(R Z938 u27 27),Z2035,(R u57 Z2921 57),Z3918⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4036 u27 27),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1253 57),Z2342,Z3424⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4131,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1586,(R Z2484 u128 128),Z3644⟩,⟨Z771,Z1867,(R u22 Z2773 22),Z3818⟩,⟨(R (R Z994 u28 28) u52 52),(R u57 Z2080 57),(R u57 Z3116 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3963 u27 27),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u22 Z1097 22) u30 30),(R Z2191 u44 44),Z3230⟩,⟨⟨(R u1 Z395 1),Z4061,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u124 (R u92 Z1430 92) 124),Z2370,Z3483⟩,⟨⟨Z652,Z4164,Z652,Z652⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2618 u49 49) u52 52),Z3701⟩,⟨Z805,(R u37 Z1913 37),Z2841,Z3874⟩⟩,⟨⟨⟨Z161,Z3984,Z161,Z161⟩,(R u71 Z1167 71),(R u124 Z2259 124),Z3322⟩,⟨⟨Z457,Z4085,Z457,Z457⟩,(R Z1497 u125 125),Z2395,Z3527⟩,⟨Z704,Z1749,(R Z2696 u114 114),Z3749⟩,⟨(R u22 Z875 22),(R u101 (R u71 Z1988 71) 101),(R (R Z2885 u52 52) u64 64),Z3900⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4022,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1200,(R u101 Z2304 101),Z3375⟩,⟨⟨Z529,Z4114,Z529,Z529⟩,Z1555,Z2437,Z3613⟩,⟨(R u71 Z746 71),Z1825,(R u50 Z2758 50),Z3780⟩,⟨Z958,Z2052,(R u57 Z2928 57),Z3922⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4041 u27 27),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2346,Z3433⟩,⟨⟨Z599,Z4136,Z599,Z599⟩,Z1591,(R u121 (R u113 Z2525 113) 121),Z3653⟩,⟨Z775,(R u37 (R Z1888 u5 5) 37),(R (R Z2804 u86 86) u114 114),Z3824⟩,⟨(R u92 Z1004 92),Z2122,(R u57 Z3124 57),(R Z3943 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2216566 ok2216566)
