import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2216610 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12752142502) (lf 974931) (lf 116559507521576)) (node (lf 99516339626117) (lf 1646665) (lf 141304358887615) (lf 139651399532616)) (node (lf 1351717) (lf 14967054547) (lf 3178801) (lf 1351717)) (node (lf 130304007577765) (lf 15504007331) (lf 3219847) (lf 130304007577765))) (node (node (lf 1122313) (lf 69823216705583) (lf 8523800679) (lf 105565196386356)) (node (lf 50031738724379) (lf 1925315) (lf 17248821441) (lf 16913268860)) (node (lf 99517413499043) (lf 6241869851) (lf 3547567) (lf 99517413499043)) (node (lf 11745452199) (lf 1071984270166769830) (lf 12080021511) (lf 11745452199))) (node (node (lf 9961593105864873607174) (lf 175926223028256) (lf 8255135803) (lf 15033909306)) (node (lf 720662262378037388) (lf 1695823) (lf 3211535) (lf 720662262378037388)) (node (lf 15503532199) (lf 123709890978005) (lf 3473749) (lf 15503532199)) (node (lf 4362477585) (lf 1941613) (lf 1597464) (lf 4362477585))) (node (node (lf 10109185075051814354963) (lf 1859779) (lf 208915598770268) (lf 1695939)) (node (lf 10625473221738958618640) (lf 14698586323) (lf 3522845) (lf 10625473221738958618640)) (node (lf 1044931881915957384) (lf 17114603743) (lf 3359079) (lf 1044931881915957384)) (node (lf 12148170915) (lf 8523735147) (lf 10469629980) (lf 12148170915)))) (node (node (node (lf 13020446852) (lf 138001528610971) (lf 1007667) (lf 139649252048936)) (node (lf 98966516703364) (lf 1477224663142137864) (lf 1153061709118554302) (lf 1835215)) (node (lf 29140078370853) (lf 1728711) (lf 3473717) (lf 29140078370853)) (node (lf 1062944631225090188) (lf 195720318304324) (lf 3441021) (lf 1062944631225090188))) (node (node (lf 92918464454789) (lf 106115691405487) (lf 2097368) (lf 12080242740)) (node (lf 14631010459) (lf 6241787981) (lf 3227907) (lf 139654889193596)) (node (lf 99517413499013) (lf 16846135515) (lf 3424585) (lf 99517413499013)) (node (lf 16040583343) (lf 15638012073) (lf 14227767303) (lf 16040583343))) (node (node (lf 1187857) (lf 141300197744801) (lf 16980598971) (lf 12885450816)) (node (lf 990879889489035404) (lf 909391) (lf 3326223) (lf 990879889489035404)) (node (lf 1384489) (lf 123709890928845) (lf 3490139) (lf 1384489)) (node (lf 106114751783081) (lf 68726792478765) (lf 14227767320) (lf 106114751783081))) (node (node (lf 29139004465171) (lf 97926090784102505085681668) (lf 139105000063196) (lf 1835203)) (node (lf 123158188531856) (lf 1531274456545771588) (lf 3227943) (lf 123158188531856)) (node (lf 96218878664867) (lf 141302345490593) (lf 3391851) (lf 96218878664867)) (node (lf 1482805) (lf 1144045712696983758) (lf 126454307012636) (lf 1482805)))) (node (node (node (lf 4630814725) (lf 1126004372998013082) (lf 13651140118577370775602) (lf 13087637548)) (node (lf 1261025489527668744) (lf 8560262138234951729288) (lf 17249067261) (lf 16913129596)) (node (lf 3557105701) (lf 1777877) (lf 3522875) (lf 3557105701)) (node (lf 7449485359) (lf 1892455) (lf 3359103) (lf 7449485359))) (node (node (lf 24740957888517) (lf 140200686117039) (lf 8523849851) (lf 126455917625396)) (node (lf 51129237069837) (lf 15906513101) (lf 3326211) (lf 51129237069837)) (node (lf 810742502202318980) (lf 68725718605909) (lf 3260747) (lf 810742502202318980)) (node (lf 35737416622121) (lf 109412288176133265261609002) (lf 17046683655) (lf 35737416622121))) (node (node (lf 10805715085) (lf 140750441808032) (lf 16846250171) (lf 13893107776)) (node (lf 1318945) (lf 1712209) (lf 3424537) (lf 1318945)) (node (lf 1333088032240467976) (lf 139103322218653) (lf 3318163) (lf 1333088032240467976)) (node (lf 106114751733905) (lf 8389501005) (lf 17046683672) (lf 106114751733905))) (node (node (lf 46731190542357) (lf 918844288368394372) (lf 69826438225983) (lf 16913031292)) (node (lf 11208532131) (lf 1531274456545656852) (lf 3424553) (lf 11208532131)) (node (lf 129205167038635) (lf 8302034753247350751392) (lf 3441009) (lf 129205167038635)) (node (lf 1387137825643986964) (lf 7449976913) (lf 98967321215016) (lf 1387137825643986964)))) (node (node (node (lf 13221798021) (lf 35738356244511) (lf 1859795) (lf 126455380754476)) (node (lf 1261025489527668744) (lf 1925325) (lf 17249067201) (lf 126458065109076)) (node (lf 3557072901) (lf 14564368585) (lf 3408193) (lf 3557072901)) (node (lf 7449600047) (lf 131407277777095) (lf 3539327) (lf 7449600047))) (node (node (lf 112711552868493) (lf 1581121) (lf 8523833451) (lf 13087752250)) (node (lf 88521223397517) (lf 15906611405) (lf 3514795) (lf 88521223397517)) (node (lf 10847144907794593103878) (lf 51132995575837) (lf 3244369) (lf 10847144907794593103878)) (node (lf 3288703017) (lf 16846282987) (lf 12080021528) (lf 3288703017))) (node (node (lf 11879587985) (lf 811075) (lf 1711436586065690716) (lf 138551351017536)) (node (lf 18143888220177) (lf 1728595) (lf 3162395) (lf 18143888220177)) (node (lf 792726454291169416) (lf 139103053652125) (lf 3424613) (lf 792726454291169416)) (node (lf 3557187619) (lf 139104127639725) (lf 105563585773596) (lf 3557187619))) (node (node (lf 29139004465157) (lf 12027628456416746422278) (lf 14093884496544365527102) (lf 116561655005256)) (node (lf 11476983971) (lf 990910679573217476) (lf 3391789) (lf 11476983971)) (node (lf 1417261) (lf 843875) (lf 3359091) (lf 1417261)) (node (lf 12148162708) (lf 202317522141232) (lf 13087604776) (lf 12148162708))))) (node (node (node (node (lf 1335429) (lf 1531963) (lf 974899) (lf 15033761832)) (node (lf 117108525670533) (lf 44535120453641) (lf 141304358756543) (lf 14227767375)) (node (lf 29139809902627) (lf 1777875) (lf 3375413) (lf 29139809902627)) (node (lf 792728653582860428) (lf 15772442787) (lf 3375485) (lf 792728653582860428))) (node (node (lf 22541666164741) (lf 69823216705567) (lf 17248887001) (lf 12080144436)) (node (lf 10404224882845128286226) (lf 1925339) (lf 1157564759124213952) (lf 17047486590)) (node (lf 99517413531813) (lf 6376087579) (lf 3227973) (lf 99517413531813)) (node (lf 12819226795) (lf 1071983720075411622) (lf 12482723847) (lf 12819226795))) (node (node (lf 1433745) (lf 1441187619047604256) (lf 17114833147) (lf 126456320278586)) (node (lf 990879889489084564) (lf 663631) (lf 3244303) (lf 990879889489084564)) (node (lf 127005338427555) (lf 123709890977949) (lf 3490133) (lf 127005338427555)) (node (lf 91880723694654925561987088) (lf 893035) (lf 13422362648) (lf 91880723694654925561987088))) (node (node (lf 1220629) (lf 1613893) (lf 1153060609606910172) (lf 14227767363)) (node (lf 106113677893777) (lf 1794259) (lf 3178785) (lf 106113677893777)) (node (lf 1400875) (lf 17114587355) (lf 3408231) (lf 1400875)) (node (lf 1532083) (lf 8523735143) (lf 13892812828) (lf 1532083)))) (node (node (node (lf 1089541) (lf 855786745484361882) (lf 811091) (lf 98967589650476)) (node (lf 116558702747780) (lf 128107132035271) (lf 1153061709118423230) (lf 15435874383)) (node (lf 24741763391493) (lf 1827015) (lf 3506485) (lf 24741763391493)) (node (lf 1062946280693858444) (lf 195720318304292) (lf 3473789) (lf 1062946280693858444))) (node (node (lf 92368641532036) (lf 140200686117051) (lf 1900760) (lf 13893009460)) (node (lf 14631256219) (lf 5436448781) (lf 3252619) (lf 14631256219)) (node (lf 810742502202319010) (lf 14832853147) (lf 3490121) (lf 810742502202319010)) (node (lf 8781505959783715651750) (lf 128108541313192) (lf 1835015) (lf 8781505959783715651750))) (node (node (lf 2214731785) (lf 106115624206496) (lf 17114816747) (lf 13087801408)) (node (lf 4228128799) (lf 1695943) (lf 3358995) (lf 4228128799)) (node (lf 22542605918217) (lf 139103322218709) (lf 3244381) (lf 22542605918217)) (node (lf 106114751766697) (lf 1024109) (lf 1835032) (lf 106114751766697))) (node (node (lf 46731190509587) (lf 117111747322053) (lf 140754468831452) (lf 15435874371)) (node (lf 1335331) (lf 1531274456545771540) (lf 3309863) (lf 1335331)) (node (lf 102816082665643) (lf 123709890961569) (lf 3285391) (lf 102816082665643)) (node (lf 169328347856932) (lf 1076488969238724782) (lf 138548935098396) (lf 169328347856932)))) (node (node (node (lf 10000343173) (lf 1126002723126591642) (lf 2056419) (lf 109962706092076)) (node (lf 153933775577108) (lf 12175328519692063703106) (lf 141304359002337) (lf 17046683727)) (node (lf 2751766533) (lf 1843417) (lf 3277119) (lf 2751766533)) (node (lf 4228243499) (lf 13208400242012121219142) (lf 3383707) (lf 4228243499))) (node (node (lf 42334217805837) (lf 12819325103) (lf 8389615723) (lf 138550545711156)) (node (lf 10477894764999764770828) (lf 14832738501) (lf 3350935) (lf 10477894764999764770828)) (node (lf 1368103) (lf 51133398294557) (lf 3342667) (lf 1368103)) (node (lf 4362477615) (lf 16040960235) (lf 10469212184) (lf 4362477615))) (node (node (lf 10805715081) (lf 565315) (lf 16846119099) (lf 116561118134336)) (node (lf 18144022470681) (lf 5436448841) (lf 3473689) (lf 18144022470681)) (node (lf 1333091880732508168) (lf 139103053717709) (lf 3514795) (lf 1333091880732508168)) (node (lf 864788446912512144) (lf 8389500973) (lf 92369446043676) (lf 864788446912512144))) (node (node (lf 29138736029701) (lf 954873085387358340) (lf 14093884496544902529118) (lf 17046683715)) (node (lf 11476967587) (lf 121510330785941) (lf 3457321) (lf 11476967587)) (node (lf 129205167022243) (lf 9445746397716005191840) (lf 3457393) (lf 129205167022243)) (node (lf 169328347742228) (lf 7449747505) (lf 102265856147496) (lf 169328347742228)))) (node (node (node (lf 73735) (lf 69823350956091) (lf 1859763) (lf 138550008840236)) (node (lf 1269787) (lf 1794255) (lf 17249050849) (lf 138552693194836)) (node (lf 88253503491431971867082756) (lf 15101272265) (lf 3440961) (lf 88253503491431971867082756)) (node (lf 11879702695) (lf 128108608413863) (lf 196615) (lf 11879702695))) (node (node (lf 95118293049477) (lf 35738356162593) (lf 8523833435) (lf 109963645616186)) (node (lf 121506840682651) (lf 14832738445) (lf 3547567) (lf 121506840682651)) (node (lf 11342766243) (lf 68725718556701) (lf 3375445) (lf 11342766243)) (node (lf 4362477613) (lf 15772442795) (lf 12482723864) (lf 4362477613))) (node (node (lf 14027202705) (lf 1614019) (lf 208915598884972) (lf 139650862661696)) (node (lf 35736342732825) (lf 6107603027) (lf 3244315) (lf 35736342732825)) (node (lf 1044931881915957412) (lf 8265136760400524181660) (lf 3457381) (lf 1044931881915957412)) (node (lf 3557187603) (lf 139104127393965) (lf 10469531676) (lf 3557187603))) (node (node (lf 46731190509573) (lf 12027736546106338197510) (lf 14093884494345342271550) (lf 15034024008)) (node (lf 15235080355) (lf 990910679573217428) (lf 3440941) (lf 15235080355)) (node (lf 11068532859376786292772) (lf 876643) (lf 3252619) (lf 11068532859376786292772)) (node (lf 99517749035156) (lf 202317387923504) (lf 109962437656616) (lf 99517749035156))))) (node (node (node (node (lf 1597573) (lf 11585104751532957909034) (lf 1007715) (lf 126455112319016)) (node (lf 117110136348821) (lf 44535120437257) (lf 140204578824383) (lf 14228774996)) (node (lf 2751766563) (lf 1827033) (lf 3391797) (lf 2751766563)) (node (lf 1062946280693907620) (lf 1053968771877191842) (lf 3391869) (lf 1062946280693907620))) (node (node (lf 22541666230281) (lf 11732696719070832476190) (lf 17181769944) (lf 13087703092)) (node (lf 10404368998033204142098) (lf 1053962173398220994) (lf 3187075) (lf 138553901154406)) (node (lf 95119098552453) (lf 104576584825608357357961242) (lf 3227975) (lf 95119098552453)) (node (lf 16040452267) (lf 15638257865) (lf 12885426183) (lf 16040452267))) (node (node (lf 1695919) (lf 1441187619047604256) (lf 16980599019) (lf 138550948364346)) (node (lf 990879889489084556) (lf 647239) (lf 3260687) (lf 990879889489084556)) (node (lf 15503515811) (lf 139103053766869) (lf 3539285) (lf 15503515811)) (node (lf 97318524526761) (lf 8389501035) (lf 647192) (lf 97318524526761))) (node (node (lf 29138736029715) (lf 5704851525) (lf 140754468946156) (lf 14228676692)) (node (lf 123705863938193) (lf 1744981) (lf 3309861) (lf 123705863938193)) (node (lf 32438747504683) (lf 1144037465621479630) (lf 3457383) (lf 32438747504683)) (node (lf 1466531) (lf 8523735087) (lf 116558702215196) (lf 1466531)))) (node (node (node (lf 2483101701) (lf 1126004372998078634) (lf 811059) (lf 102266124582956)) (node (lf 116560313360516) (lf 8560262142083443769540) (lf 1153061708313116862) (lf 15436734566)) (node (lf 3020234789) (lf 122060287918278) (lf 3522869) (lf 3020234789)) (node (lf 3288719399) (lf 195719646969892) (lf 3506557) (lf 3288719399))) (node (node (lf 109960827576452) (lf 12953575599) (lf 17181769944) (lf 116560312827956)) (node (lf 1286173) (lf 6241755205) (lf 3285391) (lf 1286173)) (node (lf 774711505958748292) (lf 9224371956933029675162) (lf 3195211) (lf 774711505958748292)) (node (lf 1450033) (lf 1925227) (lf 15435874311) (lf 1450033))) (node (node (lf 5436088337) (lf 140750441922736) (lf 17114816731) (lf 109964048269376)) (node (lf 6375612447) (lf 1827023) (lf 3375385) (lf 6375612447)) (node (lf 1333091880732508196) (lf 123709890928797) (lf 3277149) (lf 1333091880732508196)) (node (lf 97318390276241) (lf 893005) (lf 15435874328) (lf 97318390276241))) (node (node (lf 46732801122323) (lf 117111478853765) (lf 2089087) (lf 15436636262)) (node (lf 2617548835) (lf 1531270608053633044) (lf 3375401) (lf 2617548835)) (node (lf 102815948431523) (lf 141302345474257) (lf 3375473) (lf 102815948431523)) (node (lf 169328347856916) (lf 1144045712696787118) (lf 139648446742556) (lf 169328347856916)))) (node (node (node (lf 11074183301) (lf 1564735) (lf 2056403) (lf 116559775957036)) (node (lf 153933305774088) (lf 1695949) (lf 141304359002305) (lf 17047347326)) (node (lf 29140078338053) (lf 1777865) (lf 3350935) (lf 29140078338053)) (node (lf 4228243495) (lf 13208400242012121219110) (lf 3408255) (lf 4228243495))) (node (node (lf 9887797112474236461060) (lf 17114325179) (lf 8389615707) (lf 139650057355316)) (node (lf 10478164982626875818004) (lf 15906480325) (lf 3449251) (lf 10478164982626875818004)) (node (lf 56628003282983) (lf 68725718605853) (lf 3178833) (lf 56628003282983)) (node (lf 35737416605737) (lf 15906726115) (lf 11274616856) (lf 35737416605737))) (node (node (lf 11879456905) (lf 581699) (lf 9372081034554964132026) (lf 15033958464)) (node (lf 35736342749213) (lf 5436416017) (lf 3490073) (lf 35736342749213)) (node (lf 1333091880732491784) (lf 121510330736797) (lf 3375461) (lf 1333091880732491784)) (node (lf 1466419) (lf 8389501005) (lf 94568469331996) (lf 1466419))) (node (node (lf 46730922074117) (lf 954875284410613892) (lf 14093884496544902529086) (lf 17047249022)) (node (lf 12013838499) (lf 121510599237781) (lf 3522857) (lf 12013838499)) (node (lf 1053937981860438178) (lf 9445746396616225063072) (lf 3482023) (lf 1053937981860438178)) (node (lf 99517816152213) (lf 202317522370640) (lf 105564391079976) (lf 99517816152213)))) (node (node (node (lf 319495) (lf 69823350956079) (lf 1728691) (lf 139649520484396)) (node (lf 32437673631771) (lf 1925327) (lf 17249050817) (lf 139652204838996)) (node (lf 95119098552483) (lf 1794139) (lf 3473729) (lf 95119098552483)) (node (lf 12819243183) (lf 1071984270166999206) (lf 10469212167) (lf 12819243183))) (node (node (lf 112711552966797) (lf 1441187619047604256) (lf 8523833403) (lf 13893058618)) (node (lf 121506572230805) (lf 15906480269) (lf 3326221) (lf 121506572230805)) (node (lf 127004935774371) (lf 68725718491165) (lf 3391829) (lf 127004935774371)) (node (lf 35737416572945) (lf 16846250155) (lf 12885426200) (lf 35737416572945))) (node (node (lf 7674638256168252833928) (lf 1630403) (lf 208915598884956) (lf 13423370312)) (node (lf 35736342732817) (lf 5704933395) (lf 3277083) (lf 35736342732817)) (node (lf 8560081976655523119240) (lf 1826911) (lf 3506533) (lf 8560081976655523119240)) (node (lf 1482931) (lf 130307833036972) (lf 13087506460) (lf 1482931))) (node (node (lf 46732801187861) (lf 15503794375) (lf 141304358985951) (lf 126457259802696)) (node (lf 15235113123) (lf 972894631594852500) (lf 3457325) (lf 15235113123)) (node (lf 11068532859376786292748) (lf 811043) (lf 3449251) (lf 11068532859376786292748)) (node (lf 99517749035156) (lf 1007735) (lf 11274936360) (lf 99517749035156))))) (node (node (node (node (lf 1597603) (lf 11585104751532957909018) (lf 1007699) (lf 138549740404776)) (node (lf 117110136283269) (lf 1477220814650114056) (lf 1153061709118554334) (lf 1835087)) (node (lf 3557072931) (lf 1777863) (lf 3424565) (lf 3557072931)) (node (lf 1062946280693907596) (lf 7315431461) (lf 3416479) (lf 1062946280693907596))) (node (node (lf 40134926082057) (lf 12953575611) (lf 2097384) (lf 109963242962996)) (node (lf 120409073885339) (lf 5436448837) (lf 3195139) (lf 139653412798566)) (node (lf 99517145063557) (lf 14967087323) (lf 3342663) (lf 99517145063557)) (node (lf 16040452263) (lf 15638257833) (lf 1695751) (lf 16040452263))) (node (node (lf 13825851536) (lf 175926222913568) (lf 16980599003) (lf 139650460008506)) (node (lf 990878240020267148) (lf 778319) (lf 3293455) (lf 990878240020267148)) (node (lf 1035923583082487970) (lf 139103053766813) (lf 3359067) (lf 1035923583082487970)) (node (lf 106114751783085) (lf 7315742765) (lf 1695768) (lf 106114751783085))) (node (node (lf 46730922074131) (lf 5704884293) (lf 140754468946140) (lf 1835075)) (node (lf 123708011454621) (lf 51132995510293) (lf 3211559) (lf 123708011454621)) (node (lf 10994736881380318601250) (lf 141302345490653) (lf 3539303) (lf 10994736881380318601250)) (node (lf 12550824099) (lf 140203773452463) (lf 15033663516) (lf 12550824099)))) (node (node (node (lf 2483134469) (lf 1126004372998078618) (lf 679987) (lf 105564659515436)) (node (lf 18143619751945) (lf 7969930299079227113608) (lf 1148555359906676926) (lf 16912449615)) (node (lf 29139809902597) (lf 15101272277) (lf 3359035) (lf 29139809902597)) (node (lf 4228259887) (lf 195720318058532) (lf 3539325) (lf 4228259887))) (node (node (lf 24740957921293) (lf 17114341567) (lf 2056315) (lf 15033860148)) (node (lf 18143888236557) (lf 5167947789) (lf 3293443) (lf 18143888236557)) (node (lf 810740302977712260) (lf 1810525) (lf 3244363) (lf 810740302977712260)) (node (lf 26941189365801) (lf 7315742763) (lf 16912449543) (lf 26941189365801))) (node (node (lf 5436219409) (lf 140750441922720) (lf 17114816699) (lf 12885549120)) (node (lf 6375596059) (lf 1958095) (lf 3408153) (lf 6375596059)) (node (lf 10920688686960707141640) (lf 123709890863261) (lf 3277151) (lf 10920688686960707141640)) (node (lf 106114751766673) (lf 892973) (lf 16912449560) (lf 106114751766673))) (node (node (lf 29139004497941) (lf 117111747289221) (lf 69826975227967) (lf 16912449603)) (node (lf 2885984291) (lf 12544200348022960848916) (lf 3408169) (lf 2885984291)) (node (lf 129204227498147) (lf 9445746397716005191888) (lf 3408241) (lf 129204227498147)) (node (lf 1387137825643986964) (lf 1144045712428351662) (lf 94569274638376) (lf 1387137825643986964)))) (node (node (node (lf 13221666949) (lf 35738356244527) (lf 2056371) (lf 15033794604)) (node (lf 153933775577096) (lf 1794253) (lf 17249067233) (lf 15034122324)) (node (lf 3557138469) (lf 15101272277) (lf 3375425) (lf 3557138469)) (node (lf 7449468967) (lf 128108608643239) (lf 3473791) (lf 7449468967))) (node (node (lf 95118293082253) (lf 1144019871287689390) (lf 8389615675) (lf 105565599039546)) (node (lf 10478164982626875768844) (lf 13758931085) (lf 3482023) (lf 10478164982626875768844)) (node (lf 10846892702916925472774) (lf 68725718556749) (lf 3211601) (lf 10846892702916925472774)) (node (lf 26941055115281) (lf 15906726059) (lf 11543085080) (lf 26941055115281))) (node (node (lf 14026940553) (lf 680003) (lf 2072701) (lf 126456722931776)) (node (lf 35736342749209) (lf 12396576851988690042896) (lf 3522841) (lf 35736342749209)) (node (lf 128104984289447) (lf 139103053717661) (lf 3391845) (lf 128104984289447)) (node (lf 3959857203) (lf 8389500973) (lf 98966515908636) (lf 3959857203))) (node (node (lf 46732801155093) (lf 1630279) (lf 14093884496544902398014) (lf 13893173320)) (node (lf 15235063971) (lf 121510330671253) (lf 3195179) (lf 15235063971)) (node (lf 1053944579064422562) (lf 1859683) (lf 3539313) (lf 1053944579064422562)) (node (lf 12148162724) (lf 202317522370608) (lf 11274838056) (lf 12148162724)))) (node (node (node (lf 581639) (lf 69823350956063) (lf 137454121795762) (lf 102266661453876)) (node (lf 32437539397651) (lf 1794243) (lf 141304224555201) (lf 15436873830)) (node (lf 99517145063587) (lf 6376104027) (lf 3522881) (lf 99517145063587)) (node (lf 16040468655) (lf 1044962122311188646) (lf 11274616839) (lf 16040468655))) (node (node (lf 918828891648401540) (lf 175926223028272) (lf 8255266875) (lf 116560715481146)) (node (lf 88521223348365) (lf 8707854109071898083468) (lf 3162383) (lf 88521223348365)) (node (lf 11745435815) (lf 12839492372788972978204) (lf 3424597) (lf 11745435815)) (node (lf 4362477609) (lf 9224444023324234498218) (lf 548888) (lf 4362477609))) (node (node (lf 1812111379) (lf 1728707) (lf 1711436586065690716) (lf 1695811)) (node (lf 35736342700049) (lf 1745107) (lf 3391773) (lf 35736342700049)) (node (lf 1044928033423917192) (lf 1576312102422429726) (lf 3539301) (lf 1044928033423917192)) (node (lf 12550840499) (lf 1957999) (lf 109961632350236) (lf 12550840499))) (node (node (lf 46732801122309) (lf 1035941177416278210) (lf 141304358985919) (lf 138551887888456)) (node (lf 8338730055520019054755) (lf 990910679573102740) (lf 3522861) (lf 8338730055520019054755)) (node (lf 11068532859376786243596) (lf 15772475619) (lf 3187075) (lf 11068532859376786243596)) (node (lf 12148048020) (lf 974947) (lf 13892911144) (lf 12148048020))))))
set_option maxRecDepth 524288 in
private def p2216610 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x222bac5c1001115ce32580088ad3189400445658cda00222a9c5dd0011154633a80088a9317e400445478c220022296c65d001114563308008853f0a7c004425f84be002212dc25b0011098613080088963145425844bd8a2a12f2020c551008100062a8800089d315ec27445258af61492290c5810a59129e2c084a6897f15fc25f44d98afe136227ac52109e913fe29084fe8a5315f429443b18b0e0ec2261c553098514ae2a9852a899715d42b944c78aea1592192c593064901862c98060876315a41d843258a8e0c92261c5490649018626580608083131c02044bf897e0102257c4c3008100062578000896312c400044a585861292397c1e30e5d069616781a48e3b0f643a44139803a04e209bc01d026d0d7e163835e84d3094c134427b803e09ea13cc01f04f10b5e16182d6891f08d424743ef83c21c721f5c2cf07d50d96166836484e3096c138427384b609ca1f4c2cf07d10fb616783ec870b0b3c1f7427f84c20e1212ec25d04fd1f4605e87408f9f0f8c3e6c37907290dce1b083728f97089c125421184220102247c44f091d1f260ed81d9021e12aa3e3c0770d8d129e25380008f8b00a40ac45118e26026c2c782070a421442287c5930a1d1c2e02c870a8f8710340f744118b2610423e0c16d0419136e228820c82df05bc07f44a9800212a426d47bf86ba0c323dec4cf01250ca6194832709151c2638481ec8f770ae415d818687730ee4245813f082e08023dcc1e308a205c410647b7822216d23dac1c5039a011a2b5c041097e15fc27144c588621172108c56b0989082e1088417041509d612d82748f6707bc279814c8f630b3c16583a08f5f08b402343b9891a122c1678417077208040a083ea8f5b0ffc1c547ab83a2011a283c50703d91ce6227872a8a0f141c39c845c8f5304740b681828f4f05b407f47a5886211da291c57b0a451e8e0e5824c8f4307b4299c57905d50a4e29982928f3f077c0fe479d894610a23cdc11102a9155e2c385568f331024206845f0f2f156c1c54795880e0baa3b3c2650ecd1c2620782ea89e71c24279479389421e4618984288f1f116c37183fa8a03073c0e380468387070c28080408e2311642adc7110ab5135e1e5845a89a315f426844bb8976135a3c6c31105f5130626080408f170de41c94789815603123c3c3a508491e1601e81888f070c6c21444b7896e13ca3c0c13304011dfe02085350afe12fa3bec3a9062a10aa3bdc14104011de600a808a8eef12742134775893a1dce18a84288ee302dc0aa44f18afa13c205bc0b709e114be29782928edf036c120475988861d843ac46ad8cea1ab2269c4f30aea134a3b6c38f0ed71c04277475988861d623b4c10103ed1d9e1bc83888eb31d64214476584ca0e3a3b1c02102a91d8624d86a28eab04cc3aa475f86f20f3c1c5475d871a102c176475b862a10923acc3130d451d5e13282f08eab08541004753862610923a8c02701311d3e03b82ec8a6304ec100410b82160552256c293095a14c226ac55309a91d36049823d0e9702dc268474982e206222c2c389071e0de408b81110c320e9c2f745578aae16143a3c38b080a116a37ac40908061bd23a2c20d0416114c054474386960c5c17f413180ee07ca095c12b000604c23a0c32b0151144e0ef81f6894b01340a68155032a010425f84a509c614d4070802705ad08960208225098a15ac289473f80b2011a39ec37907151cee218845a8e7315f42c441a587660fb40d481a5041911ee03b81ed081e0bb223cc47b07fa11e239bc403081211da39ac40508120e340d3c6bb03d505860d3819f02c11cce2c4853f8afa14fa398c40908b91cbe023816b0e5d14b629682928e5f08cc106472d89261cae1b0848a8e5305b4109472786ae0b7c17d47258452011a391c6df0b051c862bc82ec8e3f1bec123471d824207da26fc58709bd1c6e12386fb03e51c6615a82b308c51c5e218871587ae116a389c43708b91c1e0bf870708b51c462ba858a8e1f07bc35d838c8e1b156c2ba85408e1706740234709896e1422270c4bb09c11c1e2c584fd8aea13f2382c1c9008d1c0e2b787018b0e155a37fc11f03ed1be61eb817f0df20e3a37ec27d073d13e62c384f889f7141c2be84fa8df7141428c44f78b0213da332c66500111be627d85598afa156231cc63900111bde34b84970d391bd6368823e8de7164412144b58a3612d426880928de307740fb46ef83ba07f2376c041052613042c0852c8dd70c4421446e9869a0bea373c35708cd1b9636182468dc71b042b746e18dbe15b2368c4750b231b442c846df8b26164236ec449083d1b6e1f183f68db3036c12346d785be107a36ac31108551b4e170841e8da3164c28b46cf83da143625d850c8d9b0b7c18645798972142a293c33b08b910462bc8410899302140fe44b38a4e010425984c88d97045c0f546c981c6011a2a1c6b30b1112e625c85428d8f075c0f646c584821b0e28c86c18b0e16122b0c5930ac102de2be851a813f02dc05a8031013e027435fc0010082129c2c084c089570004254c4ab09511af61c586bb8a121ae62ba855a8d6f075c0f5451f8976147a29ec5870a791ad60008293095215ec29746b3896a141a358c43708b514162c385048a0312fc2bf85008d5f039402346ad823e049c00442a185420022355c1bb047d) (ReplayFast.packedGroup 6 0x21be06f824690db179c040800890d70cdc1e8845890d30b0c16483f4820b0df40824867824215ca085c0230215219606f84ae90c7008c0898154906b055407681528fd304e40a943cd8fd220d41e685208d6b019c35a43c3879a0f0c1c3829309620b7403382ec8eff1dfc16b486187ee0f7c1df485f8d22001c002857a90bb086c42dc1bf047d153e342854e8fab111c22285c7000a1f5242cc1b9037e183a42bc5dd0a5d0416082838a90ab07640ed810f0956201a429c02501be0262428c0ad01151f562e38445088e1f52427c51f047d213641d82eb095b0ab4256484b810215d2424c4470155211e01d8550908b07740fc484385860b241fc42a985520a9c17848418976024a41fc25f04c2107a156c2eb055a0bb2256c4ad0a9a0cfa273c4e702711de60ee81f90ef207da12bc25704a60bb241ec0d7043209021afc21106bd20ee16d831f05d520e616482c708e5088621e822107ca11d241ac7e9071e099c29041c7838e20bc30347db80ee1f6a417c835105d20de10d880a906b126c301482f88520c4c30143758a1a045c0f841c7838e0dd2410c2410a36134404b43758c8a20841ba8826904b0c4c350437586ea209240fc76902990dd61ba81b90c3620bc378437588da173c40f86590946086c11f88030a361a9426884f110660dd433f483386361fea418c61b105f04a4416c1210af520ae0fc80f1002a15ea410c821104d20a618d8786904f1e443504821904220963548823892e1a82410c5cf0d3618cc03b8645103e1964306c1bf0d8e086c306481f89421a8240ec0030119206e274813890331d6423347f587c6108423947ed811a03223f4c3c306f60e2a3a5c07101251afe1c5814d06ee04cc1ce45a38dc20fda0e3c1c70c7e17243a5862d03ae168c213862d0d7e185408481b9079e07ac28484b70d721fc41c5867906f20e9434c454f800a153a3b7c21b0edd1e2608886b68e97168c35f87888b47126c34b4375804e1f820e3c1c706e9131e1c6855f0aba143425c81ef081e1d3a157c50104a1071e3ff82af098e01dc0e3811103e6142c28484b90d721d2c0dc87f50b4610a23a5c7ff00ee131c08881f30a12132c25b842702220534099846b08ce0f0420983f707be1dcc1d583a3060e10a20e7c6510fd9071e263807708d61fa4233874b07b2104c21784430eb2075c08881ef04a2093c28181ad038e073c10a86df0f660fb43d787f902660b2c40bc3a30d19201618986548fb71b1c10d85248c1b1bec11f45a3862a184a2a9c0050aa50abe2638077037e205c40a80db0fb6168c088874b0c1a04c41e785090a0a12dc27e86b9099614640bf858507f608fc15782a48fb706fc03b86c70a1214142658519047e085410d875908c60f041fb83df09121f6c4024817898e205c32081110e961094306831b02620f3c31d85090d721d9240bc1bf00ee1b1c28484b7084a0c4c18a867b004e1e6a40ac1110e35204e27981548e3f1c7c36345258df60902263c4c70965135626a8092898f124424d8077037e201432042798a4a177413c81ef0726131c2844807843a087c25748058d8e141428c88068fd71ae41c64375900a0dd421483130c5d0dd61ba87eb0f13077423584670de207e42228447002a0f7415e878901150dd61ba842910230c4c320437586ea1ffa407c10d07151f860ee8155020207ec03180948fb70c4c3ed47d987220eaa2b4c0db0bcd0dd60df846b08ce0f0420b875904361f642b4860b0fae147426583fb0c5e0b4418983748ad318ac2338447088a11ac3ee83db0ad11f66378842903f204041898315002a1f6428d84f102aa009c33d47d98fc21f62402c80509361902402c80509651c0e38183f690130d94186476983ba1da2402c7ff1012124424d8805037e124424d823f0a2e1b7c34f86a3101710f43fc48098936202408086f10c5d202624d8809101520361d2867a90171ff433d4809837e124424d802702aa12dc28e8807847e201610d86a2900710f410d8801847e16443fc47ff8ffe10a418985ca8fff126c2e547fd862a1fee1d2842a8ff310841f184748fef14a42b847f584ca1d723a4c0050e911fce1d2839c8fe3009c0aa41b7836e00bc0bf46bf8d0a1f7435f47ef893a124432d47ed800e00142b94569800e15a23f5c46b08ce105c3f48251030207da3f4c467088e11ac1ed83d90ca21f7400385728e9718f43a547e780ee07b23f2c3cf0ec91f8e1d2875a8e971f743a547e18c5e1f7e1f780088fbb119c2358445088e0f6c00247db87820dd416883fa8fb3185c3ebc1b5047d1f5600385748fa709f4147474b88ce11ac222844707b61d2600386388aa7001c2a946bf88ce11ac222844707b6153e003866486bf153c1af44b3893a126c32a42c583720fea13dc2c5096609ea33ac3a50bd119c63a580988cdb04340aa46698bfa17dc35f4661806e060a32ec41505f5192e33386870b561afa312c1b3078a1bb2308c16d09b6001a196c453065917e60f3829e8bbb07640ed84aa8b83078c11a8593889e083202ec02900b910461be84108b0f118422d8335067a10cc29745818656114c14f857f83ce084a2bec41505f9129608885d287ab12ac1ea852e854b032c252425d8596097213dc2c504f509e6162827884f7095413d427984aa09e2003c0070549001600282a4801319a4004457b8ce2)) (q (ReplayFast.packedGroup 6 0x14c60f285308f57078c1138201027e1eac47a48fd88420f8c1e588cf07ee08542b682010ac204cc3e64307860e10aa467c4310796233a216c3a908591bfe0f086fe91f3020447c442d863610b247dc3cb112523e609381fe84eb0ad413a48f78796235447748f58d92092a479c1e50ae523c625986a091df0f2c39e48ed88421f3a475c42107c6220e2c185610f990e6e1cd825c8a4b14940f9475d9106172c34b841b9152180a054c0a9042505864578141083500a61d3842b074222bc0148161028222e420dc41b06fe080424083ec8743050418383a08bc714f4380875c80530e9c215830702820e9c3d883a1073e104c20d8381040220fc0d48029008d154e2f1855291d30e9c21548e785be0c3c1a5889691cb1124229885e91c704440ed806503dd0f0e176840b07110e1e1c383c305b60bb243dc13302b10dee1bd887a91c31e5c38b48cb866a232a3e1c11707ae07ac204845a87cf0be417d826300c61f0c1c6423187ce08c424448df89d212ba46ec361061906360c8818d0729236e08381190bba129c034c06903d92366088838e88670b7c3c643c988660f2422d48d7874e0ea412e48d58ab61cea216c4a10859234e131802105211ba604286e88b47168c23a48d186621bb23fbc3fb0fee0a22048c0630121233e3fc83e30b45233636084ee919710d422e48c9893210a2463c21f1179230e0f981eb00e6177245ec4c1095e129c2ee806503d920461e588b082272044089453380ee14cc2c785890a1a14fc384453380ee1cc422e87e7080e14ca089c11308511cd6088838f0e6a2242455c111029921d610e821f0dd91f261d487228f070f143c146258366189437687838866116a391c31908551b361f283e10dd918fe092803b0316060c1db817687430e9c1d0463b88ba135626a858c8c730a5c14c838108aa107a089c1130c6e1284320461f87961e3a2f9c1ed0f9207ca089c64102260756189842a8227044c32384970c81044e45586450862044c10a81d50be60e9c32184bb8ff20da61e584ba83ab06fc45e823e822708e4455846d09461e0c3228431022609741d3839b0be6230c1004113884622ac3228431022608040ea841d03ba0c3430f835d06d217cc1d3864307c610841e5847309771c8c39d43699156223432241138b76108c23688ab0c8a10c411c84a30f0618ec089863f0d9a0b7c1b4836705f20bec03180170c7204ec0a285f30c86009c0df83e30842025425d8874822722ac32281130be60e9c32183cb0e7623162ad8766822722ac32284310225230e0ea81dd111a187a3c5c42107c61e2a3c1c8ab0c8a20cc1d486430be60f2c3c148c1848e0fec06f82d6917f156c23048bd8a321b04455864511770f2c39d4783837e1e0c24b864707c6224a45cc307073d22d621c88b4916f0b7c17c48b588761bb2459c37f083d22c6088873c915f0e9c213475b87521d6a456c6fb03d91e1e1e783f68e0b0c643c341d181c61ebc382824c81c7038c0e882509157229432048a984ca0fc2453c077022e07ca1f8c07707e1229624d87909083036c42082ea82bf0c5c214405581f610ac0ad815f063201540164261802e0982451c1010ddd22860df87f0913f127421447718ee2091a44ec445083d226e1d4842a913306ec1e9824311131b0c22d482784821bec3e346b58d6a183a40ac3110d991f0624b8790801b01cc38d8247001a19c20bac1a102e91336008874e88f704640f7428383ce1f020bac0f902e9052e35087910296181c1d4867f04ca0e9c35283790d42128424b86590d52036c03882830376186c26686450b2218cc23d87bc8b23048c28944cd8ede164441b428388420f8c06d80710506091a1c9c1230de10a0e28b851b0a3a158426884cb0726026414183f888f7141429e847a82971a8403888270846128424b86590d52036c0df88890cfe0e94352814b102a18ca0a5c0db037e0de41f18421111219fc03884cd012202d401083790a2e146428e85610e02132c1c983f904ee0b440a58263051d133621083e3037e133426885610a360e541228133042a077410048899112134428d80b48e431bc431943f182220fc4206840b0e4207ba263c6bb02610fc608884c682970de41c6838902960fc41ca48419082151244bc2f905f6197600b82708afb15f4159865c910301bc0f643c7878e220244ac1e504b51b96372846091271cec371c6e307ed21de1e581110262142428286b3099614642c4887690eb15dc2cc83f908e60b4443a487f83ba07e4378812110fd224635c858b08b5223e22d86e307e922361e5811108b6150c0f5480f87ae203a174c2650712102c174488b83ba185c37881f9024221b2444c07101b61d42443c2db06622216442845c86e7125c189837290fb0c6c21548698f261a7a433c7930c2d1b662f480810ac902d60df86d8813b027406980b48d6b077437881f9002a219a12ac627074a18c2089c0270796099422d85890b1614a429f855909960a1c1448105071e21f41c48869003e0954169811308160ba417683310d6922162c4853f05d1220e13e867a91030dec407487f8102199243ec37b071121ee297837d095506c60d8821d047d13de27b84c090f30e040a2839c90ef06fc1fb887108b61184123823f086610d419b80d703321bb243ac35d06e121ce09c814e82d305a40c24871837a) (ReplayFast.packedGroup 6 0x17040f38381028a03fc0808121030e0f0410481978c0218242fd88d50ec906461c081450df9039e0a1857d02da000c23d85010306048407382270c2202343dd80c881f3065c0c8814e81cf05b4280815d0afa060c090814301f20e04073880c84130f0448986fd041209544a8865284ab05b42ab8215050610bc22d888d0b1210342ac89408413188431686270eca157c27a88a10b71016e0a1800308f605b42be8121023a03dc08080c7030e06b428085c1079609ac3168635086209540ce81d300b61bf431683cb0006189c1048765000e1564228857110c109560b685c1035a0e4408e812102021ee44a98879074a09543d3857e84d705b42e0810101ee061c1e581ad023a115c139895310f20e941358557042a0a0c217845b111a09d62c4840d0ab20e2a135c6530c9a099413542738b820f2c22887b9077e08541ef894907ee10c42b785a30e021eb2104c62d079609cc31382bf0eca067e1978710818f05b42be8279030603c4489800308f6067c264816d0afa09e40c181210c661ea430383c10cb206fc06386a50b82039435440c7818e000c23d819f099205b42be82790306048431980f701e21ea430381430d36079c2e081a5073a0e9442640e5925e22c2063c00302da15f413c81830242050c47287bb0fda15f40a1800308f6067c264816d04f2060c090844f11ca1eec0638209056211443d486070c6603c413a869b0b9e22a433f86a10d5e039418d81ab00560a3c13e83e8818f000c04680c684f3000c23d857d033e13241e08181129a06b4390816d03ce044413c814d129e04cc2ac80ff0ae20e0435285c10db61aa213cc11109de1c04458838b0d4a0ddc4a5419f828605b42be8189030e0404090811d035a1404240869b0b5e1a3c33786330c0e19644aa86a5033e170435483e312b208541418415085e173c03b88a90cfe0c5413c84ed0f7f158436f878b0fea09dc3df427988420de40aa8863004a09e4403495982da15f40c381ad0a0219644ac8517047d25662be816d0312061c001847b03ce170435483e301ee1b7c3fc8479085e0d74106872f077e1c2c02d80070d420c4c1a78370833f067c4abc5c1070925562be816d031203dc07889550dfb0e9437e43ed88a2113c1f64955890215f40b68189023a181c09086330286213434d4953833e0fb24a8c5bd11521932240c16d0afa061c224818903ce08343858143000604843f6816d0afa061c2248189023a079c106819d024203dc0788143000611ec1a88359000e0efc2328481070a2036301862f0d2e1d742e5839f115220324a7c14d071604cc1bb80fe9037206c403494d9286181a4a5c14501fd252632d855790b6155c28c415d827a05724a3c1ad128b0f8c47d49438f6a1ea24a0c18703060f04080838a927f24f432d88110c6924f621887f90b2a1c04477493b8c0e182447b86049273182446786049023216c28c870110211e160df85f08e6b06fc301457f8b72189c3f885f082870b7c18881428afb000c23d803d006e001c228872e89930f6c1ec8006856704842644143800611ec0f382b30286001c1c18451083d0ace2be816d000611ec47f82b305f20d5405e857f000d0ace0b681e7000609c415a82b3056e1e140c380f70e160314104841e8afb05b4001847b05061844224857d06aa00f4031808505f2098c15a8785030e040408e81ad0a0209ac39a86070b9e19fc31988a109de141438083e68e6b1cd42f886610edb1aec0f947358eda1cd42dc476d8eda13bc45087350c4d1db6380866187960e3a135c5bd0c9a19642fa83cb0eda1fc20a1c26b06aa0be207cc0f101f2050c3308046926f006412d493580de036c38d49338922110c498c4650572119a394c4970c39030e2d884970b55014632d84970ca900fe06180c700a200fa2fcc5050d821cc40f6459383be07e203cc0790bb911ee05384530bf21ca21c3c07708f60e1c0f742298456164a105c229041524be1f1870290330d4440c492d883e0bae16c82ea822b04542ee492b814e0312494c03b031515fe228857e89b705ac0c143b7876e136a493c20101fe068c11b429f907e0a8414f8454924b12840af4923821e040c255456b8ad60382443c3e104ad220637f88f90af51e9e3b5876482bb079c1c0811d0f4d014e029815c909b19fc45485ce865b029c196425784ae2132420c07110810156001805487430e9c1d0462583821892426c2c71099015607b80548d9b0b2436642618832098231fc0030c7d19a62cf86688c23079c30847c5886a221a3a4c1d7110109ee0e687c4803f007c13d463d8c7a1d22472c45111c9211e42380c892331a540028918924303e40a348418676210248fc4f303d524761ec846492370d041a4800692331a540038550922f1bfc47c85508e6b0f2c39a491580ee0bb613282ec9227089c48947c5824a1f12489c1e30401244624e86ea870f041c1c3413f83c604fc119820084c30be413082fa861b080420e830c8ebf045c3af490f8daa0b7c18883a704ba243640a8809052e0c9c44b41c9849a093c0e486c892170e0409e839c9213049c00443a1874210aa483c3110b910fae221848b090e06a41f583b308c924161fe845a86e70cbc1b94903920610740fd4903823e049c12f490185be22fe17e82fb04c60cbc45f838891ff0bf417d82b304e123d61e5889111dd))) (q (q (ReplayFast.packedGroup 6 0x12dc3b1427987d211ec45b849b0fc609e21dfc40303de13cc450427989360ffc201811108e619e403b83bf03de177c28486b907160f0413c44738222009c0df847288f70c4c188831508f61a5a243c5450a1a1f9a240c76b11410fa613183ff08060fa403b81110e1d11ee454867a87d3098c1ff83e909361f8c2118679037e009c088879b0ed60e32211c8e7056a11aa1f4c69705be10cc0318017001207941c0841f08921834320437f8eaa216a1a1c343065e1004201831306220fa21a1c421084611ec35281bf077e17ac1a6834f06861a6c42f837f00ee100c08888a90f6619fc09986fc88f70d44210849b084a11ec1df86750bbd11ee01381bf08e605241df84a488e7100c48f815488470cbc20084030d420efc2f3835707d31a5c03b87a0877f100c03788ad01690eae2198698873b0ff4201888c870b0d5c1a283530aa50c06219869a834f069c2b7404586020114348849b0d110c7e24e8464860f126c2144157893a244c113877702ae0932167c4e9100d0b060e0886e8237070412340bb8002139408d408d83760f4c449404581760f2c22d85890ab201142ff82c10d1a0de41c4808d0d0a09943be8676859b06cc45e42cb8f021f32160c0450bfe05041d387b0853b0f44230407980f207ca14ac8df02710116022862b0602197c2d382cb05820b3440a86850b8e1a2424d84a10d2221dc3284195889211a2096c21b0de6202a022c149032a011434881dd0de202ec16781f8808b0c042488195060e052414e829507ba01140ee86f103f2005409680f301e2080411b844904261f4423443078602128434442cf802a040416582cf025a23d407880f7102d0c063c88688857f0c541d542b984ca221214dc3e3037e23ea14cc4310ada15bc36f86c108e60c7c22e428f821207ca13cc35108d50956092892884a3021442241c98606107a0d3c7010ecd065637881290242145205dc29b053a0b3414a82cf086e10c405d863c82e7069c1c5413d836a04240bd40fd8d861cea05dc48f0d29023616582cd1029015635d86b680a70d641a38006807f079c0ca8449007e014c14a829d0ca21274232846707ba05b40e5821301760942029c0530892023432a4053893a038a01fc195027a07242368449011a079c029846906b21a2401f838302e60efc02a820c80a71124046868900a5023624d835108cd01560d4838480a7016c37f83c100a61df412a405380a600fc0f3844907061b5a029c05b08921bfc0f3893106b2126c23483c1057a0ad413c841f01f603dc07e820d00a60be4211805480a708e412a80030752023406480e90e16014a13cc6ff0efa0b7c12ac69f07c609540dd861684ab0fdc2b7870104aa065c30a87670c25095631687670c4d074e0dd8196807f016c22486ff03ce000c00380a7068e084c01f80fd0da602320e4c1950892074c02d81c88453107c24383010851074e16782cd0d2a124424341c9832a112409e81c90d4e1244499846507ba05cc2e041c982761bfc0f38201042a08d431a861d03761d7c427855e832f0f3c0cb419d862e10920cac19d032a19620cec13d0d4a1bfc319869100b6186c0f382390276080411a865903760f3c35483e3032f1c0c3af41958d221eaa071c0e30e4a07220c1c4a3115d04f61c0813d074e0c1c1cf40e7847e1b0c38b405b80b6031e1f780c702da17042be80e705320fa41148183035a074c10a8283085e250c0a18203051e065c12a832f033a09e4065845d0b1e162c28684f5099607cc0aa814d1086023c00d804b032a089447b85cc832f05b4001857d0b82250c073818302860a641f4822903a60854141841303ce04040c48197057201643f6428f8c12251c3024255835a115c49d8003011a067406880c8833b09540ce42798c6218d41e5826b925e1cf212ac2470357146436084d6833b195c32d819d0c41060e0b6857d01ce074c10a82990b820fa41148943018e115c0a181830f7604040788121127606ac40e80c90d5e19540b68183024204040c383c104aa18ba0e9c57d02da250c2e080e70532031c1f4822907de074c1e5826a83a704040c181ad03a609e4147426b88ae24ec2ab826a8453089c114426b927e195a114c16d0afa14040c1812101e2039c3dd8143000606ac36487ec83a706b449c419d87960392073c00308f605b42be80070c220e0c22880e7030e0efc0ce805b12ad039e2be816d000611ec4a18611042a031c0f3826b03a617d4280822901ce060c3048605020224f20e9c57d02da074c09081830a02079c0b6800308f6001c1c181d3024203fc2be8183035a09ac06381e70b82051432d88fd0cad074e2be816d04d6074c147c10103061404088862083a709ac001847b0c220854063816d051e016c0e98656851f000c23d82270c2109ae001847b0afa250c30880c704d6016c22b816d051e04042e0893a851f08540b68183035a170449c426b818e000c23d83c102da184410a81bf00b609ac2e086f10aae09e61398811119e18d2139c1110c6109ae001847b018e0f0430882150202155a0e9c5c1127d065e0c180ff0336074a0c8c02702a6025626980948303142435986b90b121d1a0aec31b0fa5016e1c081450dfa05b40c881e70702051407f8181028604042e0815d018e016c0cb420988621b4442d41978796065a0c8c0c7028615f40c8815d02da) (ReplayFast.packedGroup 6 0x8540f18617041a01dc2d586670d0e095c28c824701be201c08a850b097205d4224820d076e0eec0ca841f065e0baa08ac7e7022a04c212bc505114d01262e585ab0d0e095c02486410f8e209c21e81d70a06037c06b850f0dbe081c110847706460d7a12bc5690482145c28c86df0a0a1f9c09884090ff21a7c01481110c050126056844908ae095c30b83db04ce133c2ca804884cf02b403b85ab0cce115c282853d0cba1f9c098840f03b2076c080874f055a12bc008831d0956152c19f425780ee06ec35585170a321b7c282853d0fce103c39b88870de901262f3844907b6016c03b85ab0cce115c1d08049006e024c06880d708720d5425783ad0542040400581250c060fc4133868d09b6142c25c82571076101c1b244db83de238c20481d908ea0f9432544af80b60d5438e803b054110e61a3892a876314bc1f083b082eb05d410040a788920f6c02d81e3014e083a0adc3a70282056a1edc35907b611a21b2c6cd08e90b86203843904ad0b2649185dd03d501e606a8078858f128c375426f84de0b7c3be881506ca0a5c1a2889680f3130425788db00f109be46b842a838b0b24163847882e3071426d41438286107420a82e104be0834137817100091a5615a83dc83cf079c36e46918d9a22d423a468d88f211dc21d86cc8d131b14262463d83be1b72306c05b0a59006647f801905f9074e1f181d280d30cec034858f098905ce204840502e50a7e090829e870b06fc47e40698a3e143403441bd85ca18341c282fa80d306f431e81db00d106f60d880dd048206f4123468586f2203a1c2c3850bc9056608e83bf02b119de3af861c8ceb047c484465f823e049c2b9465d8a0a14f4384465183c6083410081a1834224820dec1bd100d037606a80dd095d18f6491807980f207aa315c85d0df61ada308c1fb024e23fa306c4451165067e1c0819e8bff021439345c7810e20fa2d3c005000e15d22d1c19904490a5600e82948aff1e5c22d428b851609722bec6a908421a921b1c3cb11a90b8e1b182e28adb185c1ec83548603012c0a9419f828a0e7a09fc19f027e1f042e5419f8602067a201c3a703a90c0609f80290925067e180856d027e0ffc20185b50926173c41985c30f6e07ac0cf857c860315b409f83ff0806124c41985c30f6e0c040f5857d8b92142413287ea8adb04fc2e544938ba210842e6405385be014a196c4931031029e053832c861f0d4c1a2891886030d2c16f830f06010d560028007001109b6136825a84df0d541374557830207aa2a9c44f03c6107a28ac31311b9134e34083a90c11121e3b3870d122910063ac86e6827f04fc214831109a60c4c20084030d2e121c28a44d3862a134a28ac9150d2d13ce3b3869e89931a8c1a885ec80a31404028413f89e604fc1fe84030992145437b44c989e60ffc2018311099114563f386b30b12135a283c31111d1140625084990d4513ce09f84e489db1a1c333887689cb13943b086a889cb124441144d3862619ea0b0c34b02c1132616f83cb120a22fc2c780630d9d129608b81110bdd123e446865880a70d5c234801705f20f6c1384045808a014a071c04501c5016e022805a818f0114063447b808a1322239c0451235050e02281428867011439f41d1808a0742211c0450d910abe02282ae800b011400243e9808a1f721dfc0450f69001e0228006875701143d743a1808a1cba023c045008d0e7602286ae86570304064832b015509be041826f05fd0cb602287b9000a20fa13cc01305fd005e17c801705f5058617c82fb0e32197209fc279084204fc189869e827f09e4189827907560c4434b8315027e044c03b84010d8e142c33d84b9122904fe0a083a1074e04fc0b088b884f30cb421082790d320e7418386a50796100c39d85430fcd0e76210869f04f309e41df8833065a23a430085fb0802100c2438914868723a4301432d873a108413c82df08da0cb4140834304ba2054375832706ce20221a1c39d065e09e41fe840311d20efc1a5834d0c0e0d0c2e943bf91d20eae13c8602873b1084219806308060e741df86eb09360eac35243bf873a108413c8433065a0a0403183e9080610ac1d383be87d30b7c17c849b08450efe30383ab879607b42a1873a873b11b42108279065a0a041ce890f0c090e7613c86d5074e180a196c32d0c0a1f2433e432d8daa0e9c1d285fa86030ffc201843305f2018c131870e84f30c0413c819f87fe0ff408883ab0796018c1c5819f086509e613c830108420cb41ce8281077e0c4449288f108510efe32c865505be0c4424d834b08460be2196c32d0cad0e761ce83a50e450e7632689110cfd0d0e037850682a304cc28484b702a10cb648886a48603108419683010d3201dc45483ab0cfa1dd43524301865a0c043c98696860301dc196834306020e741d5c3ff080604441e586bd03dd0e7641986a086870cb445487930cf50cb613c84210cae194c45487fd0c990b8e171832c860312743f14279873a10841ff8403068609e43528825037e044418081ef077e142433f84b70d7209f41d2879b11a60e32180c06300ee0c0213cc343084209e41d5869f09360ffc201811103de142435986b90a360e2c1e084630892217408943ab80c601dc1d542798292100c1f4847b116e09e434b873500ee1d7408888a903de19ec28483a50522)) (q (ReplayFast.packedGroup 6 0x9660e3804b0c0e051c022863304b20a62160c2651142178c27742a98a3a132c28d84f10a321c040df810d078e0f3c1ef86be853306fc419867f004e099e133851b047d099e26884f10fc109661af8632838f012c2e7404d8a3e0d92025c147009601340e385f104b217f42fb859f08620f2c39d85830b1e1b7c28f850d08ea09043f3813107ca035c06f81d9023222f212cc21f043a0f2c39d858f0a3e14343f3813103b2076c08c82c10cd1094e08f8252838f071c022425385d61e7a0e3c431106602ea026c431037e0a64026419b90b614642828111026101fe2c785890b1613d429f84cb02a601fc1fd410f84a609641c4404d821e01320aac6f1108a20cc080801502aa177c306861282ab1e9c450410f8096051c1c880a3879606fc218845b0b1e147c12388710b12156429f84f5043e0874082878f00fe054c00e881a80ff006c04782a90595012e2e2804b0b6901a621885830b1e1b7c28f84750f4a08fc12083e5019a07042b5404b809601360df8267047d012e2cd821f043a06fc2188147038e16fc034804b066e0f44372856b009a1e3a025c5bf0722043c03f806d00960cc418085050d821e0c164852e8097066c034821f043606fc218845d0b06163c360851f09ea0c040aa824705b611c40258325106a12a4051410f8b7e10c41c883c506620c0428282ad021e07ca180c19b043a06fc28c84ef0602055412383e10096148441a84e6878b11742c7850d0f6e07ca180c51909de0c04123419b80d210c40cd85190d8211743c1833110e9071e10d8215086216e408981e3040204cc0e381bf0b66149c2c784f5103d009606f8871004a19c2008c0110bb90d9628688710fce215409842cb804a009c3bf429990721b844214155837e224c1e883c500d2091c0cd804d00960fe42bb856f053213d42978155021e248c03682ac828f051c1b286070c0a0b2c1c2c5f10c0a0f8c30384310bfa17dc2cf846d079624ec449873b0232041c0e081b30b06163c36f850d118e1fe2165c3e3086207741e5845b0b06158436f87f9042a0b2a1b2c14706ca16b4345866b0d4a10c4104837f10ee18c2156c6c10f060ab21bfc1bf03ba1bc442286d9024203c430c8201042a039a04cc0db01310d960a381bf1006044c1c283650c6601dc0df88030226078c1bf436582ce078c1b2861a870b078c1c24209816a1b0c29341478b6a051c2e7419b837e06c442d8247043e15aa0a3c5cd095a06fc1f188030226078c0df859b0b7e17142dc8069041216cc449821507820f4c10085b700b61ee40a3865102d6066c2298187007a169a167c2cf026d0dfe08881f30a061acc2b0851b06fe1f3a257c1bf100112b60ee85b506fb173c1c285cc85df07ec03180dd8796099422d85890a7e15641e140bb8bf601ee1e582650776116c08085890dde14fc2ac8063078501ae1e582650a4e0cec2c483bb0a7e15641c4840b06fa0bbc03d806b017612ac06e889887e31c5c1eb88c4834f0f1c1e781a6878f06ec3c343bb84ca0f2c448866086130cc422e426b87961d9a0b3c10d079e09aa093c10d078e04140a7817b02ce006c27b411f8612048c08f81270a8d0c262f78129061102f619d80710c750116236823905ca012431780bd0d421da402240bd87760fc4301846d04720b94024862f0b9602f408144a381be13021f8c46d04720b94024862f0ed211b411c82e5077601143508431087211b411c82e5008a1a842e583bb020602b4024862f07e2185c236823905ca01241f7862e88731f5c28c86c10e290fc64368844877711b411c82e5009218bc10d864103be08541dbc6f1108a080400a80f1001106960ff86ff034a17aa1d8c4a3084d0d960fb836503f10a7e0fb81f9002a0a7a1b2c01510590d7e10a821b0c8a077c10081df105607da184c1210a910b7618a879c8427164437f8546804701d401141c7908a1bc4078884a834b02042bd404585ba01140568778808b0b742f38333008a02f637f88f90011011616e85cb1116179c0ee88450de221b407980f101ee018c30181b5017a1f5c28c853d08ae1d3406881c7065e0114222892c817b1124109863d079e02f4184826b08d21a7c0d283a2867f077437f886d03f10ce625687948667085410d811303be112418ec20d108a1bc400a80f3107d016602c80e885d7174c2f7805b0102152216ec62f0093012432a42a18892119a024c0490d2d099e28c86c11175040e2f3856901330cec344402380460262024c0490206044c21e821b0b961f6c3e380df01ae140c35986870cce16ac35086df0b121c4c110886b06621a42081c04904ce085410f821d0b96128c35081e3020622bc100869f079604cc1f188830e75040e2d586670d0e180c39a82a10206043c16e873b0b1e147c286887111790b7603b83d1078a0ab428c8871117a1bb435983310b121312156c5050bf207b41988856854310c403b81310e361acc06f8589098a21ac3c188d084cf01242e584a30d42099c3018431115e12ec34f42678b5613b2024c0490d2d095e291826882eb0b6c16e80a48167045c49a409b855a0c8419f40498b96012410a821b0226078c224820f041a026c0b18175014e179c2b480770b56199c34387bd00ee137c282865d01661f9c098832f06660ce40078409081a07640ed846909560f041d841758c2e06ec10d81130892) (ReplayFast.packedGroup 6 0x5c12d8271112a016c31c41918322025a0fdc0970ed2064207ec3cb01fa02d2035c42100d5069e18882df1219060e0c1813f004a1a6c08181a58c02007434c813f08da08e42018048830706942368239034e108400f81830d31069e0d381a483cb0f5c47041c7803e18b20d3c0250d3611b411c818300d61a620d2c097034a007c316869b0c0210c408683cb0c2a21fc2f28889016906960d283ff003e19e434d8601079612041c541a5804a19e434d860103230f2c0d288a08283087440d41038222069a04bc0970b7204fc01285c9028216d40c881030b9e11b41838122820706440a081030b6905062dc8191038e173c2e5813f004a172424d834b0281071e2dc81490f6e069e218888d079610343cb873a834b233439d41918b7204fc012890682ab11ec234414188ce11ac20a87d5056a0be204bc097003e11b42e485b50282173c0a3c0a1024505062da83110207007447485cc803b108400e4097803e025c2e485cf0142172a06ac0f70b8d028618b8306812f025c00f85c90b9a172c0df843108ae07742368833062e170c47d83cb0c3e0b6c1ef83e107ca0b4416982d50b06163c287851f014202ee0fd82df003102862e285bf0b36077411c8085010e16cc2ba8145070208041d182df042a0c2c20f824301a203541b886ed065e11cc22885bb028202840808799040d025e1c8845703ba0df200fc09700f618bc452801e812f04fc012407b80f6007c0128421114a1a7c0148602809b025c02684e90271028e0028007107d01ee00f8025084201d445287fd0cf6007c03d80250842028c089821b0205028e28985930202018c03a88a50ffa0b0433d4075914a1a7a00fc46d0472009409f842100ea18c400f81830be102561e582b9066e011200fc025027e01d42108631012a028c03d81bf004a108409f80750c660ffc01383cb04ca0e243fb855f0aba156416a851f0a5615c4122828707ee035c1f2801e81471ff43134095804a04fc03a807b0c521084051863280eb00941fe846d047201d404a81830c0e1ff405d409580ea0774012842107fa11b42be86050efa099c33e407588da07740d280950226086c3fe81030cfe0a7c03a8612820701ec0138146812b069403d87fd0322040c37888450202020404a867f0a5a01d402d8612812b018c01380951141040e236807b004a0ff40d28191034e17ac03a8103079605520d3c2390412052c14c83b08323069403d87fd037e077410a8201026605140d3884500c602040c8852c834f01ec01283fd034a1ff40ee8215040204cc0d3846f037e23ec2f541a7837e082403881910cfd069603d802508420ff4236857d04120dfa03dc7ff004a04fc2dc85cf08da06941fe807a8307100c0c141a589261ff42e1401b8586006a0b3c1b902cd05060f289268037006c1654123862209ba08dc05b108d039e0ee83b681c3112418f40cd83c20aca063c40903d902960ed81ec8133036c3a5408f83b2023a046c0df0382091203ac1bb01cd01b6203833880d70f8c47d81bf003900960e3802480d30ed413f404584ca0f0c1c4806700ea0dea012c069011a044c012804500da01ac31987c70a061b7c41b81a680db173c10d843d0796116c2c1858f0a1e1b7c28f850d0f4a08fc12080cd038216e436381d700da01f410380e10646029426c84e2811b01a40128045011a026431981a70246009402281d30c360f8c1c880770d1e19bc2d781e90cfe2094215814b0bd6031c08d87f908f210bc17083a10a7615ec2b0827b02661f3a08dc26500ee16642ca850d0a7a1c0448a811b0785048e347866f0b5e0094022821503c6080409981410d4a1f3c2b385630a1a14f438081e90cfe24543b3811b881e0e1a076c0d709450266046806b80d60f2c2188025008a1cec2c1858f0dbe147c286883901da11d43d2824107ca033404c40ed843a087c04cc4030b5a19ac31881310fce0464083808f8bba22f409c811a80d701ac012408d811a173a03cc51f0a1a08fc12081c1036601e2046c02500d60094150804480d7052400ec3e3079610c439d88f7128a223c2c181c103660b0c2b086df0f9e11d400e80ed059d01a60348025008a01ac0128045011a069c089821b087a0094022809909ae160c2c785890dbe147c2948475047e09041ef83f3011e07a433e85df074e242c47c852c811f099406e808f05110236089843d07c620dc2cc85950b2e147c36084cb0ede0f1c26b861b02460692035c06b011a07a61d4887c811b02340d3c4030d4902360ef843104ce100c33e406b8b220f8c035877d034d01ae440808d11f2084a034c025008a0b2408982eb043610f401281e9029201142e7859b0b7e171416d85cd0b0601a441986df0b86088403542eb906e1654360843d05b7135c2e742c98b220b2441985cf0b6e0b6c2e642c98b220b220d3c1a70cfe184c16dc1bb1289069e0d385eb07e217520d3c3e3034e186c218852707962312164c5cf0b8616dc1f882a188061732133c2ef02020eea12cc31b060d071e4528044828f06fc13340bd86a20a82012c045114a0092025c0db017900960258607038e0964012819a8273035c432402584b2071c0258607004a051a026c8350fd10096347866f0b5e0e44088821f043a01dc0df8131009a009428185090abe201c26084b709d20f34455886308760b6c09c85dd0821)))) (q (q (q (ReplayFast.packedGroup 6 0x85418e40678376012e02580668117185c394872a8097012c203884080cf019c12981bf048e146438080718d821bc408083cb0e8d01ae24b872a80cf164437f854711f2175202bc5b10b56030c39c4053892e1ce2024c3cb0711011e19b829c805710d41844011802204c200ec071096a090200cc0190efa006401587fd0c0600ac00e80470092007402382df00320c6401585ff0de2211404380970ad21cd434f800901ee079c09681128093025c39a869f0c5e039408883c10c5624d408985e706ae0652023c02b0472012400c808d0de221143fe80150116007c34c887f02ce1852015c01d04b2006200ec46d0032007411c82dc803b00740158633027e009434d80470c0d00ae00c831508da08e43ce801d00320c5404b801f0d360b7c37485eb0de2036c0298830803b007400c831508da08e43ce401d8032015c00e8315074a1c1413e802b033e09b200ec09700ae007403381030709015e04b801d00d6071a00ec019062a1fec00c831500ae0b7c3748097011e007421884af01fa0dfa047c1dd042a086c100811303421d1202bc01f00320c54300829b0ff61a62023c1bf0b5e19bc347801906360a0404b81110c5624d408985eb008e186c1e781d30d4a0e941548871036208fc123821f01da12fc04785350abe15dc460838f054e0fea015c291051a015c015836d04f1007600e8604811f044428684f511c607ac08581d9094d01ae218813f004a198c34185a909ae163c0d2851f011e216a033c63300320c6c0f4843109ae16242ac858f09ea13fc28f83cb0b4218a404b85f10f0a02d443881b1128a08fc2eb81050436087c0c88141024e182a029c01903d200640dd82470a3a132c28c86c10e021c5c30383cf021a043c1fd83c7071e008416883e304c60574352401980d611b400c81470166048a026c8f90dfe1992024c01f0091006600c882f00d50126316813f0091006604b804d00d602cc00c811300a619ec0df8027014e18ba029c1230cf60c442ff85690231006600c81230622014c03380bd0c5d006622481df02460c4416f863d0de2035400c4123803e1a5a059c8a500d5012623680490c59029e08888130f11019e31385df022207ea026c06b012e086c089844908da0134199806706220b7c0b0812280f306ec059406788da08e40e3813f114a0122026c333009a17ec313813f0222009433c831100a606fc0a1404d8666087410a80790622014c16f804d00ce060a029c2df08920d5c02980a68307112418882df02c202f4224831105be17bc0f182830dba083c3a08260817b06fc05e41618936058205ec0270ad204443b8406786220b7c224817900ce0d5c053c11f08d222dc0f383830d29019e16f8311022e06ec49a85d30b3a176c2f0802702ce22840f1810f0bd213bc0de81390a0a018c2f9404d889217c431485a100ce078c013860b0dba0a0c05387b904fe175c3c28391016a146c26884f1009901e62368239038e04fc0248025093602f430085e5022201e20a1c9350bbd019e2f8862f004e126c08780bd01b6175a011c7510046019c2584119804e2082087c10d0369031e0438008816f04fc024408f8a3e143443888071186248c03285f2811b007c3004079803e06fc05a8679016e1fc2035c18300d611b411c82c680d7043c0a1860700d6060c04b81c50232041c03c8113087a086c18b85af0cde1a3c47481db0d4a166428f850d1006023441e82cc80f3043c03581830286181c0e281170c36025c04783170b5e19bc34780470bd6036c03780790482166428c81db0a0a031a047c1c5022e186c08c83170b5e19bc3478097042a087c10e81910bd600a40f1806f0d4a080409988ed0ace147c286808f03d9071604b81c50226086c21e86b70a061b7c0edc31711d21fe435241c5862e078c47486a503a6186c02385eb00de07ec0f982150a0608042b0813311d9050e035810f0cfe060c3508111012e0c5c16f81bf114224d427785eb0a0a1c041a683e6808f0d340a1805b04660e7402380370af6069e04180c88323085410d81430225043e0c1831100d611b4081810f034e0d0c12e410f80d606440c1806b021e040c1888431027e025c236836908ee0d7440a825d11d2167c2fb84a50412174c0e281da821f040c04b831104260c440c881070232043a121c6030ef61a7a109c5fb11d2007433e41db820e046406d806f0482146428286c103da1cec3c188cb03b60f52087c21d043e10c409f83cb003a1cec2c1858f0b121b7c28685591072043c10988bd0b5a23a42cf421383820b5430f419187961cec13a85568287050c0c841fb81b601bc292406b8306025c035863306220b7c236823903ba0b1c37485eb03f6181c30880870dfe15ea0fdc67f004e07ea0dac1b50ee107ee06d80b5037e146c3b884d102020244377419180b60d3408fc2f9002e096a035c06b0306025c2368239003a0b1c16f83110862064420185f103f6085408f86e91132036c2e9411f823e1bc20fdc6eb062210ac0ee82df040205141cd8549102a0d9c00b419185be0c44302825d0c6220540ee86eb06ba18441b383cb010e22dc39d856504c6160c2c485310dbe156410a838907fe1e92035c06b0c4e060c04b846d04720c4416f82c70dd203f42ef406b812e01ac0c1846d062203f40fd85d70c620644086860b0c5e082616f834d116e) (ReplayFast.packedGroup 6 0x7e02584970c06007c025803500521f2412e849706220b7c40a847d090614c402a85e700a6185a02ac1dd0b8e1842029c0790c5d012e3758034808b07cc28486b911dd00ae38985430d8d008e1888696803f002c01584430922012c00f8113008a18042f785f106ae075c23183c1025612940f5850909fa1ae40dd875f02f6181430181630e0a0c5c01181610106106420e894b04bd011622184910096044c0058045009b1bac30a4045892222bc005804d003a18bc022869e809b18b434c8045822e01543af402b8056186c1e5802b0c36002c30a86d50bde0e9c30c837911ae0c4416f86eb102a22fc24180830a62151a015c02b0073002c300801d0c0500ae1e78035003a1a8433386870b5606ec01c862f022e060401540398f92077404289030622184201ac00b0f821a5a015c11707ae1f0c461858f0a3e13fc123823f02f6064c09c4023833a1d0c1318584803f119c1ab804d0c01007624b815e80230c9c1f5400f87960072005c00f003e1a8c007801f001600ac31a801103361822008c00f003e0c4c33986930b6210ac3c884e50022008a015c00f003e0c4c33986930b62002c3c8842b09ca0044011860910b601c428c40238292100c1e584d30ece1a9a00ec2650f8a0e24202840b09ae1ccc04a40118016157c2ac851f0b1200d2007c00f01b6002c00e400f801e1244008801f001e1d641728045005615a40118235007100ae0228011003e003c3ac84570096044c015861707b6119423383470ad900ae00587c70d66146c2d586870cce142c25c85030a1e01dc0dd823d01ae037c015404b846a015a023c41b0cf50116452800e8057075c0158205040e059410884dd0a9a05d404d87a0805710fc220806c8047002c41381128023004431780110bae003c00f832c80231f042f3800f0922077400f875908ce119449883470146014c1da8228801f019c025800f0c5e01dc33386870b56004428c85050a7a1b0409887e7008e103c26682ac802316ac34386670016090411f80d7036601fc09c86b30a7e1f9c20780110e9d003e025800f0046003c005824101a20dcc29940238a3214143e38113089e08d4035400f892e002c0078631012e17c442d85190a7a1c04360802b008e017431185a10c520f2c022400f8c461684314800f0a32146c28e87010d82134427884cb0056011c3c18521052614dc03485f10f0a008c1e5837908c20e241fd82e710a60b5a011c027106a054c011813501d901a60f4826b0c4d003e31185a10c52002c120823f01ae1e1400781e90b12189c2ac826a8097012c033c7c10d41012e033804b0f82179a025c00b0f82012c08984370872222a025c1dd089e08d410686f1108a03cc02540678f820cfc3014035848208fc06b800f808e00ac312400b803e002c272801f001e002c354875908ce003c00f800b0d520cbc264801f001e00d431a80770cba133c04c4035803e003c00586a90eb208540ee8429084e0c0c100841f072e03ec034800f003e002c354875908c9003e10a8035001d015e0f18056801f003c226800b0896217c20a8215003e1a842728753014e052c1a785ea801f0854005800e807300e4233405d9052189a02bc48908ce0ca4029c93108ca0ecc05140398e5a24c4194835a806b007c3ac849100a5003e03586a0801b03a4195400b803e00d400685b10d2618d4339800f003e003401a86350ce61a4c2d88057001621dc304400b8a660cdc32381e300ee04fc33986930b620854298877b04021a9c09983790aa2002c1568563099e0e5403385a2801b1f04006844f016601dc34386670b561904363821704320232006c7c101661a1c33385ab001a003e10b8219011d00363e080b3022614cc197833b0bce003c00682e306a900363e080b30a660cec2f383370b56199c34380570226078c03b801f0116185c1d0805b0012002c15684cf00ce08940c7800d01a200e443b8602807300e41df825505620172045c7c10b56199c3438057042a007c0dd83d3001a035c1128199032602f40cb8242801f1f04059853306760cdc19885ab0cce1a1c02b8113042a007c1d687b90a5e0a4c290808b022a12f40dd83d30a12003427e80ed0326003a05ec109027a13ec09840b3806a1f0431740a7892e0d8418987530a2a12341b783990515025e24b88ae8127121c20380dc811f1f1c046c6b300ff1624015851b0b1201fa040c5890c49019e0658092801b14cc19b80770019015e299833700ee037c0e0800d801a091c1568518806b085400f803500ce105c21780810c8e085c10c801f0d4608040998056810308543e080e680ff1e0c02386ed0c4a21ba033c035042a044c10b821900ce007c35181dd040204cc089843700af007c349845703aa01fc0df829f00ae187203fc01f04ce134a033c21500d6039a02bc3d308b6163c28f807f048d014e2458305085100d610a80350d0e007c02986928097020441f40358096036c0688215003e00d402b81df0639015e227845108a61a8c30e85ed1232016c1a7811b0102154201ac04b0476037c06b80db003e0854033820300ae00d4112406783be113c10086f103f200540788550806b064c0cc8215011e0f4c371802b0792011c14984bd001e13e42b783f6801f05f40bd800f0069012e0258067048e146436083d308b610bc046408f8cce01ac339408d83be)) (q (ReplayFast.packedGroup 6 0x14400780950cf5027e0298697000e0f2c04f80a30202109c03a83bb0cf5027e0298697000e0cec22c8589012a14fc2ac82e90cf50156301805500a61df43518697000e003c33d40558c06014c34b800b0caa232424c822f060a0ee2029c31100aa027c351805302ce185c0ee81f907de031a029c6030dfe014a04fc05511921954006860306f20b9400386670d0e10ac12887d90bce15a41408079837e0f2c05a86e50a32146c19e87010d8213c41c4858710c6095a02ac0550c2e07741f7809e80ab077418880990c0610ac0dc810d00ea19ec0138007079610a4343809f01d6007c03c84ef0ade165432a8051029e01c41fb84310e2e079409982d501f2160c20683ff12260a5428780550225027e188842b00ea031c05d40799142017e00f84ee8047006400686a2800f001c32a801909ca1bac011400d82920032011c00700461952015c10d0fc9001e35080070c5e00ac24e86eb0ef100ae003862f0d42127402f846708d6111c2228355057a039c116802b0141017e3508359068e0d5424e80070c5e111423283b5085207740e44053801219d40354047823a0022018c7490b9500960dc805e804700c434b4007827e1a840118697000e12cc01284e4800f008c34b80070063002c2e540078d42008c34b85cb000e1dcc33d400780ee19541408265008e023c1bc8031065e0bc42a086b9013e0e341e08101022e038430b81cb0f46014c0c58185088e111415d81a3000d00c603c811303ae11ac1e087670062157c1ba86168047029400c88f1004500c601883e900110296272802385ca008c214400f8b561a1c333800e814707fc0fb81e110d9003e1b1800e8143108c062401582b6005204fc39109e5026e3f98014813323a400a40978462005204ac7fd0029023e4578014811b051400a408b84fa005203fc381002901d61d2801480db0e8c00a4069873e0052024c39104b9001e0038176802b173434f80150c6201d4352807f0c0a01a432b842d0cfa01242f4808b0d320cec04685450a7e14342c487310fcd012603f86050b9a01a432b869f00da038c321804902be1a62024c0750d4a01fc30285cd00d2195c34f842d0cfa005431887c70a16142425c86b904ca24542058048811b005431880770ead022e492869e80ff052403a807f0d4901b634f84a1092e01b2040c443045e1254245407f87960054318860504e6019a03dc12502e101e6224849d08cd01c61e982c480d7021c0ff401580f21a6403580790d320054038869e802b01e40ee81f703f200544288429084e17a40e882be80f307740fb81f9002a159400880f705be1bac20f847f0d4e0064434865680e3125c25086a700f6195a036c6a70032195a01dc03b034d01ae32b800b0b9901a600c800d0d4d007e3608701021a007a032c06501490016003800504b6097c17c40678aae05cc206857e80c30fdc1f1805080bf04240a6405d8936124405b865a80b31c5c2ad868480af148c29c40558446081c06784768083075c365403f884605ac105403d80321a7400585d0806700542b9403188d600c4233402f865e00ba018c44708f5007600a801d0062183c019801b002a0222019c01d0036188400a8063020215cc019863703ae07c428486b90ebe141c32b4033806619641e7818103e500ce22b803e806304742b9401d8bea006c3108015025604bc07980f701ea022402d801d085e00c4222844708f60d5c0e7846b007a126c0c380ab00b20312018c63703ae123a00ec63703ae107c36982f302aa196421b888c80370054031810103ea021432f85730bb203ac09080f301ee007419782f505e600c400d8353068a22740e7401b8c1e18dc2fa8859079e16f42d2864f0c92196421b805708be034c06c858f0b12162c27f84f50ab2132c0bd817f0e7a0fec0b280330082006c2758872806315cc2c080a900aa112422784730f39007600a8573024204040fa80f30c1e021400e8637006219640ca844901520a5c15183dc806300c445d85c10cb5007608080630cbe02142ec80150ae603ac090801d01421952018c3cf0b1215641c7802f84c600a618888b6803b183c10185f510b20f3c2de85a50c9e192432c84370caa007418b865b1126079401880290f1e1c1c1f083e50816015c2c682d1055600bc06880d3015e0dc4376835d098500c632c833d066a10dc3078203079e16943278649112607941f080290e0e1034205852f0b0600c405880610955015e1eb843708be163c27084ff036e027c0b281af02f5015622880a880a712cc232404b8ac21b7c476878b0ff21fd40998277042a0d7418640398276056201ac93703f900ae224884880531964307863707ae1ac200fc3d70e8d004607880f50401003601c800d003e1244375800b0922110c457893308ca119c1ec80110a9d003600687c10c050036029804b006a00743508113003a007c11c800d0ad2179c33386870b5600a2006c6eb0daa235c40a84830a620c4416f87c9023e0cbc0158063001a23fa025c035003e08d429881e30ef60b7c2a987b904fd00a6014806f0095014e01a87c9003a0c4416f86eb0daa235c40a847d090614c402a862e801b00ec3e0800d0086073431f404b8d8e0864015871f0d660cf419a80808053075c21b82410a2e146428785050d82081410386c70d6e1c4c22d80ef075e017c190807307a9) (ReplayFast.packedGroup 6 0x3c42fa80950c9a009c01582650aba14ac25c828705da09dc16c806d00f206a400783ed0035008e0118031005e226c2fa402f805e059c000402f804600c4014c0510851008e011802580a201ea011c64d100a000421483cf0ece155401186590862012a006c0370019007e041800c803711b411b400589060012007c4850009002e3298019000f003c002c025000e182400f80050a121ae4011800b009a023a002c025000e182400f86350046002c00280410036196a005c025004600143ac800b0cb500962e880070c121aa4012865b007a014c3e4809900920f2c01486a9004a196c01e8053000e18241e5809906f2018c480402986f2007c31a8029081207b428486b30d7216241c4802f08c100a61bc86eb08b616242ac8389102a098c0338028804b001c304801f0c6a0164375875b0d3a1a0404783cb00ee024a005c89f015e01cc2334007806a00942e8800b0d3a007c31a800d000e008c2004035804a003401a86a9003e002431a40358fde100401a4025803e18d40038457004a139401ac69d003e18d42e888a90149009622b80350a1212dc35c84cb0076007c31a811103720f3c012804d015602cc05b879b071604cc1ef828506ee026c3404035803e18d401a845700771394051403580de0a3a00fc5d1003e02b432d401f80d61824000810d037216c4005803d002a1aa400f851909de15bc438885b048e02d4450810b00e20a9402b82ab0df10056029807c801b005401a85e5001a17ac01d85ed085216cc00580810bb100ee00685eb003200fc2ec40358dd6005600685eb093a12442f680190bb1003601a809f000200342e9803b02ce17b402380150ee6177a00ac00d006a027c000803b05021f6400a800d0ba6011c0b385ec807716cc01d80950bbd00ee00685d3006a027c000810d0372017c3f84035801a00242e9400d815a176400c85ed001a16ca00dc1570c8d0006000800f808e01ea000c00100f50016375803c8003016400281130002016c32981df0161000602a8005022602e400c860900461aa4339803b03be1a74029801b0bda174400080b505be146c20f84d106ee0f2c00788bf004e0242002c023006a0064354806b0c1210dc02d869d0036174400285ec80b700d402ac2e5007900d602c86b48037014c00d805b010a031420e803505fd006e02d80850f19000621780010bda01ac02885d10c1200160d580b4800310bc20a84170826016400c865300a602841e58005065e00040328459039e16241de8559011a0bf400d808700aa15ca046c26305ee228c1c740058032105420b82fb023e0be400b801b012e001404680ba812f0a5c04b8270800b105417c811f000a115415a82b7017e02f2050c053085e1054050404d82f2029a01dc03b0099028e051804c818f0efc02640398072013205dc0bb00990316066804c818705e442c40c18f52013201bc037009902fe0b6804c817b062402640bb870605ba05cc591009902061828080816f06e43c340b3879e0b12058c1f7003a07e200ac0150849027e00a809e815f0abc026409f813e188400c8635008e10a2027c3e3009d02b602c807a8157045c1c7404f87ee013c1fa40a189ae1efc2c1404f809e028204fc05908510136433860f00321874023809f009902a647588ba814f19dc31a40a58ee61a02051c759123a0c3c233403b81a2174401e80db0bda016c066803b0aa101be03785d080d7245c3bc86ff0d5a01ac2a8407983ba107a007c00f00f1028600781c280bb127402e4089815a022204fc5b70016183a007c00f00f5025e03a842a80fb008c214403f807e01ee00a842880030d04000407386d60002033c367000101961a4800080b70d34000405989420002029c3170001011e24b8000807f127c000403186360002011c49b000100561898000801f000424b84a10d260064327400780121aa2000c0590002180c0038009879604440334001806219ec00a846d0046003c31780510012190400085e7000e1bac34b833b00fa099417885790d8d00c600a802308da01443ad40158d4600042f380090c82003c31780150b1e1434018400980a600242c8862e8013002400085e70b9601bc011865500a6072c113824d01a2014426a80159176001a004c0230caa014c0e587ca8003014c01186550396000432087cb00a6016c211803f017201ec0044001804619540e88001012e18ba000c0070002143c2c180a30d6100060118655008e0004124809e8003001c2e586670b56028435885830b1e158436f850d00ca1b1c35b8073020e00042758107020204fc02980230caa072c0a48051044204dc476801481470f2c00340a180a6008c32a81cb0496014c011865503960f0412a8423001204740b44047800e014c01186550396018c36386b30b121ac41e082550142028c05f80470315028e02980230caa072c12540a18782075c003843700a6085410281630142061a04fc007042a014c04f80a1806e0eaa04fc1d7086e0324060832f0a21008e01185ca812f0e4c0294057854e09a402b82d680a7014c02cc00f0c5d015604680fe80a7001c30b83d3022e019a007c5cb0de2003c30b81290fbd003e02a800f000e0164029869700161954351822f01cd003e029869700161954003800f085e10c421b86a30a02044c04b822b049a10cc127400f800e014c34b800b013e))) (q (q (ReplayFast.packedGroup 3 0xe4044802d102a010c00680050182006a000c805002a196400083d3004217d404c802508621cec025858280430004402802102ce00a2010c0010186005432c85bd012a1934013805f0cd9005600780150015004600485f4801f16f400885f5001e188417288a90c9a00841e5865900ba1dca010c02304c6003c00886210bea22a4326803100ee044401588b1071601d40458377081a0a4403481ef00420542015c00f002217d43108111098d008e00780110bea188408880770eda2362008c5bd001e18843be864d05ca0094008805d00f5004603b865908620372007c0230b7a000442280630de200cc37f807f0022) (ReplayFast.packedGroup 2 0x18dc19784370d6222fc47a85830b1e162c031801f022e158427084cb0b7a0274030818d009e0142001c805001e002c00a865907960de448080490002188400a865900c6011408b8005100a003c00584290002000c2b94005801e002c00e88050852005432c801300a223f405481ad10f5000e0018531018e)) (q (ReplayFast.packedGroup 1 0xc44d85f5002a196400080090c41000e00a8659000218840088149002a19641e583790002188409f8805001e002c2d284290006107447981e3002e) (ReplayFast.packedGroup 0 0x7003202b400a8659000600043108805001202642fa4003900a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2216610 : (runProg 6 (evenMask 217) (s2216610,get4 s2216610 0) p2216610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h48 h50 h52 h56 h58 h60 h64 h75 h91 h92 h94 h107 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2216610 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u91 Z1389 91) u92 92) u123 123),(R u57 Z2921 57),Z3990⟩,⟨Z483,Z1818,Z3246,Z4113⟩,⟨Z864,(R u107 Z2197 107),Z3545,Z864⟩,⟨Z1115,(R u121 Z2529 121),Z3868,Z1115⟩⟩,⟨⟨Z141,Z1568,(R u57 Z3010 57),Z4019⟩,⟨Z609,(R u101 Z1899 101),(R u124 Z3309 124),(R Z4151 u48 48)⟩,⟨Z895,(R u37 Z2285 37),Z3620,Z895⟩,⟨(R u71 Z1167 71),(R Z2645 u123 123),Z3903,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3124 57),(R Z4058 u48 48)⟩,⟨(R Z699 u94 94),Z1958,Z3384,(R Z699 u94 94)⟩,⟨(R u91 Z952 91),Z2356,Z3712,(R u91 Z952 91)⟩,⟨(R u56 Z1202 56),Z2753,(R Z3947 u76 76),(R u56 Z1202 56)⟩⟩,⟨⟨(R Z410 u11 11),(R u101 (R u65 Z1704 65) 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4084⟩,⟨(R Z780 u48 48),(R u121 Z2096 121),Z3458,(R Z780 u48 48)⟩,⟨(R Z1021 u92 92),(R u107 Z2414 107),Z3784,(R Z1021 u92 92)⟩,⟨(R u121 Z1270 121),(R u56 Z2808 56),Z3969,(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1489,(R u57 Z2925 57),Z3998⟩,⟨(R (R Z487 u73 73) u76 76),(R (R Z1844 u44 44) u52 52),(R Z3259 u123 123),(R Z4119 u48 48)⟩,⟨Z875,(R u107 (R u75 Z2211 75) 107),Z3568,Z875⟩,⟨(R Z1127 u94 94),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3876,(R Z1127 u94 94)⟩⟩,⟨⟨Z179,Z1581,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4023⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u37 Z1907 37),Z3321,Z4167⟩,⟨Z907,(R u101 Z2310 101),Z3654,Z907⟩,⟨(R u71 Z1175 71),(R u124 Z2693 124),Z3921,(R u71 Z1175 71)⟩⟩,⟨⟨Z334,Z1642,(R u121 Z3138 121),Z4065⟩,⟨(R Z704 u94 94),(R u37 (R u7 Z1974 7) 37),Z3390,(R Z704 u94 94)⟩,⟨Z970,Z2366,Z3739,Z970⟩,⟨Z1213,Z2762,(R Z3951 u76 76),Z1213⟩⟩,⟨⟨Z446,Z1734,(R (R Z3209 u94 94) u122 122),(R Z4090 u48 48)⟩,⟨(R (R Z809 u76 76) u79 79),(R (R Z2138 u44 44) u58 58),Z3501,(R (R Z809 u76 76) u79 79)⟩,⟨Z1050,Z2471,Z3803,Z1050⟩,⟨Z1288,(R Z2853 u120 120),Z3975,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1497 u94 94),(R (R u57 Z2929 57) u58 58),Z4004⟩,⟨(R (R Z567 u11 11) u28 28),Z1868,(R u124 Z3291 124),Z4129⟩,⟨(R u50 Z879 50),(R u124 (R u107 Z2252 107) 124),Z3596,(R u50 Z879 50)⟩,⟨(R u7 Z1139 7),Z2594,Z3880,(R u7 Z1139 7)⟩⟩,⟨⟨Z264,Z1588,(R u57 Z3106 57),Z4029⟩,⟨Z661,(R u101 Z1934 101),Z3327,Z661⟩,⟨(R Z916 u114 114),Z2335,Z3666,(R Z916 u114 114)⟩,⟨Z1187,Z2722,Z3937,Z1187⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1658 u92 92) u94 94),(R u121 Z3149 121),Z4069⟩,⟨Z758,Z2011,Z3434,Z758⟩,⟨(R (R Z994 u28 28) u52 52),Z2371,Z3756,(R (R Z994 u28 28) u52 52)⟩,⟨Z1225,(R u56 Z2767 56),(R Z3959 u76 76),Z1225⟩⟩,⟨⟨Z453,(R Z1761 u114 114),Z3231,Z4100⟩,⟨(R u65 Z840 65),(R (R Z2143 u44 44) u58 58),Z3510,(R u65 Z840 65)⟩,⟨Z1058,Z2483,Z3828,Z1058⟩,⟨(R (R Z1313 u30 30) u58 58),(R u56 Z2862 56),Z3981,(R (R Z1313 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1556,(R u121 Z2942 121),Z4012⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 Z1892 101),(R u124 Z3297 124),Z4135⟩,⟨(R u50 Z884 50),(R u124 Z2263 124),Z3615,(R u50 Z884 50)⟩,⟨(R u7 Z1149 7),Z2626,Z3886,(R u7 Z1149 7)⟩⟩,⟨⟨Z289,Z1606,(R u57 Z3116 57),Z4052⟩,⟨Z680,(R u101 Z1939 101),Z3337,Z680⟩,⟨(R Z943 u27 27),Z2347,Z3691,(R Z943 u27 27)⟩,⟨(R u56 Z1195 56),(R u101 Z2740 101),(R Z3942 u76 76),(R u56 Z1195 56)⟩⟩,⟨⟨(R u71 Z368 71),(R u37 (R u1 Z1678 1) 37),(R (R Z3179 u58 58) u64 64),Z4077⟩,⟨Z769,Z2064,Z3441,Z769⟩,⟨(R Z1017 u92 92),Z2375,Z3778,(R Z1017 u92 92)⟩,⟨(R u57 Z1244 57),Z2788,Z3965,(R u57 Z1244 57)⟩⟩,⟨⟨Z457,(R Z1787 u43 43),(R Z3235 u64 64),Z4105⟩,⟨(R u65 Z849 65),(R Z2164 u122 122),Z3528,(R u65 Z849 65)⟩,⟨Z1076,(R u57 (R u50 Z2490 50) 57),Z3833,Z1076⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3986,(R (R (R Z1337 u92 92) u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1447,(R u57 Z2922 57),(R Z3992 u48 48)⟩,⟨Z484,Z1825,Z3247,Z4114⟩,⟨Z866,(R u107 (R u75 Z2200 75) 107),Z3563,Z866⟩,⟨(R Z1123 u94 94),(R u121 Z2532 121),Z3873,(R Z1123 u94 94)⟩⟩,⟨⟨Z155,Z1569,(R u124 Z3095 124),Z4020⟩,⟨(R Z620 u5 5),(R u101 Z1901 101),(R Z3314 u120 120),(R Z4152 u48 48)⟩,⟨Z901,(R u37 Z2291 37),Z3635,Z901⟩,⟨(R u71 Z1169 71),(R Z2646 u123 123),Z3907,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1630 u30 30) u64 64),(R u121 Z3132 121),Z4060⟩,⟨(R Z701 u94 94),(R u37 (R u7 Z1962 7) 37),Z3385,(R Z701 u94 94)⟩,⟨Z956,Z2359,Z3713,Z956⟩,⟨Z1203,(R u56 (R u50 Z2754 50) 56),(R Z3948 u76 76),Z1203⟩⟩,⟨⟨Z440,Z1712,(R Z3205 u122 122),Z4085⟩,⟨Z798,(R u121 (R u107 Z2102 107) 121),Z3469,Z798⟩,⟨Z1023,(R u107 Z2420 107),Z3786,Z1023⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u56 Z2811 56),Z3970,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨Z35,(R Z1494 u94 94),(R u57 Z2926 57),Z3999⟩,⟨(R (R Z488 u73 73) u76 76),Z1850,(R Z3260 u123 123),Z4122⟩,⟨Z876,(R u107 (R u75 Z2214 75) 107),Z3569,Z876⟩,⟨(R Z1128 u94 94),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3877,(R Z1128 u94 94)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1583,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4024⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u37 Z1909 37),Z3322,(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨(R Z912 u114 114),(R u101 Z2311 101),Z3658,(R Z912 u114 114)⟩,⟨Z1177,(R (R Z2696 u114 114) u120 120),(R Z3925 u48 48),Z1177⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1653 u92 92) u94 94),(R u121 Z3142 121),Z4066⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z1997 71) 101),Z3401,(R u7 Z713 7)⟩,⟨Z973,Z2367,Z3745,Z973⟩,⟨Z1219,(R u56 (R u50 Z2764 50) 56),(R (R Z3953 u48 48) u76 76),Z1219⟩⟩,⟨⟨Z447,Z1749,(R (R Z3210 u94 94) u122 122),Z4093⟩,⟨Z811,(R (R Z2140 u44 44) u58 58),Z3505,Z811⟩,⟨Z1051,Z2474,Z3823,Z1051⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2855 u120 120),Z3978,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1498 u94 94),(R u121 Z2939 121),Z4005⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),Z3293,Z4130⟩,⟨(R u50 Z880 50),(R u124 (R u107 Z2255 107) 124),Z3610,(R u50 Z880 50)⟩,⟨(R u7 Z1143 7),(R Z2615 u52 52),Z3881,(R u7 Z1143 7)⟩⟩,⟨⟨Z267,(R u91 Z1590 91),(R u57 Z3110 57),Z4032⟩,⟨(R Z673 u30 30),(R u101 Z1936 101),Z3328,(R Z673 u30 30)⟩,⟨Z917,Z2336,Z3670,Z917⟩,⟨(R u56 Z1191 56),(R u101 Z2729 101),(R Z3939 u76 76),(R u56 Z1191 56)⟩⟩,⟨⟨(R u71 Z365 71),(R u37 (R u1 Z1666 1) 37),(R u121 Z3150 121),Z4070⟩,⟨Z759,(R u56 Z2023 56),Z3436,Z759⟩,⟨(R (R Z995 u28 28) u52 52),Z2372,Z3763,(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1233 u120 120),(R u56 Z2768 56),Z3960,(R Z1233 u120 120)⟩⟩,⟨⟨Z454,(R Z1762 u114 114),(R Z3232 u64 64),Z4101⟩,⟨(R u65 Z843 65),Z2150,Z3512,(R u65 Z843 65)⟩,⟨Z1067,Z2484,Z3829,Z1067⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u56 Z2869 56),Z3983,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1557,(R u121 Z2943 121),Z4015⟩,⟨Z599,(R u101 Z1895 101),(R u124 Z3302 124),Z4138⟩,⟨Z885,(R u124 Z2266 124),Z3616,Z885⟩,⟨(R u71 Z1161 71),Z2630,(R Z3895 u76 76),(R u71 Z1161 71)⟩⟩,⟨⟨Z290,Z1614,(R u57 Z3117 57),Z4053⟩,⟨Z682,(R u101 Z1940 101),Z3339,Z682⟩,⟨(R u91 Z945 91),Z2348,Z3707,(R u91 Z945 91)⟩,⟨(R u56 Z1197 56),(R u101 Z2745 101),(R Z3944 u76 76),(R u56 Z1197 56)⟩⟩,⟨⟨(R u71 Z370 71),(R u101 (R u65 Z1692 65) 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4078⟩,⟨Z770,(R u57 Z2070 57),Z3445,Z770⟩,⟨(R Z1018 u92 92),Z2377,Z3780,(R Z1018 u92 92)⟩,⟨(R u57 Z1245 57),Z2799,Z3966,(R u57 Z1245 57)⟩⟩,⟨⟨Z458,(R Z1791 u43 43),(R Z3236 u64 64),(R Z4107 u48 48)⟩,⟨(R u65 Z853 65),(R Z2166 u122 122),Z3530,(R u65 Z853 65)⟩,⟨(R Z1098 u30 30),(R u57 (R u50 Z2493 50) 57),Z3854,(R Z1098 u30 30)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3987,(R (R Z1338 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1469 u30 30),(R u57 Z2923 57),Z3994⟩,⟨Z485,Z1831,Z3252,Z4115⟩,⟨(R u50 Z868 50),(R u107 (R u75 Z2203 75) 107),Z3564,(R u50 Z868 50)⟩,⟨(R Z1124 u94 94),(R Z2537 u114 114),Z3874,(R Z1124 u94 94)⟩⟩,⟨⟨Z158,(R Z1579 u27 27),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4021⟩,⟨(R Z621 u5 5),(R u101 (R Z1904 u69 69) 101),Z3318,Z4160⟩,⟨Z902,Z2299,Z3645,Z902⟩,⟨(R u71 Z1171 71),(R u124 Z2681 124),Z3909,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1631 u28 28) u64 64),(R u121 Z3136 121),Z4063⟩,⟨(R Z702 u94 94),(R u37 (R u7 Z1971 7) 37),Z3386,(R Z702 u94 94)⟩,⟨(R u91 Z958 91),Z2361,Z3715,(R u91 Z958 91)⟩,⟨Z1209,(R u56 Z2755 56),(R Z3949 u76 76),Z1209⟩⟩,⟨⟨Z443,(R u50 Z1726 50),(R (R Z3206 u94 94) u122 122),Z4086⟩,⟨Z799,Z2117,Z3495,Z799⟩,⟨Z1025,(R Z2432 u79 79),Z3789,Z1025⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u56 Z2815 56),Z3971,(R u121 (R u91 Z1276 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1495 u94 94),(R u57 Z2927 57),Z4001⟩,⟨(R (R Z490 u73 73) u76 76),Z1865,(R Z3262 u123 123),Z4123⟩,⟨(R u50 Z877 50),(R (R u107 Z2217 107) u123 123),Z3570,(R u50 Z877 50)⟩,⟨(R u7 Z1135 7),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3878,(R u7 Z1135 7)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u91 Z1584 91),(R u124 (R (R Z3103 u92 92) u123 123) 124),Z4025⟩,⟨Z652,(R u37 Z1910 37),Z3324,Z652⟩,⟨(R Z913 u114 114),Z2325,Z3663,(R Z913 u114 114)⟩,⟨Z1182,Z2700,Z3929,Z1182⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1654 u92 92) u94 94),(R u121 Z3143 121),Z4067⟩,⟨(R u7 Z714 7),(R u101 (R u71 Z1999 71) 101),Z3432,(R u7 Z714 7)⟩,⟨(R (R Z992 u28 28) u52 52),Z2368,Z3746,(R (R Z992 u28 28) u52 52)⟩,⟨Z1220,(R u56 (R u50 Z2765 50) 56),(R Z3955 u76 76),Z1220⟩⟩,⟨⟨Z450,Z1753,Z3211,Z4094⟩,⟨(R u1 Z814 1),(R (R Z2141 u44 44) u58 58),Z3508,(R u1 Z814 1)⟩,⟨Z1054,Z2475,Z3826,Z1054⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2856 u120 120),Z3979,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1553,(R u121 Z2940 121),Z4008⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R u101 Z1889 101),Z3294,Z4131⟩,⟨Z881,(R u124 (R u107 Z2257 107) 124),Z3613,Z881⟩,⟨(R u7 Z1146 7),(R Z2616 u52 52),Z3882,(R u7 Z1146 7)⟩⟩,⟨⟨(R Z269 u5 5),(R u91 Z1592 91),(R u57 Z3111 57),Z4033⟩,⟨(R Z675 u30 30),(R u101 Z1937 101),Z3333,(R Z675 u30 30)⟩,⟨Z924,Z2339,Z3689,Z924⟩,⟨Z1193,(R u101 Z2732 101),(R Z3940 u76 76),Z1193⟩⟩,⟨⟨(R u71 Z366 71),(R u37 (R u1 Z1672 1) 37),Z3155,(R Z4072 u48 48)⟩,⟨Z761,(R u56 Z2030 56),Z3437,Z761⟩,⟨(R (R Z996 u28 28) u52 52),Z2373,Z3775,(R (R Z996 u28 28) u52 52)⟩,⟨Z1235,(R u50 Z2770 50),Z3961,Z1235⟩⟩,⟨⟨Z455,(R Z1763 u114 114),(R Z3233 u64 64),Z4102⟩,⟨(R u65 Z845 65),Z2156,Z3515,(R u65 Z845 65)⟩,⟨(R Z1072 u69 69),Z2487,Z3830,(R Z1072 u69 69)⟩,⟨Z1322,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3984,Z1322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1562,(R u121 Z2944 121),Z4016⟩,⟨Z602,(R u101 Z1896 101),(R u124 Z3303 124),Z4139⟩,⟨Z891,Z2276,Z3617,Z891⟩,⟨(R u71 Z1163 71),(R Z2642 u123 123),Z3897,(R u71 Z1163 71)⟩⟩,⟨⟨Z293,(R (R Z1627 u28 28) u30 30),(R u57 Z3118 57),Z4055⟩,⟨Z685,(R u101 Z1941 101),Z3380,Z685⟩,⟨Z947,Z2349,Z3708,Z947⟩,⟨Z1199,(R u101 Z2746 101),(R Z3945 u76 76),Z1199⟩⟩,⟨⟨Z386,(R u101 (R u65 Z1698 65) 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4080⟩,⟨Z772,(R u57 Z2074 57),Z3446,Z772⟩,⟨Z1019,Z2382,Z3782,Z1019⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z2802 u114 114) u120 120),Z3967,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z459,(R u107 Z1799 107),Z3240,Z4109⟩,⟨(R u65 Z856 65),(R Z2167 u122 122),Z3531,(R u65 Z856 65)⟩,⟨(R Z1100 u30 30),(R u57 (R u50 Z2497 50) 57),Z3861,(R Z1100 u30 30)⟩,⟨(R (R Z1339 u94 94) u122 122),(R u57 Z2919 57),Z3988,(R (R Z1339 u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z1470 u30 30),(R u57 Z2924 57),Z3997⟩,⟨Z486,(R (R Z1842 u44 44) u52 52),(R Z3258 u123 123),(R Z4118 u48 48)⟩,⟨(R u50 Z873 50),(R u107 (R u75 Z2205 75) 107),Z3566,(R u50 Z873 50)⟩,⟨(R Z1126 u94 94),(R u50 Z2560 50),Z3875,(R Z1126 u94 94)⟩⟩,⟨⟨Z161,(R u91 Z1580 91),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4022⟩,⟨Z635,(R u37 Z1906 37),Z3319,Z4161⟩,⟨Z904,(R u101 Z2304 101),Z3651,Z904⟩,⟨(R u71 Z1174 71),(R u124 Z2682 124),Z3918,(R u71 Z1174 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z3137 121),Z4064⟩,⟨(R Z703 u94 94),(R u37 (R u7 Z1973 7) 37),Z3388,(R Z703 u94 94)⟩,⟨(R Z966 u67 67),Z2365,Z3733,(R Z966 u67 67)⟩,⟨Z1210,(R u50 Z2760 50),(R Z3950 u76 76),Z1210⟩⟩,⟨⟨Z444,(R u50 Z1729 50),(R (R Z3207 u94 94) u122 122),(R Z4089 u48 48)⟩,⟨Z800,Z2135,Z3500,Z800⟩,⟨(R Z1049 u5 5),Z2464,Z3792,(R Z1049 u5 5)⟩,⟨(R u121 Z1279 121),Z2850,(R Z3973 u48 48),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1496 u94 94),(R u57 Z2928 57),Z4002⟩,⟨Z557,Z1866,(R Z3263 u123 123),Z4128⟩,⟨Z878,(R u107 Z2250 107),Z3589,Z878⟩,⟨(R u7 Z1137 7),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3879,(R u7 Z1137 7)⟩⟩,⟨⟨Z261,(R u91 Z1586 91),Z3105,(R Z4027 u48 48)⟩,⟨Z654,(R u37 Z1912 37),Z3325,Z654⟩,⟨(R Z914 u114 114),Z2329,Z3665,(R Z914 u114 114)⟩,⟨Z1183,(R u37 Z2710 37),Z3935,Z1183⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1655 u92 92) u94 94),(R u121 Z3144 121),Z4068⟩,⟨(R u7 Z720 7),(R u101 (R u71 Z2000 71) 101),Z3433,(R u7 Z720 7)⟩,⟨(R Z993 u52 52),Z2370,Z3754,(R Z993 u52 52)⟩,⟨Z1222,(R u56 (R u50 Z2766 50) 56),(R Z3958 u76 76),Z1222⟩⟩,⟨⟨Z452,Z1756,Z3229,Z4099⟩,⟨(R u1 Z817 1),(R Z2142 u58 58),Z3509,(R u1 Z817 1)⟩,⟨Z1056,Z2482,Z3827,Z1056⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2857 u120 120),Z3980,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1555,(R u121 Z2941 121),(R Z4010 u48 48)⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R u101 Z1891 101),(R u124 Z3296 124),(R Z4133 u48 48)⟩,⟨(R u50 Z882 50),(R u124 Z2261 124),Z3614,(R u50 Z882 50)⟩,⟨(R u7 Z1148 7),Z2624,Z3884,(R u7 Z1148 7)⟩⟩,⟨⟨Z287,(R Z1603 u79 79),(R u57 Z3112 57),Z4050⟩,⟨(R Z678 u30 30),(R u101 Z1938 101),Z3335,(R Z678 u30 30)⟩,⟨(R Z938 u27 27),Z2346,Z3690,(R Z938 u27 27)⟩,⟨Z1194,(R u101 Z2736 101),(R Z3941 u76 76),Z1194⟩⟩,⟨⟨(R u71 Z367 71),(R u37 (R u1 Z1677 1) 37),Z3158,Z4074⟩,⟨Z764,(R Z2033 u48 48),Z3439,Z764⟩,⟨Z1003,Z2374,Z3776,Z1003⟩,⟨(R u57 Z1242 57),(R u50 Z2771 50),Z3962,(R u57 Z1242 57)⟩⟩,⟨⟨Z456,Z1765,(R Z3234 u64 64),Z4104⟩,⟨(R u65 Z847 65),Z2161,Z3519,(R u65 Z847 65)⟩,⟨(R Z1075 u69 69),Z2488,Z3832,(R Z1075 u69 69)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3985,(R (R (R Z1336 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1563,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4018⟩,⟨Z605,(R u101 Z1898 101),Z3306,(R Z4148 u48 48)⟩,⟨Z892,(R u37 Z2278 37),Z3619,Z892⟩,⟨(R u71 Z1165 71),(R Z2644 u123 123),Z3899,(R u71 Z1165 71)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3123 57),Z4056⟩,⟨Z689,Z1957,Z3382,Z689⟩,⟨(R u91 Z948 91),(R Z2353 u48 48),Z3710,(R u91 Z948 91)⟩,⟨(R u56 Z1200 56),Z2748,(R Z3946 u76 76),(R u56 Z1200 56)⟩⟩,⟨⟨(R u1 Z392 1),(R u101 (R u65 Z1703 65) 101),(R (R Z3183 u30 30) u58 58),Z4082⟩,⟨Z775,(R u121 (R u107 Z2093 107) 121),Z3452,Z775⟩,⟨(R Z1020 u92 92),(R (R Z2404 u43 43) u48 48),Z3783,(R Z1020 u92 92)⟩,⟨(R u121 Z1268 121),Z2806,Z3968,(R u121 Z1268 121)⟩⟩,⟨⟨Z460,(R Z1814 u67 67),Z3241,Z4112⟩,⟨Z859,(R Z2169 u122 122),Z3534,Z859⟩,⟨(R Z1102 u30 30),(R u121 Z2525 121),Z3866,(R Z1102 u30 30)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R u57 Z2920 57),Z3989,(R (R (R Z1340 u92 92) u94 94) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2216610 ok2216610)
