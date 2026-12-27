import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s1723844 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12482895930) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6789194545579406164104) (lf 909391) (lf 69826438225983)) (node (node (lf 1695903) (lf 15301656676) (lf 1695903) (lf 1695903)) (lf 35737416605713) (lf 104576584825608357357961242) (lf 3326257)) (node (lf 1286173) (lf 139101174472891) (lf 1013431976714764448) (lf 3539301)) (node (lf 93469629776035) (lf 55531042021381) (lf 16980484331) (lf 16912539772))) (node (node (node (lf 78582687194285503361908741) (lf 12885737536) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 129205167022243) (lf 696403) (lf 3326211)) (node (lf 1204243) (lf 12953460881) (lf 105180088500219139439820828) (lf 3375425)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 128108474179749) (lf 3424627)) (node (lf 55528894275589) (lf 44535120437257) (lf 1957999) (lf 10469818396))) (node (node (node (lf 1630343) (lf 16913031292) (lf 1630343) (lf 1630343)) (lf 130304007577765) (lf 120960776315076) (lf 3326223)) (node (lf 29139004465157) (lf 169328347742228) (lf 139103053652125) (lf 3293515)) (node (lf 1318945) (lf 69823216705567) (lf 57731273498665) (lf 3441023)) (node (lf 125906229502117) (lf 745551) (lf 1007667) (lf 138549740404776))) (node (node (node (lf 95118293082253) (lf 15302516836) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 53332287332425) (lf 3457315)) (node (lf 2214764553) (lf 12953526453) (lf 105785658228184424664121374) (lf 3539287)) (node (lf 106113677910173) (lf 1441222253865205792) (lf 7449960547) (lf 1105987)) (node (lf 95668720124038) (lf 6241755205) (lf 8255135803) (lf 105565196386356)))) (node (node (node (node (lf 1597573) (lf 125356808634426) (lf 1597573) (lf 1597573)) (lf 8560118009301034123400) (lf 1958095) (lf 14093889002892771967038)) (node (node (lf 2214731785) (lf 1032294) (lf 2214731785) (lf 2214731785)) (lf 11879702701) (lf 53332555817045) (lf 3473717)) (node (lf 10478164982626875768844) (lf 103916399599773) (lf 6913040483) (lf 3457383)) (node (lf 55528088969251) (lf 125907840344261) (lf 139104127639725) (lf 94568469331996))) (node (node (node (lf 11074117765) (lf 13423370312) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 679955) (lf 3514795)) (node (lf 84672462880915) (lf 3557187619) (lf 123709890977949) (lf 3506497)) (node (lf 2214846491) (lf 1564735) (lf 127558718357668) (lf 3449251)) (node (lf 99517145063587) (lf 99135754527527676485877768) (lf 13503516619794991923246) (lf 98967321215016))) (node (node (node (lf 2751602697) (lf 13893173320) (lf 2751602697) (lf 2751602697)) (lf 6936768500368374268044) (lf 990910679573102740) (lf 3424537)) (node (lf 117108525670547) (lf 103915996881045) (lf 9298167940976811278492) (lf 3342673)) (node (lf 6509830175) (lf 106115691405471) (lf 15638241481) (lf 10469212167)) (node (lf 8412490009117514285188) (lf 1679555) (lf 1666398938913718322) (lf 105564659515436))) (node (node (node (lf 918828891648401540) (lf 16913129596) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 123709622493385) (lf 3375401)) (node (lf 153937533730824) (lf 1531963) (lf 70925010329693) (lf 3318163)) (node (lf 123708011454621) (lf 869299194036617376) (lf 130857723322538) (lf 1695751)) (node (lf 26940786663433) (lf 14832771277) (lf 1711438235534573660) (lf 12080242740)))) (node (node (node (node (lf 1597587) (lf 12885450816) (lf 1597587) (lf 1597587)) (lf 32438613270563) (lf 12396644407632502292496) (lf 70927023611969)) (node (lf 82209907429036952849055752) (lf 106114751766697) (lf 68725718605853) (lf 3408183)) (node (lf 103914386186389) (lf 106115557138589) (lf 1876069) (lf 3342701)) (node (lf 24741763391493) (lf 125908377247941) (lf 16980484301) (lf 10469531676))) (node (node (node (lf 13221798021) (lf 14228676692) (lf 13221798021) (lf 13221798021)) (lf 59926672416781) (lf 12544200349672429731908) (lf 3178761)) (node (lf 5704425491) (lf 417811) (lf 123709890928845) (lf 3375433)) (node (lf 6375858207) (lf 4362592303) (lf 57731273252903) (lf 3391869)) (node (lf 125906229436579) (lf 119311039013001) (lf 15906709681) (lf 13087604776))) (node (node (node (lf 92918464454789) (lf 13422608456) (lf 92918464454789) (lf 92918464454789)) (lf 8707709974640019669132) (lf 188022797303878) (lf 3244315)) (node (lf 117110136348821) (lf 103366241058964) (lf 6510338139) (lf 3473749)) (node (lf 6509830173) (lf 35738356162593) (lf 128108474212521) (lf 11543085063)) (node (lf 1368103) (lf 1925327) (lf 15638143161) (lf 13892943916))) (node (node (node (lf 9961593105864873607174) (lf 125358553464916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 123159866671304) (lf 3506473)) (node (lf 32437539397651) (lf 104466222637226) (lf 106389051217826615441096736) (lf 3490145)) (node (lf 1008911880453079184) (lf 811075) (lf 68726792478765) (lf 14228185172)) (node (lf 10920940892388331929608) (lf 13758931085) (lf 16980476092) (lf 125356405981236)))) (node (node (node (node (lf 872488965) (lf 13893107776) (lf 872488965) (lf 872488965)) (lf 102816082665643) (lf 15101206729) (lf 3195139)) (node (lf 14026940553) (lf 11879686289) (lf 68725987057693) (lf 3522871)) (node (lf 121508719730829) (lf 139101174472861) (lf 13134550210374361710628) (lf 3342703)) (node (lf 55528088969221) (lf 8412670172895966150788) (lf 139104127590573) (lf 13892812828))) (node (node (node (lf 581639) (lf 15302418532) (lf 581639) (lf 581639)) (lf 95119232770189) (lf 121510599237829) (lf 3211535)) (node (lf 5704491029) (lf 169328347856932) (lf 139103322218653) (lf 3539273)) (node (lf 14966595743) (lf 69823350956063) (lf 13208337187768711561254) (lf 3539325)) (node (lf 99517145063557) (lf 8560262138234951729288) (lf 130857454665904) (lf 116559507521576))) (node (node (node (lf 900799099506311300) (lf 14228774996) (lf 900799099506311300) (lf 900799099506311300)) (lf 7449485359) (lf 729173) (lf 3440925)) (node (lf 954862087519248530) (lf 20804157478) (lf 69825498701855) (lf 3408215)) (node (lf 6509830161) (lf 1441222253865320496) (lf 15638012073) (lf 12482723847)) (node (lf 6912532515) (lf 1053962173398220994) (lf 8389615707) (lf 11543560236))) (node (node (node (lf 1695889) (lf 125359358771296) (lf 1695889) (lf 1695889)) (lf 26941189365801) (lf 6241869851) (lf 3440941)) (node (lf 102814874558611) (lf 104466155389082) (lf 123709890961569) (lf 3391845)) (node (lf 87650737709102135901454371) (lf 55530505183301) (lf 68726792233005) (lf 15301927012)) (node (lf 97318121808009) (lf 1695823) (lf 70927023824991) (lf 105565599039546))))) (node (node (node (node (node (lf 1106053) (lf 13893058618) (lf 1106053) (lf 1106053)) (lf 8560118009301034123428) (lf 1712335) (lf 14093889002893577404510)) (node (node (lf 1695919) (lf 138553766936676) (lf 1695919) (lf 1695919)) (lf 35737416572945) (lf 14967087323) (lf 3375413)) (node (lf 51129237069845) (lf 103916399665325) (lf 1013431976714698912) (lf 3359079)) (node (lf 1351717) (lf 97926090784102505085681668) (lf 15906726061) (lf 1032199))) (node (node (node (lf 10000343173) (lf 138551351017536) (lf 10000343173) (lf 10000343173)) (lf 1053937981860438178) (lf 6107603027) (lf 3350935)) (node (lf 1812111379) (lf 7084346957107568115856) (lf 105181121531399715726917660) (lf 3408193)) (node (lf 8117414155484147122316) (lf 7084401006900703232156) (lf 130307497435301) (lf 3506547)) (node (lf 88255274378863047984037892) (lf 99135754527527676485877828) (lf 69826438324327) (lf 138548935098396))) (node (node (node (lf 1122313) (lf 1032259) (lf 1122313) (lf 1122313)) (lf 130304812916909) (lf 120960776315028) (lf 3457297)) (node (lf 46732801187861) (lf 103916265447589) (lf 9298167940976811344076) (lf 3342667)) (node (lf 2214846493) (lf 8523341871) (lf 57731273269289) (lf 3506559)) (node (lf 125905692565637) (lf 876623) (lf 811091) (lf 11275321384))) (node (node (node (lf 95118293049477) (lf 835663) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 6510288981) (lf 3178789)) (node (lf 153933775536136) (lf 12416622761) (lf 122610177917086) (lf 3359067)) (node (lf 123705863954589) (lf 869299194305118384) (lf 16040960235) (lf 1597575)) (node (lf 1384489) (lf 7315497029) (lf 2072701) (lf 12080144436)))) (node (node (node (node (lf 1204359) (lf 12483084346) (lf 1204359) (lf 1204359)) (lf 8560118009301034107016) (lf 1712209) (lf 14093884496544365527102)) (node (node (lf 3288473609) (lf 16912466044) (lf 3288473609) (lf 3288473609)) (lf 106114751783081) (lf 68725987057755) (lf 3506485)) (node (lf 88521223397525) (lf 139100906021037) (lf 7181475939) (lf 3506535)) (node (lf 29140078338083) (lf 125908377215173) (lf 16980484325) (lf 98966515908636))) (node (node (node (lf 13221601413) (lf 1695811) (lf 13221601413) (lf 13221601413)) (lf 26941055131685) (lf 1744981) (lf 3522821)) (node (lf 1220629) (lf 3557187603) (lf 139103053766869) (lf 3522881)) (node (lf 4228128799) (lf 4362592315) (lf 1062977070777794724) (lf 3187075)) (node (lf 125905424130211) (lf 99135754527527676485861384) (lf 13503584176538449985582) (lf 102265856147496))) (node (node (node (lf 4899086345) (lf 116561655005256) (lf 4899086345) (lf 4899086345)) (lf 8707709976289488486564) (lf 1540282755513466950) (lf 3473689)) (node (lf 117110136283283) (lf 103366442524836) (lf 9298154428528259072156) (lf 3375445)) (node (lf 53330676293663) (lf 105565935485086) (lf 15638241449) (lf 10470088732)) (node (lf 8412526037914533249156) (lf 1794253) (lf 1908953) (lf 11543273516))) (node (node (node (lf 647185) (lf 1032271) (lf 647185) (lf 647185)) (lf 11745452199) (lf 15101272277) (lf 3408169)) (node (lf 1261056276323008520) (lf 11585104751532957909034) (lf 53332690051105) (lf 3375457)) (node (lf 123708011454609) (lf 869298094524989600) (lf 1941613) (lf 1105999)) (node (lf 10920688686960707141640) (lf 15906513101) (lf 1711436586065690716) (lf 13893009460)))) (node (node (node (node (lf 1597603) (lf 13087801408) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 14027432137) (lf 70926889394241)) (node (lf 10805715085) (lf 11879686313) (lf 68725987057749) (lf 3424567)) (node (lf 121506572230805) (lf 139101174472885) (lf 59930162520101) (lf 3211631)) (node (lf 55528357437477) (lf 125908377182341) (lf 16980484269) (lf 13087506460))) (node (node (node (lf 1105927) (lf 15033172035) (lf 1105927) (lf 1105927)) (lf 11068532859376786292772) (lf 12544200349672429731860) (lf 3326217)) (node (lf 29139004465171) (lf 3959840803) (lf 139103322218709) (lf 3408201)) (node (lf 10805829787) (lf 4362592287) (lf 61029808136231) (lf 3416479)) (node (lf 99517413531813) (lf 8560262142083443769540) (lf 130857723298000) (lf 109962437656616))) (node (node (node (lf 110512261111941) (lf 138551887888456) (lf 110512261111941) (lf 110512261111941)) (lf 8707709976289488437388) (lf 1777753) (lf 3277083)) (node (lf 117110136283269) (lf 846777897163456660) (lf 69825498701915) (lf 3490133)) (node (lf 35736342732817) (lf 70922862583857) (lf 1908937) (lf 11543830572)) (node (lf 2751782947) (lf 1794243) (lf 15571026104) (lf 116559775957036))) (node (node (node (lf 1187975) (lf 14227914836) (lf 1187975) (lf 1187975)) (lf 16040452263) (lf 1794139) (lf 3522857)) (node (lf 50031738724379) (lf 104466222637210) (lf 106390194929471084095537184) (lf 3514795)) (node (lf 1335331) (lf 1614019) (lf 68726792429645) (lf 15033171975)) (node (lf 10920940892388331913224) (lf 15906611405) (lf 16980345020) (lf 12080431156)))) (node (node (node (node (lf 2483101701) (lf 116561118134336) (lf 2483101701) (lf 2483101701)) (lf 102815948431523) (lf 14027399313) (lf 3227907)) (node (lf 11879587985) (lf 106114751733905) (lf 68725718556749) (lf 3359035)) (node (lf 6936696433977169445004) (lf 103915996946589) (lf 13134568224772871192612) (lf 3482023)) (node (lf 29140078338053) (lf 6912811079) (lf 130307497500845) (lf 116558702215196))) (node (node (node (lf 1122439) (lf 835651) (lf 1122439) (lf 1122439)) (lf 130303739125925) (lf 121510599237781) (lf 3244303)) (node (lf 3556941829) (lf 169328347856916) (lf 139103053717709) (lf 3195211)) (node (lf 12819095707) (lf 4228341807) (lf 13208364209916567142438) (lf 3359103)) (node (lf 125906229469349) (lf 8560262142083443769480) (lf 129757943038128) (lf 123156577386536))) (node (node (node (lf 24740957921293) (lf 15033172047) (lf 24740957921293) (lf 24740957921293)) (lf 3154468903) (lf 6510288969) (lf 3490077)) (node (lf 954862087049461892) (lf 20804255782) (lf 8523604059) (lf 3424599)) (node (lf 6510092321) (lf 1441222253865320480) (lf 1925227) (lf 12483354682)) (node (lf 6912598055) (lf 5436448837) (lf 8389615675) (lf 138550008840236))) (node (node (node (lf 1302663) (lf 15033221216) (lf 1302663) (lf 1302663)) (lf 35737416622121) (lf 6376087635) (lf 3457325)) (node (lf 120409073885339) (lf 106115557187765) (lf 123709890896033) (lf 3424613)) (node (lf 11208532131) (lf 55531042054213) (lf 13429720636300764741676) (lf 835591)) (node (lf 101716168319113) (lf 663631) (lf 70927023726687) (lf 12482797626))))) (node (node (node (node (node (lf 1204357) (lf 116560715481146) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 1695943) (lf 14093889002893577404478)) (node (node (lf 927837191354318982) (lf 15301853284) (lf 927837191354318982) (lf 927837191354318982)) (lf 11215908654132681342992) (lf 14832853147) (lf 3391797)) (node (lf 51129505521677) (lf 103916399665309) (lf 1013431976446263456) (lf 3408231)) (node (lf 24741763391523) (lf 97926681079912863791333380) (lf 139104127639781) (lf 1106046))) (node (node (node (lf 11074084997) (lf 12885934144) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430763) (lf 5704933395) (lf 3449251)) (node (lf 5570256915) (lf 434227) (lf 123709890978005) (lf 3440961)) (node (lf 8117414157133615890572) (lf 9298023808194401697948) (lf 129757943210180) (lf 3539315)) (node (lf 88255274414894044026257412) (lf 99135164195684672269221896) (lf 69826438324271) (lf 10470015004))) (node (node (node (lf 2751537157) (lf 1597566) (lf 2751537157) (lf 2751537157)) (lf 130304812884133) (lf 118761551593620) (lf 3375385)) (node (lf 46732801122309) (lf 103916265447573) (lf 8265136760400524181660) (lf 3178833)) (node (lf 35736342749213) (lf 8523341855) (lf 57731139051561) (lf 3539327)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 811059) (lf 98967589650476))) (node (node (node (lf 112711552966797) (lf 1695846) (lf 112711552966797) (lf 112711552966797)) (lf 11879702699) (lf 5973385289) (lf 3227943)) (node (lf 153937533730836) (lf 12953526441) (lf 1843297) (lf 3277149)) (node (lf 123708011454623) (lf 869299194305118368) (lf 15906726059) (lf 13422362631)) (node (lf 26940786663461) (lf 7315628109) (lf 14020102025499227553884) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 138550948364346) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 53331750363153) (lf 70927023841377)) (node (lf 5435957257) (lf 11879702697) (lf 68725718605909) (lf 3522869)) (node (lf 88521223397517) (lf 139100906021021) (lf 6778806307) (lf 3539303)) (node (lf 55528894275619) (lf 117111478853765) (lf 15906676941) (lf 102265050841116))) (node (node (node (lf 11074183301) (lf 1695939) (lf 11074183301) (lf 11074183301)) (lf 59926672416811) (lf 51132995625029) (lf 3547567)) (node (lf 1946329107) (lf 483379) (lf 121510733455517) (lf 3547567)) (node (lf 6375612447) (lf 35738356244511) (lf 61029942616135) (lf 3219847)) (node (lf 99517413499043) (lf 119311039013061) (lf 131407344681134) (lf 105564391079976))) (node (node (node (lf 4899282953) (lf 123158724870216) (lf 4899282953) (lf 4899282953)) (lf 8707655931444491223180) (lf 188022797303890) (lf 3490073)) (node (lf 99516339626117) (lf 103366442524820) (lf 9298167940976408625308) (lf 3391829)) (node (lf 2214830097) (lf 105015844126878) (lf 15638241481) (lf 11274616839)) (node (lf 8412526040113556504708) (lf 1925325) (lf 1908921) (lf 13087637548))) (node (node (node (lf 647199) (lf 1695870) (lf 647199) (lf 647199)) (lf 12819226795) (lf 14564368585) (lf 3424553)) (node (lf 1269787) (lf 11585104751532957909018) (lf 53332689952801) (lf 3408225)) (node (lf 864779649745649808) (lf 565315) (lf 68726792478821) (lf 1695879)) (node (lf 10920940892388331929636) (lf 14832738501) (lf 1711438235534458972) (lf 116560312827956)))) (node (node (node (node (lf 873787397950718084) (lf 109964048269376) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 15101206733) (lf 1729453183866765376)) (node (lf 10805715081) (lf 106114751766673) (lf 53332555767837) (lf 3473719)) (node (lf 103914654638229) (lf 106115557073053) (lf 13134568226422340206660) (lf 3244399)) (node (lf 29139809902597) (lf 7822338331541218279556) (lf 15906480301) (lf 109961632350236))) (node (node (node (lf 73735) (lf 15033983072) (lf 73735) (lf 73735)) (lf 11068532859376786243596) (lf 12544182333624451366932) (lf 3244301)) (node (lf 1946329093) (lf 1482805) (lf 123709890928797) (lf 3457353)) (node (lf 10805829783) (lf 8523358271) (lf 13208364209916567371846) (lf 3441021)) (node (lf 95119098552453) (lf 7969930299079227113608) (lf 130857723297968) (lf 11274936360))) (node (node (node (lf 110512261177481) (lf 13422805064) (lf 110512261177481) (lf 110512261177481)) (lf 3288719399) (lf 6510288981) (lf 3326235)) (node (lf 810733704834072708) (lf 170428463464486) (lf 8523620447) (lf 3539285)) (node (lf 53330676293661) (lf 70922862469153) (lf 1908905) (lf 12080021511)) (node (lf 3154452519) (lf 1925315) (lf 8523849851) (lf 123156845821996))) (node (node (node (lf 1302673) (lf 138552693194836) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 6376104027) (lf 3195179)) (node (lf 10404368998033204142098) (lf 855787295844155546) (lf 106390194929471083827036192) (lf 3228003)) (node (lf 2617548835) (lf 1630403) (lf 68726792429613) (lf 15033491552)) (node (lf 101716168335497) (lf 14832738445) (lf 139104060407996) (lf 138550545711156)))) (node (node (node (node (lf 4630585349) (lf 123158187999296) (lf 4630585349) (lf 4630585349)) (lf 129205167038635) (lf 15101206673) (lf 3252619)) (node (lf 14027071633) (lf 12953460905) (lf 68725718556701) (lf 3391803)) (node (lf 8117288054694580748428) (lf 139100905971885) (lf 13134568226422339960868) (lf 3359091)) (node (lf 55528894341157) (lf 113263053914246) (lf 139104127393965) (lf 123155772080156))) (node (node (node (lf 1237127) (lf 1597542) (lf 1237127) (lf 1237127)) (lf 130304812884139) (lf 119311307415701) (lf 3260687)) (node (lf 5704425477) (lf 1387137825643986964) (lf 121510330736797) (lf 3244363)) (node (lf 12819095703) (lf 8523341883) (lf 1908841) (lf 3383707)) (node (lf 125905424130181) (lf 8560262142083443753096) (lf 1007715) (lf 125355600674856))) (node (node (node (lf 24740957888517) (lf 15034081376) (lf 24740957888517) (lf 24740957888517)) (lf 7449468971) (lf 794713) (lf 3522845)) (node (lf 954862087519248516) (lf 170428463464486) (lf 6376087583) (lf 3473751)) (node (lf 53330676293649) (lf 11806492703664705503264) (lf 7449976939) (lf 12885426183)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 8523833451) (lf 11543756844))) (node (node (node (lf 1433735) (lf 138553498501216) (lf 1433735) (lf 1433735)) (lf 35737416605737) (lf 6376087579) (lf 3522861)) (node (lf 120409073868947) (lf 106115557187757) (lf 123709622460577) (lf 3457381)) (node (lf 11476967587) (lf 55530236715013) (lf 13429788191944845393964) (lf 1106022)) (node (lf 101716705222793) (lf 647239) (lf 70927023726655) (lf 13087752250))))) (node (node (node (node (node (lf 1335429) (lf 123157785346106) (lf 1335429) (lf 1335429)) (lf 8560118005452542083208) (lf 1827023) (lf 14093889002893577273406)) (node (node (lf 1140957193) (lf 16912449638) (lf 1140957193) (lf 1140957193)) (lf 106114751783085) (lf 1810525) (lf 3424565)) (node (lf 10478164982626875818004) (lf 139100906021045) (lf 1013430876934635680) (lf 3424615)) (node (lf 29139809902627) (lf 117111747322053) (lf 130307900350637) (lf 92369446043676))) (node (node (node (lf 13221568645) (lf 13422362691) (lf 13221568645) (lf 13221568645)) (lf 1053944579064422562) (lf 745555) (lf 3482023)) (node (lf 10403094675) (lf 3959857203) (lf 139103322218715) (lf 3473729)) (node (lf 1302559) (lf 9298023808193998979228) (lf 129757943210148) (lf 3252619)) (node (lf 95119098552483) (lf 99135754527523827993837576) (lf 69826438291503) (lf 94569274638376))) (node (node (node (lf 4899020805) (lf 13422420040) (lf 4899020805) (lf 4899020805)) (lf 130303739076749) (lf 120960574849172) (lf 3408153)) (node (lf 99516339626131) (lf 101716973625493) (lf 9298167940976811344028) (lf 3211601)) (node (lf 4362346527) (lf 106115691405487) (lf 1908965) (lf 3342721)) (node (lf 8412526040113757855906) (lf 1695949) (lf 679987) (lf 102266124582956))) (node (node (node (lf 918820095555379332) (lf 16912449615) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819243183) (lf 6510288969) (lf 3309863)) (node (lf 153937533632520) (lf 105565532881064) (lf 53332690051153) (lf 3211615)) (node (lf 106113677893777) (lf 869299194305052832) (lf 16040943787) (lf 13422878792)) (node (lf 22542605918217) (lf 14027432133) (lf 1711438235534573676) (lf 109963242962996)))) (node (node (node (node (lf 1335443) (lf 12483280954) (lf 1335443) (lf 1335443)) (lf 32438747504683) (lf 12396576851988690042896) (lf 70927023841345)) (node (lf 3288604689) (lf 12953460911) (lf 51133398294557) (lf 3359031)) (node (lf 121506840682651) (lf 106115557138605) (lf 106993846205060452603936802) (lf 3309933)) (node (lf 29140078370853) (lf 125907571875973) (lf 15906676909) (lf 105563585773596))) (node (node (node (lf 13221666949) (lf 14227767363) (lf 13221666949) (lf 13221666949)) (lf 59926403964965) (lf 46734814781461) (lf 3383707)) (node (lf 3556941843) (lf 417827) (lf 139103053766813) (lf 3178821)) (node (lf 6375596059) (lf 69823350956091) (lf 61029942616103) (lf 3375485)) (node (lf 125905692565667) (lf 114912455598217) (lf 16040960209) (lf 11274838056))) (node (node (node (lf 79791760605864921497911300) (lf 125357748158536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709976289488486540) (lf 188022394601542) (lf 3522841)) (node (lf 117108525670533) (lf 101167217803412) (lf 1826911) (lf 3424597)) (node (lf 4362346525) (lf 1581121) (lf 15638241449) (lf 11275395112)) (node (lf 8412526040113757855876) (lf 1794255) (lf 1777849) (lf 109962706092076))) (node (node (node (lf 647215) (lf 123159530176596) (lf 647215) (lf 647215)) (lf 16040452267) (lf 15101272265) (lf 3457321)) (node (lf 32437673631771) (lf 105015911211163) (lf 106390194929471084095537232) (lf 3440993)) (node (lf 1008894837821505680) (lf 680003) (lf 59930565189677) (lf 14227767303)) (node (lf 10920940888539839889416) (lf 15906480325) (lf 16980476124) (lf 123157382692916)))) (node (node (node (node (lf 1089541) (lf 12885549120) (lf 1089541) (lf 1089541)) (lf 10994736881380318609451) (lf 14027432081) (lf 3162371)) (node (lf 11879456905) (lf 12953460909) (lf 68725987057741) (lf 3506487)) (node (lf 121506840682645) (lf 139101174472877) (lf 13134568226422340206628) (lf 3285391)) (node (lf 55528894308389) (lf 8412634141899923931268) (lf 139104127590605) (lf 10469629980))) (node (node (node (lf 319495) (lf 15301640259) (lf 319495) (lf 319495)) (lf 130304007577771) (lf 12544200349672429617172) (lf 3162383)) (node (lf 3557007381) (lf 1387137825643986964) (lf 139103322218701) (lf 3490121)) (node (lf 12819112095) (lf 69823350956079) (lf 13208364209916567371814) (lf 3473789)) (node (lf 125905692598437) (lf 8560226109437932765320) (lf 130857723101360) (lf 13892911144))) (node (node (node (lf 756683911430455428) (lf 14227767375) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228259887) (lf 5973385289) (lf 3391773)) (node (lf 954848892909928580) (lf 20804255794) (lf 6510338079) (lf 3359063)) (node (lf 4362346513) (lf 1441187619047604256) (lf 15638012073) (lf 12080701492)) (node (lf 6912548903) (lf 1925339) (lf 8389615723) (lf 125355869110316))) (node (node (node (lf 1433745) (lf 14228111444) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 6241869907) (lf 3326251)) (node (lf 102815008792731) (lf 103366643761306) (lf 106390194929469984315408416) (lf 3375461)) (node (lf 6644097059) (lf 1613893) (lf 59930162339885) (lf 15301640199)) (node (lf 101716705222821) (lf 15906480269) (lf 139104060407996) (lf 12080627764)))) (node (node (node (node (lf 4630618117) (lf 125357211287616) (lf 4630618117) (lf 4630618117)) (lf 129205167055019) (lf 8265082710607389065360) (lf 3285391)) (node (lf 14027202705) (lf 11879653521) (lf 68725718491165) (lf 3350935)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 130307766132933) (lf 3391859)) (node (lf 55528357404677) (lf 1646665) (lf 9298226494919463764140) (lf 125354795368476))) (node (node (node (lf 1368199) (lf 16912449603) (lf 1368199) (lf 1368199)) (lf 103915728511141) (lf 121510330671253) (lf 3293455)) (node (lf 5704687637) (lf 1387137825643986964) (lf 139103053717661) (lf 3260747)) (node (lf 14966841503) (lf 69823216705583) (lf 57731273498697) (lf 3408255)) (node (lf 99517413499013) (lf 647245) (lf 1007699) (lf 11275124776))) (node (node (node (lf 9887797121271134789636) (lf 15301640271) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228243495) (lf 729161) (lf 3178785)) (node (lf 10604437638) (lf 106115288703145) (lf 8523603999) (lf 3490135)) (node (lf 87046201075363972919820304) (lf 11806492703664705503264) (lf 7315742763) (lf 12886007872)) (node (lf 96218610196643) (lf 7315529805) (lf 8523833403) (lf 102266661453876))) (node (node (node (lf 1433759) (lf 15033417824) (lf 1433759) (lf 1433759)) (lf 26941055115281) (lf 6107586587) (lf 3309873)) (node (lf 981871590655615122) (lf 106115557187741) (lf 1013431976714764496) (lf 3506533)) (node (lf 11476983971) (lf 55531042086981) (lf 15906726117) (lf 16912449543)) (node (lf 128104984289417) (lf 778319) (lf 70927023595583) (lf 109963645616186))))))
set_option maxRecDepth 524288 in
private def p1723844 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x294e15382be94a3175430686068c2f1cac30b8000949f0544226893d89e61b6e49e86da949b16442f74a4b854a02dc51b4a49812a008c02b4a47854a28da522c2e305a5290e04a802300b1290615d8a3f91c610ca51ec5550ba528ee1bd8884947312642f446c38d860f1251bc2bb0d0a038a51ac30305a128ce2c7852a946303a44e78360945f14242a089c113e2145a516c4870be528ae0758a298d0a0aea513c2e10ba5289617285d294470a9416c4a21894a110a50fc5c10b8a17ac50ec6fd0a2d286e18282ca9433124c2194a1786560ab41ab8a1591720b5a509c553142311bc2e94a0f8b7e10ca506c2a50571282e0cb8a09854a0af2496c37b1259281e18d82ca9297171c219466f929619ba502c5eb131f263c2194a03873614e2500c295050e02124acc5e50dfb256437e49d9861e0b2a327c46713b1192639486488c5b18b432746398c7201c24ffc68501d5226e19483688cdb0344166462f8c5e226a313c6270cdd1896312866d138127f6444891b855a246a4fdc2e1059522ce45981f293f31ca433649f783760b7c16549f583820b42459c8b30cd91af635e83c493e7053c1ad48e58cde1c6c32546cd91ca1b324f8c6f90cd524b628485148e3b14242108435125a1b2c39e871c93df13ac07249ed88c6056c07249eb818627a624a846093cf154c42a49e18a32170c21a446188c227824f2c4150a0d278e1bd893a93c30dec21b49df863217da4ecc15113b127761bb843693b711944ecc04d01d5275e05f84348b3b16742fb46bf8dca187e1e2861f0d7d2756032825293a7149c442464d8de619324e8c357139f22cc32449cd854e23624d7c9af037a081c293852907de009c1ca49cb83ae0b524e4c53d0a2a1474284819d0fb1271e03b8295138b0d341b449c38a2e16f42f349c18a82075c0f649bf83ae150c0f748f98c26056c47c85e6937b12cc23584488daf02fc16041cf8e7a1b5a0e3c1c7000e073a4ddc0a71373121407f49b785f60b2a4dac1bd040d26ce04d808493630c4c2f949af837a0e4c29449ad866a0d6239dc73b0e7a1a0a4d5c8b70e5d26a61468084934f0a841478084934b026c134808493470a9c15c49a18baa179a4cfc2a7057e23242f3499d8e521cd24cdc421089926661d3808d0745265e2ef82ea932b17043034993915a0ae24c8c27304d208224c7c7350d9f1ca43674985852226124c6c33d05ad262e2e085e892af0b7c4ab49898716149232dc6bb078918a6314865a930f162c40f4985834e08024c1c21b05ed260619a880e8c47188c361494f868e253a4bfc4d50c0d25f6099897185e60bdc09b897092f70c342f9411185e2044417c4979897e25de18c85f292eb23cc397417b841205ec105497391c610d24b8c26d0109195e399865692df0d844b6c933058125ae2c5852692d315ac24385ee82db13fc283813902d9259e0d98293041525961f783ed0bdd258e18e82ca92c30cac1ab495f8baa15d42f3495d917a14e24adc5db0bd1256638d873692af0a440d9820a92ab0e2c2944953802a25461b9837507710fde456851880cf092412583f700cd253e1a48084929b1bf438d86d084cf099c09b80849297189c3444949880610141dd465d8c5a197233dc71b0cf5251e14580848df31ccc37c494583520b2a4a1c313059525062c985f0927f0eec1dc83e7073124f631286ee9277108421a4939893a17aa33cc6870e5219e249bc293053a1f2249ac357056e24ce44c86a28ceb1cb433a493185c624be23685590ba520c64188014925b10842e4492b88320eea494c77110b20212493c4190a0d249633c86fb8e521bea3fec7fd0eb60052491c29d0411248614e85b8923f151c2e9491d85c6153c2e9491b865622ea48cc58b0be1245e301891591e61baa489c2d9122322dc334490f887617ca486c27d0f9d242e22686d70c5e1914072490981ca1a3e347873d0c89241e03883c50c721cb435d490587ae1322481c3770889240623588ff896a110a47dc46b11f523f625f85f28a4314842e948fb8966110a47cc8c306c11bc637986f08a431484222473189e61cc439986ec91ef032c16648e991d21cea383c7290e0d1a66316869891eb153c29348f38e7a1cea478c4d509e523be3a086938e521a4a476c74111d71ca436d48e98e7a1a82346c62d0d1914c616c8531089d239e07386858d0a2396399864691c71b4c34548e18e3a1722318c071009e18dc395863091bf034416848dd855a0b62320c0710c46190246dc49909e523660c782b891af067415c48d582fe0782469c16502d60212466c547119923461bb8434919f163c0e08526919b163c29348cb832e0ae2464c89f0e691b4e31486d2918f0a9c15d48c586b6230e35188c18e661cc2450c095114122fe284819303ae145c29b88bd8dee1c0e39e8702917709f40eb835705aa22e635088b78e7a1a3a45ac005001e0722459c7290d4922c6084810700ba03c407788af800201c430c872d0c711876000861b8c3a186a456c68911571c6c37e48a9854a0aea355c62d0d55229e39986cc914b00041e2861b0e4e1af2451c4b30bdd2286104820b02f6078244fc6250d0d227620e829f0b71226e34782d691331ccc342489786120bbc12748958ffe2024402837b08610f561ea801491271174227489189ae0ccc447c44d0b8e0b5a446c38b0881) (q (ReplayFast.packedGroup 6 0xa6014874b10630c844184951802a20e606382cc9063164c2fb474b907200a63a58951106200a43ef483190621f14014c31f019a049401482d092a328543c687c712a2201250ac32b055a20c441a878890630cac15688308e971d2c50a87df151f0c7c2f94a1586560ab42f9831f0f8a20c650a87529053004400986c08ea709f41ac474b905220c43a9874b12a311644a84a8b939624440f648399072203454487de8ffb004c00887fc907320e43c587a315130c742f94a4f8026004437948bb93e620f635088b7139621ca395c0130e5520c641887a90f561e1c3e0883913621eb2418c83d105222ec3ed87c515161e2405c87c708a60cac41889f308de1a943ea864913d922ee41e88291176267e5278a7d055a114c3d1877f107e219c05c899f08de21f424a815101ca191432387e5116e195c19d8a8905b1293e53e8453151e267c2378421152617cc18987ef0fee125426a8a4e9527108440e8495149e2a4626a8824951f1e2c4d8878e933f114c52e80b908a6267a546c04d150122ee13e8453117611bc4a8878d0f3a056c50b48bb84fa114c418878d055a0cac50a8358907b20a441e8a8d08b222ea546c7a90f5a26c43e04a8b93621f2245dc8bb14d51f9615686450c8e22dc32b82d50fca2a2608481d300b622c2543c20f115d22ee45d8a7c94ff010c53f8a85916e16a253fc6cb0dd610dc27b837708160ef245dca7f1176208c3fa8a8385c21c9a45dc0b906ea17bc45d864501ce1c9c02185cd0b1624fa540c0e70d1e16a2535ca7d14d629fe3c5878f13621e8a53ec7f9101a26c43ef4a6b94aa297642982ad1116221c19e89cb0736108452cc6970d6e113a52ac0b9133f22ec32280e7009a20544d887e691770ab445b85a905b2075c444483d9052116441e87890f1a1e1c13e82ad117520f641e89510f8e0ab419589f30d4222dc4e587d892a3053c05c827d105a0d8245dc32b06b21a8445b89cb0f412116294852710830fbc1ca483d8f5620e6156832b106b28544f948318172053c418832b0f8e1ffc13e804d06c2273c075483186b620b6352864901c920a640287ed10ea1f4c3cd87b9105226c440d4829855a0cac0a788bb10e5204e0c981f28fcb0ab40ea82d48f9b0c4c17082cc8f631ed43d788ae8f270c2403082488f0320cc42d8773115d1de607c82f28ee30a9439e876d85761d9e44c86908ec70aa4155861c8e5b1cb4179428785fa0a1c14a894f010a03dc17a475f890a0bda3a7c787032e1e7a39ec2a505ad1cce15282d48e5b03f41e9472b80221c820d1c6170c3a198c35e857303451ca612782490b06163c009800903951c9e2a985d28e4b176c4cf472380f6254200ac77500291c7e3c0871e8e371d7c38d47098eae1c22390c77110611bd63be86f48de71d2c37946e98ef21ba2371c7850dc51b7e3a786de8d831d4c36046ad8ece1ab21ecc76d07b109ae01f826a86eb10141ba469f8eda1a7a1ecc76307b1004e00983d8801300241ec401180220f6200ac83500291c7e42080148e37204c00a47098fca005237ac83d00291bce3c980148dd320e400a46e3908a005236fc7b100291b063e680148d5b20a400a469f905a00521e9c3d300290f261e4801486e70dcc00a40018d3e0002340c69f0d01195634f86548c671a7c31943c58dd20f12038c6e900e1143e393850e8ccb1c9c332465b8e5a196a30cc72d0c3118ae395862a80431ab401046738d5a19ca33ec6ad0cf918ee394863a8c6f1ccc31b469d8e661a7235bc6f30dbd1ad637986b682f31c6c0bc40918e360242330c71b0e11190e38d86b489031cf424045c98e46172231fc7250b9118ee39085c88c6f1c7c2e4450f8dea143a240c6e309010f1636083c482f319840bc40918c860242038c63f00e118ae31b80708c4318ec03840218c560082000c6210001271e52d8a5c935f00244d749a580ea271a4bec29514d519de200867692a302044be493f92a224fa45fc541117d18c601a863091ab11644cd45ab8aae29522d4c2ad1319077601b81dc8a1f0dc428744e3880216aa207c3fb081d0e161b6838489c310042d4441f87fe13821c1c36d0705013e01a804e88230fec2084407881226921cac3730729015e01d805680b300ec02c40df8806107a01ec03d01bd09ae13588d483c300fc0f0439786e60e5a1cec40709c50dd61ba839c8b5b10242d64a4984de2962521c03b148526ee01d8a488227044c4dd4a7b8a1214da31ec63d00e1238615582a9032a187230cc61900011a6e0eb81ee84cf1cf434d409b8136099a35dc73d11c10a2614c82890109194610d82f08c3703d4000861b0ca119de1e285a90d761cb43894623878a188c33b4a7992960aea1fac3f307ea093a4c7c98f0bd129de26f84db120d197e03886370e56197a53ac07700ea0d32539c4070806141238bc5d50bd118f638b863c94e3065c3eb4a6f854a272a536c80709aa203a535c07502d6271c17e836a94cf17543034a5d94ba299a1ccc373073110be2e1842f0a3129a621084328d0f17543434a678b7216ec1f9856307b1299619485a10c09298e1bb83b294c306740c787bc94bf0a9446c4a5d86e60dd41d949478536251a52dc409080616e24dac421089d13361eb84c2898f13341e584c6933b014c4da46878d0e26742f44a598ace088a52bc1bd0a4d295614f80550411) (ReplayFast.packedGroup 6 0x6cc18182ca96ab00b406b4ad5832e2b542e285c316a725cc15e4ad5832e2b521dec41907792d463308694969f11042218b4d805e0e5a4f2c4b113c92d2e02280b501d52d262e0860489bb113c22884290c3a1af426e8620968f0abc1588618968b064c517493d88c624f446a4b4386660cc431c4b4191b2063c3448627137d2cfe1708b388e6f2cdc2ba88ab0e6e179a59ec4d50c052c8e292852700620e541e6841516452cee23885d296730a5c187836a966f15d455c4b35886a2cce36680e69663106423785068cab0bac176855f01ea195436149db8172053c4ed4b218846123459085e8965f15345084a5988ca10841cd8a5905b12cb635b8696922f245c2774b2b8faa0c543ce4b298f160c543e24b1d8f42033458e493b88b224ea593c31b018e0b42534c45914d12a8e19e8aa2964b118c50c4b238b7616cc14785ac96431cd436784309627216c5894b1f84fa23e258ec7a1018e1bd2130c26104b207b258dc5c30a712c6635e850d0c392c5e3a48791120d2bf62b887c693b309ec19b83588e1f07044ec467f8c7201c430c867f050a2bf22bdc57b078b0f1438745a58b4a181258ac7831086241a589c7731066241a588c28302ae0d82587c31b0f492c363ce831b0fa91afe0a480e889431afc2504b0b86220c3c3c44b098f3a031c0668014960f0dbc1b6843095cb14345724b0590be20dc3bb89069607073c2274b0186220d9257fc1570c412bf60f9817503e12bee1bf857c95f3097c16c4af790d2004c00480110e3d2bd60ad835a8e5721643954a558b162952579c5911539295643085910026002452a4af18b161fc2577c4190a052bb62c587d695d7162c3cf4ae9868a0d0c31c4ae7862e1b5c0c787c695cb062428b4adf8092055c075448f82aa0d6a1f0cadf08660f8424746e5865e1d4a244c48909e5187e01a80e887bb0c4c18f878e87b70f741ed843689eb0c7418f878889470fec1ff84f487c310cc1f08434891f187c37284a28903108c079848f15be1202571c36f06da10d2196c147065a0d6a570c14701c92b7e21184750865197e05f88c6870b18ac31c86af0c321094219843507c20e120afc65f02bd2b7620083ff0c0520d61b783710d7510be159842e8683177c26c8340885f0624286842f0d7500a601487ab0f721f0456f832b055a2b7441a8a8f0f0d2b663db8ad895bb0cac56e4adf8f561eb44d887c3067a1ee456ec8bb0f512b6e0df82d2956713545594ad98012004c00886de86830d04303472b80121caa56bc32f13e52b5628c87010dfe1a3436982bd0b8e275a568cad110f52a7640c8a9c93c311944f04ad38dae1a144ed4ac7918e0cbc5634ad188422aba527c009149d2b3e31381f294e3063c5384acd8b1617ba565c03501cd19be33781f2959316642f74ac792660d6a562c6610d112b0e0c7896e95830cdc19c8620957f14242a085168d671be43594abd8e021462535c59314d52aee2cb8585154f1fac5534ab98326145a55bc15b029e1e7255ac8a7155d2ace210846313da1134558c1cf0c892abe23180b9092a10ca550c3770a31267e30188ed08950ade37884f6805300a415b8875104620344cf8aa111152ab60eb8541155527be21084630d061a2c0e7864d0da627ba555c5090a7127be46a89ef08652a8605f82ad067a2a8416b49e18a8a0dec4f04aa18bbe1a4434988990e82273415e86050fb6065c2d082971106163c2a385b4933f208c3fa82e11542267c4454aa1815602e43d18a8d86220b324cfc80d067a177c156899f154221f24cfc33d0bbe267c28084cf0c0e23b446a499f88a611bc5468852856f00a415b87f9100a20f453e87c7054a02fc0c782bd0d061a2c34488b70c9a1b4c33d883d0f8e17cc18c878d133e17ba3fec0090ff9267e2b58aa88fcb01240ac80ea856f00a43f282b7067a21dc19e85ef0ad617cc15680bf15321a0c3458689116e1934369867b104a0c5c3ee818f133e2aa622c810505b2039c0f48234954b01140f7499f86321e92082c459084210cc08280e4856f0adc4cf4a7f84fe016c11a42b7855a29fc41e87d3031e0adc4bbc69105ad0ade44c82b712ee02dc3cd4a7f855a297454c4a6b8fa21644414c0091051295600886e8933f206c45dc0bf0ee11f963f2833d104a26c43fb47e591762a944d887f713621f143f687e50fde17cc18c878b133e141c20c87e708ca29523f2c9b10f8a1fb43f487e30eaa118c2f983190f16267c53580b902a212542a987e514fe03aa553c013002200243844aa591762094552881d10360ab42ef82d70fc21f2434886930df21d0430384cf0a02267c237831f102a17dc2b5858b103e064c1bd85450a392a964128aa3855a177c550c2d7153f1a4c3a0897e953b004c00880090e351ae633986b891772a243f0883d862e17ca014c029054a20f443a880d017e0cac52e88c6907b0a9441e880511761f1c54c827d11321a8c549c98106b122ee2c985ee907b0a9419588bb15262a643e9883d0ea52a6e3a986a31132236245dc32b054a20c45498a9911761e6a54cc0bf05752a4e1958a5d8c5e1a0a014c029101a0cac1568a9305ae114c43a8a9910fa11bc52e4a998656222c34987410e952a4e19582ad05ae222c34987410656177c549860710fa133c2804a97835a0b2a54ac6430c952a4e3498741142b0cac3a5c5df12fd))) (q (ReplayFast.packedGroup 6 0x2f2e2ec85e8979317a42f383e509161af25e3c6a311821a8447985d514ce18144d085e908ea15741f286c2978b0b540f282b882bb0a0c0ae8360978702dc0a789ff93fe0b025e0c0ab090e110a5dfc2c105722ef605d8762947f02fc51f87390e6a1a343678a78947f02fc4c585e9153216fc51f4ad586f62b525ddc3370672241a470c2c111c20aea5dcc421017e2862398c7310bd12ede4798a50939f0d6c4e780e891b7054446d49c5938a1bb25dac6f10dfd2ece53388ed08a12ec62a3852896ef268419a88c4880f2ddc22841638b6616ec0b184069213242439e4b6b96d62bd25cec6970d261adc3a08b9c975f06cc4b14b91972214925d6c42108952eae1d185350e061ac25d4c5c30a692e9e2558442974b117444748958b8e11321d3c3a70ff222545d1c807101e29b419a8b9e95a702fc5694ba18a8e14941f382698b7616cc13485ac957f065c55f4b9f88ba184457a86a1039e23cc5cec44d0b7e25fa45cc8b905b52e6e2a3858b0a4a149c4b28b9180620e52564c2a515912e0e2ac85d308da23544024b7f873614d25b5c9330575232e15288ca938b229c21947fd82b60d7a276cb6b03e60504334866b06ca22dc37c83290a2e171416b43a78ffa2254403845d09da14f42aa85470aa61eac40487ff101601341cd8b7f100a10841bd83a70d62073c44947fd89da2254403831306320c5c3ef878d0f8e02dc2aa85470aa61eac53087ff05821a1432740dd8a6a1c2c38386b70e82112c2df8b3c81b3036400280dc8537059c14d836a89db202c4e287df054a225440384ed0ffa1eac512846d100a2b2605f8b908ffb13b44e287df112a0d3c3fe867f100a02fc0eb82a5100e27bc16c82bd14161a440c78809114e1f1c5348487159119fe0eb82a5100e1d6c3ac87fb100211b41ba880f14da117416c86910d2a1a5c37c86610d6e11342e184290a6e169c33f804307720ddc1c5880916c7065c28c467f854a0b6434b864d0d2a189c5b281ef01d202ec0c7814902b219fa276c9c50fbe0a943fe8895100e1ffc5b182e50f56075c02684ec96cb0b6434780e689db119c1cd82d90d2a1a5c321864d0d6e0ea407484ed08a12d8e3ff89c50fbe22542e98a6d07362d8c18c878d016e114c1528b9b05752d8e22985f30be2121c5b18b9d100a030c210878d089612bc36c8b65114e2e0a5cec4bf016e1e325b1c48708a60a9453e880509562d8c5b287c71012067415e8b9b9552114253ec42108662dc422549c5912a0c4c1708a2708a617cc24382cd14da02ac21d8805084210cc36581cf11a91ff63fe8809138a29f43ef8b6d862624624e2c80b0ffa202444a87ff0a861eac2c5829d159a0b942dd83e901be01dc03a809d138929f653e82a5112a201c5b6846d100a2e464f78a9896e3229c36c4b6d94fa0a944058a250f56075c3b6c76d05b129f63fe8809015629f43ff80bf016e20143c6846d071612fc2244a7d90161ff440485430f5624642c58a2506322b343c680c30a4a10e440247fd8ffa202a4e4c0bf13de282a3fec895100e200c2a0853f0f561ffc512846d100a29b421088d50db2229c557878d063217c42f985910b0212bc3fe489594fa2dc440489c90ba611bc3ff88950a7e202a4e4c53d14fa284c44ac80b101e2dc440489c9100a10845b687590ff620043ff845716060dec2b585f10bde0c5c24387c7112a15dc5c84b7194fa27244028b2f0ffe115c405839b16da2dc418987df08420a9454c844f15531adc3454a7d96da0b843ef82e50f562e6c18b87c7031e0c643c689c9100a29f4344867b0d161b4c3268683116e0a9405f8a6912d22aa25cdcb6d1392201417287ab05c21f7c53e868b0da602fc573c5f3090e29a253ec0bf15ce282c5b8880893932db4259883d0f8e178c1a78a7d13920b943d5818f054a23ec40580ab03ae2e561608b938ece0b624e4cb6d08d6178c1a784b314fa0a9441e85d30bde110447d856b06ee147c05582bb10121a2445589c896db1fe45c98b6d100a11ac25985d30be623ec40780ab058a0cd43b887de96db2db44054b8d8da61a5a5b6cb8d0ad62db423787ff172a2c0e29f8b0296db2e4c40787f9066a174c5c6856b16da17cc5ca88bb0fbe0b8c18e87ab0f8e2e6613e8b44972f25342184b9390162e345c988050a7a15ac2a987ff16062e562c588089607115c1cd84210a120dec28a8b030ded2e4e5c6846b0966110447d851f07de00bc2a9839696db200c25b84a716d92e365c688a310092e365c687f895ab02fc56a413982720e725c8c6d11156190c3658703039e14241cd8515089614d44cc855d0b4e29da5c7c5550f552e3621085ef090e12e43c6845901722e2e0a7843317131b340724b87832e075c15282d50ece0ae25c2c6bb0d052e0e210842b0ffe115c44a4b8185860b9a5b1c5f10be616245b14b7f8be216045b185f296fb06c41654b7b8b1614925b1c80309562d8a5bcc15101c92dde35b870a96eb0b8c0dd82ce96e71a941ab4b718be617c42538b6496df12cc2f94b6d8b021ff25b5c1f311ca03a25b4c5810bdd2d9e1718a3c96cb200c2c285970ff922ce459836096c712ec3fe4b618a9625aa5abc2e316ad2d4e0d082bc803b006c00e8b5296bf0b5c596cb2d11a92d6e0618b5a93530a7c4d44af58c222bd25aec047115d2d6e19a877096b30a9419a82d696af) (q (ReplayFast.packedGroup 6 0x4b43fc85550ba62e8c292852708d611bc0188395079a2e823acc80f025a1fe419a83a7101a183c071804303e21eac35086cb04ae2bd41ad8b8f04ee201c5f680e10ba6082c237893b11761ffc3ef837b03762022096c80f01c6010c0f887ab074e20343ac87df0ff6239c365872f171e174c4ab820b0f8e06ec404812d12be2014306846b100d239e0f887ab0aaa073c45b87590fbe1fec0f887ab1016038c02185d3041205ec22981d103c201dc03f827106d20d8c16c83110b8e05bc227846f07361ffa3fdc1f1053a1eaa3acc1f10f560a74071804303e21eac5c7820903a20a94071804303e21eac105818317262832359c5d70ae2179a299c15b0c260d8212bc60f1359038e1d3880d04ae1fe44c0853309ca038c22c845f0ffe203c5f58a1281c714cc12b87f901c628c40a7878d0d66039c0558a4b074e203412b87f901c61d643fd8801016202f4407833506b22f1c3508001116e0abc16b46b384ae1fe407186490d4a2a4a299c3a7101a095c3fc80e3100e056c30983610d4a192422e80e884af0e9c40682570a6624bc403453383e21eac2aa88e684af203c0f887ab151a1554473880708ba0e9c40685d504ae1d643fd880114da1acc1a283430a661914375872f01d2236c2f481590f1a122c24b831515fa241a299c8b7039e23cc2268451167a171c16c85331015239e0f887ab144a114c235846f100a1ffc1a887df11ce039c4058645039e2f62546c3a7101a17542f387350d9e2a3440381f10f560b942aa829d0ba611ac402812d06a21f7a546c3a7101a17542f387390c5a07c43d582e509ca117414e86b301d20ca40a0836884af07c43d5829d04ae07c43d582e506c60ca440383a7101a203c30686b2948f009402c4257948e07c43d582e5074e203412b836b0f1a05045468805017212740758bf38c8e2cce4538a68951b07c43d5846b17dd291e0f887ab08a628942ac845f0ffd095e0b4836a81c7095c13b845901c61fe41a887df11ce2ccc096c8e703e21eac1728421074e20345348b25093a201c3c681690259239e0f887ab05ca02ac05c8a8c86a3116415280bf11ce2a62071c25701c61f7c45d8351148d038e12b845901c607c43d583a7101a1d643fd880105c6203c30783350d66284c3ff880b17b21b84355862d0d320d6c07382d705b6055c05880bd055e09544574bf193160b62523c0bf148d095e402825717db2fb44074bef8aaa28925c7c1f1171d2fb6402880717d611ac0f88a3d0f552fae402880708d62fac0f887ab074e20343fd880105ca0b8c3fc87df066a11d615285d505ae1dc43488693016e23043a089a10bd2299c302847507ca15742504beb83e21eac1d3880d101e28f430782e50ff1095e1d3880d04ae24be306880e84af07c43d58beb125e13943ff80e3074e20343ac87fb1002203c53686b304ae202c2ea845d0736114437086d911d618b4460874101d217a459e81590916125c2d1890697d713940f887ab05ca2e8c3fc40e384ee038a5c1c8ab0c95038e0f887ab01c60a943ef82e31706117c22e87ff1426201a5c1c0e3054a1f7c2e38b8301d219140e7844d09be203a5c1c1f10f560b8c0a0814702861fe43c6812d86220daa071cb830c8a2fac07180e701d202ac0a48143025a201c3c68b5f1497240440240e3970619140f887ab08a6117c22c845d0ffe20144038559144a1fe40a380e3015607c43d585d305c61f7c47f8a4b0f192fae1a2880e970707c43d588b7039e0b5c19981310ff20b945c187ff08be202c5f4c39b08a107c60f8880a97cf1a3c16b4be583aa074c4574be383ce039a5e0c4b511fe05a42208507019e0f9c1cb452d85762f042f441c3852e163c29285270b76070c1f3839483e307c43fc83a7101a075c5f1852d08a611bc2368807100a1084249875b0fbe0b845f386cb039e2f925f3c433155e02ac546ca8d0f192f96536844c8eb70a945dc867f971a0b62296cbe303ae07c43fc81e3074e20343ad867f0a7a174c1ba82e1101e120c3ef85d5100e29b4152845d0c1a0b6434b86930d6e1d04228852d0c0519fe5f1867f0fbe154c0f88a270ff119fe1528be303ae07c40f183a7101a1d6c2a9837509060b64403869108ba229c5dc867f10092f8e0eb87ff17c3150c5e2c45f07362f1422785c70b860b645a88538978b1b8436e86990cc20b642e2853883e30e9c40681f11303183c40741f1930207c25b8cb7114d107c63ad837503e2203a282cb470c7107c60f887ff178a078c359848388de10641d983bb004e015c04a80971662141424189c68d670e9c40685d5100e29b44bf87450e861a6435b8ba483e32f141d3880d0ff620040f8827d0f8e2604407880b03ae150c1cd86b305b61f7c34a88cf0cc22aac4044bdf82b625fc074862d0e892f762e3844e922b181c48a84f283e307c42a1880a97b7181447782da83e326040f84bd9873626d20f8c04d03e2075c4054bd781a223fa0f8c1f112220b6a5eac0e717a702c405e8618978b202c0eb8981178a2f4634c82da978b14f42a987ff0a8e202428481d70e1a280a399c33306621a6433981ef03e206641418639168e0b62359c1d7066a183c2ea82a50e661acc34887390e8a22642f385e90c0a299c46588d907ca168c23a857a8d670a94355868d0d322f141ac43a38a2a1acc1d14bcf8306080a5e6c5550405) (ReplayFast.packedGroup 6 0x2ac021844505a20eec1bb8183081614645da84f68c4b191432388b711822fc2291c1c112a90d4e30a888b0f4a006443f878506ea222431285cd05c20b8c2e788250f86184c0aa827d08ba050c518835310aa010c44289551312148c1dc46258c2a222c00c887f0f4a222447b82cd05961b8c0558183036206a444287c308ba054428485750a8203945c185168c2b17cc2f883f30956160460e435385c60d843e186a50326189200cc0190fee18543e1846b06a628f230ac88906a6050c509885486a71e141ba88890b9a0b8c3e1814309062152130c3070be5050e0eb8be08033006400787a511120ad4152814304c2215405b835318460aec0a78683104a22dc17282d903ae1f0a1a9c46b123d0a1646485ec84c311ac1c580d50889050e15282b50032003c23587a510da221413080d5016e110c2438143184e1dc415d87c306521a2c5fa8629104a053c195810701c603b411082f884c30ad400c800f08d603545fd4143894a12c4009408786fa068428c401988d61e94444886b0f06210c37180a11842221413082850fee0a9400c885517f614fc0558bc51846117c15d81db03b205340a1868b0c42193430e804701cd0066152846b0f0a0dd42ac8bf5104a0064055814f146e010c495401997ea20941cf82a503c611ac444886b0886121c0a780b7146e0aec3b687710d16076c1998629021200640438630850b1b8c23582e30196284c5fd4261910a1b8c23584e511121e143e18c270fee2f8c0658487096611145fd888b06ee09843c2837503060b3c2e6848284c3075c2a085090a321bdc38086fb116e1c0c33987350a6e27040f7826101160b6416d898b143e0d4c2ba82850c2a1a043a34c279112075c2a0850908d61e141ba82a5032e0ae434186890e06189c455853903de14641cd804306ee215420c83b49843308437188890f86075c61380ab01961db43fb4c2791121f0c0eb846b184d161e2c385268edb0a943b64c27888a0e2c5f08854984311ac3d2878506ea153c512882518420b8c3fb82a5016e053c6118855071630964aa81fb0771308e22f8a2901c930862a7846b0ba5307e5e281d113653076436801300221b8a60dc6a506bd2f2e1718839128a2914371472d8a1214fc28b40fd89aa2d7a002c0fd001e00141eb872d17960bda5d4c1cf0e062ea42274c1986f610d259ec8ed167926762a8899c91a3170c4688528936726cc02c820695fb0c6426085f685170d8c1b2828b02c121062a7891d03762dd457e85290a4e10f44204afd805e14a24f4c0b913d11cfe57e873e955714fc555412d936604b260bc53f0a12280a60ac5d71791304e1bc837d11493046284853f06f62f646018518971f0dec28c4a478b7e112a096c12d040d080e10185b50b720fac06f85af80ee291a101c5af0b762e3c03b827304052e3e2d683cd01be291e04c8ba28b5f158c2d785ad171e01dc101c991148e080a607c5d50c1a180a606c5b50b720fac04e80de98170a7460582030412009444ec05900ee227420e85ad0ac616ea605c29d171e13f420e836904e20784003805902f52c6e2dd8b1b0b7113a637b86fb039e1cd422885eb09d2179a45ec8bd0a6930260b5836a980f113c35b85c8980b108424e80b9140913161e684c498071adc37f4c018736101c29a4bff833a0afa5fec44508860ddc24385150dfa17b25fdc44508860fb41cb4bf9840600941044bf7866e169c30243ef87320fbc2dd49c582aa12544e24bf58ab22fd2522c0cd14892fd62378a24898b0f5c2624b19890e12541ee85f2931f02e424e898e951b0ddc49d4a45837229124b5c1bb12d51eae1ee8a2c8b5715642e9846f104a0a743d581a9163208242d583b10b7216ec2b185ad00fe09d45464b19971e078420d807f04e22a361b48363062205ba3d5c29d0ab2174c237846d0f562a34105805316312fb6046863097d70fbc1cc4be3888611040658372979709b41114bc7862220e24e2c9c509e52e8e104817b03c12a7e19e8a9f05b92e3e2dd85b904e62c6e2b185ac96330b2c167831101ae003c0f0807f04e205bc1b44afd9182257a16ec2ad067a0b7256ac45908ba21ba549c3c70806101452583b2951b156402a820a94db18444bf4a4f8176011c07549ab855a272c4d585e89497009c1cc4a39893a29a250ec4650a8a2b524eac005001e072a4d9c203012e081a4d6c4990e611e662ea8a388e0f1e6452745bd8e0e1d0438586b7089616fc30140dd8736116c26a80dd0b7a170c4cf4133826626ca4c0c04d08ce03aa4abc26d04e20602493c08101060d32234c469124d252e158892f97c60b6246fc31b11bd239e0cb82ab015e0af22ebc5d70ada179a406c4350b861452404c3290e791abe2858b18892328744af43e389222f2a1c1c3e30c2e1abc1c147ff88861104055837707ee0b02059c0b305751fee26085910be905860b381608f570a7416f82028eb30a4c4ea416182c202121d3cb1b089507c645b88a712960b5a096c2cf00460162071c1f10f56203c07182e505c61fe43ef833511761cf45f588b70d422bd2071c80f074e20342ea80e3008607c43d5812d0ff2183c19a8759116e15543fd85e70e720b6c35581d104ae09dc10447fb83e21eac40783a7101a175409687f9066a183c3ac88f30c0a15542d0856b0ff620242ba87c7052616d23fdc1f10f56)))) (q (q (ReplayFast.packedGroup 6 0xb42228889007a2214236885508d621fc0c186150f8606d404387dc807b00644448393007a06f401687c30c2a111201ec01907262224056852910aa153c0a187c28033222401e87c30136006444285ed015b15344aa40698d1a0ae200cc889007a1f0c2a0850903ae185400c87f7054a065c16c869111321be450585190156240a00cc09b007a1f0c00c88df0fba064c034409b911200f43e181d7003210ac3c2809b015a221428485410286185408c80d1035a0c6c5f188ff0dc620e424384bf095a12f443f82e11116307441286130462038c07c811d843a0bda08cc7c3110a060c3c188430fee072c152817305b21a4444c86f91416239c28c851701760e0a056c09b111200f43e18019035e1b8c0648615088a0e2c2f6409b807a1f0c3c283751112026c0a1861510aa15341c583b30772026402b409b8fba060c01e8885038e01a600c80d1007a1f0c44481430c2a215422184bf111615d4517827d0aa6289c412403d803201a44428119073e026c056818302c62fec235887f007a1f740438305179500f60d383090dc603e43bc80a9027a00f2043c8890a7e2f140ec81db0fee0a9422f886b0f06210c04380af0176186438982b90a7e0e6c3418689175222ac396856f09c5021e22f853f0736142415e86830d161a240e7864d11560394396808702b204720b1c0ad0306026c00c80ab01a203243fb86e3054a0af40be8683022222dc40440ad8136006403481191112221429f81df01a203243fb86e3054a2f140b981d103b6060410d8162813700640348119073e2224442853f101e0ab405681df0156034406487f70dc6026c5e28173104a07440ed82e5136607fc4c281638fba06740b141ff83fe290c02c8a7506d1077e0348119073e2224442853f17f6172c2e78c1e815b00640348119073e060c05686e301922fec2e7846b10fe080c0ef8bcb03660c443ee882502b614820efc2ad03bd080e3c2886d06520cac412828b062a0c440e640ad83060ab40b981a9034e1f7405681df8fee297415c40ad80d22214156888902320e7c195833b104a058c5fd846b0159058e3fb853f073614244358783108602ac15f86830d161a2422f81cf0c9a22ac073872d010e012c08ec56f0aee137208cc01910aa046405580d101921fdc37182a5023a060c0be82bd0d0622dc39e83290222203c195882517ea02b208ec019023201a444280d10fee0a9406486e310aa02ac2ac846d111214243c2811d096a2894220882506ee026c07181df0fba067415e86891156146c20c8b310ad6058a0efc21b06120bdc0c082f101ee077c1a5411d80320464034888501a21fdc15280c90dc602ac43f845d015a20940ad890901ca0cac322864701c622dc44c82d9057a07440ce818104361f7208cc85508da01a44428019088a110c47f83ed095a3074101826b0fee12fc445887f090e21542ac80ad104a04740ce87dd0526160c2da856704960464126426b85c60b3a101c069110a006442a846d088612fc44588ff10fe121c0c180ad104a04743fb8bcb03661f742ba84e8823b184c15281e310d611740ad82b90d061a2c45b81cf0c9a1bc439e889101ca03a427b833101762fb2056c2e50c49026e195877080d3153c00c888910d61e0c42180690156034406487f70dc60a940b981ab12aa21541cd845f05761dc461186830d1604ac45b81cf0c9a0b6422780e703b610a40258b5c80d30064480854f00321e14436887f015a173c23686250406209413b829f05260a344d4815b00b2285c07180f7056e06ac5d8820708720e44135806905f2026c08e42b78dc602a409e82f91492088c1e6857f01be16ca056c54f0032111422183ed0716121c25f84ad10aa222c60e845b0afe149c0c181bb0fee0a942e982e503ee0ae441285bb0d16056c309840b056d00663d2801910fe02b43fb8629854a02dc51484728c4b0a7410145238b1217c2239c45d16f1080e2aa85d308da080a1ebc1d714450d4e15280b7057508c62ed832b135502b63d2801910fe2224435878310860d4c11885cd05c20b8c2e782c5058620943e18445088605540eb845d0286121c1f6885512aa221428485410a46222c264861307ae11cc3128bfd01ca2d2c2b585750ae615b413480ad0fba1b0c2058303000213dc40782af0dd60cac3174523863a0c1c3ee891b101d08c61a987a5003221fc118888b063a0c4c18387dd104a203c0aa89fd0f862d9c290c9fd0f86172c2368a1704ee080a118c3530f4a006443f88890a461f7411882cf0a4215d444281bb0a8e1f0c30a85d28a431e9400c887f06a6148c3ee8231059e060c24c888909d222140dd87c30a42185623685ed82862152274c8890bda0ddc222845308da21541cd872d0dee13a40e785bf112517b6284851b0c2a1bec2ed873501c617b417d861310491856284851b0a671bf42f542318156032c371817308ba016e0a8849910d61e0c42180e50c8a191c32488b70cae2304352810900b608c441282fb101e0ab4458833b05ad08c63098533046217b2291c49911120c3c1818825101e184c0aa832b0a460b3c055845d105a27ca291c32b0bb606cc4d587c286a71e9400c887f0c2a222c1a987dd0a4623dc16581ad0dc5148e24c878506ea22242e682e105c6173c41287c30c2605540eb845d0286215429188850a12150431280e501d2) (q (ReplayFast.packedGroup 6 0x7fc3d2813d061e222c3ee8a3d00b615542d58c0b10fd081e22c82a5057a1a0c4f781cf10fe2f645fa885483ff116421081df13ee1e944428c1110aa2fd443f847303d71b3455740c7800a209407087c305ca00f400c887708b2108444481a50fee077c3d281eb13ee2214608885517ea21fc0638aae83d7209417282fb101e0ab42d58a5910a9077e1888bca81c300f400c88771112075c0d287f701c206f6002882505c2006443b80ab01720b3418887a481c3006443b8005104a00f444481d7034a1fdc0a188550aa61e141ba81e3090621fc17084590842031c50c8a691632222a063c6cb0daa22dc31682db08e6039419487a502822c02002c889018e050c42a8553018e22243c28375003221dc22c803d03ae050c42a88430f0621ac0de80bd03be07ac02486970d6e235434a86610c4e1a4437c81e3090621fc26b84d1000a221428485411382146428b853704f60dfc2ae8b14800b1e141ba80c703c622240a188550906006443b8459007a075c421878310d602f40ef81eb01c2010c05c87a5015606943fb886d119e1f744fe80e3060a0b4416681b1038a173c37183b90776246400280f90712106c2618971023d07ae34b864d0d2a189c0f180e903de056c29e823083bf0b6416d8b4706620ccc31c80450506055c07488e503d506f600c8877007a222406381d7034a1fdc22c886b0f06210c0de82d905b60cc419981df0c96189c02281ef03d614f42a0827d110a233c3ee4045809201120efc0e715be01160228504837b2224063814310aa006443b84590d221a5c453864d0d6e29a407289ed11aa121c0a0887f099e2bba0d2c2a5017e2e52063c03d003221dc22c8421111221ac3e180c70fee0a9405f82bd0d061a2c45b81cf0c9a0b645ec80e501ce2b840ed8089003a18c2063c03d003221dc22c842111120b8c06381bb110a142460888550ab206943d280b9029e03945088647156a21fa0d2cbcb063e0c14445880f055a0cac2ed819185ae061634c863e818f0b8c00c887708b2061201ec03d0322209201ec01910ee11640de87f7018e1f0c0c182e3059609ac055813d1116077c21089b7061e0c4440787dd007a1e920c8c01910ee11640de87f7018e1f0c0c182e3030b0b2c13580ab027a222c0ef84211112081c3d28a1b101e0ab419585db05ae1a4445386370a122344442413d863e0c4c18387a5104a203c0a782ad06562f9c07240c783be060c0ff88850a4e04f406387a5049a060c0ef81ff110a14a41bb888903ae06f43fb801910ee11642108207086a209436582e1136e22dc46e880e818f0934444814310aa07fc442818303be14a41c7837703ae06f43fb801910ee1164210886b0f06210c14f82d10596031c17086e3104a05cc59a8435030a011436586d5034a22dc31686631296185a0c2c18503222cd421a80490d961b5445b862d12960b6c30c8b42853f0c1440782ad0cfe10d2126c18303be07fc44285270ad622240a1885503c606f43fb801910ee1e141ba80ab01720b3c16887a505c20c7c18d8305104a222c3ee880f04fa176c47c8231890621fa0ffc1bd0fee060c00c887703261f740ff80ab01722c3c16841ff83261f7400c8877037a1fdc0c18459084207fc2e782cb12c60c6c187888b0f4a081c41241ff83261f74444801910ee050c42a81e303be06f43fb818308b210843c2837503fe0b844128231049a1e94103888b051b0c744a0424d819a0c6c16842318a2224fc0218057166a02645314207893a2e2a0ffc5d303bf222429e85550f86075c5e289e6837b006443b8889037a077c0a1819710aa153444241df90d61f0c0ef85590a9e28ec42a41bd803221dc05f82a5030611643c28375111221ac0de81df06ee14a4442837b10aa07fc5b28043077211bc564887e83ff21543e1801910ee1e141ba81d103fe080e021835083ff0ee42e7820683bf02fc152845908422cd44eb801b0d961b5445b81cf0c5a0b5c16c88d517b203940ed8131011218c20dec01910ee02fc15281831112075c0cb82d9110a1a4429488a7151904f62c5888a82331ae41d4409b86f617c42f9856b090e2e5c49640878ce607b201ec5db093a28142b5857513a5006608c87c301361fdc043803d110a006400b888910d61e0c421813d08a6172c2e7846d08d6215443f839b0a7e2f140e881db03b2081c0218163037a191407386bf015e22ba0dec8b7039e1cf4228844f026206f20b1c40d02b20ea454a80e8827b04643e1803d110a026c3fb8019002e1e141ba8889027a02ac067802f00461e940b188b7039e1cf40ef88550ab20ee20efc86b0f06210c1cd853f08be2f140ed81d908a2113c0988427085218643738639083e10340258473152a0ea20b1c7f7054a1a0c15d413d803204643e1809b0fee021c01e8885002e22244358783108611141bb838d004e21541cd853f08be2f140e881db03b204f42e682e5040a20940b186f70dfe22dc0e786b50e7a113c4cc8333037b10a44574163911200f4442853f02321f0c04d87f70a1214640ce82930fb904f6444803d110a14fc5e281d102321f0c0438555040d0466444809b0fee18540eb803d110a0a9400c814305b22154348838d113211140558a0a8137021c00c888901a60b3c13585cf0f8611141c685ec810f00644448031005a111404381b90c2a1f0a043c0190062) (ReplayFast.packedGroup 6 0x2afa089c3130be60bdc08987cc844b2d143e841df8fa2064c2b58403081216e413b8a2f10c901e608283cf0b26148411288650a82075c0ef832b03c6154c03c423d832e07ba0efc5110ad6216412088490aa6077c11e846f0fd6120c42e42418a120e6c4ae81fe847b100c204855303be173c2dc8241059501e62028079080611b41d98949071a015a11bc95903fd08961e785210ad6090c436882b0ed2100c20485d5044a21742dc853d0aa621944248509046e1fac181830f10062064197860f13421cbc39c873511e61aac37d8bf714ce18140ff85150b4621641bc846b14e60e240a0828306b908de55f8701046b1a3446542258c1a2684397873511e61bec4328abf0fd60c0c1878803037a2062082c7b7020a0a4c47a421b85fa0d8a082c7b70fa2041443483d1078e167c2a58a5b04ee08dc40c856b000a07e630785d8820b21940bf856b079e0f4452a81051006086c15685f310da15542ef8a5b03f208943f541f98aaa162c202840316ce0b8c22982cb059a07e40dc80ab087621645f5871d076e0dec424421b9006086c40c88650ad608943f583c7079e0f4418f87070aaa296c13b8227829e285a10dc4030812089a082c56b0102041411287eb05ee086c4d882df02260b3210dc21b05e1089e2aa8920844b14240ce82250a2e1c043468a0c844b067420184090a7a248440c800504470a94506833514b90416284856b080a0f3c1e88403078e0c1c18687eb0e0e0674506868b0d121934369867b1156146c28b872d06ee14f44248a5b076611b413b8859020a08d210dc08301020d2a0bfc3cf01060f44106817f0b2629ac52a8225044605f42b5821b0f6e064c1138865047a0a8c380867314b609dc4e042a38f6e020c03c8abf0fd60b2c52d82e10545089e3db856b0a7a21942a98849047a19e41138b99103119e628486f70e06075c501423d86020c1c40c87eb157e2494461421b8aaa15ac52d827704361fac0ce8a0d0cf208ca10dc3070f0505fe1e883c710d205fc432821b0b3e1f441e88083044608f42a3856b0d3d230e13e818f04651a7e40c88e514b609dc43685d984ae230c4d0423d8ad6101443682370f6e08f430683f990ba08c4195c143109108f611b87b710da268439c868d047a297c3f5423d85f60b845be42378a960a7452d421b846e296c434858f10c208f411d817f043621942b5832b103215543db88e50d3e216429e882b0ed20fe42a9884903fe1764380469f8f6e239c39c868d11961fac16880cb01a61a7a473c9a100090cae2b5823b0b1e08f42aa853d10c214243db81d70aa6212411386f70e06280a113cabf120505fe434820d01060f444018227044a05f40bf8237047a0cac40c88650b1e239c481c9fb0fd5239e430856b054e237c3db82e517990cae2c788611006176c2b5886506561fac2018409115a239c3db48ad832e2afc45689a286571e0c3db832b055a272c175869d0d2123d6201840911cf15542dc48e58c1e21b246fc19713262afa46ecb7111a9234625c85f285370bfc14d894f051522be0d588f491270d64461895e8f070b8c4a24247926622a20d3c7830612086c12381a70b2a0942448c1431029204e0a1884e8f070c24006821b048e0bdc07b87831025222e48889c08f071e0c2c180129087183c4d047298d12227c4558735138519461fa84c2876b1a1407241a7835a069a123c309048e1942144c03d0769069e10d830905e20bdc09d8247001a1e0c14481a68ad317544bf41a7834e1ca2123c21b001a1e0c184806500c2004c4a782f702760d2c4ab8275048e15a20d3c21b001a0c240d3879305ee255c09d80848e53093c2ca872890531eec3d987c10f7e13541cd860d176515be152856f1395204e144824e901f0e340678444901302dc0a7896e87e717c41f985f2899b0f3426647b1879a2412060c0c10ec51e9634282c08f070c2407d8982886702fc2194347868e0bd21f5c5b907d616d23b6c46d11191d6e1538bfe8eb316042fb474780c6094a131c60704c6180a399c159009203a210fc347043e0bc2391c2e5053a0daa37ec43f0a491b9e07d82f28d7312bc2f946818b0217c233fc3351109198e57a8bb70d4116362ea85d7134217a42b9848b120d065644c88c105820ae45de8c14830f06540c3861c8aff16342bf8af68c4b27e45b94617835a06fc38f46158a8a204a2f0c0e90d1e0b6a2ecc1d7009a1ccc2b345398a8214e22b7c6990e0114e628481d714162b1429c456783ae2f42290c5950b062bda282c0fb024513a624a80c30842115452043e195c60f82271c58d1741058e025816289af124c30685d50bd21cbc22a81cf09aa266a1c2cae307090f861ff83e089a313545cf448388ba1d6a240c2a51681041605c8104808b00d4022416388ce058a20fc36d1825103622f8c0087db183c5bb4393806e2f9200ec0c500390e261ff8a7687071784240437f88be30421bac5df153d0cee3cb8b168667078c01443318e9a1ec217cc99d135d0ade22b8bd8853f16543ac424d88c62ee2118c5530905081e2ec8b2083ff14fc49641df952625220dec611142904f603a872281c32c2c59440c78b262bb202dc7d1105100f6020837480332b342c5848713ba1492002c01910ee001405f81bd0fed0016002882501c21f0c172803d003221dc22c8889018e076410387f703be))) (q (q (ReplayFast.packedGroup 6 0x134c19a8611009e1e2c24a80b902b6118c1ad86a30d4a1aa432b88a70c921bc4084801f086d013e186815b0c2203041ad401f803e013a120c0910fde134c23184e70f1602e412044e78c220c344ee80e3065e1d4c060c6a111e60302269c0910fde134c3c580b908c60902269c0910ff50906308824081230244046c81d1592206a027c463086e13dc075808d07b60e84207804f0c661b220d1c4c1095e2a72048ca1f144e21bc43a83350345017e2ea815b0c222efc1608635158202ec588828300921a8435186a711f223cc46087171792125c359855d00be180c2738090834717543088857105e1dbc57a86630d421a8c26988f31132230430288430e2e15741f286c30d7a2efc0d1818b0336296400041a394921af42bd818d0342068c52cc763015e2daa524c197031e15ea513ca1f144e21f419a80bf115217543078683113e23cc35287350c0a0d6c1ac88430e2e09640ab814707ca15742468b12947f183c3ce8ab7118b12744624a3b8e6a1c5a50fca2910de056c3088a1f01c60cbc3a5c3c70d4223cc3a54a1f90de27b43cd80b7066a287a517c27d031e25b41ab40f58846109407a4a29866a22ea4d5c9ab0f39289e19a80bf143f0a945b54a1b8d4223cc4ca43e18b7e17741f0428591ae15d41424a1587161112445c88b1395280e2ba83ec8a5b1a0c397852c9403295c1ca49fd91ae23244af49f78a7e026a4b9c7fb0f1505d60ba81dc818b03141c0897313ed052e26c814a93ef03145a9473b93461cec0de460988020ffc30442398d22046e37c851880cb046c08f806504721d7c26143a78d6e19841d3499d933a0b3a37ec6fd15990e9e22d854307360e9a07fc2f101fe0bda474c61111d10f7e0aa8611093223121e2c3df078904ee1c6873c81ff04ec07f49f18a1206124f7c1d509c123be2ef82dd11de181a4f6c30d0be60fcc2f884af0b021caa4f3c9dd12821f124eec31f06421f123fdc7fb0be617c42578581154d275e2c08a6a93a703e408e8010938b075c53d49c383ae0b72123c24706b526be0d881c50de915f604684f6878b0f142be4135895604d24d6c1d7182d10c60818430918b231438b402b80560e5a4d5c8030fa926a62f983f30be212bc2c08ad88b33166446f49a7838a06c436f499d97f600c422249998156278a4c9c99b132515461c585510771264e228839b109526162ab8984929f0a9c4a7498b9106217c3bb883702a61e7a203cc1708b60e6c203498986161f124c2c41b07751ff625587fc82a718443cc873901671aac34680b2828b063c4b68752818306f43ef40b3828a030415580b2828b27640a2835b02a60d824c1c5090a822cda4bfc38b0a920eca4b8c307059517d619085f492df15045b149638a922622125c321049512262698488920b24141e347478aaa1d1c104495d835206e400a4959835206e438d4721835206e439049578a120dec5cb8518929f2e144d1494b861a17c42f983f30b0212bc43249499132229c53c494784fa0d6435086a311e622644ca88d8807300e4228492d837e0052493c1551359249613e836082a70a0c5604145828a054c31040c1830e0302490c58f10f11e3601c89b48183030415c44f3837a1e32131c263120d052e0a584f29237098c33b8602920b24cc4d148e9891e23a40de49038baa26b247ac27d1585239e0c789a312661b92472c0090022004c37448df861617c2469c4a5138d230e05580b711fe1e8a436c49509e121a60a8878e826b12ec432412381f62192049c11f024604d4049817090cb004400480130029166e008801300121bd21c8c3910b3614aa430c0130d5921762c08af290b307fc4a683b6909321bc25c879a9057214c40cc9410f9d200e1908940876f11941db47fd89762a723f5c4b30add1f4622f88508f6f1edc3d9853f0f7d1ede2a2854110a10a6e5308a710f4d01e603c829a834f01e40d3476980f2251a099c07902650a2e03c828a82c301e40b0474780f226a2004c0790011004603c80108d3f01e4500428780f20a1a009c07900251a1e03c89a68cf701e4469467980f2253a042c079010916ce2b984a08b630c3447e457f888200bc221456f8882110c4b28b4c8a2f17c42c987a689071a3454c440988c61194426409f8132027c10444058d0e0ae2201c9f10a310fe60f480e887a325043e943cf897e12ac25d8706878f0cbc1ad43b786f6275a1c6c4d517390d7618085f08657124c51f42a38736112a121c0cd00c6048a060c0c10581090621084d5138908963fe86a1116e073c5d2407980f2100c20482250aaa16ca112c409080601e42d988650aa621240a187b683f30cd433141ed804e015a0efc18f0581070618382cc82ff070451a411383ae0b6a082c1b50e8d020e26a8be88103076430c4079820a078c2b58405079e0f44201840900f2218452a858f0afe151c3e8886503ae21b42ea80810fd6063c15285b9057209dc344889f0c4e1cd40f685e70a861834424823110b902062a3886503c61014040881905c2174c041885909ae0fe2041c46d0655020613e81f880f304140bf856b07a20f1c28880790b3e077c2d888650106020440182ad0226237c3f541138fa2089413e881906260b841b140818aa62124432853d0fa202041208225022609f440c42418fd619e455f408390ca020c04083290696249c08987eb0ade) (ReplayFast.packedGroup 6 0x15cc2b680b1017a1af4357861d03a60abc0c481ef0ce618fa1afc03d04610d2e0a38afe82130cd42ea85e707da17643978735028e055c13d88b711e61bec32086390212181438c8381033213842b0851a85d323241604265866a175415189d906b62c440a382e904ca1cbc4d085e90936241c2ae86050ace1d12174c48d0bd2099439742a38d42099645b811284a7170c29b425182ae012c518419f829e231202ec5b90b7616042d6402180ba067c02380211579090e28a880d0b8a170c21882ec84830ab438e422d8a96162c10b89651401085e2a58b7a83e3126c1c441a98aae24aa0bfc573071105c62108457054504ce04282750b71047e0dd89a6818314242a08ab880cb01940d981a903721b02032c7a7037e06b436f401f88560d3c04884890fde01943dd8133066a030443e801f060e060c40385df10f60ab45b0887905ae10844f840c189120d3c21580910fde04cc19a8a3f060a201c08f8489069e10ac04887ef02660cd451f8305100e0ab430780c10faa0d644bb85d50d3a23044cb822d0bcd030618180c1065e201a099c48900ca1eec1a7842b01221fbc099887d003e060c0b84179956e0d6a0b8c2e3059504ce19a848900ca1eec1a7842b01221fbc1b68a3e80cb12241a7842b01221fbc19a806501821f5413e813310fa0c1c18f80e3044e1e72099c34f0856024424487ef066a019406087d504fa183c51f8359060a1a8407188b7138621ea060c31d063628fc43e406589120194060819310f204cc3078170826704cc0604171923221f2099c27d066a12241ac86a1116e044c43d40c189121f54060894110f9030624487d5069e10ac04887ef00ca060c19a87750c1e175451f8101164e03045848015146a018c07180a90e2e179c243856b04860494128825304ca04ca060c489066a28fc2ea860f0faa01940c181a70182038a032c34f0856122419a801f10fa183c03280e302e2047c3a9417189120d3c215801f10fa01940718335147e04042ea860f01221fbc3ea8171161202a438b85e70936123408f860f10661dcc42d832d13b22c44483856d13ea21e20b8c4890faa0d3c215801f10fa019407185d50c1e02443f781ad018302a438b85e709361234060811f950a1a82060c60f10661dcc42d832d13b22c44483856d119a21e2054ca850e5d01961a78489066a10ac00f887d0baa183c419885b00ca1d4c35086a3116e23cc46086050e2e1acc24d848d0cb61c4c08989ef05b501961a7842b012212243f78335003e21f451f81010c1e1f540d38b0905a206fc00a80f900ca05040b88093090e030408f409381f2024c054417188562b5208fc40f01ca0fe40f88644818310ac244834f003e0cd443e8a3f0faa02443f78101034e2c2416881bf002a03e4032814115aa0d3c24480bd066a10ac00f887d147e1f540d380910fde040458482d1037e0054050817f10f2175430788330ee61364060835f0d421a8c35288b711e623044fc8a670c0a179412089c10ada15cc27086770e2a1c4c23d861d168e143431d40c18faa069c00a80f901420ba443e834f04ee09ec14183f9118217942b68179024e0d2c03b826d02e2030408f41798ee6216c31c81790cea085a26cc34f09120cd4215801f10fa28fc0d380910fde040458482d1037e1de400a43f98d22191c1fc82da82f320cc3b9885b0c720e4c3c08109168e14340bc869489130cd424444d38de2128a12cc1b3140d095612a825917b500d62ea85b90b7616842b580350c09122630884d501fa2354158c8ed132903063af8650806b25d42f2401f803e00d406083350172053c24482e309a6136443d8555147a114c4b5887908421424072890b0c8a191c324864d0bf2137c45b88a70d4a172416d843506ae0ac415781db07020a043c044d9829e0b8c1ad86a50c9228f422980e489a70b8c5d787d489131eec05c814f051a1f5413e83570d4a192456a80e4818300d400f879d063e0cd4060836d8f060b8c5228950818300d43dd801f0f3a0c7c4d5827d129624644038879055a222c43d4037936a2ac40734035803e00d418380e30182125405c832f006d030618f830701c60cbc0ad861106b61a8447984f2806f056c2318611018100d600f8037066a056c2318611006a02e424a80c1891e0db40604035806a038c0a5c15b0c221d2a01ac03501562aca060c6a90de2056c23186110296030201ac15b08c618440e082e3006a0e8413e840f905a0d7a01ac1c105c60e84516815b0c22118c13e835f0d4a19243998034874326a43c3403588c6103c0ad8035017a184413e835f0d421a8c45b88f3114e182412083a10c7100de19a8036885b192460d43db885a146a01bc01f145a00da1b6c6a50d521924378857d01d5052e30884d90296245437688a7141d00de1b680371565030623184f709121a8435186a511e6229c32480c0806f056c23180ab059a0b8c207803507b60a0c28b4035806a00dc2f0440f82b6184426c814b122a1bac2e0862e87b702ac16682e302b6118c308840f0dd623cc30483db0a2d103e0ad84630c2223c21edc0bd04f618e41ad86a10d4622dc45383a1960e04221b6c15b0c220d7c35486f108c623c2060c4630c3e1824075843707b60db4060424183aa0b6a084cb4705ad03061d0840f0d8e1b1432d862b0bba1692027c27d0c29007e04887ef0482)) (q (ReplayFast.packedGroup 6 0xe0e306879886b30b8c2d5405580aa261217cc30913a5085e307895e83ef18342b4413597ea08c204dc4b30269023e2c9852080570fc40154035860e2622014c1f70b75007e514801f0052026c13d87f3145200a404d854f0a22007c215803d04f600d45788b61042e295c0f8839508de284c0fd81a8806b00a400f809b04f60cd401e854f0fea183c04787e708de284c20c81a903f607f429380350ad6121c1f681411661023e00f8029013609ec3fa87550fc6023a13dc2e3033e21020a3c54f05c606ec17c89b2813700a400f842b028e026c440867f007a090442782b70dc21a6439e85a90fe2038c18383f884b3115c45488e313c5026e514809a8483155413d409b803e051c014809b04b20e0c3f1875508ca0cd421083590f16099407185df055a16a41208b5f0d22143426d84df0d3a229c17689e3014602f430d435988ca0d621c1cb6708a6055c3d08359829e02e45c489e284b31fcc171819f10a1026e00f8147005210ac2aa803d013609643f3827b88de10640d483b312ca292a12cc45916ce11bc0ab8795029e02e407286450c8e22dc45385a914d2038c24382608137007c232809b056e1b8436c8699114e16a44f180e301720d6204dc53f08ca1424210809b060e038c19a85df04830ab40c8419f8ab228420a3c147033e1fc433f88ba83ab0a9c071419f803e00a40a388370eee220c1718a131102023c4274147828e221c00f8029033e10842728509066a0a941208190833f11643fa82e31426221c42982b706fe1b640c188a713320b3a0a3ca29033e1fcc2ea860f0052007c0f182e31426218c3bd87d10842263c3d0814704b21f620a3c57503aa051c1f6419f833e00a42aa827b070628f20cfc5090baa183c0148555003e0b8c5098335033e0eac3ca842103220ab407183050f06291441c86ac875714fc1bf8bc50306074409643838eaa1f8c00f842b007a023c3f38419076606a40fe805307dd09ee3aa87e3003e11bc04787e684830a9419a8b5f054a02fc22c82d716b61a4445383e081eb25340ff40b1854a2a62014c01f085602c4014835f1735035e34c82d6805300a400f80b10f7a035c3d480bf01ea1a2c369835f0f66079623289e281eb197c36b80e301ea0a6a06bc0290f7a007c058842b06be035c3d980e308ca0dec2ef81570f0e02e412087be82af0c7c46840f58616237c20785890be6129c56c4029803e0d7c058842b173600a405881e50756038c13d879501ea1f3c190881881eb213c0cb86d70d06099c2ef832f054e0bac1768765108e02fc517820f028e055c31e865301ea253c284885084f702c40f28029109e065c36b868304ce0eac07185df065e0a9c17582ed0d1222ac3b28847017e178c0a780ef070624d413d82830c821c440cb88510f6e142445685190abe2bea1d5c029003e02c42f182650f2a053c1c1882b06161f3a1c1c02903ca213c0cb86d70d06073c05f8a2f11ea09562ff88d48053007c05881e5017e10ac2328a1d009a2e6c1c180e3054e28ac0a7879f097220c400f80b103ca02fc0268465143a10ac5cd838301c60a9c51581410bc6053c3cf84b90052177c197865f0d06099c17582ed02ae051c42f877705361f5c12a820f0422084c2a1834b0c7a143c32980f503210e0e13283f90f3e0c2c14d8bc283cb02c42158b9b03c90d5e2cb805a83cb007c05881e50fce10ac06b80e306ae0e0c46887948707206406b824301c50e06008800910c10d5e18f831d0f2a1f3c121c27d044d079600f80b103ca1fc400f838101c60cbc2ef87e90eaa1f8c2f1835713ce1f143c5824312810d5e19785df06f615140268465003e139413e81930c2a19a4335867113f2229c37c86b50d4a278428e83ab06ae10bc5e9857702ae1b1c208424386f615140268465069e040405c89db06461914323864b0452099c45386f90c8610d41c182430756171c1e2855f05d50e061bd854508ca09943c580b913b6191c45386f9086e25a440641e58856035c071832f03ca10c41fc41e586f6079423d88d1079a0e043c443cd8a8a0f3223dc545063e13d41e6c3cd0f4110c618f831d0f3e1f5c0a789db04fa274206bc30704ca25042f985f107e6129c2c080110012004c0e480d705a10e0620785f3070217c2207c4b70b39079619a814f0172276c32286470c9222dc45386f90d4a0b744f081e506ad0fe62f885f307e6160425388e4879b142413e8193080627021c0c589094e1c1a1acc78b04cb12e44bd4255809a1b5c569868906aa2b3a058c01f01621f041af825190a6081e0a18886816328a405841f1879a138a0f7c6ab02110776307872f0e7223cc3558a671622276426f86208163007c058835f0f5e1d343d9808f0f7d075619a85d50c1e224c4af825505021cbc31088b70cca0b5c16d82af03b9023e19a85d50c1e0adc37086d911d61aac460874106b20d6c4d0871714ce18145fb808f0aba07c2058c01f06be02c2084c35b021205042548b3082131064237855306b20d6c13b8141138e2cc2058c0b103de151c3078459066a04243bd883b10a2233c3ec827d0ea6176412886a10af215c445b81cf05b6223c0ea83888213183c0a1810883df1fcc0a187e6816302c40c4c813110102c63db860f01622144084c847104e1d9413240b188b210842ea860f009a0dec10381430ef6218c41d8109166a) (ReplayFast.packedGroup 6 0x65c027c0b713fd00d626c8339055610ac1e28ab7006a013c167878709aa02dc2478a1b16d5013e21583c5009e17c42f989410b0229c42b083ce809f0134185835b14e21a942b089f90f3e013c1864035806a0fcc2f885f30b0212ac5534035825a00d219cc4d908560c1c5b7848d078a0fcc2f885f3156e1604255809b0022002456c801314d61844356804d04fa10b219bc58b159a174c21c8524859f1eec155c46b0fd504b63d487f10a8a013409642a993421c5c35983e50941051630787531536251c0a286a305520aac26d80bb1182000442185790ae21b0a140c32f0baa183c34888b70d261a7446086a10e820bb42eb89a10e2e2b5c533847d0b65095e0ce8490828f0cdc19c860f042e067439c82810d561a341b08bbf069504b60c984dc805700ac09682cf04ae214c43e84670c220cd409d87f5071a051c0e882da859f04b40158257110e007c43a846b10a6117c19a839b07ce1a0c48e87f5054a230c15d4257825a09443e0412d805604b412b84f30a5a038c24684d30a360cbc3078833055a15a416b87ef116e06ec17186a115ae1e7406882ce8a5b1234296851b8baa183c19a84d50a3629b2296c48d09a6183c41983350ad21fbc0a3852d03a222e22b4c3350ad114b60dd82e305960c140bc44f384ae13ca097c60f05de0a9c2ea86a1106a04ba279c48d066a20a427b8434891b117c22e884c886b21340a1887a87e313dc3dd4257825a095c2358335054a18bc21a43ed8f221e5c1f842ef829e02dc563412f854e0cbc2ea860f0d421a8c13388f3113223041768a67118e210c4ad812f08fa02bc1774257825a00ac12b827b0fce1fcc23583350eae183c22f839b07ce1a84397835b029e1e2c05488af0ad6268212bc12d005611ac1a7825705ce247a12bc46b0c1e151c4678bd704ae1ecc3df8787066a117c1cd814f06b61a841f3c8b7039e14b212bc2570fb20a8e0a187ce84af183c13e825710a21f443d0804d029e28c212bc33504fa0a8c12b412d869e04b4048802b07ce007c42087ec87cf04b400f884b10de1ee42ea83ec825b00ac272860f025a007c42b882f09e50dbe30786ab0d1a2c445608187977e061c05788e0825b136413d847a81af007c3dc402b8056035c096836f10a50dc619a848d15e904b606b802b110604b41b887c1044606743ed833507ce12d42bb87a2848f053c05b82468afb0cd42bbc0b70ee10dc606b825086df21f42338611066a04ea140c21705021ce4310868d177d035e01580d706de07e4426436f8baa183c22f84d3066a0dbc2bb40d78baa183c19a836f0afa2b743a282a501ad0dbe1b78371054a06422bec4e50ad10f9e2358555052611042bf839707ce15ee2ca85ba89a717543078add10b61d0c0ad84d28aef13dc1f845698c1e0fc22b3c0c9019e005201cc61f156200e2141c1970c1e2eec02f856d0e5102ce307880901660a0c39c83e3177515860a780b712da0d6a268c6170fb500ae01587f5025a15843e082e3066a14dc268887c8ac300ac128442d885a03a226ec27d116500ae01587f1025a06243de84dd0abf21e42aec4d50cfe198a29bc46b147914b65ee82d68a370e344768ba486fb15fc5f141e986fa0e3411281e905b50fb6026837c815312d447f84410afe03241b9402b805604b41f6851b0a42143c3e880a88a431eec0fcc4d503f1146e3df87f309bb11ac5b343ed87da13743d987e7109a146622e80a889bb117c26e80a90a1f1fbc27ac33509a102a627a850f156e056c1b68305161a038c05482168a1f0cd427b850e8a2f0c14336450f8f3a280c586836c89eb0b8c307814f0aaa0f8419a8a03139e1f54021896689cf0cd41ef44dd8f76056c26e43ed88d60fb43d98b670fcd0fb623583ed0282053c273878b096a27945a744e788d62d9c2358bd70f0d0fb6284853f0a1e183c26e8a3d05c61d543f183ec89bb142429f850f0c1e1d343d783ed88be0e6c19a83ed178a273c1ad85730ada07640ed804700961a84224c1cf09b900ae28b88510a2e04b4026802b08be139c43d402b89ea0134235860f0fa21fcc3d080d1096a0cd422483cd139e00ac3ec81410636049227ac04d09e90f862ea83e089eb20ec3e8877b10c613d21f0c4d507c1145e2ea860f0286209c3b2833502261a4445b869311821a843a085e70bae05fe58889d902fe299a287c40107fe103227ac14f0baa183c4e78a3101d20a0c32388c109ea179a27bc4d50cc513d62eb83e30ae62eea096c12d003e21d4307801f105e215c1a7809109ca13ce19a83f089cf0cd40ad860f139d0df619a837c89c7050c42544e18aea2c7a096c4d9003e15543f6884b10ea21c430788730a1214fc5e281d1025a060c0d984910fa504b6171812c892315d424844d9803e212c25ec7b9028621ca018c03106e512a62c988a2891312cc244448d92662832244c19f0add11ee00f87ec88eb12cc5664435854a1754307852c85f314243ff41858a1206144e54093812612f425682f8879b09f41e642ef87ca195206dc0f905de036c0168792886322dc4798b4905ad0cce0a08332861b0c341858788885f18342c641958c2606521bec61106f9008605a80208823183448143f98a7e255a1f8c8bb08e90df622e8bde80430df401043ef867a23ba1f0c613124d0f363078892878b16c44f643ab865e23a21cac5411389))))) (q (q (q (ReplayFast.packedGroup 6 0x183c3dd87731066216c43c8197016605142b087d50f3a0c2407182a708fa04bc2028683113e2c444ec832d04ce1cd417688430bae11e42b98b128167065c42d88330ee6183c197814706de038c3ea87390612210c2eb80b30f39031e01480c7022b13d443e40c78052175408a87f10f521fbc27080c6822b0454014842b03dd031e247845d01c60f8406341ef8a4207bc2ae820d091e038a106c3050606175427084e70f1107be419885b10f20cd41e687d5060605b607182ad050216a208ac029069e0244014847b0212175400f887110de1ee427083350fa60f7c18d879a8213007c43a408f8716174c01e8c24805300ac04781090a9a2cbc20c835f0b1600a45b04109805611bc04781dd007a042425988fb02da0454598416d80560d3c0a7c41900aa05b2084c03d0481023e015846f0486089c015824303ba15640a7846f0212220c1118335033a1f6c20c82930b761dc404780ab14410426015814f056a0d3c30785d50212038c1928335041a2b740f78744841b183c106802a8213053c2ea860f00560cd410b8add0e8a091c35581090f2d085e19a814f0c1e00ac15a84e5069e0ac41558229042e0c9c0f78738856320dc2b442ab8c1e0aac18482470c1e0fb2155c7cb0ad107761af802a830f061c0ee42658e2e121c3b64243829e007c2728857105e15a443a420d825e0422059c5730165053e015846f069e053c10684b308320d7c01e846900aa05b408a88fa841b055c1064227883200f44bf420d8fea183c015846f0832154c509835f007a0eec0fe85bb0b720cd42b585a1134210c43974179837602b20abc0eb0055053e015814b88f603ae50982e306bd031e063878b06121f12063c30506061e2201ac38d05ae0ac45d2402b806a031c19a802b01d60834246815701c6143c0a58acd029e12fc3ce4157891a10ac56683c5090e143c0bc8ab7091a055c1ad86a10d521bc4478887b07360f9a106c0eb018e11d401540eb806a031c19a802b01d6123411380e3048618443f782a704ca0832121c48d04860a9c106814b04cb21e440182d70faa1a440ce824b91322832121caa30fdd089e246842b078a143c106c20d02f318440bc420d827605e60a7879c82af12343f3813b109903ae06382ab005500d601a8841005600d406380eb091a0b8c19a8b6702ae038c24881790c2221e443d82ad0a1214fc1cd82d70d2a1a5c33086b70a6a17ec2284179954621ec1cd83e70d4205e418f836c82af0c1c48781c081d70b8c13d846b0911031e0638035066a00ac11680ea829f053c08cc0b7121103ae1a7801f02321fb4438857d0f36099407182a705ae1a4444c869d1346265c0c1819d041a1f4c14985930495031e01a8841018e00d42388b66818f00d4171833500560d2c00f887110e6117c284853f0736031c07182ad05ae0f9c34a86970d42198435b81570a6a264c3cd85fb13e5031e1838971038217cc1f985f10e42129c05380110aca0bda01ac335005600d406380e30bbe03ac3d9845f003e1ee423a87bb02b6184426a8915090e2b32075c0eb029610d20dec79d04861f52075c4751735031e07587b308be031c3d481bd0f76184409d41bd803e11d43dc40eb818e2e6c215847501d61f9c4268611078a16643ca81bd0f9d03ae23a848d0856013456683c50b32121c55b80eb0c221fbc3ce82270fa903ae55b835b0d4a1aa432486f101d60b3c05b88f10f390b3e47887ee844f02dc0c789fe837b063c2b040c7860e246201ac335005600d40718227003e031c3d987e7109e212c0cb873b109a11ac2598851025b1edc17c40c7803e031c3dc812d02961eea096c4e5059d031e113804d018e123409686110fde21e40cb8323178609f44d5412d825a056c55b87ef1006239c3ea412d825a0f1c35086a311e6226423e81bd10f104b63f783ab025a0ce208cc0910fd9031e0268227003e00d406382ef08d612cc22f830d0282053c1aa89e50a0e102c08c832306661e7c067839708810c8e0cb85450cde11f208cc7f10fe60ce42a2839b02321852186c01f05de11ac22f804d06460a9c1868333015628aa199c46b137a2e9c4b288a30b022392186c4b3009a065c2a2830d0ffe142425487d8864712cc1a787f10be60c344ee84a906450bbe02687ed10e2065c2a2847d08be1a2c344864d0c4e07cc1aa80e8818f13940268227003e177c01a82ef08d612cc22f83330282053c28084cf0c0e1d14355868d0dca0ce41b0847d0fae031c2fa447d832e268a1b0c74f13450ce64f3878a8667177c1b0835a85df178c3f6887105de065c42483331209089e19c847d0f66089c248c84d091f184455142278966089c544890c844f055c113879488fb0ce423e848d091e1eec26a81bd0e861adc5f487be891f01342488ab7091e184443c830d051a1f52248c31f11f9123e026848d156e273a23ec33909ca12cc0ab8a89059e10b40a78143142e09f43ec442d82861e821b0c4b308d61a8435288f30c92181c07584cf015613fc4de8ba7082a0e5c451858100110ce61a5833906c218441e7c01f10dd0d8600f8aa310dd0d2e00f884a8673007c3dc8871009a0a343e9830d029e055c3cd430d84fa189430a403589b210ac19c82ab078a00d43d987e7109e21343ca81970c22158201ac4d906720aac21583c5156e123401a86110f761fbc43c879d009a) (q (ReplayFast.packedGroup 6 0x153c08ec58b0df9022e06587e1023a207c01680ab0306205c40881a90f5a071c0e589d5000a06ac411812d0f1e0b043418689113e1c0c313873503f60f8c38b85d7093e196c3ae881710422e1c2a089c103ae2ba4045823c83f720845c385fd072904b641187ad01561d7440b8811034e1fe45298683113e099c4798735025a183438b85d70e4a0f940fd412d903a12d4235835f025a20820fdc5d5054e07ec1a0848b0d8619040248159146d07ee19f82eb04ba18120d5c8fd01a906a606587e1023a207c0558183104a06ac40e846b007a28f441081fb141206a43418815116e073c22f839b0a7e1cf42288601175106ae08e882501961f8401681830222003c06481cd0f1e017c4a088228223209406587e1005a060c38d80d502fa02ac5048683116e1cf42d4832902221fe208ec0cb0fc200b40558183023a06ac38d80a705821a0c45b80050e7a16a419482f30ff1047648c882301961f8405581830582227c39a811d102a06c63d681b1048220720d8c0ab01961f840c182c10d161934016875d102e204423389810c9e1f940a4878f01921c6c0d787c9104a227c39a868311e6175430689a10e2e1acc1f2848b09d6098a08ec91910460d7c3b6881d090e2094083c60d0e2d03b6053811c819700b40c182c90196089438d81b1035a05f407687c881ff054408340ed903e032c38d81730f5a03443c780ab0eba205c4088241103a054407f80ed0ff217cc41181078932083a076c81d0f5a03b42f9882281db1e3c0a8857509320bdc07681070cb21bec060882081ff1c6c0b980ab04661fe43af80fe8467121c3c7881d02a21eb43ae88171022090c10787fd1045083e2ba85db0bd61ce432e867d14fe22c410782790465090e34087b084831eb41af822791222082112c0cb12b1088e3598bc8812703240494217903e1f240c987ac841b175c35987d683e711b422241b5832e07ca082c4ab15b1018e0da8063020a0a7c10685830011024e1848092841b12b428241f98a1214fc5bf40398ec60aec057803883eb15d42ed82ad0a7e142416b86910d3a1be4460863705d60bb428a85eb014a11dc1098211083d07be18282e310720b2c336872083d3142420641dd876a22a20e2c27103c106f65f98472833f02e451c41958ad628120c3c879109a28743dd41818b0229520bfc8bb0fe505de4e58b51155905b625b8a4c82bb105c14c857a82af11643c68ab1159504c6098815682b704ac072414597a62d1c0a2863682af04ac4854153817e02c422c83b4810f15044c18193010e1c020a5c3fd1759051e06681c505a105160bb82d8822b00a40024109856608444cb40d7897220c2063cb910a4d02a60cd82c0807318743b1818b057100d622e88f08057117401a4029807200a4063802b16de02a430883350212143a054c029018e00ac02ac681013617ca01cc029018e00ac5b78055007100ae063802b0152035c308833503f21fd4084c45d0275035e43e81530fdd02a601c802900ab0b8c47b82cb09ea2572015c02b018e11b401e80390ab201542a880ad03f6174a02ac0c7005611b401e80390ab200a420c8a13035201541d9803b00a607d40fe81fb070e16ec2dc85630b5a167c13781810152019a063c335018e035c1e78ad50c2200d626a803481af00ac01c8029033e0b8c23d8b5911a21a4408a889906a5031e08480c7003e20bc42b802b09ca15a40a5408f88da1534047403981ae00e401485f10be6160427a809a81af00e406b81dd00520f3c308801f09aa0cd4112827d07a1045600f879a807300e40ee8114812311b42a6803d011f0e2c1dc83b30132015c0128954807300e40ee815c807300ac01c846d02ae00f40478090822b21f43e088870c2211740eb8335071a0b6a048c1150a42157c307833509ea1dcc419887b02261a4445b869311821a843a085d702fe2682047c54d07160ee41d98099142a034c02b40398212183c2ea801f0f720cd40ab8ad5079e13540f44029807200a40158145028e0244287808f09ea21e419a815b0ece1cf2047c46d0ab2023a0adca0d1152067405b87d506421e720a3c039060e038c2478029003e00ac0a2893110dd0516015834f028a11b40a3854d0ba62e0405641478052051c28784f500521eec43c8335170e21ea0a3c03900520c1c18e831f01c6123c0de87ba81230d3c048847a807300a408a802b007205143078029028e05e4287826502a61ce40ad86ab066a0d6a0a3c029028e057628784f502a720cc42d8568828f00e40a2842b0052051c28c855c828f00a4419885b10f205b45ab83050faa2adc5014039805204540a2860f007200a4015814704ca1ce43558153066a2bd20a9c60f0baa1cbc4798add0e721a343dd877310660dbc0c341478056051401c80290a1e11b42a685d3058602b20a2c029018f007c27a886e807300a4063803910fa220c3e0819706e104be02186f901672a841dc4039818e00a401c405f870602dc1744039816600e43da874d0f5e1ef41f8848f08ba051c07183e10f4e0c243c340398166056c30780390eee20dc42f898b02a6123c27b80e306120a6c3eb805f1266249201cc15b0baa183c0cb890501c6117426a84d307c200e43988497091613dc0cb85d509c2183c0a283090f9604bc3ec4145832e175430787a10f2204be2a0819505061a8c0ae40b38baa) (ReplayFast.packedGroup 6 0x1fe404188230b621e3c046c0b708e5020e3ae88171022303c083852f0b46122c24b8163120d003e00b8815017a15542e98453001e2104002826b103e20840c1839b06fe206c235881d09aa06dc37081cf0d321bac2d487f903de07043c788230c1a236a00bc0bd0aaa174c007875d102e2044509846d103a206c04687e106b21354041808b002e235205ec0bd104220540a187ac817b20843d6855300a5022e30680bc80a7224404580530fc200bc236846f10362074088878f01aa208c26b8824822310840f580ca81ab068c547408b80a61f84017808b0b0217c42f7831f1122024e236846f0989022e0178823028600142e78815142611b440e84d71035020e2e782cc80a72244017846d08de0232017c5d3001e00bc40a8053103a119c00288210736050c0db87ad0dc21b64171862d11821f840468443090e041c41184bf01160512029c02f102a174c007800510420e6c12082e30fc2014c066881a80a723ec47f844310461e3c24380b711521a0c44f80d7147500be2e9800f005e1064029803d06be0eec22181fd11a5018e2848541117a2afa029c81b08b200bc07587e1103602fc20c803d07760ecc021837708422cd2017c5d30eba205c408881d005e014c3f082e3000a1eb4410803d09aa075c22e83b907760ddc20580631036235437086d90c5a1a64453873305b2044c57482af17a624ea031c37708ba135441087ad001e07e4221881f090e14242a080631046183455184ef0ff21bb40e5811a80c7121c25f8ba70f1e21740a885f109e20c1c3758a850ff1014e40e85d3001e0ad40468005088a110c173845d0716121c40f8053104612fc045886903b9014e152881d08ba1354306820f15460a143c787f90f9224dc031402f812e014c40e802f0fc2174c007805703fa001426a808d08ba111422183af138e2e9c2568823041e1e3a029c81d005e174c02982e6805f174c00782e3000a135422e809700ae009c012844505a2206c4cd84d7002f1b84411862d01960f72007c017005e20542a980830ba6003c3f080eb05c60b14002881d007a024c02b8097812e01dc20d8b1a8127135405583b90126034421f878f0be6054423988230c92183424c86ef0069024e22e881b022224fa007c02f102a02ac3ae881710222094049881d011a1174215800f015a207c15281dd0ee20aec0a4815102b20cf41a1889f0f1e1fe439a83c5085e208a049c093103600bc40a84190aa6020c01e82030775024e017881508320ad42a98083002e02ac049803d01aa0eec25a8043054a141c0a08a3681930cf43b840938832154c064803d06be0ecc21f814e810700bc40a846d08de020c04941118842266c48586d902a2229c50c882307ba2462041c02f102a11b440d846f103a114c05580830d96073c54888d4810710845578a1914d21eac411402f8106207c2a3802f0262174c41081430f5a0b8c08887e08263003c0fd881e805f00bc041881f073e04c42a38b3a826300bc041881f011a1f842a3839f002e0b1c4224083805e207405581310fc2119c10b881b01a21e3c2398645039e0014041882082632084088c02f103a0e7c0558825091a22a406cc39b0d06073c0db402f81b2206c017821d103d0366017881f104214fc23581c7001e0e7c00b80ab04822f142aa82e303a200143f087eb1046044449b857501b1044644e8204805f02ac2a3802f1036003c23a80051042149c2b580d90fc209ec12040d98736208c4548683113e1cd44d080d7839e117c1f385ff08a100be27280ab0eba205c215842108ae00bc13d87e101b2040415283511152077445d804b0d0604c445b8af902bd00be0e687ac802f00b401780171762207a067c27b0fc203360588aa9056d005e00b82250fc1005e06b8823004600bc066881d044e205400b80ab0222206c067878f1042142429f88210eba205c40880050baa117c0ee839b178a0a943b8814d03b2301c57484290c31089e2378244822302ac12c40d7819a20740178023005a02ac08882270fc20a94119881b047e208428480d7048a20541bd853f048509162a983bc81af1f840ce87c901ae0362121c3f7057d08fe2378259102908ce23584b30afd089e016802f02220896066881d01a6206c0758815043b02ac10bc1e50d96073c15b8820819b02ac10b80d3019a206c3c784950379085e3f084e5042e033c04642178fc202ac10b86851151085e055814588e61e3a088c81f130e151c2954093811a1f82031c1a70612024c08880630e3502f624985d509aa1084015893d11aa0d141a181590dc21b6431c8699114e2c9405e8144841f054420841fb887a2ec20fccb750f5a024411341cd828620820e5c183146a085a0e3ca3d048106de26a845083630a9c46b41ab843a0a1c12741a98612058410c8346823b118c1954111834e024c067871a819702e4239408b817e02dc40d84bf0f1d003e007808b103e151c048881503620474411408b801e022c065802d030614440e381cb13aa0444412412d873614e2088c7e101aa0c84096400f8352003c08841a9805a1c6c064808b019606a44118327036e08fc122881f01961f8405581830582227c39a86830e0603243c78555104a0e0c40e85b50b7610642d0881503f220820d4c0ab0116032c3f0818305821a0c45b81a906161fe4153898d104906a6065802d039a))) (q (ReplayFast.packedGroup 6 0x21ec1af885111520134345864d0fa2039a085c0510fe602fc43980ab000e21ec05b89010f4103ae075800710f601443f9810b10e612cc02c880b000a23ec19e80ab0ee1042e003887b02162fd41af410b9112214423280510fe602fc431877b003629a424380591016041e19e817e81ff0c5c2914071821606a202fc36b06ca0a5433c4059860217ca003c0510fe6016440582a700e2001c3df819705721a0c45b8005067a1cf202cc0510fe601c400387bf032e0454410805f05fe016442887b701fe041c1b38277009a06d4125866a820f0ca402f8889000e1efc02c885100e201443f98467143a21cc2d888870c1a04ea07fc0070f7e016442880510fe601c40cb814108ce0134074824b0c8d03ee17f80f702ce058433c80fe81ef0d94083836a80b30454410805f05fe03dc10f811510421df402f81210cf20bfc07b828f06ce01443f9855300b20a9409985bb0b6a104c137859b01f60bd2099c88700be01c4288811510421df4099859f0b3603ec0d4413380e201443f985950fb2020c44440f7822a20843be805f024219e417f808501ee0bca090c0770542106c2a98b1a820f0a8433c405f80a21fcc03880070f7e045441087a100be0c044438889070608d439c405f8f42222402887f300e2001c3df819700be221c2f983f30be216042cd84ab02bd0166083897a8047155c14e836306d6008c0bd81c50411008e09b8095076204ca009c29d0aaa0b942e9872306c6048409b8679010a09c413a87470b720ec40094007822a2084172829d09ca01442aa802306d20ca42e9800708da05fc43940078aaa0454003882080470b942e98453053a1df40a08121029205640118c0d00b209cc5fc415980a21fcc236815310e505260a080510fe61df40b087a1026302dc0ee412180ee2282054c16103520864086824e80e3220409087a1015221cc08a8821015a01c444340ad8b160c642f840a991020454410854701521a0c34588b70c9a052408a882100a21fcc431883b10a204c423387bf009a1afc152873301ce0b6405d80af072502a602887f3054a0ae40c180ad02621efc46c88cd0fb100e61118039017602a20a7c4bf0b16277a090c881024221442a48115104201443f982a509d221cc0a4c46d144a0242090c11510420e7c09087bf0263152c003c2e5000e174a090c0510fe60a940268151016e01443f984671455013e233804d009d041e25784c1029e17c2028c05101d70454410405185c20142068c07700fe05ba038c4d71111014602882fb10160c4c44385db061e1f6418887a100e21efc068887b01d621443e8804d020e22042ba8c0510e611ac0028a8101562672083c91f000a11ac54080b910e5034600280998c1a2a8a038c5550ba6001c5fa846d02be21ea028c051110201c4439813102b201444408919110e04840288131110201c443980b902c6221c24e887308b2151c5978421032a2c8a038cb7d11ee26bc0834051813221ec03887d901a21df407588510fa2014443981490f7e1edc4448163032601341668887015615d454084ed101609dc604867880a3026443d80eb10a201c43ec837b02da221c2ba89fb059a060c05581e50da222ac28e853d00a21eda0b6c09910f6058e0b689b10be2129c0a740998132221c4d885f107e616042cd84af09561e840afc15f10e502660688329111218340154071813221cc0388163110e1274068812104520ca4431883b0efa0564444897d0842067c33c86cb0d9e202c45b8267039e1cd415682dd11aa1aec17585eb09b61434285825b042a15cc3114163813221cc038816302b3056443d4163881e26c42f884a70b12166a04cc8f701322a5c083c10705a504862ea888880e301c43d040d18efa0484068887306ca1df41b1828f02c21e840afc4e502b32b4436680ca81ff0a3c1b140d1859a05243df88f710c620ec3be877b0156034c06886f50f4205cc5be8a97059622043ec817d05e2202c0ac888701fe0486090887a82b326c42f883f30956053e2c0859a829323dc4a286f50372051606982d2826322043d082cb107226ba090c36306ca0a3c33d410781a61bd207fc19301fd02660df81ad0de901c641c8a97163a2b6c37a405198162892017c30903520482013c0291111001e0028029001e0a74605887b0046001c014800f053a016401780770132183402e888680470a740bd820903c226441388c0d06d1001e0038023004e01445fc847103c2111c13981070b7100be14e80590056025444d401b817e0a9436586d5116e073c346862d0e7a0b644da82bd01ce03940ad825f125e006c044863100e20e6c333802e819f033c4c140ef8bbe0bb44cb80ef01e22a1a08dc56b0181041e1f480de81ab183439f81f6819f15d4299405389aa1a541d3869680270fac60685b906d229d406f4011862e2502004c3d9002600240088373088100be0f38174801f003c01787ad1042173402940bd8a120dec2a28403137d00be00785550b9e00ba041c60d13f9005e025815901d1003e00787e1054a005c40a80bd0aaa174c2298083103611c405f80d51046108400285d510420e6c6038509019e207a06ac81b001e1f8400b8815017a08b412c881e8107003c3f082a5002e205405e85550ba6114c235881d104a208426a839b08a21b8436c88eb0c5a1a6446087410e7a16a416c8343068a) (q (ReplayFast.packedGroup 6 0xa940514075802a1fbc43f80ed0f3a01d4403809b867a15da03ac0e7021203b43ce809b103a000417e8291054a0b9405b88a90d0622dc0918075012a0d8c19482d503a20522091c09b103a0b9400082fd052200ec1b1410981362074000810385fa1c8a077c001062a02a40af85950b06048a076c09b103a000418a801280030004073c0150fdd036e188866c803b088403d40018faa007400040a3884214c2024c0c3093a290200ec3290146151c00e809b000a207419e82e5053a201c2e9836901f6114c0a081310f39007628882a510b61dcc3dd818f14be1a2c344864d0da6189c06d886f017e039c1cf8ad508420d440ad81a5003a012412f81d30709039e05f8a5f0d1619344268409009a039a06dc7bb0122213402689bf000d028e19482a5003e21e42ba819d11ae1a2445580a30136155440e82e5053a174c1b4814101b6054c43740db88da001c396884c8003000439e40a38f76260c00340018212000440382a50faa1a4444c88d90f760a9415d82e500f202dc3ce4001803e1f54152869111320aec05588d90f760ae40c5819b0306235c43c88b70d421a5c32688c10d3a216c41987730bb60bac176822f042608ac05185eb0002121c23c81030d86186c24d8127025221bc4b0881d026a152c221845301d2010c172820a81a31e7401d8061034e059c17f8125005e2c242b380da814f0a940eb8b93141500560038145014e005443c80ef10de045440e82e116fa007c0028ad5059a17542108b09033e263c36588b7039e095408940a781de21bc08a881d003e0bec18880e30f3a00140cf82ad067a2e3416b401581de21bc08a881d028a001c00f887f0baa05ec17082cb01de21bc08a881d05c20514003801f10fe17540bd81a30faa06fc1668a97002a029c0d48b39052e03441b18137007202741a680ed00a216dc11d82f683530b8454b8839125a27ea0d1c0ef10de045440e8145000e007c43f85d505c2260c37b88b7034612743ce80fb1386038a0d1c0cf003d05fe07d80e282f7007c188830f0f3a1f5424e80ce828b1eec0bd887901de045440e81450f3a06ec00f886f0a9e21fc2ea85270ad62b54602417b822a20743dd801f10fe175400980ef10de045440e81450f3a02e400f849d061e1f542ba85eb0e6a1b3c534414586220db2077c14510f2001c0bd846d109a05fc3dd82e3013603bc40e82fb061e038c3ea801f0ee6216c0fa833d10fd05fe0bd846d086903be3c180ee82f721fc014881d05c2174c2a9855502e905160a2846d108205142368175886a1eea0a2c87f00522074170891e803f007c084c81d013700a443f401f803e1fbc170809b02122d9c3dd41098e4e10d204dc01f0fde21f4189891910fa007c3f7809b02ea05ec3dd886f10f2051424381090f3a02e453486cb0e06073c45b887f000e23541ca8601022505ee1708313004505d6238809b828a007c3f7887d06261a0404d4145803e1fbc4d8887c8213007c3f7887d151e007c3f7887d06261304257868110c903be47b801512ba0512010c10901dd007e010886f02ea007c43f4175804221f443f881d10de05ec180817501c505ee43780bf0ee6216c56a801b15cd05d619e88ba804321f443f802101362b3443c8029103a008404d883d0faa016407181b101ff2a14341402181fe00845b440ff80522074236800702ea21e407f87bb0ab228920bac58512c503fe014881d170e0cf4340830101c50086014881d01fe1f544bc879d000e21341cd82a50ab600a440e87731066216c05b8435091a1eec611814d02ea21e40ce853f0a12235c3b88bc50042090c341834303b20de422441758b0a153c2928439144905ce40e82e105ca1fbc50587ba82db0e6c4da8c0303fd058e0eb81a480e313541074003800601c202fc00300bd03ee00180fa81ef000c07b40238006008a009c003002502a600180a8805f000c0174161800606aa0afc003035100c6001803082b3000c1be414980061d1a03cc00300f104d600187688243000c145410b80060582083c0030d3d02ce00183d2810b000c4a9407b80060f52039c003050d010600183c8807f000c343403b800619e201cc003010900ce05b8b78801b0c4c16f836a8017175401c4003807e001c001800d001601cc014871b006601ec356846d00762a0c384403b854a000c006800b0dbe075c019807b0d5a11b4020803b011e1ba416c85090a82065c34886f90aa602ca03ec23905b101ee005800d00060522039c00b001a000c3714033801a000c005807300fa01ec49481150e36042c00a87610ed600cc09080050222022c379871f063217c42f98585020d04860068003001601cc03e807b1252045438d86df021600543b0876b00661ba44e48709000a022c38f828d062607244fd410b807e0034001800b0216010409a86ad02421b7a0a4c6df0277050c003412182861df2085c00d0006002c38d80290dc500fe0068003001600fc38d80290f0900fe2aa803f00760b944914107895e13041ec40eb809a1a6a028c2750b59009e24e8948800f01443f980eb110e042c3df80271042041c3d0800710e6127409086d502671a34058400785ca001c29b887a820f042c3df802710420b94003887b17ea1df403c880b020e21cc2358a250a9e2f02083c051020e0012090c0510fe602fc534410b8216078c02887f3000e) (ReplayFast.packedGroup 6 0x3c60eb82ad01d6244416a409d8fda0b84094817101e2201417d803b01ee0a8404e85b881e31fb41708171065204a42e9800710ee0ab408d87b9053a16d42dc85a90ad6102c34886930d3a1d040788723004605dc0a240f18bbe114c3b7830f06260c4417682eb0fa621d43cd80f101e6084410981f700ea212c420839b10e2142429f806f074505c609487ed05c2174c2298877027a201419e811b0f720a741b183690b7216a4189814503160e3208dc7ed05c221dc19e85d3000e075c0cd811306ea1a4430686f910ea0a3418989190be21f4c08d887082531fb417085d3000e21dc2d0812902e21ee409e8805067a05e209ec2fb01ee0d8c09e803e833701d4271417185c2174c2298877053a0d8c1b4831305f6050443a8805067a16a434b86930c9a1d0407481f7008605940b48991007104a62d087ed05c2174c43b8007065201442b181790f720a742dd8171109621040bb839b10e204a4284853f007614d4402870d0d3216a20b8c29d0fda0b842e9887702e2008c01583130317183443a417988a6050c089884b0d2e1a4c03a86b70e82135422685bf0c1505ce136803882e3155c0c5405f85fa017c1b181690075040e14882e50b720fac06f809d02062692010c1531119004e00980208017004c005408b8026022a00dc0130035055600988a4814f004c154404580260112037c013083d01b60098ae880d7004c4834069802618c2031c2ad067a075c5454049922203aa013c1150f91004e0098049108d004e2a9802710ae1084031801310ce0ffc20083fd02e6001422985d5133d018e031801310ce00143068049108e014e03a87268093001c013885707fe10041fe845702e2014c36e87b50cc2150c024406380d205543f44053873e01a43f4802710ae001c4208062804f004c433819b014e01a43f4819b07860f041df806f00da01ac1ff840107fa009c4238005000e116c2de80dd00a6150c0d1402780d21fa41e183c1077e01bc036806b004e2c140bc8090804f001c0cd845d08da0ffc1fe84510dba19840b9853d004d066e068817300d21fa40038b670f6a154c0a1884682e701a43f485d302ab055400240278a12009a0aac02905c2205a03ec125024605ca009c00700261fa403e819b08ba001c0aa885f0a12009c38586b707fe0ff422841558336001c00987e907fe0ff40d488570842115422586d9114e055442f853f0a82211c3da82e316ce0454557881707ba008a0aac00707fe0ff40cd81a910ae1154210844b039e1bac00987e907860f041df806f00da01ac1fd891916da0c7c40b833b02aa21b20d4c00700261fa40d4885f0a7e150442389310f6906a600380130fd201f60028b6d00f9066e08a819a83471ed44208b048337001c00987e9102e0b8418983ff07fa0b344d880ab090e035c42b845914f9062e09385ba81d7150c075401788ce005a0b7c4e502dd061e27284c882f71394261417789ca11c206fc4e501bd05d627284c68003140c000417389fe00020b5c507000105a60b5800082cb0594000415b894e00020a9c4a50001052e27c8000829313ec000414589fa0002094c41d0001049e20c8000824b1054000412389620002084c4b7000103be25a800081cf12e400040d789660002068c46b0001030e0b48000814f1834435407588de0002034c013000d018e034885e8027004c031800107fe10041fe8005181e11743a186b7036d018e031801307fe0ff4229846b08de215c4238115017e05c403a881714fa1b843da849d0d1a0b943cb88c7014701e4071406380c60ffc20080a317ea28942a788470a7a07a442f40a3807a1ed40a18231108d018e40b802910d5004e009806308be211a03ec029102d018e009845310ce154c2e980050052205c22c82e510ae1ed4048806310bd004e009885707fe052c15284830dc101a620083fd07f6142429f837b1755014e284853f004d01260eb853a802721ac433804900d200041fe801500a611b442380750f6a004c18c80d70f2e1914019407587fe0ff41fd804d0a860ea435881cf0e06112c2e1802680a72fbc3da81d700c6217c2c5835d1002258c16e8053108d018e152840107fa018c0bb856b067a01ce1ae80e280d30ffc200846b096621ac014881700b220042ef833d0c161d1434c8a6f00d101264338049000221ac259846b07fe00a440b805910020fbc0eb80698f6a2894172854f0911012643380690dd623cc02480690dd6073c243886b07fe10041fe83fb148e245a034c06910cd0126002801515ba01640244069894601a40a8879680d325e400a40498bbe2002013c3fd080214d200ac115001d00060038015000201d4048807502e9005603a87bb10f2009c42680150fde065c15289ad00d21c32013c8790a1201d43dd8541000200543f78197014e0a940eb80ab03e60ddc03e401f85fa01cc1244001800e0004114802710de045440e8b2b052e1e7403a87bb003e178c00a87ef017e0124051880701de03ec1b3832901a229bc266869100a222642da81731241028e00a87ef00ea1eec0eb88c70d0622dc16e887e804f039c437804915aa009a024c0750aa6151c0c34027800e028c43780c3003e009c3828001022a207414b80750f7604242c785b5054a075c2d082530091042643780750f7621e4076c19702c5028e43780c3003e009c36c8691000e)))) (q (q (ReplayFast.packedGroup 6 0x16a43ef407385b601cc16c408b8fee00a43f0808b00d61b6445381310fea067c3c5813d02ab04ec3d4413d85ca01e2098c7f700521f84035835d00b2056c0738abb0f161fc4070c0b903c9022e3fb80290fc21f8c3aa84d5011623543fa86e1060218b4065897280d704c43fa806b0fce11b43f6842100ea1fdc26a80290fc2235436c88a7155e0382098c06b0fce11b43f680750fee1f8c3aa808a82430a5c01040bd809a02f2070c78b06321fea056c4bb1499026e17e8020810f09f4043406b80d604543f0408f82ba0082035c7e717de1ea42a987e30eaa001c002803d012e102c093845d09aa026c03587f10122023c3f680458dc218b434c8733008901ae3f1875501821a5403580ac8183150426a845d03ae0b6408988950dc218b43398733028a01ce5a3806c80d7168c2a084d508ba075c3f187550d221a5434b86930d3a1be4313864d0d6e1bc43a081450e66235422681730fda171c2138073068a01b42fe806b0c3213bc1f28ae480e71f8c3aa8a510fea00444bc80210f160304009856b00e5026e3d483430b4e044c34a86970cc21adc1ca808f0fe101160eb82d902260abc1a1834500da01145ea408f811e23543f64085903e21c444189790f3d016e212842302a9015e02b801d1035015e4bc800e80ab030c1b5403f86ca0d8c0b2803e804f118c0704021813601543ed80210fa6015c3e280270f4e066417187c9000a1834551802b01c60ca409e40278fa6009c02b87c505c204ec07a87ce80af015c3e7812102761e9a02bc121056a01543ed80210aa611b43ee803d0ba6183403882e7012e1e24551802b0826106c40780e30652015c17f86e705e21de4042822100b5048602a87db004206643e482e5000a18340388aa302fe1e22070c01b0499026e02a87db00421f2c3a8808b00090156013809b0f8a0b8402a80e101eb11b439340e181361f1418980e10be6121c3c480210fa602e40de40558f9e03843c4809b0f8a0c4c02a87d70042001c2f885f30ad6275c25587d301ea27a2070c09b0f8a0c4c2f8813113ad026e152809b0f12058c18c82e502421f74194802101fa03820b1c09b0f1201543eb80210f4e2724070c9790fa5015602a8b6d0f89015602a8789013718a40104055863217c42f984af0361008600380e10fb6009c3a8802108a603443e9842100aa17c42f78313090e1f1400d843280ab15ac01080d10fa601d43e7845302860adc0b687a70dc21f5c420868d01621f12010c005036a15ac01087d700aa1f4c22c816d0f9e058c393405581c21f6c01380d700aa26c404d87c48043009c07087db000a06d40d8815b00b226c43e387c5067a22ec3e9802103461f3c0d485d2836b03843ed8027026a0d742f887d30f8e0c4c19e88bb0f8906c62c283568347165c0d14163804e0b943d382e10f8a065c07087db02c61f4c04d80548357006c1db41a9804e0b940a187a681c3009c0d487a705ca155409487cf01c2001c2e980d1056e1f4a070c555004e0b942e980d10fa61b8436c868d114e067c3c480c300f21c8c3e3865f01c106a609d81a90f9e01d409387cf03c600f404b41a9800e154c15141a38b0a147c02d84ab0881066e06b856e813706643e4830106321f1c3c4809b0fb9066601487dc831714fc12b407188ba01c2028c5b90b76158c028418788b215d4602413f8a1214fc5c7400980f602cc0208187001100061e58125000204fc1ce4179824a0e5a0b9c429089904162c0810480730bf40ba816502d2041c01d803904320fd417a8485099505c617882f7069226e2087c10f02bd05160cc8aa4826b035c2f74131895e2a3a094c55900ea174a08dc2df06c60d940b2813481ef04dc0b940ad8cc20e52012c01d004a206a052c16502d200e2012c02910ed007604e80a505ca1ee4152800703ae2e4c05282e50f720274152801d0ba2009415c8183031e065c3e988710b0e28cc2c78033875a09a2012c0a5003a174417287b9013a00940c781970fa6070c4384025941a027200ec0f7014a0b943dc800703ae027401e85cd0286212c04b841b003a0ee40218057004a14a443885410175007605282e5000e00f42e687b90286212c04b887709aa027422e82a503ae0b6434b86b7089a170c34886f906ee0ebc00e838f12de21c200ec0a5000e0b943dc8143109600f42e680970826117404e82a503ae0b6434b864d00661e6c349874110ee24fc00e81f7015a21d200ec329067a201417f86e70ef20bc400e872a81ef001c05282e50f72066c01e85cd0286212c079c127012f0ecc1dd809703d902ee15289130479029600380a50652027443b80bb0f720cf440280fb0f3602dc07987d3052e086a079c1d7054a2e4c0ef40bb8652027443b829d0aaa0d8c1b485d30282114c19e880505fe04c43cd40a5813a21dc07987b90aaa174c052807500561cf4011860d0d2e21d43268319011a1e6a052c0f30f7215542e980f70f3603ec40288770bbe0274153879b1096114c3b7882f02ee0e6c39e80c307ce1a4434b87230d061a7435b831505d60bb4228844f0fa60844052847f09be231c05d861a81ef15dc04e40f3813a21dc07985530ba601d40158a6f0c1a1a4434b887511321934008808d0fa61e6c07d89cd100903ce04e884b01e621c4024c197009229ba079c5470ba605dc0cd409d813a154c42585550979) (q (ReplayFast.packedGroup 6 0x8e18887228043004c0298115001e001c01085470ba6034400e8b9b10a602943e082b710821b84099806a8043004c029884f022a003c003888300661e7c0a18017822a003c00387bd00a22fbc14e812908a60344427801d056e0e6c05c86e1006e18b402180e504122e8c0a0827106d1004e08a800f000a004c00b801d0042008c23180330f3e054405c80b280670c6435c81810be1008e08a800f0a8e2e6c56689190b16174c18c8525012600ca010c115001e005c00e8005000e1dfc41f846309aa022c4cd80450f81005e08a800f0026001c002802311061dfc41f854708ba174c23681f110a602941cd87c1036e210414e80650dc201ac010862d0d321cf40a0801701ca288c0368a4f015e0202011c013000e0174011804f0ba61c9c2a38812809f004c02e8023022a003c4bc846d00c604f42f7858b15d6213c4d8804e80c711b4009805d0046001c25584390302018a027c06b031e013a031c5cb0a4a204a011c7bd00a20cda009c005022a003c0098023003a018c07a8115001e007402e80070f660e6c039c45d036e1b8431680730976164457e89b10f0e0234035407392f21e1c046806b062626c408285f080bb0454007855517de0a742368979015a0194010807f00b9018e08a800f000e142400980050f82155414e807909aa214c29f80730819008e0098115001e008c04587c0804710ac08a800f159201ac189806317de008c0bb4063822a003c0098ac900d60c4c00289b1090e0e8405c84d511b900b62ef833d055a10840c24013802601ac08a800f000e00b4393846d01da0072016c007002601ac09d85110215004e09d8511000a04540078009000e02d4080809d01fa154c3b28827005a038c2a0819303ae030419e8063055a1a4434a827f0d3a189c0a2801281fb174c23688530f9a10ec4d8409d816a045400782b50222027205ac115001e001c15a813b000a02d404e811701f6038c19e82ad01f9045e3a487910182135459640b58012078c0028115085602d402b80f50f2900b60f182fb136e0b340528165005a0984098817d02e1013e0a8804e8197032c0af40318a8e007c0af80310a49042e42781d7020e232a07cc971038205945aa40518a8e15543de40278e9a009c3e0404188be10840d540258aee1e1a010c05106d1002600a82e1000a0084004802508c601040558155028202ce26a8421121501ee55180e280830054170810b0599002600480f902b900260108135022e049c00a82e10216002447b815909a21b8c059804100f619b422985d50c1a1c1c0a8849909aa2454194812106c504d608a800f021627ea087c42d0f2902960a188528043008400a810b014a001c284800502d204840ae805f01e20024071810f0bbe0ab4012811b88420642087c0d102b1029608a800f0042042c166802100a60084052810f03121ef2087c02102910296085810f023604d41b580a5148609c41004021822a0b8400740038006008207fc0ff004103c6078802080130024010405f80be00820b4ca97004102a60548020805f00bc010416182c200820b2c2291169058e114820c80230044010415f919a00820aec9410041056e1c8802082ab2ce401041498e1e008209ec83d004101860308020826b0a44010413184520722097c8970041049e0d68020822f06fc010410f83660082086c3150041042e1878020820f1a0c45b8a2280b7176c24e84370daa1b3c346873514a6016c289893880b71b3c39a86cb031a06842ed82a712721aec2b6857300b5013602684808207162c09a40f9863a008203fc07700fe05ba00fc58f0041000e0d3810f0216057c001821901f2043400f8031088d03fe14b82fd06cd03de4428029103d03c6194833d06c60bf407140e981fe268a06ac33d01a9034e2ea85750bd5032e0d780208177023405b87a4816b1f0401488230147081c04bc85308da1f0441f877f0122001c441803d03ae064c2a085090aa61c9c04b82e1024e01ac060809f817604bc348409981a203bc221408b885601e40bb8bee80f30b942ac85d308a611b443a800509aa266c370862d0d32032c2d480a30f4501ce2d080678b720fac032c5af01bd00e62aa860d0a7e27f406e80210b42040a004c2e1061e121c59f8009004a01940ba803902ca02940a4814b01c6041c1b18007000a09b44fd870f059a0fd40c181b3037e02ac4dd83990512019c3d987bd084211641fc406793862ccc3484065861e2a5c0618bc7022e0b4c0df807280132cfc170830f152e23dc00480c30a2e0b2c07181bf0c2e0264371400985c20c3c59f829706c60ca447b8a97045201e4069843b0012174c0b4805f000e03dc03380e30306019407885530d5901e6170830f05990026069843b001101ce02080b302f501ae003806b00e615540a187a880e71fdc01487e100d601cc3f8853f00f2050c3d482e517de0a740688bc50fda07445e7837e80f31fdc01487e100e61fc4284806b0a7e0e7c26a8143081a1ea420385a105ca0a740e885b907d6027c06f407380d61fdc01487e10fc61d542a3808b0262114c09e82e5000e0a741cd81b70dc218b434c80170b52038c03c878b02a211cc07480b5008608240e88072827b1ea409d806a82631fdc01487e1026201aa045c7f700521f84035808b02632fbc0aa408b8fee01ac06887ed000e0adc370808b0d32) (ReplayFast.packedGroup 6 0x1ad45118343068a0e940ec804700960cc200bc00f001201ac0118017003a02fc012815700521ef402087b2802f009400380170f6e204c3de401780460094003800f0022010c004806b01a200a43e187bd0e9a1ecc2ea8509054a117c1cd8bc503b2076c60384270852005c0a9812301de2b643c3855b016e15dc0ee806f04860d140a681a1066100a6003800f001200a2011c00f001200941738000801f0054012800f0027154c01e8012801f001c012802d00020b840358a61069e003c021802300661ef43d9837f003a015c06b878700b202dc06480e280670004003802d05c200a6019806a804717b43e1400f800e00b40128001004601ac170800f01ee00a43e181d7010d009600082e50029008e0168a610046154c01a8025009a042a012c7b30f861ebc3a6845f07360094506403594c21b5c34488ab006a22ac313898301d6213a011c2b50002008c17340358f6604fc3de40338286042a016c0010a8e045400782e5000e00f4009803305c2010c016806a8067151c08a800f00020b9401e80130b162b340818109018d00b60008115001e0b942a38023807a008c3d7874d00261ecc3e1845f0736033400e8025115202ac05b80990f0d0096341889f039e0f9c39a844f08a20d0c21385ff014e1acc38b849f016e07740a683888047297c010c1d7020d004e03a80f2801b0f6c31f4001800a000400980710002003400280130046001c08a800f005a01ac01080250a1218340c5809b01c600cc153839f00721e1a019c467032e03644d14025822a003c003800d00020014011850900261834016806b031604841b18329009204540078007001a000400280230a12004c306802d00d6062c090836b0282008401980250f0d00ce08a800f000e0034000800500461424009860d005a01ac0c5812106d600841b1813702de025403b8555174500b608a800f005a007406d8001002600cc24c800d0046001c29f80050c1a0e7c06e85a1006a10b43c3855500cd00d600080130066126408a800f001a0e7c14e810f0f0d00ce0008023001215d408a800f000e003400280130c1a17542f287350df61cb40c189b701aa038a016c0070002008c00280130c1a17540068493005a01ac0048575046d00b6249860d017e11843678a3a8047008c00340258932119c1cd80350db606da011c03300a2001400080130c1a17540068115001e00840388467073e1e1c1cd829d00ce06dc2d08b3c804304540078013000a000430680208027003408a800f0026007406880070ba6008c0a18050804704540078013003a00341cf80d10ba6151c00b80ef0246054c243853d17de001c002800100460024090806b004a043c05b812c804b03c401240238a1217542ba80cf01a62b643a6872f0e6a156c22f839b039e1c0c37d8aab08a2113c28a81d909b610a40374017888215fc1cb83cb024a01f409c816a802700040068013002e15d45818006802f00340098115001e0024090806b00be02fc07181e50daa1a3432f4013801a004c06680068027004c0358007001a050c006839f022a003c00b879f0f7a030c011401790821e1c1888bc7023e27ea009c013001a11942158001000a17541cf8037005a005a01bc0070067050c006402d83e2031c2b58c04802700342a38555000e004c0a187bc8027001c2aa853d001a11940008115001e0dec0168a1d017e1ebc3a680330242004c02f878700b6038a019c0bf0a120dec0ce85750486171c42c402d801a001c000806b001215d4581400d800a0454007800d0e4e11b400e805309ae0002006c855000200343068115001e01c43ca802181f601ea006c855022a003c00680fb01c6008442785470ba6034419e801d117601ac1888bc7028e2df43564021822a003c00680c30a220084210802c804314440068115001e030c010802d803a0344077816b088215fc0bc4021800e14240068013022a003c07d80e3000221542ea802d004201aa016c115001e003407d80e3000221542ea8311007e0ca4156811a804302fc1538b850eb5004e08a800f0242043402a400d8f2a000442a85d5022a003c003800d08a6034400e842101721274009884f0a8e07c40ca80c6802700040cf86cb0842142435d8187022a003c004812100be0754035400d822a003c003800110aa2fbc2e987b30a7a151c427800d001204840788b8700d5003628485d50aea2cdc45f86f70e6e22dc2fe811280030454007801300a600cc42980010f2a0404019801300a6214c00388550042144408a800f001a2fbc0cd802d00390036019801300a60404429800710aa008408a800f08a6034400e8421017200b40f1829d00220114006806b054a07740d280c511760d44095808903b601a2006c00d029626c2016c5110f6603b4035800901f200b4071400181860c6407386b9007e1d6400083808067004c0298115001e00cc5f78007006e010e05287c0806f04540078033000e0084288801300a6066c008801d008a119409f86ff0da6038401b40338042004c08a800f01a200740218032808b060c0ce894300d5010e05c81e50d96073c15b800680670454007801301a200740198021000e28740358009032602f2019c007022a003c00980210066004c08a800f01a200742298021006f10844fb8313063201ac3a480408067034400e877f0f461f0402080c300d6))) (q (q (ReplayFast.packedGroup 4 0xc08e801c8007002400082e50f8600443d984670e9a1ebc170806b0006006400b81b68033183437086d90d1a2304005400380020b943c380090f8600342a3801105c201ac090801f021a16ec00180e3003603a406f818302b5000e0868121000603fc01d8061011e04bc0b0802f095a2b62006c00105c201ac17282a50f8600243de800d003a00643e0860d00e2020c0158aa30f0e004e090801280330004172800d003a004400487b30f8601cc00bc39b000d003600082e100d60b943de800900221ecc23382a5017e005c3e080190d161a2434686d3115611844f58c19090e1e1c2df85c3027a0c6453085f70ad6003200dc2a102ce29d41b3401980020b84058806a802f000417282e100d600243e1860d02390046008855300020b943a682e100d60024048801d08b202fc013801b003100461cf800105c201ac17282a50f860d3c00487bd001e10ac0088083012e298402b80bb0f0d004600082e50f86002409080110f821834038802b15461e1c009c32901c604340018366801f0004170806b00122b2400e4009804a004c011800f001201ac00b8547000e007c2938183054a008415c4023802e151c00780230242007c2dd840b001201ac012800701961f0c3d982a508be0e6c29385250062060c1bb80a105721a0c34588b707ce) (ReplayFast.packedGroup 3 0x400182e50145001e002800f00020b940488017029e000c128800f00020b940488547002e000c170806b001217543068aa301c6001c0a183d7104e1d943488693113223043a0800b003e003200bc00f000600041728017012200640874017802e0066001800700020b840358009011a1a3c1eb40178002000c170806b05ca1e7c3a7810f00230004170806b001e000c2a9846d000e14240eb83d7007a150404f400d82420bfc05485b514ca03fa001c00105c201ac17280090f8600443d98467001a000c3e0858b12320d7418c80e30f0e0cf40a881188007000417287c3001201c4004800105ca1f0c30682e100d6)) (q (ReplayFast.packedGroup 2 0x3c0058001097e04f2000c00900060004170806b002e04041a7800f0856001c042819700220942004c0090c1a005c0058009001e00ac55180128017000400482e100d6001c1528003031e002c2ea860d01060ae441b84050d06227c26a8497091622dc479873507ae058c48d400b802e003c215834f00ae) (ReplayFast.packedGroup 0 0xa8005002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723844 : (runProg 6 (evenMask 217) (s1723844,get4 s1723844 0) p1723844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h27 h28 h30 h43 h58 h120 h122 h123 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u76 := (R u12 Z546 12)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1723844 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4054,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1017,(R u37 (R u7 Z1974 7) 37),Z3231⟩,⟨⟨(R u71 Z331 71),(R Z4153 u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1196,Z2299,Z3551⟩,⟨Z652,Z1530,(R Z2484 u128 128),Z3783⟩,⟨(R (R Z859 u89 89) u113 113),Z1732,(R u120 Z2781 120),Z3936⟩⟩,⟨⟨⟨Z61,(R Z4074 u115 115),Z61,Z61⟩,Z1067,(R u57 (R u43 Z2067 43) 57),Z3327⟩,⟨Z387,(R u120 Z1228 120),Z2351,Z3614⟩,⟨Z702,Z1546,Z2583,Z3837⟩,⟨Z884,Z1831,Z2806,(R Z3975 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4100,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1115,(R (R Z2164 u105 105) u122 122),Z3390⟩,⟨Z457,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2375,Z3668⟩,⟨Z758,Z1569,Z2651,Z3883⟩,⟨Z908,(R u37 Z1879 37),(R u57 Z2925 57),Z3997⟩⟩,⟨⟨⟨Z287,Z4121,Z287,Z287⟩,(R u7 Z1148 7),Z2234,Z3483⟩,⟨(R u12 Z557 12),(R u124 Z1433 124),Z2406,Z3724⟩,⟨Z787,(R (R Z1632 u28 28) u30 30),(R u37 Z2712 37),Z3913⟩,⟨(R (R Z969 u91 91) u115 115),(R u37 Z1910 37),(R u57 Z3124 57),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4059,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1021,(R u101 (R u71 Z2000 71) 101),(R Z3236 u59 59)⟩,⟨⟨(R u7 Z339 7),(R (R Z4161 u115 115) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u120 Z1212 120),Z2330,Z3568⟩,⟨(R Z678 u30 30),Z1534,(R u57 Z2490 57),Z3789⟩,⟨Z868,Z1750,Z2788,Z3961⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R u57 (R u43 Z2080 43) 57),Z3337⟩,⟨(R (R Z436 u89 89) u105 105),(R u57 Z1244 57),Z2359,Z3618⟩,⟨(R u7 Z707 7),Z1553,(R (R Z2591 u113 113) u122 122),Z3861⟩,⟨Z892,Z1843,(R Z2829 u56 56),Z3981⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4104,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1123,(R Z2169 u122 122),Z3434⟩,⟨Z473,Z1331,Z2379,Z3696⟩,⟨(R u12 Z765 12),Z1582,(R u120 Z2685 120),Z3897⟩,⟨Z913,(R u101 Z1890 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4002⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4129,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1165 71),Z2260,Z3508⟩,⟨(R (R u12 (R Z571 u11 11) 12) u28 28),Z1447,Z2438,Z3756⟩,⟨Z800,(R Z1657 u128 128),(R (R Z2748 u113 113) u125 125),Z3918⟩,⟨Z976,(R u101 Z1933 101),(R (R Z3181 u30 30) u58 58),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4065,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1028,(R Z2035 u56 56),Z3274⟩,⟨Z360,Z1219,Z2339,Z3574⟩,⟨Z684,Z1538,Z2541,Z3817⟩,⟨Z876,Z1755,(R u120 Z2793 120),Z3966⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4086,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1092,(R Z2138 u58 58),Z3351⟩,⟨(R u12 Z444 12),(R u57 (R u27 Z1251 27) 57),Z2366,Z3652⟩,⟨(R u7 Z725 7),(R u27 Z1558 27),Z2604,Z3874⟩,⟨Z899,Z1862,(R u120 Z2898 120),Z3986⟩⟩,⟨⟨⟨Z179,(R Z4109 u115 115),Z179,Z179⟩,Z1127,(R (R u43 (R Z2195 u11 11) 43) u59 59),Z3445⟩,⟨Z485,(R (R Z1339 u89 89) u122 122),(R u43 Z2383 43),Z3712⟩,⟨(R u12 Z771 12),Z1614,Z2689,Z3901⟩,⟨Z917,(R u101 Z1896 101),(R u124 Z3098 124),Z4007⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4134,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1172 71),(R (R Z2271 u76 76) u107 107),Z3514⟩,⟨Z605,(R (R Z1495 u89 89) u125 125),Z2457,Z3762⟩,⟨(R Z809 u76 76),(R u37 (R u1 Z1678 1) 37),Z2762,Z3922⟩,⟨(R Z995 u28 28),(R u101 Z1938 101),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4069,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1051,(R u120 Z2054 120),Z3319⟩,⟨(R u71 Z367 71),(R u120 Z1224 120),Z2345,Z3579⟩,⟨Z698,Z1542,(R Z2565 u58 58),Z3825⟩,⟨Z880,Z1763,Z2797,Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4092,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1108,Z2154,Z3384⟩,⟨(R u12 Z453 12),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2371,Z3660⟩,⟨(R u71 Z740 71),Z1563,(R Z2618 u59 59),Z3879⟩,⟨Z904,Z1868,(R (R u120 Z2910 120) u128 128),Z3990⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4115,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u7 Z1139 7),(R u43 (R u12 Z2227 12) 43),Z3454⟩,⟨(R Z489 u76 76),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2392,Z3718⟩,⟨(R u12 Z776 12),(R (R Z1628 u28 28) u30 30),(R u124 Z2693 124),Z3907⟩,⟨(R u27 Z932 27),(R u101 (R Z1904 u69 69) 101),(R u57 Z3111 57),(R Z4012 u115 115)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4147,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1183,(R u37 Z2285 37),Z3530⟩,⟨Z631,(R (R Z1499 u89 89) u125 125),Z2474,Z3776⟩,⟨Z833,Z1724,Z2773,Z3928⟩,⟨Z1008,Z1958,Z3214,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4055,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1018,(R u101 (R u71 Z1988 71) 101),(R Z3232 u59 59)⟩,⟨⟨(R u71 Z332 71),Z4156,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1199,(R u101 Z2304 101),Z3563⟩,⟨Z659,Z1531,(R Z2485 u128 128),Z3784⟩,⟨Z864,Z1734,(R u120 Z2783 120),(R Z3937 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4077,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1072 u69 69),(R u57 Z2070 57),Z3328⟩,⟨(R u1 Z392 1),Z1229,Z2353,Z3615⟩,⟨Z703,Z1547,Z2586,Z3840⟩,⟨Z887,Z1839,Z2817,Z3978⟩⟩,⟨⟨⟨Z141,(R Z4101 u127 127),Z141,Z141⟩,Z1117,(R (R Z2166 u105 105) u122 122),Z3395⟩,⟨Z459,Z1325,Z2376,Z3670⟩,⟨(R u12 Z759 12),(R u27 Z1571 27),Z2657,Z3885⟩,⟨Z909,(R u37 Z1880 37),(R u57 Z2926 57),(R Z3998 u127 127)⟩⟩,⟨⟨⟨Z290,(R Z4122 u115 115),Z290,Z290⟩,(R u7 Z1149 7),(R u12 Z2236 12),Z3488⟩,⟨(R (R u12 (R Z567 u11 11) 12) u28 28),(R u124 Z1435 124),(R (R Z2434 u107 107) u127 127),Z3733⟩,⟨Z788,(R Z1654 u128 128),(R u101 Z2729 101),Z3914⟩,⟨Z970,(R u37 Z1911 37),Z3158,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4060 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1022,Z2011,(R Z3237 u59 59)⟩,⟨⟨(R u7 Z340 7),(R Z4167 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1213,Z2332,Z3569⟩,⟨Z679,Z1535,(R u57 Z2493 57),Z3791⟩,⟨Z869,Z1752,(R u120 Z2790 120),Z3962⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1077,Z2117,Z3338⟩,⟨Z440,(R u57 Z1245 57),Z2361,Z3619⟩,⟨(R u7 Z713 7),(R u27 Z1554 27),(R Z2593 u122 122),Z3866⟩,⟨Z894,Z1844,(R Z2830 u56 56),Z3983⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4105,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1124,(R (R u43 Z2191 43) u59 59),Z3436⟩,⟨Z476,(R (R Z1336 u89 89) u122 122),Z2380,Z3707⟩,⟨Z768,(R (R Z1604 u91 91) u127 127),(R u120 Z2686 120),Z3898⟩,⟨Z914,(R u101 Z1891 101),(R u124 (R u123 Z3086 123) 124),Z4003⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4130 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1167 71),(R u124 Z2261 124),Z3509⟩,⟨(R (R u12 Z572 12) u28 28),(R Z1469 u30 30),Z2439,Z3758⟩,⟨Z804,(R Z1658 u128 128),Z2753,Z3919⟩,⟨(R Z991 u28 28),(R u101 Z1934 101),(R (R Z3183 u30 30) u58 58),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4066,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,(R u120 Z2049 120),Z3280⟩,⟨(R u71 Z362 71),(R u120 Z1221 120),Z2341,Z3575⟩,⟨Z685,Z1539,Z2548,Z3820⟩,⟨Z877,Z1758,(R u120 Z2794 120),Z3967⟩⟩,⟨⟨⟨Z88,Z4089,Z88,Z88⟩,(R Z1098 u30 30),(R Z2140 u58 58),Z3359⟩,⟨Z446,(R u57 Z1253 57),Z2367,Z3653⟩,⟨(R u71 Z733 71),(R u27 Z1559 27),Z2613,Z3875⟩,⟨Z901,Z1865,(R (R u120 Z2906 120) u128 128),Z3987⟩⟩,⟨⟨⟨Z183,Z4112,Z183,Z183⟩,Z1128,Z2223,Z3446⟩,⟨Z486,(R Z1340 u122 122),Z2385,Z3713⟩,⟨Z772,Z1615,(R u124 (R u120 Z2690 120) 124),Z3902⟩,⟨(R u27 Z919 27),(R u101 Z1898 101),(R (R u124 (R Z3104 u122 122) 124) u128 128),Z4008⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4135 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1174 71),Z2276,Z3515⟩,⟨Z609,(R (R Z1496 u89 89) u125 125),Z2458,Z3763⟩,⟨Z811,(R u101 (R u65 Z1692 65) 101),Z2770,Z3925⟩,⟨(R Z996 u28 28),(R u101 Z1939 101),(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4029 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4070,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1054,(R u120 Z2056 120),Z3321⟩,⟨(R u71 Z368 71),Z1225,Z2346,Z3589⟩,⟨Z699,Z1543,(R Z2566 u58 58),Z3830⟩,⟨Z881,(R u43 Z1773 43),Z2798,Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4093 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1109,Z2156,Z3385⟩,⟨(R u12 Z454 12),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2372,Z3663⟩,⟨(R u71 Z745 71),(R u27 Z1564 27),(R Z2619 u59 59),Z3880⟩,⟨Z905,Z1869,(R (R u120 Z2911 120) u128 128),Z3992⟩⟩,⟨⟨⟨Z261,Z4118,Z261,Z261⟩,(R u7 Z1141 7),(R u43 Z2228 43),Z3456⟩,⟨(R Z490 u76 76),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R u43 Z2394 43),Z3719⟩,⟨(R u12 Z777 12),(R (R Z1629 u28 28) u30 30),Z2700,Z3908⟩,⟨(R u27 Z935 27),(R u37 Z1906 37),(R u57 Z3112 57),Z4015⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4148 u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1187,(R u37 Z2287 37),Z3531⟩,⟨Z635,Z1527,Z2476,Z3778⟩,⟨(R u65 Z840 65),Z1726,(R Z2776 u56 56),(R Z3929 u115 115)⟩,⟨Z1010,(R u37 (R u7 Z1962 7) 37),Z3219,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1019,(R u101 (R u71 Z1997 71) 101),(R Z3233 u59 59)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4157 u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1206 u56 56),(R u101 Z2311 101),Z3564⟩,⟨Z667,Z1532,(R Z2486 u128 128),Z3786⟩,⟨Z865,Z1735,Z2784,(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4078 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1073 u69 69),(R u57 Z2074 57),Z3333⟩,⟨(R u1 Z405 1),(R u57 (R u27 Z1239 27) 57),Z2356,Z3616⟩,⟨Z704,Z1549,(R (R Z2588 u113 113) u122 122),Z3841⟩,⟨Z889,Z1840,Z2821,(R Z3979 u127 127)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4102 u127 127),(R u12 Z155 12),(R u12 Z155 12)⟩,Z1120,(R (R Z2167 u105 105) u122 122),Z3432⟩,⟨Z460,Z1326,Z2377,Z3689⟩,⟨Z761,(R u27 Z1572 27),Z2663,Z3886⟩,⟨Z910,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),Z3999⟩⟩,⟨⟨⟨Z293,(R Z4123 u115 115),Z293,Z293⟩,(R u71 Z1158 71),(R u12 Z2238 12),Z3501⟩,⟨(R (R u12 (R Z569 u11 11) 12) u28 28),(R u124 Z1438 124),Z2435,Z3746⟩,⟨Z794,(R Z1655 u128 128),(R u101 Z2736 101),Z3915⟩,⟨Z971,(R u37 Z1913 37),(R Z3179 u58 58),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4063,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,Z2029,Z3267⟩,⟨(R u7 Z341 7),(R u120 Z1215 120),Z2335,Z3570⟩,⟨Z680,Z1536,(R u57 Z2497 57),Z3792⟩,⟨Z873,Z1753,(R u120 Z2791 120),Z3964⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1080,Z2122,Z3339⟩,⟨(R u12 Z441 12),(R u57 (R u27 Z1248 27) 57),Z2362,Z3620⟩,⟨(R u7 Z714 7),Z1556,Z2600,Z3868⟩,⟨Z895,Z1855,(R (R Z2858 u115 115) u127 127),Z3984⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4107,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1125,(R (R u43 (R Z2193 u11 11) 43) u59 59),Z3437⟩,⟨Z483,(R (R Z1337 u89 89) u122 122),Z2381,Z3708⟩,⟨(R u12 Z769 12),(R (R Z1605 u91 91) u127 127),(R u124 Z2687 124),Z3899⟩,⟨Z915,(R u101 Z1892 101),(R u124 (R u123 Z3087 123) 124),Z4004⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4131 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1169 71),(R u124 Z2263 124),Z3510⟩,⟨Z599,(R Z1470 u30 30),Z2444,Z3759⟩,⟨(R Z805 u76 76),(R u37 (R u1 Z1666 1) 37),Z2758,Z3920⟩,⟨(R Z992 u28 28),(R u101 Z1936 101),(R (R Z3184 u30 30) u58 58),Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4067,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1046 u5 5),(R u120 Z2051 120),(R (R Z3289 u56 56) u60 60)⟩,⟨(R u71 Z365 71),Z1222,Z2342,Z3577⟩,⟨Z690,Z1540,(R Z2562 u58 58),Z3821⟩,⟨Z878,Z1760,(R u120 Z2795 120),Z3968⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4090,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1102 u30 30),(R Z2141 u58 58),Z3375⟩,⟨(R u12 Z451 12),Z1288,Z2368,Z3656⟩,⟨(R u71 Z736 71),(R u27 Z1560 27),(R Z2615 u59 59),Z3876⟩,⟨Z902,Z1866,(R (R u120 Z2907 120) u128 128),Z3988⟩⟩,⟨⟨⟨Z186,(R Z4113 u127 127),Z186,Z186⟩,(R u7 Z1135 7),(R u43 Z2224 43),Z3449⟩,⟨(R Z487 u76 76),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u43 Z2388 43),Z3715⟩,⟨Z774,Z1626,(R u124 (R u120 Z2691 120) 124),Z3903⟩,⟨(R u27 Z922 27),(R u101 Z1899 101),(R u57 Z3106 57),Z4010⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4138,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),(R u37 Z2278 37),Z3519⟩,⟨(R Z621 u5 5),(R Z1497 u125 125),Z2460,Z3769⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1698 65) 101),Z2771,Z3926⟩,⟨Z1004,(R u101 Z1940 101),(R (R Z3209 u122 122) u125 125),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4072,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1058,(R u120 Z2057 120),Z3322⟩,⟨(R u71 Z369 71),(R u120 Z1226 120),Z2348,Z3591⟩,⟨Z700,Z1544,(R Z2567 u58 58),Z3833⟩,⟨Z882,(R (R Z1817 u107 107) u115 115),Z2799,Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4094 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1111,Z2158,Z3386⟩,⟨(R u12 Z455 12),(R (R Z1312 u28 28) u58 58),Z2373,Z3665⟩,⟨(R u71 Z748 71),(R u27 Z1566 27),Z2647,Z3881⟩,⟨Z906,Z1870,(R u57 Z2923 57),Z3993⟩⟩,⟨⟨⟨Z264,Z4119,Z264,Z264⟩,(R u7 Z1145 7),(R u43 (R u12 Z2230 12) 43),Z3458⟩,⟨(R Z492 u76 76),(R (R u27 (R Z1367 u11 11) 27) u59 59),(R u43 Z2395 43),Z3721⟩,⟨Z778,(R Z1630 u30 30),(R u37 Z2703 37),Z3909⟩,⟨Z940,(R u37 Z1907 37),(R u57 Z3116 57),(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4151,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1193,(R u37 Z2291 37),Z3534⟩,⟨Z644,Z1528,Z2479,Z3780⟩,⟨(R u65 Z843 65),Z1728,(R Z2777 u56 56),(R Z3930 u115 115)⟩,⟨Z1013,(R u37 (R u7 Z1971 7) 37),Z3220,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1020,(R u101 (R u71 Z1999 71) 101),(R Z3234 u59 59)⟩,⟨⟨(R u7 Z335 7),(R Z4160 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1210,Z2329,Z3566⟩,⟨(R Z675 u30 30),Z1533,(R Z2487 u128 128),Z3787⟩,⟨Z866,Z1749,Z2786,Z3960⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4079,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1075 u69 69),(R u57 (R u43 Z2076 43) 57),Z3335⟩,⟨(R u65 Z418 65),(R u57 Z1242 57),Z2358,Z3617⟩,⟨Z705,Z1552,(R (R Z2589 u113 113) u122 122),Z3854⟩,⟨Z891,Z1842,Z2824,Z3980⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4103,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1121,(R (R Z2168 u105 105) u122 122),Z3433⟩,⟨Z472,Z1328,Z2378,Z3690⟩,⟨(R u12 Z764 12),Z1581,(R u124 (R u120 Z2684 120) 124),Z3892⟩,⟨Z912,(R u101 Z1889 101),(R u57 Z2928 57),Z4001⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4128,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1163 71),(R u12 Z2241 12),Z3505⟩,⟨(R (R u12 (R Z570 u11 11) 12) u28 28),(R (R Z1441 u76 76) u91 91),Z2437,Z3752⟩,⟨Z798,(R Z1656 u128 128),(R u101 Z2742 101),Z3916⟩,⟨Z973,(R u101 Z1932 101),(R (R Z3180 u30 30) u58 58),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4064 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,(R Z2034 u56 56),Z3268⟩,⟨(R u7 Z342 7),(R u120 Z1217 120),Z2336,Z3572⟩,⟨Z682,Z1537,Z2511,Z3816⟩,⟨Z875,Z1754,(R u120 Z2792 120),Z3965⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4085,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1083,Z2126,Z3341⟩,⟨(R u12 Z443 12),(R u57 (R u27 Z1250 27) 57),Z2365,Z3632⟩,⟨(R u7 Z720 7),Z1557,Z2601,Z3873⟩,⟨Z897,Z1857,(R u120 Z2888 120),Z3985⟩⟩,⟨⟨⟨Z164,Z4108,Z164,Z164⟩,Z1126,(R (R u43 (R Z2194 u11 11) 43) u59 59),Z3439⟩,⟨Z484,(R (R Z1338 u89 89) u122 122),Z2382,Z3710⟩,⟨(R u12 Z770 12),Z1606,(R u124 Z2688 124),Z3900⟩,⟨Z916,(R u101 Z1895 101),(R u124 (R u123 Z3088 123) 124),Z4005⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4133,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1171 71),(R u124 Z2266 124),Z3512⟩,⟨Z602,Z1487,Z2456,Z3760⟩,⟨(R Z806 u76 76),(R u37 (R u1 Z1677 1) 37),Z2760,Z3921⟩,⟨(R Z994 u28 28),(R u101 Z1937 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4027⟩⟩⟩,⟨⟨⟨⟨Z35,Z4068,Z35,Z35⟩,(R Z1047 u5 5),(R u120 Z2053 120),Z3317⟩,⟨(R u71 Z366 71),(R u120 Z1223 120),Z2343,Z3578⟩,⟨Z691,Z1541,(R Z2563 u58 58),Z3823⟩,⟨Z879,Z1761,Z2796,Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4091,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1106,(R Z2143 u58 58),Z3382⟩,⟨(R u12 Z452 12),(R (R Z1309 u28 28) u30 30),Z2369,Z3658⟩,⟨(R u71 Z739 71),Z1562,(R Z2616 u59 59),Z3877⟩,⟨Z903,Z1867,(R (R u120 Z2909 120) u128 128),Z3989⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4114,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u7 Z1137 7),(R u43 Z2225 43),Z3452⟩,⟨(R Z488 u76 76),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R u43 Z2389 43),Z3716⟩,⟨(R u12 Z775 12),(R (R Z1627 u28 28) u30 30),(R u120 Z2692 120),Z3904⟩,⟨(R u27 Z926 27),(R u101 Z1901 101),(R u57 Z3110 57),Z4011⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4139 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1182,(R u37 Z2281 37),Z3525⟩,⟨Z628,(R (R Z1498 u89 89) u125 125),Z2461,Z3775⟩,⟨(R u1 Z827 1),Z1712,Z2772,Z3927⟩,⟨Z1007,(R u101 Z1941 101),(R (R Z3210 u122 122) u128 128),(R Z4033 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4073,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1064,Z2059,Z3324⟩,⟨(R u71 Z370 71),(R u120 Z1227 120),Z2349,Z3613⟩,⟨Z701,Z1545,Z2579,Z3835⟩,⟨Z883,Z1818,Z2804,Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4099,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1113,Z2161,Z3388⟩,⟨(R u12 Z456 12),(R (R Z1313 u30 30) u58 58),Z2374,Z3666⟩,⟨(R u71 Z751 71),Z1568,Z2650,Z3882⟩,⟨Z907,(R u37 Z1873 37),(R u57 Z2924 57),(R Z3994 u115 115)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4120,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u7 Z1146 7),(R u43 (R u12 Z2232 12) 43),Z3469⟩,⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z1431,(R u43 Z2401 43),Z3722⟩,⟨Z782,(R Z1631 u28 28),(R u37 Z2710 37),Z3910⟩,⟨Z944,(R u37 Z1908 37),(R u57 Z3118 57),Z4018⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4152 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1194,(R u37 Z2294 37),Z3550⟩,⟨(R Z647 u69 69),Z1529,(R Z2482 u128 128),Z3782⟩,⟨(R u65 Z849 65),Z1729,(R u120 Z2780 120),Z3935⟩,⟨Z1015,(R u37 (R u7 Z1973 7) 37),Z3221,Z4053⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1723844 ok1723844)
