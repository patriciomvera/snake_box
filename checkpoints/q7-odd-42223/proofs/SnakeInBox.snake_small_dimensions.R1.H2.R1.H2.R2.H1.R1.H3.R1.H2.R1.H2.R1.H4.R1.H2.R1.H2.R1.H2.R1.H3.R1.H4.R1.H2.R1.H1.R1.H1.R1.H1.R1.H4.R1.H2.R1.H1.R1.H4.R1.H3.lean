import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s2471332 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1450033) (lf 123710025195735) (lf 123157382692916)) (node (lf 47832447000599) (lf 106115288719529) (lf 7047274569) (lf 47832447000599)) (node (lf 35736342749209) (lf 141300197728433) (lf 2056403) (lf 35736342749209)) (node (lf 127005875314855) (lf 14698569875) (lf 3277077) (lf 127005875314855))) (node (node (lf 92918464454789) (lf 12953460909) (lf 436899747296051232) (lf 1867876)) (node (lf 48930482233367) (lf 1126004373065187498) (lf 1049465172316979368) (lf 48930482233367)) (node (lf 88521223381137) (lf 15369543813) (lf 7986667575) (lf 88521223381137)) (node (lf 128104447402149) (lf 122609976533143) (lf 3285391) (lf 128104447402149))) (node (node (lf 95118293049477) (lf 1466531) (lf 15772459235) (lf 139653412798566)) (node (lf 10671595675) (lf 35738356211743) (lf 1957999) (lf 10671595675)) (node (lf 8338730055520019054755) (lf 8560262138234951729288) (lf 8188166236) (lf 8338730055520019054755)) (node (lf 15772000427) (lf 5973286937) (lf 139648178307096) (lf 15772000427))) (node (node (lf 9731940489) (lf 531458844581576742) (lf 1892455) (lf 9731940489)) (node (lf 4228128799) (lf 12819292319) (lf 17248886993) (lf 4228128799)) (node (lf 125906229469349) (lf 1712209) (lf 9445881518900173848766) (lf 125906229469349)) (node (lf 4228259887) (lf 16846151899) (lf 117659019165736) (lf 4228259887)))) (node (node (node (lf 11074084997) (lf 35737416605713) (lf 140202833862815) (lf 109963377180726)) (node (lf 118207768879251) (lf 106115288703129) (lf 7047258153) (lf 118207768879251)) (node (lf 35736342732817) (lf 9445602264933595545776) (lf 1728691) (lf 35736342732817)) (node (lf 819750800968704162) (lf 14765719762) (lf 3326247) (lf 819750800968704162))) (node (node (lf 92919001391241) (lf 11879653521) (lf 123710025179345) (lf 123158724870216)) (node (lf 88520954929289) (lf 1126004372394033306) (lf 15772442795) (lf 88520954929289)) (node (lf 123705863938193) (lf 15436677319) (lf 16577781975) (lf 123705863938193)) (node (lf 128104447385737) (lf 9076770979996205891734) (lf 3219847) (lf 128104447385737))) (node (node (lf 148437157003280) (lf 3557179428) (lf 15772442787) (lf 148437157003280)) (node (lf 981871590655615122) (lf 11732696719620923834398) (lf 16040943791) (lf 981871590655615122)) (node (lf 55528894308389) (lf 1925325) (lf 884828) (lf 55528894308389)) (node (lf 15771984035) (lf 123709622509769) (lf 105563585773596) (lf 15771984035))) (node (node (lf 14026940553) (lf 100617327796375) (lf 531485236149411878) (lf 14026940553)) (node (lf 10805829787) (lf 140200551833775) (lf 1153052362329948336) (lf 10805829787)) (node (lf 125905692565637) (lf 14027432137) (lf 141304358772929) (lf 125905692565637)) (node (lf 7449468967) (lf 9224371956933029675162) (lf 1409068) (lf 7449468967)))) (node (node (node (lf 882795696314450053) (lf 11879702701) (lf 1008928926708973726) (lf 126456051843126)) (node (lf 118209782145171) (lf 864792845495992472) (lf 128108608659625) (lf 118209782145171)) (node (lf 53330676293657) (lf 9445602263833815416992) (lf 974951) (lf 53330676293657)) (node (lf 1384489) (lf 1761367) (lf 3277119) (lf 1384489))) (node (node (lf 900803498022609028) (lf 168228903354419) (lf 141302345441441) (lf 123159664394326)) (node (lf 828750302635278472) (lf 12685058221) (lf 200118431940652) (lf 828750302635278472)) (node (lf 123708011454617) (lf 57180510822408) (lf 2056315) (lf 123708011454617)) (node (lf 8560118005452542083208) (lf 6510288983) (lf 100065759117336) (lf 8560118005452542083208))) (node (node (lf 11678236816) (lf 103366442524850) (lf 59380608049188) (lf 11678236816)) (node (lf 414348759850500108) (lf 12953575583) (lf 140203773485287) (lf 414348759850500108)) (node (lf 125905424130211) (lf 14832771277) (lf 572024230804963390) (lf 125905424130211)) (node (lf 97318390292645) (lf 15101272217) (lf 123155772080156) (lf 97318390292645))) (node (node (lf 7674638256168252833928) (lf 9076653869361651925158) (lf 8781695141208057757862) (lf 7674638256168252833928)) (node (lf 10671579287) (lf 4362584112) (lf 974899) (lf 10671579287)) (node (lf 56628003282983) (lf 14027399313) (lf 3293449) (lf 56628003282983)) (node (lf 12819243183) (lf 14832853149) (lf 125355869110316) (lf 12819243183)))) (node (node (node (lf 40134926016521) (lf 106114751766697) (lf 436900847076180048) (lf 117660629778496)) (node (lf 963870386419851410) (lf 12819194011) (lf 15638241481) (lf 963870386419851410)) (node (lf 123705863954589) (lf 15369576645) (lf 8523800663) (lf 123705863954589)) (node (lf 468396903785332744) (lf 531476438982516758) (lf 3277151) (lf 468396903785332744))) (node (node (lf 86321394720901) (lf 12148170899) (lf 9445746397716005126304) (lf 125359358771296)) (node (lf 7969822190145161576584) (lf 106115557073053) (lf 15906676941) (lf 7969822190145161576584)) (node (lf 11476967587) (lf 128107132035269) (lf 2089211) (lf 11476967587)) (node (lf 96218878664867) (lf 5973401625) (lf 117657945423896) (lf 96218878664867))) (node (node (lf 3288473609) (lf 1499191) (lf 1062977070778040484) (lf 3288473609)) (node (lf 990895282853224602) (lf 140200686117047) (lf 16040960177) (lf 990895282853224602)) (node (lf 99517413531813) (lf 13758931085) (lf 9445881521099734106334) (lf 99517413531813)) (node (lf 8707655931444491223180) (lf 14967087323) (lf 100066832859176) (lf 8707655931444491223180))) (node (node (lf 29139004497941) (lf 9076653868811560468630) (lf 1908841) (lf 29139004497941)) (node (lf 14966841503) (lf 106115691421857) (lf 2023651) (lf 14966841503)) (node (lf 100616656707747) (lf 1794259) (lf 3162383) (lf 100616656707747)) (node (lf 16040452267) (lf 1826911) (lf 105565196386356) (lf 16040452267))))) (node (node (node (node (lf 1335429) (lf 35737416622125) (lf 140202833862875) (lf 139650057355316)) (node (lf 47832447049751) (lf 106115288719513) (lf 7047274537) (lf 47832447049751)) (node (lf 53330676293663) (lf 106115288670369) (lf 2056371) (lf 53330676293663)) (node (lf 100617059360931) (lf 14564352197) (lf 3326235) (lf 100617059360931))) (node (node (lf 92919001325701) (lf 11879686289) (lf 123710025212113) (lf 1884262)) (node (lf 396334361072549908) (lf 1126004373065187482) (lf 16040960235) (lf 396334361072549908)) (node (lf 106113677893785) (lf 1026932878649892996) (lf 17114783975) (lf 106113677893785)) (node (lf 101716705222823) (lf 9076798002144061571270) (lf 3309935) (lf 101716705222823))) (node (node (lf 112710479093893) (lf 1466515) (lf 15369789603) (lf 112710479093893)) (node (lf 10537361555) (lf 69823350956087) (lf 201219084509230) (lf 10537361555)) (node (lf 1351717) (lf 8560262142083443769480) (lf 999532) (lf 1351717)) (node (lf 11745452195) (lf 15101272279) (lf 92369446043676) (lf 11745452195))) (node (node (lf 10805715085) (lf 531458844581576726) (lf 64878568865895) (lf 10805715085)) (node (lf 4228112407) (lf 17114325175) (lf 1153052362330144976) (lf 4228112407)) (node (lf 125905424130181) (lf 53331750363153) (lf 9408965512754617893054) (lf 125905424130181)) (node (lf 7449485359) (lf 14967070875) (lf 126455112319016) (lf 7449485359)))) (node (node (node (lf 13221568645) (lf 35737416572945) (lf 140202699612375) (lf 117659958689846)) (node (lf 100615985504407) (lf 101716973658265) (lf 7047028777) (lf 100615985504407)) (node (lf 53330676293661) (lf 9445602264933595545760) (lf 1126035161941164210) (lf 53330676293661)) (node (lf 1035923583082487970) (lf 14497235140) (lf 3195179) (lf 1035923583082487970))) (node (node (lf 110512261177481) (lf 12953460881) (lf 123710025113761) (lf 125357748158536)) (node (lf 119307817394327) (lf 12953559221) (lf 9224444023324234498218) (lf 119307817394327)) (node (lf 123708011454621) (lf 15436792007) (lf 16577781943) (lf 123708011454621)) (node (lf 6789194545579406164104) (lf 9076798002144061472918) (lf 85772107743256) (lf 6789194545579406164104))) (node (node (lf 1302673) (lf 3557179412) (lf 1053968771944571042) (lf 1302673)) (node (lf 1286173) (lf 11732696719070564040734) (lf 17114718439) (lf 1286173)) (node (lf 55528894341157) (lf 1925339) (lf 2089087) (lf 55528894341157)) (node (lf 1053937981860438178) (lf 123709622509721) (lf 1277980) (lf 1053937981860438178))) (node (node (lf 11879587985) (lf 105015642742935) (lf 127008828350631) (lf 11879587985)) (node (lf 10805829783) (lf 140200551833759) (lf 1153052362061512880) (lf 10805829783)) (node (lf 125906229436549) (lf 15101206733) (lf 17248821441) (lf 125906229436549)) (node (lf 7449600047) (lf 1810525) (lf 109962706092076) (lf 7449600047)))) (node (node (node (lf 1122313) (lf 106114751783081) (lf 1144037465621479582) (lf 139650191573046)) (node (lf 118209782210711) (lf 833265998702641304) (lf 15638257865) (lf 118209782210711)) (node (lf 53330676293649) (lf 13758963909) (lf 974935) (lf 53330676293649)) (node (lf 26940786663461) (lf 64877494992983) (lf 3350935) (lf 26940786663461))) (node (node (lf 900812294115631236) (lf 12282405043) (lf 9445746397716005191888) (lf 125358687682646)) (node (lf 972865490711134344) (lf 12685058205) (lf 15906726117) (lf 972865490711134344)) (node (lf 123708011454609) (lf 468422745127460872) (lf 1040507) (lf 123708011454609)) (node (lf 8560118009301034123400) (lf 53332287348761) (lf 105563317338136) (lf 8560118009301034123400))) (node (node (lf 1187857) (lf 101167217918116) (lf 6980149284) (lf 1187857)) (node (lf 88521223397517) (lf 17114341567) (lf 140203773485231) (lf 88521223397517)) (node (lf 99517413499043) (lf 15906513101) (lf 141304358985951) (lf 99517413499043)) (node (lf 130303739076749) (lf 14564270233) (lf 125354795368476) (lf 130303739076749))) (node (node (lf 10403111059) (lf 9076653869361651925142) (lf 9076843046387410583718) (lf 10403111059)) (node (lf 12819095707) (lf 4362584096) (lf 1007667) (lf 12819095707)) (node (lf 56628540153895) (lf 15101206673) (lf 3178765) (lf 56628540153895)) (node (lf 16040468655) (lf 15101305037) (lf 126455380754476) (lf 16040468655)))) (node (node (node (lf 40134926082057) (lf 97318390276241) (lf 436900847076180000) (lf 1638472)) (node (lf 1253401) (lf 16845889691) (lf 15638241449) (lf 1253401)) (node (lf 106113677910169) (lf 13490495621) (lf 8523800631) (lf 106113677910169)) (node (lf 468400752277372936) (lf 122610110881991) (lf 3318163) (lf 468400752277372936))) (node (node (lf 95117487743109) (lf 1499315) (lf 9445746397715736690848) (lf 126458870415456)) (node (lf 972878685320454280) (lf 103915996946589) (lf 15906676909) (lf 972878685320454280)) (node (lf 15235063971) (lf 128107668971721) (lf 2056427) (lf 15235063971)) (node (lf 11745468587) (lf 6510288969) (lf 123155503644696) (lf 11745468587))) (node (node (lf 5435957257) (lf 34638307680279) (lf 1044961022799544484) (lf 5435957257)) (node (lf 8117414157133615939724) (lf 140200686117039) (lf 17248936169) (lf 8117414157133615939724)) (node (lf 95119098552453) (lf 15906611405) (lf 9445881521099734106302) (lf 95119098552453)) (node (lf 8707709976289488486540) (lf 14832853203) (lf 105564391079976) (lf 8707709976289488486540))) (node (node (lf 151736094490645) (lf 106115288719541) (lf 7047274597) (lf 151736094490645)) (node (lf 8191210140627843104918) (lf 141300197744829) (lf 2023635) (lf 8191210140627843104918)) (node (lf 127004935774371) (lf 1728659) (lf 3211535) (lf 127004935774371)) (node (lf 12819226791) (lf 69825498701911) (lf 1474612) (lf 12819226791))))) (node (node (node (node (lf 1335443) (lf 35737416622121) (lf 140202833862871) (lf 105565330604086)) (node (lf 87421443301523) (lf 101717107875993) (lf 57731273269289) (lf 87421443301523)) (node (lf 35736342732825) (lf 141300197695649) (lf 1859795) (lf 35736342732825)) (node (lf 127005875298467) (lf 14832787653) (lf 3178785) (lf 127005875298467))) (node (node (lf 110511187370117) (lf 106114751733905) (lf 141302345490653) (lf 2080894)) (node (lf 396334361072549896) (lf 1126004373065121946) (lf 15906726059) (lf 396334361072549896)) (node (lf 123705863938201) (lf 127008023060679) (lf 17114783959) (lf 123705863938201)) (node (lf 97318121824393) (lf 8191327264458147414166) (lf 3342703) (lf 97318121824393))) (node (node (lf 112711552966797) (lf 1482805) (lf 15772475619) (lf 112711552966797)) (node (lf 14698127515) (lf 69823350956079) (lf 16040943847) (lf 14698127515)) (node (lf 29140078370853) (lf 8560262142083443753096) (lf 999516) (lf 29140078370853)) (node (lf 129204361715875) (lf 14564384969) (lf 94568469331996) (lf 129204361715875))) (node (node (lf 10805715081) (lf 531454995955236886) (lf 531485236149411878) (lf 10805715081)) (node (lf 6375596055) (lf 17114325167) (lf 1153052362330144944) (lf 6375596055)) (node (lf 99517413499013) (lf 184723389874192) (lf 17249067233) (lf 99517413499013)) (node (lf 4228243499) (lf 14698569883) (lf 139649252048936) (lf 4228243499)))) (node (node (node (lf 13221601413) (lf 11215841098488869093392) (lf 140202699579551) (lf 123157516910646)) (node (lf 118209782161559) (lf 106115288604825) (lf 15638257893) (lf 118209782161559)) (node (lf 35736342700049) (lf 9445602264933595480224) (lf 2023543) (lf 35736342700049)) (node (lf 1035927981531660455) (lf 14765670596) (lf 3178801) (lf 1035927981531660455))) (node (node (lf 110512261243017) (lf 1466419) (lf 141302345474209) (lf 126457259802696)) (node (lf 119307280507017) (lf 12953559213) (lf 1941613) (lf 119307280507017)) (node (lf 106113677861009) (lf 57180510879817) (lf 16577650871) (lf 106113677861009)) (node (lf 8560118009301034123428) (lf 9076798001593970114710) (lf 92369177608216) (lf 8560118009301034123428))) (node (node (lf 1433745) (lf 3557064724) (lf 1876069) (lf 1433745)) (node (lf 51129505521685) (lf 12953575607) (lf 16040911023) (lf 51129505521685)) (node (lf 95119098552483) (lf 15705260236) (lf 572024230805094494) (lf 95119098552483)) (node (lf 1417261) (lf 119311441666201) (lf 109961632350236) (lf 1417261))) (node (node (lf 14027071633) (lf 135802505322647) (lf 9076870068535266394310) (lf 14027071633)) (node (lf 12819112095) (lf 9371810785588483047582) (lf 1153051262549885104) (lf 12819112095)) (node (lf 6641602578041397330052) (lf 14027432081) (lf 141304291655872) (lf 6641602578041397330052)) (node (lf 11879702699) (lf 6510321693) (lf 117659287601196) (lf 11879702699)))) (node (node (node (lf 22541666230281) (lf 11879702697) (lf 1144036915530088606) (lf 1572928)) (node (lf 819742003801809042) (lf 864792845495894168) (lf 15638257833) (lf 819742003801809042)) (node (lf 87046200935750735069642768) (lf 125907840344261) (lf 974903) (lf 87046200935750735069642768)) (node (lf 22542605918217) (lf 531476438982516758) (lf 3178833) (lf 22542605918217))) (node (node (lf 147336437301261) (lf 1482931) (lf 8302034753247350751392) (lf 126458199326806)) (node (lf 972878685320454294) (lf 12684992669) (lf 15906726061) (lf 972878685320454294)) (node (lf 7084274890716363292816) (lf 119310502125765) (lf 17114816747) (lf 7084274890716363292816)) (node (lf 8560118009301034107016) (lf 5973401673) (lf 1245208) (lf 8560118009301034107016))) (node (node (lf 3288473613) (lf 103366241173668) (lf 125909316706469) (lf 3288473613)) (node (lf 121506840682651) (lf 106115691372719) (lf 140203773452463) (lf 121506840682651)) (node (lf 125905692565667) (lf 14832738501) (lf 140204578693311) (lf 125905692565667)) (node (lf 6936768500368374268044) (lf 123709622395033) (lf 126454307012636) (lf 6936768500368374268044))) (node (node (lf 12013723795) (lf 9076626847213796245654) (lf 9076870068535266164902) (lf 12013723795)) (node (lf 14966579355) (lf 4362469408) (lf 8188248114) (lf 14966579355)) (node (lf 1324087980348211239) (lf 1008921229187940496) (lf 3195149) (lf 1324087980348211239)) (node (lf 11745452199) (lf 15101304989) (lf 139649520484396) (lf 11745452199)))) (node (node (node (lf 1188972293469110281) (lf 11879686313) (lf 436900847076114464) (lf 1753174)) (node (lf 18143619768341) (lf 12013887643) (lf 128108474212521) (lf 18143619768341)) (node (lf 123705863954585) (lf 15369609413) (lf 7986798679) (lf 123705863954585)) (node (lf 468400752277356552) (lf 122610110881943) (lf 3342687) (lf 468400752277356552))) (node (node (lf 95118293082253) (lf 12282388643) (lf 9445746396616225063072) (lf 126459138850916)) (node (lf 1269787) (lf 1564735) (lf 15906480301) (lf 1269787)) (node (lf 11476983971) (lf 8560262142083443769540) (lf 2056411) (lf 11476983971)) (node (lf 11611234467) (lf 53332287234073) (lf 125354526933016) (lf 11611234467))) (node (node (lf 5436088337) (lf 34638307581975) (lf 1062975421309026468) (lf 5436088337)) (node (lf 990895282651873420) (lf 140200686117023) (lf 16040927441) (lf 990895282651873420)) (node (lf 125905692598437) (lf 14832738445) (lf 9445881521099733975230) (lf 125905692598437)) (node (lf 8707709976289488437388) (lf 16846135515) (lf 1376296) (lf 8707709976289488437388))) (node (node (lf 1237015) (lf 101717107974313) (lf 57731273498697) (lf 1237015)) (node (lf 1318945) (lf 106115691389089) (lf 2023603) (lf 1318945)) (node (lf 100617059377319) (lf 14698602707) (lf 3260687) (lf 100617059377319)) (node (lf 16040452263) (lf 53332690001951) (lf 109963242962996) (lf 16040452263))))) (node (node (node (node (lf 10872832132) (lf 35737416605737) (lf 123710025162911) (lf 1490998)) (node (lf 100615582834835) (lf 106115288703145) (lf 7047258185) (lf 100615582834835)) (node (lf 53328528777241) (lf 7121298999747529801888) (lf 1859763) (lf 53328528777241)) (node (lf 127005875364007) (lf 120960776290500) (lf 3309863) (lf 127005875364007))) (node (node (lf 110512261111941) (lf 12953460905) (lf 123710025212065) (lf 117661166649416)) (node (lf 396334361072533512) (lf 1126003272882405530) (lf 16040943787) (lf 396334361072533512)) (node (lf 106113677893777) (lf 14362935495) (lf 17114783927) (lf 106113677893777)) (node (lf 128104984289445) (lf 9076798002144061571222) (lf 3187075) (lf 128104984289445))) (node (node (lf 918828891648401540) (lf 29140480991253) (lf 15504007331) (lf 918828891648401540)) (node (lf 10671579283) (lf 69823350956063) (lf 17114718443) (lf 10671579283)) (node (lf 55528357437477) (lf 1794253) (lf 8188166236) (lf 55528357437477)) (node (lf 15772016811) (lf 14564384921) (lf 100066027552796) (lf 15772016811))) (node (node (lf 11879456905) (lf 531458844581478422) (lf 64878166204454) (lf 11879456905)) (node (lf 6375858207) (lf 17114325151) (lf 1071986469257216176) (lf 6375858207)) (node (lf 125906229502117) (lf 184724396580880) (lf 17249067201) (lf 125906229502117)) (node (lf 4228243495) (lf 16846119067) (lf 100067101294636) (lf 4228243495)))) (node (node (node (lf 13221798021) (lf 106114751783085) (lf 1144037465621479638) (lf 125356540198966)) (node (lf 100615985488019) (lf 864792845495992488) (lf 128108608659657) (lf 100615985488019)) (node (lf 53328528744465) (lf 9445602264933327044768) (lf 1040503) (lf 53328528744465)) (node (lf 1035927981531652258) (lf 14765719748) (lf 3195187) (lf 1035927981531652258))) (node (node (lf 756688309946753156) (lf 3691421747) (lf 123709622460577) (lf 139651399532616)) (node (lf 119309428007063) (lf 12953559197) (lf 7315693613) (lf 119309428007063)) (node (lf 123705863905425) (lf 48383880929288) (lf 1144050110474928310) (lf 123705863905425)) (node (lf 8560081976655523119240) (lf 1777753) (lf 98966247473176) (lf 8560081976655523119240))) (node (node (lf 1433759) (lf 846777897163571364) (lf 7248609381) (lf 1433759)) (node (lf 414348759850500116) (lf 12953575599) (lf 17114718383) (lf 414348759850500116)) (node (lf 99517145063587) (lf 14027432133) (lf 572024230805094462) (lf 99517145063587)) (node (lf 216197523944275980) (lf 15101272265) (lf 117658213859356) (lf 216197523944275980))) (node (node (lf 14027202705) (lf 7010591510958326464662) (lf 9076870068535266394278) (lf 14027202705)) (node (lf 14966595743) (lf 1581121) (lf 1007735) (lf 14966595743)) (node (lf 1368103) (lf 15101206729) (lf 3211529) (lf 1368103)) (node (lf 11879702695) (lf 15101305051) (lf 123156845821996) (lf 11879702695)))) (node (node (node (lf 40133852274697) (lf 12953460911) (lf 1843297) (lf 109964048269376)) (node (lf 963857191877664914) (lf 864792845361676440) (lf 128108608430249) (lf 963857191877664914)) (node (lf 106113677910173) (lf 112713432342661) (lf 8523800679) (lf 106113677910173)) (node (lf 468400752277372964) (lf 64877092331542) (lf 3293521) (lf 468400752277372964))) (node (node (lf 147337511043085) (lf 12148170915) (lf 9445746397716005191840) (lf 139652339056726)) (node (lf 972878684850667656) (lf 106115557138605) (lf 130307900350637) (lf 972878684850667656)) (node (lf 11208532131) (lf 114912455614601) (lf 17114816731) (lf 11208532131)) (node (lf 19998818347) (lf 48934106505241) (lf 109961363914776) (lf 19998818347))) (node (node (lf 2214731785) (lf 103366442524836) (lf 1062977070778040516) (lf 2214731785)) (node (lf 990879889489084556) (lf 106115691372703) (lf 1144045712696983726) (lf 990879889489084556)) (node (lf 125906229436579) (lf 15906480325) (lf 140203773386943) (lf 125906229436579)) (node (lf 8707709976289488486564) (lf 1008925627905540248) (lf 98967321215016) (lf 8707709976289488486564))) (node (node (lf 945853788618670227) (lf 9076653869361651826838) (lf 9076870067985174806694) (lf 945853788618670227)) (node (lf 14966579351) (lf 106115691421873) (lf 2056439) (lf 14966579351)) (node (lf 96218610196643) (lf 1761491) (lf 3260685) (lf 96218610196643)) (node (lf 12819226795) (lf 14832738461) (lf 100067638165556) (lf 12819226795)))) (node (node (node (lf 1188989885655154697) (lf 106114751766673) (lf 436900846807679008) (lf 1835104)) (node (lf 13745439023113) (lf 855787295240175770) (lf 15638012073) (lf 13745439023113)) (node (lf 123708011454623) (lf 13758931077) (lf 7986798647) (lf 123708011454623)) (node (lf 92919941079177) (lf 119311441649815) (lf 3195245) (lf 92919941079177))) (node (node (lf 112710479126669) (lf 12282388627) (lf 15504023779) (lf 139653278580836)) (node (lf 18924945435) (lf 35738356211759) (lf 130307497500845) (lf 18924945435)) (node (lf 15235113123) (lf 8560226109437932765320) (lf 8255283293) (lf 15235113123)) (node (lf 129204227498147) (lf 6510288921) (lf 126454038577176) (lf 129204227498147))) (node (node (lf 5436219409) (lf 279253416822489110) (lf 1062977070777794724) (lf 5436219409)) (node (lf 990895282853224588) (lf 12819292335) (lf 16040927409) (lf 990895282853224588)) (node (lf 99517145063557) (lf 8707854109071898083468) (lf 9445881521099197104318) (lf 99517145063557)) (node (lf 3288719399) (lf 14967070931) (lf 109962437656616) (lf 3288719399))) (node (node (lf 47830836387863) (lf 101717107974297) (lf 57731273498665) (lf 47830836387863)) (node (lf 35736342749213) (lf 141300197744817) (lf 2056419) (lf 35736342749213)) (node (lf 127005338443943) (lf 14430134419) (lf 3293455) (lf 127005338443943)) (node (lf 16040583343) (lf 1576329145188270110) (lf 117659824472116) (lf 16040583343))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16e2321c319070d 0xe5a322c3b1077e 0x191e29080810766 0x192624a81810365) (w 0x192e0a7815f000d 0x193615a829903b5 0x8342bc85a70b19 0x8a4275420d8092)) (q (w 0x12b42a1458d86e6 0x1946117824a8c9f 0x13b209dc13b0895 0x126c11481b500d2) (w 0x19560a384508ca7 0xbca1c0c3810a15 0xdcc21c46578216 0x196e08882f28cb3))) (q (q (w 0x116232ec1490491 0x59c22c465f8976 0x5cc13046618976 0x19961f583888cc7) (w 0x922333c13d031d 0x51412446698296 0x17ac15c85cc8cd7 0x19b61f6841a8b9b)) (q (w 0x6ba337c03d03b9 0xfac2a4467180d2 0x95233ac4ad0ce7 0x4c05246778566) (w 0x19ee241862c8cf3 0xe8a33ec37b0711 0xee4313467f86ee 0x1a0e1bb83a68d03)))) (q (q (q (w 0x252342c3fb0835 0x11ba04ac0f100e6 0xea2343c43f0922 0xe0c22d468986ee) (w 0x3d406443838a0a 0x1a3611384ea8d17 0x176e144828b0bb5 0x18aa347c3d3016d)) (q (w 0x1da348c5df0936 0x11ec229469386f6 0x162e2d4858a8d2b 0xe2a34bc525074d) (w 0xde41c446998a0a 0x1a760a7824e8d37 0x6ca34fc21300a1 0x9ba350c21302fa))) (q (q (w 0x3b402846a385aa 0x9ba0f8c1f10d4b 0x9da353c179047a 0x1a8c16a86a989fa) (w 0xb4402846a382fa 0x1454117826085a3 0xb64293855a8d57 0x5e411e82748d5b)) (q (w 0x1ac618c845a8d5f 0x9cc359c4f70545 0x14cc25785428d6b 0xc9429483a88d6f) (w 0x56410e81b48d73 0x1af625684e68d77 0x115a0a9c15304a9 0x7dc02846bf887e))))) (q (q (q (q (w 0x90c12080068d83 0x1b160be80508d87 0x6d2363c2cd04e5 0x142364c1b3026e) (w 0xe22365c2db05ba 0x6dc0e746cd8a0a 0x1b3e1718272836f 0xa8c15380ed0d81)) (q (w 0x1542368c0e90d83 0xb3c16846d387f6 0xb461bb8388859f 0x157236ac1bd054d) (w 0x14236bc4050a4a 0x94a36cc2e505ce 0xb7c15046db82c2 0x1b7e15882a28dbb))) (q (q (w 0x1b72370c31908ad 0xb8415146dd8376 0x1b8e36e80510182 0x13aa372c4f30a89) (w 0xcb2373c4cf042a 0x104a02dc33100b6 0x5d2374c0f507c6 0x14cc2a14195832a)) (q (w 0xcac24b83268dd7 0x1ac0f980508ddb 0x8ac10b805083e7 0x9418d83408ddf) (w 0x12cc2208456804b 0x1bce10a80508de3 0xe8a37ac08b00a1 0x11b237bc40106fa)))) (q (q (q (w 0x116a37cc4c5088a 0x116a37dc1630642 0x1bf621f8319091e 0x14237fc31d070d) (w 0x16842c8470180d6 0x12416587038afa 0xaac11a824e8e0b 0x894146830e8e0f)) (q (w 0xb341514709825a 0x147c331470b8476 0x1c3604682748cc7 0x140418983c5070d) (w 0x1c4602281dc8e1f 0x1172389c16f08cd 0x5e41384715863a 0x2a605481aa8e2f))) (q (q (w 0x9ca38cc49108b1 0x190238dc08d050a 0x6c05346418a22 0x9c238fc1070e3b) (w 0x2341394721857a 0x1c9608282f28e47 0x9d2393c5150c25 0x123422c47298122)) (q (w 0x584143824e8e57 0x1cbe08582f48e5b 0xbd2398c18104e1 0x15ec0244733840e) (w 0xef61de871e8af7 0x14238fc4c109d1 0x98a39ac21f041e 0x92239bc0810a42)))))) (q (q (q (q (q (w 0x13cc2a34739845e 0x1cee27b82708a8f 0x1cf612985090715 0x1cfe1c5850904a9) (w 0x9d413981fb0d49 0x1d061b183328d4b 0x1d0e1bb83c50711 0x1d1611a82b104a9)) (q (w 0x95a3a3c4a309d5 0xfb42a24749850e 0xe3c1bb83d68e97 0xa04351474d871a) (w 0x148c265846c8d47 0xf409080de8e9f 0x1d4e29985508ea3 0x92a253c4a70395))) (q (q (w 0x89c18747558dca 0x1d3e21f874e8eaf 0x115a3acc5330a89 0x1b94335475b8932) (w 0x1d7637282488cd7 0x1d7e0bf84d508dd 0x157a3b0c3eb0eb9 0x1c22afc56109ee)) (q (w 0xbac02840718052 0x89434f42eb85d2 0x1a7e0a287388ac3 0x178a33dc67b0bbd) (w 0x19ee33d848b0902 0x171a2a3c5470491 0xb540284763855e 0xd4419e476585ae)))) (q (q (q (w 0x143c320435186aa 0xf6c1ec83a28c83 0xaf4260854e87b7 0xd6c251834c8ecf) (w 0x1b12251c4eb09da 0x1b1613982710116 0x116a3b4c3eb0eb1 0x2241d3476b8016)) (q (w 0x1dbe00983428edb 0x13aa3b8c22f0cb9 0xc323b9c4930996 0x1dde156877585a6) (w 0x182a3bcc4bd09d1 0x17c23bdc5130a2a 0x143c39345f18292 0xa94281829e8e4f))) (q (q (w 0x97612e8396853f 0x122152c5a10af9 0xeaa164c2c90e06 0x117a1d2c3a509f6) (w 0x16121d5c4bb02ba 0x15f602485790b4e 0x13f412084a70ab5 0x1bbc060829f0546)) (q (w 0xb4c15782170ace 0x161615787750a72 0x16f2381c4bb08bd 0xa822dec5ad0292) (w 0x8ec3bac53b0382 0x1dfe04683a48efb 0x76a3c0c3eb0a89 0x15721aec35b06ba))))) (q (q (q (q (w 0x2ea1eec3dd07b2 0xfe42a847838052 0x1e160df81408aa3 0xa823c3c53b0541) (w 0x8440284789837a 0xf2421942118446 0x9ca3c5c40506de 0x14cc2a0478d8122)) (q (w 0x1e3e27f846e8a83 0x7c23c8c4430281 0x6fc0eb406b80d6 0x6660b9819883e3) (w 0x1dda3c9c0210355 0xa9402447778ace 0x14a4192846c854b 0x1e5e20284368f2b))) (q (q (w 0x1e6616c8567061d 0x199a253c1f9094d 0xa04350466783ea 0x1b7611d86dc8d43) (w 0x923cdc47b08a1 0x148c3af402587a6 0x1dde11087768ebf 0x1b8a35ac23b0d69)) (q (w 0xa1436246e38476 0x16163bb85848d8b 0x1222bcc5790091 0x163c11840498afe) (w 0x15e62d385788463 0x167a2bac5a90ae9 0x16a4118457f8b52 0x15de2d085768463)))) (q (q (q (w 0x165a2b8c59b0ae1 0x166c024458f8b36 0x160e2c985828093 0x1b8a2c4c5930b11) (w 0x159c2c24593856a 0x165e25a834c8b0b 0x11c623884f908e9 0x174a23ac22f04c5)) (q (w 0xe322cdc5c30292 0x14041c5459f8a12 0x169e12082a68b43 0xdec04280c700ed) (w 0x90c34940858486 0x174e27e86b28b53 0xd5e1ad83570719 0xd740ed83590719))) (q (q (w 0x1104285435d86ae 0xe9c29483288d67 0xeec2db43a5874a 0xf0431446e3877e) (w 0x16e22ddc6e30b76 0x16da3bbc3b50782 0x16c2340c7770d02 0xfa23bbc6090782)) (q (w 0xefc2d8479d8a7a 0x1dd41a6479f8c1a 0x1e1c1a647758486 0x6f40c547a1837a) (w 0x9cc27b852b0542 0xc1a3d1c23b04de 0x1e8a3d2c219051a 0xc1c10787350116))))))) (q (q (q (q (q (q (w 0xb3415682830f4a 0x19be15a866e841f 0x2623d1c5010711 0x33a3d2c0f100e6) (w 0x11b2067c3ed0216 0xbc2268c52309a2 0x160c2ce47a7840e 0x167628c86d28b07)) (q (w 0x174608881050ba1 0x17c2369c1450499 0x123c22b45f1828a 0xc543ad47a9862a) (w 0x163e2c78586862b 0x1bba3adc16f08c9 0x8cc14a47ab85ae 0x9423d6c25504ae))) (q (q (w 0x28a3d7c23304f6 0x14542fb40a381c6 0x1ece08882f48f63 0x1172080c10105e5) (w 0x1eac18547b58886 0x142a3d5c27b0622 0x6c19947b786fa 0x1eee00d83308f73)) (q (w 0x1ef631c85650c7d 0x1efe105810d05e9 0x14ac223818508dd 0x81416282f08f83) (w 0x1f0e10387b2858b 0x1f1626385350ab1 0x18c2330c43f0cc1 0x1ae23e3c629064a)))) (q (q (q (w 0x1a3e4c09106fe 0x12bc32a47cb82d6 0x88415b83108f9b 0x14641fd854c8f9f) (w 0x1f46202867e8a9b 0x1f4e18c869908b5 0x1de6111836d0ef1 0x1a3eac08104cd)) (q (w 0x5023ebc23d047e 0x23434447d98392 0x9fc13a47db8a5a 0x61c37a47dd8466) (w 0xa0c3b2827104e6 0x16841aa87a2830f 0x1c860b787208b43 0x1bca363c23b0d8d))) (q (q (w 0x30c15142298452 0x9043c446f38486 0xda61b4835e8f13 0x1f7e160810305e5) (w 0x1d223f0c3d30715 0x14241c447e382c2 0x1f9e21f84728fcb 0x2da1dec0790779)) (q (w 0xd23f4c38b0016 0x9522b9c5790ae6 0xfe433f47eb8286 0x1fbe083866c8fdb) (w 0x1d6a3f8c319071d 0x44c17a47f38982 0x64c12447f58416 0x13ec1c5419384c2))))) (q (q (q (q (w 0x10fc221818e8fef 0x8bc0c982f08ff3 0x1fee04080a48327 0x147c04083b7072d) (w 0x199633285448ffb 0x156a3ffc21d09c9 0x132c291855901f2 0x10142b285589003)) (q (w 0x1f6e19287da9007 0x1423a7c48d0e9d 0x8743884805822e 0x1314222846e8e23) (w 0x89c14381ac900f 0x131422287949013 0x201609388049017 0x2da330c48d0cc1))) (q (q (w 0x2e2406c0bb01d6 0x1d72407c2850116 0x14ac0c3481187da 0x9242798542830f) (w 0x20560a584af1027 0x1d561f680790ea9 0x23429683c70d11 0x1a3e043868e902f)) (q (w 0x1d94028808b04ed 0x9de14682250426 0x19a240cc5010719 0x52c228481b845e) (w 0xadc14a481d895e 0x1cfa40fc25504a6 0x5142ec473f8636 0xa2412848218bce)))) (q (q (q (w 0x14dc29287b69047 0x7dc0fd81408f6f 0x7ee354826e83ef 0x1a137c2350dbd) (w 0x1b7e0b186a982a2 0x1d2a394c23f0e51 0x19c0d848258a66 0x8f40034827835a)) (q (w 0x8f40c282749053 0x20b607880969057 0x9ca417c02d0369 0x8fc3b28051011e) (w 0xb6c267855a9063 0x20d616683089067 0xd0220cc3610831 0xacc1284837864a))) (q (q (w 0x1a7611b869c9073 0x9c41dc1630369 0x1ce039882c907b 0xe32416c18104e9) (w 0x1c5a41fc6fb0a0a 0x56c0da4717847a 0x210e10d80211083 0x21160d680090365)) (q (w 0x211e08383ed0841 0xc8a424c23904a5 0x212e1c5838906aa 0x21361fb83f10699) (w 0x1bec190883f0882 0x192c2848252907f 0xae42f3484f86f6 0xb6c40248518b8e)))))) (q (q (q (q (q (w 0xe4a429c3110612 0x11f4233485587f6 0xd8c089842090af 0xdfc04883ac8227) (w 0x111c0bd846e86c7 0x5f416f827090b3 0xc40d842df8476 0xc43504827904e)) (q (w 0x240d6485b809a 0x1a840be821310b6 0x1f9e24887e690b7 0x1e4a42ec52d00e5) (w 0x8ec138479382b6 0x14ac3f3485f859a 0x13e422c47e78302 0x11f623e845090c3))) (q (q (w 0x218e1f783f30699 0xa9a432c3190715 0x19401948678382 0x2036406809890d3) (w 0x7c2435c15f04a5 0x111426841f182aa 0x202e249880a89a3 0x1ca21b1c52d06c5)) (q (w 0x12c36847298a5a 0xc5625c83148da3 0x1f623d4c43f0f51 0x10fc39547d98482) (w 0x200e29288028e57 0x20f2419c5671065 0x86c3c9483d893a 0x7c625b81f08437)))) (q (q (q (w 0x216a388c4bd0e21 0x9043d047938502 0x216e28e83968f43 0x21523eac5210fa9) (w 0x11243ec486d8a32 0xa3401480b08fb3 0xc641e9869890df 0x115a439c6e110e3)) (q (w 0x141422b48758d32 0x1e76062879c90ef 0x70425a84c50955 0x4562be811490f3) (w 0x1f322bec28304e5 0xdfc3b6447f88fe 0xe406f476d880a 0x12943c3487b824e))) (q (q (w 0x17642448654894b 0x14942084655850e 0xa8a3c3c8330abe 0x116243ec53d018a) (w 0x14ec2d3487f8966 0x22063ac86128b4f 0x1bcc15081c9000d 0xb3c0e3829e9107)) (q (w 0x221e3b48612910b 0x161444348898ace 0xce43dc8608910f 0x1b2a19cc36108f2) (w 0x1b2e188830b0456 0x132429a82db0f0d 0x221c08b88051102 0xfd442683f107d6))))) (q (q (q (q (w 0x1242d148819112 0x43c00a80a48093 0x43e02081dc802b 0x214c36581170ddd) (w 0x30406c45a38ace 0x167c15046cb9102 0x34167853b038e 0x71e028888101be)) (q (w 0x71c1a683e50719 0x220406f800d01b2 0x220406f80470d96 0x1b2e0ab8254838f) (w 0x9040e188190541 0x3040618051000e 0x10c1ac80d9059e 0x10e0e3888101be))) (q (q (w 0x142a0e3c4ad0dd5 0x13041bb854f0a1a 0x183c25684410956 0x167430586b70a86) (w 0xaf43a9459d8a66 0x15ac32c830d07f2 0x16741a646598456 0xaf406282990536)) (q (w 0xd3429d88828533 0x1b0c14c859d818a 0xfc306888110f6 0x22042f380d901be) (w 0x1c9c32c403f8086 0x152c0218881007e 0xfc2c28612807f 0x10e25e8596807f)))) (q (q (q (w 0xf406d864d018a 0xfc1108881059e 0x165e361859c8533 0x37c022804101b2) (w 0xfe440803f0532 0x34c021c04303b5 0xa660dd829f018a 0x13f441986eb0c25)) (q (w 0x1296256853b094a 0x11ec27584cd0c21 0x19542fb459d88f2 0x1676182859d103a) (w 0x16742d186b70c25 0xd3425c83530c1e 0xa642f384ad094a 0x31440281170dde))) (q (q (w 0x126443b44a5807e 0x165a2cec38d0e9a 0x183c2ce831d0642 0x8d41284597902a) (w 0x22042cb85f70b47 0xa642f3812b0246 0xfc40281170dde 0x14e43c3464d894a)) (q (w 0xcec3a64655899e 0x13a42728339071e 0xeb219cc79f0b62 0x140427b870f0652) (w 0x15341a682a10c16 0x130426481f9099a 0xa1c11a85d90672 0x179c30685970bee)))))))) (q (q (q (q (q (q (q (w 0x48c04a86ef0532 0x195430985330dd2 0x45c0958805018a 0x129401f864d060a) (w 0xd4c27241f99102 0x14e4419433b89d6 0x374006859e894b 0x132636086f3000e)) (q (w 0x2074149849b0c1d 0xce227bc479048a 0x17dc14385d906ae 0x14f41a6833b09ee) (w 0x220418284c90a02 0x22142f3812b0246 0xa7c0e184a7024e 0x7e408b86ef0532))) (q (q (w 0x11a182c03f100a 0x12b42ce831d001a 0x37440a86eb0c1e 0x184c18285a30bee) (w 0x179c0fc85d3094a 0x49c40288810532 0x4ac09181170dde 0x140c4194047807e)) (q (w 0x49c167804683f3 0x1b0c36a403f807e 0x11e15a80c50a7a 0x150a00cc0190e81) (w 0xfdc1c3429989de 0x12fc1a643058626 0x7fc0e984aa8673 0x3cc2c982ed03ee)))) (q (q (q (w 0x1b6422485a70a76 0x11401e834d059e 0xc02382b50482 0x12dc19c41d3837a) (w 0x169c1fb834c83ef 0xc02382b501b6 0x12fc38a40db837a 0x84402142ed82aa)) (q (w 0x3cc0e98003008e 0x6f415a82a1054e 0x1ac02143398482 0xc02381bd03a6) (w 0xa6c19c4043856a 0x10e0e9804301b6 0x140415a821106b9 0x12b40a1845081b7))) (q (q (w 0x1e820e9c1db03aa 0x1e24001804701b6 0xad4021829f0182 0x14540c94043837a) (w 0x19e033802e808f 0x36e13384f104bd 0x208a127c27d049d 0x12bc3cd425f846a)) (q (w 0xa6e0ac874884cf 0x36a087c15b021d 0x59c3a240db82e6 0xd7627785448673) (w 0x9421c3c52d0e45 0x9d2252c23304fe 0x9fc12944c9810e 0xdec00344f78466))))) (q (q (q (q (w 0x165e0ab816b0a9b 0x7ea2cec3770715 0xc8a2d3c27110ba 0x8ec38d45e7801e) (w 0xf1432146138a5a 0x111429d88788c9b 0xf861f0850a8cab 0x1966034806f0365)) (q (w 0x10fc36f86fb104d 0xc5c41b46d58922 0x12ec3704027804e 0xddc3264317887e) (w 0x57421f865e8c9b 0x1b6632383fe8cbf 0x117236fc243000d 0x19921c2c505070a))) (q (q (w 0xaf417946e989de 0x1c5628786248e1f 0x1c6e1bb83c30dd1 0x1b82391c3270e9d) (w 0x13bc247843f0c9e 0xddc1e2838a891f 0x144418c848f0c6a 0x8ec28547418a26)) (q (w 0x1c190838c8e93 0x1d36304823d047e 0xd323c3c48b0f75 0x1e861c6879f863a) (w 0x1d3428587b70a6a 0xefc28a850d0f0e 0xfac1ae474d86ee 0x1d0421f87230e9a)))) (q (q (q (w 0xd743c3862c86bb 0xd761df85110e82 0x1caa316c5390e91 0x92414c8143095a) (w 0xd761ae87148e47 0x10fc316c3770c59 0xd7431d860d0c62 0x144c28887150a1a)) (q (w 0x524310435d8a2a 0x18e23a0c4f10492 0xd743a0474d8cba 0x1c8e278872286bb) (w 0x19a1aec35d0bb9 0x19e37e87730012 0xcf4033859d0655 0xc641b78499068a))) (q (q (w 0x1d3c31a4067879e 0x19743194741864e 0x159427880670e9f 0x1e0421940678a26) (w 0xdbc03384050792 0x1d3a033c4ef0aca 0x144c28884f10e82 0x1c5404d80670e36)) (q (w 0xfcc219406786ba 0x1b3e11d86ce8793 0xbac1a683730791 0x200c2af85350a6e) (w 0x178c1e185650996 0x101428a85d90a22 0x1c5428980670bc2 0x132c401406786ba)))))) (q (q (q (q (q (w 0xc7425f845e86bb 0x12fe221850a8793 0x1ab62b384cb0d59 0x175631d87550ba9) (w 0x18f431dc4f10cb9 0x166e2cd82488ee7 0x114a3c0c3210715 0x1eee24487b78292)) (q (w 0x9e240cc53d0f3d 0xf14182470f8e1e 0x1e7c22d430586ee 0xe2419a838c9047) (w 0x11bc1938505109a 0x1254265880708e2 0x18c40c087550b9e 0x1c54033850d0ef6))) (q (q (w 0x9c1a643358a26 0x13442058447000e 0xc9424b83a308e6 0x6041bb83c50f92) (w 0x1ba41cf870e804f 0xe7e1bb850d0222 0x50c0d780130661 0x20742f7821d0492)) (q (w 0xe7c3148639090e 0x11c42dd8507087e 0x14340c0802708de 0x125419a809b09e2) (w 0x4e38a84cb00ce 0x202c3ca884d0d99 0x4c3034027878a 0xf1443240138a2a)))) (q (q (q (w 0x4c311439f86ee 0x1f5a009c6150a22 0x1f5a2f7c181108a 0xfac0d5859f0016) (w 0x158412485450286 0xa040fd82710126 0x13c4286818105b2 0x1612314c06709de)) (q (w 0x124421f875f100a 0x1824243881c8b0b 0x132c01f802710a2 0x171c2c2860f092a) (w 0x1c5403387550c52 0x9e28a83350026 0xa0413885030d59 0x9c306818105b2))) (q (q (w 0x1c54033850d0a2a 0x144c31a40278026 0x1e4c40243358a22 0xe7c11387990936) (w 0xcd438a809b0baa 0x4c28a86110502 0x1616013851100ce 0xc2415c86690be5)) (q (w 0x18f42ea8567044e 0x184416c82810b0a 0x4c01385110a2a 0x4e38a806709e2) (w 0x18dc013c3770dd1 0x18dc00983c30a26 0x1422c2c50f0a26 0xdbc400858d0dce))))) (q (q (q (q (w 0x17563c788028b1b 0x11bc27f85650b19 0x163626584970a1a 0xc9c24a84cb08e1) (w 0x604009871b0b1a 0x11ba2c2c58500ce 0x175223bc4770dda 0x1c6c3bd458d892a)) (q (w 0x1636265858c8bab 0x16162c285d50025 0x8a421983ef0945 0x24c2b2849f06de) (w 0xddc33f83a70652 0x1014033850d0786 0x18440098641066a 0x4e2c285110a2a))) (q (q (w 0x2da033c7510b25 0x1ac05844a38046 0x6040fd82750bde 0x1e7a035c023050a) (w 0xbac36245858d66 0x17560c2847285d7 0x19e29c82b500cd 0x11da037c06f09c9)) (q (w 0xbac028850709aa 0x8a432444778302 0x5fe0bf805089ab 0x1b1a2f7c4950ffd) (w 0x46c02845f3811a 0x5a422e460d825a 0x14e437941698642 0x14dc205856288bb)))) (q (q (q (w 0x18c611584ec8c53 0xe2c1c483dd0f3d 0xa140c081fa87bb 0x1ca441482748c6b) (w 0x1c8c31d863e84eb 0x1ac13a463b8a1e 0x2341428181092a 0x1ac31d85e480d7)) (q (w 0x4c2e087270a1a 0x1ae28785130c6e 0x16e4035850d0c59 0x10fc28a85b10a26) (w 0x13c412442758026 0x9d42dec5bd0b83 0x1d022f2c1910026 0x1ac2898511091e))) (q (q (w 0x154c2aa83dc891f 0xe9c3eb850b0a6a 0xddc3c0843f011a 0x154e1b0832c87bb) (w 0x19a2aac027091d 0x9242a285f107d6 0x166a033c4ef09e2 0x13bc27880670e96)) (q (w 0x13c43a6819100d6 0x13be32e860e80cf 0x179428a84f100ce 0x123c3a740678aaa) (w 0xf74247c51309e2 0xd321eec50d00d6 0xbb41ae85350a6e 0x1db41bb8781000e))))))) (q (q (q (q (q (q (w 0x208421f850d00d6 0xf740c885150b82 0xf762f28067091e 0x23434b850106b9) (w 0x13bc035848f080a 0x179428a84f107ba 0x4c2de406780ce 0xf1c13a435d8322)) (q (w 0xd7213ac48f00ce 0x123c0338275078e 0xfe01f85c680cf 0x1a013c3c7004d) (w 0x9d604683c70fd2 0x22c23b802909a9 0xa14035850d0c6a 0x144c2dc80670bc2))) (q (q (w 0xd7603582e30026 0x76198805b0039 0x9e2033c0670bb9 0x141c17185630742) (w 0x1254238846f09fe 0xd74035850d0996 0x16c2033c0670302 0x19c3bd8013004e)) (q (w 0x30c03b40278a2a 0x205c432832880cf 0x16fc19a83c706ee 0x145401386110026) (w 0x14442f187730a22 0xb405b406b804e 0x2341e388170652 0x1454308806b050a)))) (q (q (q (w 0x9c19a80130b7e 0x111c2ea40138a22 0x94c0af884a804f 0xd761bc879c80d7) (w 0x11421d0c52b1055 0x21b430e43dd890e 0x11de299854e88a3 0x62a247c1570f95)) (q (w 0x7d613c82a103ea 0x4f613c813d0541 0x7d226ac20905e9 0x15c08a413d827a) (w 0x7d642a861c822b 0x187c31283c7075e 0x13c6011800689df 0x4f227fc64b04a5))) (q (q (w 0x1264439413d8476 0x2d403286a48a1b 0x14b40468065816e 0x155641285ce8a9f) (w 0x166e18c84990679 0x13bc3ac83eb05a1 0xec40fa44ef8c3a 0x13be27783910b7b)) (q (w 0x187a2dfc0e30729 0x12741a044ef89de 0x212a2e0c02d0632 0x13bc31245c78a9a) (w 0x212c007838a89df 0x19e1bf80668b9f 0x19a2eac48f04a9 0x3419140678486))))) (q (q (q (q (w 0x9860f48260801b 0x11a60b9848308d1 0x90c06188670699 0x179611a88388bc7) (w 0x3221c0c2430701 0x8dc00345f181e6 0xa842f882a68c1f 0x184629984f48be3)) (q (w 0x1aa316c47b08c5 0x13fc1bd825302c2 0x13fe11784f480d7 0x13fa31ac50704a5) (w 0x165c1c544ff8a66 0x1e8231dc3190dfa 0x18f6280853d0a76 0x19ba320c44108b1))) (q (q (w 0x139a111c5930446 0x79c23246498982 0x19a611a82a08cbb 0x19be119827d04a1) (w 0x672356c239000d 0x1af2373c01b0916 0x12ec27646bd8982 0x1bb62e882f28dd3)) (q (w 0xd32379c52b0e61 0x1d122f1c5e30a76 0x14b4386470f82ca 0x42608482f48e1b) (w 0xa6a006c3590019 0x14ac013429b856e 0xd6629386ce804f 0x11d2314c5250c51)))) (q (q (q (w 0x110c17644758026 0x1b3e096886e85db 0x197a18bc48d062d 0xa0c2f9465f891a) (w 0x1c561e287da8be7 0x215a2f1c2b50bc5 0x14942c6471b8a3a 0x9d61bb82748b1b)) (q (w 0x17ca28cc51909fd 0x149c17545f38a5a 0x11a628f846885d7 0x20b228fc1590e89) (w 0x1bca391c27d0a56 0x60413c46f384fa 0x16242d242798a56 0x16960b582528b13))) (q (q (w 0x1c9e01680231095 0x1f6425581fd0319 0x3c003418d8392 0x1cac22b802703fb) (w 0x422398c43f091a 0xc841c741098416 0x1d0624e87d28417 0xe223a6c44110fd)) (q (w 0x2041cb474f89f6 0x1d7e25c84568ea3 0x1db62bc859506cd 0x19da359c53b0d65) (w 0x12e422f4677846a 0xacc15885c48ee7 0xad615a85e88b8b 0x5843e9478f8b96)))))) (q (q (q (q (q (w 0x56414a47a1893a 0xece1d986848f93 0x13aa342c02d0d75 0x127c34247cb893e) (w 0x14ec43346858516 0x1f6e0bb81408fb3 0x189430e85650dad 0xf8c34546d78c3e)) (q (w 0x28e07080a28d17 0x9423f4c4cb0ac5 0x9ca3e4c2550f92 0x56412747ff852e) (w 0x15943c5424f8466 0x2006015833e8f17 0x42401c5210ea1 0xe9a008c02102b6))) (q (q (w 0x362010c37d0816 0x1f42402c0dd00c6 0x52c23e47d18786 0x72c153447d895e) (w 0x117406186b305ca 0x14e4247815706f6 0x117633b82350566 0x1d7a40ec1510359)) (q (w 0x1e4328475f8f3e 0x1e5e1e187969043 0x19023c6c23f0f19 0xde41a64641896e) (w 0x20ae25c84ec9053 0xca41b9817f0b19 0x1e5c3c5843301d6 0x14943e887c510c6)))) (q (q (q (w 0xf0c20283770d2e 0x2041dc839682ff 0xbc22c6c77b0c3a 0x181a34bc2bf0406) (w 0x11720bfc17f0b1a 0x4ec33b458d8a4a 0xddc11a850b0b1a 0x14e42ad84c70996)) (q (w 0x16143b9413b8a4a 0x4fc34582a88b0b 0x5842c2458d800a 0x11e409d858d0896) (w 0xd3426583770a16 0x156c263855d0816 0x118c29c82350a4a 0x156c26084cb0c46))) (q (q (w 0x149417982bd0a72 0x19cc06c413b8a2a 0x192c31c80c3095e 0x1176159867708ba) (w 0x4ec07e81110ba2 0x4ee0bf85e90a4a 0x118c2ca848106c9 0x82430f841f0af2)) (q (w 0x145434b82f50c46 0x44430f43658582 0x132c1fc83650af3 0xaf42ad855d0982) (w 0x163632d861e8b0b 0x17a42c685390b09 0xdb418983448b0b 0x1034028834d0056))))) (q (q (q (q (w 0x157426384cf0816 0x149415e85390ab6 0x28423a402b893e 0x16ec300802b05e6) (w 0x26c2c283af077e 0xae0bf813b0a4a 0x1872050c10d09a9 0xb04080410d8c8e)) (q (w 0x4ee086861e8203 0xae303817f0056 0x1a620bfc1430fa5 0xdb6366834d06aa) (w 0x142c24a846b100e 0x1a241bb8539046a 0x1882010c5250042 0x130a235c7a108f6))) (q (q (w 0x11ac23140498092 0x1a2401086230652 0x1a5c08080490a4a 0x862a580a10a2a) (w 0x129c1aa86290699 0x4fc25483890d32 0x26c01080950552 0x14e41bb82350a16)) (q (w 0x19c32540218a4a 0x187c3f785cb0cee 0xddc29283ad07f2 0xe6c3f4832880cf) (w 0x133c0e543558a4a 0xaa42b1813f0952 0xd540338095073a 0x8d42858021078a)))) (q (q (q (w 0xddc292809b0a72 0x1172010c2bd0aca 0x196c37682f301fa 0x862b285250042) (w 0x1b3431483510699 0xe4426587c709a2 0x19e29283770a16 0x188c04ac47b089d)) (q (w 0x1e8431c84af00ce 0xbcc15e8539046a 0x12a41534067893e 0x142c325834d0186) (w 0x14e433b82b307e2 0x17441828389046a 0xefc2dd83c100ce 0x149404d8021075e))) (q (q (w 0x142a010c56506ee 0x126c41f843f0d86 0xffc2e5862106ca 0x14e42cc87551036) (w 0x187c15280490bf6 0xddc29283910a96 0x163416082bf0142 0x5fc3de40678af2)) (q (w 0x180424f881b0e72 0x19c1d783bf0b76 0x152c04d85650042 0x4ea010c5e90056) (w 0x181c01580210aca 0x8cc13d82708043 0x144c24084668057 0x58424d81b480cf))))))))) (q (q (q (q (q (q (q (q (w 0x4ee24786fc8143 0x4fe119827d10d5 0x2da0bfc4890f99 0x166436c42a9901a) (w 0x39c02f82a50e0a 0x1ecc0f087ef0842 0x4441df83ed0eb2 0x16443a882ca860b)) (q (w 0x16641ff8513054a 0xefc20d80e7054a 0x126c37442a58222 0x7260e482a08597) (w 0xd46119827d0db5 0x17221aac53b1031 0x8dc0a943658566 0xe6e1cd832682a7))) (q (q (w 0xe7600985130bfd 0x1d0424e86fb0d51 0x106e189834c875b 0xb3a22ec12d0621) (w 0x11ae1888309025a 0x2261bf80890751 0xe8c37b840b09dd 0x2da1bec01306fa)) (q (w 0xb41e38285011a 0x11d621f87188753 0x1b82268c53d0699 0x53c12a44d58932) (w 0x79c08a44ef846e 0xbc40cb819d01c2 0x12cc25c834c822b 0x15e618286568a27)))) (q (q (q (w 0x9422c2c4af089d 0xb5c2b0458d8556 0x72a2c8c3110616 0x168a0e8c1d103da) (w 0x12b42a041ed8556 0x16561e987d28a83 0x16661bb83c70711 0x20ea2ddc1791039)) (q (w 0x7e417545c98046 0x1e6429387090c1a 0x7e614082270ace 0xb3a175c22b059d) (w 0x1746188830b043e 0x1a8a2e0c3d30b81 0xcca055c60d0156 0x19f4003433380ae))) (q (q (w 0x18e614385a28c03 0xa4a0ccc01b0331 0x19de186830b0432 0x1a26113849b09d9) (w 0x188a297c4610a5d 0x1184194448d891a 0x135e23084d68653 0x188a195c4610655)) (q (w 0x1114311443f887e 0x112e230844a888b 0x188a265c4cb0c45 0x11cc311446d88da) (w 0x11be237862288e7 0x63a238c4710c45 0x11840c5418f88c2 0x199e23086668317))))) (q (q (q (q (w 0x188a249c4930c45 0x1184250452b8a56 0x125e24b86228943 0x188a248c4910c45) (w 0x14a43114495892a 0x148e29186228a53 0x188a0c0c1810c45 0x13143114447888e)) (q (w 0x13362668622898b 0x188a192c3250c45 0x5ec3114185830a 0x1a2e35c862282f7) (w 0x19ea34cc6fd0c45 0x1f04311467b88c2 0x1ae63d486228d53 0x188a0c3c1870c45))) (q (q (w 0x202c31146d98e56 0x1b863ca86228db7 0x188a330c6610c45 0x1b5431146558caa) (w 0xc5e18b86228dab 0x188a013c0270c45 0x197c31146bf8d7e 0x17be2f786228cbf)) (q (w 0xcd2343c6870c45 0xe84311433588c2 0x1ba638a86228743 0x188a09ec4610279) (w 0x1f9c311463b8c76 0x1bce37986228ddb 0x188a37bc7230c45 0x1cc431146fd90b2)))) (q (q (q (w 0x636230818c8e2b 0x188a13cc2790c45 0x4ec31144618df2 0x11d623a86228277) (w 0x188e24f83711001 0x18121d1c3c50745 0x514409403f807e 0x1c661f685488df3)) (q (w 0x1c8e1bb85290a15 0x140de80430be1 0x9040e187da8be3 0x11ac08d87348e57) (w 0x3ac38047318ba2 0x9c20f7c30b03de 0x1aa60c286a90ece 0x45617a81450229))) (q (q (w 0x1584380c08b03f5 0x15ba17fc28d05fe 0x7e00f80350aea 0x7e201ac2830f31) (w 0x1d9418741f985b2 0x15d616782a28adf 0xea61d48329102d 0x1834030806900e1)) (q (w 0x9dc16a87650d92 0x18614681790e2e 0x11c213bc3d30759 0x132c2ac43ad892a) (w 0x1c5e1e3854e88e3 0x169613f82330b49 0x1bba3a0c3250111 0x8dc35647518236)))))) (q (q (q (q (q (w 0x1d9e04580b48d5b 0xc643e983830719 0x17042ce832a8707 0x7ac261459d8632) (w 0x61e09681868987 0x18ea2c6c2890b19 0x4b43c145c187a6 0x7b614381ec825b)) (q (w 0x217a3b9c4990d61 0x9f4129477b8a56 0x10fc26a47838466 0x132611f84c88f17) (w 0x3623cac49f105d 0x1ad23cbc8050d82 0x1a8a075c0eb01d2 0x2a6306817d0152))) (q (q (w 0x1ad611982b704a1 0x1ad23ccc1490d29 0xab439846b584f6 0x12d408780068e63) (w 0x17a43c780430bc6 0x10e2e5834b0692 0x1ee2087c3b50725 0x11ca1a5c48b0782)) (q (w 0xc321e0c529064a 0xf3c30f4473844e 0x4ae095861e879f 0x187a2b4c5690c3d) (w 0x15ac30f43d187a2 0x4a6094861e8ad7 0x187a092c1250c3d 0x159430f43f587ea)))) (q (q (q (w 0xfce1f9861e8acb 0x187a1b5c36b0c3d 0x101430f4425884a 0x100e201861e880b) (w 0x187a204c4090c3d 0x108c30f4407880e 0x109e213861e8847 0x187a1b7c36f0c3d)) (q (w 0xdcc30f442b8856 0x10be217861e86e7 0x187a214c4290c3d 0xf2c30f43d587aa) (w 0x10c6218861e8797 0x187a1e1c3c30c3d 0xfbc30f41318262 0x10b6216861e87df))) (q (q (w 0x187a200c4010c3d 0x47430f411f823e 0x46608c861e823b 0x187a099c1330c3d) (w 0x10f430f412f825e 0x10ce219861e887b 0x187a21bc4370c3d 0x10d430f44398872)) (q (w 0x10ee21d861e886b 0x1042207c417081d 0x105c2094411882e 0xdd620b83748827) (w 0x15b21ebc41707ad 0x126c1d54417882e 0xd761f8835c8757 0x1d022b6c2810b21))))) (q (q (q (q (w 0xa340964591879a 0x3ae07680ea825b 0x2a2076c3d30b39 0xd1c3af40a9851a) (w 0x6662428198868f 0xe4a087c51d021d 0xd3c1a644858a2e 0x13b21a0c3430682)) (q (w 0x10143e2434386de 0x1b4219434f8a4a 0xc941d1406d886e 0x178e1e7863a8b3b) (w 0x187e1b583f30865 0xde431dc3ef0711 0x1b6c20d833c8e83 0xdbc1e78401064a))) (q (q (w 0x1b6c1ed841a867b 0xf143668529064a 0x10060b0884887b7 0x1bcc0c082f70359) (w 0x8cc24881610e5a 0xf941f3850a8e5b 0xf7e1ef83e087cb 0x1a1a1f0c1330ec9)) (q (w 0x1ca419343e78302 0x5b2343c6ed0302 0x10f23afc001000a 0x4dc0c547a186d6) (w 0x1ee604387dc8f53 0xfcc3dec3ef0699 0x14a41bb859c8f83 0x11c629184708b3b)))) (q (q (q (w 0x1f16099822b0619 0xc941d184930679 0x1f0219ec3770a52 0xe8e18c864d0de2) (w 0x190e1bc83ef0c85 0x104a326c74d1045 0x1bc41a647c787c6 0x1d7c09c81fc8fa3)) (q (w 0x12cc29d84ab0caa 0x10fc262874d0de2 0x14f406287968273 0xf9e29583e68f2f) (w 0x17441848133059d 0x127c1a145d1855a 0x1f4e1b9843a8687 0x1423dcc52b0f71))) (q (q (w 0x13a23edc11f0266 0x4cc2b647dd8422 0x1a740e841338eca 0x3a429d829f0e0e) (w 0xc2418585610da2 0x1212074c287046a 0x11c20e8c3b507f6 0xb3c15044718806)) (q (w 0x20d407586ee8d3b 0x3ae13d82ab0f56 0x118a368c12900a1 0xa2c20047078902) (w 0x6c410a818e8803 0xc01185c90b4a 0xd12001c1610516 0x1f3a0d8c49f06de))))))) (q (q (q (q (q (q (w 0x5843a642158ad6 0x1ac624e86b08f9f 0x1423f3c3c70f01 0x31e1218575018e) (w 0x1dee14081810ef5 0xc22099c56b0265 0xa0411381330ad6 0x15ac098830e8267)) (q (w 0xe4428a81f48fd3 0x96c1ca48018762 0x2016113830684b7 0xd92109c2130c19) (w 0x17942e143658556 0x16ae2f285aa8b87 0x20122f2c51509fd 0xdbc2714807851a))) (q (q (w 0x11ce2b584729017 0x20361e7836f0879 0xf06223817b0781 0x1420efc1df0419) (w 0xe0a08ec12f023a 0xa42b74383893a 0x111e14281ab0152 0x13c611f823d09e1)) (q (w 0x158408d808b0161 0x2c208dc4f1050a 0x46c0d580a904d2 0x1a08dc28509e2) (w 0xa4134c051010a 0x16ec0da85c902fa 0xc04142849b035a 0x1b3c0118268835b)))) (q (q (q (w 0x1a9c35180ab0162 0x18da134c2fb050a 0x74431f44f18aaa 0x1adc2f545558e36) (w 0x1726315862f0b77 0xe401d84f10aaa 0xd42708071000e 0x5f40bc87e900a2)) (q (w 0x2b40d581b502de 0x6b413480870116 0xe1c180877b0156 0xf4c08d828505f6) (w 0x6ac13580b0806b 0x89c40387650052 0xd601a80ab050a 0x22c028872b000d))) (q (q (w 0x1b1427c81fb010e 0x6ac01180290eca 0xe608d828505fe 0xa1409686f50169) (w 0xd401c817d0c1a 0xe61da885a806b 0x142038c2130151 0x2a6045826b0e12)) (q (w 0x111c2b082f70e01 0xd4038856d050a 0x5f401a80a88237 0xf5405c40a98236) (w 0x6942b7412d805a 0x1c401a82850052 0x1c405480b10236 0x1d940fd4035850a))))) (q (q (q (q (w 0xd4142819f0052 0x1a8c30680b080e3 0x56c2dd40a9850a 0xd40fc862f0c56) (w 0x1c0a685ba8163 0x68414284c90162 0x7e4317862b006a 0x14cc3a585cc8163)) (q (w 0x2ac1e883070d6e 0x13ec05485cf04da 0x18ac0fc862f0162 0x2ae01a81a7050a) (w 0x2aa058c0870151 0x2aa08dc03502a2 0x2c408d800702c6 0xf4405d40ab806a))) (q (q (w 0x1adc2f6411b8262 0x205c0e881798c66 0xd40b1815b0652 0x11f42fa41a18ef6) (w 0x7e40ad81a10c7e 0x6863bd803502c6 0x6842ff81d10c05 0xa140af81f90236)) (q (w 0xca440b80ab006a 0x7443bd415f8ef6 0x5e208dc2850236 0x46c003814d02a2) (w 0xca440b80ab006a 0x46e0af80b10ef6 0x17d431f847d0c05 0x5340a8814f03f2)))) (q (q (q (w 0x46c003877b006a 0x127c05580b102be 0x1c2b086c88157 0xa141e98025101e) (w 0xcac05886a10c1a 0x1a08dc77b0752 0xb5c38040b18162 0x4dc3648561029b)) (q (w 0x172209bc035050a 0x5e431b40398072 0x2a403e81f90072 0x46c058816302b6) (w 0x4dc01a877b0752 0x1fdc42f40398156 0x2b4043819f03fa 0xd401c828500e2))) (q (q (w 0x13ec05685ce8153 0x2a40a881a900c2 0xe40168071006a 0xe60118840806b) (w 0x1f1a030c3d1071d 0x1dc1b180f306b2 0x153c1e5808d06fe 0xf1c05b4071850a)) (q (w 0x8e04682850046 0x6041e6832900e1 0x8fc394878d0a9e 0x2343578023000e) (w 0x8e30e82850a5a 0x128a038c6130c39 0x18741e5808d050a 0xa409780b88153)))))) (q (q (q (q (q (w 0x3e4194877e8157 0x2ac3528051025a 0x1f5c386817d0302 0x23414283cb0152) (w 0x1c6038861d0a5a 0x14aa054c2330ded 0x2ae0fd82730f52 0x19613f823300c9)) (q (w 0x12aa056c21d0f29 0xf0c16840b1888a 0x3c607883e88173 0xc3a079c5a70ba5) (w 0xcaa07cc56b0fb6 0xd3208dc345078a 0x110c358412d87e6 0x57e24b83c0826f))) (q (q (w 0x5d20bcc14308a5 0x67e231846703d2 0x6860f581e305e1 0x1bba0d2c23d097d) (w 0x7bc18441a7823e 0xc2c0d383088353 0x1bbc18641a78ad6 0x6d62bf857a835b)) (q (w 0x7461bb83af0711 0x142a0f1c4cb0ac5 0x9520f4c4430482 0x7be1c683570bce) (w 0x1db20fcc48908a5 0xb0413141fb80be 0x98615f82608427 0xd3a131c3cf0c85)))) (q (q (q (w 0x1ef421942698aca 0x3d4208426b8c3e 0x96c132426d87c6 0xddc04c425b8faa) (w 0x9040e4409986f6 0xddc1eb41c98a76 0x69629681a484cb 0x9961c68265071d)) (q (w 0x4da16bc8010b71 0x21a405b413782a2 0x1bc1ba40b7816a 0xbfe08c86d080df) (w 0x67c00e85710b0d 0x67e0f5865c803b 0x1612180c5ab0b5d 0x1c42da4345890e))) (q (q (w 0x19fa038c5dd0c0e 0xab42f4434f8786 0xdfe11085e886b3 0xea629c82d30ab5) (w 0x60634381810da9 0x19a1e0c7030bd1 0x9761da851504ba 0x16fa02ec05d0665)) (q (w 0x1444232433387fa 0xfa6364818e87ab 0xdd432c804d00d2 0x17a2034c4eb0676) (w 0x7c0e7415d82ba 0x162c2b981b6803f 0x1fd439781450af6 0x6de10382f50206))))) (q (q (q (q (w 0x5140cb848b003d 0xbc439781e703ca 0x6dc10387b30fea 0xde41ad834c803f) (w 0x17a20dbc8650fe2 0xab4186415582aa 0x144431641cf8442 0x79e25d85e883cb)) (q (w 0x1b820b3c1670bd1 0x1de42f442218926 0xd6e11b86ca855b 0x17a2222c11d0f41) (w 0x8542f443398672 0x1a10ac1310512 0xc9424b815f004a 0x17a2012c5290b22))) (q (q (w 0x6ec2f4415f83aa 0x5dc0e281408377 0x147c2f441418892 0x716224878482ef) (w 0x198c13082c10091 0xadc2f441d588d2 0xade15d85e884c3 0x17a215cc2b90bd1)) (q (w 0x5642f4421f843e 0x87610e85e882b3 0x17a20b2c1650bd1 0xac42f4415b82b6) (w 0xaee25e85e88563 0x17a2223c4b50bd1 0x75c2f441dd83ba 0x11602285e883af)))) (q (q (q (w 0x17a20edc1db0bd1 0x7340e541d983b2 0x5b60e6816c8397 0x17a210cc2190bd1) (w 0x1042f441bd837a 0x119625b85e88083 0x17a20dfc1bf0bd1 0x6e42f441c18382)) (q (w 0xee01d85e88373 0x17a201ec03d0bd1 0x164c2f4447d8d76 0x128e36e85e8892f) (w 0x17a225ac7450bd1 0x8442f444b78efa 0x129e0e684a68423 0x17a2107c20f0bd1))) (q (q (w 0x1dd42f444bb8e6a 0x12fe38885e8897b 0x17a2264c8430bd1 0xbb42f4426f84de) (w 0x86e10d85e885db 0x17a2270c7890bd1 0x7c42f441d383a6 0x7de0fb85e883e3)) (q (w 0x17a214dc29b0bd1 0xf242f444f18cbe 0x88e11185e88793 0x17a227cc6850bd1) (w 0xeac2f4451f8fb2 0x153e32085e88757 0x17a2127c24f0bd1 0x1f242f440118022)))))))) (q (q (q (q (q (q (q (w 0x54e0a985e88aab 0x17a2010c1cd0041 0x7142f442cb8596 0x15b633b85e8838b) (w 0x17a22b7c5ef0bd1 0x19842f44317862e 0x15ce32a85e88ae3 0x17a20e6c1cd0ebd)) (q (w 0x1c3c2f4457f8be2 0x162e35a85e88b0f 0x17a22c8c7310bd1 0x5a42f44593903e) (w 0x169e2e885e882d3 0x17a22d5c7dd0bd1 0xe42f440ad815a 0x73e0e785e88073))) (q (q (w 0x15320fbc1f708b1 0x59400345bb82ca 0x16ec12a45bf8472 0x15fc2a645bb82a6) (w 0x172628082b10b0e 0xe320b2c1650e7d 0x1d322e6c59f0b76 0x6fc25545d18936)) (q (w 0xfa40d941bf8892 0x7e00f819c8367 0x11aa0cec0230c15 0xd321f4c30b0ea2) (w 0xbac23545e78576 0x20c10942eb87d2 0x84e15582ea8107 0xfa235c1e710e9)))) (q (q (q (w 0x17a6177822f0ec6 0xd3419584b90d71 0x166c13183a30de2 0xf3c1b784990632) (w 0x28c00b820c8747 0x12e60f0871d014e 0x3e22cdc1bb03ad 0x89c24d82810f26)) (q (w 0xdae1b5882a8bd7 0x1454241817308cd 0x132c29183a88bdb 0xea631285670bda) (w 0x61e107823b030d 0x12d2107c21d0685 0x79c36c45ed82f2 0x12d60a184b48bdf))) (q (q (w 0x1eba2e4c3790b91 0x1f8a2f8c2ef06ca 0x75a2fac2ef06ca 0x9041aa869d043e) (w 0x180e1ac87b5037a 0x1992309c2ef06c9 0x13040f2462b8786 0xddc299862a83cb)) (q (w 0x15ac3ed81ce8c57 0xa342ed85d68c5b 0x12242f645db85de 0x4ae09585ca8bdb) (w 0xce019804b0131 0x172c0b382b70f59 0x26628a81d48097 0x59e0c181b90f21))))) (q (q (q (q (w 0x1f820c1c3f50b95 0x6e618c827706f6 0x172a0eac2b90b95 0xdf41a04125824a) (w 0x127c36d8529064a 0x189213bc3cd005a 0x123c12942b788e2 0xd0637787e88573)) (q (w 0x16521bec087016d 0x1ec21e6c8650b2e 0x146c2fb43f58026 0x243b544718026) (w 0x176c3f440098a0e 0x11161e884448a37 0x9e629582790ffd 0x13b427484a10999))) (q (q (w 0x133626684e48b2b 0x165e03c81830171 0x176e0dd87db0ad9 0x2e2317c3f30dfd) (w 0xefc04d868107e6 0x26c0e886808c67 0x1a041df826883a3 0x1da40e842698136)) (q (w 0x18dc13486248c6f 0x74431983ef069a 0xde43e841d1877e 0x172a134c319062a) (w 0x1141b443f187e2 0x193c36c404587ee 0x3ae2b580ea86d3 0x2441bb83e500ed)))) (q (q (q (w 0x119623281688c67 0xcfa022c3130089 0xdc4318411b8236 0x1eac1f081a6867f) (w 0x13b20d3c27b0ad6 0xdc63b282f706e6 0x172a109c2890425 0x21f42e540df81be)) (q (w 0xde41e8863a8513 0xe243f285ba87c3 0x16ee28485ba8c63 0x1f12037c06f09c5) (w 0x15c0cd44e38ad6 0x140c39d40578092 0x101620286248337 0x12fc1a6840306b9))) (q (q (w 0x177410e82b50086 0x50c0a486250b96 0x92c124861100f2 0x186a15ac013102a) (w 0x121c2b9834d008a 0x1e3c22986950f2e 0x8b403c82470b96 0x88c25f84d0808b)) (q (w 0x8742e5878f0086 0x78402c820c8087 0x1c9417a80a70146 0x5242ee8043020a) (w 0x12b4022824d0286 0x1b942a1860707d6 0x205415a84f3045e 0x118c35e844e8087)))))) (q (q (q (q (q (w 0x5242ee821d093e 0xdbc40a847b0d2a 0x116009861d067a 0x74202cc0130c21) (w 0x10e02183b9008a 0x107c05283610edd 0xc9434583f900fa 0xf141bb84930b3a)) (q (w 0x107c29287ec808b 0x6bc1b08417066e 0x177424f84e709ca 0x50c260816f095a) (w 0x118c233844f0f6e 0xf14022847b0d2a 0x5d2022c3bf0026 0x119c3db84c30b12))) (q (q (w 0x1e6009847b08c6 0x1e40f1850304f1 0x1f41fc86070a4e 0xe5c1c986470c4a) (w 0x91404d861d03ea 0x1e615e83bf0026 0x184427a853f0549 0x16c229844f048e)) (q (w 0x11430d84870972 0x8040f0881500f2 0x196c08883bf05ea 0x10e00982ef0086) (w 0x11626084630995 0x114314851309cd 0x6c1b085dd0936 0x82022c331065a)))) (q (q (q (w 0x177427884cb07ce 0x1884022848b0902 0x80432d82bd0086 0x4c1df811105ea) (w 0x1e743cf86be8043 0x107c19683f90902 0x1772022c4ed06c2 0x11e424d83310036)) (q (w 0xfac29686b3008a 0x1d6411684ad0c0e 0x105c30886eb0586 0xe7c30d80210c4a) (w 0x10c31082ef06ee 0x80432d83050b96 0x4c1df811105ea 0x14c10484968043))) (q (q (w 0x189430387050a72 0x18740fa83330c8e 0x78418285cb0042 0xefc32d811105ea) (w 0x18bc1a640218026 0xc6424c83770de2 0xee40e8861d04c6 0x163c1b34045875e)) (q (w 0xcc419681a1032a 0x120402d846308ce 0x1944279814306d2 0x4c022824b049a) (w 0x188401083a30c36 0x7840fd40798086 0x27c17a82f3065e 0x18741cb807f013a))))) (q (q (q (q (w 0xe8c30d80790b2e 0x4c3108021008a 0x159431240218086 0x1160e080b08087) (w 0xe610e84950071 0x172a00fc145003d 0x81c08a40798566 0x1104262846e80ff)) (q (w 0xd241a3409d891a 0xac0d48272813f 0xe9a051c27b0466 0x24e2968093080e) (w 0x172a052c4030c49 0xe4419340a785fe 0x6e2058c0230dda 0x20412d411590e2))) (q (q (w 0x10a41c441758772 0x1ef20cac4fb0846 0x1bca0d0c7a30b42 0xa0c0a641a98466) (w 0x6e611a85c8829b 0x420f1c44108c9 0x87416540118076 0x7ee140872c8077)) (q (w 0x3a2111c49b0f9d 0x9042bf40e98556 0x59e0aa8166848f 0x112125c3d30799) (w 0x14f41c040458a76 0xe24d8002849b 0x7da12dc5090ba9 0x55430141f782aa)))) (q (q (q (w 0x20e290808284c7 0x1c1a09cc48d0271 0x2c40c042738a3a 0x9e601a85ea8303) (w 0xdc2134c50504d1 0x41be42a585f6 0x636224818c8567 0x5d215ac23f0c65)) (q (w 0xed424241758a42 0x1fe010807e8597 0xb4217dc23d0d51 0xf1434142d187a2) (w 0xc1629c862485ff 0x1892192c5270c49 0x14d4312432f8a4a 0xcf629b8624866f))) (q (q (w 0x18921a3c5230c49 0xb8c31243498ace 0xd762ab862485c7 0x18921b3c4cb0c49) (w 0x133c3124369898e 0xb6616c862486e3 0x1892169c2d30c49 0x102c312437d881a)) (q (w 0xba617486248703 0x189216dc2db0c49 0xb9c31242dd85ba 0xb96172862485cf) (w 0x18921c9c4d30c49 0x102431243cd8ad2 0x100e2af862487cf 0x1892203c55b0c49))))))) (q (q (q (q (q (q (w 0x156431244098aba 0x10362b186248817 0x135a20ac54b0829 0x152c207441f8a96) (w 0x104e2a58412881f 0x105a224c54b0a5d 0x30c2e544178a96 0x34e06985ca8187)) (q (w 0x172a060c0c10b95 0x3142e540d581aa 0xfde1fb85ca818b 0x172a157c2af0b95) (w 0x4842e541238246 0x49e09385ca8243 0x172a020c0410b95 0x45c2e5403d807a))) (q (q (w 0x4a609485ca822f 0x172a08cc1190b95 0x3742e540d981b2 0x35e06b85ca81bb) (w 0x4d2064c0cb0191 0x12841b340cb8196 0x8a43a3841a826b 0x127c21980ef014a)) (q (w 0xd9a232c36f101a 0x13b2242c4c104e6 0xf3c21484e9026a 0x10a61b88406826b) (w 0x1f2a24bc4470b55 0x30407d42298452 0x30c28f40fb85c2 0x91c06282a685c3)))) (q (q (q (w 0xe3a0dec78f037a 0xb8c20342478306 0x12e61f8869a8943 0x622198c3b70661) (w 0xe220c4c2e505c6 0x124c40543b78306 0x101417f83a48927 0xbfe1bb83c3065e)) (q (w 0x200a1d2c3670759 0x16cc30286190772 0xb9c1728051025e 0xf0c03643ad85c6) (w 0xb9402883ad080a 0x183414943ad85ce 0x13321dcc309061a 0x3dc0784217842e))) (q (q (w 0xcf419b834c81e3 0xc9416c840881ef 0xdcc20f84ea897f 0xb563b282d505ee) (w 0xbde07b82b70699 0x15ac34644c38086 0x142263c49f06de 0x1cf216dc2dd05b6)) (q (w 0xb6a265c84f0b9e 0x7fc20f81b30052 0x6ce19284a08053 0xd3e202832f069d) (w 0x102a20fc14b0a8d 0x101a205c405065e 0xd72250c32505d2 0x10ec27483d9082a))))) (q (q (q (q (w 0x30c06c43d98cea 0x133603c82548877 0x18c2267c00d01bd 0x37a268c5c50306) (w 0x14040f744318862 0x3421844d38a06 0xb7a218c38d0712 0x3ce11d817d01e6)) (q (w 0xc3a16fc1bb0541 0x101a26bc2d9079a 0xc3a274c3670692 0x17ea278c22b0692) (w 0xfc406e45018042 0xd5c223829d069a 0x56c10e81dd02be 0x14020adc0410a12))) (q (q (w 0x1014204429d846a 0xb6c07b84e886af 0xc942034513868e 0x22c07d451d85b2) (w 0x10e41b982ce81f7 0xaf428fc75307f2 0xe62291c50f0a43 0xe662fb85af0102)) (q (w 0xbc2292c03d00a1 0x11e02386ab03be 0x77e3c780c10545 0xb7e18282e505bd) (w 0x77e18282e703bd 0x149e02882110b29 0x12e41c5841b1095 0x30c2d482e1015e)))) (q (q (q (w 0xba413840018002 0x8d403c8250815f 0x101c1b4844a85c3 0x49c02842e98a16) (w 0xb6419280a28897 0xcec1b985128147 0x142289c36709d6 0x1a297c5750182)) (q (w 0xf3c21845358082 0x10c626881830b76 0x100c203832f04d9 0xf3c267426d860a) (w 0x133e26881830b9a 0x6b229bc23505bd 0xd9a0d6c0c10256 0x84a29cc4c108d2))) (q (q (w 0xd7421c42138692 0xf661ec843c8a77 0x102222ec6ef08b9 0x130428e453f85a6) (w 0x152e16984068a8f 0x14d20dec2410379 0x14d606c80df0186 0x155e10c8281060d)) (q (w 0x1c2cf800f02bd 0xa7c12180d501a6 0xc1427081bb05be 0x34e17184b6801f) (w 0xf3416982af0615 0xf3428940d58256 0xb4c157847282bf 0x12540af44738256)))))) (q (q (q (q (q (w 0x23417f415f844e 0x1b4c066875c8a27 0x1b1a066c20705ea 0xd0614183410116) (w 0xb433a84650361 0x19d42194465841e 0x156e10c85a68ab3 0x8fc25f8405012d)) (q (w 0x5f435182710336 0xd4192811f0fb6 0x25e16c83cd0502 0x15841f38305097d) (w 0xa041e6809709ae 0x155c07987da812f 0xa0401a82cd06b2 0x135e1a485908337))) (q (q (w 0x10a618282e50851 0x7fe0ff82e700a1 0x10dc05984050f49 0x2cc1b484a08167) (w 0xdcc005834d00a2 0x10f419183e7014a 0x35c02187a1086e 0x60c3d18125001a)) (q (w 0x2032005c3d1048e 0x60c00580b38086 0x149406f400b824a 0x1a06bc1df05be) (w 0xc140de82e78186 0x128618281bc8647 0xfd20d9c3050365 0x149a1fac39d0a26)))) (q (q (q (w 0x46409481ef83de 0xf7430b4513885e 0x125c2f385aa87bb 0x144052852586e2) (w 0xf3c08c81290866 0x60c021880d06de 0x65421480508a4f 0x10f421b837307ce)) (q (w 0xd841a541958086 0x10c0ca81350872 0x3e0078050826b 0x4d408c8129075a) (w 0x12b437382010f1e 0x60c293861707ba 0x2c2d986210292 0x16fc0f741358086))) (q (q (w 0x1eb421781190252 0x149c26785bb02a6 0x7be2e281830c62 0x2c02181350bf2) (w 0xf409480de826b 0x1e3c16f81df00a2 0xeb601085b48697 0xc8a0f7c04303dd)) (q (w 0x60c06c80df0082 0x36616f80508083 0xa7402081190252 0x7bc3c783ad0b5e) (w 0x18840bf800b026a 0x6e41c4400b8bba 0xf9c21184968083 0xab41a640df86d2))))) (q (q (q (q (w 0xda42054135892e 0x1b406541ef866e 0xcf41f780f1086e 0xf0c30f81ef069a) (w 0x1b620282ff06ee 0xd3420d82bb06bd 0x294031813506d2 0x20341b780ef0196)) (q (w 0x124234834680c7 0x3fc15e82bf080e 0x32e08482f505e2 0x10a41a683f30889) (w 0xc141a382b70ae6 0x3fc16082f281e3 0x81407884690092 0x1f3429c83050196))) (q (q (w 0x652065c4890212 0x10a408e83690f82 0x32c30383250366 0x2c021862107a2) (w 0x1dc42fd40cb8c2a 0x13043ad836681e3 0xb8c11d81b304e2 0x1b41ce8607064a)) (q (w 0x122414b80f10086 0x8d4158855481e3 0xd9c27082e881ff 0xb8c0d982b10372) (w 0xe3a0cac325060a 0x1d041a6841b07e6 0x4b40314205879e 0xf3c1b7826b014a)))) (q (q (q (w 0x3c43e680fe825b 0x8cc0ca40ff8912 0x188400580f101fe 0x188424487cd0196) (w 0x15ba005c5dd0086 0x5f405740cb86ce 0x3c60528408815f 0xc1420581ff0811)) (q (w 0x100a07fc405065e 0x5f621382e50726 0x95a057c325015d 0x6560ac828b0b8a) (w 0x3663c781df01b1 0x77e1b785590685 0x13aa097c12f0fa5 0x17ea0ffc367092a))) (q (q (w 0x17142aa42579036 0x4b4223820e84d7 0x118419d834c841f 0xadc1a38367092a) (w 0x97402d8046852f 0x11ec041861b076a 0x3dc14b4047845e 0x11c06581ff06a6)) (q (w 0x11e10e83270c3a 0xbda041c3d108c9 0xd3c0f7861f0652 0x18840418047080a) (w 0x17ec30a83d10016 0x11e31082570086 0x1f0408e842d02f9 0x213c39383890176)))))))))) (q (q (q (q (q (q (w 0x2ee1e8800b0516 0x11ec30d83b50039 0xd4c22382f682fb 0x6740be80cb03fe) (w 0x32e021821d0322 0x20c065839100e1 0x2c0c886210086 0x205405d804707ea)) (q (w 0x16d431080bb0bf6 0x4641b48228808f 0x1c61b7880d040a 0xd2a041c27d0601) (w 0x17fa05dc29d0306 0x10c03680170ff6 0x26c0c885fd041a 0x5dc05d81050042))) (q (q (w 0x1c9408082f5057e 0x5e0e880bb020a 0x77c09680df00c5 0xf3c05d821d0086) (w 0xb8200bc09b002e 0x11ec1d282970346 0x150c29880430b0a 0x60c05c84af064e)) (q (w 0x188400580170bf6 0x2ca031c6150042 0xc6c0038141014e 0xedc1c7837b0c96) (w 0x60c03183cf040a 0x8400585fb053a 0x9cc14b40638c2a 0x124298861b0dae)))) (q (q (q (w 0x1c940808543057a 0xbd410082030412 0x29e0218105064e 0x8a433a83e70865) (w 0xdbc02183670926 0x29c1e780950167 0x12bc031804300da 0x26c310800b002e)) (q (w 0x93a00bc615008e 0x6ca031c26b0b8a 0x2ec0234095890a 0x6cc30440bb8c2a) (w 0x161423d848706ce 0x60c03840cb8086 0x188405d80cb0086 0x17f2038c0170016))) (q (q (w 0x1b410785ff012a 0x8404d85f70086 0xd14313409582ee 0x1c1407380e3072a) (w 0xbd410182090e4a 0x181a05dc10503a2 0x2cc13381430f06 0x1b428080bb079e)) (q (w 0x185400b80950086 0x11c04d86210016 0x254257829900e2 0x11c310800b00e2) (w 0xa8a005c0170c2a 0xc141698235035a 0x14fa00bc613079a 0x14dc3164047860a))))) (q (q (q (q (w 0x682038c26105a6 0xd0204ac3d1066e 0x19a2059c2d9064a 0xf6205dc2ab060a) (w 0xb6c1b9812f080a 0x32e09883cd05ba 0x32a06fc2d30015 0xc32065c2dd0dde)) (q (w 0xf341f384bb06b2 0xda43e040e38262 0xf440718403086e 0x38e1698131079a) (w 0x40609581d50619 0x5340c5823d0af9 0x1014340408b8116 0xebc21e843706de))) (q (q (w 0xc3413082928233 0x10ac292412d861e 0xdcc09a412f8fb6 0xf9c1e682db06ba) (w 0xf340974135814a 0x4d40e780a507ce 0x18b2097c00b079a 0x4bc06f840306e2)) (q (w 0x1882097c00b079a 0xfac08c413582fe 0x4d40974119883e 0x90c064412f8bba) (w 0xd642ed82a1053e 0x131a09ac3cd060a 0xabc186414186e2 0x3c409a414d8256)))) (q (q (q (w 0x15b4150811f09fa 0xc141e683590bb6 0x12bc08c85fa81e3 0x10141cc85fe8233) (w 0x1e6c0a5851107f2 0x794201411f895e 0xa34078815f023e 0xf34113814d01d2)) (q (w 0x1f6c0a08776826b 0x4d42fd81191036 0x534074828d01e2 0x47a078c3cd044e) (w 0x50407f84030d02 0x3e43f4804d06e2 0xf3407480f10ab6 0x2c310822702be))) (q (q (w 0x2c04b812f01be 0x864080400b825e 0x3a6197835681bf 0x160648005094d) (w 0x17ea064c12101b1 0x3fe31080f18f76 0xac40a98587000d 0xdc2bb85808203)) (q (w 0x2f406780d100f6 0x14c32b82bd04de 0x2141f6810b00a2 0x94416f81010002) (w 0x91400581b90562 0x18840bf8235060a 0x62da80ff0c2a 0xde0cb872105e1)))))) (q (q (q (q (w 0x1772029c0c50545 0x5e412a40018002 0x12240bf85010b8a 0x430a829d0c42) (w 0x1ec2bc800a80f7 0x62ee80010c2a 0x14a03dc0c901ad 0x56c361405385c6)) (q (w 0x362042c78f00f6 0x76c255803d0a0e 0x31636481fc817b 0x3261fb83f10699) (w 0xd341b481c10179 0xc143c783f707e2 0x113c256821d010a 0x33e073820c817b))) (q (q (w 0x195c336811303c2 0xeec1f6810b0e5e 0x35e2da8191017a 0x9da07fc2850159) (w 0xec40b7861d08ce 0xb424f8421035e 0x1f7c106861b00be 0x195c0f0821d0322)) (q (w 0x9240a1810b05ea 0x4e1f680130dca 0x4c30d80ff0c0d 0xfb437282490286) (w 0x2fc2c183fe8027 0x108420e80d10762 0x1f7c106805f00aa 0xbd432b81e107da)))) (q (q (w 0x13dc30440558216 0x1542fd815909f2 0x35c0c880bd0026 0x9430e40138b6a) (w 0x15cc1a640258c36 0x11ec04283f707e2 0x10841d8802480ab 0x1c6425684e706c2)) (q (w 0x42c1f68367043a 0x121c23d847900aa 0x2c31080130b6a 0x372009c6150002) (w 0x1324012c3230192 0xf43c784950ae6 0xab 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,125357211844734),(1,8449424030210529992807),(2,72241361272592638654390301),(4,1044961019644944517),(5,15301853280),(6,125357748953229),(7,3854123343347265309816672395558940),(8,882798445429039148),(9,1026926276612816920),(10,3579064689608527888401),(11,869294242341322780),(12,3837359664878852579345),(14,292185285143085361321910534168),(15,31435650271093774254186537),(16,4362510361),(17,100616656592982),(18,70729097053804045567098908),(19,1044943977483362406),(20,325348827401290810495617364372725725077607),(21,9076667383459068944550),(25,63778216502048674079121540),(26,106115154387097),(27,4989928379747691700901810633252900),(28,6789163011583706447916),(29,1153047412648255532),(30,79724055724060),(31,846776789799190556),(32,120960776052780),(33,17248010336),(34,1071986469457674284),(35,1153056759436812414),(36,567514579031277584),(37,69218087537905726451449884),(41,75565944246595955408748572),(42,55616823354861077911666716),(43,2555858464182674232437941324750878),(44,8523259954),(45,57180510822417),(46,468422744657371153),(48,120959433646176),(49,58035117864590535848984604),(50,9076770962402073321622),(51,56630687899686),(52,42540123653067608339101475412367958113),(53,7969894260935218315433),(54,77379185420062662083739677),(55,77380034168492422027870305),(56,869294242341322796),(57,117658147291287),(60,12685058076),(61,66497856856301174167797788),(63,31435613377605626633723932),(65,55315034729915870999707672),(68,9076770979995400216723),(69,4989950664784203804821703183507559),(73,7969961829223414095968),(74,137998977974368),(75,869295344738877536),(76,38084963639904218875502608),(78,1108014716318695526),(79,127558718603469),(80,8449437547608025669768),(81,9445602263833748349054),(82,122610244370528),(83,291314940212257164173042673835815964221465),(84,824258248953741414),(85,470472832268456844783858786454),(86,7416419872882415575084),(87,6789226075725204103294),(88,8449509606301105332326),(89,869295343665135712),(91,65289373785574159936569476),(92,14765711456),(93,869299193835241598),(96,10671579164),(97,10403078172),(98,574463724614227013619386826888),(99,9224241334948629471376),(101,7969862739584237944928),(102,2398315445104255729693),(103,28714312726302403764486160),(105,1058449278807031852),(106,869295891608764444),(108,801719906965225500),(109,463904850170945558),(111,77378373754325563443871772),(113,869278849178533932),(116,9445858983856384753760),(117,106115154485344),(118,1031434826929086567),(120,12080422953),(121,57430913236229549085499544),(123,16845996158),(124,7121298997547969658976),(125,8191178615430451503132),(132,35736879603729),(134,117654254182425),(135,56631157776457),(138,125907571646617),(139,106113677910044),(141,8560226109437798056039),(142,95668317397088),(145,106113677860892),(146,88520954478620),(147,106113677795356),(148,88520417607708),(149,106113677393948),(150,5192774760820683624580227599106092),(152,106113677860960),(153,869298094457823328),(155,125907571646627),(156,1058471818594418790),(157,1031434827734335590),(158,619044375591205962499971268711),(159,100617462030469),(169,103366241050668),(170,125905155678252),(172,99517145063468),(174,125905424130092),(175,869287645271605344),(178,7969898766733868572716),(179,8449433042359063699500),(180,1062975421308510252),(182,6641584561993418833965),(186,423386197419933721),(187,12148088876),(189,92919941062758),(190,495211682826314932099215589400),(192,8449509606851800801382),(193,14831845404),(194,100616522457190),(195,869295343664939052),(196,860279899013005438),(198,619041354936836862716524388455),(199,819750800901554279),(201,4353724369459785146409),(202,815244451554623516),(204,3800358072196287201305),(205,869295344738631724),(207,531481937547092015),(208,138004414529632),(210,9224403479381037998243),(211,869298094457921632),(212,855784546662424678),(216,7969898771131109802080),(217,140753461764222),(218,200663959322640),(219,1067481769916956873),(221,11745452076),(222,137449892577308),(223,9224444023324233981996),(224,15771983916),(226,8670771446647633502252),(227,1941631),(228,129205368488099),(229,1053937981793255469),(230,810740302977589293),(231,1153027620230922284),(232,13422501913),(233,56826007541490426420437036),(234,106115556016156),(235,8707709976289287110700),(236,8707655929794820931628),(238,8707709976288884260908),(241,129207985283116),(243,15906676780),(244,1126035162142490787),(246,12953493673),(248,8671001142324062609452),(249,131403519107230),(250,963840147165290584),(251,8560320698775344799788),(252,6778331172),(253,8449478081104519176294),(254,108312969625746),(261,125908847100037),(264,11879563308),(265,106115020038270),(266,869294244153262124),(267,9445795942807652130918),(269,6789163018731337588780),(270,11879653420),(271,106114751537196),(272,1071980970558169190),(273,129207985676457),(280,216057659162675),(291,118760409923612),(293,1044961021121699993),(294,135255098613907),(301,1031440325762523282),(302,463918595274432567),(303,106115490029721),(304,106115557138476),(305,1062975419094163500),(306,990901882338869345),(307,56631627194404),(308,127558718480585),(309,58035154771594429952524316),(310,9445804926914612150369),(313,60480052453449),(314,7932928714642730197138),(316,69218382739866198042026080),(324,986392784616701980),(332,974956),(333,106115020169260),(334,12013019161),(338,71335183515813066667647072),(340,65289890294415920385376392),(343,12953559068),(345,65289373785582407280435347),(346,9076816018191838273683),(348,1031425481885761682),(349,15906480172),(354,69823350825001),(356,4648867771588662247440),(357,572013783833829449),(359,12953575568),(360,120960708714592),(361,12953575550),(362,42540042523427078370521400097104519264),(363,7895891080516546781208),(364,106115691372670),(365,106115691053182),(366,106115691176062),(367,846774598225608748),(368,12349513756),(369,12819292286),(370,12819226750),(371,89070844805148),(373,1153027620096901273),(374,125907840032812),(381,4990047222293879285499063180378214),(383,118207567347808),(386,2056318),(394,125909249663177),(395,125907571097644),(401,698130518465937436),(402,16577388670),(404,13423403111),(405,14362927207),(407,16577650814),(408,468422194901491720),(409,4353868498943659728927),(410,14362271847),(411,16846250110),(412,15369412652),(414,16846119038),(415,9445795942808189149329),(418,6778593325),(419,16576921702),(420,17248559230),(423,118210788573280),(424,125906363785385),(426,16846201029),(428,12953559084),(429,125906699329699),(433,999917328065290387),(434,103915996053532),(435,16040050790),(436,16040943742),(437,9445777926760680521824),(438,128658095947992),(440,16040452222),(441,14026940512),(442,941364485729419361),(446,122609976205438),(447,12953460780),(448,122610245099646),(449,1031445274437165220),(450,1062975420973605028),(451,7932955736791659724953),(461,122610110759111),(463,15369691337),(464,828762947690086502),(465,15369576544),(468,106111328247849),(469,125907236102188),(473,4685909894469454659609),(476,5192774760820905012537308021637288),(478,3578997142212260896793),(480,1044961020786016300),(484,1044961021389996076),(485,119311441272928),(486,141300197212256),(487,14564270176),(488,14563876960),(490,60480119693350),(491,977398780306587745),(493,1022435326403584102),(495,1108009768114151602),(496,14698094688),(498,1108009767845380251),(500,9445602264933595545753),(504,14832853020),(505,14832738400),(507,14832738332),(512,1031423831812808851),(513,1153052361390276734),(514,122609975935072),(515,9445859000902036734078),(516,9445859000900962992254),(518,9224480053219892379774),(519,1004422578033385569),(520,1004422578033639521),(521,1004422574275289185),(522,1004422578033639551),(523,141300130111585),(524,941305654743367768),(525,128657491828933),(529,122610379268192),(530,141302211256416),(532,140753998569598),(535,119311038685280),(536,77681896472313778221187100),(538,8191345279406278180960),(539,9445732885817342558304),(540,9445732885816805687392),(541,990895282853142556),(542,9445723876418527690848),(543,15369789542),(547,15906725932),(548,1112506767919538279),(549,869290396399943708),(552,117656267792472),(558,77378373745326614687981713),(560,1108014716520284262),(564,60480052191273),(565,1044961022128455724),(566,9076870068534930620518),(567,9076870068534930358374),(568,100067638763639),(569,869287645271556124),(570,1062975417483559014),(571,69826908110910),(574,8560118012049812946988),(575,56631627194409),(582,15638241382),(583,125906229436562),(584,128108473950310),(586,15637749862),(592,89618653741084),(593,1126003273217990700),(594,103366375415961),(595,131403116462125),(602,12147064869),(603,1058450378654670892),(604,14698610716),(606,8043699254927570395180),(607,9445858987704877244542),(609,1053954471447281760),(610,16040943718),(613,68916741612301395447685289),(614,99517749035036),(615,68915708509045077676752924),(616,972877031757152284),(617,75868839964450593783120053),(618,129757741859017),(619,869295893420949548),(625,869299194304798816),(628,9224480028478732746854),(631,103366241099939),(632,7121298997546895679614),(635,100617461989529),(639,69826907660341),(640,12080128025),(646,129757741654169),(649,191582771459945444490525537852807304383796637746954268),(652,69824827285557),(653,58337681351871520808796200),(654,9445858996500970266750),(655,5192841610489831369139233959444542),(656,633891798155496993303129145440),(657,77379369892028441565323360),(660,16577650790),(661,16577388646),(663,75564985015901373464707100),(666,8117414158233327992860),(668,131400095686697),(669,633897541549340921010334974048),(672,15905841244),(675,9445858971761287086191),(677,9445859000902036758654),(678,14161297540),(679,1058473471150161964),(680,1004372544080232510),(681,114905945145417),(683,58337681405931213911490604),(688,106114751733918),(693,17248559200),(694,5192774760820905012537306947715116),(696,125906228920364),(697,15771418668),(700,53330676260889),(701,215507366297616),(706,6980149293),(709,106115154485292),(710,106115020243097),(713,55012803315553413962596396),(714,633896635150124120166683238568),(716,14765711513),(717,8707709976289622655020),(721,12617973941),(722,1031424932129742981),(723,9445602261634254635052),(733,116011094679596),(734,963840147165290583),(736,1031434827734392934),(737,828761848513101852),(738,103915995889692),(739,1026939475719372932),(744,129207985578148),(745,135802438254746),(753,1031434827733975136),(754,8523276341),(755,130307833151532),(756,869294787197820956),(758,99512580669481),(759,125905088069676),(760,106115154485276),(761,118210453495961),(762,1031430429688012828),(768,120960775897220),(774,106114550341785),(775,99517815996548),(776,8523792434),(777,106115557138460),(785,905332389907341457),(789,14429446240),(790,869299193364873260),(792,990910677895258156),(794,124806919266468),(796,106115490029737),(798,16846201052),(802,117657945514073),(803,53332152868889),(804,1062977069368344687),(805,99517145063570),(806,1044961022799724708),(807,1941626),(809,77379960349964539169898641),(811,53330676531229),(813,53330676531225),(819,100067035111527),(821,50581092016169),(822,436900846807285789),(823,103366375415977),(824,70125409069397757016703121),(825,1810540),(826,1941725),(828,617041529609068566),(829,109962437927015),(830,14765719699),(832,117661167190105),(836,9445795941159391469737),(839,7416419880578258722952),(840,1049448671051579432),(841,97866870866067),(842,6913040420),(843,35737819275309),(844,125907571605606),(846,9224241334948898095248),(847,30240126902313),(854,12148170884),(856,1031448572972048548),(857,1108014716319056050),(863,1062977070777794662),(864,9224218811452062122128),(870,15235514584),(876,129757741351014),(879,12013813892),(881,109961364119641),(882,753715),(884,968384433085423718),(885,1040492),(887,12953460894),(888,129208187396292),(892,59377185038377),(893,1044961022799323269),(894,9076870068531105128550),(898,4648863263041232551952),(901,1126006022332670106),(905,91817140617319),(906,8707894635969509474406),(907,968375087236792473),(908,7248551965),(911,1153051260939010159),(913,1126024166086426726),(914,35738288889881),(915,8412688190591131132041),(921,35737148137504),(923,391847256133091353),(924,3691421732),(928,14698610784),(929,14765711561),(932,1126035161941164215),(933,8188076061),(935,16577691864),(938,53329870954521),(939,9445602264933326987424),(940,1040476),(942,6174449700),(944,14831493156),(947,7969822202790015131801),(948,1810559),(953,125909249630372),(957,106115154387046),(960,125908578615429),(961,100617462030500),(963,48383410905113),(965,129757741654118),(967,12683935772),(972,56631627259945),(973,59380540940324),(975,128658230165701),(977,16846127320),(979,35738289020969),(982,7084396500551491420312),(983,106115490046133),(988,6752323573779983917158),(989,6778429481),(991,35736879570961),(993,436884901003075609),(1003,12282388612),(1007,53330676473887),(1010,14765719731),(1011,1031442526261944453),(1012,7121298997547969486944),(1013,103366241173541),(1015,436900846807261209),(1017,1076452128082165863),(1018,53330676359185),(1020,1031449121452834983),(1022,463918595274367001),(1025,48384350543897),(1026,7121298999747529744544),(1028,8560158544446459527332),(1032,53329871011869),(1034,6778429485),(1040,30240126771225),(1042,8523620381),(1043,574464631308560197744541761668),(1044,15705202892),(1048,74356059178275094559613072),(1054,8449514110450958409861),(1059,436897547735506969),(1063,116010826244265),(1066,572022030372372567),(1072,1112518865903722660),(1074,125908578615497),(1080,125909316739225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471332,get4 s2471332 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471332 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x74c10d81c10049 0xf402a847b031e 0x12843c780d905be 0x18c10e82590522) (w 0x42012c29d0136 0xa8c1a68323063e 0x364171805301a6 0x17dc14e83050f1e)) (q (w 0x18842bc8063004a 0xa74010809b0002 0x4630a80130016 0xa9c17284a90395) (w 0xc14061850b0546 0x192c3cd837b068e 0x8d427782550286 0x20542fc84af06ca))) (q (q (w 0x4e00080110c42 0xb82012c8150bf5 0x188400880250516 0x20542d740258002) (w 0xf6c1c540538a02 0x1561bb83c50442 0x1d0a031c10d0b69 0xd1430d80630ce6)) (q (w 0x2440544063895e 0x53c1eb8267000e 0x4fc3c1806b0286 0x16dc304829d04fa) (w 0x20c2d8406b868a 0xccc3824083848a 0x80c10481a90c16 0x44432d82f5057a)))) (q (q (q (w 0x15432280830532 0x11ec2c2405586ce 0x14c031806b00aa 0x18840098025095e) (w 0x600880010016 0x2c009c4af0e31 0x631080010022 0x1834278808b00a1)) (q (w 0x4614182d9064a 0x117416d402586e2 0x112a029c3e905ba 0x10a4186840901de) (w 0xd2418282d3055e 0xc2407781f280ab 0xabc2a584090616 0x129a031c30505a6))) (q (q (w 0xa84136852f0386 0xc3427e85d3024e 0xb4c18282af00aa 0x20e113806b8692) (w 0x99c00981470bae 0x40058621102a 0xc4409382da810b 0x2a6309808b8612)) (q (w 0x158416d81170615 0x184c14380a9044a 0x4e1a480130bba 0xa1c40487f300d1) (w 0x4c00540a9844e 0x11fc31080850002 0xe1c20840138c42 0x152a042c503067a))))) (q (q (q (q (w 0x45c22540bd860a 0xd241b380bc817f 0x4e0098001068e 0xbbc30980a3007d) (w 0xdfc169830c8147 0x48c061c1d50692 0x34627e80bc8193 0x15b427e812701b1)) (q (w 0xb4c0ea834900aa 0x45c093800e80ab 0x1772007c2d303aa 0x35e00085b5051a) (w 0x16d4000801309ad 0x21420140d781ae 0x44012804f0a3a 0x101c27e82de8023))) (q (q (w 0xd241bf85390772 0xd6416983050322 0x41418607004b 0x13e2da80d70026) (w 0x7541a4837f0115 0x22e0a48811010b 0x13c04584d70b5d 0x4005862101ae)) (q (w 0x26c02a404f8026 0x1441b881b306fe 0xd240618117024e 0x87c11d80d880a3) (w 0x7541a4830c80ab 0x154007805505b2 0x4c0288000801f 0x1d540054051809e)))) (q (q (q (w 0x2e2fd804f00a2 0x1772027c34900a5 0xb4c1844051850e 0x144130834906fe) (w 0x600080130016 0xcbc19e83810811 0x2c2f6800080a7 0x1bba000c6210026)) (q (w 0x2e18682a30182 0x188425786eb0001 0x15607980be8027 0x1c9a045c0510b85) (w 0x130423b40c1909e 0x35e3ac80008187 0x60c06f812b0a41 0x143c2b580131042))) (q (q (w 0x66c30340d98002 0x3662da801301b2 0x364009829b0bf5 0xfac2a8843681b3) (w 0x11c41e885330a8a 0x4c418782bd042a 0x4c01a8001043a 0x36606c856b051a)) (q (w 0x16d206ec1770bf5 0x18540bb80df8a02 0x188206cc0d90026 0x26c000850f02fa) (w 0x171a077c02304b2 0x3bc24a8039004e 0xa1400983d1064e 0x9e06c80230722)))))) (q (q (q (q (q (w 0x2b434780c50361 0xa14013849f005a 0x3641e88013043a 0x43b482d0804f) (w 0x181c28c861c8073 0xe601c80010bf6 0x19d40ec86670929 0xe24006847d0356)) (q (w 0xa2c26580c1109e 0x4c10e803902b2 0x3601380d907a2 0x1a540a18713035d) (w 0x1d041a6402788f6 0x143c01383130ae6 0x87424f86210002 0xf4401681b10026))) (q (q (w 0x1652006c0d9001a 0x10bc0dd869d09a6 0xdfc096862d09c6 0x8d400982610ad6) (w 0xaf417e851e804f 0x169c000850f004e 0x9e009837f0ad6 0x1772016c0130c61)) (q (w 0x6f429a400d801a 0x1eec00640398f46 0x15ac2d340ad8c42 0x644009829306fe) (w 0xb2062c00d0183 0x31413080010ed2 0x644013402d8026 0x1da401680c5001a)))) (q (q (q (w 0x162c2fd40278002 0x9e0568013004e 0x12dc31681a10945 0x4c0608359059a) (w 0xb60068027079e 0x12f402282bd0185 0x116000850f0026 0x8e434a81430b25)) (q (w 0x106c2568007008a 0x1d04227838b07e6 0x162c2dd81530c62 0xf3c016826102ca) (w 0x4c3108489004e 0x73a013c00d0322 0x9c09880010a46 0x43b4856b0026))) (q (q (w 0xb616781ce804f 0x168a01cc3d10071 0x4c0204045852a 0x35a020c62101e2) (w 0x106006804107d6 0x1842056c0270c29 0xb1c060c57b0462 0x1c943df82c50586)) (q (w 0x1eec05680010a1e 0x188402083d10b6a 0x8cc2894041801a 0x16ec02284cf0862) (w 0x4c26885c5079e 0x64401380410306 0x37c056400d801a 0x11617386c0804f))))) (q (q (q (q (w 0xe2006c00d004d 0x1040c1800d024a 0x4c020878f0026 0xb3402a8556801b) (w 0x372013c28103aa 0x143c00984f5045e 0x17ea01cc6070002 0x13d41178453096a)) (q (w 0x143c31080130912 0x1772020c6070002 0x429980410072 0x1dec3dd85dc8073) (w 0xe42c585fb0c42 0xd401340558026 0x1772013c0130072 0x17ec02a80270f32))) (q (q (w 0x4c31080390b16 0x17740a181f8804f 0x1714135866f0f5a 0x16d4010829d0bf6) (w 0x9c30a86210026 0x65402085dc804f 0x14cc00985c5094a 0x16f2009c0270002)) (q (w 0x181c14280230e2e 0x1642ee822d045e 0x9c00985fb0f76 0x3400086210a1e) (w 0x341f680d68003 0xe8413a40018002 0xf1c374808d0566 0x17ea006c0350506)))) (q (q (q (w 0x1134000401389fe 0x9e04585d68047 0x201cc5f50001 0xce400040418ae2) (w 0x1661fc817480ab 0x1c8a025c04b0001 0xd9c236408b81ee 0x41a3843f0922)) (q (w 0x27c23084c2815b 0x41a3843f091a 0xc9c18e808a818b 0x584056845b0d32) (w 0x22e000843f0922 0x142c193837b0275 0x27c07b846d0e46 0xd1c21f848d06ce))) (q (q (w 0x1ab404540ad8002 0x421f84910df6 0x100430782528117 0x124437d828b02c2) (w 0x1a06bc001087e 0x8e411b83270fce 0x2b4125846d0a12 0xd1c21f848d06ce)) (q (w 0x170400040d98002 0x1a4c1f2834c81bb 0x1c543eb8461010e 0xc5c0f3832702d2) (w 0x14ac21f848d013e 0x3d420940ef8002 0x2ac04786ee81e3 0x1afc15280f903fa))))))) (q (q (q (q (q (q (w 0x1bac25686d9042e 0x1234299852b05f6 0x20940d380010ad6 0x9ec2f881fb0a1e) (w 0x2047c0010466 0x127400040ab8ca6 0x3fe18c800081eb 0x2080c1610001)) (q (w 0x79c00041118936 0x45e22080008227 0x208cc4430001 0x117c000411f88aa) (w 0x49622c80008243 0x2093c4570001 0xc74000412b8642 0x4be01184b0825b))) (q (q (w 0x209ac4990001 0x5ac000413b82ae 0x5060b18000827f 0x20a3c1510001) (w 0x12cc000414988b6 0x8e01186908297 0x20a6c6fb0001 0xc54000414f8782)) (q (w 0x54e41e800082a3 0x20abc8610001 0x7c4000415985da 0x5863cf800082b7) (w 0x20b1c3850001 0x143400041658f02 0x5de247800082d7 0x20bcc20b0001)))) (q (q (q (w 0xeac000417d8d66 0x62e2a7800082ff 0x201dc03b0001 0xd5400040a18142) (w 0x6561a88000831f 0x20cdc63d0001 0x1b64000419d8e2a 0x68e24680008343)) (q (w 0x20d3c3170001 0x10fc00041a98d32 0x6b623a80008357 0x20d8c7730001) (w 0x169400041b989aa 0x6f62f180008377 0x20e1c6f10001 0x4e400040ed81da))) (q (q (w 0x72e20080008273 0x20e9c3830001 0x193400041d98446 0x77e358800083b7) (w 0x2001c0030001 0x4dc00041e58f16 0x79e12d8000826f 0x20f4c1e90001)) (q (w 0x219400041818302 0x6de0db800083df 0x20aac1550001 0xf2400041f183ee) (w 0x5a60b4800083e7 0x20fbc8710001 0x59c000415d82ba 0x7e613c800082cf))))) (q (q (q (q (w 0x20fdc39f0001 0x11ac00041ff86d6 0x45608a80008407 0x2102c2b90001) (w 0x17bc000420986b6 0x8362e880008417 0x2107c6890001 0x2c4000421584c6)) (q (w 0x27604e80008163 0x2004c0090001 0x9a400041a5834a 0x8661d18000842f) (w 0x20f1c1e30001 0x1fe4000409f813e 0x2b611980ac8003 0x177210dc27d0bb9))) (q (q (w 0x18520c0c21b0302 0x6062da81810f86 0x186a0f4c53d03d1 0xc14285421b8776) (w 0x3dc03a850a843f 0x1c062832705fe 0x5240bd812d0a9a 0x6ac24a814d104e)) (q (w 0x16b203ac1a9068e 0xfdc1a640c58d3e 0x14f40c78825071a 0x1844116817d0a16) (w 0xddc29485150356 0x13a20a4c6470c3a 0x142c14e861505a6 0x14a41bb8149060a)))) (q (q (q (w 0x16d40d586470c3a 0x193c0d641498c0e 0x5f63c385dc82f7 0x6a430d81d102f6) (w 0x7440be417b8a66 0x5f60de81010c36 0x50c0be87390bf5 0x16d4303817b031f)) (q (w 0x22c148417b8292 0x1e1c2ee807502be 0x16d40d4861b03a2 0x5240c7817b0292) (w 0x16c203ac5b50c0e 0x71c0f2408b85ae 0x7f415a81608293 0x1bc0938155098a))) (q (q (w 0x6ac0d1809f0416 0xad4003406f8a56 0x5ee095826482bf 0x2441b180f100ed) (w 0x3c611f837702be 0x17ea09cc1390699 0x57e03a808f811e 0x7940d0818102f9)) (q (w 0x1040af86eb095a 0x1062da80750bf6 0x5241df87870c35 0x8430a877b0bba) (w 0x57e03a85b50082 0x5f630d81d10f0d 0x1dec2ee815f0432 0x1d402080210c2a)))))) (q (q (q (q (q (w 0x7141a640418b6a 0x15340ac818502aa 0x14ac11d821f06f2 0x1d220afc1ab02d2) (w 0x20a403a852b0356 0xaec2238041060a 0x1be403a804102be 0x17740be81e5095a)) (q (w 0x17ec01086150ef6 0x10403a85b5015a 0x8bc2c685fa8043 0x843038611045a) (w 0x35c00940418a1e 0x1e9c02a40138042 0x17ea03ac6070586 0x4c2ee80750326))) (q (q (w 0x143c02086150586 0x61c01040138c0e 0x7340ce40418026 0x79419380758342) (w 0x914010800d006a 0x4c0478041038e 0x44c0d3806e801b 0x4c20b802101de)) (q (w 0x108c2764041801a 0xe9c1088599084a 0x44c04683770126 0xf4429581a301de) (w 0x10600980410042 0x1c0cb816f0f71 0x13dc24581430276 0x17740dd82070c36)))) (q (q (q (w 0x17ec30a80dd01ae 0x454058406f8042 0x12b403a408f8042 0xf1c03ac6eb064e) (w 0x24e04782450042 0xd340b681850139 0x5943eb83df03b6 0x840468377074e)) (q (w 0x6ac04f808f0a56 0x52404980750346 0x1be037808f048a 0x6ac0d1809f0271) (w 0x34037804080eb 0x1b7c391400d8026 0x7a40b280068027 0x17ea020c379049a))) (q (q (w 0xc9a037c02101b2 0x4540a686fd0026 0x4e0d5846d0042 0x6241e9839b0819) (w 0x1d41bc81e90082 0x68c236846f0026 0xd1c01081ab06ce 0x340378245060a)) (q (w 0xaa401980b6801b 0x752009c1790712 0xabc1444021904a 0x1ea019c23b059a) (w 0x21c0bb40418f1e 0x74a032c4f700ca 0x7cc0c5834d07e2 0x1d0a037c0f502ba))))) (q (q (q (q (w 0x191203ac4510ed2 0x434303407b83f6 0x1bc03a8082810f 0x78c2f3406f80f6) (w 0x14141bc854d02d2 0x3fc3b4808f871a 0x27608b834c8127 0x6c2049c0930109)) (q (w 0xa4c049811902aa 0x7ac164409380de 0x5d400a80db07fa 0x17fc0b984690102) (w 0x342fb85af0bae 0x21c06285b0802b 0x1d40fd8015802a 0x1ec03782ef0126))) (q (q (w 0x1d64069834c80eb 0x23c1f583f707e2 0x4f203dc0ff03aa 0x34157870b00e6) (w 0xb341c6819b09f6 0x21e33585dc80e7 0x7ec04383eb00e5 0x1ce07f807b0bf6)) (q (w 0xd3203dc4ad0371 0xabc01981c902a2 0x1d40398119059a 0x1504035406f80de) (w 0x5cc0cb82010372 0x3424182ef007e 0xfac1fb83f1013a 0x50c09f854d071a)))) (q (q (q (w 0x3fc11a802704aa 0x184c01c8209048a 0x79a013c0550be2 0x9c037403986f6) (w 0x3cc05f8804804f 0xfe16682af0502 0xc14005c3030015 0x1be035834905a6)) (q (w 0xf4c0b581c3036d 0x1bba039c13501fe 0xcc207830701f6 0x13c09185f3059a) (w 0x34403740338506 0x13e157804f0692 0x49a013c073004d 0x141c120812503fa))) (q (q (w 0xdc426c822b018e 0x13c035830500de 0x184c12f406f855e 0x3fc1e7824680eb) (w 0x4040ef4027804e 0x14c1be8004811f 0x11c05e80bb0546 0x8d415582d3060a)) (q (w 0x19e408d4005865e 0x17fc2fb83610102 0x3fc0838755108e 0x12b40904053801a) (w 0x8bc12485490286 0xfb402985b10b5e 0x20c2029c64501fe 0x8fc4128325015e)))))))) (q (q (q (q (q (q (q (w 0x89c3118153000e 0x7ec19580530502 0x4dc07f80f5004e 0x4d40294081801a) (w 0xc141a484be80a7 0x1fbc2ff83f907f6 0x4d40a740938eaa 0x16bc043875d0286)) (q (w 0xfb432280530126 0x7ec013808101fe 0x40431a808e80a7 0x100a040c053050e) (w 0x130441282d30692 0x3430585e108d2 0x48409f802e811f 0x46c38c84ad067e))) (q (q (w 0x3407f81350692 0x1fbc1fc808f0766 0x19141f6842106c2 0x9c2017c027020e) (w 0x209419282d90e26 0x9ec11985dd0906 0xbe0068027005e 0x1304151834904d9)) (q (w 0x22c234830505a6 0xaac11a85ad0b62 0xbc15587af001a 0xa8c253826c805f) (w 0xaac18282d30542 0xcd4017408b846a 0x34040805303f6 0x14e09a8202805f)))) (q (q (q (w 0x7dc1f6807b0a91 0x14a013c02f004e 0x862017c3d301fe 0xc40d74027804e) (w 0x4ac0eb803d0cce 0x44c0bf815d03ba 0x34113802703aa 0x17a428b8610807b)) (q (w 0x14e41285fb001a 0x20940298035007d 0x2741f18076807f 0x1f5c078809106c6) (w 0x5ec1328007025a 0x3429683770652 0x1ee078800680ef 0x852040c02700ed))) (q (q (w 0x5a403d408f8226 0x2041fb83f1013a 0x44c194852d011e 0xd3203dc00d004e) (w 0x18040ac815b0972 0xf5c010837f02f6 0x14c03d8769004e 0x66c0d24021904a)) (q (w 0x14c1bb802700ee 0x1dc1f5808680ef 0x9c3718451007e 0xca010c5fb0042) (w 0x14c0108825055e 0xd8410785d68043 0x177c011803c8067 0x16dc30487550752))))) (q (q (q (q (w 0xf201fc0270bfa 0x8404282930222 0xea40898032807b 0x16bc2fb88470692) (w 0xdc400086708067 0x7cc272812506ea 0x44c088815d0076 0x14e3aa85ac8003)) (q (w 0x14c1de80250b61 0xcc1a4837f0002 0x1b8c010803f007a 0x840078001804e) (w 0x1fbc1fc8046801f 0xdd2012c5af0692 0x57401d80ab03e6 0x44c01382810222))) (q (q (w 0xee3aa85b68067 0xcc02983bd0b69 0xc94012803b0692 0x3c01086e30002) (w 0xcbc0314001804e 0xd240418293002a 0x9c371802105de 0x97439b400f8002)) (q (w 0xcbc3a585ff09e6 0x17f42d785f7004a 0x16d200ac00d004e 0x8400780150eaa) (w 0x18a007c0270dc6 0x1ac157823b0016 0xd2419282d9060a 0x2e010800f0002)))) (q (q (q (w 0x12fc10783f90831 0x15242988053095a 0xd241f6874b0cd6 0x3c192800b004a) (w 0x8401386e30002 0x1a41b480288003 0xa340888227061e 0x2e0068349004e)) (q (w 0xabc17584df00dd 0x3241a4804f00d6 0x1a41b8860c801f 0xa3408882270016) (w 0x2e0068349004e 0xb4c1ac859b0771 0xfb437282490286 0x2c089837f0042))) (q (q (w 0x42fd800f0692 0xfb404340158042 0x3c2fd800b002a 0x42005c0010042) (w 0xb6414180350692 0x84000800b001a 0xb540a582a48003 0x9c0fc8133001a)) (q (w 0x4315400b8ad6 0x200c2fb400f8c3a 0x9c1c886810b5e 0x442f286068023) (w 0x177400081110016 0x30c272400b801e 0x3428886eb095a 0x89c14687e9057a)))))) (q (q (q (q (q (w 0x10e2008c56b0222 0xfac16583f90aa6 0x19ec2ef83b50eb2 0x15ac09880270022) (w 0x4007800b001a 0x3e0be85b48017 0x11da008c0270016 0xb415e83730e3e)) (q (w 0xdfc2b58511039e 0x1bac2568131001a 0xf2c04680b4802b 0x1d9c20a40218262) (w 0xf841418021086e 0x4c42b5860707a2 0x17ec34f875907d6 0x440058001002a))) (q (q (w 0x9c194834e8017 0x19d429d4011801a 0xb6c1b9820f09d6 0x16d200ac227079a) (w 0x17ec23986071042 0x404b80010016 0x208406a40218016 0x400585d90526)) (q (w 0x962fd80210b5a 0x17840d984c104e5 0x842ef80250022 0x9c000800b079a) (w 0x46013800f001a 0x44411380150a35 0x32010c1310322 0x32c201402580ce)))) (q (q (q (w 0x942ff84050796 0x842eb81730a72 0x17dc01385fd079a 0x543ab4021801a) (w 0x4c41e68111051a 0x38c34f85dc8053 0x2c30380210052 0x4405980010022)) (q (w 0x168a000c0010016 0x14441280010c26 0x9c007400b8002 0x1d2c00080750016) (w 0x47c285400b8a66 0x9540cd838d0892 0x15141f580b90072 0x14cc00082350556))) (q (q (w 0xe32007c00d0016 0x82401c825503fa 0x4611a81830876 0x401381ed0bbd) (w 0x40408880a88043 0xd242888001004e 0x12042ee800d001e 0x2014c00d0042)) (q (w 0xbe400a402d8c72 0x241294015805a 0x5407c804d0062 0xa1c08882270142) (w 0x2600080270202 0x5c00287fd0bc1 0x341a4800100e2 0xa401080090b5a))))) (q (q (q (q (w 0x9b41514009801e 0x8d415582d3060a 0x1faa00ac0010692 0x2f2010c2350556) (w 0x52014c5b9065e 0x2423484c1001e 0x1643134015801a 0x5c16980050806)) (q (w 0xf34000802700e2 0x11a426081730b6e 0x200bc00d004e 0xa400681990042) (w 0x3c1e684690982 0x5400b8025001a 0x34007800902e6 0x40f685d88013))) (q (q (w 0x82404540158012 0x41a482ab00aa 0xcc43054017801e 0x6c2408071000a) (w 0x3c00083490146 0x540138609002e 0x1600680090b62 0x4002800f0425)) (q (w 0x260f68000800b 0x1d2c298854707a9 0xd2405180090cf6 0xac0b78259004e) (w 0x14005832505b2 0x12004c00d0002 0x6004800101d6 0x2606f80058c2a)))) (q (q (q (w 0x1772005c1010999 0xa74005804b0f86 0x16d400480050af2 0xb0c303400b8002) (w 0x65412a80790e4a 0x40400285b5053a 0x154004400f8012 0x4fc0948044802b)) (q (w 0x66c03c80110276 0x1da4008c29d099a 0x1ccc2ee40178b6a 0x2400a8017020a) (w 0x142da800b001e 0x340cf8704801f 0x2c0c18010802f 0x182a008c0050012))) (q (q (w 0x130425680a704e6 0x294204840302ae 0x7640ff80f7069a 0x2408087830222) (w 0x1c9415e82f50402 0x3c021806d0c36 0x1408280150432 0x4006800b0022)) (q (w 0x5408287330bba 0x262da80050022 0x16640fa400b8136 0x2428b875907d6) (w 0xcdc0df400f801a 0xe2c003816106d2 0xf1c0b280890972 0xca4089832f06ee))))))) (q (q (q (q (q (w 0x460068009005e 0xd3428383f10081 0x574096820d024a 0xbc01185df02fe) (w 0x9ca00ac0090226 0x87419683610c92 0x3424081130222 0x4430e80150bba)) (q (w 0x33c3364015801e 0xbd4210805f03c2 0x541f6810b0cae 0x16c0244015800a) (w 0x14443ef869708c6 0x120400e800d0902 0x3428880730c36 0x5400780090016))) (q (q (w 0x3b430d400b800a 0x5600680090776 0x542ef81fb0bc1 0x2e00583b10776) (w 0x56004802f0c35 0x3e00780110c39 0x43c0b880e50091 0x21542318467072e)) (q (w 0x1444241800f0032 0x3e006800b002a 0x67c07381b5025d 0xbcc08487190cda) (w 0x120c002800f0216 0x3e00685110016 0x18542fd8207003d 0x3c000800d0906)))) (q (q (q (w 0x4d410b400f8016 0x3c1d7821b03de 0xa2c3078204801f 0x3400481cb0006) (w 0x30402440038bba 0x118c233819f02e6 0x1e9c39987f50206 0x1444241824500aa)) (q (w 0x3c0058005001a 0x8341b681da8017 0x2400583e107a2 0x2e4009400f8222) (w 0x2400583d10cfa 0x15343b083888023 0x50c0a381410bf6 0x2400583d1001e))) (q (q (w 0x1ccc0b3400f8bba 0x10d414780fd023a 0xcb403e8361016e 0x43c1da83f9072e) (w 0x1428885fd0bfe 0x86400784830322 0x5e400387e50172 0x2400583d10cfa)) (q (w 0x42009c00d0002 0x10f2000c001051e 0x6fc08e84db09ba 0x2c1e8816703e2) (w 0x1fa008c0090296 0x340a28483019a 0x4c0008011002b 0x1f94366800702c2))))) (q (q (q (q (w 0x19f40bc87a3071e 0x6441f0800507a2 0x240058219001e 0x2640d985f68003) (w 0x10c1b481090dca 0xf84002834d0ed2 0xfcc0c183eb001e 0x46004800d0016)) (q (w 0x45c1b481c10955 0x14c40b1838b02c2 0x543ae85450286 0xf8400283d10ed2) (w 0x2c33a83eb001e 0x600080090022 0x15400040038006 0x1c032818c801f))) (q (q (w 0x5e43d1816102ee 0xfac030874f0cfa 0xf443758759095a 0x644005800107c2) (w 0x1e0018009001a 0x11a40b9869700ad 0x81c24182f101c2 0x17400b4011801a)) (q (w 0x1824074860b076a 0x120c28882190086 0xaf400580950006 0x2e006800901c2) (w 0x13dc1928143006d 0x44005827f0466 0x120c000873305e2 0x340048003040e)))) (w 0x28007001e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h33 h56 h58 h60 h62 h64 h74 h93 h106 h120 h122 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471332 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1182,Z2409,Z4027⟩,⟨Z503,Z1425,(R u60 Z2655 60),Z503⟩,⟨Z764,Z1647,(R u121 Z2940 121),Z764⟩,⟨Z952,(R u121 Z2109 121),Z3417,Z952⟩⟩,⟨⟨Z179,(R u120 Z1223 120),(R (R Z2461 u64 64) u176 176),(R u33 Z4091 33)⟩,⟨Z553,(R u93 Z1495 93),(R Z2697 u124 124),Z553⟩,⟨Z795,(R u106 Z1758 106),(R u57 Z3015 57),Z795⟩,⟨Z1000,Z2214,Z3823,Z1000⟩⟩,⟨⟨Z290,(R u121 (R u93 Z1279 93) 121),(R u121 Z2519 121),Z4161⟩,⟨(R u93 Z628 93),Z1559,Z2806,(R u93 Z628 93)⟩,⟨Z859,Z1868,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z859⟩,⟨(R u93 Z1058 93),(R u60 Z2243 60),Z3959,(R u93 Z1058 93)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z1363 u28 28) u155 155),Z2594,(R u71 Z361 71)⟩,⟨(R u7 Z713 7),(R u93 Z1591 93),(R u120 Z2902 120),(R u7 Z713 7)⟩,⟨Z905,Z2011,Z3262,Z905⟩,⟨(R u7 Z1137 7),(R u101 Z2316 101),Z3991,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1196,Z2418,Z4038⟩,⟨Z523,Z1432,(R u60 Z2662 60),Z523⟩,⟨Z772,Z1654,(R u121 Z2944 121),Z772⟩,⟨(R Z964 u67 67),(R (R u106 (R Z2166 u74 74) 106) u122 122),Z3506,(R Z964 u67 67)⟩⟩,⟨⟨Z184,(R u120 Z1227 120),Z2466,Z4107⟩,⟨Z577,(R u93 Z1499 93),(R u101 Z2745 101),Z577⟩,⟨Z799,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z3039 121),Z799⟩,⟨Z1012,Z2220,Z3868,Z1012⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u121 Z2532 121),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z647 u69 69),(R Z1577 u29 29),(R u120 Z2836 120),(R Z647 u69 69)⟩,⟨Z879,(R u101 Z1892 101),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z879⟩,⟨(R u93 Z1067 93),Z2254,Z3965,(R u93 Z1067 93)⟩⟩,⟨⟨(R u71 Z367 71),Z1381,(R (R Z2619 u35 35) u179 179),(R u71 Z367 71)⟩,⟨(R u71 Z733 71),Z1597,(R u120 Z2909 120),(R u71 Z733 71)⟩,⟨Z909,(R u120 Z2049 120),Z3300,Z909⟩,⟨(R u7 Z1148 7),Z2325,(R u33 Z4003 33),(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R u120 Z1212 120),(R Z2430 u103 103),Z4045⟩,⟨Z535,(R Z1443 u124 124),Z2677,Z535⟩,⟨Z777,Z1658,(R u60 (R u57 Z3001 57) 60),Z777⟩,⟨Z970,Z2170,Z3610,Z970⟩⟩,⟨⟨(R Z189 u67 67),(R (R (R Z1256 u9 9) u17 17) u29 29),Z2480,Z4140⟩,⟨(R Z593 u74 74),(R u93 Z1531 93),(R (R (R Z2776 u38 38) u53 53) u56 56),(R Z593 u74 74)⟩,⟨Z803,(R (R (R Z1842 u34 34) u35 35) u164 164),Z3105,Z803⟩,⟨Z1020,(R u60 Z2229 60),Z3943,Z1020⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1337 u74 74) u122 122),(R (R (R Z2563 u49 49) u58 58) u178 178),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R (R Z676 u30 30) u142 142),(R u93 Z1582 93),Z2843,(R (R Z676 u30 30) u142 142)⟩,⟨Z894,(R u101 Z1933 101),(R (R Z3234 u64 64) u191 191),Z894⟩,⟨Z1103,(R u106 Z2262 106),Z3973,Z1103⟩⟩,⟨⟨Z386,Z1389,Z2643,Z386⟩,⟨(R u71 Z742 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2922 57),(R u71 Z742 71)⟩,⟨Z924,(R u120 Z2056 120),Z3357,Z924⟩,⟨(R u71 Z1163 71),(R u106 Z2362 106),Z4011,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨Z160,Z1219,(R (R Z2456 u64 64) u176 176),Z4071⟩,⟨(R Z545 u67 67),(R u93 Z1487 93),(R u120 Z2685 120),(R Z545 u67 67)⟩,⟨Z788,(R u106 Z1752 106),(R u57 Z3011 57),Z788⟩,⟨(R (R Z994 u28 28) u148 148),(R (R Z2195 u35 35) u171 171),Z3754,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨Z284,(R u121 Z1271 121),Z2485,Z4147⟩,⟨Z597,Z1540,(R u120 Z2791 120),Z597⟩,⟨(R u65 Z843 65),Z1856,(R u121 (R u93 Z3144 93) 121),(R u65 Z843 65)⟩,⟨Z1050,(R u60 Z2233 60),Z3952,Z1050⟩⟩,⟨⟨(R u7 Z340 7),Z1341,(R Z2589 u122 122),(R u7 Z340 7)⟩,⟨(R Z701 u74 74),Z1586,(R u120 Z2889 120),(R Z701 u74 74)⟩,⟨Z901,(R u101 Z1938 101),Z3258,Z901⟩,⟨Z1125,(R u101 Z2304 101),Z3982,Z1125⟩⟩,⟨⟨Z452,Z1393,Z2647,Z452⟩,⟨(R u71 Z751 71),Z1635,(R u121 Z2936 121),(R u71 Z751 71)⟩,⟨Z945,(R u121 (R u106 Z2096 106) 121),Z3382,Z945⟩,⟨(R u71 Z1171 71),Z2382,Z4019,(R u71 Z1171 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1184,Z2411,Z4033⟩,⟨Z512,Z1426,(R u60 Z2656 60),Z512⟩,⟨Z768,Z1649,(R u121 Z2941 121),Z768⟩,⟨Z954,(R u106 Z2145 106),Z3449,Z954⟩⟩,⟨⟨Z181,(R u120 Z1224 120),Z2463,(R u33 Z4093 33)⟩,⟨(R (R Z569 u28 28) u140 140),(R u93 Z1496 93),(R u101 Z2729 101),(R (R Z569 u28 28) u140 140)⟩,⟨Z796,(R Z1761 u97 97),(R u121 Z3036 121),Z796⟩,⟨Z1001,Z2217,Z3824,Z1001⟩⟩,⟨⟨Z291,(R u121 (R u93 Z1280 93) 121),(R u121 Z2523 121),Z291⟩,⟨(R u93 Z631 93),Z1560,(R (R (R Z2830 u39 39) u53 53) u56 56),(R u93 Z631 93)⟩,⟨Z864,Z1869,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z864⟩,⟨(R u93 Z1060 93),(R u106 Z2250 106),Z3960,(R u93 Z1060 93)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1364 u28 28) u155 155),(R (R (R Z2615 u35 35) u49 49) u179 179),(R u71 Z362 71)⟩,⟨(R u7 Z722 7),(R u93 Z1592 93),(R u120 Z2906 120),(R u7 Z722 7)⟩,⟨Z906,Z2029,Z3263,Z906⟩,⟨(R u7 Z1139 7),(R u101 Z2317 101),Z3994,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1199,Z2420,Z4042⟩,⟨Z525,Z1434,(R u60 Z2667 60),Z525⟩,⟨Z774,Z1655,(R (R u121 Z2945 121) u122 122),Z774⟩,⟨(R Z966 u67 67),(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3519,(R Z966 u67 67)⟩⟩,⟨⟨Z186,(R u120 Z1228 120),Z2470,Z4108⟩,⟨Z579,(R u93 Z1527 93),Z2748,Z579⟩,⟨Z800,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z3040 121),Z800⟩,⟨Z1017,Z2221,Z3939,Z1017⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2537 u97 97),(R u71 Z320 71)⟩,⟨Z652,(R Z1579 u29 29),(R u120 Z2837 120),Z652⟩,⟨Z882,(R u101 Z1901 101),Z3211,Z882⟩,⟨(R Z1072 u69 69),Z2256,(R u33 Z3966 33),(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z368 71),Z1384,Z2636,(R u71 Z368 71)⟩,⟨(R u71 Z736 71),Z1598,(R u120 Z2910 120),(R u71 Z736 71)⟩,⟨Z910,(R u120 Z2051 120),(R u120 Z3310 120),Z910⟩,⟨(R u7 Z1149 7),Z2329,Z4005,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨Z141,Z1213,(R Z2432 u103 103),Z4049⟩,⟨Z538,(R Z1444 u124 124),(R u120 Z2679 120),Z538⟩,⟨Z778,(R u106 Z1749 106),(R u60 (R u57 Z3002 57) 60),Z778⟩,⟨Z971,(R (R (R Z2191 u35 35) u41 41) u171 171),Z3613,Z971⟩⟩,⟨⟨(R Z190 u67 67),(R u121 Z1265 121),Z2482,Z4141⟩,⟨(R Z594 u74 74),(R u93 Z1532 93),(R u120 Z2780 120),(R Z594 u74 74)⟩,⟨Z804,(R (R Z1843 u35 35) u164 164),(R u62 (R u57 Z3106 57) 62),Z804⟩,⟨Z1021,Z2230,Z3945,Z1021⟩⟩,⟨⟨Z334,(R (R Z1338 u74 74) u122 122),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),Z334⟩,⟨Z680,(R u93 Z1583 93),Z2847,Z680⟩,⟨Z895,(R u101 Z1934 101),Z3240,Z895⟩,⟨Z1121,(R u106 Z2264 106),Z3974,Z1121⟩⟩,⟨⟨(R u65 Z424 65),Z1390,Z2644,(R u65 Z424 65)⟩,⟨(R u71 Z745 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2925 57),(R u71 Z745 71)⟩,⟨Z926,(R u120 Z2057 120),Z3372,Z926⟩,⟨(R u71 Z1165 71),(R u106 Z2366 106),Z4012,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨Z161,Z1220,(R (R Z2458 u64 64) u176 176),(R u33 Z4079 33)⟩,⟨Z546,(R u93 Z1489 93),(R u120 Z2686 120),Z546⟩,⟨Z790,(R u106 Z1753 106),(R u57 Z3012 57),Z790⟩,⟨(R (R Z995 u28 28) u148 148),Z2201,Z3756,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨Z285,(R u121 (R u93 Z1274 93) 121),Z2486,Z4148⟩,⟨(R Z598 u74 74),Z1543,(R u120 Z2792 120),(R Z598 u74 74)⟩,⟨(R u65 Z847 65),Z1861,(R u121 (R u93 Z3149 93) 121),(R u65 Z847 65)⟩,⟨(R u93 Z1051 93),(R u60 Z2240 60),Z3953,(R u93 Z1051 93)⟩⟩,⟨⟨(R u7 Z341 7),Z1353,(R Z2591 u122 122),(R u7 Z341 7)⟩,⟨Z702,Z1588,(R u120 Z2890 120),Z702⟩,⟨Z902,(R u101 Z1939 101),Z3259,Z902⟩,⟨Z1126,(R u101 Z2307 101),Z3984,Z1126⟩⟩,⟨⟨(R (R (R Z464 u2 2) u9 9) u42 42),Z1421,(R u60 Z2649 60),(R (R (R Z464 u2 2) u9 9) u42 42)⟩,⟨Z754,Z1636,(R u121 Z2937 121),Z754⟩,⟨Z947,(R u121 (R u106 Z2100 106) 121),Z3384,Z947⟩,⟨(R u71 Z1172 71),Z2388,(R u33 Z4020 33),(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1187,Z2414,Z4035⟩,⟨Z520,Z1428,Z2657,Z520⟩,⟨Z770,Z1651,(R u121 Z2942 121),Z770⟩,⟨Z958,(R u106 Z2148 106),Z3469,Z958⟩⟩,⟨⟨Z182,Z1225,Z2464,(R u33 Z4101 33)⟩,⟨(R (R Z571 u28 28) u140 140),(R u93 Z1497 93),(R u101 Z2736 101),(R (R Z571 u28 28) u140 140)⟩,⟨Z797,Z1799,(R u121 Z3037 121),Z797⟩,⟨Z1002,Z2218,Z3825,Z1002⟩⟩,⟨⟨Z293,Z1288,(R u121 Z2525 121),Z293⟩,⟨(R u93 Z635 93),Z1562,(R u120 Z2833 120),(R u93 Z635 93)⟩,⟨Z875,Z1870,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z875⟩,⟨Z1062,(R u106 Z2251 106),Z3961,Z1062⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1365 u28 28) u155 155),(R (R Z2616 u49 49) u179 179),(R u71 Z365 71)⟩,⟨(R u7 Z723 7),(R u93 Z1594 93),(R u120 Z2907 120),(R u7 Z723 7)⟩,⟨Z907,(R (R (R Z2034 u38 38) u39 39) u56 56),(R u120 Z3298 120),Z907⟩,⟨(R u7 Z1143 7),(R u101 Z2320 101),Z3998,(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1205 u56 56),Z2427,Z4043⟩,⟨Z529,Z1437,(R u120 Z2674 120),Z529⟩,⟨Z775,Z1656,Z2999,Z775⟩,⟨(R Z968 u67 67),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3545,(R Z968 u67 67)⟩⟩,⟨⟨Z187,Z1235,Z2477,Z4109⟩,⟨Z581,(R u93 Z1528 93),Z2753,Z581⟩,⟨Z801,(R (R (R Z1839 u34 34) u35 35) u164 164),(R u121 Z3041 121),Z801⟩,⟨Z1018,Z2222,Z3940,Z1018⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2541,(R u71 Z321 71)⟩,⟨Z665,(R u93 Z1580 93),(R u120 Z2839 120),Z665⟩,⟨Z891,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z3232 u64 64) u191 191),Z891⟩,⟨Z1076,Z2258,Z3968,Z1076⟩⟩,⟨⟨(R u71 Z369 71),Z1386,Z2641,(R u71 Z369 71)⟩,⟨(R u71 Z739 71),Z1604,(R u120 Z2911 120),(R u71 Z739 71)⟩,⟨Z911,(R u120 Z2053 120),(R (R Z3313 u124 124) u126 126),Z911⟩,⟨(R u71 Z1158 71),(R u62 Z2345 62),Z4009,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨Z158,(R u120 Z1215 120),(R Z2434 u103 103),(R u33 Z4065 33)⟩,⟨(R Z540 u67 67),(R Z1445 u124 124),(R u120 Z2680 120),(R Z540 u67 67)⟩,⟨Z780,Z1750,(R u60 (R u57 Z3003 57) 60),Z780⟩,⟨Z973,(R (R Z2193 u41 41) u171 171),Z3689,Z973⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u38 38),(R u121 (R u93 Z1268 93) 121),Z2483,Z4142⟩,⟨(R Z595 u74 74),(R u93 Z1534 93),(R u120 Z2783 120),(R Z595 u74 74)⟩,⟨Z805,Z1846,(R u121 Z3142 121),Z805⟩,⟨Z1022,(R u60 Z2231 60),(R u33 Z3946 33),Z1022⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z1339 u74 74) u122 122),Z2577,(R u7 Z337 7)⟩,⟨Z682,Z1584,Z2850,Z682⟩,⟨Z897,(R u101 Z1936 101),Z3253,Z897⟩,⟨Z1123,Z2267,Z3975,Z1123⟩⟩,⟨⟨(R u65 Z427 65),Z1391,Z2645,(R u65 Z427 65)⟩,⟨(R u71 Z746 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185),(R u71 Z746 71)⟩,⟨(R (R Z938 u3 3) u17 17),(R Z2059 u103 103),Z3373,(R (R Z938 u3 3) u17 17)⟩,⟨(R u71 Z1167 71),(R u106 Z2368 106),Z4016,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R u120 Z1221 120),(R (R Z2459 u64 64) u176 176),(R u33 Z4087 33)⟩,⟨Z547,(R u93 Z1490 93),Z2689,Z547⟩,⟨Z791,(R u106 Z1755 106),(R u57 Z3013 57),Z791⟩,⟨(R (R Z996 u28 28) u148 148),Z2203,Z3757,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨Z287,(R u121 Z1276 121),Z2487,Z4153⟩,⟨Z599,Z1553,(R u120 Z2795 120),Z599⟩,⟨(R u65 Z849 65),Z1865,(R u121 (R u93 Z3150 93) 121),(R u65 Z849 65)⟩,⟨(R u93 Z1054 93),Z2241,Z3954,(R u93 Z1054 93)⟩⟩,⟨⟨(R u7 Z343 7),Z1358,(R Z2592 u122 122),(R u7 Z343 7)⟩,⟨(R Z703 u74 74),Z1589,(R u120 Z2891 120),(R Z703 u74 74)⟩,⟨Z903,(R u101 Z1940 101),Z3260,Z903⟩,⟨Z1128,(R u101 Z2310 101),(R u33 Z3985 33),Z1128⟩⟩,⟨⟨Z493,Z1422,Z2650,Z493⟩,⟨Z758,Z1638,(R u121 Z2938 121),Z758⟩,⟨Z948,(R u121 Z2102 121),Z3386,Z948⟩,⟨(R u71 Z1174 71),Z2389,Z4022,(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1193,Z2415,(R u33 Z4036 33)⟩,⟨Z522,Z1431,(R u60 Z2661 60),Z522⟩,⟨Z771,Z1653,(R u121 Z2943 121),Z771⟩,⟨Z961,(R (R u106 Z2164 106) u122 122),Z3505,Z961⟩⟩,⟨⟨Z183,(R u120 Z1226 120),Z2465,Z4106⟩,⟨(R (R Z572 u28 28) u140 140),(R u93 Z1498 93),(R u101 Z2742 101),(R (R Z572 u28 28) u140 140)⟩,⟨Z798,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z3038 121),Z798⟩,⟨Z1009,Z2219,Z3866,Z1009⟩⟩,⟨⟨(R Z296 u69 69),Z1296,(R u121 Z2529 121),(R Z296 u69 69)⟩,⟨(R u93 Z637 93),Z1563,(R u120 Z2834 120),(R u93 Z637 93)⟩,⟨Z877,(R u101 Z1891 101),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),Z877⟩,⟨(R u93 Z1064 93),(R u106 Z2253 106),Z3963,(R u93 Z1064 93)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1366 u28 28) u155 155),(R (R (R Z2618 u35 35) u49 49) u179 179),(R u71 Z366 71)⟩,⟨(R u7 Z725 7),(R u93 Z1595 93),(R u120 Z2908 120),(R u7 Z725 7)⟩,⟨Z908,(R (R (R Z2035 u38 38) u39 39) u56 56),(R u120 Z3299 120),Z908⟩,⟨(R u7 Z1146 7),(R u101 Z2322 101),Z4000,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1210,(R Z2429 u103 103),Z4044⟩,⟨Z531,(R Z1442 u124 124),Z2676,Z531⟩,⟨Z776,Z1657,(R u60 (R u57 Z3000 57) 60),Z776⟩,⟨(R Z969 u67 67),(R (R u106 (R Z2169 u74 74) 106) u122 122),Z3555,(R Z969 u67 67)⟩⟩,⟨⟨(R Z188 u67 67),(R u57 Z1239 57),Z2479,Z4113⟩,⟨Z582,(R u93 Z1529 93),(R u62 Z2771 62),Z582⟩,⟨Z802,(R (R (R Z1840 u34 34) u35 35) u164 164),(R Z3050 u124 124),Z802⟩,⟨Z1019,Z2223,Z3942,Z1019⟩⟩,⟨⟨(R u71 Z330 71),(R Z1336 u122 122),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),(R u71 Z330 71)⟩,⟨(R (R Z675 u30 30) u142 142),(R u93 Z1581 93),(R u120 Z2841 120),(R (R Z675 u30 30) u142 142)⟩,⟨Z892,(R u101 Z1932 101),(R (R Z3233 u64 64) u191 191),Z892⟩,⟨(R (R Z1097 u30 30) u150 150),(R u106 Z2260 106),Z3972,(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z370 71),Z1388,Z2642,(R u71 Z370 71)⟩,⟨(R u71 Z740 71),Z1606,(R u57 Z2919 57),(R u71 Z740 71)⟩,⟨Z917,(R u120 Z2054 120),Z3352,Z917⟩,⟨(R u71 Z1161 71),(R u106 Z2356 106),Z4010,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨Z159,(R u120 Z1217 120),Z2435,Z4067⟩,⟨(R Z541 u67 67),(R Z1446 u124 124),Z2683,(R Z541 u67 67)⟩,⟨Z787,Z1751,(R u57 Z3010 57),Z787⟩,⟨(R (R Z992 u28 28) u148 148),(R (R (R Z2194 u35 35) u41 41) u171 171),Z3694,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u38 38),(R u121 Z1270 121),Z2484,Z4146⟩,⟨(R Z596 u74 74),Z1537,Z2786,(R Z596 u74 74)⟩,⟨(R u65 Z840 65),Z1851,(R u121 Z3143 121),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1049 u5 5) u17 17) u29 29) u53 53),Z2232,Z3948,(R (R (R (R Z1049 u5 5) u17 17) u29 29) u53 53)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1340 u74 74) u122 122),(R Z2588 u122 122),(R u7 Z339 7)⟩,⟨(R Z700 u74 74),Z1585,(R Z2858 u103 103),(R Z700 u74 74)⟩,⟨Z899,(R u101 Z1937 101),Z3257,Z899⟩,⟨Z1124,(R Z2274 u124 124),Z3981,Z1124⟩⟩,⟨⟨(R Z436 u74 74),Z1392,Z2646,(R Z436 u74 74)⟩,⟨(R u71 Z749 71),Z1634,(R u121 Z2935 121),(R u71 Z749 71)⟩,⟨Z944,(R u121 (R u106 Z2093 106) 121),Z3376,Z944⟩,⟨(R u71 Z1169 71),(R u106 Z2373 106),Z4017,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z1222,(R (R Z2460 u64 64) u176 176),(R u33 Z4089 33)⟩,⟨Z548,(R u93 Z1494 93),(R u120 Z2692 120),Z548⟩,⟨Z794,(R u106 Z1756 106),(R u57 Z3014 57),Z794⟩,⟨Z999,Z2205,Z3811,Z999⟩⟩,⟨⟨Z288,(R u121 Z1277 121),(R u121 Z2516 121),Z4157⟩,⟨(R (R (R (R Z625 u5 5) u9 9) u29 29) u45 45),Z1558,Z2798,(R (R (R (R Z625 u5 5) u9 9) u29 29) u45 45)⟩,⟨(R u65 Z856 65),Z1867,(R u62 Z3166 62),(R u65 Z856 65)⟩,⟨Z1056,(R u60 Z2242 60),Z3955,Z1056⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1362 u28 28) u155 155),(R Z2593 u122 122),(R u7 Z344 7)⟩,⟨(R Z704 u74 74),(R u93 Z1590 93),(R u120 Z2892 120),(R Z704 u74 74)⟩,⟨Z904,Z1957,Z3261,Z904⟩,⟨(R u7 Z1135 7),(R u101 Z2313 101),Z3987,(R u7 Z1135 7)⟩⟩,⟨⟨Z500,Z1423,Z2651,Z500⟩,⟨Z761,Z1641,(R u121 Z2939 121),Z761⟩,⟨Z950,(R u121 Z2106 121),Z3388,Z950⟩,⟨(R u71 Z1175 71),(R (R Z2408 u39 39) u45 45),Z4026,(R u71 Z1175 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
