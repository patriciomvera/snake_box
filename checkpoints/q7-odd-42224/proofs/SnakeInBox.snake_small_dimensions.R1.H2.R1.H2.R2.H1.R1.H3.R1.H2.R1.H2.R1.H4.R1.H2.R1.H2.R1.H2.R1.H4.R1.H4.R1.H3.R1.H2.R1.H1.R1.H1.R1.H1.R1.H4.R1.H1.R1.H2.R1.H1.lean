import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2364519 : Store4 := (node (node (node (node (node (lf 155653) (lf 11879653521) (lf 16980484325) (lf 155653)) (node (lf 1220629) (lf 139101174472877) (lf 140204511576254) (lf 1220629)) (node (lf 4228112407) (lf 1925325) (lf 1884295) (lf 4228112407)) (node (lf 2751766537) (lf 123709890863261) (lf 16912449588) (lf 2751766537))) (node (node (lf 11074084997) (lf 105015642742935) (lf 140203773485287) (lf 11074084997)) (node (lf 87421443301523) (lf 140200686117039) (lf 3522841) (lf 87421443301523)) (node (lf 53328528777241) (lf 8707854109071898083468) (lf 92369446043676) (lf 53328528777241)) (node (lf 837765199746654370) (lf 9371954918371161129118) (lf 125356808634426) (lf 837765199746654370))) (node (node (lf 92919001325701) (lf 1414164371881812010) (lf 2056371) (lf 92919001325701)) (node (lf 119307280490633) (lf 1441187618913386528) (lf 3490133) (lf 119307280490633)) (node (lf 123708011454621) (lf 15101206673) (lf 105564391079976) (lf 123708011454621)) (node (lf 8707655931444491223180) (lf 15504007331) (lf 16913031292) (lf 8707655931444491223180))) (node (node (lf 1302673) (lf 68723570860085) (lf 2072701) (lf 1302673)) (node (lf 1286173) (lf 15369543813) (lf 10201653272) (lf 1286173)) (node (lf 95119098552453) (lf 15101272217) (lf 13892943916) (lf 95119098552453)) (node (lf 35737416622121) (lf 127008761233574) (lf 15436873824) (lf 35737416622121)))) (node (node (node (lf 1335429) (lf 12282388643) (lf 16980484269) (lf 1335429)) (node (lf 1946361877) (lf 1135011022429847708) (lf 3195139) (lf 1946361877)) (node (lf 14966595743) (lf 1925339) (lf 92369177608216) (lf 14966595743)) (node (lf 97318121808009) (lf 1135030266232520860) (lf 1597622) (lf 97318121808009))) (node (node (lf 7231862348606289805445) (lf 828762948696850582) (lf 15973843152) (lf 7231862348606289805445)) (node (lf 118209782161559) (lf 140200551866551) (lf 3506485) (lf 118209782161559)) (node (lf 53330676293649) (lf 1695943) (lf 102265050841116) (lf 53330676293649)) (node (lf 97318390292645) (lf 1585320401323032608) (lf 13087801408) (lf 97318390292645))) (node (node (lf 10268844169) (lf 9224227824150620029098) (lf 1126034062429536434) (lf 10268844169)) (node (lf 7969822190145161576596) (lf 869299194305052832) (lf 3514795) (lf 7969822190145161576596)) (node (lf 123708011454609) (lf 22817767492) (lf 13892911144) (lf 123708011454609)) (node (lf 3288719403) (lf 6778560549) (lf 15302516836) (lf 3288719403))) (node (node (lf 3288473609) (lf 68723839311925) (lf 1711436585126035516) (lf 3288473609)) (node (lf 121506572230797) (lf 8486466157489704943750) (lf 11543830572) (lf 121506572230797)) (node (lf 774711505958748292) (lf 14832853147) (lf 138550008840236) (lf 774711505958748292)) (node (lf 11879702701) (lf 16040960235) (lf 138553766936676) (lf 11879702701)))) (node (node (node (lf 1335443) (lf 837769598262853778) (lf 130307497500845) (lf 1335443)) (node (lf 3557007381) (lf 1432179320012783646) (lf 3547567) (lf 3557007381)) (node (lf 12819095703) (lf 14832771277) (lf 102264782405656) (lf 12819095703)) (node (lf 828755251310133384) (lf 123710025195735) (lf 15302312036) (lf 828755251310133384))) (node (node (lf 1237127) (lf 106115288719513) (lf 15973613744) (lf 1237127)) (node (lf 7895918115861830975622) (lf 140200551833759) (lf 3277119) (lf 7895918115861830975622)) (node (lf 106113677910169) (lf 1712333) (lf 125354795368476) (lf 106113677910169)) (node (lf 130303739125925) (lf 123709890961569) (lf 125357211287616) (lf 130303739125925))) (node (node (lf 95118293082253) (lf 9224227823600260169882) (lf 16980599019) (lf 95118293082253)) (node (lf 1269787) (lf 1614019) (lf 3219847) (lf 1269787)) (node (lf 11476967587) (lf 999917878962176198) (lf 15436415016) (lf 11476967587)) (node (lf 12819243183) (lf 1099004218327990436) (lf 2080847) (lf 12819243183))) (node (node (lf 11879456905) (lf 68723570810925) (lf 1139548161054572732) (lf 11879456905)) (node (lf 121506572181645) (lf 118761216065732) (lf 12483354682) (lf 121506572181645)) (node (lf 100617059377319) (lf 8389402717) (lf 12885426228) (lf 100617059377319)) (node (lf 106114751766697) (lf 9224444023324234498218) (lf 17047715964) (lf 106114751766697)))) (node (node (node (lf 2483101701) (lf 1387141674136010772) (lf 17114718443) (lf 2483101701)) (node (lf 83572884127876) (lf 140200686117051) (lf 3260687) (lf 83572884127876)) (node (lf 1318945) (lf 15906480325) (lf 14362542104) (lf 1318945)) (node (lf 102816082665643) (lf 140202833862815) (lf 105565599039546) (lf 102816082665643))) (node (node (lf 9740061023700435124228) (lf 101717040758936) (lf 2007251) (lf 9740061023700435124228)) (node (lf 1261021641035644936) (lf 1581121) (lf 3547567) (lf 1261021641035644936)) (node (lf 106113677893785) (lf 14027432081) (lf 94569274638376) (lf 106113677893785)) (node (lf 130303739076749) (lf 1013431976446263456) (lf 1753283) (lf 130303739076749))) (node (node (lf 918828891648401540) (lf 35738222026781) (lf 17114816731) (lf 918828891648401540)) (node (lf 120409073885339) (lf 1613893) (lf 3441021) (lf 120409073885339)) (node (lf 55528894308389) (lf 999917328870719638) (lf 12215222316) (lf 55528894308389)) (node (lf 12819226791) (lf 131407143526567) (lf 1884374) (lf 12819226791))) (node (node (lf 10403094675) (lf 103916399599773) (lf 140204578693311) (lf 10403094675)) (node (lf 8117288054694580748428) (lf 118761216049288) (lf 1753223) (lf 8117288054694580748428)) (node (lf 6715398561535624495238) (lf 139103322218715) (lf 1753140) (lf 6715398561535624495238)) (node (lf 12953460909) (lf 15906726061) (lf 12953460909) (lf 12953460909))))) (node (node (node (node (lf 9518817198302440767492) (lf 12953460881) (lf 15906676941) (lf 9518817198302440767492)) (node (lf 1677893651) (lf 139101174472861) (lf 1148555359906676926) (lf 1677893651)) (node (lf 6375858207) (lf 1794255) (lf 16912539772) (lf 6375858207)) (node (lf 3288670217) (lf 139103322218653) (lf 2080820) (lf 3288670217))) (node (node (lf 13221568645) (lf 7010591510958326464662) (lf 131407411994799) (lf 13221568645)) (node (lf 100615582834835) (lf 140200686117023) (lf 3375413) (lf 100615582834835)) (node (lf 53330676293661) (lf 663631) (lf 94568469331996) (lf 53330676293661)) (node (lf 1053937981860438178) (lf 1843297) (lf 15436562490) (lf 1053937981860438178))) (node (node (lf 10268778629) (lf 1414164371881811994) (lf 1859795) (lf 10268778629)) (node (lf 119309428007061) (lf 7121298999747529801888) (lf 3539285) (lf 119309428007061)) (node (lf 106113677861009) (lf 14698602707) (lf 11274838056) (lf 106113677861009)) (node (lf 8707709976289488486540) (lf 15772442787) (lf 2080963) (lf 8707709976289488486540))) (node (node (lf 1433745) (lf 68723570860061) (lf 208915598770268) (lf 1433745)) (node (lf 88521223397525) (lf 125907840311429) (lf 10470088732) (lf 88521223397525)) (node (lf 125905692598437) (lf 14967087323) (lf 14362705964) (lf 125905692598437)) (node (lf 35737416605737) (lf 130857387475110) (lf 138553498501216) (lf 35737416605737)))) (node (node (node (lf 1597573) (lf 12282388627) (lf 15906480301) (lf 1597573)) (node (lf 29138736029701) (lf 1564735) (lf 3416479) (lf 29138736029701)) (node (lf 10671579287) (lf 1053962173398220994) (lf 94568200896536) (lf 10671579287)) (node (lf 6789194545579406164104) (lf 1135028616763637916) (lf 1695926) (lf 6789194545579406164104))) (node (node (lf 73735) (lf 855785096552431766) (lf 15973843120) (lf 73735)) (node (lf 118209782145171) (lf 140200551866543) (lf 3522869) (lf 118209782145171)) (node (lf 88521357631641) (lf 1827023) (lf 105563585773596) (lf 88521357631641)) (node (lf 97318390292621) (lf 123710025212121) (lf 13893107776) (lf 97318390292621))) (node (node (lf 11342585993) (lf 9224227824150620029082) (lf 16980549861) (lf 11342585993)) (node (lf 7969822186296669536392) (lf 869299194036617376) (lf 3285391) (lf 7969822186296669536392)) (node (lf 7084274890716363292816) (lf 22817767444) (lf 14362673192) (lf 7084274890716363292816)) (node (lf 4228259887) (lf 1099008066820260036) (lf 1884239) (lf 4228259887))) (node (node (lf 5436219409) (lf 35738221912093) (lf 1711436585126035516) (lf 5436219409)) (node (lf 121508719730843) (lf 14027382981) (lf 425991) (lf 121508719730843)) (node (lf 1026913085091496068) (lf 14967070875) (lf 17047060524) (lf 1026913085091496068)) (node (lf 106114751783081) (lf 15906726059) (lf 17047519332) (lf 106114751783081)))) (node (node (node (lf 1597587) (lf 169328817643556) (lf 139104127393965) (lf 1597587)) (node (lf 3556941829) (lf 106115691405495) (lf 3178761) (lf 3556941829)) (node (lf 14966579351) (lf 15906513101) (lf 105563317338136) (lf 14966579351)) (node (lf 828759099802173576) (lf 140202833862875) (lf 1884342) (lf 828759099802173576))) (node (node (lf 1368199) (lf 101717107875993) (lf 15839396016) (lf 1368199)) (node (lf 7896026202252887867526) (lf 9371810785588751483038) (lf 3408193) (lf 7896026202252887867526)) (node (lf 123705863954585) (lf 14027432081) (lf 15436316700) (lf 123705863954585)) (node (lf 130303739125901) (lf 1013431976714764496) (lf 15436611648) (lf 130303739125901))) (node (node (lf 95118293049477) (lf 1548349) (lf 16980599003) (lf 95118293049477)) (node (lf 102815008792731) (lf 1630403) (lf 3375485) (lf 102815008792731)) (node (lf 8338730055520019054755) (lf 999917878962176150) (lf 138549740404776) (lf 8338730055520019054755)) (node (lf 16040468655) (lf 9003074083391570215076) (lf 2080975) (lf 16040468655))) (node (node (lf 11879587985) (lf 68723570810909) (lf 1139548160517701820) (lf 11879587985)) (node (lf 121508719730837) (lf 114362498449544) (lf 12886007872) (lf 121508719730837)) (node (lf 127005875314855) (lf 6510321693) (lf 1597492) (lf 127005875314855)) (node (lf 97318390276241) (lf 1941613) (lf 97318390276241) (lf 97318390276241)))) (node (node (node (lf 4630585349) (lf 1387141674136010772) (lf 17114718439) (lf 4630585349)) (node (lf 85771907383428) (lf 106115691372719) (lf 3277079) (lf 85771907383428)) (node (lf 35736342749209) (lf 15906611405) (lf 125354526933016) (lf 35736342749209)) (node (lf 129204361732267) (lf 140202699612375) (lf 13087752250) (lf 129204361732267))) (node (node (lf 84122371432581) (lf 105565532782744) (lf 2007219) (lf 84122371432581)) (node (lf 1261025489527685128) (lf 35738356162593) (lf 3178821) (lf 1261025489527685128)) (node (lf 123705863938201) (lf 1843409) (lf 11274715176) (lf 123705863938201)) (node (lf 130304812884109) (lf 1013430876934635680) (lf 15033983072) (lf 130304812884109))) (node (node (lf 253969) (lf 68723839311931) (lf 17114816699) (lf 253969)) (node (lf 837756402579759250) (lf 11953940561512599404548) (lf 3506557) (lf 837756402579759250)) (node (lf 55528894341157) (lf 15101272279) (lf 102266124582956) (lf 55528894341157)) (node (lf 16040452263) (lf 131407143297191) (lf 16913186940) (lf 16040452263))) (node (node (lf 10403111059) (lf 139100906021037) (lf 140203773386943) (lf 10403111059)) (node (lf 8117414157133615939732) (lf 1695949) (lf 15033491552) (lf 8117414157133615939732)) (node (lf 8486285992611741450374) (lf 123709890977949) (lf 15033172020) (lf 8486285992611741450374)) (node (lf 11879686289) (lf 139104127639781) (lf 11879686289) (lf 11879686289))))) (node (node (node (node (lf 1106053) (lf 7084346957107568115856) (lf 15906676909) (lf 1106053)) (node (lf 3556941843) (lf 139100905906333) (lf 140203706269886) (lf 3556941843)) (node (lf 10805829783) (lf 1925327) (lf 2080903) (lf 10805829783)) (node (lf 101716705222823) (lf 139103053652125) (lf 12483739706) (lf 101716705222823))) (node (node (lf 11074183301) (lf 855785096552530086) (lf 140203773452463) (lf 11074183301)) (node (lf 100615985504407) (lf 105015911309487) (lf 3391797) (lf 100615985504407)) (node (lf 35736342700049) (lf 778319) (lf 10469408796) (lf 35736342700049)) (node (lf 1053944579064430763) (lf 1585320401457348640) (lf 138550948364346) (lf 1053944579064430763))) (node (node (lf 11342520453) (lf 105015911211163) (lf 1859763) (lf 11342520453)) (node (lf 6789122479188201341064) (lf 869299194305118384) (lf 3408225) (lf 6789122479188201341064)) (node (lf 123705863905425) (lf 14430134419) (lf 13087604776) (lf 123705863905425)) (node (lf 8707709974640019669132) (lf 1876069) (lf 1753167) (lf 8707709974640019669132))) (node (node (lf 1302663) (lf 35738221977645) (lf 208915598770236) (lf 1302663)) (node (lf 121506840682651) (lf 1026932878448541828) (lf 11274616839) (lf 121506840682651)) (node (lf 125905424130181) (lf 14832853203) (lf 125355869110316) (lf 125905424130181)) (node (lf 97318524526761) (lf 1071983720075411622) (lf 17047486560) (lf 97318524526761)))) (node (node (node (lf 1204359) (lf 12550824099) (lf 139104127590605) (lf 1204359)) (node (lf 1677893637) (lf 35738356244527) (lf 3449251) (lf 1677893637)) (node (lf 12819095707) (lf 6241755205) (lf 10200973336) (lf 12819095707)) (node (lf 828759099802173604) (lf 1135030266232406172) (lf 1753270) (lf 828759099802173604))) (node (node (lf 188423) (lf 855784546461073558) (lf 130857723101360) (lf 188423)) (node (lf 118209782210711) (lf 140200551866527) (lf 3359035) (lf 118209782210711)) (node (lf 106113677910173) (lf 1958095) (lf 14362574876) (lf 106113677910173)) (node (lf 103915460059301) (lf 123710025212113) (lf 14362869824) (lf 103915460059301))) (node (node (lf 11342651529) (lf 9224227824150619963546) (lf 16913440996) (lf 11342651529)) (node (lf 7969822190145161576584) (lf 869298094524989600) (lf 3449251) (lf 7969822190145161576584)) (node (lf 2885984291) (lf 22817570836) (lf 123156577386536) (lf 2885984291)) (node (lf 11879702699) (lf 1099008066820260004) (lf 1884367) (lf 11879702699))) (node (node (lf 14026940557) (lf 68723839311917) (lf 1139548161054703836) (lf 14026940557)) (node (lf 121506840682645) (lf 13356277897) (lf 1105972) (lf 121506840682645)) (node (lf 100616656707747) (lf 9224371956933029675162) (lf 1490996) (lf 100616656707747)) (node (lf 11879702697) (lf 16040943787) (lf 16913318012) (lf 11879702697)))) (node (node (node (lf 1597603) (lf 169328817643540) (lf 9298226494919463764140) (lf 1597603)) (node (lf 86321931657363) (lf 106115691405487) (lf 3162383) (lf 86321931657363)) (node (lf 14966841503) (lf 14027432077) (lf 13087473688) (lf 14966841503)) (node (lf 828759099802157192) (lf 140202833862871) (lf 16912924796) (lf 828759099802157192))) (node (node (lf 1630343) (lf 106115288604825) (lf 2056437) (lf 1630343)) (node (lf 1253401) (lf 9371810785588483047582) (lf 3440961) (lf 1253401)) (node (lf 123708011454623) (lf 15101206733) (lf 138548935098396) (lf 123708011454623)) (node (lf 103915728511141) (lf 1013431976714764448) (lf 138551351017536) (lf 103915728511141))) (node (node (lf 112710479093893) (lf 35738222026805) (lf 16980598971) (lf 112710479093893)) (node (lf 120407194837147) (lf 1728707) (lf 3391869) (lf 120407194837147)) (node (lf 1351717) (lf 972895731106496662) (lf 17047027752) (lf 1351717)) (node (lf 12819226795) (lf 1099008066820014244) (lf 15034138720) (lf 12819226795))) (node (node (lf 7674638256168252833928) (lf 106115557187757) (lf 9335178535360133824700) (lf 7674638256168252833928)) (node (lf 121508719730829) (lf 118760544960648) (lf 1597575) (lf 121508719730829)) (node (lf 127005875298467) (lf 68725987057693) (lf 647220) (lf 127005875298467)) (node (lf 11879686313) (lf 15906726117) (lf 11879686313) (lf 11879686313)))) (node (node (node (lf 4630814725) (lf 105015642841255) (lf 16040911023) (lf 4630814725)) (node (lf 1237015) (lf 106115691372703) (lf 3408153) (lf 1237015)) (node (lf 53330676293663) (lf 14832738445) (lf 15436283928) (lf 53330676293663)) (node (lf 102815948431523) (lf 140202699579551) (lf 13893058618) (lf 102815948431523))) (node (node (lf 92918464454789) (lf 1531963) (lf 2056419) (lf 92918464454789)) (node (lf 1261025489527668744) (lf 1441187619047702576) (lf 3391829) (lf 1261025489527668744)) (node (lf 106113677893777) (lf 15101206673) (lf 12215189544) (lf 106113677893777)) (node (lf 6936768500368374268044) (lf 15504023779) (lf 1884227) (lf 6936768500368374268044))) (node (node (lf 9961593105864873607174) (lf 33539064504365) (lf 16846250171) (lf 9961593105864873607174)) (node (lf 981871590655615122) (lf 15369609413) (lf 3539325) (lf 981871590655615122)) (node (lf 95119098552483) (lf 123709622509721) (lf 105564659515436) (lf 95119098552483)) (node (lf 16040583343) (lf 130857387704518) (lf 2080982) (lf 16040583343))) (node (node (lf 12013756563) (lf 139100906021021) (lf 140204511707358) (lf 12013756563)) (node (lf 8117414157133615939724) (lf 1679555) (lf 15301927012) (lf 8117414157133615939724)) (node (lf 8486322024707295297670) (lf 139103053766813) (lf 15301640244) (lf 8486322024707295297670)) (node (lf 106114751733905) (lf 130307900350637) (lf 106114751733905) (lf 106114751733905))))) (node (node (node (node (lf 1204357) (lf 12550856883) (lf 16980484301) (lf 1204357)) (node (lf 29139004497941) (lf 864795044787617948) (lf 1148555359906676926) (lf 29139004497941)) (node (lf 12819112095) (lf 1794243) (lf 85772107743256) (lf 12819112095)) (node (lf 97318121824393) (lf 1135030266232520908) (lf 12886392896) (lf 97318121824393))) (node (node (lf 13221798021) (lf 855785096552530070) (lf 9372022478413690945710) (lf 13221798021)) (node (lf 118208171548823) (lf 105015911309471) (lf 3424565) (lf 118208171548823)) (node (lf 53330676293657) (lf 1712335) (lf 12215091228) (lf 53330676293657)) (node (lf 1417261) (lf 1585320401457250336) (lf 17047175226) (lf 1417261))) (node (node (lf 92919001391241) (lf 7010609527555859234970) (lf 1728691) (lf 92919001391241)) (node (lf 7969714099905612644488) (lf 869299194305118368) (lf 3490145) (lf 7969714099905612644488)) (node (lf 123708011454617) (lf 14698569875) (lf 11274936360) (lf 123708011454617)) (node (lf 8707709976289488437388) (lf 7315693637) (lf 15033172047) (lf 8707709976289488437388))) (node (node (lf 927837191354318982) (lf 35738221977629) (lf 208915598639164) (lf 927837191354318982)) (node (lf 121506572230805) (lf 15503909063) (lf 11275395112) (lf 121506572230805)) (node (lf 125905692565637) (lf 16846135515) (lf 15436447788) (lf 125905692565637)) (node (lf 106114751783085) (lf 827433) (lf 15436906596) (lf 106114751783085)))) (node (node (node (lf 1335431) (lf 12550824083) (lf 139104127590573) (lf 1335431)) (node (lf 3556974613) (lf 35738356244511) (lf 3514795) (lf 3556974613)) (node (lf 14966579355) (lf 14027432133) (lf 12215058456) (lf 14966579355)) (node (lf 792726454291169416) (lf 1826911) (lf 15033876576) (lf 792726454291169416))) (node (node (lf 1122439) (lf 106115288719529) (lf 130857723101360) (lf 1122439)) (node (lf 6715326495144419672198) (lf 140200551833775) (lf 3440955) (lf 6715326495144419672198)) (node (lf 123705863954589) (lf 15101206733) (lf 123155772080156) (lf 123705863954589)) (node (lf 95119232770189) (lf 123710025212065) (lf 123158187999296) (lf 95119232770189))) (node (node (lf 95117487743109) (lf 9224218816401005428890) (lf 17114833147) (lf 95117487743109)) (node (lf 7969822190145161560200) (lf 565315) (lf 3187075) (lf 7969822190145161560200)) (node (lf 11208532131) (lf 186923151294484) (lf 125355600674856) (lf 11208532131)) (node (lf 11879702695) (lf 1062975421309026468) (lf 16913129596) (lf 11879702695))) (node (node (lf 10805715081) (lf 68723839311901) (lf 1139548161054703804) (lf 10805715081)) (node (lf 121508719763613) (lf 14564335815) (lf 1491079) (lf 121508719763613)) (node (lf 127004935774371) (lf 1810525) (lf 12482723892) (lf 127004935774371)) (node (lf 12953460911) (lf 16846250155) (lf 2080998) (lf 12953460911)))) (node (node (node (lf 873787397950718084) (lf 169328347742228) (lf 16040943847) (lf 873787397950718084)) (node (lf 86321931657349) (lf 106115691405471) (lf 3211535) (lf 86321931657349)) (node (lf 8191210140627843104918) (lf 14832738501) (lf 13892780056) (lf 8191210140627843104918)) (node (lf 1400875) (lf 123710025162911) (lf 2080950) (lf 1400875))) (node (node (lf 22541666164741) (lf 105565532897432) (lf 2007267) (lf 22541666164741)) (node (lf 1261025489527685140) (lf 9371806279240076607646) (lf 3522881) (lf 1261025489527685140)) (node (lf 88521223381137) (lf 123709085556881) (lf 17046929436) (lf 88521223381137)) (node (lf 97318390243469) (lf 1013431976714698912) (lf 17047224384) (lf 97318390243469))) (node (node (lf 112711552966797) (lf 35738222026797) (lf 17114816747) (lf 112711552966797)) (node (lf 102814874558611) (lf 1859779) (lf 3416479) (lf 102814874558611)) (node (lf 29140078370853) (lf 999917878962077846) (lf 11543150636) (lf 29140078370853)) (node (lf 16040452267) (lf 131407143526599) (lf 15302574180) (lf 16040452267))) (node (node (lf 10134659219) (lf 106115557187741) (lf 1139544861982818492) (lf 10134659219)) (node (lf 6936696433977169445004) (lf 118761216065672) (lf 1695879) (lf 6936696433977169445004)) (node (lf 127005875364007) (lf 8389369885) (lf 1695796) (lf 127005875364007)) (node (lf 106114751766673) (lf 16980484331) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 10000343173) (lf 105015642841239) (lf 17114718383) (lf 10000343173)) (node (lf 1252017190627065862) (lf 140200686117047) (lf 3490073) (lf 1252017190627065862)) (node (lf 35736342732825) (lf 15906480269) (lf 17046896664) (lf 35736342732825)) (node (lf 129205167038635) (lf 8265145767599913156766) (lf 14362820666) (lf 129205167038635))) (node (node (lf 9731907717) (lf 11584834534455803985946) (lf 2056403) (lf 9731907717)) (node (lf 101715631349911) (lf 1441187619047702560) (lf 3424597) (lf 101715631349911)) (node (lf 123705863938193) (lf 1712273) (lf 102265856147496) (lf 123705863938193)) (node (lf 8707709976289488486564) (lf 15772475619) (lf 1884355) (lf 8707709976289488486564))) (node (node (lf 1187975) (lf 33539064504349) (lf 16846119099) (lf 1187975)) (node (lf 981886983952621714) (lf 13758931077) (lf 3383707) (lf 981886983952621714)) (node (lf 125905692565667) (lf 14564384921) (lf 13087637548) (lf 125905692565667)) (node (lf 1450033) (lf 130857387704486) (lf 125359358771296) (lf 1450033))) (node (node (lf 7748434236364146507923) (lf 106115557073053) (lf 140204511707326) (lf 7748434236364146507923)) (node (lf 8117414157133615890572) (lf 1794253) (lf 1884167) (lf 8117414157133615890572)) (node (lf 1384489) (lf 139103322218701) (lf 1884212) (lf 1384489)) (node (lf 12953460905) (lf 139104127639725) (lf 12953460905) (lf 12953460905))))))
set_option maxRecDepth 524288 in
private def p2364519 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc040a3823505960b3414c8289070203d418481ed065a0c14217817d08290c26023807486030cec0ff827106de145428b843308620fcc18d841908d20c2c26e837b0972141c25580910ded0bbe22d85f707020a220f6c23505960b3414c82a105460a2403380f305dd061e180830882cb0cec214414f8de20dbc23083890c0e1bfc1cf84830a2615042c384f30b56053c10081ed0cf2061a0a7c23309e616ac0b282af05621b8c0338097012a011c0a7801682cb08cc27981650b65061e119820103da019c15880a50456089c0c38613012e0312241c4610dfe0dbc303838909061bec0be854909ce1c1438486870e0e0b1c079853d014a031411380430c251c1e30387068e130b2c383c2310a791c1614f853c82fb08d40ff82cd01e603d40be82ef806200bc062417d83fe1c0c11a82cb05460a7c150806702fa011c1de86e1019e0bbc03a4703865a0c9c21846fb8a1207fc37d829f0a1d1bee165822f0a1d120e37f8389027a04b409c850909c2145c0ff80670df60a8420f8403070e17dc1b18482873f0dbc37882710e0a0e7c381851a873f11841b78607034e1c1c2a784fd0b920e7c2c8470784e21c0a382c2710b621c0e0ad86ec8e03081c13b824a87ab0f5421b83ce8dff0bf418383868dfb10941ef46ed8dda084a303c2710dda181a37dc067083e10aa1c6c6ed04b90e261c682ff07110e7e11a829f09620e7c0b88067014a04c411382cb058e081c0c3828901e603121cfc2250456110405480a509020d8c1cf416582e60894309804502c91be61de86e08def09c410a46f583fe0b2a379c4f100cd1bc6138808f042a0dbc04786da8ddf0854376c4a70cf6119a375c3ed03451ba60ae819d03791b9e0ce81528dcb080402581928dc70ac41578067040204dc02380c50442064a347c4370d1d11ae028813701fd0866139809108d6180c10c46e188360f72314c22f0c511b7e1aa835706860e8236ec2150db718341a546d984d216da36bc08f091b02f424682148dab095410a41078452089c0ec81068da7117435346d184c2119a367c08f01790bd602682f48d9b0dc41a546cb85ce0e441ee83bf06151b2613082148ce70dc42f244a18ce60d2a248c49109411b1e03c80de8d8b104c35941cd839a0692361c0ab04511af605483548d63049c05b469180f61ac232ac44f0b86174c32a8407089e170c2e985dd0caa10f421a86910aaa0f9c35e4691887a17bc34885968d83055410b46bf811e0d3235ec5eb0d770b741e546b98bde19fc2cb46b782da089235ac25705791ace02b81c68d63042c06f449f8992127a12ec25d0c0d124e13d819f038904ce09984928d5f02a411480c9019a007c30946ad815208a2355c3bd09ad1aa603181f7056e0b2a329c65308de0c5c32a46a7840e0a4c12546a586360fac18546a380f20da406e44b1828607f411a82ca852301741488499099612c20b2c1650321059e0b3815f002d1a861cb80a706a51a7e20d84310d0e0a8c1cc84848d3b106434dc3f708510e461c8869986860d4234bc0a500cd1a5608c82be8d270554109469185ce1a3e0b983e08a6314dc299852d0a4e106c17383dd07c60ef40b9853107ce1482346c41b02e60f7a345c43d08fd1a2620d862c8c6f113c31b4687840607bc0334685867e019a341c2e706ad1a0603981d300cd19fe05486328cfb0954109467b899a1362329c47308e20fdc20386528cf304ac0334677883e07b42184675827204ec2d7467389b211de26684be88e711cc21a84768cb70d8432d4671872e019a337c66900ce19b606982a7049519a60cc86688cc30664330466b85ce0d62334c2a50491199e0d980fc855b161412e855885570aac15680668ccb10042d84663872a1202309c2090c25198606980668cbf10fc1a9465d833a093a32dc13b018d196606c830a852f115422d85f0852b0a5414b46578552089a32ac4510ca7114c1854651850611c2327c13b0c9b0cec1b083ba8c97099412a855a8c930a841518066829f064c0a781948c8f05c403346458c1a0d322b4c26504d215a2321c20f041a005a320c39506ad18fe1de83ca8c7b1544173854a8c7714741738518894b05cc0c8448b8916129231cc44f08d918de20d847e8c6b112c236463385ce0d52245c48b09660b02318c1ed00cd18be1ed84868c5b0a7c23f462b85a20b4c17a4297852e019a314c1710c4f0a6c11541d183a2041e08380668c4b07ac033462385ee0bd418782e48c4310140fc833b0865135e17383e0897b135c25e461f8896103c237461d8bf212ca30dc59b09e2005a30cc5df0bd6175c1ca844f08f9185e08780dc8c2b113c23744c78992131a26ac3a509aa135e26b84c48c27082c00b461187020dec185460f892212aa246c4a509ae12721e4c46709b2123425384bf04260f241a4460d891e12a2305c37708cd124e0a280668073017401c8495099e124a304c051038d181e0ab82128c0b014403a4135826a0524033417d846a0a8c0ff8067008e05f2301c5fd09b1123e24784c08c03049c15f846709a312cc24bc4d709a912261a083b68007000c02e848909a2125a25bc491096d0a1e14f82a9050d17fe26b84bc86130c241c5417d832606540a7817c8bfb123425345fb8682080421845f989ae12922fbc45708b20c2a097c13f025e019a2fac27f02820b222f9c1730325) (q (ReplayFast.packedGroup 6 0x17dc20c847e81d316ac2d4861107f213cc0f6859904c21b24109808f02aa144c0e381bf02760144074819b07da019c0528117075a10ba188c07100be16ac2d4861109e616dc059c39f061101c6038814903f202ca0a4c033006a1414280841b07c502ce02f8071016609fc1b4846102921bfc1b782c9034e04f409683d700ce107c23f85f706220c6c21743d78b4e0f6428f43cf811e1bba1b4c27f08c2052437f836f053e053c09e80510b4e098437786ed0102055407b81c7037a0da435240b384fe0dbc23082070526061c1c3831b016600c4019822303f208c435984e102aa06ee0478426816707e4230827f0526081c0c3838706360dbc359815507ae0b0c11780b30102109a059c3d704fe0e1c18e831b03861acc0a883110dfe06ec1e780b302d5109e36d821680e301c42cc836f04c21184377808f0b5a16cc0be851280e3118402f84f300e216da073c19d002d01c613c820702921bfc22d82a90492092c3378187033a1a9407280e701d2035c1c38017062e0c4405981a900e200a2059c0b3038d0f2636884d9099a12fc13086ed02aa0f241a485b108470b6420283d48167008405941ef84ee07bc21143db84e60984294439f86820e7a1ecc08f04c21bba0f6c611033e11740e1827903d907be22d829904ee07bc34380d3049a092c10686eb08fd0f5e09e80ed03750f3e07b81c701ae059a02fc07700be161a1d8c273075f0244377436586560c9c1dc43638da2137425c84ab0a620244364430385f60c0c1c542b786c2069c19e804901660d8c1dc40a78996126202fc36500be156415b802f08c20524108805f014e156415b8461071209fc0fc813d009608e416642b780be11840a48389056e0b96172836486cf0fcc0e343658b1a165c2c982e705e7106c34586e083770e2413f8149037603940968067033209361268441048d0ba60e383f308c50b962778210856f07e409e80ce842319242cb40a78ab2017c108802f0092029c23081a7071207e413f82c88423156402f84ef08c20e240d381f9019e09fc05382c883771bfc1c481bb042208d618d8386814f02d423081490c92029a10cc67b0da108460a486ff071206ec1c3831d01ee075e33081c283770da40c380f700a6190a0c3c36706d2092a0a4c2fb06060e1a067c33f0c09017e19d80cf0c4a0ebc02f818703f20dbc2308239029206ec0eb814104220ba4377421184a609cc13082c509c60a5429441d783f20b2c16683b9022a09fc13a8363056e0e2c0ee81d3881610ba0ddc36f07620b34129827f0dde024429b414980c2052435482750599061e0fc833b08c2069c1b083b906c6061c0e940b380ea0c74028838a80bf11841d781f9067618842198431089a0fe402f80b3005e01340dd8091011e1454308850683770cec218836f0376061c0e9836706d20d8c1dc813503ba075c377825304e6098412683ce83770dbc1d886ef04a609cc13082c9052a0f3a059c461067607e41d784330862188422683f900be06ec00380050012002c0b081d3031e06541b2836706d20d8c0ed8235084e04d403383d9077211241ad821101660a5408b41bb867610cc18d8461089a06ec1ad836105ca0bcc16982190c220ba6048808f0a0d0b9616882e4843310cc1f9843106de0b4c01a81d305d20d941b383d707b611240c7864302aa1bbc10c8261079d06ee0c382e505f1017e18d805f00c601840a4804b084e01d402881bb0372013c1c582c9031e0c1c1b28367056e0f6432184488c4b15ac067c0cf0ab1184e13a842385320b221e7c59b0c2214a21c6c41b0861033e1d7858909de0e34067858c875f07e4381439f88320fe421740cf86b6033a1c6c3af029204d4324841f09090c0611a82cc85df0e541ad865f09010a6e17383508513117418541ed80a603a4321824e82c7058c1de83ce80ef1bc403b81ed0b6d09461138225014a191a0f6c461014f17bc2e985c30a0a147c2ee8597034e0d7c0be82e70152029c11886af06ae01240bb867083a710c4219831b07d20c2a0d3c139028e0e220bec35f05ce05f41c3836506c60d42053c36105ce0e440be82f70d960c2c1d6833d0846029c1ab417d862e0c44178414f853a0a6c03340cf872a0ee4188833d0bee0c0203bc14f00ee1bc406784e10a2e147419d869e819f051c0be832d08320cec1b080cf077210cc1b1831b0616061e16882d305e105f619d814702fa0cac1b083b882fb10c4067c14706c20ee41cc8687005e00d417b40778b0e05f40a7839f00ee1504138836f030e0aa40674187829e0e7c03b818709020e542d6418782fa1504138836f08b6033e1c6859880ef069c230814704620a7c16380770882089c05480cf065a0cac24240cf834e11842dc82ee80ef0a7c1188147058e0b2c240847f075a0eac1cc81d303da01c406780cd01e601dc14481870d46026c10382510012068a1cfc17d029e1bc4138836f0a26142414f839f0902116c1c68510873f0e5428c417d829e1bc40d3846102fa0e7c28a851309c2145c14f822f0c261204220845b0bee08941c08171051204d41634613875e0e64165848383fa18921cfc233073e051c14f86f4873f08cc2d685b306ba0e54054817306a6111c1144309855e0ac403340a7814e019a180c649090107b61dc832b0732019c018802f019905f60a786f1034e11842c381ff0676) (ReplayFast.packedGroup 6 0x1a02058c031016102be01880ae81cf00cc0bd4077806605e2038c32b0741018e038806300ed030e19e806681830a7c165407787b6039c298406380c609d403b8293059102ce17383dc80ef01c403b40a785ce0bd203fc0a700b901de0d5852680e3018c03f8071065a0cac19485d3053e121c2e6843d07b901c603f806300be01dc038827f05920a740a78051091203f407f836b0d8d01c603b807f00e2018c13f80b3053e0b22059c67307ad01fe2c5807100c609fc02f80770a1e161404782610d92165c25184df059212b414586490486014406880fc80ef01c4031827f00be0b2413f82b7052901c6031827f00e2162c11882c3053e174a038c06300e209fc11882c30182053a038c06304fe0b2402f8063042201c413f806100a211ac07e8081012a037c1b580770b1e0b3406183b480f3137c256407786e21bbc130858480e309fc14a805108d601c4040815500e601dc2c7407386e2109a031c1b300f2018c2c384f30b5601fc0398599048a16bc0f4812e80e702fc039820701660414083822d030a08ea05fc07303a101fe031807900e6161c27985ab051204ac2cc8067040e0a940e78225017e08b203cc1b301d61664130807f00c6161c27985a900be09142d781d30a26023c10a84a70952133426484d9098211941a683f305b20f1c2d883d5036e06d40b380fd00f203fa075c5a900fe16ac02f827909e6018c07980fd01d3034c06740b3840e019c0f281cf0476089203fc0630b0e13cc2d585b70562033a031c06300fe144c2c384f30b560c5c29580b301d2166412285af025e16dc2d685b3072a05dc2128487087a0f7a074c07f0a260c5c29580630b0e13cc2d5820704f203a41b885af027e075a074c58700fe144c18b852b016607b413c820700c613cc2d585a9037605540cd8117037a06742db845b0496036406b80e30616005c18c802900de19ba059c07f0a260c5c29580630b0e13cc2d580b30b3209142d7813f043102ce074858680c701fc289808f0b0e13cc2d585a900be0c5c29580630166166413086c9094e12a426684c90b5a16cc26c84c108ca1afc1f982d9078e16c41ea8163077a0f2c0b3823b087602ac11340b3840e09e40f680eb0166015c0d7830b01b2091a075c19b022e03aa18bc08f060709cc1bb86ee80c701fc2c384f30b5616a402f83030b32091403185ae86070a94153827900ce0ade0288071016703fc07e802501ae026203fc07f0b3202cc144c2450cea14ac1bb8362816701fc2cc82450b5e161c05981d38b6e16b42d980a906ba0e541a98357088e10fc317822c816701fc2cc82450b5e161c27985ab0b52017c031c21900c601841a082b3016612241c9847b03a60c2a122c371079101fe03f85870366081c27985ab04f204dc0ebc66f08b616da03fc58709e616ac2d4805f00fe06ce29581ab84e6039e1bb83ae80ff09e403f82a5054e019c02880e701fa102c1fc8658834f0e5419d835b0765045e13c8057022d03ae13c80eb01fe03f40de80d901ae0fac04c830b003e0c4c03a419b84f206fc35981c7033a067c02980170616190c06b845f049503ce13c80570356014c07940cf83f607a4033407f819e01fa0bec19d049101fe13c807f01ce05f402b8053035e03ca0bec27903ae03f2073c27900a211ac0e18095012e039a08bc053036603ce321824d0492036414440eb84f203f433081bc819f09e420583f906160364333824c80ff09e40e3805100fd028622e824880ff09e40e381bf0d66014c0cc819d033e190c03380170616034c04a80a1068e01fa060c049019d01de028846b06820eec060807480e309e407e82450379017e03b805f00e21574075819b0a4503ae1b782b70ac203ac285808f01e6045c377817d04c214e411781fd03d60b1c096822282fb045c1b782b701d6142c04780f30ac213a42af86ef04c2156c103818702fa184436980d30d0d05f61b7850b037605642b2815508c20e1c18b831b07a9045e1b782b701d6142c04780f30ac2157c23082c5059208bc0a080e50a721bbc0dd826102aa05642ad8565040e1a9c1268187087a10d43528387062e0f4a079c36f04a61bba075c2b708c2069c11882cb058e03ac07984e90ac211840d3823102fa1a1c05280c90756045a0bec4610ace05f42b142b7853e15aa038c05f00e20c0c15b4369815a089a181c1f906050c76220848086070dbc18183db06c60ebc294430386d21184181838904ea081c0c3838b06360c740e18199076204d416443b1806200cc116439f888208921b4c36f053e0a4c1b185a68623128423342b780e214ac0cdc36f076103a615485b680e3017c03880e903f2066a111c2b700ce081c018803304450ade2ce86f2833717d4145827f02820dbc0cd82610da2134c26e84df097212b425582430d920344040808f01ee014415b851709c2053a15bc2310599066e149827f06f60dbc2ce84f10b36053c028819b0a22023c2138155038e1a940de419b85261674278814f08c20ada074c0710b5616a430880e90702066a074c0e903f613cc2d5805f04330c242db419b833616da0f6c20704f203d20e0c20701eb11740cf824881d30c4403885ab0b52184402f836f07f203a4129827901ea166436884dd097212ac109815503820fb419d842c81d316ac2d4861107f213cc1b781ed01d2166410c84a68337))) (q (ReplayFast.packedGroup 6 0x1164240401f8192007c06644d586e2119a267c209036d006e12a801a84e709cc13385b4899b082c36144cb8bf2084a264c25309830dbc36e41d985ce0f8a0a9c1d503b2054a25fc45904a112f62ac81570a790dd61ba8273010e1bba25dc44f063a18dc34382a1060112e621282a108fd129611984a4842b12cc2fc821487970ef422583ca893304f424c44ad882e0efc05944ab882e0efc1ef44a78b46167c2c285a7083602cc1de85a107ce14fc250c2e702e60f8a24cc12d00cd10161de86ab080a02ca0bcc44b02f10c061c6831d0d09041609c830081d70a7c16382c5020a03aa24ac2e7015219021a2c39508f90c7620d847d022a11fa088c127058102be1ca835106ae10fc1a280af02221202084c3710749041608281090639108e0aa8422891713542334191803e00940c8426384c61312213c4430d790c7618e822686ef08240ba822c86ab0d5c1aa86df088e04541b4427f86e60e1c25e83a484c717fc1a54179880211bc0bc843d079504961de83e0817b1954092409b84b6109a045c0cd019604dc04d4089824e1b5a00ec08906ee1284131401b857e187418340198116006405e849d0bf217fc10b801d0d7d006600c801b091505f6249827f041a05f2249c20f01ae092a100c2010c61122e322821688d70cec17c4453888e1a82061c3b507760e64061444d8462053c112822702ee1a5a216c209041606ba213c2690add103e3018212880b076c03b420581560d1431941cf86e218020cdc3e7033616842d185a7077a1b84173859e833700040cd851d07ce146c1de820483370f9c202819b039e0fd41d5833b064a097419585d909f21a7a0e7c3e7080a073c0cd440587b215f42bf83bd0b060ebc2bc43d986e20f620e7c1cf07eb008c2f241cf8756073c20283cd879a059620d816487af10e41e540238bde165c28285d30bba0ef419d835b0d560b9c0ba83dd05ee0e441788417004606bc16e8012839f0b4c1d581cf079b09742ec41cf877a106c0e786e10646100c1fa8329064a0e4c009800b036d0b4e2c683a70b25081628f863b0dc1073e1de841b07be10a42158341039e08120cdc5c909fa179c16985eb0bae066c2c843af85ce1b821d5c5d50bc20e9e17386f884c7098c305434d8832115c23e419b8836066a12ec39504b90c8e1e0817507bd0c3612d82610ae103ce1de83cc8003000429f85090aa614ec07985410aaa195429e86890aa103ce2a484e707ae09542fc84b30aaa19542a5853d0aa2106c23f819b051603cc2a642db853e198a12ec35b076909461a18448800300041f385e90bda0ef42f886e105ce176a0f0c395076d066e1ca84890612121208dc5cf002a002c009827e81e7049c15f400180020f9c08d851b087a10d407984070d7503ce22984510a2e002c079411b87ce049428d40018002195408d812588961004236411b87ce168201bc335076d000632a8001011e0f9c2be834d0c69000619183e7000210dc225830c80030f9c129865508da10241a6825d0952123c35f8037000219941418531070e10042f585e708361862000c65508da102412e85f9096612a424f81e30336103c1d0811b024a078416d825100010d36200857c864b0cec1db43238caa11c421b844b07ce0c362f585e708360f7417385d684a30a2c2e385d10cc617120f1c4010ac9066e0ef81e3075e1592079c51708a2114c128402b805a00ac05d40b9836a066c224405d86460c941d3403786960c341a640018756017403f84bb093603cc0008037013e02e20f0c1e1051a0af2207c255024e1b5c0c183a087b7103c225847487af023c36a43d386b60d42185c5ab06150f2630e82bc875f1584200843308da10f4228845307960c3c0e943ab805a00ac05c43a18daa0954245438b8c1a0e1a18bc577062d0e262c580150016004c123438781120dcc1a542d780160b5a140c28106c7102423943478ac2101c0e9425d811e0c1c12e821704a615840ac847308e215942288453081a074e00581d2862f0054009800b04310c2e00a801300160912183c08f04290bf61ab8353006a0d0c1a280150369074e009801503a50bd6221835085b7078c35a4251802a004c12842d7802a004c30d42d588420f72169c5df07ce15320dec27900a206f2168c2790c1102860ce80a1002903d610780f500250b3e22f836c83a3083c10681d0828f036422f8146854f034c153824c84eb081c154845b049107de01e807483cf09d40f381f7056f0a5403380d304990ac6106824e82d7070c0de83f9080a0054005816a82f709e40bd42a586be1ae200bc4fb002d09fe281827e84a31384128424789de091a122c4f304890866276821883df13e40f741e98a0207a20f2c50503c9075e27381d683a713a40e9428989ee0a220dbc035036d0a2627a830a802b0054185400b80160c2a009c0130615005e2dd801684ff170400b42518a2a005a123c589002d09162d48016843315cc00b41ef8b72005a0f4c5bf002d07962e1801683af151400b41d38abe005a0e8c307002d06de1698016836b0b5400b41b385fa005a0d7c2d1002d066e16b801680bb133c24a805c82c7058c0f74185846609420bdc2070cdd05e6168865282cf18ac3114039805600e20b1c1f90c25051e14987008257051c326411787fe124a083c2070cd103ce16782da813f00b404f40eb865a) (q (ReplayFast.packedGroup 6 0x15c24c417980ae05e20d0c0570899067602b82008017015c005401380ae004a07ac05701e9065e02b82fc802b015c00a414f80ae053a05fc057017d061602b830882f7015c155416f80ae19220b5c0570309058e02b8222819f015c067415f80ae1a1a099c057026504d602b813482bb015c34f415b80ae05ea033c05700cd04be02b812e82a717b413485b2825b104409640a1814216520a8c56b04e217c209cc5690b6a09c42ae403f807e0b7c19982f8825b0b8c1ea410d84e614d4134852a81ff1b642f840f980ae070407a800b017103b604786b081d30b9c34740018232000202bc32d064e015c21440d5870609f4239409982c203b202bc05701320f9c2e4405780ae15240fa870280af015c2e480998652174c37c85cc80af0c1417d83c5082a174c22780f8801303a406a812b04f2003c0048099033a015c08680fb8afa0f9c29d40e984f2003c0ce805701f603a415380fe81d303ec13c800f033a015c07481e7025903fe067812c81d3067413c800f027203fc074413981f609e40ce8057025b102c0e140ff81f609e40ce805701fe102c0e240ff83be0a2c06f815501fe16ca07dc279001e002404c819d00ae005415880d301f6033c0e140fb801e002404c83f9002903de2f381590afd035609580df00ae06740078009013209e407880d508ba077c067801501a6102c12681c5051602fc0aa80f701fa020402f82690792086a06fc00f0012026407d80df05ad03ee13c800f033a015c0e180fb019e0a9c2ca40fb88aa03c2074c0e904990286134858680af003c004809904f2015c07d80a0825705bc190410d82be03440e240ff8ada09a415e84cb096503c6106819d04f20924127810d01f6003c0048099019e03c406a40d187fa034207dc19d001e002404c8279041a015c0288015052a0aac1e182b108ba04340bd82b502a607740dc83f081e306740078009013209e4106815d0dd206f402b801507860ac40a9810d00cd037e20983ff002903560e1840b02d503462088014813f11bc18d8470813309e406c845f03a21972041c083069501b61c1865508e100462c58011027a0b9202cc431062610aa008c09f00220a042ca856d03f20ae427780628023165c008809f00b203fc0368203071a164a02cc56d0b2e01642ca855904e202040088203013e13bc2c581630592161414586c9094617f403c84d90486034407e806d08ca0fcc217847b08ce0edc1b8858e80b313bc2c585970976164a008c4ef0b160844078809f0592037c008800900b204ac04c405981e20b2406f809f0b1613bc343800900b216540ff856d097a0204039858e80b311cc08284070712016406a80fc81bf07fc07880df01f6091c04b823881f7025411c40df8b1613bc06f859681e3027c07f80f1062a0c7c07d812d021e04342cb84850836164a096c4ef0b161a1c03382c903ba10ba078c4ef0b1603c43438211059103c604f80fb021e0354086838901e2165a082c3f708e503c620c8484813f027c2b640df8482037c096868681db014c0e340df859a0b1c1018648813f05441b7859506fa0e1404f81cd071215b4225859101e2037c09c80ec81bf16541c2809f06fa0e242b681cd0896164406f80f182aa05640ad853d0ab207fc0df83ed0855037e2ca81cd0ada037c225859106de03b407882ad03f204141f3853c81e313bc2c581630b2d03b60dd850e81bf16540e680ed06fa027c1c283890ada10dc21a859709de162c20c814d08fa0fc423f8499032e0a2c08a82990c921a1c2c2842f00da03dc06880df047e004425781a10bfa1a4c0e340ed89de162c07680f1077e165c0b181a507d60fbc1f6847d08fe0454343842a839b0df41c2809f079e11ba0d2c1a5039a075416443cf88a20e221e5c3e70b210efe1df856c8563117415843bf85720efc1be8385013e0e24228846f086e0fc420b8592813f0c6c04f40f181e210242ca856d02a30ae402f40f1879607e407881c3038e054412380950ada143c0aa836f03750f2e0fc80f1057200942b681c708120efe02f8594874b117c06c824a813f0df41fb838880ff01fc24d809e86cb102c359407787c60f7421e83c10c5a12e403b43478462089a195c39506ba0ed2190c20d0782057437342d788160fe408d42cf81b20b3a16ac44307ad013e22d845708b2013a169c033006a0f8a061c365018504a61178128821708bc085417d84f205f2162c2d30b2d028610680a085870d7c33f42bb877a1aea15bc4030d75078e204834683a710041e541ad86ba114a0d4c40903c503961df82d481bb15840e9404f8b3a0b5a013c5d30016174c00a801303c900861b88269079d001e0278007004e00840d681a90362092c03a832101ca03720f5c293040e0892094c17305ce04a41f081fd03d60ada094c17309ae11140b98128856f111413bc14f06d2019a131c2d907a1090616682c505421262058c20b016107260188033045105c60b882af044906360c680210325068e0f9803d02c206520b6c2090d6d01ee03d84de8253072411281930096053a085c207052609dc113822502e205b412081f103fa019c15b810b0da6068a091c12306e604a2120c27709320b0a0e4c02f0066064a0a6c2a1083e11fa094c263074903e6196832b08f9000e09482bb048205340e4800280ab025c02a80f889bf042c05840c98726) (ReplayFast.packedGroup 6 0xf04011866b045a0e3c08a8123056601c429b827d06fa11c2011c001015a06740478001013a02ac07680b9093a01142fc86c1031d005e10584ce8003005c2aa80010a96006c2a8401780020ae4027805f0002005c03e8023053e0a842c684ef072a04d4244816e8047023c0008017009e01f401180af06060482057c017000201f406d8023819217642c6802301e608fc220833507620572011c457004501f60fc804f002e000415c80af00fa115c22c80f108f20a7c15182a109de0e240338135066e017c1db40f1809e000415c805f0002005c0578101072a121403e845b0882013c05a808f0606048421280f7076203c2090c53302820972078c395090a10940784101809e000415c805f009e02bc03e845b0002005c05a808f060614b40a0819a80fb000402782b900be000400b80af016a01f414f8299054203de27780f1826a066a03ec001002e02bc331807c815f013c00b80010572023c02f83030a6e05042ee835b0bba17bc2cb850507760ed41cb86ab067a05dc033404f802e000402780af0b2a17b42ed829f01b70e54331843f042102be22780af072a198c14f82a3054213bc09a8067067a0d6c1dc40af889e01f611f85d880ef0b9c057404f8002005c0fc804f011e01dc21a844f08b6115c22c85950bda176c28185a502360a7c1ca8485084a04d403e81e106de0e0436e825f0a6901f6189830f0c7d01de07b844b01e201dc08083950cc611f414f82a30532164c1de842107120de41a184bf06da01f406d41018b1a176414f862d01921084079407788960dfc03b40f78b2a0b6c2ed40f38016004c00a81ee81e30e0c328404f846a17c200bc08f009e005c04f83030a5d027e1ba8530802f000412680170bc2163c11c85e2802f013c00b809f011e03dc299838b042d027e0798017849a023c00080f10bc217542c785e3053e113c225862d090210841cd8017013e103412984c10c71005e009800b002a005a078c04f011e14c409083870986183c24886cf0302085a027c04f000205a408083e7034a086a027c00102d20404078814708b610d4047807307b2055c02785a30ab6104415d40f1800205a408080f1028f090c2f040f1800205a4080808f00e60dc436683d902aa055c36e847704a6136423183f3094e0f5414c849305c2051c2b380f103d1051e00d823e8203118404785970bca075403983710d9a054413083e702aa11dc2d385eb09b20a4c0a381ed08c6009c1f9810082d305a410d816901e703cc12641a58036175a0b4c24d000202d40b48435089e116c22b84590b2a17b42ed811b0a0606920b4c00102d217b4141844b0c3e11c42b3836f02ae06ea0b4c24d00020ef40b486890b2905a6141844b0c3e1854238809f07f60df41448013001600540b481af07a109362f881f9046b17bc32a85dd0402165a0d2c6ab057605dc11a81a50335090612085ec8487006c2ea42418bc20dd4299423f8d12163211cc29f0c6d03e60098015001607a2079c0010036083203bc40d0c71008e210862c80370b9c20d80768003008c07980f90a82152c1ca800104d20c1c25485fd091e136435f846505b20f1c1f9854f05aa006a10ac41b0689006e2a5863d07a5000607c808f01e6008c2a5853d0a8202d42a9844f0cc60a2c154853f04aa1b7400d836f000103e6079802301f20852111c2070cad085610a85b500be16b41ca85870b660b9c1ad835106ae10fc01883b309020cf40c242158b5a0e542d9844f08fa1084173835b07220c2c1bf81a9865e0eca07cc0f30046023c0d482690dde0854183836f0bfa136423283f301f204641e640f981f21232108c35b05350746227844b080202f4264846e8353008c0798179072a0d6c0d485950bda0b9c341841b04220bca0d4c0f306b6008c1ca808f089e11f419d841b07660dbc1c186dd04ce14ca0bcc5db0b1a1764227841b06760c8c34d847d025a0e4c2038013001607ba096c41b085103ce01180f30a9a0f9c1d585de81e7008c07985410b0e023c0bc85b503a201cc129810d04c209c40aa81590b3215742d8845b0012081c1548493049607b412280d9025a0c2a0bcc17907ce16c20bcc5b302f2094c18384a9091e1afc16c81d281e7008c09380f30a8e154429e808f004200642a982390a7e095400d83a1051e02240e58069007103ce07981a90042088a0d4c0f30352008c1348153074e176a079c023016a08ec079821b0352095401183e70b22168411cc2a90c6d03ce07981a9824e023c044821501f3060c16040f384a6099c132825501e6112c22785930a66159c2d183db0012081c154838506fa072407c40f388960f14227823906de06ec0aa81a901e508e622583c5035211d2111c3e70bd1088613482550142169414b82070891086e1f385e6842308841f1420d87ce175a011c555041a0f9c01185ea841b16dc2f285dd0bde165c01085f10caa0f9c2f58201895a141422581d3077a0adc1708027085a09420fcc3e70bd507d60c2848108fe0e740f3c41f00cd03ae075862c83a307442da41d583a217c20e6c0310399074604783710db90736019822a838f17941c18536838b07cc0ad410185ba0f5202bc101039600e2004c057001104a602b81288387015c24140d180ae0342078c05701e1037e02b80de8217015c08541bf80ae09da0dec057060106e602b8354834b)))) (q (q (ReplayFast.packedGroup 6 0x1792034c0010a3e17741af85970002147c03982310bba02a428280cd00d215540378047029d01a60fc85970002147c2ee8073015208c403b8087019a1414034408784620a740d6836880ef000428f85dd0b2e02a411882e7037101ce2ee80010a3e165c00780730aa9003e0548505046605cc007807680e701cc0fc40758002147c2ee8597015214140fc8555046605cc007807480e7000428f85dd0b2e02a428280730aaa01c41fa4073846605cc007807280e317742cb80710caa0802038c0ff0be201c41b884dd09b2181c30784770ad601f61098423069101de266822904120792039c073024901d60dc8073802e08a2038c0ff09aa17c2037c23302e608aa036c39d00cd01a61de86ab016601240ed806680c7098420786d080bb050c098806680af11641cd847c80830ef40594027833a17ca012c1730466004403384450df9008e054835d072a0d4c21f81f5067605141dc401f8df210040e982eb025900460e4818502d5000e08e8002801f01041198173045608a403e8191017e0312006c041003e032c05f802503150006000800f0022017401185d90b260e5414f822f090205b4220800d00ad008e008800f00ba000405a8027072a008c0224027804e163202ec011000214142cb85ef0252177202bc171037e04d40fe80c0808b0d6c03b402782e60a7c1178023045608941cc80b0804705cc14f822f073e1202008c00f0022008c2ec85ef0b66009c2f3808f060e1b7425485fd06de123c25a84d90d7e01142f683c708c90116227866304ba0a2c34a40278046003c2f785d9072a004400080450bda023c18384a90bfa123c26c8026808b008c2f7808f03a1009e1ad833b07660dbc1a7846905b20fcc1ea846b031210ca011c011001e008c2cb858d060e12a424786bf05b20d6c173839101ca0bc419783888047008c0008173001e106c16983df087a0cec18e85fb0cee019a011c023000205cc00885f10bba0c1c25485fd091e136435f8465078e1aac2f54023800205cc0078023004e0e541ad82e705ea0f82013c461009e0002011c6550bba00040b98011001e023c18386dd09520dbc24786bf05b203a4236835b05ce0764178839107d20cbc01340118022164c00885ef0bb2003c02585b304aa168c15486628023004405080110b2e094c0078001016a113c0118587072a099c132825508fa149c2ac858508420e0c03680d50872104c16783888023003c00080b5002203fc025802300a20aa410383b100890146028830d04d21662028c0f70b6901160868139072a121c2108425025e0114186826900c607142cc40458272043412985b504aa1694103817d02b6092c029803d03e6036403a83370235008e2d68269008900460078001016a1184008804b042a011200cc0f104ce0954294401188c2094c1d185050b6e099c13282550a6e071c2b585a7052e04ac0ad813f03e6014407e80d901ae07940b081f7022e0cdc013400f8002008c00780110b261784047829f045e05b400680570dba0dc41b985ed0a660a0c00c4057853e08bc0b6800d04a600642f6824104c202bc2d14019889e03aa006c00d000a07a2008c00f0046000400885d50b1e05cc14f822f045600c40944011801e006402b808f0dba0dc41b985950a4e0a0c00840578032003c011800102e60a7c117822b0062015c04786dd06e204a42ed4057800205cc011800f053e08bc1128441045600c404e80190972120407581130506070c03382cb023201bc0c58155042614c42548087093e02da00cc00f004600041298019011e015c2ca809f00e60dc436682710156055423b855900a613640f882e880af0004011800f0032094c02b82990b0a097c008852680af113c25c84ef0b1a12041c7839d0386019c164813d023209fc293401984a605cc14f822f04560894018844101d5003e0118001001e17842ea80710b1d003e0078057003216ca02bc0570046003c00c81210b59015e007858700330c1c25485fd096a131c24f800102fe049c04480ed0582006402e82bf00d2015a010c1030521003e011800104a6012c00785b30b26054c010826704ca095429985670b46037c15482070382124c1d8824b03d2056c06c816103e61b14005404b887a10d421f844f08b608840a0400f8046000402580a102e6003c06d82a9020205062da830d0b31040601080f784aa1692007c00d000a003c28180210489036e04780a1021a094c00080db0b6a01cc1b886cd061a09c40aa84770b32157426c815b08c607cc028836681b7008412a85690b4a056c0be81f302c200f40c7404b84a6008c00080b508c201140808141046e161c133826504aa149c2ac858509de05ec0f9812b05ce012c07281a3032a03dc06d82468283008c00080b508c20114011812180e20002085c41b03b1040631b802281ef0df41c2838881e3166412f852a808b01142d640db841e035c12781b108e502be117810b006607aa055c25304c209c42c2855908b60a640958493048d01f6222817307c2063400b407b844a110411f407188361282027c41b05a616342ed844f0c6e0c74157819d037901162c685d90bb605cc227826704aa14b42cf82a9040e011413e824a808b01ec1164023800214142cb85ef0bba04a42f780010b6e179401085f10caa023c2ee859702e6141417381d901d20f8420e8443088a) (q (ReplayFast.packedGroup 6 0xdc4093828b0042096c245838f0afe106c2434021803a15ec275857509da0154230828b0ade0084103825304de004413a824b0a4a07040ad800901b2035c18b81fb04320ce4205800705a10076000828b00b6116c2b7801d08b2115c18b802f0af1016e14586630af10156000856c803b0074298405189ba12dc24882c1030602ea017c395005e00c4177402f866a0e0424283b7083e04ba010c127009a072c017805b00421352026c1110966125c26a402f86e2049c148804d096613140178110809f120423f839903cd00ae1b586168043137426d8491098e00ac0108108809b125c233402380460414239840903c60e94291404b881610ca024c00b002a02e200cc0190a49008e13e827b0a45001e17f8006801b0ae4011400780c2001a002c0050019011e103866c804703840114043806202b403340038572000a01dc4d1007500fe1bf846c807709bc305402d805a01fa01ac15b03f60b42017c06b0751009e1428362804b0fdc0f1402384b2008a00bc447002e1af2011c0190add007e1338522803706dc1ac40118ad216041368556801f192c2b782570aad000e04d80510b01000600780030bc217bc000851d0bb20d742c980a9072a0d5c01a80228007003c2ec85930002147405485ef00060a7c1188347039a1104008862900bd00460078593000214742ec80a9000617bc14f834704620824220822b029a039a001c00f0bb2000428e835f001e000c2ec80010a3a164c00d85b30bde02a411982230b46095401280810dba0dcc2998095012e01340b3808b002e0042001c00f0bb2000428e8593003616cc2f780a90466088c2d182550b9616f427f801f0102024429980270bda0dc400184d500c60a2c26c8155044e11dc222843b04c60d22013c2330152113c225840108de02f407780c5005e011c0fa4025846602a402680ca803f003c2ec80010a3a164c00d85b30bde02a411982230b46095436e837103a217b200dc00f0aa2086c00780010a3a17641af800f0b661544000851d0bde176400d85ed00760dc426a860709ba136403a85668037003c2ec85930002147405485ef089e112c20081d108de11b404080910a6603bc063802f009207d2007c001001e006c013801f004a006c00780010a12152c054839506ba1a0a012c01b001e000401280278b1a01542874025804e007e0b98025003e02a4119804a804f0094027801b001e000428485530a9a02a40138541053e0172013c01b09ca150c2a3800f004e0a2c154853f000709a426a837109a6137436e806300f212dc0498085057a000c15f4027803600040218508804b006c00780010a32152c1198173004a0a7c03d40258036152c0008519001e16b401f80010a32006c2a58233001e01bc0e680a5004a011c013404f809e003c2c680010a1e006c02ac0550a79017e258806d090101561af82e7009a029c07282f7061e0e241cd8698809f007c02780a900aa08cc0b9804b809608a202ac00f009e007c00d841b0c7a0d7c21380b2808702a41bb806f0036003c1af82c3040a1a0c22381d7071e0e741d8822d008605dc03380730a420244091403386be00ca027c4610036003c027854a807f0a2c154859f04aa05cc119804d094a064c0aa81df079219f200fc001003614240b985190216003a00dc01f02fe003c01f801b0b1900fe034801f001e0a7c038800f003e0a7c0348231039a00fc15c85db00ee110422d845708b20d1c0d0822501e6028c348814302ea06cc02f81ab00aa14b203bc01f047e003a01fc01f02fe003c00d803e80e302a402ec3470097111c161403f801e007c227823e803f007c01f804b077a017400f404b86be0004038401f807e000428c8361003e083201fc00f00d200fc02585ad092a161a025c03f00d2003c0258077072a00ec03e80870b2a16440ac82130bfa106c10a84d900ae115c233838906de06a2043c00f092a01da03ec00f00d2012c01f8077007605fc03e8595011212f41738405010e0e440684089801e084c2fe84d908ca0fcc043c39505ce0e441a880e505aa0b741c4407d801e00cc03b403b814202a401d40778bb608340d5852d0276003c03b815502ae158c2c6807d0c9e0dec1c080f280fb108407283fd06460f5417082ed036e028c04a865a80ef09a42c6800f042617f426c846706de01f41de807680fb106c007407785a60f7c0bb80c2809700fc034800f089e012c1ca847d0842109403b8031015204cc195837906fe0e2203bc39506a60d5c1a1803502660cac1bf800b032d012e01f846102f2003a01dc04b04d200ea01fc077007e01a403e83ca80e7025c039407d801e0b9c21386e080ef083401fc2c5003e01a4007803381520b9c16182050d561a0c0728343006605dc0ba839d036a019c01f800a8077014408681390a060aa40be815b012e00ec039c137018d007e007858d0baa01cc00f85db06e2135430384dd09b2158c03ac60f08ee01f200fc01f001d01ce2d68253009609a4133826504aa176c29685630b3e0f6c15482070382061c1c280f280d30004034807187ce146a034c001077a146402ec3af001f00042cb851f0bba0174007855480bb165c000851f0a0a1774054806900ba0d7c038405d846201740bb862680e301a4000851f0bba165c054850500e204cc0bb82a505ce110c22383e503ba08b2038c07500e2) (ReplayFast.packedGroup 5 0x1774119802300320022011c5dd088a008a014c33100b500260a48008804f05240af40258292019a011c68d00bd007e019805e803b01bc02f401b8166017a00cc17300bd00461ee805e801f106c02f400d867e10c2004c2250dca0612003c0010ae1000e010801b0572001c001800d0031000e00d8003000e003c32a800904aa13b42048027070a0df418b8419069a11fc08a80cf0855002625380078006195402a82070036094c15483b10012001c08382070552092c240836b021e00ac033802f01e9002600d825300aa081c15483a5000619541d88009004a00440e0802706de0e1418b81bb02aa00d2008c253074a0384011847f070a106406e400984ca00b2003c007003e155a003c26b04ca1492001c01b000e116c001400780360ae4003810d0b02006c1378524800f006c0018001047a006c12982b9016a00442768009003a08ec02a8207020e0aa413a804703da058c24983a5019e086418b8339000e0d9200ec01b0022094c014801d040e0152014c2a900a9007600484ed092609241d2824b043206640cf831701a6014c03381f301320c4c18c81f701c600f40b080288037008400085790002007400d843509da16042b6804103ea101c19c812d0afd007602a804d072a006c00e843900ad007601d801b086a0d1420f8395042a00c40218533025e014401b401b8092047c00e801b00020afc2bd84b30bfe0e1a00dc04901c201140258655003600fc05a803906821a740798379019211c431c8409050d00e601f82b9009e01940a58039069a0c941bc8288807300fc1c9828907ee1a741d6846c803700fc1ca8663069a018401c8013002a002c223821f0035012e024803b00d2176c01d845908ae046c28183950096018a034c049007601a42ed404f830a013a034c049007608542f640638bda00ee08f801d007501861bc81a6808b017405a8044807f101c01f405786b60d4a025c335083601642428429017e012a01dc03b057d0126000856d0a4a018402480418af215fc20d804100ae03ec18b81730955018603080010b010186030804c806f00dc1a680f880c3017c00e816506760fcc1c681df057a12cc24b846480bf00042bf404d809a00042bd405d800215e202dc403085101461bd8488809b00740e74045808a164a025c31b076d00de1c08036803b0084000801c8093101c1c2863880730a240098048803b0a2c00e8581005b18dc2bf401d803a00860008582803b0004230802108b6000c00e85750af615bc146828f024e0dc423384db098e0ea426c847701061374248804d00d60c44016808d00a200e405d402180020082017c33903f6012a010c01d0af6))) (q (ReplayFast.packedGroup 2 0x2c00a8013004e003c0068024802b11fc010401385460082007c2a10041002e0078020800b1164010400388ae0082000c0010b0601742b680030a1a007c00280fa801300540058013036d0016004835f001208cc00280190d59001600e8009015208cc10e8005002d007600480a90039008e000857c8013) (q (ReplayFast.packedGroup 1 0x1c21e800b000a006c0ff854a800f005c000c001000d001600680590007002c002800300160052002c013001e0092001c43d000a000c0048010802f) (ReplayFast.packedGroup 0 0x800b000a001c1018002800f00a401183e70002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2364519 : (runProg 5 (evenMask 217) (s2364519,get4 s2364519 0) p2364519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h42 h44 h58 h60 h64 h90 h100 h106 h116 h120 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R (R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u52 := (R (R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have good : Claims4 f s2364519 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z1227 120),(R u120 Z2790 120),(R u1 Z5 1)⟩,⟨Z440,Z1541,(R (R Z3260 u123 123) u128 128),Z440⟩,⟨(R u7 Z722 7),(R u101 Z1892 101),(R Z3930 u51 51),(R u7 Z722 7)⟩,⟨(R u52 Z986 52),Z2370,(R Z4032 u90 90),(R u52 Z986 52)⟩⟩,⟨⟨(R u65 Z64 65),Z1384,Z2843,(R u65 Z64 65)⟩,⟨Z520,Z1588,Z3439,Z520⟩,⟨Z771,Z1957,Z3960,Z771⟩,⟨(R Z1070 u69 69),Z2432,Z4059,(R Z1070 u69 69)⟩⟩,⟨⟨Z181,(R (R Z1469 u25 25) u61 61),(R u121 Z2941 121),Z181⟩,⟨Z587,(R (R Z1632 u28 28) u64 64),Z3713,Z587⟩,⟨Z800,(R u120 Z2057 120),Z3984,Z800⟩,⟨Z1125,(R u121 Z2529 121),Z4100,Z1125⟩⟩,⟨⟨(R u71 Z320 71),Z1507,Z3158,(R u71 Z320 71)⟩,⟨Z652,(R u100 Z1754 100),Z3896,Z652⟩,⟨Z902,(R u100 Z2267 100),Z4007,Z902⟩,⟨Z1187,(R (R Z2644 u116 116) u123 123),(R Z4148 u51 51),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1276 121),(R u120 Z2794 120),(R u65 Z22 65)⟩,⟨(R u42 Z453 42),(R Z1551 u90 90),Z3319,(R u42 Z453 42)⟩,⟨(R u71 Z740 71),(R u101 Z1901 101),Z3940,(R u71 Z740 71)⟩,⟨Z1008,(R Z2378 u106 106),(R Z4037 u27 27),Z1008⟩⟩,⟨⟨Z87,(R Z1391 u123 123),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z87⟩,⟨Z529,Z1592,Z3569,Z529⟩,⟨Z778,(R u101 (R u71 Z1997 71) 101),Z3964,Z778⟩,⟨Z1103,(R (R Z2461 u44 44) u64 64),Z4066,Z1103⟩⟩,⟨⟨(R u100 Z185 100),Z1495,(R (R u121 Z2945 121) u123 123),(R u100 Z185 100)⟩,⟨Z595,(R Z1656 u128 128),Z3763,Z595⟩,⟨Z804,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3989,Z804⟩,⟨(R u7 Z1132 7),(R u52 Z2557 52),Z4121,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z340 7),Z1513,(R (R Z3183 u58 58) u61 61),(R u7 Z340 7)⟩,⟨Z687,Z1817,Z3902,Z687⟩,⟨(R Z911 u90 90),(R u101 Z2311 101),Z4015,(R Z911 u90 90)⟩,⟨(R u120 Z1212 120),(R u101 Z2729 101),Z4156,(R u120 Z1212 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1282 u90 90),Z2798,(R u65 Z31 65)⟩,⟨(R u42 Z459 42),(R (R Z1579 u27 27) u63 63),Z3339,(R u42 Z459 42)⟩,⟨(R u71 Z748 71),(R u101 Z1933 101),Z3944,(R u71 Z748 71)⟩,⟨(R Z1020 u116 116),Z2409,(R Z4044 u27 27),(R Z1020 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1426,(R (R u120 (R Z2910 u116 116) 120) u128 128),(R u71 (R u65 Z125 65) 71)⟩,⟨Z541,Z1598,Z3610,Z541⟩,⟨Z790,(R u120 (R u100 Z2049 100) 120),Z3974,Z790⟩,⟨Z1109,Z2474,Z4073,Z1109⟩⟩,⟨⟨Z287,Z1499,(R u121 Z3136 121),Z287⟩,⟨Z599,(R u101 (R u65 Z1692 65) 101),Z3868,Z599⟩,⟨(R u65 Z843 65),(R Z2217 u123 123),(R Z3994 u51 51),(R u65 Z843 65)⟩,⟨(R u71 Z1163 71),(R Z2591 u116 116),(R Z4130 u63 63),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1518,(R Z3207 u128 128),(R u71 Z366 71)⟩,⟨Z696,(R (R u100 Z1865 100) u116 116),Z3908,Z696⟩,⟨Z948,(R u42 Z2341 42),(R Z4019 u90 90),Z948⟩,⟨Z1219,Z2748,(R Z4167 u63 63),Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1313 u25 25) u58 58),(R u120 Z2834 120),(R u1 Z38 1)⟩,⟨(R (R Z490 u90 90) u106 106),Z1583,Z3386,(R (R Z490 u90 90) u106 106)⟩,⟨Z758,(R u101 Z1937 101),(R Z3952 u43 43),Z758⟩,⟨Z1051,Z2418,Z4050,Z1051⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1444 u90 90) u124 124),(R u121 Z2933 121),(R Z164 u36 36)⟩,⟨(R (R Z570 u28 28) u44 44),Z1606,Z3620,(R (R Z570 u28 28) u44 44)⟩,⟨Z796,(R u120 Z2053 120),Z3980,Z796⟩,⟨Z1121,(R Z2486 u128 128),(R Z4088 u43 43),Z1121⟩⟩,⟨⟨(R Z296 u69 69),Z1503,(R u121 Z3143 121),(R Z296 u69 69)⟩,⟨Z635,Z1712,Z3876,Z635⟩,⟨Z879,(R Z2222 u123 123),(R Z4000 u27 27),Z879⟩,⟨(R u71 Z1172 71),Z2633,(R (R Z4142 u43 43) u51 51),(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z418 65),Z1534,Z3253,(R u65 Z418 65)⟩,⟨Z700,(R (R u100 Z1870 100) u116 116),(R Z3924 u43 43),Z700⟩,⟨Z964,Z2358,(R (R Z4026 u43 43) u90 90),Z964⟩,⟨(R u120 Z1223 120),(R u120 Z2783 120),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1228 120),(R u120 Z2791 120),(R (R u1 Z18 1) u5 5)⟩,⟨(R u42 Z444 42),Z1542,(R Z3261 u128 128),(R u42 Z444 42)⟩,⟨(R u7 Z725 7),(R u101 Z1895 101),Z3936,(R u7 Z725 7)⟩,⟨(R u52 Z989 52),Z2371,(R (R Z4033 u63 63) u90 90),(R u52 Z989 52)⟩⟩,⟨⟨(R u65 Z65 65),Z1388,Z2845,(R u65 Z65 65)⟩,⟨Z522,Z1589,Z3563,Z522⟩,⟨Z774,(R u37 (R u7 Z1962 7) 37),Z3961,Z774⟩,⟨(R Z1072 u69 69),Z2435,(R Z4060 u51 51),(R Z1072 u69 69)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z1470 u25 25) u61 61),(R u121 Z2942 121),(R u100 Z182 100)⟩,⟨Z588,Z1653,Z3715,Z588⟩,⟨Z801,(R u121 Z2102 121),Z3985,Z801⟩,⟨Z1126,(R u121 Z2532 121),(R Z4102 u63 63),Z1126⟩⟩,⟨⟨(R u71 Z321 71),Z1510,(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z321 71)⟩,⟨Z679,Z1757,Z3898,Z679⟩,⟨Z903,(R u101 Z2304 101),(R Z4009 u43 43),Z903⟩,⟨Z1193,(R (R Z2645 u116 116) u123 123),Z4151,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1277 121),(R u120 Z2795 120),(R u65 Z23 65)⟩,⟨Z454,Z1553,Z3331,Z454⟩,⟨(R u71 Z742 71),(R u101 (R Z1904 u69 69) 101),Z3941,(R u71 Z742 71)⟩,⟨Z1017,(R Z2380 u106 106),(R Z4040 u27 27),Z1017⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1392 u123 123),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R u7 (R u1 Z89 1) 7)⟩,⟨Z535,Z1594,Z3570,Z535⟩,⟨Z785,(R u101 (R u71 Z1999 71) 101),Z3965,Z785⟩,⟨Z1105,Z2462,Z4069,Z1105⟩⟩,⟨⟨(R u100 Z186 100),Z1496,(R u121 Z2977 121),(R u100 Z186 100)⟩,⟨Z596,(R Z1657 u128 128),Z3823,Z596⟩,⟨Z805,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),(R Z3991 u43 43),Z805⟩,⟨(R u7 Z1137 7),(R Z2588 u116 116),(R Z4122 u51 51),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z344 7),Z1514,(R (R Z3184 u58 58) u64 64),(R u7 Z344 7)⟩,⟨Z688,(R u100 Z1845 100),(R Z3903 u90 90),Z688⟩,⟨(R Z914 u90 90),(R u101 Z2317 101),(R Z4016 u63 63),(R Z914 u90 90)⟩,⟨Z1213,(R u101 Z2736 101),(R Z4157 u63 63),Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1310 u25 25) u28 28) u58 58),Z2799,(R u65 Z32 65)⟩,⟨(R u42 Z460 42),Z1580,Z3351,(R u42 Z460 42)⟩,⟨(R u71 Z749 71),(R u101 Z1934 101),Z3945,(R u71 Z749 71)⟩,⟨(R Z1021 u116 116),Z2411,(R (R Z4045 u27 27) u51 51),(R Z1021 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1428,(R (R u120 (R Z2911 u116 116) 120) u128 128),(R u71 (R u65 Z126 65) 71)⟩,⟨Z543,Z1603,Z3615,Z543⟩,⟨Z791,(R u100 Z2050 100),(R Z3975 u51 51),Z791⟩,⟨Z1112,(R Z2482 u128 128),(R Z4074 u51 51),Z1112⟩⟩,⟨⟨Z290,Z1500,(R u121 Z3137 121),Z290⟩,⟨Z628,(R u101 (R u65 Z1698 65) 101),Z3873,Z628⟩,⟨Z859,(R Z2219 u123 123),Z3997,Z859⟩,⟨(R u71 Z1165 71),Z2592,(R Z4131 u63 63),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1519,(R Z3208 u128 128),(R u71 Z368 71)⟩,⟨Z697,(R (R u100 Z1867 100) u116 116),Z3910,Z697⟩,⟨Z952,(R u42 Z2342 42),(R Z4021 u90 90),Z952⟩,⟨Z1220,Z2753,Z1220,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1314 u28 28) u58 58),(R u120 Z2837 120),(R u1 Z39 1)⟩,⟨(R (R Z491 u90 90) u106 106),Z1584,Z3427,(R (R Z491 u90 90) u106 106)⟩,⟨Z764,(R u101 Z1939 101),Z3954,Z764⟩,⟨Z1053,Z2420,Z4052,Z1053⟩⟩,⟨⟨Z178,(R (R Z1446 u90 90) u124 124),(R u121 Z2934 121),Z178⟩,⟨(R (R Z571 u28 28) u44 44),Z1614,Z3632,(R (R Z571 u28 28) u44 44)⟩,⟨Z797,(R u120 (R u100 Z2054 100) 120),(R Z3981 u90 90),Z797⟩,⟨Z1122,(R Z2487 u128 128),Z4090,Z1122⟩⟩,⟨⟨(R u7 Z304 7),Z1504,(R u121 Z3144 121),(R u7 Z304 7)⟩,⟨(R Z646 u69 69),(R Z1735 u36 36),Z3878,(R Z646 u69 69)⟩,⟨Z882,(R u100 Z2254 100),Z4001,Z882⟩,⟨(R u71 Z1174 71),Z2639,(R Z4145 u43 43),(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z424 65),Z1535,Z3257,(R u65 Z424 65)⟩,⟨Z701,(R u101 Z1889 101),Z3926,Z701⟩,⟨Z966,Z2359,(R Z4027 u90 90),Z966⟩,⟨(R u120 Z1224 120),Z2784,(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1229,(R u120 Z2792 120),(R u65 Z19 65)⟩,⟨(R u42 Z450 42),Z1546,(R (R Z3262 u123 123) u128 128),(R u42 Z450 42)⟩,⟨(R u71 Z736 71),(R u101 Z1896 101),(R Z3938 u63 63),(R u71 Z736 71)⟩,⟨Z1001,Z2375,(R Z4034 u27 27),Z1001⟩⟩,⟨⟨(R u65 Z69 65),(R Z1389 u123 123),Z2850,(R u65 Z69 65)⟩,⟨Z525,Z1590,Z3564,Z525⟩,⟨Z775,(R u37 (R u7 Z1973 7) 37),(R Z3962 u90 90),Z775⟩,⟨(R Z1073 u69 69),(R (R Z2458 u44 44) u64 64),Z4063,(R Z1073 u69 69)⟩⟩,⟨⟨(R u100 Z183 100),Z1487,(R u121 Z2943 121),(R u100 Z183 100)⟩,⟨Z593,(R Z1654 u128 128),Z3759,Z593⟩,⟨Z802,(R u121 Z2106 121),Z3986,Z802⟩,⟨Z1127,Z2541,(R Z4116 u43 43),Z1127⟩⟩,⟨⟨(R u71 Z327 71),Z1511,(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z327 71)⟩,⟨Z682,(R Z1763 u106 106),Z3899,Z682⟩,⟨Z906,(R u101 Z2307 101),Z4011,Z906⟩,⟨Z1209,(R Z2646 u123 123),(R Z4152 u63 63),Z1209⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1279 121),Z2796,(R u65 Z25 65)⟩,⟨(R u42 Z455 42),Z1555,Z3333,(R u42 Z455 42)⟩,⟨(R u71 Z745 71),(R u37 Z1910 37),(R Z3942 u90 90),(R u71 Z745 71)⟩,⟨(R Z1018 u116 116),(R Z2381 u106 106),(R (R Z4042 u27 27) u43 43),(R Z1018 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1393 u123 123),(R u120 (R Z2908 u116 116) 120),(R u7 (R u1 Z99 1) 7)⟩,⟨Z538,Z1595,Z3589,Z538⟩,⟨Z787,(R u101 (R u71 Z2000 71) 101),(R Z3972 u43 43),Z787⟩,⟨Z1107,Z2463,(R Z4071 u43 43),Z1107⟩⟩,⟨⟨(R u100 Z187 100),Z1497,(R (R (R Z2998 u90 90) u106 106) u124 124),(R u100 Z187 100)⟩,⟨Z597,(R Z1658 u128 128),Z3861,Z597⟩,⟨(R u1 Z817 1),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3992,(R u1 Z817 1)⟩,⟨(R u71 Z1158 71),(R Z2589 u116 116),(R Z4123 u51 51),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z364 71),Z1515,(R Z3205 u128 128),(R u71 Z364 71)⟩,⟨Z691,(R u100 Z1848 100),(R Z3904 u90 90),Z691⟩,⟨Z945,Z2325,(R (R Z4017 u27 27) u90 90),Z945⟩,⟨(R u120 Z1215 120),(R u101 Z2742 101),(R Z4160 u51 51),(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z1311 u25 25) u28 28) u58 58),Z2804,(R u65 Z33 65)⟩,⟨Z467,Z1581,Z3382,Z467⟩,⟨(R u71 Z751 71),(R u101 Z1935 101),Z3947,(R u71 Z751 71)⟩,⟨(R Z1022 u116 116),Z2414,(R Z4048 u27 27),(R Z1022 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1437,(R u121 Z2931 121),(R u71 (R u65 Z127 65) 71)⟩,⟨Z546,Z1604,Z3616,Z546⟩,⟨Z794,(R u120 Z2051 120),Z3978,Z794⟩,⟨Z1113,(R Z2484 u128 128),Z4077,Z1113⟩⟩,⟨⟨Z291,Z1501,(R u121 Z3138 121),Z291⟩,⟨Z629,(R u101 (R u65 Z1703 65) 101),Z3874,Z629⟩,⟨Z864,(R Z2220 u123 123),(R Z3998 u63 63),Z864⟩,⟨(R u71 Z1169 71),(R Z2593 u116 116),(R Z4140 u43 43),(R u71 Z1169 71)⟩⟩,⟨⟨Z386,Z1528,Z3209,Z386⟩,⟨Z698,(R (R u100 Z1868 100) u116 116),Z3914,Z698⟩,⟨Z958,Z2345,(R Z4023 u90 90),Z958⟩,⟨(R u120 Z1221 120),(R u120 Z2780 120),(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1378,(R u120 Z2839 120),(R u1 Z45 1)⟩,⟨Z493,Z1585,Z3433,Z493⟩,⟨Z768,(R u101 Z1940 101),(R Z3955 u51 51),Z768⟩,⟨Z1054,Z2427,Z4055,Z1054⟩⟩,⟨⟨Z179,Z1447,(R u121 Z2939 121),Z179⟩,⟨(R (R Z572 u28 28) u44 44),(R (R Z1628 u28 28) u64 64),Z3708,(R (R Z572 u28 28) u44 44)⟩,⟨Z798,(R u100 Z2055 100),(R Z3982 u27 27),Z798⟩,⟨Z1123,(R u121 Z2516 121),(R Z4093 u51 51),Z1123⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1505,(R u121 Z3149 121),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z647 u69 69),(R u100 Z1750 100),Z3879,(R Z647 u69 69)⟩,⟨Z891,Z2256,Z4002,Z891⟩,⟨(R u71 Z1175 71),(R (R Z2641 u116 116) u123 123),(R (R Z4146 u43 43) u63 63),(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z430 65),Z1536,(R (R Z3258 u123 123) u128 128),(R u65 Z430 65)⟩,⟨Z702,(R u101 Z1890 101),Z3928,Z702⟩,⟨Z969,Z2365,(R Z4028 u90 90),Z969⟩,⟨Z1225,Z2786,Z1225,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1274 121),(R u120 Z2793 120),(R u65 Z21 65)⟩,⟨Z452,(R Z1547 u90 90),(R Z3263 u123 123),Z452⟩,⟨(R u71 Z739 71),(R u101 Z1898 101),Z3939,(R u71 Z739 71)⟩,⟨Z1002,(R Z2376 u106 106),(R Z4035 u27 27),Z1002⟩⟩,⟨⟨(R u65 Z71 65),(R Z1390 u123 123),Z2858,(R u65 Z71 65)⟩,⟨Z526,Z1591,Z3566,Z526⟩,⟨Z777,(R u101 (R u71 Z1988 71) 101),(R Z3963 u27 27),Z777⟩,⟨Z1076,(R (R Z2460 u44 44) u64 64),(R Z4064 u63 63),Z1076⟩⟩,⟨⟨Z184,Z1494,(R u121 Z2944 121),Z184⟩,⟨Z594,(R Z1655 u128 128),Z3762,Z594⟩,⟨Z803,(R u121 Z2109 121),Z3988,Z803⟩,⟨Z1128,(R u52 Z2553 52),Z4118,Z1128⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1512,(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R Z333 u69 69) 71)⟩,⟨Z685,(R u100 Z1799 100),Z3900,Z685⟩,⟨Z909,(R u101 Z2310 101),(R Z4012 u51 51),Z909⟩,⟨Z1210,(R u60 (R u52 Z2662 52) 60),(R Z4153 u51 51),Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1280 121),Z2797,(R u65 Z26 65)⟩,⟨(R u42 Z456 42),Z1556,Z3337,(R u42 Z456 42)⟩,⟨(R u71 Z746 71),(R u101 Z1932 101),(R Z3943 u27 27),(R u71 Z746 71)⟩,⟨(R Z1019 u116 116),Z2382,(R Z4043 u27 27),(R Z1019 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1425,(R (R u120 Z2909 120) u128 128),(R u71 (R u65 Z115 65) 71)⟩,⟨Z540,Z1597,Z3593,Z540⟩,⟨Z788,(R u100 Z2048 100),Z3973,Z788⟩,⟨Z1108,Z2465,Z4072,Z1108⟩⟩,⟨⟨Z285,Z1498,(R u121 Z3132 121),Z285⟩,⟨Z598,(R u37 (R u1 Z1666 1) 37),Z3866,Z598⟩,⟨(R u65 Z840 65),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3993,(R u65 Z840 65)⟩,⟨(R u71 Z1161 71),(R Z2590 u116 116),Z4129,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1516,(R Z3206 u128 128),(R u71 Z365 71)⟩,⟨Z694,(R u100 Z1849 100),(R Z3906 u27 27),Z694⟩,⟨Z947,Z2329,(R Z4018 u90 90),Z947⟩,⟨(R u120 Z1217 120),(R u101 Z2746 101),(R (R Z4161 u51 51) u63 63),(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1312 u25 25) u28 28) u58 58),(R u120 Z2833 120),(R (R u65 Z34 65) u69 69)⟩,⟨Z477,Z1582,Z3384,Z477⟩,⟨Z754,(R u101 Z1936 101),Z3950,Z754⟩,⟨Z1023,Z2415,(R (R Z4049 u27 27) u63 63),Z1023⟩⟩,⟨⟨Z155,(R (R Z1443 u90 90) u124 124),(R u121 Z2932 121),Z155⟩,⟨(R (R Z569 u28 28) u44 44),Z1605,Z3619,(R (R Z569 u28 28) u44 44)⟩,⟨Z795,Z2052,(R Z3979 u63 63),Z795⟩,⟨Z1114,(R Z2485 u128 128),(R Z4078 u63 63),Z1114⟩⟩,⟨⟨Z293,Z1502,(R u121 Z3142 121),Z293⟩,⟨Z631,(R u101 (R u65 Z1704 65) 101),Z3875,Z631⟩,⟨Z875,(R Z2221 u123 123),(R Z3999 u90 90),Z875⟩,⟨(R u71 Z1171 71),Z2632,(R Z4141 u43 43),(R u71 Z1171 71)⟩⟩,⟨⟨(R u65 Z415 65),Z1529,(R Z3210 u128 128),(R u65 Z415 65)⟩,⟨Z699,(R (R u100 Z1869 100) u116 116),Z3920,Z699⟩,⟨Z961,(R u42 Z2348 42),(R Z4024 u90 90),Z961⟩,⟨Z1222,(R u120 Z2781 120),Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1379,(R u120 Z2841 120),(R u65 Z63 65)⟩,⟨(R (R Z519 u27 27) u43 43),Z1586,Z3437,(R (R Z519 u27 27) u43 43)⟩,⟨Z770,(R u101 Z1941 101),(R Z3959 u63 63),Z770⟩,⟨Z1058,Z2430,(R Z4057 u43 43),Z1058⟩⟩,⟨⟨(R u100 Z180 100),(R Z1468 u25 25),(R u121 Z2940 121),(R u100 Z180 100)⟩,⟨Z578,(R (R Z1629 u28 28) u64 64),Z3710,Z578⟩,⟨Z799,(R u120 (R u100 Z2056 100) 120),Z3983,Z799⟩,⟨Z1124,(R u121 Z2525 121),(R Z4094 u51 51),Z1124⟩⟩,⟨⟨(R u71 Z319 71),Z1506,(R u121 Z3150 121),(R u71 Z319 71)⟩,⟨(R Z651 u69 69),(R u100 Z1751 100),Z3881,(R Z651 u69 69)⟩,⟨Z897,(R u100 Z2258 100),Z4004,Z897⟩,⟨Z1182,(R (R Z2642 u116 116) u123 123),Z4147,Z1182⟩⟩,⟨⟨Z436,Z1540,(R (R Z3259 u123 123) u128 128),Z436⟩,⟨Z704,(R u101 Z1891 101),(R Z3929 u51 51),Z704⟩,⟨Z970,Z2369,(R (R Z4029 u51 51) u90 90),Z970⟩,⟨(R u120 Z1226 120),Z2788,(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2364519 ok2364519)
