import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2304966 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326257) (lf 155653) (lf 155653)) (lf 35736342732825) (lf 140200551866527) (lf 123710025212113)) (node (node (lf 95118293082253) (lf 17046683655) (lf 95118293082253) (lf 95118293082253)) (lf 12282355879) (lf 44535120437257) (lf 16175145161)) (node (node (lf 99516071190661) (lf 105565599039546) (lf 99516071190661) (lf 99516071190661)) (lf 7449468967) (lf 101553901350691461298487312) (lf 1974385)) (node (node (lf 120407194837147) (lf 16913186902) (lf 120407194837147) (lf 120407194837147)) (lf 279255615845777434) (lf 14967087323) (lf 140203773386943))) (node (node (node (lf 2483101701) (lf 3342667) (lf 2483101701) (lf 2483101701)) (lf 123705863954585) (lf 4362469408) (lf 6778806307)) (node (node (lf 1433745) (lf 12080873500) (lf 1433745) (lf 1433745)) (lf 127554490237064) (lf 745549) (lf 59930565189677)) (node (node (lf 30238650327059) (lf 123158187999296) (lf 30238650327059) (lf 30238650327059)) (lf 62126769446959) (lf 5704933395) (lf 141303419363537)) (node (lf 18143888187405) (lf 103916399665309) (lf 123709890977949) (lf 1157564759124345056))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (lf 6644097059) (lf 811075) (lf 61029808365639)) (node (node (lf 14026940557) (lf 102266124582956) (lf 14026940557) (lf 14026940557)) (lf 129205167055019) (lf 7315628109) (lf 139104396091565)) (node (node (lf 7895918115861830975622) (lf 2064579) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132504104607917) (lf 51682885648454) (lf 679987)) (node (lf 8117414157133615939732) (lf 1564735) (lf 69825498701915) (lf 3326217))) (node (node (node (lf 9731907717) (lf 12885426183) (lf 9731907717) (lf 9731907717)) (lf 11611185285) (lf 8412670172896167502018) (lf 7047274597)) (node (node (lf 1220629) (lf 14228553812) (lf 1220629) (lf 1220629)) (lf 103915460010125) (lf 778319) (lf 110620845065368920025317422)) (node (node (lf 720660063086346376) (lf 16107044943) (lf 720660063086346376) (lf 720660063086346376)) (lf 34638307680279) (lf 123709622509721) (lf 17249050813)) (node (lf 12819112095) (lf 69823216672799) (lf 140202699612375) (lf 3244315)))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (lf 53330676293661) (lf 9371810785588751548590) (lf 141302345474257)) (node (node (lf 112710479093893) (lf 12080840728) (lf 112710479093893) (lf 112710479093893)) (lf 127005875364007) (lf 468414498119122952) (lf 8255283307)) (node (node (lf 117110136348821) (lf 117660227125306) (lf 117110136348821) (lf 117110136348821)) (lf 12819243183) (lf 123709085556881) (lf 62129856716849)) (node (node (lf 102815008776339) (lf 131956428636256) (lf 102815008776339) (lf 102815008776339)) (lf 549471593488007194) (lf 1810525) (lf 1153061708313116862))) (node (node (node (lf 4630683653) (lf 3293521) (lf 4630683653) (lf 4630683653)) (lf 123705863938201) (lf 141300197744817) (lf 59930162520133)) (node (node (lf 927837191354318982) (lf 13087506460) (lf 927837191354318982) (lf 927837191354318982)) (lf 32438747504683) (lf 1794253) (lf 59930162339885)) (node (node (lf 84023517438318590189256710) (lf 16913006656) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62126769446929) (lf 1744981) (lf 141303419314385)) (node (lf 414348759850500116) (lf 139100906021021) (lf 139103322218709) (lf 3187075))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (lf 11476967587) (lf 46734412161093) (lf 468430992672604198)) (node (node (lf 14027071633) (lf 123156845821996) (lf 14027071633) (lf 14027071633)) (lf 1053944578930204834) (lf 14832771277) (lf 9298240007368016167116)) (node (node (lf 18143619751945) (lf 117661166649416) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607889) (lf 122610110881943) (lf 2072757)) (node (lf 1302559) (lf 69823350956091) (lf 69825498701855) (lf 3244303))) (node (node (node (lf 10268844169) (lf 14227767303) (lf 10268844169) (lf 10268844169)) (lf 15369281669) (lf 56630687899719) (lf 7047274569)) (node (node (lf 15944596496389) (lf 15436513382) (lf 15944596496389) (lf 15944596496389)) (lf 8707709976289488486540) (lf 1827023) (lf 140203907735787)) (node (node (lf 972865490711134344) (lf 17046683727) (lf 972865490711134344) (lf 972865490711134344)) (lf 30239925518358) (lf 119311307448473) (lf 1153060608667254972)) (node (lf 14966579355) (lf 106115691405487) (lf 9371954918371161129118) (lf 3277089)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (lf 53330676293649) (lf 9371806279240076607646) (lf 9445746397716005191888)) (node (node (lf 918828891648401540) (lf 13087473688) (lf 918828891648401540) (lf 918828891648401540)) (lf 15637733541) (lf 128107668906183) (lf 4501501009324950700074)) (node (node (lf 7822230220957683957892) (lf 131953878499386) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452267) (lf 132505178546321) (lf 4169459615997977296944)) (node (node (lf 837756402579759250) (lf 16913301604) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466222637210) (lf 53332555767885) (lf 141304359002305))) (node (node (node (lf 10000343173) (lf 3277149) (lf 10000343173) (lf 10000343173)) (lf 106113677861009) (lf 1153027620231151792) (lf 59930162274341)) (node (node (lf 3288473609) (lf 117658213859356) (lf 3288473609) (lf 3288473609)) (lf 10994520702001000833058) (lf 1925339) (lf 139104396091627)) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783085) (lf 50583239802948) (lf 9445818464107209818288)) (node (lf 86322065875085) (lf 106115557073053) (lf 139103322218653) (lf 3260675))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (lf 55528357404707) (lf 55530236715013) (lf 130857454854342)) (node (node (lf 1543675923) (lf 12215287862) (lf 1543675923) (lf 1543675923)) (lf 26941055082509) (lf 15906480325) (lf 69826572574827)) (node (node (lf 17593863946248) (lf 131954818023496) (lf 17593863946248) (lf 17593863946248)) (lf 3959840803) (lf 122060287959190) (lf 138553767657652)) (node (lf 2080595991) (lf 69823350956079) (lf 105785658228184424664121374) (lf 3195157))) (node (node (node (lf 7379382255801213173892) (lf 15033171975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 30239724199971) (lf 127008023060679) (lf 7584161865)) (node (node (lf 10182728842672787832836) (lf 102266795671606) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3288719403) (lf 62128917192781) (lf 140203907735727)) (node (node (lf 32437539397651) (lf 126458065109076) (lf 32437539397651) (lf 32437539397651)) (lf 104465886920854) (lf 977398781112287384) (lf 69827243532351)) (node (lf 8191210140627843104918) (lf 106115691372703) (lf 53332689952801) (lf 3211559)))) (node (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (lf 88521357631641) (lf 4362584112) (lf 9445746397715736690848)) (node (node (lf 253959) (lf 125354526933016) (lf 253959) (lf 253959)) (lf 15637815461) (lf 8560226109437932765320) (lf 130857723322538)) (node (node (lf 47830433718291) (lf 109964048269376) (lf 47830433718291) (lf 47830433718291)) (lf 8781505959783715651750) (lf 8855378520966094717072) (lf 141303419363565)) (node (node (lf 1286173) (lf 16913399920) (lf 1286173) (lf 1286173)) (lf 106115557187757) (lf 12839366271999406604316) (lf 141304224686305))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (lf 1335331) (lf 1153027620096835744) (lf 486444291670442020)) (node (node (lf 5436219409) (lf 16912711708) (lf 5436219409) (lf 5436219409)) (lf 102815948431523) (lf 6241787981) (lf 139104396091621)) (node (node (lf 100615985488019) (lf 15436636262) (lf 100615985488019) (lf 100615985488019)) (lf 12953460909) (lf 990910679573102740) (lf 1007699)) (node (lf 103914386137229) (lf 139100905971885) (lf 8265136760400524181660) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 1474567) (lf 40133852274697) (lf 40133852274697)) (lf 12148056227) (lf 97926681079912863791333380) (lf 1071984270166769830)) (node (node (lf 10134659219) (lf 1597620) (lf 10134659219) (lf 10134659219)) (lf 3984712917445207425036) (lf 15906480269) (lf 69826572574767)) (node (node (lf 88520954929289) (lf 14228774996) (lf 88520954929289) (lf 88520954929289)) (lf 12685058213) (lf 123709622509781) (lf 8255266875)) (node (lf 6375858207) (lf 69823216705591) (lf 123710025195679) (lf 3227927))) (node (node (node (lf 42334217805837) (lf 16107044871) (lf 42334217805837) (lf 42334217805837)) (lf 10847144907794593103878) (lf 1646665) (lf 16175145191)) (node (node (lf 99516339626131) (lf 13893025846) (lf 99516339626131) (lf 99516339626131)) (lf 3154468903) (lf 62127843385361) (lf 9372026984762366017742)) (node (node (lf 10404369013426501156891) (lf 123159664394326) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 104465886920854) (lf 8255168603) (lf 69827176415294)) (node (lf 53328528793629) (lf 105015911309487) (lf 53332622934048) (lf 3309867))))) (node (node (node (node (node (lf 286725) (lf 3309875) (lf 286725) (lf 286725)) (lf 53328528777241) (lf 140200551833775) (lf 123710025212065)) (node (node (lf 112710479126669) (lf 17046757502) (lf 112710479126669) (lf 112710479126669)) (lf 15503581351) (lf 57729796874249) (lf 1080992019110461640)) (node (node (lf 117108257235077) (lf 12482797626) (lf 117108257235077) (lf 117108257235077)) (lf 7449600047) (lf 132505178579145) (lf 62129856946257)) (node (node (lf 102814874558611) (lf 139652339056726) (lf 102814874558611) (lf 102814874558611)) (lf 549473243359494186) (lf 14832853147) (lf 140754603065566))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (lf 123708011454623) (lf 106115691421873) (lf 7181492323)) (node (node (lf 1302663) (lf 100066027552796) (lf 1302663) (lf 1302663)) (lf 127555161342088) (lf 876635) (lf 62129722662989)) (node (node (lf 47832446984211) (lf 125357211287616) (lf 47832446984211) (lf 47832446984211)) (lf 35737416605713) (lf 6107619411) (lf 132507191877809)) (node (lf 51129505521685) (lf 139100906021045) (lf 139103053766869) (lf 1157564758318907584))) (node (node (node (lf 7231862348606289805445) (lf 3211631) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6644129827) (lf 1614019) (lf 61029808136231)) (node (node (lf 10805715081) (lf 105564659515436) (lf 10805715081) (lf 10805715081)) (lf 129205167022243) (lf 6241755149) (lf 132507057627309)) (node (node (lf 7896026205551422750854) (lf 17046683715) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953460881) (lf 51682885648406) (lf 67076786634802)) (node (lf 8117414157133615939724) (lf 35738356244535) (lf 53332690034719) (lf 3195149))) (node (node (node (lf 10268778629) (lf 12886007872) (lf 10268778629) (lf 10268778629)) (lf 15369347237) (lf 7822338331541218279556) (lf 57731273498697)) (node (node (lf 15944596496403) (lf 14362771542) (lf 15944596496403) (lf 15944596496403)) (lf 6936768500368374268044) (lf 909391) (lf 110621361578709332567638062)) (node (node (lf 7969714099905612644488) (lf 16107823216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307581975) (lf 119311441666201) (lf 16980484317)) (node (lf 14966595743) (lf 96111964126363120197550110) (lf 122610245099679) (lf 3277083)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (lf 35736342700049) (lf 9371810785588751548574) (lf 123709890896033)) (node (node (lf 112711552835717) (lf 100065759117336) (lf 112711552835717) (lf 112711552835717)) (lf 8486322024707295297670) (lf 468418346611163144) (lf 7449960547)) (node (node (lf 7822122132367603810436) (lf 123157785346106) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040468655) (lf 132505178579089) (lf 62129722499121)) (node (node (lf 120407194820755) (lf 16913268832) (lf 120407194820755) (lf 120407194820755)) (lf 4501284809600976371738) (lf 53332555817045) (lf 140203706269886))) (node (node (node (lf 4630814725) (lf 3342673) (lf 4630814725) (lf 4630814725)) (lf 106113677893777) (lf 106115557105825) (lf 59930162520101)) (node (node (lf 1187857) (lf 109961632350236) (lf 1187857) (lf 1187857)) (lf 58827026571307) (lf 1925325) (lf 13429734148749316948012)) (node (node (lf 84023517546408279781031942) (lf 13423370312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11215908654132681342992) (lf 51132995624981) (lf 9445818464107210014928)) (node (lf 414348759850500108) (lf 106115557138605) (lf 123709890928797) (lf 3195139))) (node (node (node (lf 581639) (lf 3342703) (lf 581639) (lf 581639)) (lf 11476983971) (lf 55530505183301) (lf 495453140528185382)) (node (node (lf 14027202705) (lf 131952938975276) (lf 14027202705) (lf 14027202705)) (lf 1053944579064422562) (lf 15906513101) (lf 9298226494919463764140)) (node (node (lf 144128933447761928) (lf 123158724870216) (lf 144128933447761928) (lf 144128933447761928)) (lf 3959873587) (lf 122609976533143) (lf 1876181)) (node (lf 2214846487) (lf 35738356211759) (lf 69825364451415) (lf 3260687))) (node (node (node (lf 110511187435657) (lf 14228185172) (lf 110511187435657) (lf 110511187435657)) (lf 99517413499013) (lf 98530627489893313900199942) (lf 7584161893)) (node (node (lf 46731190542357) (lf 16107602032) (lf 46731190542357) (lf 46731190542357)) (lf 8707709974640019669132) (lf 1958095) (lf 132507192090799)) (node (node (lf 972865490711117960) (lf 117661971955796) (lf 972865490711117960) (lf 972865490711117960)) (lf 34088551759894) (lf 123709622395033) (lf 2089087)) (node (lf 12819095703) (lf 106115691405471) (lf 9371950412022486253726) (lf 3178789)))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (lf 87045020344130017658339344) (lf 1581121) (lf 8302034753247350751392)) (node (node (lf 918828892453707908) (lf 109961363914776) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879637129) (lf 128107668971721) (lf 16040960235)) (node (node (lf 7822230220957885309060) (lf 16912957498) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819226791) (lf 132506252353681) (lf 508967238012370992)) (node (node (lf 981871590655615122) (lf 139653278580836) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844155546) (lf 53332555767837) (lf 141304358904033))) (node (node (node (lf 11074084997) (lf 3211615) (lf 11074084997) (lf 11074084997)) (lf 123705863905425) (lf 1153027620231151776) (lf 486445941139456068)) (node (node (lf 5435957257) (lf 125354795368476) (lf 5435957257) (lf 5435957257)) (lf 10994736874783114616866) (lf 1053962173398220994) (lf 132507057873069)) (node (node (lf 100615985504407) (lf 14362894422) (lf 100615985504407) (lf 100615985504407)) (lf 12953460911) (lf 50583239802900) (lf 9445818464106941382832)) (node (lf 121506572230797) (lf 139101174472877) (lf 139103053717709) (lf 3285391))) (node (node (node (lf 1630343) (lf 10201653272) (lf 1630343) (lf 1630343)) (lf 55528357404677) (lf 55531042086981) (lf 130857454854310)) (node (node (lf 1812111379) (lf 12483723322) (lf 1812111379) (lf 1812111379)) (lf 59926672416805) (lf 13758931085) (lf 62129856929839)) (node (node (lf 17593863929864) (lf 16913072200) (lf 17593863929864) (lf 17593863929864)) (lf 3959840787) (lf 118761685827734) (lf 8523833451)) (node (lf 6375596059) (lf 69823350956063) (lf 105785658223678075989245982) (lf 3227925))) (node (node (node (lf 1155085) (lf 15033491552) (lf 1155085) (lf 1155085)) (lf 56628540137507) (lf 7896134315035445444742) (lf 13282160193960349040712)) (node (node (lf 86321931657363) (lf 12214362166) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 53331750395921) (lf 140203773485287)) (node (node (lf 50031738724379) (lf 131955623329876) (lf 50031738724379) (lf 50031738724379)) (lf 12752183462) (lf 1794139) (lf 69826438225983)) (node (lf 1318945) (lf 140200686117047) (lf 53332555735073) (lf 3227943)))) (node (node (node (node (lf 873787397950718084) (lf 3244363) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677910173) (lf 4362584096) (lf 9445746396616225063072)) (node (node (lf 385055) (lf 131951596797976) (lf 385055) (lf 385055)) (lf 96768164659336) (lf 8560262138234951729288) (lf 1941613)) (node (node (lf 30238650343447) (lf 13893107776) (lf 30238650343447) (lf 30238650343447)) (lf 1450033) (lf 8855446076609906966672) (lf 132507192107217)) (node (node (lf 18143888236565) (lf 139654083887216) (lf 18143888236565) (lf 18143888236565)) (lf 106115557187741) (lf 12839352759550854397980) (lf 141304224686273))) (node (node (node (lf 13221601413) (lf 3342687) (lf 13221601413) (lf 13221601413)) (lf 2617548835) (lf 565315) (lf 486445941139210276)) (node (node (lf 9731940489) (lf 139648446742556) (lf 9731940489) (lf 9731940489)) (lf 129204227498147) (lf 7315529805) (lf 132507057823949)) (node (node (lf 118209782145171) (lf 16107044931) (lf 118209782145171) (lf 118209782145171)) (lf 11879686289) (lf 1761367) (lf 1007667)) (node (lf 121506572181645) (lf 139100905971869) (lf 9298154428528259072156) (lf 3178761))) (node (node (node (lf 9739988966106397196292) (lf 1474695) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15369281699) (lf 112713432342661) (lf 130857387475110)) (node (node (lf 10403094675) (lf 13423247432) (lf 10403094675) (lf 10403094675)) (lf 486413501586505740) (lf 8707854109071898083468) (lf 69826438324327)) (node (node (lf 119307817394327) (lf 14362001487) (lf 119307817394327) (lf 119307817394327)) (lf 12148056213) (lf 119311441764553) (lf 8255135803)) (node (lf 3468267126628559306774) (lf 69823216705583) (lf 140202833862871) (lf 3277079))) (node (node (node (lf 9887797121270329483268) (lf 16107233392) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745419427) (lf 44535120453701) (lf 15638257865)) (node (node (lf 86321931657349) (lf 125356540198966) (lf 86321931657349) (lf 86321931657349)) (lf 4228243499) (lf 62128917192721) (lf 8855513644349823500462)) (node (node (lf 10404369013426501148690) (lf 125358687682646) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 104465886920854) (lf 6376087579) (lf 69826371108926)) (node (lf 35736342749209) (lf 105015911309471) (lf 53332622835744) (lf 3178801))))) (node (node (node (node (node (lf 286739) (lf 3277119) (lf 286739) (lf 286739)) (lf 35736342732817) (lf 140200551833759) (lf 123710025179345)) (node (node (lf 112711552868493) (lf 85772107743256) (lf 112711552868493) (lf 112711552868493)) (lf 15503646887) (lf 468418346611163204) (lf 1925227)) (node (node (lf 117110136316053) (lf 109963645616186) (lf 117110136316053) (lf 117110136316053)) (lf 11879702699) (lf 114912724066449) (lf 62129856946225)) (node (node (lf 120407060603027) (lf 125359358771296) (lf 120407060603027) (lf 120407060603027)) (lf 549473243359494170) (lf 14967070875) (lf 140754603065534))) (node (node (node (lf 4630618117) (lf 3211601) (lf 4630618117) (lf 4630618117)) (lf 88521223381137) (lf 106115691421857) (lf 6913024035)) (node (node (lf 1433759) (lf 102265050841116) (lf 1433759) (lf 1433759)) (lf 127555161325704) (lf 12175328519692063703106) (lf 62129722662957)) (node (node (lf 47832447049751) (lf 126456722931776) (lf 47832447049751) (lf 47832447049751)) (lf 62126769446957) (lf 5839151123) (lf 132507057856721)) (node (lf 144131132739452940) (lf 103916399599773) (lf 139103053766813) (lf 1157563658807279808))) (node (node (node (lf 73735) (lf 3244399) (lf 73735) (lf 73735)) (lf 3615787041520735256611) (lf 1630403) (lf 495453140528414790)) (node (node (lf 14026940553) (lf 13087637548) (lf 14026940553) (lf 14026940553)) (lf 837765199746654370) (lf 3984911095072614285324) (lf 139104127590605)) (node (node (lf 1253401) (lf 17047249022) (lf 1253401) (lf 1253401)) (lf 16174817457) (lf 47834259308566) (lf 2072805)) (node (lf 8117414155484147122316) (lf 35738356244527) (lf 69825498701911) (lf 3162383))) (node (node (node (lf 110511187370117) (lf 13422362631) (lf 110511187370117) (lf 110511187370117)) (lf 12148056197) (lf 8412670172895966150788) (lf 7584161895)) (node (node (lf 46730922074131) (lf 15033860192) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488486564) (lf 1712335) (lf 110621361574202983892762670)) (node (node (lf 972865490711134356) (lf 2064463) (lf 972865490711134356) (lf 972865490711134356)) (lf 34088551858214) (lf 123709622493385) (lf 16980484285)) (node (lf 10671579287) (lf 96114251522628260181950494) (lf 140202699579551) (lf 3178785)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (lf 53328528744465) (lf 9371810785588751483038) (lf 141302345441489)) (node (node (lf 112711552966797) (lf 102264782405656) (lf 112711552966797) (lf 112711552966797)) (lf 11879637157) (lf 468418346611146760) (lf 8255299691)) (node (node (lf 7822230220957885309074) (lf 125356808634426) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11745452199) (lf 132506252353737) (lf 508967238281003088)) (node (node (lf 120409073901723) (lf 126459138850916) (lf 120409073901723) (lf 120409073901723)) (lf 105015911211163) (lf 53332555816989) (lf 141304359002353))) (node (node (node (lf 2508919334607006007301) (lf 3178845) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 123705863938193) (lf 141300197728433) (lf 55531981545509)) (node (node (lf 2214731789) (lf 13892812828) (lf 2214731789) (lf 2214731789)) (lf 32438613270563) (lf 1794243) (lf 13429720636300764741676)) (node (node (lf 87421443301523) (lf 14227767363) (lf 87421443301523) (lf 87421443301523)) (lf 11216124826914795126800) (lf 46734814781461) (lf 9445818464107210014896)) (node (lf 414347110381682700) (lf 106115557138589) (lf 139103322218701) (lf 3227907))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (lf 93469629776035) (lf 55531042054213) (lf 131407277777063)) (node (node (lf 7674638256168252833928) (lf 16912842796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1417261) (lf 14027432077) (lf 1957999)) (node (node (lf 17593863946260) (lf 125357748158536) (lf 17593863946260) (lf 17593863946260)) (lf 3691405347) (lf 122060287959238) (lf 1876149)) (node (lf 4228128799) (lf 35738356211743) (lf 69825364418591) (lf 3293455))) (node (node (node (lf 13490069641) (lf 14362001415) (lf 13490069641) (lf 13490069641)) (lf 8412526040113556504708) (lf 98531217785703672605851654) (lf 62129454227529)) (node (node (lf 46730922074117) (lf 2064564) (lf 46730922074117) (lf 46730922074117)) (lf 8707709976289488437388) (lf 1712209) (lf 140203907735783)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 279253416822489110) (lf 1008925627905638600) (lf 69827243663455)) (node (lf 14966579351) (lf 140200686117051) (lf 1843297) (lf 3309861)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (lf 87046200935750735069642768) (lf 35738356162593) (lf 9445746397716005191840)) (node (node (lf 253969) (lf 116558433779736) (lf 253969) (lf 253969)) (lf 15637815463) (lf 8560262142083443769540) (lf 15906726059)) (node (node (lf 1237015) (lf 139650460008506) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 8855446076609906966728) (lf 508966138500743216)) (node (node (lf 981886983952629915) (lf 131956831289446) (lf 981886983952629915) (lf 981886983952629915)) (lf 103366643761306) (lf 53332555702301) (lf 141304358904001))) (node (node (node (lf 13221568645) (lf 3244383) (lf 13221568645) (lf 13221568645)) (lf 123708011454617) (lf 9445602264933595480224) (lf 486445941139456036)) (node (node (lf 3288604689) (lf 126454307012636) (lf 3288604689) (lf 3288604689)) (lf 102816082665643) (lf 1679437) (lf 139104127639781)) (node (node (lf 118208171548823) (lf 15033983072) (lf 118208171548823) (lf 118208171548823)) (lf 16174686383) (lf 46734747664404) (lf 9445818463007429755056)) (node (lf 121508719730843) (lf 139101174472861) (lf 139103053652125) (lf 3293443))) (node (node (node (lf 1122313) (lf 10470088732) (lf 1122313) (lf 1122313)) (lf 1315075282931302404) (lf 55531042021381) (lf 1071984270166769830)) (node (node (lf 1812127763) (lf 12886376512) (lf 1812127763) (lf 1812127763)) (lf 59926672416781) (lf 15906611405) (lf 69826572574823)) (node (node (lf 84122774184073) (lf 139651399532616) (lf 84122774184073) (lf 84122774184073)) (lf 11289668611578869858322) (lf 999917878962077846) (lf 8523833435)) (node (lf 4228112407) (lf 34638576148527) (lf 123710025195735) (lf 3277077))) (node (node (node (lf 24740957921293) (lf 15301927012) (lf 24740957921293) (lf 24740957921293)) (lf 56628540203047) (lf 8486430125394151096454) (lf 15638257893)) (node (node (lf 99516071190675) (lf 13087719478) (lf 99516071190675) (lf 99516071190675)) (lf 4228259887) (lf 62128917192777) (lf 140203773485231)) (node (node (lf 10404224882845128286226) (lf 16913170516) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12752183446) (lf 6376104027) (lf 69827176546398)) (node (lf 18144022470681) (lf 140200686117039) (lf 53332622934096) (lf 3309863)))) (node (node (node (node (lf 1089541) (lf 3260747) (lf 1089541) (lf 1089541)) (lf 123705863954589) (lf 35738289045536) (lf 6913040483)) (node (node (lf 9961593105864873607174) (lf 16912678936) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127555161342116) (lf 8560262142083443769480) (lf 62129722712165)) (node (node (lf 47830836387863) (lf 116561118134336) (lf 47830836387863) (lf 47830836387863)) (lf 35737416622125) (lf 5839167571) (lf 132507192107185)) (node (node (lf 51129505521691) (lf 17047715966) (lf 51129505521691) (lf 51129505521691)) (lf 139101174472891) (lf 123709890978005) (lf 141304224555201))) (node (node (node (lf 11074183301) (lf 3228009) (lf 11074183301) (lf 11074183301)) (lf 2885984291) (lf 581699) (lf 1062977070777794724)) (node (node (lf 10805715085) (lf 12081004588) (lf 10805715085) (lf 10805715085)) (lf 129205167038635) (lf 6241755205) (lf 132507057823917)) (node (node (lf 118209782210711) (lf 16107724912) (lf 118209782210711) (lf 118209782210711)) (lf 16174686381) (lf 47834326425623) (lf 811091)) (node (lf 121508719730837) (lf 139100905906333) (lf 1826911) (lf 3211529))) (node (node (node (lf 9740205138888510980100) (lf 12214255623) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 99517413499043) (lf 117111478853765) (lf 1908841)) (node (node (lf 10403111059) (lf 1474639) (lf 10403111059) (lf 10403111059)) (lf 486415151055273996) (lf 663631) (lf 61030076833839)) (node (node (lf 119307280507017) (lf 15033172047) (lf 119307280507017) (lf 119307280507017)) (lf 103366241058964) (lf 119311441764505) (lf 17249050861)) (node (lf 10805829787) (lf 69823216705567) (lf 123710025162911) (lf 3326231))) (node (node (node (lf 86321394720901) (lf 2064391) (lf 86321394720901) (lf 86321394720901)) (lf 12282290339) (lf 57729259987013) (lf 16175145189)) (node (node (lf 99516339658901) (lf 131953610063926) (lf 99516339658901) (lf 99516339658901)) (lf 7449468971) (lf 101553310987325458780586000) (lf 9372026984762365821102)) (node (node (lf 87421711769747) (lf 126458199326806) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 6107586587) (lf 572024230268092478)) (node (lf 53328528793625) (lf 140200551866551) (lf 53332488618016) (lf 3260721))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53328528777233) (lf 7084410014100092207262) (lf 123709890961617)) (node (node (lf 95118293049477) (lf 94568200896536) (lf 95118293049477) (lf 95118293049477)) (lf 127005875298467) (lf 360328107062231048) (lf 7449976939)) (node (node (lf 99516339626117) (lf 116560715481146) (lf 99516339626117) (lf 99516339626117)) (lf 11879702695) (lf 132506252353741) (lf 62129856913457)) (node (node (lf 120409073885339) (lf 126458870415456) (lf 120409073885339) (lf 120409073885339)) (lf 549473243359428634) (lf 122060556427418) (lf 140754602934462))) (node (node (node (lf 2483200005) (lf 3244369) (lf 2483200005) (lf 2483200005)) (lf 106113677893785) (lf 141300197744829) (lf 1876069)) (node (node (lf 1695903) (lf 105563585773596) (lf 1695903) (lf 1695903)) (lf 1400875) (lf 1679555) (lf 62129722466349)) (node (node (lf 84022336846697872777953286) (lf 131954281152576) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 62125695672337) (lf 6107586579) (lf 132507057660081)) (node (lf 3394345040695296950284) (lf 139100906021037) (lf 123709890928845) (lf 3162371))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (lf 11208532131) (lf 1613893) (lf 495453140528414758)) (node (node (lf 11879587985) (lf 116559775957036) (lf 11879587985) (lf 11879587985)) (lf 1053937981860438178) (lf 14027432133) (lf 139104127393965)) (node (node (lf 18143619768341) (lf 116561655005256) (lf 18143619768341) (lf 18143619768341)) (lf 16174686353) (lf 51682885550102) (lf 2072789)) (node (lf 8117414157133615890572) (lf 35738356244511) (lf 53332690001951) (lf 3211535))) (node (node (node (lf 13490004101) (lf 13422878792) (lf 13490004101) (lf 13490004101)) (lf 15369412773) (lf 1630279) (lf 62129454243913)) (node (node (lf 46731190509587) (lf 15302295652) (lf 46731190509587) (lf 46731190509587)) (lf 8707655931444491223180) (lf 1695943) (lf 132507192090855)) (node (node (lf 972861642219094152) (lf 2064591) (lf 972861642219094152) (lf 972861642219094152)) (lf 34088551858198) (lf 123709622493337) (lf 139104127525053)) (node (lf 12819095707) (lf 106115691405495) (lf 8265145767599913156766) (lf 3211553)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (lf 53330676293657) (lf 9371810785588483047582) (lf 123709622460577)) (node (node (lf 918820095555379332) (lf 105563317338136) (lf 918820095555379332) (lf 918820095555379332)) (lf 11208532105) (lf 114912455614601) (lf 7449960491)) (node (node (lf 7822230218758660702340) (lf 126456320278586) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819226795) (lf 123709085524113) (lf 508967238281003056)) (node (node (lf 120409073868947) (lf 131956697071716) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637226) (lf 51133398294557) (lf 141304359002337))) (node (node (node (lf 9463472261) (lf 3195229) (lf 9463472261) (lf 9463472261)) (lf 123708011454621) (lf 869299194305052832) (lf 57731139018789)) (node (node (lf 2214731785) (lf 116558702215196) (lf 2214731785) (lf 2214731785)) (lf 58827831877675) (lf 1925315) (lf 132507057873125)) (node (node (lf 100615582834835) (lf 14228676692) (lf 100615582834835) (lf 100615582834835)) (lf 11879702701) (lf 51132995510293) (lf 8892402629997261095088)) (node (lf 414348759850450956) (lf 139101174472885) (lf 123709890863261) (lf 3252619))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (lf 1351717) (lf 46734143692805) (lf 131407143297191)) (node (node (lf 1204243) (lf 139649520484396) (lf 1204243) (lf 1204243)) (lf 59926403964965) (lf 14832738501) (lf 62129856929895)) (node (node (lf 13745371906056) (lf 126457259802696) (lf 13745371906056) (lf 13745371906056)) (lf 3691405331) (lf 999917878962077846) (lf 1745077)) (node (lf 6375612447) (lf 69823350956087) (lf 105784551419033653416149022) (lf 3326223))) (node (node (node (lf 13490135177) (lf 14362402902) (lf 13490135177) (lf 13490135177)) (lf 1368103) (lf 98531217821735768159698950) (lf 7047258185)) (node (node (lf 46731190509573) (lf 17047126142) (lf 46731190509573) (lf 46731190509573)) (lf 1433647) (lf 53331750395977) (lf 132507192058031)) (node (node (lf 32437673631771) (lf 125358553464916) (lf 32437673631771) (lf 32437673631771)) (lf 105015642742935) (lf 1008925627905638552) (lf 69827243663423)) (node (lf 14966841503) (lf 106115691372719) (lf 53332690051105) (lf 3326245)))) (node (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (lf 87046201075363972919787536) (lf 35738289045536) (lf 9445746397716005126304)) (node (node (lf 385041) (lf 117657945423896) (lf 385041) (lf 385041)) (lf 11879620745) (lf 7969930299079227113608) (lf 16040943787)) (node (node (lf 30238247673875) (lf 13087801408) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 8265082710607389065360) (lf 132507192107241)) (node (node (lf 981886983952621714) (lf 16913317990) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557187765) (lf 51132995575837) (lf 141304358772929))) (node (node (node (lf 10000375941) (lf 3277151) (lf 10000375941) (lf 10000375941)) (lf 123708011454609) (lf 1153027620231053472) (lf 468429893160960036)) (node (node (lf 5436088337) (lf 131951865233436) (lf 5436088337) (lf 5436088337)) (lf 129204361732267) (lf 5436448837) (lf 139104127639725)) (node (node (lf 118209782161559) (lf 15302418532) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607919) (lf 50583239688212) (lf 1007715)) (node (lf 121506840682637) (lf 103915996946589) (lf 9298167940976811344076) (lf 3326211))) (node (node (node (lf 40133852209157) (lf 11543830572) (lf 40133852209157) (lf 40133852209157)) (lf 11611185315) (lf 97926090784102505085681668) (lf 127558852591782)) (node (node (lf 3025491222364862709779) (lf 1474627) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 216197523944275980) (lf 14832738445) (lf 62129856897071)) (node (node (lf 119307280507029) (lf 14227767375) (lf 119307280507029) (lf 119307280507029)) (lf 103915996881045) (lf 122060220711062) (lf 8523833403)) (node (lf 6375596055) (lf 34638576148511) (lf 140202833862875) (lf 3211543))) (node (node (node (lf 24740957888517) (lf 15436144742) (lf 24740957888517) (lf 24740957888517)) (lf 10846928735012479320070) (lf 8486466157489704943750) (lf 132506789404873)) (node (node (lf 117108257235091) (lf 12214460470) (lf 117108257235091) (lf 117108257235091)) (lf 7449485359) (lf 53331750363153) (lf 140203773452463)) (node (node (lf 10404368998033204142098) (lf 139652204838996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12282282134) (lf 6241869851) (lf 69827176546366)) (node (lf 35736342749213) (lf 140200686117023) (lf 436900847076114464) (lf 3195179)))) (node (node (node (node (lf 1409359877) (lf 3293515) (lf 1409359877) (lf 1409359877)) (lf 106113677910169) (lf 35738289045536) (lf 7181475939)) (node (node (lf 1302673) (lf 94568469331996) (lf 1302673) (lf 1302673)) (lf 1044931881714614408) (lf 8560262142083443753096) (lf 62129722712109)) (node (node (lf 47832447000599) (lf 117660629778496) (lf 47832447000599) (lf 47832447000599)) (lf 62125695688749) (lf 6107603027) (lf 141303419363561)) (node (lf 51129237069845) (lf 103916399665325) (lf 139103322218715) (lf 141303419248833))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (lf 2886000675) (lf 680003) (lf 1892455)) (node (node (lf 11879456909) (lf 100067101294636) (lf 11879456909) (lf 11879456909)) (lf 102816082649251) (lf 5167947789) (lf 139104396091597)) (node (node (lf 6715326495144419672198) (lf 2064451) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751766673) (lf 52232641372183) (lf 811059)) (node (lf 6936696433977169445004) (lf 9298010295745849426076) (lf 53332690034775) (lf 3227913))) (node (node (node (lf 84122371432581) (lf 12214919222) (lf 84122371432581) (lf 84122371432581)) (lf 12148121765) (lf 125907571875973) (lf 62129454243941)) (node (node (lf 84672462880915) (lf 1695924) (lf 84672462880915) (lf 84672462880915)) (lf 130303739125901) (lf 647239) (lf 69826438291503)) (node (node (lf 119307280490633) (lf 15302516836) (lf 119307280490633) (lf 119307280490633)) (lf 1499191) (lf 123709622509769) (lf 17249050845)) (node (lf 10805829783) (lf 69823216672815) (lf 140202833862815) (lf 3195163))) (node (node (node (lf 95117487743109) (lf 2064519) (lf 95117487743109) (lf 95117487743109)) (lf 15503515811) (lf 57729796874311) (lf 15638241481)) (node (node (lf 117108525703317) (lf 16912924726) (lf 117108525703317) (lf 117108525703317)) (lf 4228243495) (lf 101553901283135817486237712) (lf 9372022478413690945710)) (node (node (lf 102815008792731) (lf 131955757547606) (lf 102815008792731) (lf 102815008792731)) (lf 34638576115755) (lf 4501428942933745877018) (lf 141304358887615)) (node (lf 53330676293663) (lf 140200551866543) (lf 123710025212121) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p2304966 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c0b44b8780d22ccc0b584d7006e024a5c2c5bd0a992e0e09e83749703135426b82e896ff1bc43984b7d826e153a5bdc04f00a20dc25bcc3a516c52dde26484d50e6129861d28a6096eb01a40b04b7383260e425b8c67d0e692dbe33e88b696db14b42984b6b8b7a17d25b4c6cd0e192d9e5b3809c88f717d423d8540842702741098b678f8a213c3f242638d7a098a5b2c0a1013e10425b1c2bd071d2d862238ac48aab11c42aa4b5f822a0592402c80501391f2e42387ca96bb093c14f4b5b88ce12625a5c081037d2cee59d8b4a88cb110c2324b59878210d25abc6770dda1cca2ddc1990b752d5603680cc96a711c42a64b5183d6037a296c73d0a5a18da5a7c1310aa1098e131863c969b04bc0b04b4b8e661cd426a869309652d2601e8110968f16042a64b45822a150a5a1c4cf099212524edc6cd13b52d0608a8378967f01bc0b54b3d87e20fbc0544b3b8886111424a4a098686282259cc403080a02a259bc13702d12cd62348b2c966701a40664b3189d613943994b2f8e7214c2596c51d0a892cae27a871496530dcc14080a902660dd2593c28506f12c961428376964716f42a84b218d2e0b1a58fc25704fe0ae41264b1d85061bbc3294b1b868e2c6603682a2962f0dbc1514b158a4616fc2a04b13810208940e347a7909e1e9c003480d909a2032588c2f306c92c3e08f814e961b0a14585c06f05452c2608a8544960f045c0a747bf909a1efa582c6ed0ca12c0e19c843096031d2447748219042129257fc8ef15fb1d244ce4afb8d2e1cba57bcaf705020dda57cc28106e52bde05481e106e92bd633e899295e70eb41ae4af180de126a577c6230c4a26e2576c4710ca12bae39c853295d3046c08b89bc95cf11345614ae589ea1232571c5bd0aad2b8608f836695bf11a432449e984fa27a2198c33f066202a23fdc32b0ff6027256ec2030bf92b6e19284208f8f1f1c04e4ad98c3a191256bc13101bd2b563638aac95a70a141b94ad184121082567c51d0a652b361e08374959713d42fe4ac982760dda40dc81b09492b1e100841a958b14742984ac38c3a18ca560c1370aa52afe226866d0c752af6107814c9407280c31b4abb889a281a55cc593156f113429b4ab587820dca559c08d038d2ac609b8374955f0d1439a415982b20a6a40ec27d06e51ece25287b310392ab604682ec85970c3412582ca95571cdc31a4aa9874e0af417549d78442275a553c13706ed2a96023804906d12a8e1f38390954308c41a1843687cb02741f288058f96211c4024a9f83c62a7606380a8953704d42a84a998d621caa54bc6e70ca12a5609980a8952707cc20d4a91866a02a2547c06508ba126a546c6810e692a2e01b803b02c6152c24b4a8986920cdc0544817818e0c2c05447a98f52205c2524a878daa17143bd4a858c3a18d2541c36706ca048c13a827313792a0642887aa94ff0ca453ec4fb0e2929ee23b867b08e529e605880af083d29de343868b0c6529d60f485850bd129ce28e854294e31224059848494df18743234a6d8eae0e0a535c73b0ef129a60408a6094cf0c5418582a294930ce45244a6587b20d9a531c6db0ee9298652880a914bf05fc1fd839094a30ad45284a5d86260a8a52dc6d50e192966238855694af060c06f4a5590321292529c34b07860e12528c3f9071d293e1ff8401015129363c78a4b8bb61e1a524c2570535291e1fd837494270fa45094a458b8a1de2521c1dd14630e441ca81e1146129061fe8374947f0a041fc8370947b16c41148a3b8a1a15ac30d4a3987ea0fdc0544a378546091c1524a3585720b92519c335054528c618780a8945f096c1504a2d867a1b0439a4a2b84be0cf41524a29850a0a82513c6ed0f09289623885529447164c0d74a218672097c1524a1f887207842184a1d84fa0dda50dc61d0cc218da50cc3f30f09285e00d8a158886111424d4a1387d602a2506c2811419284613e8370941f0c240f080a8941b0fbc1b84a0b86660a041514a09866602a2263c49d0936131c2324a078a3a14d2502c4710cad1f7e42887de94071cf429a48cb8672097c14d48c391860ce419e89269187230c1a288ca940315a407b816693ff164c29b47f790a21fda497c92f003527f6286849c93f721ac4ac80a893f30d1439649f78e9227d63a7897493e719fc13382a093e30d1439949ef87b21de24f6c6d70d9e27ae04e84a50f8e214440c49e986e60ddc0f5814093cf04bc1ba49e58b26278e10485f893c319d432949df83ca037409f49dd840210824edc5bd0ee92766142865693af08cc05449d59386254a4e9c345043e10da4e8c09d00ba1f1442787ba939f020417647cf902a1ee604e87b90f9d2736125828a9397111c29a49c985da0ba412482ca938f083c20d49c58a26185a4e1c74911b52706104841a937f06bc0d4807702e205bc4dec007013a1eac42887c68f5f001c3d6c7af0f5926ee04f80a1080d26e600384a50f5a213440d49b78a260d1c39947b7800e1ee43db49b5867a1cb24d9c09d065a1fee3e2884f0ff50876116821d015126c63788784935f19e414282a2935b113429844af895e006a4d5c73f06c926a613a86d70c8d269e09285c7079a26962a1874106cd268e27885950bf926862c685bf0bf126564ca898d0cca263a4cac66b0cc2265247ec8fb0cd623f24cfc3250831) (q (ReplayFast.packedGroup 6 0x3c5774c2991d61ae44734c278a1a185a612c11506e9308e45e86c70d6e2992610c3e107be1f1a60fc2070bf92e9e38a8ba709f61f1a60ecbf90a66306e6048598983303e4083885297e31eac3d787c70da6206a479cbf1069623ca60bc58b0bf10116023804502a130563c7878d1311304e26e84e30e25304625c84b70a6d303e41087a90f6e202422cc35110ea1162606c4dd09c217ea605c4f10b2217d2604c533097a14d22ccc7b310621662416cbf90f8a1f2c41688370b9e14745038533097a1662603c7ab0fe1301628f81730b1e2fe42bf4c0397f2173a600c43f087614d25ffc1fb078e106a5fec8ef0f2223521eec75717ea0f740a64bfb83f6075c0a64bf98a3e15d42994bf78a3e162c2e0857e950314742908a81025510262bd840887bb1d5c0eb83dc97eb07340e78778881303542044bf389c613843ba4bf1887e11043a14bef8eae17241ee4ba78e2a1c3c2788ba697db1d5c1ed8beb8db21dda5f4c53508aa1eaa5f3cbd70c76114c4014be58d9a194a5f1c26b06b92f86351881a97bf0f243bc4b698d362da25eec3c917612f1e1d98bc697b71b543ba481f89fa207c3fa4bd98bf61c243bd4bd78d3a187c31a4bd5822a05325e9c51f0b1614ca5e8c6d10d3a1c3a1eec3dd0ef12f3e22384da814f003c0534bcd87922b1a5e5c5bd0a852f260b88388978f10e421983f106612d062c78532923709bc5a04851923621425e2c51d176d250600789409787011c022814e9783119c3668650977f0f441e987b4977b13fc3d4882297771d5c1e48a4494cb237c5324bb98d261bea47cc8f90032003c00b8856976f03ac5dac5930a652ece3ab8a4497631d5c5ca430b86161bea5d7c44d0c6d2eb63db8bab8b1616444104ba989ee13bc59d4ba78da2200a5d2c7b5101611b25d1c1e703de161a5d0c3b3173f1b043b44b5f813a1f2c3fc87e3056605dc1c54b3b8b8217244f54b31841a054a58ec5f10e292c6e15686250489035e290811701ad2bbe00b883895d314842994a658032005c007884e90a3006400b800f10a129562bd8176939f1a9455f49cd813a2124370494589e227aa0cbc1c7038603e40cb49418032005c41e40a78032029a49ec5bd0f0d1f3e26f87cf08dd24e61928714926f0e9404082e2926b144c3c9861a926709bc5af8368925f0e944e7492b8de61a6248bc2b904ae09f4126487381ee04bc4398161147e01a405448f587ce0e6446cc339085d231606d8390915301ac28880cc912321ac1c8488387fa0e3a43dc061019921de30f874290eb18843a14873825a062406f486f8b060e52435c18f0959029e00b8854805f158c01740a38146029a00dc87b0035219e43988d890bf21fc462485390a6224242bc85f115121464318850909f216c427485590d624ba426c86f1099211e43b8846907b215441e483990ea20e2417c883105d20a642b8828900f219c40344e789ce2992222c053088912ce02889cc88ef139c23b447389ce11ca23ac4e708e911be26f846e88db137c236446b89be11aa237c43d08dd11b621e846c88d710f42354019803212ca007c00f0965005e00b84b2803724f400d48d9926a006a462c94100352246448801a915323d400d4851922e006a427c8d900352136499801a908f24e400d483d9152006a41cc937003520be4a2801a9053231400d48079256006a256c4ad00351116222801a894f129c00d44438886006a400c80710011fbe40387ee8fbb201c3ee47c1900e1f02252c8390949027641c809c800f20e4003481f907220a2409c83910251ec642387b09023213441e47f3909a1fca3ecc84d0fb11f4e42687d290172134408480390a229523d5c8510f551f46428882e8f9b214440547c990a21f423e1c8510f851f1642787c4894b207c252435590060d5204ec7cd01391f163e2809c8f6b1f2404e40078f6a001a3d8c7b1000d2a2e5988b3a94d3011c574402f805e2a2a3fec4e30ff9290e2208aee942b0e9453440a7814e290a263ca15098d274602289d095531a0458d4a8f8ad22a3a54fc6b7155129ee3308a8494cb111453d49f38696299240bc06f13e509de0248276824f011c0934279809209e2371c4e30dc513fe26e84fe88b310ec22c46e189c61b82372c4e30dc9174e27085d28b9f13842e745d189c2174222bc43b08ad0176022805c80b7011402d446f809611ba236c04b08d911ae025846a89fb137427e450189ba1402095c047025504a602381288a3319e458e44eb89d6205a274c4e9153d118e221846280e3013403844e589ca146228bc4e50a2d146e272851a8a2b139428a4141809e05020a1c04f028504fe027813e939b0c344e646fb89d61bea145c051051517a627485e888c3110c23046f989d61be237ec4eb0df917ae27485ea8bcf13a42f34477888a11da239c44508e51bfe27586fe88eb111423a4b2186222c8253ac4e914e9277e02789de973b1b545374b9b8a3a047c2a14af188e22bc23e5c7cb01392a060038a810fad2016366878a87c720141f14b9990a200ac3d5c7ab000d2e5e030829a972b1b543bb4b9385760b925c8c6cd0c8d2e3e2de878a971b11342424a0f818e283a5c5c13b06e920660c183908fc30ad41c747ad85720e3a205c33b015110260bb80070f5a1f82052c40b014a10223fec4a50dc2206442888428fd31ff442387e89713) (ReplayFast.packedGroup 6 0x25860238a80910325a4440493b92c224ea57bcd5715ed250633a894093d3004c4f44aad8d862ab258dc3511635035e1a780d6972f0cec5cb4ae78cc62b9a630c67f1a45311633f8d4698331e5469c4bf78eaa2fda3e7c04b0f9d028e04f80a29743311463046c581fa306235ac6b50d89139e3cd8ba080a7014c273447780a611da23ac05308e9367e2b58c729877147c29087b7102a20842358c3a9b3b16042f54d9b81c2059a6ccc75b0e85365e15e83949b2b08245654c8b823e322a6c9c09f00d2050c0b44d91929a35d44bd4d278e16349a69ec3bd0d6e1da22a5c54b0a92125a448c3e9072a0924163418f831e005400584b1112234f41ca4d8f8cce11a464ecc9d0a8936061428d809b1b0d0c6944d8b87ce0dca5cbc261172d12462ab84910aa136261428a058cf6281263bc5c50b8231da6c3c2850cf6194a18fc6a5063e1c3a6bbc6a51aee23b26c2c6cd0cb5360e3a388ec9b0319d432b4d7f87822eca019ca0b05020ccc6bf8033053911ce02984729aff02840388a0a9afb2cf45c180a89af70a041fc83729af30ed42da87689aef0ecc45e4b0387662c0a6bac6670daa346a6b9c27f0ca527a600a89e892b325642ab4d718276155a5d7c6630c3a2eba6b7c4f7042217f26b6c4f70bf535ae3318adf8c3a2b7a6b4c44b08a226e26b3c5c5148a1ce42a04d6586ee07ac1b94d6383de155a6b0c3fd0f09357e3678d5d855e1a426adc3c10f0d35662d085869aaf013c02883769aab0a0420183729aa71cdc3244d51867601846a7c2610549353606c837498ab31542a24d4b8a221262691c06708be126206ec0dd1a45276e2388aed13b615326a4c3d10dbe1dda6a3c0671a8b09a41524d438b2617e26a0c4d108c934fe2e28b9d0daa09bc6564d3d861e0b1a69dc3e7086134e61fa89b0984330843e385c90ef134de30e865f0c6934d638486469a670edc1ae4d318d261bfa697c34b07b20db2696c61d0cbe191a695c06f054934a603682a49a4f251438486909a4b1f2c3f189eb02ee1d641c24d2383ca0502690c6530922196a68fc5d70f0d34761438376806b00d4232494184d2096c2228656915b22b44a04d1b88d2171432287370ee92a761e7877883bb077454e46598cf611c432c4d19861e0c4c1264d17802e0064222884d0bb6155c2a68561027d2e4e3598b929a2b14d439e86329a271cfc31a4d118b1a17042fc4d0f84de0a6a686c12f06ed342e27a85f4989f187c6274d0986860ccc59e80a906f304cc1bc4d07825e2802682c1370aba154a681c7910f0d34062c685c10be920262268a028f4f1e9c404845699ff1a944604cfd826605a267dc6ed0ca533e60b581df02cd33de17b82f30c8d33d6226853499e70a145534b058cf22c12513c78d144d28b63cc8a2c99d708ac6754cf1868a0a72677c6e70ca52ab619e8aac99db19ac6734ceb843602a2674c55b0a99339e3a2890c99cb1d244694ce3816202cc38a4ce1844e10e2663c3f3086610c466384ea99bf176c3c9878299bb1bb43c181ef0f09336e05980af0bf53366340873299af01b424c4cd5841e1082669c4690a8d33463a08544999f053c666c0e501da1eaa665c4190842321c1e5821113d533262e385bf13d531a62de8c68998f077c1ba4cc58b962f6a661c3d119830f4c4f54cbf8db21b444f54cbd84de192a093c0d1024d32ee32f86d515b12e7632f8b9c997311b458a4cb78dda196a65ac5530a9a07b406c813e899f133c2324cb38be21c4a658cb950e6e1912657c709128a1d4c3bb4cad86e60f043bd4cab82d603640a14ca989ea17ea64fc753193d329e28e8540994b29ac1b24ca387a20c8420f4be18d3a2f82650c6d5172a1dec3a98b3a993f1d544f54c9d8e7a191264dc7550ee9251627d89449933047c57087410a85325e2338546992b1a943874c938b8a17d2648c73918cd044e0758ab8821b04340058112991f0d0c21c4c8d935229a2645c2030299322613284ae98d331a43c14c87879a32160ff841a990705a40b382250221320618983150f0931f61868c7c98ff20643d6885e98fb092c1634a91868e2a4263dc757122531e61378ab498ef11ac63ac80b103531ce286849e952b1cec3bb4289967a0dcc1ba8289152931c62918525137126f608e8119137931be1a6834f0f5531b622b87cd0f7931ae1d688a48deb1bd43c24c698d9a1912633c5c50ee92f062a08bc10ee931961a083ab0871318e319873d0a61318645083b1117927b638a870f09f613c44f64c5f81c2281a62ec1cb03ae17e243ac35110e9316e1a98c598a421d0a62bc61f0c650f5e1a5811b07ad315639e864898a71ba43c14c5184de0dca627c81b0c421eba5f5c80318422fac4f54c4d82360532625c34b1081250e1ec877690830f641c544a5894a2102440c881128627aa49dc879127627aa624c1fd02360542623c6d10eed31161d683ab113d310e26e84e10be9310621f843b0a612a96552885c987f1374271870c987b2f0c60089ea939703844e54c3b8d9e191261cc20b0f6930de39c87590eb630244104c358e9a26421ebc3d706cd2f9e5eb8be718671a8c4014c3187e60dca617c3f306e930b64b38019001e005c42f49598b7a1de2053c959014d257e362895e9857214435f892695df141c30b46c58d721b144b1c9630032003c00b801a92bf263c4af86bf0032))) (q (q (ReplayFast.packedGroup 6 0x3a3e0798e8e94eb14a46448eab14ea03842b6813706ea0f0423a88db12b214cc29a8593089a1d1445949598e722562756c7771a921b6c59d4a758a5215b409b837506ee09f41e08c8908ea29d4427806315260582755c5290ada04dc75580f301f60ddc13e884e9d5714a42b684751ac53aa64878bdf8eae2f7a753c3c10835358e09b8d5706ea0ddc737831302c201a46b180a89d4b17bc20d49318e8e15b221fc43d087e24c42e285409d47327c3a14ea19ade17e42fa87790ef607fc27786df193d3a7e10c81be9cb7169472d48b5916a11a44554e9d808e012c2a34e75875239d2718c3f906e20c341c74b4b809a38c2008c01103062d2c0544e9b8d7e299273ac37b04960e3a679c5a5038132266798d57050a0ddc1b98d65026e04bc0ae8e3b1c560c5c37e8e7504b2322273ac28506ee057409b8e749d330c5c7154e979302379c4ba4e95923e2d162e28285168933ce67988e49d27370c0978e91972e213a679c28511de33cc47185c516893a3e07d884e9d1b0a141bb8d571aca04bc54889411d1a23aa5a2cab50e722d141bb4e8d8cd6239a55ac285156a29126b6c2071ad93a2e0fb82050f69204e40987f49d1317e425c858b10053a1e1e98c849d0b17146534ba589be2e92741c43d1ace24c2740c04700962cb44364c758b8a29146b38ac50bea1d4c3aa846d096e31d273fc753103539f64588bbb114939ee4c08bbb12252db62268b6d156d39e622785309cef07fc2fc4e75945219ec739c74f0ad939c614286790cad39be0ad8e649cdb03cc07d885e9cd703cc07d884c9cd303cc07d88549ccf071c02185b508c139961128af694eb04ec06f8a751ae1398e5508e3494af04c452b4e61891229c402d4e599cb21e1a663c3f316f6331a72fc5b51cbb020c0e34e5b8b6a003a5abc51116ad34261428d089cb317940544e5784622cf41ba4e5586921cd2729c2851a120a8a728c06302d5393e03481689c9b08c410f80a8936b19e44da4e4b8262059a724c16502d604d403480a89c8f0f2c19084189c8b08940544e43801e005c00c88389c830af44954e3f826a101a68bc00f1a2d38f62d08c2c9c772a444d74e398e56032c3964287850e195a71bc0a916722e0a71acd5716722ca2517c27d145d38ce02f816a9c6301ac0544e2f80c62e240b38a0f007a0a6a716c78f0f0538ae32d80530ca514262848c2c9b8319c46e0492f86761b1c4974cc78f22331a714c0a91c4f05fc7104e259c4a263c33789509c4b19c4335894c9c470a040544cfb8cf233ea710c3a90721387e00780170032213270ec4ff0be9386e070814e9c331bb466f4b538abe2d4a70bc78f0f26266229cc45d0a71385600c88069857249c3588c2a9c271afc281872a9c232ce43c387850bca383e37880a8998f331c50c4e0d84de37161e0837091bf237c6e24dc391be370a504c8df1411369646f8da48817237c20541dd91be0772684c8df1a11345e46f8d169afb237c6be4ceb91be33aa144c8df05112a4646f8a90978f237c5e3400f91be003a00bc8df002d21ce46f88728663237c198401991be006259ec8df1679283e46f8a0e9673237c59c4a4f91be293a51cc8df14712ca646f8b2895ef237c57b4a8991be2a2250ac8df1429275e46f89d69463237c5184a6191be2982509c8df142502a646f80a8843b237c10e4e0b8a321032704c0c501960a8a657c5a1195d381e3d18768897317e425c85fa9c0b0c947004e0380462742700c3c3083137fe1078ada9bfb111c24c4dfb8da21a426fcc2111bef0ca42104c1f89f6307a6fac7b7102937ce11388d89be30e741c84def93be155a3f6c0070fda09526f6c4690a8137ae2298632912322441c84de9844e10ba6f3c5c514e53796666882c9bc7021c07d81c69bc31ce45ed4af381fa2bca122c6210489377e08a85469bbb33343e34ddb8b62259e1d4876891bf237c4b34dd9878627026ebc0b913d5375610887b89ba7093c1ae4dab84c236aa6e8c261006e0bb26e7c25f06b93736226863a9b97093c53d4dc990060c7419187c691bf1d2446f4dc7869e045c1b44dbb869636ea6e2c5b50b4a00626c8c98d1b2226126e1cd651af602a26e0c4f50e192e160ea814c926f32ec5ed84671709102e1d287ad002624dc1848dc103ce102a6e0c2b9074a0e5249bc2b900260e9412b8937072a34640f380a89b7f23ac5ca88e89b7b07040e280bd012136ee1ec836495d303945744db9981e1912265c73309961cb26dbc6e90e6136d63378db3889a34526d8c187038536be1a2842e9b5b1ac43b44dab810e0bb26d4c77906061dd26d3c09d1091368e1f48da29b4b10e421983491471368e160838e9b4323443a488fe9ad30d1421c4d47830e0e4269cc74911a1349e3e587db0255348e4c983cf11f51aee35d86af185933263e0881496cf2d9c10a426b84ba09ac42f4c8199020dea5f2c26f17c91b0e36186b3185932be0c3858698ef13746574c1d98023072439c01110e5303e21e8c7692c310fc4b040d781ca035a0c7c011031d2fce21d8c0e97d72fcc5f54c1389ba349a416c4e1105927b660989ec983b138460e4bf189c62fc2662c43b1ad12ea62708ba8997f138c65f494589ba251263fc4e1199126f602389bc980b1d6c6024b3b89c22cea63bc4e118ed1e9e21d87a698e31d546624a81874a31fa4b4c43f18e1) (ReplayFast.packedGroup 6 0x994222445f850a0dcc56f89051a3a1d3c22f896d129625e45da89850536283c0b580e11575117e1428d1d06ee04541b98adf120a1d3c4a0896b12922b8c4bd829b141e05ac07080fd157222c2028cadf0936131c40b8a2f08be0144221486790ce1b7c4368adf1aae317c23b88b5131a291c4c28989130e2ed433286d51a5a2f74137890b0536370c18d833b0e1e1a944644a479a36291c2e28c891a7e1d244cc4c89931e265436a8cad04de2f6e323873717b5263645a8681131a131c13282a498bf04dc6b38ac1143a39a24bec0fd13ca22aa433c4750dbe21b456f8ac112fa261c4b6894b12f211a4596811510ce059a4bec6df08ea2b046ab886d12fa1d346448d1b148e3a8469f895092fb2b7c4be898d054a28dc132826715c6211c41c8eaf100d2b7e07a812f02cd2636548834702662bdc67e497d8cfa2b7c4c6897d12e2253c2e2844d14e6281c08a8d9a95bf19f432e8c5f1a3617146618adf115627944a34adf9b2203d456f81331ad62a446694adf86ee09bc56f4d9199f2059c548812f1ad6334e137829b049e2ebc6a44cc381fa377c0b38c83822a334a62fc97b1d4225325a2caf702c921b643688e4956b37842a1486d90da23b2500c261109d27ee5008103088921b643688d4915f19a4234892c90db22bc43649418b8a150c39c8ab4920b0a1433a8941145122be36f8d57115e2d1447148af850a04dc5608ac9164e2874717844490db1d143a386df120a239c4fd886d00de22ba4fdc13715820ddc233826f1d61241636f8e8711c6171423b8747177624140378c5f022a04cc5398543120e1ce46bd89fb12e22f6c531897298bf39940b44905977638c42e28747120a25c4754894f19860ea4226811514be317c6c849059aae1d1c3308eb3125a04542348375120a0fec1fc83a9015221a46c8806901e6320a743cd6701e63a1a6c8cd91009a059a750c6691d413ace539854708d2251a739c68111d5298e3408e72915f238c2e288e90cc224b474e843f09be298c4578a73022a05a41ba81f31d4d3ac6474861d0cc21922757c6611d4311a42e2892c916b01bc33f8a2f093a126c22f8a17025e05a40648af690db238c2e2886d022a0dd445a8e9f87822702743c1371ace2b0450e80fb0889377e09780f302cd35d66ba8806916b22bc45a8e84925b377c4964e7d9582247a73dc3a7117939ce288849c9a3b04dc6b385531a3a39be07a8e6982021112722c535089a38c63a288e69c1b0e7c4664dd782fe3a7a6c8c16702ca38c406180a89acf04dc0b3816501862bda531c2090b8a1084743841b0bf612e44d08a629ac702e42fd4d438b82305a36fc6df15fd330612b829b065e0cec054417d82fa037a644cd91131d219e0808a1d10cd255e3ab87768dbf1b7c51f8956976b09641328866947f1d244c549578dbe2392498c41b083202d418e8b6684333aac10c46df8dbe28fc4ab8115026e247c2e289310e9e24724abca3f0dbe255c48f8e730ad2247428e8c8901c203f45da88a6991315a448e806f0b8a05840f98c891a86229a644c06f1981255e644855d0ac60dd448e847512320f044ab88a70b262564298844d0e9a248a51fc6df147e045409b8d1b1bce27da6a5c7491869334e3a48cd31bce35241ae83a11776241a6a4c25904ca2152669cae306ba0e8473d4ae384b209944264a3f8dbe2b8c51f8cd30b8a346e3a4898099a701bc2b48cc10e9225d44f288b8998303f47224ae38dbe28fc7394a7584de35aa51fcc890aba158c1ba847512ae2b8c1e08a3f0e9225d251fca3f148f1d244cb4a3f8e921dec271893f10fa254c45c85931d41255e07e8d62926329cc48f46df8dbe2352496c5410e721cf43bc8e0d0c9121a603180fb1a95086610c80a88dbf29d46448869125a1b7c08a8137126223a446d8cd311c524b62b489748dbf21a453a8c8908ea24b42b686df126317144c046df9d5e24c436f8996926303fc7558a3f06ea0fec43f80a8925b39f4737486994ea32244348115009e04dc097813302b60574498856912d625c42e285430e721de45ed83c112e61a0454882a5146e21545948039115121b6474843f10da3a742a185470e72148c26f88b50ef21dd46a4820907a61b6c21085fb0972375a436c949116208246b68e8708360f44436486994ea322466085630ad225ac4b8895710d224b42e28bbb120e291c45782091a22108420d85fb09723a1c531c3d10172327c53189ea948f28fc52389fb1d5639a413e8a1115520f045438972998329d47588e6f126121b625c8c0d10da22c464f87b91a221dd436d88208dbf216446b88dd11b6228447184690cd2082468d86db0dbe359c58a8d6d09723302737c55d115e0824737841a9d63322423a8a751cfa24c2757c8d31776238a755c069044a058273ec55d143a39a46b14e6f87822ac253aca7511d9391673281609a9705845efc2191c8929d653a8d4b009e04bc0998c890ac60454661815b17bd330e6f3897c97bf2f7c2e288e297bf330c0548a731af62f7c4844cc3815610fc7408a7312b639bc4bf86d517b6302c3bd87530eaa330a737c06f0d022a444548a37054a00e44264d4b94ea32242b1847700de355c1ba8377078209f41898e6f11c623a42e28eab02c203844f28e7d07f602a45438a07116e111c3408d4a9d5717140f985f90b262282737ce6f02c2)) (q (ReplayFast.packedGroup 6 0x327a493c0010e9223923ffc66f14ed11861808c9e800300043a784608fdf099442f446191da1d1c0004005924e2992000c001000a25d2026cbe50eed00162308001009a24a40a288ff11da0f3c20d820911720e8448989cd069617bc00244618002013449487ef11fe24e447f87ff079e3a0c23089808fff23fc3ff88ed00de22e407e835d1297059c12c82650262217a3f7c7ef11fe24a449cc20910db0f3c20d486381c20d723f7c92911fe1fbc2b187ff917223b407e835d11da099c12783cf19e624fc4a98cd313211fbe2b6847910da26023e4c8eb0cdb19b435284f5127100064338001108d1aae0c385a50b0d08663308ad8824319bc5b640018e920002002c3cf12e20014523890b13821f22002c46108762b12000ccc3079e0864026814511ae11844718121059a1ffc3a288e700023a94535400191c6237446b8859079e0d941b3811510c62eac3ee87ef129604a45f180050002034412a8535089a236c4bc85bd0d562ea24bcc58b0ef60c044ec494b8b16026c2e489d890c71d4c5918a9c8fff0b3446e88d710b20f3c523874511ce218c39d834f14d61ddc4a585c104121ffa431c3cf1216291c1b287c90412344420f89a70bf911861e785c510c63292090c3cf117a2a9446e88d710b205144bc8a790b221d144738c5f06ca0d9c23080d10a42048429a844718ea23a433d8af098eb187413a8ea288c3045429d88bd11ba235c42c8a2511d209cc230845504a6286a62fc8d710b20f3c39d8a6b1d5a16f45d4c98911d129e629d83cf117a2a944e088d710b2051452387c9069e252c71847c986ca1f241b3494b8e820d34299853108aa252a523c5c91ced1ffe20f85fd05ee1ffa4d3c2f30ffd218e1e78cf312e21714644886d134e3a143bd821108d20c0463a886293b31dec6798bab13b220044be86d5083e248419649d98b221dec6798bab0ffa25f462f490b8422107c05c85fc84330864433c9f711c1086610c88478e92235210cccc31a3a1d2466183cf19e625c44ec82cd11ae086445082090b26279420f8d43148e17f210cc56311b6235c29d8cc3079e33cc4ec804d028a0ef43a288e7089a242c127884711a6103c03180fb10ce056c10c48478cde11341e78cf312e21d5c6dd8bef153a1ddc11d830114ee211c5d48bab091a29e43dc440f8816103c42749d99986276468ec56d08f221b456ac74911c521b61e785c510da3a143bd8a6b0c860d924ecccc30ac625e63a2853b079e05144bc874919e625c446b88bd11b6239c226890b04a2094c230852101a214d24bcc1450e920f3c1b583670e761ddc1808a6b0b9217041a6873f19e625c446b88bd11b6239c4bc866f108e11343198a770b220b4c665497991b6239c33789d88f9333cc3e485330e722f8c3bb87db06021f2a3e4ccf301a204a43eb87db0f921f2c0788301005225e210cc26100c6021c02180090432219a230c7b70f621eac3ed81290136025462e8c210ea62eaa10cc21908c20cbc56a4cf389c613843bd4cd3889a242a493c3a9124d242e337890a9987013469c4cad8b8a342a5dac38f176a0e52644c5c5079e2a7439d87390ea61d541b289a70a821dec2fd83010c8613ce4a286e10ffa212c27987b8894b12ec2524bdb8daa2f6a641c66d171931ee65f8c9f0eed31de3bd87790eaa32fa63ac77b0ef21b646058c9e98bf2f6420f4be38a3a14840944b9f877a2e7a5dac1e703252d160808be28a9f04d42a74b2f8d62029a1ddc3bb077a22f2207c3a901e6060c40c8395057a0ad420781bf038202342d2801695bf060c6cb8016948f17243ff8a3585e60bdc54a83648fff02e404e8c770ffe0cb212ec25d14691aae30e86610b82286c2268453148e1ddc5ca8ead0db61aac552c21114af0c8c20f4a478ea61db46dc49fb898e010424d49d98e761cfc1a6834f1a261ddc31b86871989273663d8a9c931311c42aa81151311211e4b88d6f108e1f1c1b38c6f0e8239e24c6c30106c926261b5836704de1cec6c287768d5729ec50d8453094b1294355498781e6295a4c2c19f0a6125f60ff8dd492f32cbc3bb4971808e01241b5490b9436242a4b6cdf508d9103e0f0840e92971ec43ea80f0908f35bc62e87c70f6a211c3ec800102512506260863a924f061c6794925816e2d9a490c0b51ac5243e5d484849217113431d8b6d0c6e13042c587370c3e18844d5881b0eee0c043f982789193115429848b18d9a09bc32a486d8a763a0c7428a4509be11b43a9875518ea203c2c8880290cf021c7334863953a29ac3bd8753154a138c4e6484798821eac637852106ce034429948178e861dbc32346df826e34146b38a1d13f512265d78992809b013457f445f8f921f5a026c86d0e9e0134490886d0dbe117c68e8e9488bf013449086df124a117c037891908ea3a8473e445f8dbe21b456f804d124a24844318c5f08ee247c2e288af1232263445a8c891a7e249a026c86d0dbe117c02680690e9e122468e82851652359474c80a88913117c034886d0dbe122407a812f1689122636f845f00de11d4560805510da1d3440b898712da252c4bc89850cc211a42268488902f01bc0348063009a346c2e2881712e222bc4a3481796520f0440b884704fa370c5d9890e902f171445789e5100e25f44558c831439117e43686df15be1d3c4338d5708be19ec4ec8a2904b2) (ReplayFast.packedGroup 6 0x2274003852907820f241e783d107a6244c47f8ad3132e199429588ec8ee31b541e087370ee2191c48d8ab48a572b4c4cb86d5156211dc4c08965127e21f42958325192a2bec389899112a613b46308b228a5718bc2954b7984160ca420f4a15822a2cb2443c0871c5d1b16362852b114222f41148d47122e2de47478a148a5714ac0d346c591122214443825f0d892ca65bd8b289cf31d4c3aa8c1a9cef1ddc3bc86d91059306e39c8c1a956722e41d0840b16c603e473285af1565285673385af14c9142643f8a610676294410e8a1515022de46a3850910f51fc63f88278809b07ec0264057889a2afc24686331a2a015c31080e50fd939d61e788d09c2b005c0078e149cdf16c41de8768987308b451841cf839e2d9a5c0c1fb187103e645c80f9170139a611f8278887710ec22086329ccf102c0e381c1010e060c4274adf83062b7c0e04e659a8e30b2722c08114612b7e2d085af15bd38be2d781c69c471ccc39a86b10dfd00b603b825300ae00b20bec681152234a4140829c827304e40be4d298d022a4469480a89c3b09f414e4e0d8ac211cc7384e078ad601bc4fe8167026e11da6fac7570a3a1ddc3bc89850da2172c229845517e60d4c0b88384930b18cc68a873f0e7a26141c24de188ee27f2183c68100de15ac15082a5060e2a444eb813502d1377e034816a992b0c9464a4dd58e8a23b2496c2851c551db639b876d125937262b589d702ca05ac0998b4a9b730384317835c964715ac037867f00a10d561278355164636c63528a7a9b371a6c53d4d9184b2217a68ec561026e359c68e8a1d1cdd35be00387491a85358e2cb84530a61295e1028a569a8718fc23b89530ad601bc4fe8b95133134762b08ac094eb346c28e84690a8a045453a476d8eda191253ac74906ee29d44c849fd8d0227f2639c25f13b131c628e8dec96e7093c4314afb88d21b543338c710e261c3c32284bb09f2188c4f548af915e19a423487731939297e457866908d21dcc3254a2398fa12c45b9496187462ac44c08a230e9a0dcc4b0899104de0a142b589971ad6254a511c10101ea207442f496196f62ca4034823302d520a6018803f18e515f62be852102f50ee6317891307722302317c3a31c1914ae4f3835584be09641328828834f279c5bd835d01fa04041ba837307220e3c099824b095a064a003c00700cf28fc472404d84161f1a00fc04d1b75001e3b584130002019c68e88ed1112083c4e383c9000e234c1d383a9084222f445082d101d6288a003cd1d0ed6104c0008889041e237442d885911da019c12783c107920f3c1e883d311a623441c8838f02da069c4508a5f125e22f4003814d02a60154010874511ce09444b08e450a6a236c4e8862f0c6202ac53f80a911d60cd41868681053d001e68e876b0826019c12788ed07820f2446983cf11a20004444885911ba0e440b681a7114224bc45e820f1a86235c07280ed003e1644295874511ce094462787af000e0d5473f8742803f03b4072824f07820f2446983cf11a224bc45e8391030e0e3c10788dd11ae21643b5801f11d62bec46d8d6f177e1ebc1288e30925f0e445b1892e834f083c0758593034e27fc0128d62925f216c0c38a61125e299268ecd911a3a271a6c8c76b082600046c2c74911392e065c088b89a3b104c3b580011a39358e107801f191134761e783c90782347269fc7491225347629487491a39019e3b584130a52019a693c0471a4d34ce09d855096ef1a0439540678002019c4768b7707820f3c1e48d1d913a23fc4898d1d184a3a5a68ec375103a045409d8abd10be0384075826511720e841ae4b81820e217a362c35d08161b125bbc9c7113927265c084d716ee0c444e444618e761ce453c8365181211843bd4cd38e7214d260dcc1b15d52c8e13282590035019e3a4806695b314bc22a89d102a5019e66988e5041e019c20d84210792234c1d483a7114222f4075859313fe06bc19280251911019e4728cd3041e350c46e88d710b2019c4758ca317522c8c1e083c907a6234c1c782a7003e162470387450d36239c3358a7f15b1007e1e983cf041e328c2fc85fd15d22b2c2e284fb177e1f640958151029a007c4e84b23883e0ca4591406791ca334c107870100ce22840758bad8b2627fc0a980231911019e4728cd3041e00045d688db0d02106c1e083cf07920f4c1e888d111a620641c78e21030e2bec3a288e71a3a238c2b780dd0b8a3a1473a85fb08ce213c27680670939347652f88db11ba216c6c488e9143614bc22a814d02a604544e8837b0156388a57dc85b14be2a4434085f90bfa171427688e315f629946c486bf0e5e0c4437f4afb8d622bea5d6c8e511ba235c42c8d1d0e8a239c226866f0c6e280c310861f01da03945d64d1d824238c2669c00119971d244444cc38b6a1afc3b44cb18f722cec4158e1c994b0bfc3234c898a6e17f40a980b31822120427f805d0f8220aa643ccdb02a131d628f852102ed317e35b82bd05c92f962d28db097b3114c29b4ba98b2213c42fe4b239946107c63d85c917b12b6664f89eb197e187c3484a9d8a3a1d0a53cc7390ea63072523c7550b821de24a0c4bd1281273664389cc93b303f469949cd9b92332a000c001133a000458049a781ea04044174927965a203c23640018002249c4c549798daa32c249cc7391812)))) (q (q (ReplayFast.packedGroup 6 0x1ec1008045194603ac0e7842106520c943e384150f860e440b68025035905ee2c7817a90bb1d240e747f192061d5c479446180f62f0c600807b16f233cc00385ed08c11f9e0a6814f1a2a36cc1058e028aab157c2aa45cb92e2047c57084bb06d60d3463786d90fe106b61e9807b01d6300410080451946001c2f68329035912ee54a8ae0881f157c23a41cf8e02046204bcb4b092d01ee38081190e921dc4380811900f6001c2f685cb081e33cc3a281cf012e026c1908bed19461b6410a8903121a1ddc38787e717a226120e7c0070e0201ec0e785ed0b9633cc4b8841908360ca40e58b66839f1c0403d80070bda12ec2e5840f10ba23dc4788757039d103e380807b1312267c38080070b961dac08c84bb17f608a42098749081d281635288a293131c0408c85cb0e9222824c2c7551865137626e8714881f228445e85b1081e03ec5d241cb83962fd439d836683a7074c0e88a6b06cd22be11d87ec911723a432c88da8b9712ec380807b0832106c0fb85cb17f51b163a487708b971c0408c83210652001c69c87490ee2235c4b8874511ce172c3bc877b18ee1cdc3828dea8b9725c446b85ed1116172c3aa87090eed172e2de85ed19e625c43dc883b0d8a23a446b888b0b96238c3e785611312320c46d488b99e61ee441d8a830b9e165c2298ac48d8b1b5473e44bb89762fec380807b02321d2436288d28ee319ac71846c58eae1c043bb8dbf0d9a0a145538e2a8977001c380811900f62fec3b886c507f60fe44578325083e1d2442d80a900d212ec32e866511d20a145148e8d054512ee5fd87010232001c03d87710d8a0fec1fc874910b602a403480ab10b222bc2f68cf3097623a41428377022a04bc09b890511c6239c53985cd1116325225dc6d5097522be3a488bd082a228442d840b14c216c447e8b128ee32fec38081190ee201ec20c831b115e33cc38081190e92234c3ab87771b7e1b34382828513c2239c502844d1309281642c88db1bea28144714c3b8e9222f20e7cbed0ef2106c20c80b5039d2fee3808ccb02312f9628e8c3a805b03a401643bd8e920ef2028c06f00a12f763378dcc95bf1a7c56f4af18cf62bc25dfcc4319612a0e6798c7a925f25c4541402d88a200b21dec3bd125d13ce27184f2924b303474440518e9e014226ec4dd12492e961d28e6696eb15ac70644a589ba1292586c441189d00461d2801095f7355c6e14adf8eb2357a434c3a515bd002600488688027004c6604af18ac62bc253cc7951b49298e1d48be4874f0e9c62f4a4380962e9249cc06d14c509761cf825c922f08c45ba48fd81fa3a3a45fc3ab1b9d1b0e36086c28d771ae435d488b8db22d9a3b8c77100f604644458419063622be3a2865d132a2c3471248a38e9238c2445c66b115d1dc608c807b1996001c20c841b064a0ca419081f70ee1215e034829a8ee333cc20a874911ae216442d88bd0f8a1f1c52887bb0ee2038407780e71b921eac02d88db1c62188422686330e1612323b8c91710b61dc41428e9306ed1dc6679885911ae24e46df4415874639ea03dc119000e17b43b583c107920f3c1e883d300f61dc444588f111ee217445185b104520ea442b88bf082a1d1447e485790321eb46f18856882b0c9421089250e2a1a9420a477182321dc41e48ce48ee301ec3b88118915f1d1444c477187821b16003874915a6228447483a90daa199436284bb992a38c203dc3cf023201ec69c44158e8a348a093c16d072101ee1e4811919ca0f046658ab115a61d2447188e9097e199446e885911ae0f4c1e880070bda049c20a807a824f1f1441186d515f61c3c38984bb09f901ee42c83d307a223743e387c3177e1f641e08b7b079e001c2108325117a0e9c528839102da009407081271b9222bc46d40258a3a281c60481a5004a01ea2bfc04f027a02a20d6c7cb106e24e460187750afe32fc2cb81ad0a6d15fe28f85098b1e15fa25fc329040a10820d6c4bf0359118673c877917f639da08cc52b133223b428488ff10fa24fc4b288ed02321dc423080ed1259276628f85ce925b106c723804d028e218e63783668ee32de400385ed040203ac29f8ca3023e046c3e5883718061de463b859715d511865bc80070bda11840fd8c4c88c3118473b4509933214ac08c8509132e0a141bb81150a7e22e420c831b064a233412f83b705360d7402a8e1a8a1326642958119000e17b436a8b9517ba1dec28489128a7f0804075814c8a13106420d8325040223343178a7904be218a08cc96510fa001c2f683c107920f3c1e883d3122623fc56989970daa199449687710eea172c08c88b90a12233464a8c348a130e8428441198a3a08040758a07029a054c60481190a7e008c5218644925b2b4c4cb86d510fe259449f887d13022e0c6bd8373015209bc055864717b61f2c3e38625106e3334601452b91da266449688ff113a14ac4b2887d000e17b420c841b1c8e0c9419488cd04be276445c81f71d161f2c3ec87f3106e38bc36a86651cfb2e543bd89790e761d541b3853f0b9d38be44e89971b72244c3ab89f31b760d2c5f1827904821d0a6dcc8cd04be18bc58f835d1647040407a885e925b22742958965127e21f40038d1d1302147420c841b064a0ca419088cd04be276445c81f7125a1ddc3ab8c9f122636e4604492d8d9a1b5449689968a57) (q (ReplayFast.packedGroup 6 0x9ac466831d01aa03841ae826501ba060c29584f9042909ae45c83a104be102c55680f908c221a425886b304d50096012800511d90b565d288bc804b0f3c1e08005004a22e447f81ad103a03e20d6c3a106ba206406e41a5956623320d1cb0d0c6d009600282010a7e106c08a87ee800b001c2f68025000a1d240d288d307921d5c5ff8cf30832106c3bb885911ae068c05a82f7112a05ec6ee41a58e9200145e688d282f70d441568a6c81ab33cc6008894800b001c3a4894f01aa069420c841b016a07cc0fd817b117a0c743cc8cf30bda216446b88a1112a16c41d48ddb01c236b435f8004834b03543a48007004a0f044a6417b804a23aa06ac74906fa0804075853f1262106c210804502a604541e083cf07a60f440588e75164e069406a88dd0f8e06b43ef817b159d069607581a505aa0b443a288e714f623a24a7c749000e009416681a31263009410080eb08361084022815307a60f4405888dd1365225673c882d0ef11fbe1e083cf06ea23fa3f4c74911711c2613d824c8b97147c4f5452b987206fa27cc85d09b21b2a10ac00706ba096442f818f049e21fc08c82150b5e020c27c4215812230b428980bf072a1a5c10a872f12a619e45d7899689f328c40e04461881621fc07c8c2d0b42061c230426b881630b4135885f057a021c1754461838a39140e041a3834623aa0cec19d033614ca1dec3bd00a21d3447643bd8e8a01460288866860f1a044a742158a1a1a04397405180a2239c02881cb8e9226420d1c79911420ef445e40518346014423088950bda0c1c012897119e6106420d80b5042a072c39d8b1116cd0c1e0d1805108c222542f6897119e6106c0e5893083470144230802509f20c1c0d1805108c201ec44a85ed0a56270c34085ca8e0f23a423888e28b9714342b587990b9514ae012841912e233cc29545cb8832106c18d81f31476167c5454307860e068a295c41b12062582183c0250e09068e028846100f6225429581a30bda106c45c887d12ca23b40e5893118e6233210ac0b50eee2fd417b821483470c1c32e86610cde106c4cb89530ad601bc4fe8d9f08e2111c4c08ac50346281a183c025060e13e667989710832106c10281f7146a26ca183c93f19e625c40128a570832106c476831d03ee1f2c04e87c7106e212427c83070eed13e639b8c9f08a61aa43194307927e17b43bc85bd060e1b84251861f14ee173c22a851d18de1d0a183c31b10fe0cb44a98d430ad61a040378307169e28dc3f7405180a2368203dcd851111014603d88e70e92014203dc4f900a2118444a87e90f3217b42e58749114216c44c28b9f11b622f442d885919e6106420d8931065a07245fa88e90eae0a1471d807b11a5172e3a4885b13ae236c2b5850d0d0201bc2e58a2d0e0e367c384804104d9275e20c841b089a216467980250bda07cc10281f71206238c4b08561026e26cc0b282f701c2334c3bb4989822a2c924b0c1f7040a1134337832d063a3a2c3e787bf090a398428080ef1821240e2268abb03462b123f4c02500a21c163a488ea89f3332c028432d95ce0b4c5d74215865a1fa410a4051913a225427c88ed0a561dac2098051132e2c9456981331c1513e6476852b00a221fc4cb867916ea1c14569446190ce240c1e78d3912061d244738895120625843a484f908c126163cc8a3c89f30f043a4802509f223aa4a6c8eb11421e642d883a91bb6351c6d68e9a88c30f044a688db07822ac456988e311d2187423049619996240a44ac76b082600040038894929f01bc5154903920623b24a6c6610cde2b4c4a74903879e25d447f83c100a22b4c4cb48f786ca0d9c13a827314d123c61db8dce9163171464c439f873e22841d288bc873f0e841cf889e90bb1a541ca48298aae277c2c345018f8a208c28047e78c4619123e1c11f19a22b823b6c11f097622c41b547098d022a4451b4707844233f229cc1030a711c161fd83f91522275c0548069162e05a232cc0410885172e2b5806f13fa28a4183847689f315ac0378ab115a63782230c46918e21dcc32243bd8d8239ba0e7c1031c6501ee0348afa80a314ac003889d00a201ea0d3c6690cc22532028c63f1a3a11dc4c0805112a619a4234876c80a3381c2b586811052014203dc1a712260f243a6807a834f1d34003807b078225840d389e701bb09946c8407b800e347453a8d6e8093012c024864880af260409b889c804b0374012885d00f6235c46e885911a61d5c0038b950bda23a45f687770ef22de45e686cd08c2015c0fd8147009a1ee44f98ccd1076234414289e111ce21d428e89d880af01ec0e7885d004a03744698bcd08c203b43ab87770d9a2e54474885911ae107c19287050e121c1c3a288e700ae236c6c388d10b9636ec471826f0cb10376012885d0792234a012c85d039e01ec012800701ba118467980e101ca03b445085b1077a22f45498ba4877b216446b8b79064a281420f81fb0e8a239c3358c950db21ed43d782510c4218d206ec3cf078200940e7885d114223441d4881901ba22f420581d194020ef206ec85d039e009445083a907820f3c468874511ce19ac1c8885911ba235c1e883d300f605141928a05192a1c5436686d511d20a141bd811501ba1f9c32c88db139e13e41288ddc804b01ec0128ac6835b074406a8d26804b217446e83d30782) (ReplayFast.packedGroup 6 0xbd4173878d11d6090c5d483e50f8e1dc418885bf18fe1d643a288e70c3e21d434e8be718ae316c5cc431185ea1fbc28e8ca70bf217ec65489250b16290c3ac86230e860dfc60942e791a20f043c385bd07910b1e63888da848301140308749004a234428e83c10f1e1e1c2de8c250a8506b63a288e70b621e3c3c286cd0f0e16f442d8529035a23ac3358a7306fa04540508c95164e22f469e86fa835b16c43c787851a3e216c37484f914c904663358c94804b01140308749023e0f0408c8a730b7a1e1c29f878d004a23aa08cc78f0d650096121853b1d021fbc28e80050796047c08c8b9b165a1f1c3dc843d107606b41078ba9157a054463f80ed004a2744344868d1b8106b608f851d105a17440768579004902d634b83110df50186022851d0782104c4768061035a1c043f78c250a7e29cc2de80b50bda090205ac2430b7a22e449f896510fa0f0416380b50f150b1e00283c503a9090e1058df683ab1f1c3dc882d199a20ec1a885d10eb615ec3a18243071102d648983a1016906b629d83c10a5205144cc81ad0a56385c539898b0ade16f4107878b165a054438f87210dda119c02a81d4835b06b403041d5893a265c2348952835b0f04612406190fe0f0420988ff0786047c489874d13220184380866b14e616f429f87870f1622e43d286cd074232541c788cd0d2e0c443d68a811cca087407c888680c323fc08f83c113321acc70b898b041e053407680610a7e22e2030c20f11fe0f0c48983cd0796259443e83c103320e841c8816d01ae0b1a022c06115aa0014030804507860f1c1e283c1149a1d2446e885911ae239410781d51bf21ee43b8883b035a162c5d587450ba6239c654869d15b2315a0d6cacb0bf22ba42e98d27035a2f4a0eac3c1149a239410783c311a2216446e885b078e0f14475878d144e38443c3878511d202ac2de85e10dd21ee4532882b096a10844f285fb0bf2228427f8589173e1d1445e832d11cd074628f8532835b054407689d081ab22e42d7898a80c32604476804507860f0420981ad0bda083c03087010f4a03543c24061878a0f1c1e181ad041e23fc4c083c11332259443f887d06ea2b4c40e8d55027a04ec2bf899710be2a4406e80ab00c205f421082a512a626cc33e832d132106b64c088ff0782262c52585db1c2e1e2c3668ad3132e0dcc137874d1a5a264206ac8ff10fe0dd4569881d1aaa38dc09d86fb10be037434b869315b61084466831b00fe0b9a022c0450782001406a88ed11ba216447188d3149a23940d688d11bf237fc66a8415117a0bd43d683e503aa14fc450881903a106b606a83c111da238c52688e5041e0114469885911ba00141e583cd08420c6c1928329082a22f43d681ad01d6228440c884f010e09846d58a9f0d8e2994158c5e10d55035606a8d3e835b02743fc87cb106e1ed43df815317a606b42e982b11952000c02e40d59a3601143a480d4835b1f2c41b8bd302a630042e985fb1952274401185350e721cf460940d581aa262c0d68dff0c5d06b64c5820f07820e3c380898b10fe104c3d287870f0a10842de85e10bca1a5c188831b064a30b405486fb119a021412f8ca90bf60bb44a984ed09a219ec0368471093103561e08d1b1496176c06a878f0f1606b405ac701071e1a5c18880b481ab0f04525878f01aa06b631783a1064a277445c40d58782292c3c7887f0bb61e2c1c783910d2e0c440d680e101d622e40bf80d51cc906b61e08a4b0f1e176c0a2839113be1c043c5838f0d2e0c4437d855512a619c447f83cd079624fc4b2887d0e9a155c4c88467089a36cc3518a710a6a1a742e54045878224c402281ad016113862c981a8835b225441183c109c2038407581ad11da22843c683a91a8e24f43c241ad8e9206b445c44e1878200145bd835f0e0a23b446e885911ca1e341078e110156108417a84e08e0b28fc10783c117aa0dd2022c04501631c144cc404590460f0444a89311b42011408c80b101d60394076887111da22843c683a90f0e1e142f0893d8dd224d66618a6490e3046402283cd07960f0451f820f0e920b1e49f88b90742351c40c8421071e0b1c61686850dd20af43c588cd0b7a0c8c49287c6858f12ac153893f01ba2ab43a688cd13220c8c3da87c70f5e31bc11c8251058e091428c8273132d0116438820f008902c61e089310161208e67289128163368460083cd0796208c47688e5016238c2411c3cd079628fc6a580b18162120e2c88bd88163083c002842102a62f4c05887cb0f8a27ac4d9883710461a842e985fb09fe120c6d949319c2e292c44acad51301138644a83e488c313842304895839a2e123f7c1d503b229ca359c11f0a5724f45394025999a31bc012874289f3141c3c987850de21e1c2ef8a4b04d608740418935042a15c226fc21d0b5e2712230c4df194e256a1e4cc2514e50df63c385bd0bbe29cc0548115190109ae3c987870f0a177c70742418f4a1e1a10aca9116a904664ae820f1819035610e80a90b5e397205acad30df500961208368800f16f45cd40058232106c0fd8201083202d4012800512ca001c2f6887d122624fc3ab87770ef20bdc06a8b81009a039407687af0fbe0d4452a83848233009400283c91225009600288ed000a009420d820111720e8443f887d03f607cc20c80b50232001c2f6874d1322))) (q (q (ReplayFast.packedGroup 6 0x23c64d7821c91d30d145b848e5867210d2266c4cd09c9204e236881304f121fe1068c86805729ec015863290b7216c3a4887e910f046c0fe814c877b00141de4871873a13442198343142521a618b86fe90af015414d482780de04dc72b882690770fcc681448b876623d45288e4c815f02bc245483787ce0e3a0eac4f51a0232b42e285950bf635b40fc8cbf03aa1c4a416ce4d02b62832346c5930d1920a665f81d50e1d209e2b18b36867f10e4219833f1425208e1f3881c8ff310cc3fc8438901b284c71447f98692284a3f7ca391cb11f9e1da8ce08fc3144405086810e6634c42bf47218f2a398a38fc39b07ce37a2382c0631a891b7e28e89ac8d6b1d5c4f746b382e2035a0fac11b03ea0532355ccbf063d1a360fc85f88d13164c56e45e5887210cc1f88a088ba303d45a645cb888e18ea2bcc27d10ae38d22bbc51f1681154e33b86e70e5914fe037867b0541138e037855d0dbd134e3ab82af1bf500ee01d84d308c9137e098855289a310e42188231142511861188438882f091c715440f8eae250a1f2c30f0d3108b6527822d0f0e07a41c843db8742229a1e2c80d104d0e26288873286ff17142a3437d87d21f821b5c6cf0fcd0d461b98aa916710cb60758c8a85fb0f6c1c182fd0eed09ae25484b10d9504b60058015025a09b407a8160848714745398541024625b2105c5430a82049452141fb973a31e45ca41d58eea1dec17a8c9e802709f400941ad801600dc0a189168283077c0a040018466393400041a588d219a4324419789c6369c37141478e9e23b208ec285196d013e2c8858b0a5e068a026c6a51b6900960e280bd038100160028025160200144ce80258416013c1a8811d004a2394027820b065a047401283e5040222840f988ed10b614a40a2804d043a1e3c1428e2b035a16c43c08b390c2e18542878570804b00940a2874907ca08040cb89e901f10136027832d023a082c18883510a3a009400281450cc218742308e81009a0384075819711ae23b447588a1048606b41f2841907fa07ec0a38cf711a6075453941978e92266445c8419064a23c4466404d865a013c10583110cc23a04230861d0a3a0694476878f032e01341fe88d2834b0cb4027820b023a0c447408461004a1d244cc83e5009a10640f9820112260c941fe81a4823b0d44033832d0416047410e87930dda1e0c28e8989179508764cb874911d104763c983110e020cb428e820b009e00940028529028a198430e819708c23a0420183fd06d603ac076837d0e92216c46b88d3114209ac2d8821d01560dfc2de811d14e50df607680eb04161e4c28e86610c3a065c1fe8403009e3a042308701004a00142948145127e21fc48988b904d602ac1be8bcb023b051c08e8cf7082d0df643f821d0f26314c1bf84df1c79047630e86610a3a04744de87b90f8e21d442587590eb6200c37184530c8e08ec50d436b84160cb43c9851d0622198430e819707fa013c74084610a5205145678a071576162422a837d0e92216c46d88d304d602ac1c481f306d50e26600861d0a3a00940a68417023a33dc3dc89bd186e21d2026c661180218741a8851d004a2b1c1f284190aee33dc43a8c5b078a01321bec661159e162455d820b0f26147430e81970806013c294814510fe254c1358579117208741b5c37f0f020e22196c04f1129082e0278895065a1d2442c88dd11ae082c468432d90fa259449f88ff041715e410543119146083e61a88ec832f1e1c3c285bd0d9a150c48d8646809f00940cb804f11d623b43a288e70cd6106c20c81f30402083c19288a111ca16c41dd85db0f1e185c716876909da2da2116c0a9149e26c2027c04f032e1342027c1970bb61e4c70c8cdf0f0e103c37881eb022a013c05488ed0a7e228410e85b11389065e01287490e9a0c4443f822d1332355471b809f083610640f98201041e0c6c19288b9131623341db808104be0d7417182ed01f21a5436482b9032d08b63a4874d13220c441168351131508b643f87930bb6386466f826b18a6265c36686f10a261874330864508ce155c08a853f117208b426f8e3d0c2d0c463a4835113160c443a68749004a176c47f899910fa259449f89910af20df4335824307ca0dac45c891303e61064723831b064a0134466840b01f221a442f801d1b5624b463788f70d3636cc4cb8b5312a50c463a4835113161d242bc84130f26176c66f8a4b0de222e4196887f0622137c52745af893e014c24b457f8a222a32135cb3904d5103e20785568923155c24884748af308041f2440f881e15422bbc7590eb6306a2aac5e1105114ae35a895f0d62263a27cc1e1080d13461a888e48623176c29d8793195e292c66f840106210f96012841a8793047c1a58366878b33345f4436b91720e844b2887d11fe24fc1be8912832f12a42d78083032d082e08f802514e62b841b5841b08320d3417981fb0416083c6f2804c87131a044db437f984e15c430a432d9496176c43f8783062e1ba4203821d03ce0cb46ac8c2c86fb0d2c012836706ca0f5c20d8419022e051c179820b009a1ee43ef8c37070a05dc63a85770a650d4601289c6865b16bc57743118dd2345a173c0551bf90096012800515fd0906332864680c31e345cf404589f617f2012c005008a1474030874911ba216446b80250482239410787ef0842) (ReplayFast.packedGroup 6 0x1ee23e5c8dd0f951f1e46e87c6813b237404e47c591ba1f1240dc8dd10351ed646e87b496bf23745af4a6991ba29a2497c8dd125d274646e89d0937f23744df4ba98a0e186a5b4c79d16d12e962878496821f06c401b84d9021e063c42e8016973310cc21c83f106612e161a28430906b174c46e88351066202c401846b06d52e063a6805096f7143c11b806692cb096413e881d1aca28a44f7806d0535237646e896496f3144c5094b7588e233a25b8c615019218425b4c5ad0ed12d9e132810106b92d5e286873491bb1d2446e4b5584fe2d32592c0a914121bbc3994aef8ad608d430d4829987e20a217ec75705f9085604f821494ab1a0459247e18ac62bba3d2c23114a91e863ca87e08003028400042638cfa098a29cc5690a7117b62f687a08adb17b42b6456f8bda15ba2dcc5ed0b7116de2f685b68f4717b43d146198bda1e9228bc5ed0a2d146e2f6851a8a2b17b428a45e98bda17a22f3c5ed0bcd019e30c80668c27184c03346178c2e019a30ac61500cd184630880668c37186c03342338466019a11bc23700cd088611080668447088c03345d58baa019a2d0c5a100cd167e2cf80668b3b16740334235846a019a2acc55900cd15862b080668abf157c033456b8ad6019a304c60900cd181630280668c17182c03346078c0e019a307c60f00cd144e28980668c1b1834033450f8a1e019a286c50d00cd180e30180668c03180403345dd8bba019a2efc5df00cd17662ec80668baf175c03345db8bb6019a283c50700cd169e2d380668b5b16b403347938f26019a2d5c5ab00cd08a611480668b6316c403345ff8bfe019a3cfc79f00cd159e2b380668b5316a403347998f32019a3c7c78f00cd1e5e3cb8066845f08bc033479d8f3a019a2b2c56500cd2a663738a9896a70e743cd8b1e969b11c432b4b41884e0dd2592c3451615265e35b8996803f0f6400f433b8f2a2c92197c33b065e02a20acca3f0502056450648f1952223c24cac57f1b3626523f7cc190fdd2cf619c83ab08610df61cc837c940311c465a4025804a28040e04b398d0234aa4edc25904fe19e4678445784fe276a1e2c4b708ae0f1427e4b3794520dca593c2311bbd2c9651d84310462284a268c39709a12c7e1a284d0929b19ec4a64a23944620da58bc91714520dd252cc67b14b1047608e898900de11ca589c13712c12c461f98aa11651199e33384691aa52c161428aa9145226b257dc2c101512bc660c80a8843f087c5044aef88e2137a576c6ed0f052b76192841e92370c841e5841e8ab7156c48d4ad98dce1a62569c6790f360d1435886e70e592b1e51f8168957b36ec4f98279022e301a271c4e308ea3412559c701182a2a5a556c3c703ee106a54bc6ed0cf21e143c1872d1c7207bc5128309144e101a54ac13f03d6077c21a430593fa0e420eec39d07ce0e3c55185e51a760c140ee4a93873a1342548c9ad00d228a2545ca29086d1c861f98720951310a41bc89ee95071b543328469197a21a2540c42f072205fc4f74a79850a14fa53ac1330151298608f89f294b30a24035896c94af0a7414180a88e130afc3844a5586862cca527c0150572102c5da485b93fa02a4051842e8bcb216c2f2487190b621c2413c85b104d122e42d848a905b216c416433f90b60cfa3fcc85b0ff1203642d880c8fdf216c3f7400190b60002116c85b0459293642d8bde86a3216c1a8465990b61962268c85b09a1085642d82149497216c694417d90b605f245ac85b116926be42d89ae947f216c7264a3d90b639224c4c85b131125b642d896c9477216c53c41dd90b6077251cc85b1af928d642d8cea8513216c1444a3190b62a42516c85b178d21ae42d886a8663216c198444390b6110a256c85b0959285e42d8a16895f216c25744a790b6129a514c85b1679283e42d8a0e944f216c59c4a2590b6293a509c85b147113ae42d84ea9413216c54444e990b613a2500c85b146127f642d8a128153216c05449ef90b628224f4c5c917ea17e24f3c749109d278600288550e9e213a0a5c055029525e6340851119ad21a623486690daa363c08a8dc512f11df62de877c8fc31bc41fa87888c7f18fc43445538c7e1f82185c63f061502d631f80b4843b154c10e49dd960a087220bc417043914fe29f821c93b733ec10e49d98c7e2ee2248c63f0921047608e821c803f007c10e49d7952e08723b6c76d0439271e6dc821c938b18fc71149b7964e08724dacd73043926ce6c0821c936339c410e4905920a08724d7cd09043926b6569821c932f390410e499596ae08724c5c9b50439262671d821c850f0a1c10e498595e208724b6ce5304392586592821c92bf38ac10e495d9b1208724adca590439253e58f821c929b276c10e49439a42087249ecaed043924c6677821c925b337410e492b97820872144c28904392496495821c8a33146410e491b944a0872141c2830439193e327821c84ff09fc10e447188e20872377c6ef04391936326821c8def1bdc10e46f38de60872373c6e704390a16142821c8cf319e410e46758cea087233dc67b043919de33b821c896718fc25946fb8c7e1bea145c63f0515196e32d821c8cab195410e46538ca6087232bc65704391946328821c8df318fc37c48f58c7e2652376c6ed043911de31f84768dff18fc37f46838c7e1a0a23ac63f08e9)) (q (ReplayFast.packedGroup 6 0x24a448988b9113a206406e8af284f309e40ea433383aa27dc2e2800306c23a7429d843f07be0f8428e8593194e11ec29885230bea190425b8be50e8509e604e89f48427084c1cb83da842731ac48041d5813a23b2056c333147d027600183cf108e000c1e083cf07b21ab404e81d504260f7c05682790746234a056c5c516a602b423e847b8a461474298847b041502b65a9839d015a22dc2c9847d8e8e25ca1b1c1c1006e070a109c88f111a226c1ce879b01450756109809d0d5a000c1ef83e107b20f3c1e085c50a761dac38081d5015632f429184fb0b121c4c2fd87150d9a07cc103869b08fa0d8c4468885073a0e3c406830d12bd11f648087a312ce229a1b1c363073a10bc46c874514ee227c35288b286c722941da8df311821a946734213813a1ab400183d9079e0f0432e8213049e0d8c446890108fa33b4488447d8f360d144e98aa114ad0d8e00183cf013a1d2436282d684f32404488879b1709084e04e86ad00060f7c1f083cf0b8a14ec21f8e9d06c20d8c63387370e721d543a985410426148c13c846d101e200c25e84c10c7211fa13cc52308ce197429d847909ee19bc23e85fb03e611fc3d9883104f214a4503856d01c21d1432b8933113111fe2c887450e8e25ba109ca4317ca11fc10943638b8a1ab432e80030ede0f841ef83610d9a0d8c1b484c3090e19ac3a28747125614744b744878b8a3a7429d843f0cba1b8442288431096202c40887d10f7213cc2cd84870a7a24aa243c52319b6329c58a8487097a09e22cdc5230ce611b46538541162a09e439e84c1097a18e2279c84b0f72211440584f309ee32e2291ccc30bf1130e00183cf0b8a1b443b783610d161d0c28e809d07b21dec672436384de0d8c64b865483ab171474e853b087e0754521820b162a32443688cbf128a084e25c85f50b2a084a0eac5c51d3a14ec21f81d5042632a213cc5f50bf6081c2cd409d8b8a047c2a3846700060d841b4826f0d5a150c39c8c670d9a195432e83df07c23a7443f809d10921fd452185230e7a14ec21f83cf04f239a411d8675195a32fc26084c3174e0b6c3fd46758cba1b8434386350cea19e44c746ad80061714356811f06c2150c2a383690e72190c63343618e820d842a146ad8d5a147400185c514e63a141b083630c82205c33088a28c831cdc3208c668d5b000c1e783d90b8a228c67286ad0ef727dc16bc88905ae2352356cb9d06c62ad21d1c3a3075e240216bcb5311d502b61138a80812b01bc2b4816a800722c42e2853b12e210fc4d28a450ef629ac09287390eaa1d4c36683650a8209bc18084670c861954279865d0bea02543e2809d04162f943dd87f5097a123402d800304f102562e28a450eaa25c429d843f0ef61d4c4d2812514d60d9418087390a82190c27985f50bf609bc36684670caa19740918095197a336c10380ad091a12f43fe87b30f52206c38a8831107e166c226844f0d5a1ebc11d823f05ad330e05b85f4812b02542e2853b087e29143bd8cbd0e721d543a9854109e611b42fa880f1016200c42284c10e2a1b82660c79f046a10da65ec5c5124131466288b9c987b1e742f28c3d044627bc2184cb7868a32dc3cf8430996f1e7c61e4cb58f3e27e2658c2851b15118e2838462995f114c4dc4ca394d2333c3e34ca180de255261ac4ab1869327e5148af9147130463cf8c1094ef27bc1a1817f06091c0e3cf8c64832f11a430e844d18e22cb46b5864515ce29c424281d7060229dc381819699330f0c20d4c8d800202a2519c283146526261428d651311320635486a11901322e337844d0c6636cc31d8c570e7a188401380e70a621edc2c785971041321e33c8285126132161808196990714c429b851f0a4203bc2968c8184a226e263dc63301de039c5864b1781ea04bc58b4139825e03cc7558139015131e607d80f3105d24164b0812f120931d633484690c8931ce2eb8aec98df088c2ee806698db0d1c2a946f586121bd247bc0ab11ed317e30a84c900cd278e2de89e30bb5313e12984510c6d31360918544814710c421980a313dd310e1e08425084605a40b5811506ae343c1b649bf86ae0a9210bc217137d30fe1fb8a1313de08dc21c4c3d945208dc2f24c3982e205cc4dc4c37886210cc11189ee986b12c42dc4c33878e3212546c33d1519309e17682e5017a301e0f08c068d9312a425886c8984b157c3084c21844608dc0544b2f8d7e2cba60dc6810e5930661ce8dad0b72368c4064c158a1a1272609c51300cd3046289860f151530362898730980f0c3c0544b578d022d5a5ffc5db0f0d0a7e036829e97f728c4399433f87320cfc218823713f900960c3802497eb04dc11a816900d628a45584bf38b0a17a2592c79f046e088c5924be998da017246ec5db0f26314a0eac8dd03a92f8646e8be0977b23745de459991ba1662027c8dd009d26e646e89b88a03237428041a391ba068a47bc8dd11ed2f9e46e8e78939b23744e64be591ba327a586c8dd161925f646e897c87c723741f1421391ba084a5efc8dd17c91fee46e87fa97b323746624bab91ba2eaa5eac8dd1a492f3646e8c2097972374650496991ba25a24dec8dd13792f1e46e8c8c974f23745d349eb91ba27aa5e0c8dd17e52ee646e8be6976b237461e47a991ba1ea23d9c8dd0f65200e46e88029043237441047b991ba) (ReplayFast.packedGroup 6 0x12f4345829302c205a419d8375084628a413e8281001206e407987a51822006a0b9c4bd04de0a240ac868b052635ac32580570bca0dd421182a502e62dbc45941738eae0a2425e826f0d160564149816106760dd436280e11ad6192c51480ab0782104c0a281a50e7e110431286230e5229b41c2817302de0bf443c87c70f8a24ec3fb87e50b2e085c15947298526015c0ac85e50c721a2c0b0816906760dd421182a5145214ec608867d1666264401b8a2d0dc3024c199c4d706651b1614981590d1605a419d856710cd192e149805702b217941448639097a1a2c0b4833b0ace0dd421182a50cba0f04137864b0d5a25da325c1590d160cec2cd829300ae17941448639097a05841ba8423054a197451480ab07ce0f04070827d04de1ab44aa8c79122a22ec234851d09ee37b41b5864b180a30240eb86d711011ab636a8b950e6e191a149c4bd02b2015c03482931515166e037856b02d10cee144805702b2179431c833b0b361ab421b834501611ab61e08a2907ce108c2a9899b176624422cdc53b0d1605642cd86ad145201a42b681688d5b1a2c1ba459b8b3612f2345c4bd0502015c34544bd80ae05642f284bd13de108c1bc459b80ae056431c8289050209f4216859b00c60584345c13306de2a84054459b8a760cec2cd81590c72015c1448ea10a7a25440978345122e2a2a2cdc1590c72015c144899b068a12f421b827d14520dbc03489170b3605a233ac3b51cd919ce6ba882e8677056431c8057051219cc25e843704de09f4514836f0676245a339c05702b2179431c828913de108c0998a1106e209bc14981610677199419d85c517b5056605681588c73015c588433b934e23ba02bc289067618e41408a3f0d1611dc02b86730cea260a345c1371c9e327a33ac79115822602339c0570cea19cc4aa879112a519ce19d86390502190451f80570cea1a2c0aa813313de0a9432e836f085e02a409782890a7611dc13e826f116a2ce4339879110be040447646738a7611dc339882e8d1730bc65081688ceb0a2419d8639050228fc13784f7022a1a2a02bc289067618e4140864104de19d43568115026605544f782a50cba015c2348c5480af18e414086ad026602a419d8641025e19d413e826f05121b1408180568d8b14ec23b8443095e12b4253880712f2258c45a8b9d1071015e19d8639050219043568155026627bc152865d147e0dbc21780a9025e0a2433a853b08ee1dac13e826f00ae251c42a88b5167219ce01f867280af0454070814514e6379c56785bd0f3a1624309850f00ad1ab619d8639050228fc34546758ed619d419d86390502190451f827d04de0a24356816919fa04bc09b836f13de02a423b8949109a10bc6958939116a00fc32e8673892e19cc28746ad80de01a464f89488ceb0cec31c8281147e19d4345c48702d119d614484790c720a0451f826f028a04cc1b789ef085e1d8402b4641947e2c9c53a81648c732a2414d848780d228a4594433b85120cec2b087970f3e15ac3ce8486885325fc4c18bb112110cee416828908520cec4f78343151204cc71a8c9f04fa0a4c0b0859b8ada10b608184c286770cec1448429085a20b42178a2907e601a42f682a50e8a1a0a19dc429085a0a2441683451b5e0cec3cd8a2900d20a6c152827d06de19f43948161166600dc2618751162e217a261c4751a0a166a214c429068a2ce2214c4c3068610a459444c3904e01bc2168289105a104c2178d2b05360fcc32e867f04de17b43a484c30c722ff2261c97f0c82260a216c289085a109c55884c300de15a42b58d2b167219fc14d865d04de19cc6178791022a26044ba8a730b7a26444cc88051a5919ce20985ed075e2ff4333c63912fe19065ce897a8c7317145ed88ea8987109c558842d098614a42b6879719821e7455884870511130e2168289028a130c5a0815d05360a9413786830f36015a2cdc0f70a7b21344038ea1105d130e213842d09860a940348b288987109c1ba867d084e2ac4216828902ba0a6c137874b128e25cc2b6896b0f2e199c261897680af045402b895309ef11a40d2873d0a89130e52f8b94890f26644ce89531506260220bccc10ad61a0a144c285135e0a24548829a85132a444d788f1050a0a240508417135a2c5c12c8265154e0fcc261441792da1974482824f050a26b455383c107e613dc12b84170d9a14f43a3896d0cba2414658848713221504477453d99622964243853d0a8225544bb89cf119d15063bb8aab0eae33fa27bc285154e26b41f98377025e0f041448231014225b432e8905135e23c465884c30072098443d84ed09e61b34475870d09ee14f64c98957121913de47786a50eee1d5c46044f3850a257a261c4af0dfa257a260c4ad094e09b41d98c2c890f26bc4788486897b0a6c0ac80691515121e1428cb112222c4c4d683c107e6266c3ab87770d9a257a23fc06f14b22fd440e8477174a28a223ec233044202a221fc56117fe1e0c5b8843f0c2911ee3c18787087f289c512831709f10f6e119850f00cd0e96191831d0f6900461d280f3103228941ff8401044a00421d1c1e101510d8630b86150a1a15c2199c4a90a0e185c0f785ea84f315ac59f42138e9e2e020eac7450e8e0142091c50d0e55027629281230a85000e2e282791736000c1ec81d5079e0ccc109809d0782))))) (q (q (q (ReplayFast.packedGroup 6 0xa2423b80f3052627bc1518683092e13b428d84a90956129c0c98261051a18943c8825b0bf90a361f786f906320b2418285fd073a096e2c988b8849306e40ac828908ee03cc14989ef0546006c2948057001a092412d828d0d020a443208b2707de355418c86f90956119428d8496852303cc14989ef05460a34340805704b2096c12b801b0372056410b812f022a19742948289049e2d2440e871f07820fcc24588ef0992379c4bf428d81e60a4c4f782a300ae096c14486830e42096400d81b9049e091e47188db1d4212220dcc15901e60a4c4f782a300ae0a2411a81b904b6091c34187210c7233043cf85eb0b0228a4289861a848f015c0ac81b904b2238c00d823502d60384503844708fd06e602b8159046a05ac01e8217025e0a2423b80f3052627bc00d824f0cb212bc0dc8839175e201c24b850f145210bc1ab84c08373015c01e812f04ce213a0acc0f3037234340ac41b9905a03cc14989ef0546006c29480570512003412b825b04b206e452a87210ada105c608879f14522ccc19980930fce1d420dcc05704b2096c079829313de0a8c14486830ad620741e083f307ce10a44778bb3150e24420b9c5130d050566079801b0512015c0ac884f04ce20e41278355175e2954403415981e6006c1448057049e0994134803d04c2238c47381b9117a04540998b3513de236c15186811b6223aa079c01b0a52015c1278289050209f41468a3f01e604bc099813706de19640548477085e05cc0ac824704ca09a413088eb11ce36c445e4247909e0ebc06e417380ae0a040798289026e11dc13e812f0cb20454148826f0936190401e884d09ee201a0acc173198103ce1408a3f03720dd407981590bc905ce4bc856c82b3015c1ad83e707e60f0414488ef11a61d5c5ca88eb0f3623b2079c37507ce0fcc51483c1050228fc0b4805703720a3413e8289084e0d5c47788d30eae2e5447580f30aa6236c6ea817280370564123801b0532215458b88e081e71584079429982b2006c5058a3f00ae0a24020803d007206e43208133026e27bc0548477054621ec1b78aa10c1a15b44bc82988037091c02b828909c60acc00d8265007a06e408a813313de0a8c13788e309ee236a123c057048e28dc4f7829387e20de200dc2e10ace0acc149828909c6015c257884d085a0d14146830b00362a2450c8672885b0acc1708567054609bc149828909c6213440384f7022a06e461784c285c30acc149828909c6282c51f821719fa04544f78a370546201c426826f09ed0ace14484e308ee0a4c5058a3f0ad22a3c67e8a1713de28da0acc28900ae19741488159104e1a0433f847705320acc2b48d0705c2125c2768217022a10b46188441109a006c41785c5156911063a78057049e0a2412b881d07820f9c220848b11d61a9446784c98daa1502245c993131e2ec4486444194f6264c52d898e885b0a2441384770ad2125c2878b3685c319fc223874f0512015c1278a1b11cd0ace144805702b2209c340867f05320a444b5897312de0acc02b824f051229ec3528975118e122c12b83b3120e2154663812f12ee35fc1b842b380ae056411a859b025e10b214cc47704ca010401e88e10ad214e41708b27092e132428d415980ae0a4415981590532015c216cd4911c10a66144812f159228341b88c2f12d628fc1e083e712ee05a44838ea10eae03cc5ca897282b30a2423a805705220a646828293085a056422084ad105e0fcc1b881330c9718943c8885e8c4b0fcc3c384370bce08d2220c28900ae096c12c86830e4223ba0acc42d05260a2423a8d050566015c0ac876b05260a2423a8d0500ae0a4414c8441046a159c1708cfd01fe189425685eb0c7221a400d4639846a33043cf8c131451189611a805705320a2412b825b0d0633043cf8a290a2612f65c3861a88833a84144442d851211d468282b300ae0994134803d0d061c8417088e31d4223ba19dcc55190a3272170c2350ace05aa159c057128e0a4c159880704ca236a159c05704b2236a149c12f01ee06e210bca0d158d06e65068a3f02c1056657188e281e728a41a18057141a28fc0798161007a32dc3cf8c1116660b840dc86e081e7015c147806914520dc202bc2b3097a09bc144833b00ae03cc4138ab112a20f0433286ac81e70cec14482b301e61a2c25e826f12fe19940ac405786760a2415980f30d1612f4137866900ae25fc0accacd0d59015e144866906760acc0ac868b052605840708169097a09f413780570bca138c2b08ab1078210b433a8216885b1ab44b9421788f211d433486ad042e22da19dc63915fd0ace31c8aff051218e402b81590bca12f413e868b052605a40b08345167210dc152867d08ea0f0407082b3085a05cc2b689470cea085c45542b38c72015c0ac85e5097a09f4345829302d205840798345086e28a42b08c111cd62ccc01b833301260ecc4c0417388ea0384216856d02e625bc33a88b3042f164c4ac853282e7256467a886681e705643458293097a09bc02b85e50c720a2419d859b06ea108c152864b01e625544cd8d6b15e903ce079864b02b21a2c19d859b06ea0f9c10b891102e6254210bc0f30526015c0ac85e5051218e425e868b02c205a419d859b06ea108c514853b04de30445998037042e0ccc6b580930766254a10bc72901e7192c02b81590bca) (q (ReplayFast.packedGroup 6 0x1c5418085f106ca0d34121420b98fe082a1b5c36b1371076e4d48275079626aa0e9cc5d079a0d9a022c2110089046e08d81d30b92076a04ac10501290e0661d88cc86f300144858c5d0f6a1f4c3ec8be30a6214cc01480d101e10dbe002805086b71e743b442978fe61ed2096c9ef052e04b2159c70f05661c321aac50d0ad6019a1a7c34f18b10d463ba877707c2173a19dc75707822e5402943198f3e10cc18c8430802714742b580a100d6004c4e5816a866735341ae431984462822185c837146a0c346c542e18cf21cca029c2850cf6014a164c79f16ad0ace05c87fa854331444d642998f2a1e846108616852709bc5378284852316f42e285a90aca1e64144c50d0c210a1e33d8b5484b7147410bc5c5125507963cd89c4839f0e5c1c741738f3e308421b41579452109c63641418ab2153209cc75d05d904be11b879d086d04761b88437028208dc0ef800b002a09b414d817d00e1040e0f28586818f176430b4057850a19ec4d6805387e228a44f78b1880831a0402040378bae167c30b401381522d2c1198ba502d2119c50a40018002031c029803700ae004c14c405780a600dc000823300d2031c6c1800911c21474473856b11b6004c0b080e119e9004e034809f00260cbc119812f00ae213c1428d5100fe040c06640378002014c1198069013e05cc06381451b060144477800911c21474473853b027223ac08e8a310a2611dc066803b12f2236c23481a5006e2c240b040378012055c01b8d6b143a213c1378d0c834b08cc03480cd02d612f40dd861a827322f4004853b0002031c4738d8311c2014c09c866b0d4a14ec3198c950c3a1b342794053818e05146c1805100a505ce06381451b06014447780010f1e23b209cc069088e113446d856b0a1e16ba081c50f02e503fe36681188197093c2e540c78c4e0c42029ce3511dd0106037856b18290006020874b00120004099811500a623bc06580a901fe031c142865708ce0dfa07fc00900a623bc2e28001022a150c39c8c670ef20f0407f40cb8012014c47785c511ce0004099812f022a032c2a18bbb0e72234c63383f901ff26b475086d51ce6236a065c0090a76032c037806308e6236c4278ea1050d032e14080090a76299c15082a3049e28c419788eb117a36c44af40539c6a014c4738009000204cc29d80c7050a047402b88eb117a19ac64a86cd0ca5031e03488e700120104000812f0a7611dc06388db1ad609bc02b82a3117a0d1c3e440c780d215a4547849d109e09f4704405391ce00240208001026604bc29d8053019601bc2b486810cf623ac71a80c7012a073c07f884f11422074009820907822b7445e40c78ad201bc06380c9092e111c22e8a1b109e093c2bc40cb801219743b588e7000204cc08a88590a76236c06588eb023a28c46b5846904de32742a385c71c6a02ac034833b05361a1c6e540cb91b6239c00087010cda1a0c45e82851c6a015e099812f00d22e5c009884e80832384000812f028a015c02880cb00820dbc08181391d210106065814500022384004805700a223bc4738115025e2074427804111d619ac53985bd0f161b3464a88bd172e09bc69682848083032c050814500022384004805700a223bc473813310b214ec08e84770cc2065c46d89790082292a081c8bd11de0004004805711ce04cc08a88590a760f0408188eb06a204744ea8663032d04e60658069028a0004470800900ae014447788e7022a04cc40e8013078222f408188eb06a2115c59a89d4820719ac352832515ba2c7453940cb8002238402b8133020602a202bc133025e0454004853b027201bc33f8905145e11dc42782690196015c15041398a7611cc46d8b351365040e0a280511aaa23ba000c37506ee0a14000861d062100061bb827d0002289c1448d8311c2164c104828504de0024470851d144e01a429d8477078206944ea841d0a6217f422384ed12f21264475865d1a6903de1c0873b070d00061bb8281003604e4000837704fa0a04427821700c6040c1fd8c8d02c1000607b80df03ce02a4206800110e5085e00488ef1776234a004c8950566158c0048475162504e647083bd11dd0026004889505262b24140813901ea085c159855d10ce0b8445040098526225409b855703de0acc2ae82c9143a002442a84ad05c217a441e825b144d002644a813705920a44031831900120c2c0f9820902c204044504319912a0a04553430b85223a9c14942e18592164c1488895056615741de81370aae0b844f188ee85c3278c57e42b385260acc0f98ea705210ace1498895026e05a40378069154e0a0414282b301510b261498895026e15845538281050a0a6457b80a90b360ace0f7847516f90a66034823302d10a4e55888948523006c46a801b051b1d2449441399ace158409b813901be35c40f3858517e629040ca42899142096e47e8eaa84931a9431940cb988a032c630424780d202a210bcaa7050204e20dcc74912a505660318d4e81e7289c3c34057850202a200dc48701e62a9c079829313de006c02b8159042e045409781b90492091c01e84ad109a379c325882e848f09240ac8217025e015c123826704d2213a123c1590492006c0dc8217025e03cc1448057049e096c52a87210a7a0994123425b82b22c9c0b5822703e6190402b8217025e092432c801b0372) (ReplayFast.packedGroup 6 0x1ade35b83808d970b343654087810e0e0215cc2b907010ce619c838081230b3404842c5859a0b12175c2eb07010ba61748380811b02341c0408b81160e02042c08507011b1e363838084db0b3413642e585ca0e02176c2ed07010efe16683be8d831b041c0426184c20e0212bc25707010cf619e838084bf097c1c043b7876e0e021d5c3ab070100962d2802489a3039458344178f86119c3b640a3872e134420b80a28e431394033425d84ba0e0238fc3c111ee27f2381c61d18e91a0e2b086148b930c5c37d432b875e0caa291c0eb159d0ec61d88df2856b0ad41c040ad815a2a4a250c0f5117d116614d829d00de1a0a171c2e30701066e3f0847100de19ec1438a8f142d05d628f85c10eaa12843ba86d917ee27a42e48bd30a36342c29185f90f6a1f343ef80290336034c3d7845902e91be63a98c468deb147c5f187dd10411b860b480d902d51b7611a86c58e060e02322c59f0bae1912356c4fd09ef1ee4415432b8f2e1ab205cc61d0daa32ec4d484f708d602e440a880b10022f84386870f09f60caa185c30b08dd1af6337844d1906121c62b4139873a04e214fc681132a093c14f46ad987e30da353ca2908610bde17b888e8c97175430a46418baa34cc2c38615044606422d4c50d0cee2c920abc15700a50c3e35886e90d32314c3c2830f0bbe02a45188c0c894b19dc49e443f86f20d9a17bc2131111085635e838080db1c5417b870c80d723b457687870e8e0c44470866100da085446a8e9f00d5085657683110e8e23843c3883b042a236c46886610ed621640cb843f11c508563c383ed11a620ec468834b14260d2418883c10d0226541b2824f04de0a7a036caed062219843a387450f061bc43668787114201b410a88d50fde08ac1da8a3a887f11d42ab81150b510856252843f11b501b645086610c3a2384471847700da2354002843f0c82222446d8a25149a0852036c8e308ee284c115834918ea236c4bc806d0a2200ec066464191a6238428e88a10782235c42c800500d62224323864103921014468834b04ea1d0c1b383790eb21d6c2c4859100c227ac55283808c83104c0008406894b1e342098c530f061bc4252874711c2001444485630aa204dc71f44a58f1a0ea41588934892f1434320443f91c201ac3c6843f11c6125c3a288e705a60e045cf88a11382164c4f18d5a892f01ac24b847908ea1e34002888911ae1624298851f11460b4c57384a50c96278c2f088a10b6a2992325c7410f0e155c1e08115026e0d9c46844a58e021a1462984a516d5125e2268310887f23843b58859092d01ae3b580051112216421f85890b3e16b42ae8a6511ba238c23b851d0a62111c03588db092f065c718406b8dd21e342bc850d092e1cc403586f5015211f4325443f887e1a463a388e0887f1a9c3cc874511ce19843b5841310b2001444486910a1a236c0cb88e30bb610fa348c00511121e643a288e70d4e1dac348847d0de21e643c187850bae283c2ae87308d4f1e6457685d70aba11fa348c66111de216430b861b0bb615e4471819711b51a2e00088d085571b7415586908cff047c666892681ab168406a43b38b02019a1a0c34107661b0461384308ceb143457746738032003c00b84448ccf001444c4665912e00144b54663946e0a2a06ac6630b5a0352331cc2d0b6222b2325c5df00cd02de3118ade815f02dc05745798ad615942bc46458a1a1e4c30844dd96561372320c47d00cd18e6473866f11b5189635b8699061e0af4203460d959e2b1401480f08b970d2c1ec8a6c8b9336a429187c68b5f11a46348c708b530f041f683670696234a2bcc8e1000a22222b6c341070115763588e9a87330e641c0455391fa06fa2a3c3ff071d0c2618487848a87148c6d48bbe8a832c84162830d0ca5149e1d983808a031874226845317bd0c2e4058be083bb331c57f41398e8a07743cd83e706e609bc6638cb111ea1d2461e81390cce2c0209cc3e715460dcc14081dd0616208c51c8b8306862e2c2178193144602f44358261027112f647682d711a5092630e85270c3a19bc31b84690cde29c46b584690cde1874322830104a20b4c12484690c3a19bc02486450c6612143ff86a912d212f4280453d8c3a012429483bd032d14e635086a91005149e3378c4e8987130c2fe44f78b82326a169c2d3089a13da261c5750bf508460ff82110f8d12f62a281d71bd90b4e30e866f009218dc319825304a20b4c35086a9091612f426188030f56149c27b851b8b1614c227bc86709e71d1c0a344e39c02244a261c21103fe01243e384c30831132629885210a3e26e2261c3031949130617f8276897b19bc30e86370c660b4c210448b927e12263a488d6890f1aa4350866f089a3104641447f925a1bb433c8a9713de1cb2231c757070a05ec61c445d8a3e163c29844578a1a118a220c32714f908562888215007625e205cc6d508d62054405844114b61c3c05c84f10f720f845e544418d3e1a9c6078c9b10350c2e18583e7150110b6468800311c510a6352870c803f1d5c00f441d97a626e2121c5bf0485105e1a189fc815b02b4438428385062c2a08dc1fd07c2046a206c39701450fee2c281e90bcd0fe638088c318350fc623a854c87df19944f64387879626321a6c1ff079a107a105c51d0cd629fc22984550416246c1e583210e1e))) (q (q (ReplayFast.packedGroup 6 0xc241a2803715fe1d2443388d311b6239c0758757156e00b42c48597014e2aec4718c9f0a2608dc09787310c2e0f04366877c805f025c5698235012e0cac23d85270d621d1c255803715fe1e642838561026e1434637806714121cc437580a9115200bc04941378e9211d409b886711a205143a4841311b61c0425e874511ce2ebc57384df859e172a09bc13709be05945c481108a0f006c0a2874911a200dc57f874908261c0445284bd11c61d5c1a5851d0e8a239c30e874289d315842ee8a9a88f71d1c3a488e1068a1e6435887690e920ec466583090b121d1419587e908c703ac29b88e7089a236a1f2c6eb07c90ec611a843886571e642d883b51b590c3e226845308aa2f02184c34516ad0a6630f86a10c6903ce0758c04812f1d2404b803715fe1e6453284b50b5a141c5b48d790e8a139c1ce87e911ce234c1a28b570e6a1cc446d86790c7e1bfc18a8cc1199600b41b980a790b2235c46883d90696172c1578462812f1afc4504037806e1d2404b85d70ab9025e05380970f320a645bc8786814f00dc35f8097061e167c1958a64806f0c2404b80f3046a0c3c3cc803711461e6404b80a701e60a642ef8a0901521cc43c08aa081e7025c3a387990612029c61083b1053203cc2ef8a0905910ec61848799012e029c61080370e920c3c2d68a648613025c2898a130f321e1c2ef8af0858f167c53240f38532186c2ed8570814f0cdc5bf40978f3203cc1638747012e16b43a28507175211ec420830903c613a42ed86cd0dda11f4054873508ee24e432e83b10cc618743b580a710c224740cb891e814f31d433240978aaa0b1c3a380f3061e1e644288019001e005c31280a7088611142a685bd0bb6177c70f80971c2a31c42bc40978a1a0c2404b4579858e2aca184c6f106121cc22a6c47b0f322bb418785550e8e029c0078019002e1114428862501e61e0c2a686f1112e125c2d78e1488f703cc3cc847a8aab03cc3cc8554858f03cc18787990d7e0b1c44d88510bae11ea163c2c70af21afc34d80f30c1e1d1c4338ae713a9183e18786450032003c00b8625088a01022bcc6bf0d7203cc18787991c8615562eb859f08f718545b8847a858f1afc187879915da175c00c800f002e11144ee40f3861e1c0407985db0bae1d1416386bf0d8230ac00c800f002e387c31284450ad6159c70a8b2f0c1e2772163c0f30bb61d1c3a482c70ae215e446a42c7956603cc3a485db11c61d1c43380f30ad61d242de82c681e70c3c3cc8aed0cd2141c289850d0c0e1d1407985550ac227543c387830d9a1bc405481e70b0e387c3818e428c1f226472145558f32155436687828aab1e6433486070e8a2bb428684750a0e0c3c307892310a2246430e8c750aaa247a307c79915da19a428684750c0e141c18786250aaa19a43cc86070c1e1d1c1b04669908e227c3cc8aed061e22940028ccb0ad6158411989d50c2e00dc2d688970b5f19a42d787451c8522963a38866913f0c3c44f859f114716b4450c019001e005c4f3489f8f3211ec30b489b8b3e16b4428430f8f320c3a331c663123122662268248912f167c2d68e1e90831e6435f85ad0e622ea418484e881ab066406a47df88ea155a2e7c32f04c20b8a084c1090fd105de1a585cf10661f7c40181770d1e210244aca091981121e2438c8a9127038407e8ab90fd1224607080fd159e164c3f4488f98e62bfa446c6cd136908a611487e8910b01a43708d92910302ac4fe487f8672149c21c48798c363674033487799c627420a7c9d1029d21ce1068ce302a5192e2cf864a90e3102c3f448438ac6210a434c56b00de33f400945ab8b561fa242ac22f0fd1214e47786b511a5213634083888ff31e7c3fc83188f4f18d4319825304a21e9a424c66b157e2dcc6d948438cf601bc14387e1142d20fe0808e508487090c4dc483d8eb221da31bc7370eb632bc31b483b879a27aa41cc5bf182d1fa63f488a08027004c05448378f3e19d2418c31708f920be30d86170baa15c2416c4750a311fe64fe82370ff120ae1cb8b1e904f227400289748cc7224c00289468547198c151462580321892411c52101ce14ca40bc5f30e2901160228bd7123631fa1d8c3b112dd140622a8500809f2f5c31d8a030c6e1a8c02786210991199e22a80ed1405189600b800f13c2214a2d7c61d0b5d0ec6333892287030ec41c044a189420e021a0c34107010b363128380825b0b34096415982b20e022a0c2cd0a81069616681a4823b0b3408e481593920e02008c01107010cfe19f838090232a341c0480d984e0e02403c997070120165a283809003293c1c0432f865e0e023ffcb990701043e166810e8ffb2cf41c047f7929e0e023fac98b07011fbe472838086fb0df41c0426b859a09aa3f3c2cd1b791f966e7838084c7098c1c0406180c20e023eecd9707011f4e6d58380860f0c1c1c043a7874e0e02205c40b07011f4645f83808f9b37441c046c38d860e023d6c7ad07011f261668890831f0b340c747c597260e023e1cb0307011eee1668c7c8f4731941c047a191b20e02198c3310701139e27383808ef70b34590476f96c60e023b6ca9f07011d8652883808ea329241c0473f94420e02395ca2b07011ca64658380810302041c0407f80fe0e0215bc2b707010b7e16f838081270b3404942bd857a0e0215dc2bb0701) (ReplayFast.packedGroup 6 0x107c1a68c950e2a17cc4f686cd159e1c1c13f865a80fb23b443380051112014457f8065004a2934531801d07520e3c40c884f08160b0c46f8a65038e038403e8082811302c45a5866d11b5020e433800500a22bfc47388ed0ed21e3405886a50cda19ac46d8d150a0a2f3a03ec07d10ce23b41d4800511122934012838f003a206442782c311be071c0708bd314c6299420588e710b2235c34d86bf1a8202c4192866d11b6000469c8985069a0fba03ec86711da0ea40028889149a00941c7801d00a22bfc40c884f0586237c0e380e114c62994032809f11ce179c4718abb140e236c223850509b61d743c340738d9e1b5c4a24065815228947134025803a219c00288ed00ca009404f817f0e8a38840288a2515fd01964338005075202843a2805115fe289402fc38f10320afc427402591da1d1405480bf010602044338005111223b41d4805111ce2bfc02f8a650562351c012818711c60f0407088fd072a2b3c55d824b11b6019405883250d4a19ac40b841e80cb1e3414f405f90ce00140288aff003a02a4041846511ce030405d80bf01022224526807311da0ea403e80b100be220c1c7839511a20f040c181b1109e08e4032405f90ce001444482c311fa017a03ec4b10f1a15746db40658d0a219c47680051112216446b8325140a19b4335841f0e1e1c5446d86cd0be617c434c806511c62b1404e845504161eac0ed821080cb158c0b1875d0a961e0a02fc4b110ce00140288aff11ce007447683a90332222442c88d7054e1a5c161884f019e261c0c185e711c61f9c3c1851d0b121e34299853108f602c401487d5064a1a943d8825105b100764338005111223b41d480fb004a0074044807d14ca1d140288aff144a38841c7817f15f500764768867000a0074021c1d515fd00764338005111203ec47683a905aa0094006801d038e1d141128a4d11ce28941c7877b05821e14532878d016219b433588db00ca116c021824f17ae00041b08d38803b23b41d482d5001a0074441877b0ebe358200ec8ed07520b54006801d071e1dec3af8784803b23444768e5b0b12219c002888901f60ea46eb82d5004a00740cc83c1144a017c1348043088e14dc56285310e8214840e9836701e2117c094426990ce0014444805f11a21a14006800b11da093c32c826911ce0d8409080b111b61e342ae8a310afd0d8642c88d7064a1a944e7866b0e2a2a1431d88db09da082c33d870709310b561d48867000a222407d80870e8a375c0288aff056a293416a8e5b0d6e0d8223dc8890fd2033c4c3860d11c50e861d087e8856b0ad42a343b183da05a21c0c79315fd0d8e2ed8afe86c30cbc3e9419b8ad2066a1a9c3450f3e0ec2195c0f51c950c4e05589fd07021fa42c98c1e82eb162c0ba42e387560ce417142af8f6a27ac3d782af06a62f22175c38f05d60b9405f8a248613200419c86c904b90b5e0e387e885971bbc1898654855b13dc27f422f8d4235720f2ca290846144c39a413d8abe1754033411d8a22395206ac52b0d762662063c5a50fd1029e06a87e881230e5c3fc40378e520ce416582e28067209c494402f8baa1a0a003c0c7199600bc3cc859f014e1d243a3874501221fa40878007006615c42398037027a0e744fe87690d360e442c286110e4a1c6c32881a7023a238201bc747000e031c0198571014e00dc3cc809f0a2608dc43c41918dde1cb209fcaf9184104f60198747006e2bfc003802f0b3e029c3a480910fd2139c3a28573032100ce00380c7005e167c3a487470e8a17542c3803309da04f44ef855708ce04fa09ec0a7027200cc053813d0e4e00bc2cf80910f323044320413d800e031c048802f0baa167c2c38799014e1da41ce813d08ce00cc27687490e8e1d1409fc63911c2239c5c688da827b155c09e89de806700cc3cc8007005e167c3a380c7105e07cc2ea80910fd2332c33c8749021e053408a84908067029c3cc8007005e167c3a380c7105e30842ea8587164a11d40198dee823b239c6d988da800f00bc2cf87990a1a001c2ea8c24800f001c28680c7005e1e642cf80a70e92139c3a28037068a1a0465b8b0502ae0794140811c800f1d243a388e10a1a00bc3cc859f0e921d1c0638ccb01221fa40878ad511a2047c0a681f3000e185a087c0eb11c1024601b80c7005e1e642cf80a70e921d1c27384a9076a08bc3b4813f0a1a185c2ec8585141202440e081c3086a043c65b8b64827f1e64017859f014e0ed41178769018e1d1c27384a9006e20bc2898727012210d42c28187030206145148361082204fc4168556818f029c11a82ad076a031a156c2ad0fd1031e053802f0b3e1e643b4843914121c9c06342ad805e1e642cf80a70e9200dc15685610cea05143a384e708261d142b98aff0e020b5c0c842ad8f3200bc2cf80a7046a18542ec8a0907621e64017859f0e8a029c27387490e8e08d433a864b0c2a12a430d85130b0a02443f480370ae62bfc1ce819191ae2164473886711a6238c46d87570a3a113429a80ef01ce21d43db8d6319161a844104091876a070c1b18090827b155c6b8813d032104be15682af1371029e3a480370e8a1d1c097402f8e8e1d24433802f0e8a00dc053413784a63202097c867014f2bfc1b788d4812f11f42b08a3c805f025c358832b0fd211ec1ce8527005e332c3a287470f32)) (q (ReplayFast.packedGroup 6 0x116e2b18476871f02040e142bd8b7a04544ad41238cee048a0c9c2bd09621f741c781e7032510fe18d8d0e884f1b342de836e883f07b41d2441183061f72205c46f14e110160f58550811b023417644038a3a290c2a2440186de17241b043ff85aa0d821fec0fd076e1f921cfc39f02fe0e421fbca3119b10fd633c865087e70afc1a643ef8d9a1c0c15843a386de2dc41b08615057e0e8a0ccc1990b710efe0cc83be82170664085411183320442049c1990125023e0cc808e832706640c9419583320652086c199021906fe0df87e88387070c3f441c5838a1fa20e0c1c10fd10ede1db87e887770eec3f443ed8b621fa21edc5a10fd1086e10d87e8810302043f441b7836e1fa20ddc1bb0fd1021e04387e8820f041c3f441bd837a1fa2115c22b0fd1089611287e8844f089c3f4439b87361fa21dac3b50fd10eb61d687e881fb03f43f4408d811a1fa21e3c5b50fd1061e0c387e8836b06d43f441b383661fa20c0c1810fd105fe0bf87e8830b06143f4418383061fa21dec76b0bd90ea63b58410874b1dac2f440a58ed602921c6c76b0df90e1e3b585ea86f31e2c57f436f8f062bfa1b0c78715fd0d363c28afe868f1e2457f43418bbe2bfa194c79715fd0c863798afe85f30ffc57f42f388022bfa175c3f715fd0b8e1fa8afe85b3100c57f42d5880a2bfa166c5e115fd0b2637b8afe85870fb457f42c187e62bfa15fc6f115fd0ad63748afe85631bb457f42ab8efe2bfa153c78115fd0a7e3ca8afe852b1e4457f401388fa004a138c73d17bd09a662084c884af3064003402b8c3a00aa096c12d067108be2558814845b25c443141e5884e07920d6c01b035900a62c98028804b0d2c01242118eb208ba0ffc67115c9076e31182aa83ab1e6c1a041d38ad6125a0e3c51f0a3506c62c98d9482af0fcc0ab41a980462fa20c6c69f09a506263a489c682c7097c1714129868e213207dc345059103562b583da81a319e451940cb941e2032060c3470afd02fe31380d481770eac40240b58d622b6204fc2f91cd102761b78866811703042664089877a219a042c07f1251020e1dd84150fd212fc6b188d306960f0c41e841b13d606743ad850880ff001c058407d8c3a1a941928adb15ce18cc38a81f708a61ab2035c6cd00cb2e3c57f40618bae2bfa02fc747002101463c78afe808706a40d78077187100a60758203035d00961e183648023219c00288ed0022234c01285bd005202c4032804280530014444800111a20f0c1a5836506ce37643b8802905e6246c1c38cb28053075c42c88d7000a0de42c585910bde1d1420f88e706521f2c4f587db17c620f2012c05111da00444698867000a222400088d11bb20f0c1a5836506ce216446b885300be02c46058029064224841bc858b0e8a239c01281ff00c2187c4f5406183fe2f544f5875918b5017e6ec87e907861b04030878d08fe162413a837880530014444800111a20f0c20f834b06ce376442c88d718161dc4014897d00be0de2014c771000a222400088d10786107c03e834b06ca0d9c42c88d7070e09c4389870f0e8a17cc03588e70dea14cc298802901a218a431886370e8501f60ff83c7083d01ae34e8e3080bf17cc5d587130d0e1c52028c8670022234c61988ed000a222442c88d700a2162c2c8874511ce00044688e0106960f0c4e683a506ce20f43ec8be280a3234c0028889004a0824000885911a238041a583c3063a10fa012c00511123264345401190ce23b400280110fd227942de8dd500a22bfc0128ad1064a0194058402590ce00443f48593082623b44f285bd000a37540288aff082a01940588d9511b60824473866b00be027c2fe84ed111200943af875d008a01ac1e083fd0efe107c166831b0e1601f45328587071a21ac12b82ea80fb021426d80cb05d901ae20a80650f5a0e441c7878b109e21ac15e80b50fc22994471808516c2136a022c09f065e01f2012c8ed10ce00443f489e50b7a00146ea805115fe1054032805f013e009410487870f060f041fe841f11a20c6c03588070fee0114363876314ca161c1c6886b00fe173a022c86700221fa42c988ed13ca16f40028dd500a22bfc20a80650162365446d80250f0601ac33d87f71112017c04f8b4b0412268c473866b0bfa13b442c88d70ed201f442784cf0fc21264471864f16ba011203ec07f04c20bb2035c9d90df630d43b440658f1a01aa02fc8ed082a219c0028dd500a22bfc02f878d0459017e476841510ce00146ea805115fe28943d68025015200443f48593041217f427689e50b7a02c46ca88db071e0e443c382bd031206344278a6501161b1c22d875f09b50096476841510ce00146ea8051003b0ad457f401191da1d1400e8867000a222447683a900a22bfc008802507fe017a008c40b0022213a012c867000a014457f807d07fa23441e088ed1112019404f8025149a298c473801d0752020c2328a65017602fc3588089013902fe433800500a22bfc34c89250d9a1ba447a8c95016102ee1c682c30aa502763428025003a219c47683a910b2235c34d86b110ba1a540588183064a19b4335841f109e236c38a85f3047213b427880cd06c2093c129824d099209bc13f82950c5a2d6c324408390ce00144448a4d11ce23b442c88d70b6a397c07088fd17a6020c34d86bf1b6a02c446d83250cd6) (ReplayFast.packedGroup 6 0x167402080070112050449440b58b3a0104003813d12ea02d40a0c15d11d904f62ce800712ea010400380b5021b08740cc4041800e0e040a08041057e062c2c0859d03a6209c1c08041057e05040c5858103a60f6c2ce80190a1a2354086813d10ce162447185231111062e02080190d2613545324041870207c40a0850d0702062c3998041069228240da8341068d01061c08191028214341c0873308ee0104003850d07020fdc1a08347141e019c2b2803283171a040a0410d98420b8c086414182821abc26a818b000e30b20c5c21d0b02062a10ec007003223b20a0c0070b121a6c0a0821592a626444ba866f089a318a0f8c36306dd05062ce86c3000e264400384d50d961a1434983810d36001c380887d127e254c0c884750c3a05044c08d6b08d231d453d823b06021b8c12988450fe61ebc13b8525189905061b1814082bf0e040c8410d8f3e180c0868c2082bb27dc3a6815d0d36001c0af899082bb19e40ae41a7913a26444a980eb1b6905763a7879f00321354003834503aa1ccc2dd860b096208743d140b585ee0014494401989aa1a4c003821d003202d41d58cb6816b1d3c0ae8215016a001c38c869b13ee027415f82b113221b0c2c081d302bf2b9c4a9415d800e24a205ac0070d26135405a40198e3a1a4c38b84d5000e0064052831504ae02d605a859d0065006638e86930e2e13540038019062a029200cc71d0d261c5c26a8007003202960f8829c803309bc23e86dd042a1c6c34987190e2e135400381f10e560c1c03480a902be0d7431780190bfe07b40b24019800e1c6c38c86cd09aa019c0ae80190782029415881a70c8e18744d588fa82bf041407e815f076616ea12bcc210d8908763a686ca83e3099c365825e83ab21541d68438836b0bac17180a883331a04286879f13e1002e0058063053600f40b581610ac2050a0c8c67906de0d3430081ef17f5062e1c0836e823b19e4142829c821b0afc1a3410393ee23b205ac62510a1006603381f10ace06d42c185ba802b1e6c00782b1069a0bac50482e301520e241b78015059a11cc1fa40158f36003c158834d05d6282417180a9002a2b4c33983f4802b1afc2858730801f1e6c0ea8677023a003c3b289f8801f006408e83af03aa001c37386ef016a144428180a9001e11c4339864f1746040c1bd842c801f02d437781d50a2202a428186e7023a0ebc0038015001e062c2f1810c8317006437781d5016a144405485030dce00540078103023a0ebc0038557021b2c14216410383da040a00ac019016a1bbc0ea851101521c8c28186e70e8a04741d783b50a4e19dc3a38015021a005c0c5858703da037a086c1d50cee04741d786e7016a140c53284ad04fe195a00ac10d022200541368d2a816b02d43b2811c816b1e6c24b4019823a075433b879b0ece02d400c8496816b0cdc0c8401989da001c0ea81990b46107c2d9811d0b12149c1ce8019058a02d470f82910be900660cc85a30b662b4c00c419983aa08740038677023a0ed423881990ac60ebc12b888883332d1c5a1819884af04741da800704061d9c2c4879b092e13b42fe421d823a0ebc0ea8b05085a001a08ec1d5043a19dc3cd8257023a1da42c18305068a1cb421c84310dde078451483a884af095c0ea879b068a10e421881e10cee1114399848f01a2110a222c6ef0c9e2aa405444438a221c9c50f80a884af075433b86510dde095c51f879b1ad1095e0ea86770ca21bbc32b879b068a095c1478a1f1495095e3a3800703aa19dc3cd8745043a12a432882570e3600d42b7865709621b043dd89b1068a1bbc366857308f21c0424c8d410076002c54a85570b7a16142f18395015202ac06681f30fe21dd42fd84b90ea62ef212bc21d0f36001c2668769092e162427682570bf900d624a80350939095e1018cca843b075433b879b088a110c10e89d708950876222874703aa19dc3cd84650c9e384c33986b1016a047410e82570a8215b2232c4450886075433b879b1262112e2258016888b07543cd867708ca12944988444894b19dc125864f016a384c00c446583aa19dc32881d50f361b9c222c44b0031110e3a381d50f3619dc221844512621192222c6770f3611142888503001e1b9c35880b504ae1cb418682c50ad9111633b879b153211140074465801e112e28184458d7e125a221c1d50f3612bc2228443094e112c25286ef136225e41a2884301522a542ab81ef03c610d2225c44b000d107e2ad841f16e9112e70f8003136223e20eac74703a901e6354859500f2112c262425b868a12d20eac1d5000e270c3cd886708ca1d143a488e71572133434d8db483ab219c4e184650e8a07543a4863883ab001c2b9879b0e02075426687490d3630a442c88d7089a19e431d8c570c66009c39b873d04b614c42c88bab161a206c3e080e5101611bc73041d5800e1e6c2c98c410e92216447383450242121c127852703aa10e2266c3b50999133e23f8b6c899b031c3b444c9830e2a8a25ac22708711196569874908c9125e33c8aae88cb1d142324491876a0f1c3b4447f8b12164c23dc3b50ed11196003885911ae238453288db11ce157425a84650a4e0ed42c986bc88cb12d43cd87690b12135c1e381210d7a093c2b682ec88131f1c4f5853918ad0e2633b838887171d5c1c584090ef1117e2ac83630aa1)))) (q (q (ReplayFast.packedGroup 6 0x19ac0cb42d1800e01441b1856104aa07c41b085ad062e13e44dd8720856f0d8c0f882b706c10b36037856b0cf6210c238893d054a20fc0e984ea858b0d8c0f88361062e13e420381eb0b350a06423892882bb0a040ae4229845203f413c404180821b0c030861084ab01441b181f10c2a20c41b040d18b120342013c44d0cde36d431d863318ae009c31087a90fd6095215bc31705e602a2148c2f907e50a1e14f8389017d08961f38399044a1e82141c27d027f0b0409f427d85820552109c3290425072e0e588e6807b020411583c7011a00f416b41c38d2624f2046c6c7011906ee0c3838f038627f416f8392836f167c11a802e836715b43e282e505da0adc0db81bb0366020404380a9086a2d44257427b87da11ea136ca0908c107261a5806f1a5614fc4f7842b04de07240b08115165a0db41ea8a4284cf0d140ea4263853e0eb4113843308720bac50442259af63082110c2c1135905fe182817f0151087608f836884270ac43998513017d08163ff821b04560cc43534201845602a20f6c237191d06f61a181b4835f0f041b0415b82b617420aec2d906e5023e1e0834c80730ba41728039011d055621b89ef06820d820a1c9e90a850416160834c8203080c2fc40bf836a0572044c08902aa2662044c089125203d4080885f020a25d407e80e1035e02fc4c0851d159e14d42c484470282254c55d83108283260411a8141003615ac037859b022a050c59681ed08ce184c30a849b09da0ca433d86d508520c420d7c141047224fc43e859313fe2b3c4c08bd30a66208c60f81af12a60a1c2808310835f164c56584f50892113c0fc89b917e21a7c38640bf811224a407a80dd020a040442f80fd02aa02c405f81358ac208d4037859b050e04d43a689ef08b209ec054850f0f4a024c01d84d70a96184a0aac08912520d140aa40bf820a25d44a980e1009a0c42044c0fd020a022407a80dd12ea040442f80e110fa06bc05f81bd11fe02c40a0832508420814723874d132201f4352827f1b6a14fc4a941d38ac20d042a741bd820a25d407e80e1070205545188335068208840e98953062224fc43e8487089a162429a86150a3a15844c0415581ea0374082897501fa038449f887d16721d344a98991090e1134337858f140614d429081371b6902fe50e827d103a05541e080bf053506be0828975035e23fc448800882670d740998913037a0e820adc15b044a2bda099c20111fe0c4433082d312a60c440a28213082601bc1078421083207cc1e0816106e604cc149817d0d9a18641a6420f86360c9459c8998840300947008e0504de0c6c4cc829d167219f44a982d3132106f6104874d13220b4c56d842112a6266418d8b38835f21f4070810501fa25d410485930836326421083cd07960c8c3e584e10a661f8c2be41ab81fa0d720b3c74f12ea1984037893f10fa093c06e825f14f60a6407a86a9139a06ac0b0816703e6158c41c89808357045409889810b7e29ca0d2c77b06f106460a3882680f313bc03c418b86c60d820afc46b04310576158829f06990506335820e827b0a0c51f4123824623b43a3809c82471d3c04e410d84b23872069c2350f3e0254003834506a6006c21b80d311d219f42898607196a1c140da89fd062e0ea40f58165037a1d2c22b863d04c6099c1df40d3800e264404a80fb12a6162406985670ac225d436f898081a7001c4c8809501f604f408680d3024504f611a879f068a10dc09e81ef080904f600d82350f3e0d1421b809501f604f4300851301520c5c39683f10cf104f644a8a09046a1e7c04a80670e620d8c18b80a90752069419f410d846a1e7c5048437021a025403387310b020e1c153410d941202543cf8235086e144c05483170e5a001c21c85890cfa0434091c6dd11d904364c88953127e21f4476874f075a121c4ba40d3846a1e7c1a28437000e0d4c04a80fb12a607bc1f581eb02ca03840de83bf0e9e25d42a880b595762602053c007012a14a4053856b01f600ca053c0070a52029c25584b10b76143405a8627012a1a04086847701f6001c4948033013a08a41c0836300cd029e294850d016a001c3138589014e034c366821908ce048c340810c824715ac2af889d0a462602086cb430069034e04a80d3070214345bb40d38a52189c0038095013a03ec49440b5800e189c49f887d012a162405a897501a60ac4373809d1252029c24380fb12a5034e00380b512ea189c49f887d012a1624069809d12521e7c0918953042a19bc22685310a6e147c29081370a59034e00380b512ea02542c483810246254c22680d1958a07c44c040b5800e169c2ce8c2d0dce057c00385a70b3a30b43738095016a24a433c8cb4816b001c2d3859d185a1b9c33c8c8711fe0f3c05a80bf8636106205ac0950e5a182439740958b12001c380869b09aa010405a887d127e02fc61686c313220434494809d0b56025417b820101a2321c43688fe81a329ec20d842104a2094c1e883d306460b443da81ab035e034c3d7409581a2001c34d8041016a1c0405f8991021a24a404e86810aca1434037849f088e02543308ac2812b001c04a88ec821b0434068c007016a1c0405f869b0b1208540038146812b01bc04a80d108f902d602080070b3a022405a879f125102d605a80410b3a02242c08007125204f411a8354827b) (q (ReplayFast.packedGroup 6 0x72c49f887d0e0219ac30c81b113ca17f44a985bd0026376447f800914f226842e3807307fe0a4c19784588027097c16f8913077206241ae80f503261002006c83512b5002e0c381c48003072c00083290026001c0588083075e002c293839d11a61a9400681f3184204fc212842b0316023c46888e3069629ec08f821d049e09bc033400d80261d1c0008013003a002c00681ca803b0ca413e400d8652055400380b10106149c352839d076a0ebc19483c1036a02241b188d710b2219c645804511b5002e00987470002004c6658329046a05540098001199608d400d8083076a0ebc19482eb05c6108c00e81b706c615845a7809703e2317c0888a65001a002c1458320803b00041948013000e014404183af05d6332c00d83b5016208d443f804111c6072c43386a510b2007446d4083865207b40da8082811f0b241a640838652020c1a6408991a623441e488e280a30b640e5401380020ca414181cb00020ca447f80510112023c04f889d0026062c4c04013865223b461b811f01a20d1c00981f3184210ac16482bf062a02c43528a7b049e019e42b815080270ca4476811f01a20d1c366843706360d14058866b0d4a1c4427680670c2e162429189750aca169c2ce8953002630b2068c5bd14e627da04fc329046a0552047c32910aa10cc1d688ec8113014400083290ffa23b2028c1cb000223fc19483c105860bac0da891313de07b41a58051013e23b41d5808906c6023c44e8367022a045c22f897501e60114049c89d12ea03ac49f887d0396254c0d381371011023e47f80690ac2310a044c329036a07b41d5809f05d627bc02888ff0586244c1a5823707822604570807b00d20104442808912a625d4047809301a2144c05840d1930221f4352819706de3734127829b0c9a0a92049c2370f4a185c0d684d70125023e4c0897507560bac4f78051036a08dc43e8329054e1814047873101621a9400e409f86520bac4f781d511d901463358051016100ee19c803a811f27bc59981ad09b2024a044c2370ace2212009cd8f0025020e2198431044613aa030c383070a0aa404f816f052d014632e8661042501162af8b7a807721545d0843480270c841a6400180021d1c0a380018026072c0008281000e02c4028866b192a1b34192808f08310076226851d157611746b18c7a8003004c1408867000a332c00e87490001007600982810396219c0028ccb003a01442b0836303e20d8418b847d00ce13b43668007016219ac386869b0076035415b82c4807701442b0836303e20d8418b847d00ce09542d6859f169e001c16884e5082a1d244008045109d00760098d390502219c0098005199601843a4828110ce00140098ccb0396001c0588ad51d0202244e1856b0a3a358c02888d7003a035472384bf00761054469834b07862ab441e841b13d606743ad8a52807701441b7836107820c5c20c847d063618542d682c70ec61a5c01c401d91ae004c0e5828110ce001c058800519962b547408089138614746b185bd0682329c539832f08ce049401d82ef0106007446984bf06960f0c41e8a43125e27ac0778576807701bc2b5847d0152143c5d2803b16650226335844d12060be4210843d08761c2c2424061800e01441dd83fd07da1da435b86c700c2299203ec273137101860308587030e06041b7836108020b2420340138502219c002807b0026219c14081cb033e14ec1b1856100122d3c43e88ff0112254c06880b10cd623b406e8229059a391c25f807c81a30e040538288811314ec00488ff127e21f42b08363089a23b4044809705de068c0588381057e03441d141a38cde0014352832515b6267c64583cd09b9067e0e582811302067c0ae80ff067e254a07fc479089a11cc12482851362196c07f80b0833f23fc4768089033e254c2b5806f04f233e40f9847d15b602c41c0850d057e0fda0cfc98108f211342398249033e02c41f783f4833f24fc43e86a51c0a322c42483a11225039e15882e0808301bc2b58cab0b35004e1408867000a01ec0e58281002614ec433800911fe01041c080b105ee23b412f80e712a601bc19b83630ac22d3c317801d100a13a423e80a910be143c15c880110de184a073c87d0a76002447f893f089a322c22e869d0d46200c25f8e470f8e07dc1e6841a808315841b1819f016201040f880e7057e0ac4054847503a5067e29d800911fe0d8c17b88ed04be06bc0cf895300de035415b8336833f21f429d800911fe24fc2268c8b08ba1a743518803097e391c20d81f70f8d039e1198c128027219c002819f070202c403d8013001214743358e81127e00041fe815d1ac6039a009c87d127e260447f88ed04be0ff417c895300de0cdc317801d06ba201400980f510be0bcc3d6419f90ce001403d8867066a002419e82e9127e21f4004851d0cd6358c000815d01cf0cfc0dc844d191614f455d845d0a621a740c489ad01ce03bc0cf89b912260f040d1823d01ed0cfe23e886900110cf61fe8000866b260447f833505d302c41748041867a15ac286804116ad0cd617b893f10fa23b412f82f9037201bc19a83379226380421f8024866b18bc00e801306820bcc1b042f99c8e12fc28e8d63089a322c481845d0d3a20ec20d42f787fa23b2174c9530cde0fbc29e87f5111e1b0a16fc3b703550b6633580b0832f) (ReplayFast.packedGroup 6 0x10dc28b826b05d6245c593836f0a92179a020c29500de066c05981b5011e0d8451f83b1015100a60e580f300f201040028001005202c4060803390fa227449f80770065030600081cb000a010403c80f3005202c4021c3ad0d4a198430e887d113a24fc53d824f04a2094c1ae844101c2042407c89751092254c4b28da11352221c04b4029853e03fc44e804311fe00a4082891280870d1414f82c106ea057421b81df0152027c060869b0085027e4a98077822627da021cdcb02f900a614f80ff113a24fc43e89f707ae164c0758029013e14dc03b8a7b04a2010a07fc3ad01fe0d0c4f781b5043610ca082c2c3081903fe1d680b7886202dc21c40f38e9201e205bc22b036901e603c88ec8113164c0758823083901e600281cb052a198403c82c1020a1b34149837280f3000402081cb000a01e4444820311a2022405b88d3058637c43a3816d10ce043c27040b791ae0f5c348809f8406164c089832d01d627fc079815308aa14e4004408983960004002804100f22344444820311ae216453d825104a61d1c433810f0b26044c196882317a6054c0fa80758f560022021c2030b2600a4075845301e6010c575807503b60aba03cc6610c3a0ed442c88d711120774468807901621a9469b8441005609443a3886715ce022203cc345013e01e405b88d2813f0a543a38867068a235c42c869b08fe027c574868111b62ebc22681c7026d02de14a83b50e8e219c1a2866103ba234446b88590c3a29ec3198ae704a2094c223845311b61a0404f855d0ae602dc1a68129036902de30e86cd0e36086410884671372126402a84d0813f0a5424884cd0e5a0ad45324079853e0b0c1cd8291086a0d840f182008083072c04f8079016e02c4352804115ce27d206ac3ad0355010604f804112a502de00281cb013e01e4020800104c6254c43e893f00ca27da04fc74900f1017e02f8431043e10ca03cc8ed000a072c020800100d6236c42c88d700ca1a4202fc2eb04da06d2020c47903960014000801b00be01e4058809f0e9201044fa4045822a0112020c65f0d4a18742c98a7b04a2094c43e893f11fe318c4d4882308a6307c3d5880f0f8e1a3402085c308d60daa04fc8ed000a006c0e5800100f202c4468805f052a02b4469834b013e1a42059c01b0462221204fc8d710b2197c352861d0b2629ec128825318c602dc280882308a636644dc407983960014037801b068a0a7c3408b390546093c15f8d9b0e59017e037801b044e017c05886a500d623b41d68dcb035501ae1138295076a10cc0de84b480bf0d1414f868100be10da032c593090d00960708593008218d401289a1161900ce30e866b0d4a080c53d82510c66268c22080330f4e06a40718152806714045db40098f7a20cc02e85d3016617da002c005051a0022012c1f3040e06840b082dd05b60454178840280132354002c009000a00041048adb0066000400480050412072c058802501aa254c16986790562019434d86a90d4221f449f8ad106360c74191872f138213b42fd84c303b227aa032c2d30cde0824568831d064601e44e0843b078221f444e89ad11fe0f341bc85bd0bf217ec2c689cd08120a6422880fe804b00cc00081cb004a002400282090e92019433c82b1013e01ac34d86a90d4221f449f88ff08420c6c39789cd09da130a04fc989135a057416a824680d700944fb80090002164c294802500661d2410a406585a6254a019c033004a00240028001039627dc104859315ba0f042fc806b023100ce012874900ca27dc294803280cb072c0008005001200943a480b10d0211e4104806f0e9e219c2c980650d521a8443e809f131223fc2fe842108360f34092406580de02c434082090b2604441588064824b0c7419182ac80cb27041e0806513c9027e2c9861d0cc2012462085fd190613b4223809e8223198463184470bfa13b404f40ff84a21204534815081ab1d2401240d183d607840b0409f893e116c24c405f94ba0a8a012c8ed00be0002004c009004a211a041ca690105025e4e88ca2811326a45e3808380e633343de87c700ba3122039c887029d009600487490002017c004c929032223b43a781cb0002001403980b1125223b407e8867004a23fc004853b01fe254c0378681131204cc23b826501ba056c263402581fa020c4a986810112099406e816710860ac44c086510ca6119c1378b2d004a0454489818301bd022607e835d041e0e842714083927e21f422681c701061aa435089cc810711340e3866f18c6315c2c889cc80e7001400080731252020c3a78826810737fc4444073800200140e5892911da1d3c47680fd0d4a219c336895300e623fc041813314f1020e12780dd1a6e0a1468640738cd619b44a9893f10fa03f43528e0512260e841ae824f04ca059c14c863b1086082c4c0404584de0db2008c08704c21db2002c0050e8e001402280010e920042013c44d038e318c2c8802680b3113457381c703fe1a74351805913d5019e335844d09ea071c0ff848500b211bc3e7880b17c201b2022c8470009010662e85c714e5004e2298c62800b004c49488ed000a27da00ec4f51952109c3864013828e227449480010396219c008825f05be164c00980b1060e254c2268ab901c20d7456283b90012376447f401390ce000444e89290022097c16f85930412))) (q (q (ReplayFast.packedGroup 6 0x24fc30e804900261d5c00680cf127e26e41878b1b0a3a09bc5648980809b24fc1d6835f00be244c1ae80dd03060e5418284b3155100de03a893f0396198430e80250092001400e83ad01c203e45e98037049e094c1a2804d1b4225944a98ae719ea148409b404d847224fc0e586610002187402480130236013448980590e121a843a981db10b62b9c0558082806f001407c8239039619840708bd3127e18740248baf12a600dc4b28da0806f072c0008013023600da03ac749000901ce091828c80db1ad415e89f280bf1d5c1ec8c5b1b76291c03e40598f6626e43f1817901ad01363ab834b07b2316c4f9812f071500de00081cb0532199c3d989b90fc6035c1a7875702f100960028d85000a00740008037075a03f41ae8227003636840018025130236bc06e813101be05940f381850ac60e943ef4037875a1e6c12d402586ba003c4c08daf01ba04c406f89170a32079c054401d8002048c00ac28d000b0014004c8eb000e23b2002c0010246235447588ed001200143484009839623b400480151112094c34882030b2603ac64440158002048c46a80150036234200ac001028a072c09188d511d623b400a866111ae216400484bd0eae0f641a585cb05fa36ec35a840f148e0e140bd868f04de190c0b88a5511b62f6448740098002048c46a88eb11da1e6c1da825b1112072c00380150cc21d1c470801310b20014127825104a6007446d800911a2179410d817c803b094c128844d15ce1a6c350847f04d1004e2c886a90025002600088eb11da001c3a388e111ae216400484a30eaa00362e0858b0285002600088ed000e000c0e5812311aa00543a388e10c3a235c42c8009069e1eac4dc880f0db6057a004c3b50e8e238400a88d710b21cec3a987571372234c06b871f024d00161a280010396005433080070f3629ec5d782990d361aa446d847f0d021cd439684ed0d9a17d46078218800300740048749000a00040e587d101c21d3c4ba8025113a013401b829f1332014408989530b26080c49f814d178a040408a81d7130216f42418bd3001900de12f833907561ff421c82c3036a032c05e80c302c61a5401b404d80121d24012889d003a00143e88001039603fc07c829f13320144026802311fd0136160881c80471f443a789750472038412f8339127e21f4443802304fe1ca414e80550cf62c3c03389528047221c5e984830c3a26a402c80230056199c34e802116622ed2012c001003a00243a480050fa21d3c4ba80e104be0ce40e5893f10fa0ff405d84a10b26217c11c804d053e2ae44cc805112a600944ff845508a609c4299404d86720eac3fe805f0871009633d8d2a8013360c00440238046083453480728047053408b8a690f5e21cc27d84c317c10026476802500da238400e80050a4e07740008593000a072c0048889021e080c29181130202053447182bd11b500262c982950c3a19840248c4110462224468810f0406148c0a98113176e07d44ff8bd300461d04004804d0f560d341398b9080db0074002829510fe1f0c02fc2310369009601288ec809b0f0447b81b4808b2e8419c84b48083308c2488a648053019c137888a804b001400e829517420ce405b401d8396010402680b100a201140028029003a00040128221113a23fc04f86a50882080c4d1893f10fa11e402f897500da045408f855b1301017e101859301d6148c411808f17a6221c0a9825104a601d2012c045000a00a400e81cb0082000402f80b100a20092035c06f0cf601e40b5402593ee088447f893f10fa1a942c9848718c6208c4a9844708aa114c60f89851302224456780250586073c1cb839106ba0fec12c81a4804b254c037867b10fa244c012824f03920d7202fc01d000a00a414f82b10cf20d1402f8733017e032406289bf00ed01160028029003a08840e58041000203fc14f80b100a201146d08061913a27d435283ad00c221244a940618cf611e449f887d0d4a0eb40478441049e0944129835d010603e4446831e808b001400e801b1b420eb40d5824f01fa089c07f829f0162072c020802901ba04b44fb842f139e0f0416181b50556254c4898b27122e250c1a58044809b00740028029053e0ac433c83450e6602fc06480c508720d6415240418e920076476804d11ae216401480050002072c14a801511d6014435280411112080c4d18441003a236c33d806111c201b408a806b11a20b044db406d829a054407480e300ba1e9c3de86210f5501ae08a811f0ab6238a030c2030b2603ac3448bc518c6054c276870705cd010600a88eb0d4a0a5442c801b015a2344469834b0882010427a801d0e1a01b40fc86cd0f720d3442583c10dca0d943ac806080830a5405688d30036234400a88eb0d4a236c03588e10ad20102035c8db00de0d2c46b88590b26208c631844708aa114c4c288e30a3a2b3c41e802504a2090a026c8ed0052001400081cb002a014414a83b50e8e219c00a88eb0d4a235c42c806b03ba2224468808f04a2094c059844d003a01340a481fe81671a9422088d710b2236c33d808300da0c7c27886cd06021b4c49e8dc70486238a047c6a50882344c5ee863b0c6a199c310808f063e0c0418189aa811f29a404b807306ce073429781d90bf101e667c89ef027901de014800500020a7c33c82b1068a039c26582870e5a) (ReplayFast.packedGroup 6 0x21c4489400f800200140e585270d82139c3cd800f0b121d2430e866110b2222446d83f910221b3427682190c8e324c2fe846b03e608340fe880b0bca1ed413a88d0804b0a040068953060e23b2006c5270d82003200cc1cb0cde001421d8026802709fc3a8400d89ce1e6c5a9822f008a1f0c43f8231180e00e2002c019001a00140e586a50026009443e893f13ee322c1d68848803f3734645824f01a900660158013003200944a988ff00ae007c0e5861d0002001436a870100a21a9453d8251173a18cc387870d063e09dc2298327103d00ae006802513ea00944a9893f10fa004c00c800d00020014380805103961a94019807b005619ec0168981023e2e6c0178416805b00341af80010abe00b4036824f12260e5c500835c806714a43528701046a08a42b5806f107e09e437080e11646037409a89811a2a2b3c2238589028100be2e68773165a0f7c3878327148500b600280010e0201440e586a5155600ba00cc00d0002048c00281cb00320094494895311fe015c00d803300850066006800102460014380805103961a940018013004a21f449f8953077a260400c889d0172046c220806100da080c4898d111346103465f882907820c7c37c8b3a8033003400080031302001438083bd006e028c00c8912804b1d240064013800201cc006c0010246003446a88ed0026235c42c86910f3a11e400280010e0201440e586a5089a318c2c48d15191618cc07083b510aa1cdc16b81c10116185c2de81e90ef227bc5ac401391ae2164348800500021c0402884f503961a9438686d1088237340ba8013089a36d41288253103626e424687bf01ca016a006c00d007d007e00081cb000a1c0402886a50daa187453d870f004a1c32006c0010246235446d88ed11ae00b4002870100a2072c352800d11a204e400d8c3d11a601ec1da80eb00920cec6028d1508a6206c40587f3003e2574142846d11c628541b8401f800a00040e586a514f62ec45ce82510981003629480010246235446d88ed11ae216401680050e0201440e586a5003e01ec015867b009a0944129800d11c6047c33f8b2d161e11b46718cc900b9003600280010e0201440e586a50abe11c403688d3073a24f400686cd16d21c342768034809b216446b802b000a00040e588db0e0201443528aab1a2618d4310802f11c62b8410e811f07be204c596402f8abe2532015c0050002072c38080510d4a1b5430e8a7b005626a4387870d0c66094419384b709fa2f1c04b882507c208b200fc8d50f3a236c000806f0ad608d4056816911a604541ec8019006e238c28e801e805b236c017802d000a0004380805103961a9442c88d711da234409c801b11a622243ab8bef17da11043da87f3009a09441298277173a257452188e3137a0dfa026c001000a1c0402881cb0d4a29ec31a867b12ba1cf410b88e28093001400081cb0c3e0632017c8db000200b4091802f007f360c470402f8002000c002870100a2072c35280130876110442c88e3017205d4017825104a600dc444811b0d56020a01bc9850ac6210c01f806a805f072c00286a50e020144000843b02ea11040098aab17ae2ee45f5809b179900b6000812311a9006600083d9003100963198253064e0f1200fcd2f0b9605ec2a282a9102500660028bb10001005633d855f08e228045a6835d051e27ea006c93d03862d3418a838c800f1e7c1334005816200144fb800d000a000409180850122001c3cf834503aa244c00a81450a52007c33c8019004a23fc65b89ad050a321c4b0811d084a079405280dd012a2ea409d8570804b072c4a9844d0cde03ac0a280011406137c0d3401981220d143cf850d0b52066407d8b05086e0064377861703de0ea200fc00d0002048c04280050f3e0d140ea801501d6001c0488913127e21f40e5801f11fe00944a9802d005e327c05a402f8396113405081730782072c330861d0c66286c35486a104a20b3c61c80f6804b32dc3cf834503aa03ac340815702e610dc5068a0b03e604540a5401f8396198430e852900021d5c0a2879f000e0d2c1ec8ae113021acc3a1851f012614340cc80a70abe1b343be8610802b00144fb8001001a048c042800500f60004003879f1056244c3ab823503960d4c069834500360eb441b8cc1002a19e44ed801f08e60b2c1d481eb03ce2c8c068806301be217a00fc561005e185441f85dd10be065407a8ad6802b001c3cf882b1226006c47f834b0c3a005454e8980802b034c41b800712a61e7c1a28cc1046a1584017861b175218542898c2d0bba02a4573869b07c90036058800513ee003400e80051b0a005400680050002072c1a2801b003e2d9c3a4887d127e23fc032800312a62604340806f0ac628dc1958a16803f006c1a2800103960ebc43e893f11fe01940018953130201bc59c856306ae252a00ac0010a52027400a401d81d6080c5d6400d800a27dc0128001003a00340078005075a007c6d0835d160a03744b089b1027611ca00fc0010a52003c1d6835d068a19e406e8519003e244c0c1818f10b61f2411584ab0b6e0702012c001003a0034007800513b603e2006c005003a0eb401b8dd3006e01d40e586610002187401280490026001400e83ad0cce2ebc14c8953009a36841ae80dd000a0eb4006891303062a8a006c0010396198450d8299175e)) (q (ReplayFast.packedGroup 6 0x19ac294809d11a2234c001811b11c621c400580e10906002412782611012213c05c88db01b60364462830512b60f0405585bd18ed00260e58001000e19ac002800b01c2120c19c80130a4e05d404683a70012299434d80c7030e161c43985bd1051002e19c8527001e021c1308011011a2994063800a801f21c4007884e8013149c17680810011006e00381cb0cd600040ba80130e0200141de88ff023623b401a87fd0fa2008c34d83c101c203e443986f90906164c5758bea802b234c1f387610ede37c41cf87ad099205fc0c18331109e00f4532400f83060c14040800e802701ec0008529013a0a0400d807b000214a404e82810026005400bc74910b100560098001000e00542c98c411b42000c00b87490039005e0038001039600542c98c4102ea208c00284f51572007c09080ef0c3a1b54457824080271c040038001000a0ef4476833907561f4412f87fd08722c8c1188c070026093200ac0010a520274140807b00360004294809d050200040038da1002a005c3ab8bed17de23cc20786b507b22e5436885c1199600040038003000a0ff442c801d128a007e0e580070cd6001422680270616121200bc015199600543a48859000a00543a48339044e234c1dd87a113fa01a404080cd09da00040e580070cd60f0437c83131b42005c600848317a6200c3de801d089a1234501802100b5007600080070006072c3358529013a02e4471803711b5005e1138001000e36840018005002a0eec38080e1091200740678025038216241e380c7002e007c12781ab0822234a00fc1cb0cd614b4464801e804b060c672401d844e00141dd80070e92234c47183390f4200741f489fd010e098443d8159147a02342498514803f00040e580070cd62f5c0ba80f1009e1f5422987b2803b21c44f3401997ae14b4187804e802b1c040008529013a001c0028929077a011444e400f845606fa004cba106fa05fa003c4f310ce002400084f3013a001c46a4009800e002400a80051742001c0078c3d11d9003e00280070056001c03d800f000a005447683ed10aa2e84476835b0376308a007c001039619ac0038015000a1fc4469875717da23b43ce827b00761a6c1e08b950df21de400c8c6308a6115446887571b7625c455e823f001d00660038015039600142ba859908a6250468a863301da039431088590fd9003e35a800f0af6312a003c0070039004e00081cb04de2e7413f400f94c20f5c4f986b5081e045c0bb4007802a1d2400380b1001e01ec00081cb0cd6005442a8005076e21f449f83390fa2097c21780e101f20f045f38239172a1be43bb87790fee09fc00986cd0db22fe460e8913053a196c02a87410a420f7433d846702a62d7c05781b8802b13cc433802d0e920014012802d0396007c03d80eb005e2adc0dc83ab006600b4002825f004a072c000801f00f603ac0178ab703720eac3358aeb0a6e074422a8015003223fc0fd8056805f0094002802d075600bc3a48031006702c418c8257062e0662018c01f00f600040e5866b005e163c0758025000a00b41d5825f002a345422a801911fe0894489833b054100660028339178611e400084f3013a07d40188019085e19ec6c6829d13fa09bc6dd8912802b00b4002825f004a0ce43e8801f00f603ac0e58001180219ac1d584f30d362f8417287cd1016042c06c8039085e0f0400a83770066014a00ac07b0002072c23c88ff002a1b5465d84bb08d5005647f807b000213cc33d8015082e260201cc1f31842054c18680550e5100d612f833907561ff40658438805f007c03d80eb004a001401683ab039606e4017866f101202c403f824f0f3e069c3fe869b01961b12017c1cb089a165c2c78589003e01ec0758025000a00b41d5800109e619ac5e18c0119162aec67a869b0d3a2f8439c835b101626043e883390f9a042c06c802f11fe2b244b080338daa0a4a017c80310662f0c0fa835117d61b54205402d8012072c017801f00f603ac0008aeb005a2b3c471855f126e2532017c009005a007c03d8025000a23b42938025005e30f4468402f839619ac0758001004a16241ad869b1a2a11543ce8bc308f213cc04e800503ea006401887ef078200bc33d8416806307cc610815305de21da017c0eb000230042cb858f004a0f0437c88031066300c35a8c771102234a016c02d003e118c03d402d8b12002400f807b01d600940e588db1b6a1a6c4768d7706b5007e0168025001f001400783ab0dba08d4000801b0fa2097c3d08b231a32007c4a9859b03d60c241d4401f800a003c12f83ab046a1e843e88b231a320f0419c893f10fa006c00086dd016201440e5801f0d36097417289130752092c15d8bb109d20e344af400f846a003a016c025000a00ae11a800f11d9009600084f3013a235400ec4f3000202741464019800a00040e5861d0daa26a4159400f8f3a21fa006c8670002027405880050396230c0078479001a0a0400e889d11da006408983ab0fa2097c34d80f9020e0bb4172824b010201c4394401d8396113433780050a4e1b04273879b099e16243a4824f0a6e222407580c703660102006c00503960a0400688ed11261f42007c005118602c40128281001e22744a988ed0d020eac3e8825f19e21cfc0188d8d04de007447f810d14520ccc42f401d800a000400e8dbb01f2) (ReplayFast.packedGroup 4 0xc44313800110ce1d1c0818001800e14a400680010a52027424582810006004c00081cb000e0014023804b01323a046f38cbb12ba019c432400580060d7c00980010396001c3358529013a05d40028593040603ac5db89ff183e2bac4d1874108aa27a400b8cbf0eee0f8c17f82f505f62f4438780890c620912002c0090e9200040e580070cd60014001800900162fbc3ab817506be004c0078483002a005c27d820d10e617ec0a68be10c5617143ec8010802f00040e580070cd62fbc5f681750a52027400287fb17a227aa00ac1cb0002001c335848317de2fb43ab817500060d7c0098bd71772280c5da89450fae083443985fb029a18a42e2801198b604aa007c0010396001c00280030012002c5f78757002603b4072800f0fda08ec43a8b9d0a3a019c471895d11b5003e00980e501da00043ab8007039619ac0ba801880172e843a48014801300145d080030e02001c00083bd0409000e0008529013a0a042458003002e21f2001c0130002001c00d80030b26080c0758c1f15d6268c4f48d39000e00040e5866b02ea32fc3bb8529013a00145f583df0ff62f42001c01b00121d2400081cb000e2fbc00988d10006103c6dd88e30d9a1b54014400980361d24002801b0a4e004c00081cb000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2304966 : (runProg 6 (evenMask 217) (s2304966,get4 s2304966 0) p2304966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h58 h59 h60 h62 h64 h84 h92 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2304966 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3551,(R u1 Z5 1),(R u1 Z5 1)⟩,Z770,Z1595,Z2463⟩,⟨⟨Z287,Z3937,Z287,Z287⟩,(R u84 Z948 84),Z1831,(R u84 Z2692 84)⟩,⟨⟨Z480,Z4050,Z480,Z480⟩,(R u7 Z1148 7),Z2035,Z2859⟩,⟨⟨Z629,(R Z4145 u62 62),Z629,Z629⟩,(R (R Z1468 u30 30) u157 157),(R u101 Z2304 101),Z3257⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R u1 Z38 1),(R u1 Z38 1)⟩,Z791,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z321 71),(R Z3962 u26 26),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1875 37),Z2760⟩,⟨⟨Z505,Z4072,Z505,Z505⟩,Z1191,(R u57 Z2074 57),Z2893⟩,⟨Z663,Z1532,Z2359,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z827 1),(R u37 (R u1 Z1678 1) 37),Z2606⟩,⟨⟨(R u71 Z364 71),Z4001,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1064,(R u37 Z1913 37),Z2794⟩,⟨⟨Z541,(R Z4100 u62 62),Z541,Z541⟩,Z1223,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2928 57)⟩,⟨Z701,Z1553,Z2385,Z3359⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3909,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z902 84),Z1759,(R u60 Z2649 60)⟩,⟨⟨Z440,(R Z4025 u26 26),Z440,Z440⟩,Z1119,(R u37 (R u7 Z1973 7) 37),Z2829⟩,⟨⟨(R Z593 u92 92),Z4124,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1353,Z2256,(R u122 Z3197 122)⟩,⟨(R u71 Z739 71),Z1572,Z2420,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,Z774,Z1601,Z2475⟩,⟨⟨Z291,(R Z3942 u26 26),Z291,Z291⟩,Z961,(R (R Z1842 u44 44) u164 164),(R u37 Z2708 37)⟩,⟨⟨Z485,Z4057,Z485,Z485⟩,(R u71 Z1163 71),Z2052,Z2869⟩,⟨⟨Z637,Z4149,Z637,Z637⟩,(R (R Z1472 u30 30) u157 157),Z2329,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,(R u1 Z44 1),(R u1 Z44 1)⟩,Z797,Z1641,Z2547⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3967,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1025,(R u101 Z1891 101),Z2772⟩,⟨⟨Z515,(R Z4077 u62 62),Z515,Z515⟩,Z1202,Z2117,Z2902⟩,⟨(R (R Z675 u30 30) u142 142),Z1536,Z2367,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u65 Z843 65),Z1723,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z369 71),Z4010,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1074 u69 69),(R u101 Z1933 101),Z2800⟩,⟨⟨Z557,Z4106,Z557,Z557⟩,Z1228,Z2203,(R u122 (R u121 Z2979 121) 122)⟩,⟨Z705,Z1557,Z2392,Z3385⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3921,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z906 84),Z1773,(R u60 Z2655 60)⟩,⟨⟨Z451,(R Z4029 u26 26),Z451,Z451⟩,Z1126,(R u101 (R u71 Z1999 71) 101),Z2834⟩,⟨⟨(R Z597 u92 92),Z4130,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2264,(R Z3208 u125 125)⟩,⟨(R u71 Z746 71),Z1581,Z2432,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,Z778,Z1605,Z2482⟩,⟨⟨(R Z296 u69 69),Z3947,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1000 84),Z1852,(R Z2722 u181 181)⟩,⟨⟨Z491,Z4061,Z491,Z491⟩,(R u71 Z1171 71),Z2056,(R Z2882 u184 184)⟩,⟨⟨(R Z646 u69 69),(R Z4156 u62 62),(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1496 u89 89) u125 125),Z2340,Z3294⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3746,(R u65 Z63 65),(R u65 Z63 65)⟩,Z801,(R Z1654 u92 92),Z2560⟩,⟨⟨(R u7 Z340 7),Z3972,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1044 u5 5),(R u101 Z1901 101),Z2781⟩,⟨⟨Z523,Z4087,Z523,Z523⟩,Z1210,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2909⟩,⟨Z683,Z1540,Z2371,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z871,Z1728,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z389 1),(R Z4017 u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1088,(R u101 Z1937 101),Z2808⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4110,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u57 Z1253 57),(R (R Z2219 u105 105) u123 123),(R (R u122 Z2998 122) u124 124)⟩,⟨(R u7 Z716 7),Z1562,Z2406,Z3413⟩⟩,⟨⟨⟨Z189,Z3925,Z189,Z189⟩,Z928,Z1799,(R u60 Z2664 60)⟩,⟨⟨(R Z461 u26 26),Z4034,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u7 Z1132 7),Z2025,Z2841⟩,⟨⟨Z605,Z4135,Z605,Z605⟩,(R (R Z1388 u89 89) u92 92),(R Z2273 u124 124),Z3227⟩,⟨Z754,Z1585,Z2444,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,Z785,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2486⟩,⟨⟨(R u7 Z311 7),Z3954,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u84 Z1009 84),Z1867,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z497,Z4067,Z497,Z497⟩,Z1177,Z2060,Z2887⟩,⟨⟨Z652,(R Z4163 u62 62),Z652,Z652⟩,Z1528,(R Z2353 u62 62),Z3304⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,Z811,(R Z1658 u92 92),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 Z344 7),(R Z3978 u62 62),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1054,(R u37 Z1907 37),Z2790⟩,⟨⟨Z531,Z4094,Z531,Z531⟩,(R u84 Z1219 84),(R Z2165 u105 105),(R u57 Z2924 57)⟩,⟨Z695,Z1544,Z2377,Z3328⟩⟩,⟨⟨⟨Z159,(R Z3903 u26 26),Z159,Z159⟩,(R u84 Z892 84),Z1735,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z415 65),(R Z4021 u26 26),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1099 u150 150),(R u101 Z1941 101),Z2815⟩,⟨⟨Z577,Z4115,Z577,Z577⟩,(R u122 Z1332 122),Z2250,(R u57 Z3123 57)⟩,⟨(R u7 Z725 7),Z1566,Z2412,Z3425⟩⟩,⟨⟨⟨Z267,Z3931,Z267,Z267⟩,(R Z940 u20 20),Z1818,(R u84 Z2680 84)⟩,⟨⟨Z472,Z4040,Z472,Z472⟩,(R u7 Z1141 7),Z2030,Z2853⟩,⟨⟨(R Z623 u5 5),Z4140,(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R Z1392 u92 92) u123 123),(R u37 Z2290 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z762,Z1590,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3560,(R u1 Z6 1),(R u1 Z6 1)⟩,Z771,Z1597,Z2465⟩,⟨⟨Z288,Z3938,Z288,Z288⟩,(R u84 Z950 84),Z1837,(R Z2694 u124 124)⟩,⟨⟨Z481,Z4051,Z481,Z481⟩,(R u7 Z1149 7),Z2049,Z2862⟩,⟨⟨Z631,Z4146,Z631,Z631⟩,(R (R Z1469 u30 30) u157 157),(R u101 Z2311 101),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,Z794,Z1634,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z327 71),Z3963,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R u84 Z1021 84) u92 92),(R u37 Z1885 37),Z2765⟩,⟨⟨Z509,Z4073,Z509,Z509⟩,Z1196,(R u57 Z2076 57),Z2895⟩,⟨Z665,Z1533,Z2361,(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z87,Z3820,Z87,Z87⟩,(R u1 Z830 1),(R u101 (R u65 Z1692 65) 101),Z2613⟩,⟨⟨(R u71 Z365 71),Z4002,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1067,(R u37 Z1914 37),Z2795⟩,⟨⟨Z545,Z4101,Z545,Z545⟩,(R u84 Z1225 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z702,Z1554,Z2386,Z3373⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3910,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z903 84),Z1760,Z2650⟩,⟨⟨Z441,(R Z4026 u26 26),Z441,Z441⟩,Z1123,(R u37 (R u7 Z1974 7) 37),Z2830⟩,⟨⟨Z594,Z4125,Z594,Z594⟩,Z1358,Z2258,(R u122 Z3201 122)⟩,⟨(R u71 Z740 71),Z1574,Z2421,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,Z775,Z1602,Z2476⟩,⟨⟨Z292,Z3943,Z292,Z292⟩,Z969,(R (R Z1843 u44 44) u164 164),(R u37 Z2712 37)⟩,⟨⟨Z488,Z4058,Z488,Z488⟩,(R u71 Z1165 71),Z2053,Z2875⟩,⟨⟨Z638,(R Z4151 u62 62),Z638,Z638⟩,(R Z1473 u157 157),Z2330,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R u1 Z45 1),(R u1 Z45 1)⟩,Z798,Z1646,Z2548⟩,⟨⟨Z334,Z3968,Z334,Z334⟩,Z1027,(R u101 Z1892 101),(R Z2777 u62 62)⟩,⟨⟨Z519,Z4080,Z519,Z519⟩,(R Z1203 u20 20),Z2124,Z2906⟩,⟨(R (R Z676 u30 30) u142 142),Z1537,Z2368,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u65 Z849 65),Z1724,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z370 71),Z4013,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1075 u69 69),(R u101 Z1934 101),Z2804⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4107,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,(R u57 Z1248 57),Z2214,(R u122 (R u121 Z2980 121) 122)⟩,⟨(R u7 Z710 7),Z1558,Z2394,Z3386⟩⟩,⟨⟨⟨Z185,Z3922,Z185,Z185⟩,Z907,Z1787,(R u60 Z2658 60)⟩,⟨⟨Z453,(R Z4030 u26 26),Z453,Z453⟩,Z1127,(R u101 (R u71 Z2000 71) 101),Z2836⟩,⟨⟨(R Z598 u92 92),Z4132,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2267,Z3211⟩,⟨(R u71 Z748 71),Z1582,Z2434,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,Z779,Z1606,Z2483⟩,⟨⟨(R Z298 u69 69),Z3948,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1002 84),Z1861,(R u101 Z2729 101)⟩,⟨⟨Z492,(R Z4063 u62 62),Z492,Z492⟩,(R u71 Z1172 71),Z2057,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z647 u69 69),Z4157,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1497 u125 125),Z2342,Z3298⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3752,(R u65 Z64 65),(R u65 Z64 65)⟩,Z802,(R Z1655 u92 92),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z341 7),Z3974,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1046 u5 5),(R u101 (R Z1904 u69 69) 101),Z2783⟩,⟨⟨Z525,Z4088,Z525,Z525⟩,(R u84 Z1213 84),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2910⟩,⟨Z687,Z1541,Z2372,Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3896,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z883,Z1729,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z392 1),(R Z4018 u26 26),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1089,(R u101 Z1938 101),Z2810⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4112 u62 62),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u57 Z1254 57),(R (R Z2220 u105 105) u123 123),(R u57 Z3116 57)⟩,⟨(R u7 Z720 7),Z1563,Z2408,Z3415⟩⟩,⟨⟨⟨Z247,Z3926,Z247,Z247⟩,Z932,Z1813,(R Z2670 u20 20)⟩,⟨⟨Z467,Z4036,Z467,Z467⟩,(R u7 Z1135 7),Z2026,Z2843⟩,⟨⟨Z609,Z4136,Z609,Z609⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2276,Z3231⟩,⟨Z758,Z1586,Z2450,Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3665,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z787,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2487⟩,⟨⟨(R u7 Z314 7),Z3956,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R u84 Z1017 84) u92 92),Z1868,Z2753⟩,⟨⟨Z499,Z4069,Z499,Z499⟩,Z1182,Z2061,Z2888⟩,⟨⟨Z653,Z4164,Z653,Z653⟩,Z1529,(R Z2354 u62 62),Z3305⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z814 1),(R u37 (R u1 Z1666 1) 37),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z361 71),Z3979,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1056,(R u37 Z1908 37),Z2791⟩,⟨⟨Z535,Z4095,Z535,Z535⟩,(R u84 Z1220 84),Z2170,(R u57 Z2925 57)⟩,⟨Z696,Z1545,Z2380,Z3351⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3904 u26 26),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z894 84),Z1751,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z418 65),(R Z4022 u26 26),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1101 u30 30) u150 150),Z1957,Z2817⟩,⟨⟨Z579,Z4116,Z579,Z579⟩,(R u122 Z1334 122),Z2251,(R u57 Z3124 57)⟩,⟨(R Z728 u143 143),Z1568,Z2414,Z3427⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3932,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z944 84),Z1819,(R u84 Z2683 84)⟩,⟨⟨Z477,Z4044,Z477,Z477⟩,(R u7 Z1143 7),Z2031,Z2855⟩,⟨⟨(R Z625 u5 5),Z4141,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1393 u89 89) u123 123),(R u37 Z2291 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z764,Z1591,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3610,(R u1 Z15 1),(R u1 Z15 1)⟩,Z772,Z1598,Z2466⟩,⟨⟨Z289,Z3939,Z289,Z289⟩,(R u84 Z952 84),(R (R Z1839 u44 44) u164 164),Z2700⟩,⟨⟨Z482,Z4053,Z482,Z482⟩,(R u71 Z1158 71),Z2050,Z2863⟩,⟨⟨Z632,Z4147,Z632,Z632⟩,(R (R Z1470 u30 30) u157 157),(R u101 Z2317 101),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R u1 Z42 1),(R u1 Z42 1)⟩,Z795,Z1635,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z330 71),Z3964,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R u84 Z1022 84) u92 92),(R u37 (R Z1888 u5 5) 37),Z2766⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,Z1197,(R u57 Z2080 57),Z2897⟩,⟨(R (R Z673 u30 30) u142 142),Z1534,Z2365,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3821,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z833 u145 145),(R u101 (R u65 Z1698 65) 101),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z367 71),Z4004,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1070 u69 69),(R Z1931 u166 166),Z2796⟩,⟨⟨Z546,Z4102,Z546,Z546⟩,(R u84 Z1226 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u122 (R u121 Z2977 121) 122)⟩,⟨Z703,Z1555,Z2388,Z3382⟩⟩,⟨⟨⟨Z182,Z3915,Z182,Z182⟩,(R u84 Z904 84),Z1763,(R u60 Z2652 60)⟩,⟨⟨Z444,(R Z4027 u26 26),Z444,Z444⟩,Z1124,(R u101 (R u71 Z1988 71) 101),Z2832⟩,⟨⟨(R Z595 u92 92),(R Z4128 u62 62),(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2260,(R u122 Z3202 122)⟩,⟨(R u71 Z742 71),Z1579,Z2427,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,Z776,Z1603,Z2478⟩,⟨⟨Z293,Z3944,Z293,Z293⟩,(R u84 Z997 84),(R (R Z1844 u44 44) u164 164),(R u37 Z2714 37)⟩,⟨⟨Z489,Z4059,Z489,Z489⟩,(R u71 Z1167 71),Z2054,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z641,Z4153,Z641,Z641⟩,Z1487,Z2333,Z3292⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3742,(R Z61 u130 130),(R Z61 u130 130)⟩,Z799,Z1647,Z2551⟩,⟨⟨(R u7 Z336 7),Z3970,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1028,(R u101 Z1898 101),(R Z2778 u62 62)⟩,⟨⟨Z520,Z4085,Z520,Z520⟩,(R Z1205 u20 20),Z2126,Z2907⟩,⟨(R (R Z677 u30 30) u142 142),Z1538,Z2369,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z859 u89 89) u113 113),Z1726,Z2627⟩,⟨⟨Z386,(R Z4015 u62 62),Z386,Z386⟩,Z1076,(R u101 Z1935 101),Z2806⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4108,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u57 Z1250 57),(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2981 121) 122)⟩,⟨(R u7 Z713 7),Z1559,Z2401,Z3388⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3923,(R u84 Z186 84),(R u84 Z186 84)⟩,Z915,Z1788,Z2659⟩,⟨⟨Z455,(R (R Z4032 u26 26) u62 62),Z455,Z455⟩,Z1128,Z2011,Z2837⟩,⟨⟨Z599,Z4133,Z599,Z599⟩,(R (R Z1367 u59 59) u155 155),(R Z2270 u124 124),Z3225⟩,⟨(R u71 Z749 71),Z1583,Z2435,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,Z780,Z1614,Z2484⟩,⟨⟨(R u7 Z304 7),Z3951,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1003 84),Z1865,(R u101 Z2736 101)⟩,⟨⟨Z493,Z4064,Z493,Z493⟩,(R u71 Z1174 71),Z2058,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z649 u69 69),Z4158,(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z1498 u89 89) u125 125),Z2344,Z3299⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3753,(R u65 Z65 65),(R u65 Z65 65)⟩,Z803,Z1656,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z342 7),Z3975,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1051,Z1905,Z2784⟩,⟨⟨Z526,Z4090,Z526,Z526⟩,(R u84 Z1215 84),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2911⟩,⟨Z688,Z1542,Z2375,Z3325⟩⟩,⟨⟨⟨Z141,Z3898,Z141,Z141⟩,(R (R Z885 u20 20) u26 26),Z1732,(R Z2643 u113 113)⟩,⟨⟨(R u1 Z398 1),(R Z4019 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1092,(R u101 Z1939 101),Z2811⟩,⟨⟨Z574,Z4113,Z574,Z574⟩,(R Z1256 u26 26),(R Z2221 u123 123),(R u57 Z3117 57)⟩,⟨(R u7 Z722 7),Z1564,Z2409,Z3417⟩⟩,⟨⟨⟨Z261,Z3928,Z261,Z261⟩,Z935,Z1814,(R u84 Z2677 84)⟩,⟨⟨Z469,Z4037,Z469,Z469⟩,(R u7 Z1137 7),Z2028,Z2847⟩,⟨⟨(R Z620 u5 5),(R Z4138 u62 62),(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u37 Z2278 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z759,Z1588,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3505⟩⟩⟩,⟨⟨⟨⟨Z35,Z3666,Z35,Z35⟩,Z788,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u57 Z2490 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3958 u62 62),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R u84 Z1018 84) u92 92),Z1869,Z2754⟩,⟨⟨Z500,Z4070,Z500,Z500⟩,Z1184,(R u57 Z2067 57),Z2889⟩,⟨⟨Z656,(R Z4167 u62 62),Z656,Z656⟩,Z1530,Z2356,Z3306⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z817 1),(R u37 (R u1 Z1672 1) 37),(R Z2590 u113 113)⟩,⟨⟨(R u71 Z362 71),(R Z3999 u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1058,(R u37 Z1910 37),Z2792⟩,⟨⟨Z538,Z4096,Z538,Z538⟩,(R u84 Z1221 84),Z2185,(R u57 Z2926 57)⟩,⟨Z697,Z1546,Z2382,Z3352⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3905,(R Z164 u20 20),(R Z164 u20 20)⟩,Z895,Z1753,Z2647⟩,⟨⟨(R u65 Z424 65),(R Z4023 u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1102 u30 30) u150 150),(R u37 (R u7 Z1962 7) 37),Z2819⟩,⟨⟨Z581,Z4118,Z581,Z581⟩,(R (R Z1335 u89 89) u92 92),Z2253,(R u122 Z3195 122)⟩,⟨(R u71 Z733 71),Z1569,Z2415,Z3430⟩⟩,⟨⟨⟨Z284,(R Z3935 u62 62),Z284,Z284⟩,(R u84 Z945 84),Z1821,(R u84 Z2686 84)⟩,⟨⟨Z478,Z4046,Z478,Z478⟩,(R u7 Z1145 7),Z2033,Z2856⟩,⟨⟨Z626,Z4142,Z626,Z626⟩,Z1447,(R u37 Z2294 37),(R (R Z3237 u59 59) u191 191)⟩,⟨Z765,Z1592,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3613,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z773,Z1600,Z2472⟩,⟨⟨Z290,Z3941,Z290,Z290⟩,Z958,(R (R Z1840 u44 44) u164 164),(R u37 Z2703 37)⟩,⟨⟨Z483,Z4056,Z483,Z483⟩,(R u71 Z1161 71),Z2051,Z2866⟩,⟨⟨Z635,Z4148,Z635,Z635⟩,(R (R Z1471 u30 30) u157 157),(R (R Z2325 u105 105) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R u1 Z43 1),(R u1 Z43 1)⟩,Z796,Z1636,Z2541⟩,⟨⟨(R u71 Z331 71),Z3965,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1023,(R u101 Z1890 101),Z2769⟩,⟨⟨Z514,Z4075,Z514,Z514⟩,Z1198,(R u57 Z2083 57),Z2901⟩,⟨(R Z674 u142 142),Z1535,Z2366,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z840 65),Z1712,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z368 71),Z4008,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1072 u69 69),(R u101 Z1932 101),Z2799⟩,⟨⟨Z547,Z4105,Z547,Z547⟩,(R u84 Z1227 84),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z704,Z1556,Z2389,Z3384⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3916,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z905 84),Z1765,Z2653⟩,⟨⟨Z447,(R Z4028 u26 26),Z447,Z447⟩,Z1125,(R u101 (R u71 Z1997 71) 101),Z2833⟩,⟨⟨(R Z596 u92 92),(R Z4129 u62 62),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2262,Z3204⟩,⟨(R u71 Z745 71),Z1580,Z2430,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,Z777,Z1604,Z2479⟩,⟨⟨(R Z295 u69 69),Z3945,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z999 84),Z1851,(R u37 Z2716 37)⟩,⟨⟨Z490,Z4060,Z490,Z490⟩,(R u71 Z1169 71),Z2055,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z644,Z4154,Z644,Z644⟩,(R (R Z1495 u89 89) u125 125),Z2336,Z3293⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3743,(R u65 Z62 65),(R u65 Z62 65)⟩,Z800,(R Z1653 u92 92),Z2557⟩,⟨⟨(R u7 Z339 7),Z3971,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1032,(R u101 Z1899 101),Z2780⟩,⟨⟨Z522,Z4086,Z522,Z522⟩,(R u84 Z1209 84),Z2135,Z2908⟩,⟨(R (R Z678 u30 30) u142 142),Z1539,Z2370,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z864,Z1727,Z2639⟩,⟨⟨Z387,Z4016,Z387,Z387⟩,Z1083,(R u101 Z1936 101),Z2807⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4109,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u57 Z1251 57),(R Z2218 u105 105),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u7 Z714 7),Z1560,Z2404,Z3390⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3924,(R u84 Z187 84),(R u84 Z187 84)⟩,Z917,Z1791,(R u60 Z2661 60)⟩,⟨⟨Z458,(R Z4033 u26 26),Z458,Z458⟩,Z1129,Z2022,Z2839⟩,⟨⟨Z602,Z4134,Z602,Z602⟩,Z1384,(R Z2272 u124 124),Z3226⟩,⟨(R u71 Z751 71),Z1584,Z2439,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,Z783,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2485⟩,⟨⟨(R u7 Z305 7),Z3952,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1008 84),Z1866,(R u101 Z2742 101)⟩,⟨⟨Z496,Z4066,Z496,Z496⟩,(R u71 Z1175 71),Z2059,Z2886⟩,⟨⟨(R Z651 u69 69),(R Z4160 u62 62),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1527,Z2347,Z3300⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,(R u65 Z66 65),(R u65 Z66 65)⟩,Z804,(R Z1657 u92 92),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z343 7),Z3976,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1053,(R u37 Z1906 37),Z2788⟩,⟨⟨Z529,Z4092,Z529,Z529⟩,Z1217,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨Z693,Z1543,Z2376,Z3327⟩⟩,⟨⟨⟨Z156,Z3902,Z156,Z156⟩,(R u84 Z891 84),Z1734,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z410 u137 137),(R Z4020 u26 26),(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1940 101),Z2813⟩,⟨⟨Z576,Z4114,Z576,Z576⟩,Z1331,(R (R Z2222 u105 105) u123 123),(R u57 Z3118 57)⟩,⟨(R u7 Z723 7),Z1565,Z2411,Z3424⟩⟩,⟨⟨⟨Z264,Z3930,Z264,Z264⟩,(R Z938 u20 20),Z1817,Z2679⟩,⟨⟨Z470,Z4039,Z470,Z470⟩,(R u7 Z1139 7),Z2029,Z2850⟩,⟨⟨(R Z621 u5 5),Z4139,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u37 Z2285 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z761,Z1589,(R (R Z2457 u44 44) u176 176),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3668,(R u1 Z37 1),(R u1 Z37 1)⟩,Z790,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z320 71),Z3961,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1019 84),Z1870,Z2757⟩,⟨⟨Z503,Z4071,Z503,Z503⟩,Z1186,(R u57 Z2070 57),Z2890⟩,⟨Z659,Z1531,Z2358,Z3310⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z823 1),(R u37 (R u1 Z1677 1) 37),Z2594⟩,⟨⟨(R u71 Z363 71),Z4000,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1060,(R u37 Z1912 37),Z2793⟩,⟨⟨Z540,(R Z4099 u62 62),Z540,Z540⟩,Z1222,Z2188,(R u57 Z2927 57)⟩,⟨Z699,Z1551,Z2383,Z3353⟩⟩,⟨⟨⟨Z178,Z3906,Z178,Z178⟩,(R u84 Z901 84),Z1754,Z2648⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4024 u26 26),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1112,(R u37 (R u7 Z1971 7) 37),Z2824⟩,⟨⟨Z587,Z4121,Z587,Z587⟩,Z1341,Z2254,(R u122 Z3196 122)⟩,⟨(R u71 Z736 71),Z1571,Z2418,Z3443⟩⟩,⟨⟨⟨Z285,(R Z3936 u62 62),Z285,Z285⟩,(R u84 Z947 84),Z1824,(R u84 Z2689 84)⟩,⟨⟨Z479,(R Z4048 u62 62),Z479,Z479⟩,(R u7 Z1146 7),Z2034,Z2858⟩,⟨⟨Z628,Z4143,Z628,Z628⟩,Z1458,(R Z2299 u173 173),Z3246⟩,⟨Z768,Z1594,Z2462,Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2304966 ok2304966)
