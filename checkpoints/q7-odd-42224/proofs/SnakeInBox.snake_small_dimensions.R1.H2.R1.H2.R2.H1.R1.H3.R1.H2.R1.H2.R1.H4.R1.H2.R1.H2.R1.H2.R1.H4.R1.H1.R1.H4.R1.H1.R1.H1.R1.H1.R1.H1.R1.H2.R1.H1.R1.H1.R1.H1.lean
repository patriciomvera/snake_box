import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2465304 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (lf 29140078370853) (lf 869299194036617376) (lf 4353927054535982596134)) (node (node (lf 1187857) (lf 102266661453876) (lf 1187857) (lf 1187857)) (lf 468396903785332744) (lf 1925339) (lf 1135037413930598572)) (node (node (lf 100615985488019) (lf 1835104) (lf 100615985488019) (lf 100615985488019)) (lf 7449468971) (lf 531476438915268630) (lf 17114816747)) (node (lf 14966595743) (lf 855785096552431766) (lf 140202833862875) (lf 3227925))) (node (node (node (lf 13221568645) (lf 125354526933016) (lf 13221568645) (lf 13221568645)) (lf 125905692565667) (lf 11953940565911115702276) (lf 7047274537)) (node (node (lf 14027202705) (lf 123157516910646) (lf 14027202705) (lf 14027202705)) (lf 8560118009301034123400) (lf 1062963875027648652) (lf 974947)) (node (lf 101715094462601) (lf 35737416622121) (lf 119311441666201) (lf 16980590828)) (node (lf 53328528777241) (lf 864792845495992488) (lf 53332488618016) (lf 3309861))) (node (node (node (lf 84122371432581) (lf 126454307012636) (lf 84122371432581) (lf 84122371432581)) (lf 8412526040113757855876) (lf 56630687899719) (lf 7315742819)) (node (node (lf 46732801122323) (lf 109964048269376) (lf 46732801122323) (lf 46732801122323)) (lf 129205167055019) (lf 5704933395) (lf 137455464104146)) (node (lf 87421711769747) (lf 864788446912512144) (lf 14967070875) (lf 9445881518900173848766)) (node (lf 123708011454623) (lf 1126004372998013082) (lf 7181459491) (lf 3227973))) (node (node (node (lf 86321394720901) (lf 138549740404776) (lf 86321394720901) (lf 86321394720901)) (lf 127005338443943) (lf 110514274869385) (lf 68726792478821)) (node (node (lf 47830433718291) (lf 139651399532616) (lf 47830433718291) (lf 47830433718291)) (lf 130304007577771) (lf 50583239802948) (lf 16577781943)) (node (lf 87971467575436) (lf 1507509) (lf 51132995575837) (lf 3285391)) (node (lf 3422904355) (lf 140200551833759) (lf 468429893160960036) (lf 3277139)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 55528894308389) (lf 9445602264933327044768) (lf 131407143297191)) (node (node (lf 3288604689) (lf 117659824472116) (lf 3288604689) (lf 3288604689)) (lf 92919941079177) (lf 6241787981) (lf 1957999)) (node (node (lf 963870386419859607) (lf 1867876) (lf 963870386419859607) (lf 963870386419859607)) (lf 12819243183) (lf 122609976631447) (lf 16846119099)) (node (lf 12819095703) (lf 9076653869361651826838) (lf 140202699612375) (lf 3277079))) (node (node (node (lf 882795696314450053) (lf 139648178307096) (lf 882795696314450053) (lf 882795696314450053)) (lf 125905692598437) (lf 125908377215173) (lf 57731139051561)) (node (node (lf 1812111379) (lf 138550679928886) (lf 1812111379) (lf 1812111379)) (lf 32438613270563) (lf 53331750363153) (lf 1007699)) (node (lf 119309428072601) (lf 35737416572945) (lf 123709622395033) (lf 572024230805094494)) (node (lf 35736342700049) (lf 1531963) (lf 1153045214564909264) (lf 3309863))) (node (node (node (lf 110512261111941) (lf 94569274638376) (lf 110512261111941) (lf 110512261111941)) (lf 30239724216359) (lf 127008023060679) (lf 7181459499)) (node (node (lf 29138736029701) (lf 125357211287616) (lf 29138736029701) (lf 29138736029701)) (lf 1053944578930204834) (lf 14430150867) (lf 974935)) (node (lf 120407060603027) (lf 3557187603) (lf 53332555817045) (lf 141304358772929)) (node (lf 106113677893777) (lf 140200686117051) (lf 15369789603) (lf 3260743))) (node (node (node (lf 95118293049477) (lf 102266124582956) (lf 95118293049477) (lf 95118293049477)) (lf 127005875364007) (lf 119310502109321) (lf 68726792429613)) (node (node (lf 30238650327059) (lf 126458065109076) (lf 30238650327059) (lf 30238650327059)) (lf 97318390243469) (lf 50583239688212) (lf 8389615723)) (node (lf 10537353356) (lf 1499191) (lf 105181121531399715726917660) (lf 3178761)) (node (lf 15235063971) (lf 1581121) (lf 125909316706469) (lf 3277149)))) (node (node (node (node (lf 1089541) (lf 94568200896536) (lf 1089541) (lf 1089541)) (lf 55528357404677) (lf 55530505183301) (lf 9076843046387410583718)) (node (node (lf 10805715085) (lf 1474612) (lf 10805715085) (lf 10805715085)) (lf 97318121808009) (lf 7315496973) (lf 1648378493627318318)) (node (node (lf 13745439023113) (lf 138553901154406) (lf 13745439023113) (lf 13745439023113)) (lf 16040452267) (lf 9076770979996205891734) (lf 68727664902236)) (node (lf 1318945) (lf 101717107974297) (lf 1144036915530088606) (lf 3277083))) (node (node (node (lf 40134925950981) (lf 100066027552796) (lf 40134925950981) (lf 40134925950981)) (lf 99517413499013) (lf 117111747289221) (lf 128108608430249)) (node (node (lf 10403111059) (lf 116560715481146) (lf 10403111059) (lf 10403111059)) (lf 10994736881380318601250) (lf 123709085556881) (lf 679987)) (node (lf 972878685320454294) (lf 106114751783085) (lf 1008925627771322520) (lf 69826908110942)) (node (lf 87045020344130017658339344) (lf 549471593488007194) (lf 9445746397715736690848) (lf 3309867))) (node (node (node (lf 110512261243017) (lf 105564391079976) (lf 110512261243017) (lf 110512261243017)) (lf 56628540203047) (lf 1646665) (lf 15906726059)) (node (node (lf 46731190509573) (lf 139650862661696) (lf 46731190509573) (lf 46731190509573)) (lf 59926672416811) (lf 14430134419) (lf 8523800631)) (node (lf 120409073868947) (lf 3959840803) (lf 68725718605853) (lf 141304291655872)) (node (lf 123705863905425) (lf 140200686117039) (lf 1053968771944571042) (lf 3244363))) (node (node (node (lf 253969) (lf 117659287601196) (lf 253969) (lf 253969)) (lf 1384489) (lf 8560226109437932765320) (lf 139104127639781)) (node (node (lf 10256777031044749778962) (lf 123159664394326) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1062946280693907620) (lf 118761551708356) (lf 8523833435)) (node (lf 6375612447) (lf 64874877435926) (lf 69825498701911) (lf 3326221)) (node (lf 1017906985415508131) (lf 4362469408) (lf 1062977070778040484) (lf 3277151)))) (node (node (node (node (lf 2483200005) (lf 109961363914776) (lf 2483200005) (lf 2483200005)) (lf 95119098552483) (lf 55531042086981) (lf 7047274597)) (node (node (lf 11879456905) (lf 105565330604086) (lf 11879456905) (lf 11879456905)) (lf 6789194545579406164104) (lf 14027432077) (lf 131407344877742)) (node (node (lf 17593863929864) (lf 139654889193596) (lf 17593863929864) (lf 17593863929864)) (lf 8781505959783715651750) (lf 119311441764553) (lf 141304224768237)) (node (lf 53328528793625) (lf 106115288703145) (lf 53332689952801) (lf 3244321))) (node (node (node (lf 40134926082057) (lf 116558702215196) (lf 40134926082057) (lf 40134926082057)) (lf 6641602578041397330052) (lf 954875284611965060) (lf 128108541313192)) (node (node (lf 29138736029715) (lf 126456320278586) (lf 29138736029715) (lf 29138736029715)) (lf 102815948431523) (lf 123159329734800) (lf 2023635)) (node (lf 1269787) (lf 106114751766673) (lf 6241869851) (lf 9445881521099734106334)) (node (lf 106113677910173) (lf 104466155389082) (lf 7181475939) (lf 3309873))) (node (node (node (lf 1155085) (lf 123156577386536) (lf 1155085) (lf 1155085)) (lf 96218610196643) (lf 360328107062231048) (lf 15772442795)) (node (node (lf 83418980732527781374738436) (lf 125357748158536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 486415151055323172) (lf 51132995625029) (lf 17114783975)) (node (lf 1286173) (lf 3557179412) (lf 68725987057741) (lf 3195139)) (node (lf 1335331) (lf 140200551866551) (lf 59930430971941) (lf 3178833))) (node (node (node (lf 1302673) (lf 1409068) (lf 1302673) (lf 1302673)) (lf 26940786647049) (lf 876635) (lf 139104127590573)) (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (lf 1433647) (lf 52232641372183) (lf 17114833147)) (node (lf 423355959239458838) (lf 105015777091735) (lf 69825364418591) (lf 3260687)) (node (lf 55528088969251) (lf 106115288670369) (lf 1892455) (lf 3178861))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 286725) (lf 286725)) (lf 24741763391493) (lf 1153027620231119024) (lf 4353900032388126785574)) (node (node (lf 2214731785) (lf 105565196386356) (lf 2214731785) (lf 2214731785)) (lf 468400752277372936) (lf 15705260236) (lf 1067481769849749676)) (node (node (lf 118209782145171) (lf 138553498501216) (lf 118209782145171) (lf 118209782145171)) (lf 7449468967) (lf 122610110882003) (lf 17114816731)) (node (lf 10671579287) (lf 1107989974287311014) (lf 140202833862871) (lf 3326229))) (node (node (node (lf 11074117765) (lf 126454038577176) (lf 11074117765) (lf 11074117765)) (lf 125906229436579) (lf 117111747322053) (lf 57731273269289)) (node (node (lf 7674638256168252833928) (lf 125356540198966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8560118009301034107016) (lf 1712209) (lf 974931)) (node (lf 119307280507017) (lf 35737416605737) (lf 123709622493385) (lf 17181941996)) (node (lf 35736342732817) (lf 833265998702641304) (lf 141302345490649) (lf 3211559))) (node (node (node (lf 92918464454789) (lf 1277980) (lf 92918464454789) (lf 92918464454789)) (lf 1368103) (lf 179226167279687) (lf 7315742763)) (node (node (lf 15944596496389) (lf 116561118134336) (lf 15944596496389) (lf 15944596496389)) (lf 129205167022243) (lf 6107619411) (lf 2023543)) (node (lf 102815008792731) (lf 3691421747) (lf 14698569883) (lf 9408965512754617893054)) (node (lf 88521223381137) (lf 106115691405495) (lf 13060772241828668530722) (lf 3342661))) (node (node (node (lf 95117487743109) (lf 139649252048936) (lf 95117487743109) (lf 95117487743109)) (lf 127005875314855) (lf 128107668906183) (lf 59930565189677)) (node (node (lf 30238650343447) (lf 117661971955796) (lf 30238650343447) (lf 30238650343447)) (lf 95119232770189) (lf 50583239802900) (lf 16577650871)) (node (lf 87971467575436) (lf 12349513892) (lf 68725718556701) (lf 3293443)) (node (lf 3615787041520735256611) (lf 9371810785588751483038) (lf 486444291670442020) (lf 3178845)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 55528088969221) (lf 1153027619828400288) (lf 9076870068535266394310)) (node (node (lf 5436088337) (lf 123157382692916) (lf 5436088337) (lf 5436088337)) (lf 128104447402149) (lf 6241755205) (lf 69826438324327)) (node (node (lf 963870386419851410) (lf 138553766936676) (lf 963870386419851410) (lf 963870386419851410)) (lf 16040468655) (lf 9076798002144061571270) (lf 9372081034554964132026)) (node (lf 14966579351) (lf 1107989974220062870) (lf 140202699612319) (lf 3326231))) (node (node (node (lf 1122313) (lf 92369446043676) (lf 1122313) (lf 1122313)) (lf 99517145063557) (lf 117111478853765) (lf 7047028777)) (node (node (lf 5570207763) (lf 139650191573046) (lf 5570207763) (lf 5570207763)) (lf 32438747488291) (lf 1513254010118275088) (lf 1007667)) (node (lf 119309428007049) (lf 11215841098488869093392) (lf 1008925627905638600) (lf 69827176611950)) (node (lf 53328528744465) (lf 67074169126954) (lf 1013431976446263456) (lf 3195179))) (node (node (node (lf 92919001391241) (lf 98967321215016) (lf 92919001391241) (lf 92919001391241)) (lf 56628540153895) (lf 14362935495) (lf 16040960235)) (node (node (lf 46730922074117) (lf 126456722931776) (lf 46730922074117) (lf 46730922074117)) (lf 1053944579064422562) (lf 14698586323) (lf 974903)) (node (lf 120409073885339) (lf 3959873587) (lf 68725987057755) (lf 141304224555201)) (node (lf 123705863938193) (lf 106115691372719) (lf 15772475619) (lf 3342663))) (node (node (node (lf 112710479093893) (lf 105564659515436) (lf 112710479093893) (lf 112710479093893)) (lf 819750800968704162) (lf 128106595131529) (lf 59930162339885)) (node (node (lf 47832446984211) (lf 1736788) (lf 47832446984211) (lf 47832446984211)) (lf 130304007577741) (lf 119311307530437) (lf 8389615707)) (node (lf 10738704524) (lf 30239992635415) (lf 105181121517887267174711324) (lf 3211529)) (node (lf 11476983971) (lf 532528) (lf 130307766132933) (lf 3342685)))) (node (node (node (node (lf 1409359877) (lf 98966247473176) (lf 1409359877) (lf 1409359877)) (lf 55528894275589) (lf 55531042054213) (lf 9076870068535266164902)) (node (node (lf 11879456909) (lf 138550545711156) (lf 11879456909) (lf 11879456909)) (lf 128104984289445) (lf 3984911095072614285324) (lf 140203773485287)) (node (node (lf 17593863946260) (lf 139653412798566) (lf 17593863946260) (lf 17593863946260)) (lf 12819226791) (lf 9076798002144061472918) (lf 8389607532)) (node (lf 18144022470681) (lf 106115288719529) (lf 1843297) (lf 3326235))) (node (node (node (lf 22541666230281) (lf 102265050841116) (lf 22541666230281) (lf 22541666230281)) (lf 125906229502117) (lf 125907840311429) (lf 128108474212521)) (node (node (lf 14161240211) (lf 117660227125306) (lf 14161240211) (lf 14161240211)) (lf 96218878664867) (lf 123709085524113) (lf 549504032302579762)) (node (lf 972878684850667656) (lf 106114751783081) (lf 1794139) (lf 572024230805094494)) (node (lf 87046200935750735069642768) (lf 549471593488007194) (lf 1153045214162190496) (lf 3178801))) (node (node (node (lf 756688309946753156) (lf 109962437656616) (lf 756688309946753156) (lf 756688309946753156)) (lf 10846928735012546469922) (lf 44535120453701) (lf 16040943843)) (node (node (lf 46732801187861) (lf 116561655005256) (lf 46732801187861) (lf 46732801187861)) (lf 59926403964965) (lf 14698569875) (lf 7986798679)) (node (lf 981871590655615122) (lf 3959840787) (lf 53332555767885) (lf 141304157438144)) (node (lf 123708011454617) (lf 140200686117023) (lf 1876069) (lf 3260747))) (node (node (node (lf 385041) (lf 123156845821996) (lf 385041) (lf 385041)) (lf 26940786663461) (lf 8560262138234951729288) (lf 130307900350637)) (node (node (lf 10256777044239291965458) (lf 125358687682646) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1062946280693907596) (lf 14295908548) (lf 8523833403)) (node (lf 2080595991) (lf 531454995955236886) (lf 53332690001951) (lf 3162383)) (node (lf 1351717) (lf 141300197744825) (lf 1044961022799544484) (lf 3318163)))) (node (node (node (node (lf 4630683653) (lf 116558433779736) (lf 4630683653) (lf 4630683653)) (lf 99517145063587) (lf 55531042021381) (lf 57731273498697)) (node (node (lf 14026940553) (lf 109963377180726) (lf 14026940553) (lf 14026940553)) (lf 8560118009301034123428) (lf 15906480325) (lf 139654017663150)) (node (lf 88520954929289) (lf 1450033) (lf 119311441764505) (lf 140754468946156)) (node (lf 53330676293663) (lf 106115288703129) (lf 53332622934096) (lf 3277089))) (node (node (node (lf 9740061028098951421956) (lf 117658213859356) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 8412526040113757855906) (lf 1026932878649892996) (lf 128108407095464)) (node (node (lf 46730922074131) (lf 1523770) (lf 46730922074131) (lf 46730922074131)) (lf 129204227498147) (lf 1728595) (lf 2056419)) (node (lf 32437539397651) (lf 106114751733905) (lf 6376087579) (lf 9445881521099734106302)) (node (lf 123705863954589) (lf 137451705688234) (lf 6778806307) (lf 3326257))) (node (node (node (lf 24740957921293) (lf 125355600674856) (lf 24740957921293) (lf 24740957921293)) (lf 100616656707747) (lf 468414498119122952) (lf 16846250155)) (node (node (lf 1237015) (lf 126457259802696) (lf 1237015) (lf 1237015)) (lf 3984712917445207425036) (lf 51132995624981) (lf 17114783959)) (node (lf 51129505521691) (lf 29140413874196) (lf 53332555702301) (lf 3227907)) (node (lf 2617548835) (lf 140200551866543) (lf 59930162274341) (lf 3211601))) (node (node (node (lf 1433745) (lf 138550008840236) (lf 1433745) (lf 1433745)) (lf 57727649128457) (lf 181426532859980) (lf 130307497500845)) (node (node (lf 100615985504407) (lf 139652339056726) (lf 100615985504407) (lf 100615985504407)) (lf 3288719403) (lf 531476438915366982) (lf 16980599019)) (node (lf 10805829787) (lf 105015642742935) (lf 12913153249393756520478) (lf 3293455)) (node (lf 29140078338083) (lf 141300197695665) (lf 61029808365639) (lf 3309933))))) (node (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (lf 55528357437477) (lf 1153027620231119008) (lf 131407277777063)) (node (node (lf 3288473609) (lf 109963242962996) (lf 3288473609) (lf 3288473609)) (lf 468400752277356552) (lf 1679437) (lf 1135037413930401964)) (node (node (lf 118209782210711) (lf 139653010145376) (lf 118209782210711) (lf 118209782210711)) (lf 11879702699) (lf 119311441748167) (lf 17114816699)) (node (lf 12819095707) (lf 1107989974287310998) (lf 123710025162911) (lf 3211543))) (node (node (node (lf 13221601413) (lf 1245208) (lf 13221601413) (lf 13221601413)) (lf 99517413531813) (lf 125907840344261) (lf 7047258185)) (node (node (lf 1204243) (lf 126456051843126) (lf 1204243) (lf 1204243)) (lf 1400875) (lf 53331750395977) (lf 974899)) (node (lf 119309428007063) (lf 26941055115281) (lf 123709622493337) (lf 2089087)) (node (lf 53328528777233) (lf 864792845495894168) (lf 123710025179297) (lf 3227943))) (node (node (node (lf 92919001325701) (lf 138548935098396) (lf 92919001325701) (lf 92919001325701)) (lf 25841275035683) (lf 179227241021511) (lf 7449960547)) (node (node (lf 29139004497941) (lf 117660629778496) (lf 29139004497941) (lf 29139004497941)) (lf 1053937981860438178) (lf 5839151123) (lf 1040503)) (node (lf 120407194837147) (lf 3959857203) (lf 16846119067) (lf 141304359002337)) (node (lf 106113677893785) (lf 106115691405487) (lf 15504023779) (lf 3211591))) (node (node (node (lf 95118293082253) (lf 98967589650476) (lf 95118293082253) (lf 95118293082253)) (lf 100617059360931) (lf 128106595147913) (lf 68726792478765)) (node (node (lf 47830836387863) (lf 123159530176596) (lf 47830836387863) (lf 47830836387863)) (lf 130303739125925) (lf 46734747664404) (lf 2056315)) (node (lf 10738704538) (lf 1482916) (lf 68725718491165) (lf 3326211)) (node (lf 11208532131) (lf 9371810785588483047582) (lf 486445941139210276) (lf 3195229)))) (node (node (node (node (lf 1335443) (lf 85772107743256) (lf 1335443) (lf 1335443)) (lf 29140078338053) (lf 1613893) (lf 9076870068535266394278)) (node (node (lf 5436219409) (lf 125356405981236) (lf 5436219409) (lf 5436219409)) (lf 97318121824393) (lf 7315497029) (lf 69826438324271)) (node (node (lf 1253401) (lf 139653278580836) (lf 1253401) (lf 1253401)) (lf 11745452199) (lf 8191327264458147414166) (lf 2072701)) (node (lf 14966841503) (lf 106115288719541) (lf 1008928926708973726) (lf 3195163))) (node (node (node (lf 22541666164741) (lf 94568469331996) (lf 22541666164741) (lf 22541666164741)) (lf 125906229469349) (lf 125907571875973) (lf 128108608659657)) (node (node (lf 1812127763) (lf 105565599039546) (lf 1812127763) (lf 1812127763)) (lf 58827831861283) (lf 1513262256791060496) (lf 811091)) (node (lf 828750302635278472) (lf 11215908654132681342992) (lf 977398781112287384) (lf 69827176611934)) (node (lf 53330676293657) (lf 67074169126938) (lf 1153045214564909216) (lf 3244331))) (node (node (node (lf 110511187435657) (lf 100066832859176) (lf 110511187435657) (lf 110511187435657)) (lf 30239724199971) (lf 15436677319) (lf 15906726115)) (node (node (lf 46732801155093) (lf 1572928) (lf 46732801155093) (lf 46732801155093)) (lf 1417261) (lf 14295916691) (lf 8523800679)) (node (lf 102815008776339) (lf 3691405347) (lf 68725718605909) (lf 141304291885280)) (node (lf 123708011454621) (lf 106115691372703) (lf 15504007331) (lf 3162443))) (node (node (node (lf 112711552966797) (lf 109962706092076) (lf 112711552966797) (lf 112711552966797)) (lf 1035923583082487970) (lf 128107668971721) (lf 68726792233005)) (node (node (lf 47832447049751) (lf 138552693194836) (lf 47832447049751) (lf 47832447049751)) (lf 130303739076749) (lf 118761551708356) (lf 8389615675)) (node (lf 2214846491) (lf 30239925518358) (lf 1826911) (lf 3227913)) (node (lf 15235080355) (lf 532512) (lf 130307497435301) (lf 3162463)))) (node (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (lf 88255274378863047984037892) (lf 46734143692805) (lf 9076870067985174806694)) (node (node (lf 14026940557) (lf 139650057355316) (lf 14026940557) (lf 14026940557)) (lf 128105521160357) (lf 14027432133) (lf 140203773452463)) (node (node (lf 13745371906056) (lf 2064508) (lf 13745371906056) (lf 13745371906056)) (lf 16040452263) (lf 9076798001593970114710) (lf 8389607516)) (node (lf 35736342749213) (lf 106115288719513) (lf 53332690051153) (lf 3178785))) (node (node (node (lf 40133852274697) (lf 105563585773596) (lf 40133852274697) (lf 40133852274697)) (lf 125905692565637) (lf 125908377182341) (lf 128108541542600)) (node (node (lf 115459056910483) (lf 123157785346106) (lf 115459056910483) (lf 115459056910483)) (lf 102816082665643) (lf 123159329734856) (lf 2056439)) (node (lf 7969822190145161576584) (lf 106114751766697) (lf 6376104027) (lf 140204578824383)) (node (lf 87046201075363972919820304) (lf 105015911211163) (lf 1859683) (lf 3244337))) (node (node (node (lf 900803498022609028) (lf 116559507521576) (lf 900803498022609028) (lf 900803498022609028)) (lf 10847144907794660253730) (lf 44535120437257) (lf 16846282987)) (node (node (lf 46732801122309) (lf 117661166649416) (lf 46732801122309) (lf 46732801122309)) (lf 59926672416805) (lf 981902380739747986) (lf 7986798647)) (node (lf 981886983952629915) (lf 1482805) (lf 68725987057749) (lf 3162371)) (node (lf 123708011454609) (lf 105015911309487) (lf 59930162520133) (lf 3293515))) (node (node (node (lf 385055) (lf 125355869110316) (lf 385055) (lf 385055)) (lf 26940786663433) (lf 8560262142083443753096) (lf 139104127639725)) (node (node (lf 87421443301523) (lf 126458199326806) (lf 87421443301523) (lf 87421443301523)) (lf 1062944631225090188) (lf 14497259716) (lf 8255266875)) (node (lf 6375596059) (lf 64874877337622) (lf 69825498701855) (lf 3211535)) (node (lf 24741763391523) (lf 141300197744817) (lf 1062975421309026468) (lf 3342687)))) (node (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (lf 125905424130211) (lf 11953868503918762827780) (lf 57731273498665)) (node (node (lf 11879587985) (lf 116560447045686) (lf 11879587985) (lf 11879587985)) (lf 8560081976655523119240) (lf 13758931085) (lf 139654017630382)) (node (lf 101715631349911) (lf 26941189365801) (lf 123709622509769) (lf 140754468946156)) (node (lf 18143888220177) (lf 101716973658265) (lf 53332622934048) (lf 3326241))) (node (node (node (lf 9740205143287027277828) (lf 123155772080156) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 8412490009117514285188) (lf 1026937276964839556) (lf 1925227)) (node (node (lf 29139004465171) (lf 138550948364346) (lf 29139004465171) (lf 29139004465171)) (lf 129205167038635) (lf 5839167571) (lf 2056403)) (node (lf 50031738724379) (lf 797232803100295312) (lf 4501428942933745877018) (lf 9445881521099733975230)) (node (lf 106113677910169) (lf 137451705688218) (lf 7181492323) (lf 3350935))) (node (node (node (lf 42334217805837) (lf 126455112319016) (lf 42334217805837) (lf 42334217805837)) (lf 127004935774371) (lf 468418346611163144) (lf 9224444023324234498218)) (node (node (lf 17044108140563) (lf 1638472) (lf 17044108140563) (lf 17044108140563)) (lf 486415151055273996) (lf 46734814781461) (lf 17114783927)) (node (lf 51129505521685) (lf 3557064724) (lf 68725987057693) (lf 3252619)) (node (lf 2885984291) (lf 140200551866527) (lf 486445941139456068) (lf 3244369))) (node (node (node (lf 1433759) (lf 139649520484396) (lf 1433759) (lf 1433759)) (lf 216195324652584968) (lf 1794253) (lf 139104127393965)) (node (node (lf 118208171548823) (lf 125359358771296) (lf 118208171548823) (lf 118208171548823)) (lf 3288719399) (lf 531476438915366934) (lf 16980599003)) (node (lf 10805829783) (lf 135802505322663) (lf 12913288357932669026334) (lf 3326223)) (node (lf 55528357404707) (lf 141300197695649) (lf 61029808136231) (lf 3211631))))) (node (node (node (node (node (lf 141839281831940) (lf 3252619) (lf 141839281831940) (lf 141839281831940)) (lf 29139809902597) (lf 1153027620231053472) (lf 128108608413863)) (node (node (lf 5435957257) (lf 116560312827956) (lf 5435957257) (lf 5435957257)) (lf 97318121824421) (lf 5436448837) (lf 1135037413527748780)) (node (node (lf 963857191877664914) (lf 126459138850916) (lf 963857191877664914) (lf 963857191877664914)) (lf 11879702695) (lf 119311441649815) (lf 16846250171)) (node (lf 14966579355) (lf 1107986675685179542) (lf 140202833862815) (lf 3227927))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (lf 95119098552453) (lf 112713432342661) (lf 7047258153)) (node (node (lf 1543675923) (lf 1490998) (lf 1543675923) (lf 1543675923)) (lf 32438747504683) (lf 53331750395921) (lf 1007715)) (node (lf 101715631349897) (lf 35737416605713) (lf 119311307448473) (lf 69827243663455)) (node (lf 53330676293661) (lf 864792845361676440) (lf 141302345441441) (lf 3260711))) (node (node (node (lf 110511187370117) (lf 139648446742556) (lf 110511187370117) (lf 110511187370117)) (lf 30239321546787) (lf 179227241136199) (lf 7449960491)) (node (node (lf 46731190542357) (lf 123158187999296) (lf 46731190542357) (lf 46731190542357)) (lf 1053944579064430763) (lf 12470404365078758055954) (lf 974951)) (node (lf 102814874558611) (lf 3557187619) (lf 1126021967331868826) (lf 141304359002305)) (node (lf 123705863938201) (lf 106115691405471) (lf 15772459235) (lf 3227975))) (node (node (node (lf 112710479126669) (lf 100067101294636) (lf 112710479126669) (lf 112710479126669)) (lf 127005875298467) (lf 128107668906181) (lf 68726792429645)) (node (node (lf 47832447000599) (lf 125358553464916) (lf 47832447000599) (lf 47832447000599)) (lf 130303739125901) (lf 414377900465750036) (lf 8523849851)) (node (lf 87971467575436) (lf 12349513892) (lf 105180088500219139439820828) (lf 3350935)) (node (lf 11476967587) (lf 9371806279240076607646) (lf 130307497681093) (lf 3244381)))) (node (node (node (node (lf 10872832132) (lf 92369177608216) (lf 10872832132) (lf 10872832132)) (lf 55528894341157) (lf 46734412161093) (lf 8781695141208057757862)) (node (node (lf 9731940489) (lf 126455917625396) (lf 9731940489) (lf 9731940489)) (lf 101716168335497) (lf 7315628109) (lf 69826438291503)) (node (node (lf 18143619768341) (lf 1884262) (lf 18143619768341) (lf 18143619768341)) (lf 12819226795) (lf 9076798002144061571222) (lf 68727732019293)) (node (lf 8191210140627843104918) (lf 101717107974313) (lf 1144037465621479582) (lf 3244315))) (node (node (node (lf 40133852209157) (lf 98966515908636) (lf 40133852209157) (lf 40133852209157)) (lf 125905424130181) (lf 125908377247941) (lf 128108608659625)) (node (node (lf 3422740499) (lf 109963645616186) (lf 3422740499) (lf 3422740499)) (lf 10994736874783114616866) (lf 123709085556937) (lf 811059)) (node (lf 972865490711134344) (lf 97318524526761) (lf 1008925627905540248) (lf 69827176546398)) (node (lf 53330676293649) (lf 67074169061402) (lf 1153045214564843680) (lf 3260715))) (node (node (node (lf 110512261177481) (lf 102265856147496) (lf 110512261177481) (lf 110512261177481)) (lf 56628540137507) (lf 15436792007) (lf 16846266603)) (node (node (lf 29139004465157) (lf 138551351017536) (lf 29139004465157) (lf 29139004465157)) (lf 26941055131685) (lf 14698602707) (lf 8523800663)) (node (lf 120409073901723) (lf 3691405331) (lf 51133398294557) (lf 141304291885248)) (node (lf 106113677861009) (lf 140200686117047) (lf 15772442787) (lf 3195211))) (node (node (node (lf 918828891648401540) (lf 116559775957036) (lf 918828891648401540) (lf 918828891648401540)) (lf 1035927981531660455) (lf 7969930299079227113608) (lf 13429720636300764741676)) (node (node (lf 10256632915856673923090) (lf 139652204838996) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 792728653582860428) (lf 14497259730) (lf 8523833451)) (node (lf 2214846487) (lf 64874877435942) (lf 69825498701915) (lf 3326217)) (node (lf 15235113123) (lf 4362469408) (lf 1062977070778040516) (lf 3211615)))) (node (node (node (node (lf 4630585349) (lf 102264782405656) (lf 4630585349) (lf 4630585349)) (lf 88255274414894044026257412) (lf 55530236715013) (lf 1908841)) (node (node (lf 10805715081) (lf 102266795671606) (lf 10805715081) (lf 10805715081)) (lf 128104984289417) (lf 15906513101) (lf 139654017663206)) (node (node (lf 17593863946248) (lf 2080894) (lf 17593863946248) (lf 17593863946248)) (lf 16040583343) (lf 123709622509781) (lf 8389492828)) (node (lf 35736342749209) (lf 101717107875993) (lf 53332690051105) (lf 3211553))) (node (node (node (lf 40134926016521) (lf 109961632350236) (lf 40134926016521) (lf 40134926016521)) (lf 125906229436549) (lf 1026937276964864197) (lf 128108541542568)) (node (node (lf 15944596496403) (lf 125356808634426) (lf 15944596496403) (lf 15944596496403)) (lf 129204361732267) (lf 114912656949392) (lf 2023651)) (node (lf 972878685320454280) (lf 97318390276241) (lf 6241869907) (lf 140204578693311)) (node (lf 88521357631641) (lf 138001528610971) (lf 6913040483) (lf 3260721))) (node (node (node (lf 900812294115631236) (lf 117659019165736) (lf 900812294115631236) (lf 900812294115631236)) (lf 10847144912193109418018) (lf 468418346611163204) (lf 16040943787)) (node (node (lf 83417800140907063963435012) (lf 123158724870216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 216197523944275980) (lf 1744981) (lf 7986667575)) (node (lf 981886983952621714) (lf 3557179428) (lf 53332555767837) (lf 3187075)) (node (lf 8265006124671624741008) (lf 105015911309471) (lf 59930162520101) (lf 3342667))) (node (node (node (lf 148437157003280) (lf 126455380754476) (lf 148437157003280) (lf 148437157003280)) (lf 57727112241161) (lf 745549) (lf 139104127590605)) (node (node (lf 100615582834835) (lf 1753174) (lf 100615582834835) (lf 100615582834835)) (lf 1062946280693858444) (lf 1761367) (lf 8255135803)) (node (lf 6375596055) (lf 105015777091751) (lf 69825364451415) (lf 3244303)) (node (lf 29139809902627) (lf 141300197744801) (lf 1062977070777794724) (lf 3195235)))) (node (node (node (node (lf 9463472261) (lf 123155503644696) (lf 9463472261) (lf 9463472261)) (lf 99517413499043) (lf 11953940561512800755716) (lf 7047274569)) (node (node (lf 14027071633) (lf 117659958689846) (lf 14027071633) (lf 14027071633)) (lf 8560118005452542083208) (lf 15906480269) (lf 1007735)) (node (lf 119307817394327) (lf 35737416622125) (lf 123709622509721) (lf 17181942010)) (node (lf 35736342732825) (lf 106115288604825) (lf 53332622835744) (lf 3178789))) (node (node (node (lf 9740205152083120300036) (lf 125354795368476) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 8412526040113556504708) (lf 1630279) (lf 7449976939)) (node (node (lf 46731190509587) (lf 139650460008506) (lf 46731190509587) (lf 46731190509587)) (lf 102816082649251) (lf 6107603027) (lf 1859795)) (node (lf 10404368998033204142098) (lf 864788446912544912) (lf 14967070931) (lf 9445881521099197104318)) (node (lf 123705863954585) (lf 137451504222362) (lf 6913024035) (lf 3178821))) (node (node (node (lf 9887797112474236461060) (lf 1376296) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 100617059377319) (lf 468418346611146760) (lf 1941613)) (node (node (lf 30238247673875) (lf 138551887888456) (lf 30238247673875) (lf 30238247673875)) (lf 97318390292621) (lf 51132995510293) (lf 16577781975)) (node (lf 88521223397517) (lf 12349513892) (lf 68725718556749) (lf 3260675)) (node (lf 2886000675) (lf 140200551833775) (lf 486445941139456036) (lf 3342673))) (node (node (node (lf 11678236816) (lf 100067638165556) (lf 11678236816) (lf 11678236816)) (lf 468400752277372964) (lf 1925325) (lf 1135037413930598604)) (node (node (lf 118209782161559) (lf 126458870415456) (lf 118209782161559) (lf 118209782161559)) (lf 7449485359) (lf 531472590289027094) (lf 16980598971)) (node (lf 12819112095) (lf 135801968320663) (lf 12913288357382577635358) (lf 3178773)) (node (lf 55528894275619) (lf 141300197630113) (lf 4353927054535982596166) (lf 3244399))))))
set_option maxRecDepth 524288 in
private def p2465304 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28741ac4b2d81b62cae2b6850e9653195c1624b2784320ae41774b25857207c2591c14702c92c8602782a0963f1b9c3964b1d80ca070c0b54b1b90121d5400347c1900e1f0258cc0e702292c5e06d84fe962b037c08a476d900e1db2589c6d90b9a1b024cfc393133d2c462888513099e163a587c0d3161b2ba41ac4b0b89e613d4264852e96131bb4583c55d0e291f5e3eb847a960b197c3904b0386860dca580c6b909d92bfe264851909dd2bf629184f495f712a422e49a1870e0e1418989a095f31c1c1204af78d7e185257ac0cd023116f62de85bf12552b9e0158ae695e71aa42714af186860d5a577c0e301be24ca576c20913592ad62098ab495d70d6c574c6b109c52b9e121828295cb1c1c384848295c7039c36b837095c30ce4198807e95bf06842d047758eea01da56ec32307e12b6e279840d08b52b5e35e8ad695b31af42794ad78b6612542764ad5830e055a569c06d05e92b4607c80b4959f19f45464acd84c60e0a565c1a707e12b26185869a958f12f42714ac5871a0d82561c22d15830e641af4abf84660d9255ec49d0be92aee0638aa29573040c1c348ab8d9622aa3e8c7d108f52ade0cf83ec956b16dc2ee4ab38d7a1ad4558c0ff0a212abe0d68112950f02c45434aad8aae2a9a555c5e10d5a1392554c41313152a9e20984e8954b03fc1c24aa383422a8601c8118953f07140b54a9d81fe0e5c1c24a9b8c5e17c254cc06d02d52a5e24f816a952b046c14c4a938df2245a528c9e10d7a2942548c25b07052a3e21785f48fa71fa43b0c47b0ec21f4a546c06d05ed2a2e124836e95130c340f582ca950f060c0ab4a8580720452541c2bd05e92a061a2894894ab17143178a5488732974117829f0be217cc24d8021087129fe07f838694fb171436f84490c5a184253dc6d504960dba53cc62f053529de2ef86a70e2529d630e824b04fd29ce1258623050129c6066835c84830f0c1de423b8476002c1204a6f839e0cec1cf840894db0e6c1af4a6b845e0a7a534c09d00fd1dfe00380d90eaa20243bf4a67846a08840074a65899613ca531c5c5085218b42f94a618dfa297e217848294bb08bc21a85f294b703ec03f4a5983e60d5a52bc4cb09d9295610e85f094a7011c215847294a3108c2764a4f813a0c2c03f4a4d883e1f3440487be8eaf1d5c3e6847a949703fc224851094930d141ab4a478b6e177a522c37106de03ac128824f1265290e40587589483113c318844a947f0ef42a08742947b1b9c3894a3b8c961a6c18b8311077528e6042808307dd28de31f86450bb928d60c385410b1d28ce25e84fc9463116c0438456945f070c516c1b700fd28ae1ac87318d621392397c7310d3e1cba514c6f30755289e3528a258d561cb2511c6a70bc128863688370943f0cbc14c4a1d8d561c5250dca05143301fc50bc14307ae0ef2502c2b51409285615a89fa942710a42f74a118e8e25b2507c4490a2928360a38978941717242f84a098cfa120a503c7cf08f528161ea83ba940718c44654a018dba0e12324c649076527fe1ed83dd00fd27f62c186db0e7927ee0a1807e93f31af428749f78ea21c7a4fac2b9077d27ce1ed891693e3051c00749ef899213ba3b3c78b08f61d9c3eb49a7878a269a4f6c5710e5927ae0bd89d5877a0efc0bf89d493d30cbc03f49e787b20e124f2c25f07aa0e02158c2d705ba190c15849e38d7e13ba4f0c6fb13bf1bf424149dd87a20f4c03f49db8542079415149d987860e124ebc25f00fd2756187807e93a717142f749d1843e0d924e7c2330cf217c24e6c263053d272e4bf890e93931e243e4c8010f91271e39d8916938b112436f851093871b9c4e0c6690e2526fe00789bd899a13c24ddc6ed0e2926e63048742936f1ad41de49b5919625fc46449b3885217ca4d8c25b070d26be4c282a2935b0d0c1ad49ab8d9626a61a1836e930f261c07849a7878e01fa4cfc25f133d2696007825b0701268e18489a182fe01fa4cfc3cb0701267629388ea93370ccc12f82a093330ccc03f4997843a003a4cac39d06c1264e10d835e93230f241de498f8a5224024c6c4cb09dd262e25e84e493131b6c28749878f0a1e36405878c930b21e419a88cc930719e438e49818aae13a23d5c80b0f5525fe2db86190bc125f621485ef12f71afc27641d383a624024bcc4cd01691ebe3c888010f5d25de29381328f4f094c3c488010f4d25d6338895892e7061c0a9497180ee11ec3ba880b0f9d25be1c183870312041a275c6bf09d617ca4b6c6f90e3925ae264851092d3164c1f487250ea1259e2ab81a70b39259637f86c092c7257426686c092c31334007495f8b8a18bc306495d844608dc007495b8992143a4acc6770905255e264850a92ab197c3894953899a13ba4a8c5630e29253e25d86b28f971f2c3bec0770ece1df24a6c1bd039e01fa4a5c55d0b3925261008356928f083c1ab49458382075403f494387561c4c16883ea928308241ab493f868a0d6249ec2f705e6079c165493b835a0fb249cc5b7126f08142ef49358012003411e4933800e01dc3ac880b0ee91d76003875b8eba1d6a498c4cf0a2924be1a18358925b1064495c00708f61d6c40387d092531bb438949278e021c0c2414925839606ec03f4923843608ac007492181da15cc48fc4fd0d620dc248ec42909d9246e4848619121d) (q (ReplayFast.packedGroup 6 0xaba4c3c0ad130e04fa60ac6bf0a15304e0f9836480a7014c2374c1186460faa607c6d106962884606cc0906dd302e38f87230df61bf45044c098492091c5774c07882a13a2602c24703ea0a023e5c7cb088d300e102828498031b441b74bff86960924153836f0d3e0eaa5fec6d90d26182a5fdc8fd0c4e21625fcc1830162042a5fbc6bd09dd0a3e121837301b604bc14781308feb1b9c58f83ed07d61c540b885350af602243be87f4966f1a4c2e5865c93d30cdc4f4480981ee202409689e5166d2fce1e1839517ea10041988ae101f62fca5fac335073e10025f9c381070a1ad437083bb057209b25b8c2b916e2120a5f8c7090a8d2fbe286850f0dbe11325f6c5c70d812fae0a5870904812fa61a383490eb9053e384814f04812f9e5f282f3093a13ca5f2c49b09e52f8e38487ed07792f860a183d707712f7e1ec8bdd8e0a0eea5edc04301452f66382899097570cc419c8806940f16e435944c78ade15c43eb8761098e1d94405c5bb0d65202626680f5029a02d2403c9a700fe050c1dc48018e2e1c4c2a885650dd21f423fbc6bd09e11fce09b812d0a36042a309c34306e1183e30786b70c251fb60a8800e8fcb2c6c3ae879f0fa2199c10a47e18dae2eaa3dec6fd17b11d963de87648f771ef43dd479d8f7a1e723c9c7bd0f251e2e3de878a8f071ef43c147718f7a1dc23b7c7bd0edd11ee3f9847a80ef1fcc03b40078fe6001a3afc8010ebd1e9640387a48f0f201c3c34781900e1e023e3c8070f8d170e40585c28fab202c503475990161d623bdc80b0fc91dce40487728eef20243f645c38fee170a263c7e1098d11ee3ea847a80ef1dec03b47738ee601da3b1c77700ed001e3b180068ebf1d7c00347658eca001a522c6d31489275e1cb89d692431b5c4904a3f8e1228fa49cc61d12712f66265854694a7149c5294a838cea2a0a5ebc619148d28861a58a2093370e4c4cd482987b220a2594c31116512f562db860097a72bcc38a4bd18e922f3e2c185ac8f1f1e3c5cac56317291e3e3c78842979b1b7c224860a975712f407384fc8ef31de403b4ba581e2290e0038a430f0928563a4890090531b743828742903f1b1448b478f8f1e233450a8bab176210041c9881f080e1d2441486e711760d1449f871306ae033432f81f3171205ac0b28a8d05e201940348ba496ff0d241a382070eb920a645f8bcb1051207e5d5878f142a207c4664b33819a2cca40fcbb1103e22d42aa8b7e903f26ec49f8555019a207a5d8c7f916992eae3c788cd07862ec23c7ca1517561e3c40a88971797033449f478f97561e3a5e2c0e711651d663ac8006975728544668355178a10041d18bab02d6089c10c82e3001e051c1dc4bc58ff2269a5dec41308b528564668a15072a100458e8b4c942b2ef450a878f114d2f0e1258280974b2f145e1807e8f1f05643c788ba942b2e9450a4bc990be2f1e3138908978b05140a08483001e299c15d82f097870adc1598483178305240074bbf8aaa1c425dec8cd177a0d143768bbe977b2ef445d4bbf82ca04e41d6474d8b261d325decb1d134d2eee2aa8aea934702744d14bb98b9207c25dbc6af0bbd2ed637387109767040c1c24bb196e62eac0b5806d05c6120c0a583b897572eac5d2cba502d51fe6032816a8eab001c10a875510121e7a3e6c47b0f9a20243fc866e937326e41c54baf8ada1cb25d6c6af06b52e960368ba497570bc454682f705720af4034800f0906051c38483bc8f1f1b2c4dd854d0f1d2ea609f83b0974f090c1b94ba1818224ca5aac2b9077528565d08b1d142a01b41718b54942b28540b34ba585ce2d561dc83bb02962d525d1c06d09052e8617b806505ee0bc45468069056a0ae415e807f001e120c0a180f509a602d25cfc2bb03e12e762aa89ba8f9f19ec33984828f1f1bb41a1837107560eb449f835703ba02b40b980d50eb704fc003875b0f1d1ede23d86910f9e202c3fe479b8f6e20043cd4b9b8432003a5ccc33b066610140dc807e972f1b8c0828384972b034c5974b93968a097c1c14b91971a01fa5c7c0ff0a192e3607d81309717014409b4b89901e08244104b7f88020e545bf8824970f03345754b85841224225c1c7070ca20eea5c0c3c9122d2dfe0668b2e96fb15e42bb897096f713742704b7596ea01da229c59b08a613ea5bcc5c50dbe18525bbc07703622dd63b988090f290f9e03d807907cd2d763a48b5c8a27034c1ac450d8a1a1ae42894b73857a2dc638383ba96df1b7c224851296db269c45d4a4d949a11ea5b5c7570f7d2da6015812e8ef320043bc44f989f2180a455c6c511552d9e104887496cb0d0c53d4a15942a0bca5b1c6c90d96227a5b0c8b5117e15c44594b5f80ca05825aec3c9080d2d6e1cf840a96b30d0c4a049f98db6160c28e89f90e792d5e25e84e096ab1c1c24145d58baa1aca26ec6ad09ba17824ebc385070603ec4eb4b539662245a5a8c6890e552d3e0c4807e969b0f341e5807e9697083c100885a96930d0c4a44b47968e18ac30f885c968f214c31088da93330cec4cc4b458dba1cfc39e86550706098c34c4b4387be0f8403f4b4181fe04d23a0c04b01451cfe3a086b50e7d2cfe36588a6967b1c5435484e0967712f427f4b398cd2242259bc04b00fd2cd650e835694d728744a44049809229aa599c6a506b12cc63738714965f) (ReplayFast.packedGroup 6 0x16e02d891494131b1463d49df864621ea4acc1a102250b6e034800e81bb02b41d8405b91d6209406e88bb1966016c31382a78e461c7c37d86fd12b2242202dc05b0196031c06688910e461c7c4ef86fb0dfa0d9443c81f3182223345628caf1442303c088813d864a0a1209dc033033a046202dc6c518f61bcc391871f0cbe1bec37e895912120a9c09e8a0910f208146188aab17ae177c02d841908361abc35685b918f204ec60f42a78e461c7c37d86fd12b2242432f89df10f21b1463d86f3040a2aac2ef841908361ab42dc84e3054e316439642a78a9230ac3ea87d70eea1dc418e82a700be0b6a5e8c51d17a132d63648a3299672a4c38f4cb198222192657c483152e20c2656cc0b10d532ae27e80db0709037606e88ba994b07e42ef40dd81ba2092651c1f304fd32860d383ec990f03c45104c59990e138c3b0cc3f0ec109de13f80150505037664080dd018e09dc29e836518b230444664c59908621e40b5816513a201b411882ed001e1c840a486fb090525a6439823311f909de063859304ee1c943628969194200cc0d5811718b23294313862b0c421d4456288dd1212243c453834b06de039c1218a7d11ed316603986f3064a02342cf85a10ade136c2a98c59158a210c4538165069629ec09c872b0c921eda62cc8351946316443549e18e4201b44f04ca18e4a032c6508750995300e41404ca78b7e180a13bc2771925328e41a836510d60bb40b542779526031c0d682770c4e328c0198329194b304c142427787e20c8c13b83649947031c05d80cb152606b41f883230e420d9432f81f319461a84353827718de17943ae84df0832104c3ee84ab0b4109de13b872099471c841b2865f0bbe09de43c823305da05ac41f40dd990209dc06e8c2b1939037606e8c9d922e2abe3a2890084f7122424384e881bb037435086a309ca30fc5578c93033231fc13d4c978e42323643c8c898cf2242213dca9303320fbc5508119191209e413d859f0e4212ac32f87dd0bbe1f0420f4aaf81ba1a8c61f86c918d22abc6494c7f805a0462557c1ad154230343b987790fb21fc4255857f0b3d03766348aaf03322a84089811902ee03740b9802d0b3e16742a984ab0fba1f6c3ae87d506a21bd4156c2ad0765192632486b298f31f5c3ab87650f7e0d44405841e955f324c0d68aaf181b0c841f74aaf835a04640168aa1155e06b463487730eea1de43b187bf0fb21fc43c48c0d187e31e437a87d4981b1ac425e84c1181a03ca63ccc6909ca30fc3ea84ab083e167c2dc857f0d6603841a8875c98b7123427447e9805a007414242778d8a1bcc63d82770e5a1cac6458ab7190e25a43f1868f0d1a1fa42bd87ef0f1a1f5461f86b10982323261fc4e3091613923f4c4bd1316138c24587618ec21fa42b447e3990e1dcc3bc87e30fe215ec25e898b09c6122c2b4427784ee30ac61f4c578f461fbc64d825684ef09dc61fc8cd0a7b1d2c48042778d8a31ec3798c6904ee2a840898119005a303c29e872b189a0c043468c5707661ac41a8835309c61d9461f4c5798d202b407987850f1a1f5409f85531302121c2d0453d8de61dd429e87630f8e1de43c48c6918ae03cc25e857109f61acc39485fb0889315e3ba8005098231e427286b3083216e43ea42778d8a1bcc13b872d0e56165c18084e30d620eaa13bc6c518d231ec37987750ec61f1c13b86b106960d441a984e309ca1d642a98597082a106c3ea8c970e521a2c62b42778d8a31ec37987790f121dd43c687730f6606846348c9d0d5a12f4260813f194603cc08a802d0eb231fc6508835194a189c13b88c903c6316c154886a994b31fc1d882a903be0cb413f4ca394f6307a650cc0f193f2b144534c9d98d2138c35985530b2e1f5432287288a7b0d441a98758827b12fc09e854f190e14f264dc6f315c61cb4643857a98931b7c3168c489933065c1f64c978ee61de43df8789083e000401680f30229325619083ea99272334648c747122d323e33c8720991b04fc60f4c7b8de631dc63d811299170ca40d483ee9913065c0bb8112990f12fc29a84e2990b1c94641c5930ea132065e5889098ff0d440ee83b098fb12f42608a43948603ca63dc6f302ee1cb263cc7730eea1efc3ac84c109c61394245841e98ef05c43964c7596ea06d2637c35118dd31ce3798c718aea1cb2637c1f90b7613743594c6d8cf221e2635c0db022531a625f854909c5319e212862d0bdd3196011823c98c71bec338872098c3102c20283cd15c1317e12180db0715277e33a867d13be1c7a5b3c20116cd317621f86890c15316e33c8c598e421bec37e8a990905315e22284fa98ab16dc30e85de98a712ac3ab87d898a3192c34c4c4f818e155c2714c4d8de630e2625c23306bd312622485c514fa182c18a869b04d6192c0f285f0988f030406a892a988b0c2c34c4c4388261782620c549187f154c3eb4c3d835e07dc1038ba0987712a42528c2c98731b3c4f64c378ec61f1c2224c358daa092c30e8c338b6e180a618c62908262aaa617c1e90d8130b62b7857512e130ae0198c298356046216ec02d0501016e192805b05b9309e37d86fd12b1309626084e2984719f433a8482984303341ac47af827e1ebc1574c1f8de61cac1d983010c8e307603b88030d21306e28784cf09052ef63148bbc9833191c60bc0070f62))) (q (q (ReplayFast.packedGroup 6 0x72419d840a975b03345d64937888224da67bc5c50c2133ce241843514c9298653084f299df13cc2f6872099db066c1f64ce98eb21f142214cd1861a3342673c21306b533660a383bc99a307ac1624ccd8de622f265dc22506bd2eb61048bad1975331e3e387d0997708242f04cb9805a030c08c4c81818a0d6263dc6ab0e55296e1ca8b4d07060e141348a5a855b198c1564c6f8dc603fc4b54c5d858607c2070c0e501c224ca5e8c34d069e1d62504c0e706e924de31189370d5e29ea49bc6d50496180a405c42912f617ca3f7c6bd0a151fa636785710e511eae36784fb18ba1ca23cbc669126d1e4e18a826a8ee30eb4056866f87560eb4321813f0f261f5a324c54d0e29191632286b285b31d2416c4005800a22ea122c4d30d81001600288eb1902209202fc56316610016475805b000a192441286210c56189c30b83e90dda23744878c570d4621e448485c50dda091438987151086197c33686650a9a17bc633805f085a020433746a38aaa1c52324c05b000a19244668c1110f119be037816a8c93189c31586210dda1c4c32f83af921223741d7890e8bab171448743af8466330a1a9c4c109c90ab62dc8936800b001445d4217874a0d9a002c82511d632040028824836b05bc0bb859c82db05b41f640f38f561ff43484005800a23aa06ec3511015001602d86ed0fde1dc4494800501ba1c5406580bb048a0fa437685550a9a157c66686650fa2017c019832518f5017e1d7805e81bb1bb438a8005048a24a41f486ed0aaa15342af81b50cca1f440798cd1011200cc62c8285022a0b4c10180dd0eb906d667986490f9a18fc320864306a606d40408033022a046404580890e56085a0dac3e9055a00b408c81b518ea1e5c346878d198e04fc66a42ad8fd20ab21a9c353055713043594005848a24a437686690cc2199c00280bb01960aac2ea42e986060bfc13f42ab8cd2199c33086ed0aaa153426f80cb01761f543e887c505d231bc3ae42458dda2542002c9290cce198400284e3097e1a8c15587d1048a25c4324ca0919d9001649486670cc21bb42aa854d19ae0fa433787d1197600143248cc70eba00cc58a4005800a07e45558c3109b22f4463c42e98d921b1c174844719721f4c5e84cd18faa03cc668879709ca06d4358816d82da0eb2668c7d50f2e03cc668802d036a05bc08a4cd18faa1d5c07987970f7e06d4674841e93170bfc3db464999ae262c1f48cd10c91262e35086a30d8a1b2c66c8ce68fd31a34324ccef198d085e679828304860a1462c80db06aa085c3f4898b08be331c12589170c9233d646e88f713f329f4487464991fa236447989dd13f1085e10b879f16360d4c26080ad0c9133ce3628cbb167d33c61a58a8a99df0d2c65e4ced998e33ae1a580e306e133a6542816f1541339e65d8bd10d660d2c663c8a7197732e448b479d8d5a180a3c8cb1b19750ab63ba878d0eb204fc1a882ac8ee3016c37687910e290aae01984e90232176c0448284848b0aac05d80cb0eba0d440fc85bb04890aae27184e919ae1ac435684c10bb61d74122c2450556078a1d7c7d1075e02ec065875d06a20aa41d543af8fae03cc0b7816d022a0ebc1d6802d05520d4c3b2405f8fae1e743b887d10efa06d418e80f30176032c02f875c81e704640898aa101e51e4602d8ce70f2223325d4c7d10b761d723c8cc8b192a32642af854d0ac61bb44b886410c86331c3bc879117521acc1a9813f075d2ea635884c11751339e494805a99cb10fc28a4cc18b063302671c5551661338664c89708fdf1fbc45d4cdf801e3376034816a99b71eac3ba4cd988262a1455084e502de31f23f7c7ef1049335e20d820b155533561a583b2999f041403f47ef8fde32044754cc586ae1dd464dc1f70eb11fbe02d87ef11d51fee1a58a7a8fdf1bb43fd89290e2a158c2aa848f0a9a326c3f783e9108624043eb8749122e19bc05d80cb02ca1d9409c835105520ec23f7c7ef0176032c66689010fae1d243b282e918dd326e376863f12021d245628917198a1caa455c0770f720cb2174c6c51156211c43e82e902d51756421887902d60ba445386cb069631bc3ae87d1097e17542704c57957e24223f7c9010e92245c3ea86c514121fbc5628c9b114d1fee66788cc8cdf11ec3fd87d10faa1f5c3628a0919a201cc0198119022a022462c8283050a315c33782d304061d9406ec35301b9334e25f84e098af32dc3ae835309821acc2db8c5699a31f543f787d70f3a282436281b51542044c08c872d005a15ec25e898b01c231e2346c68d0e55333e3768c950e261c54247854d199e32646458970999f19943308ccd9212332e55f8878998f1a941d542e980ca0e345a682e89403066407181168fa700e422d45678fa6159a3c5c3cf140103ce01687d70eae1e2c3df841f09ca262c35886a30982331c0798cc982e60eb2663c033005a32f2174c36705d21002662c6cb11561d24450411182220a025e8c6cb16c622ac4508bd11135326e1a58c9a994b16ec6524cc38b8a18b42f8405b80b6217a660c51d0b5932fe26786c0941f1b7c5074cbd86de30241b84cbb8f3e085a65cc3cf071a1012248c1a90ec50b662c185ae85af17242fa405f83ea0aa416c82d70922017a65bc02d04160a1237bc6a90dea1bdc61f87d6995f01a40144c7b8eba316614281db0505) (ReplayFast.packedGroup 6 0x397e104835c9cbb0bcc177865f1c7b07cc2ef49cb80da1af40b58be509e62f9c0c882f5081a0c6c5d581f313960fc446443379c8e0cdc4fa82b91c9a396c17982ef0cbe07cc71e4e5b9c8e39664d1816a9c8b2e1471e43379c8e2c9c19b89a3061239140b34b8590be2e144484e5787d6233271ece3d148f2424523890e9cab1c4435386e70bbe2432729c8911ca32bc44534e4f8dfe1c7a6a2c9171122243c6a288a69c9b08843e782f4951f088433d8a8e9c971b9c61c4e4986862b8a723c2b913ea01b40328483134e27fc2e78e1d0e0e061450d83e51b260c5c176865c9c8b061403f4e4393ea390637f8e3f98461c8271dc3091c7538f642f89090c3a243a71dcbab07c938e6484862911b938de01b8afa9c6b05940b4809100dd38ce0678be893eb052c38489f49c632edc1ad4e2f819a138a716c0cb19ad2f7605d8c248f470ff400242578eb21e8c12b43c587922f721d8c3c507710b4e1a283b106ae0b4c3894e2b841a2fa2714c55509d1389e11183649c4b01a417b4e238356388601981169c3f07cc1744e1d8e0e0efa70dc2b505dd38663848e1782960ef270ac1c900c301840b54e13830a055a5a7c40b080a0c2404c8b4e9c23199c707c5590e2d38363738d87147a1c54333854b12e1382e10381f70eb938261ca838496eb2dd40d94e0780da059a68ec21f1a392c965138a7a8433173410c8b24980718a46014e058da2184a701c14b02d138060a58bf09bf31afc2f74dcf873e012c0964d59818e37e262ec03515f5292e3718a4a8d0f173c62e46818d0211fc3434d558d9e373a48fc6d7123d340e36b8d0294131b546aa48098dae282221cc3971011060e1c981828093012421c4a4b8a42292a640c62d1ab119263758648956b0d1464041518e12054230dc61b1569370e36e8dc295631b8c5584c678b8a319a568c4d115a137fe611887893d701e44f54ab98dc62ae26edc6e31bb52cde3808b3697fb172c5fe4dfd82d6059403489f09bf707ac1364df98ac6138a6fbc22b06c537d604b80569be70af41df4df180261dfa6f7c35906ae033c64d4ded847a0d926f5c6a90e25352e1258d4a9b6b105c10985e081b3006406c4be3892a12da29fc18d0a7e163a0a8c151001a00242408be31b6a0efa6f4c3c505891ade35b85f09bcf098c3708cf69b5f0cec6d74de587860e0a6f1c6e3100d0126319804899ef18bc67b4d9f9b3e015414f4de184be377e1ea838297332e642014ddd8b9a09743064c338c3630ca6edc4d102061452254c4a9035e16826ecc4a90b3d375e0a381689bab361c69e4dd38952117a6e8c411082e24aa6e7c5711b9b30e435484fa83130e1c0c483829b9728d428a4dc98dce1ca26e3c4d50d81370621a8dc09b8b10342ee433f8536367c19f4dc384be0f7c1c14dc194ba36ae35f84f295f31334279479d8f3a13fa403c0b11b55060e1e183850706097c12d8db7066a0cec03f880703062be41624dbf8d9a1a3c3954dbd96521d0a6ddc6ff077936e6344860e9b6f356c2004db5861e0b126d9c3c3080536c63688c710ee936be02782a29b5b06bc1d581dd05f624ca6d5c183020d118e30684630c2936a629384f49b4f1604381873c9a0b34140074da584ce0e1a6d1c60708993686005826c975b18a45d64d9f8536026414f4d9d81a6031440d4d9b8dce2c1a4cbc22f132d366622086cf0ae217fc35387289b2f1b143964d9582f629a26c9c30f062607c265fc7030db632fa55ec49f157936461cd83609b1f219c100884c9b1b034c5634d8b95e61c426c4c209069202e41ad4d878dd219843894d858cd2083c6954d838686251a5d4c5b917510e261cf833b06662d3403f80fb071125de07b89769b0303fc371851b12d535fe0ff8213017a1f926bec55d1af703145974d6f8db235ba69fc5511a7d34a61ae8357017a033c3558347143a1d7438985510aca34a26bcc20f0cd235de1ab8d758d561c4a52dc6e114b535ce2468d7196361efc20e4d6f8d2a0f4439d4d6d8aae2c3a4e6c397139935ae1cb80fb026935a605e875c9acf01140074d658d5e25026b1c0bd06b135861ab86af0bc1357e0ff875c9abb08242f24d5b8372072403f4d598b8a29f43c98bcc96b707145ad4c6f889231ba041c0870106167a6abc1450a8d355653d824b0d5e18026a9c6e90cca1c4a6a8c1ad07e1353e22085009a9b092412389329a971b54073844109fe1ac41b94d498cc207e44954d478176032c3ac4d458496350e36889a884e70d0c13983ea9a83152c69fc6eb0e2934f638a8713091e152c3e8427386de09cc1ab4d3b8a6a1eda511c6290412104c51186a29a7306442004d37835e25c269ac329035e0fc2699c191025934c61ae835701922fa2697c107071534b63ba87630eb22fa405c83589a572edc1ab4315862a1cfa68bc1c903722d3468b4d298cc21f425d6c4131759349e20684f29a4b06844a54d2394ce21a2690c0a701dd347e04780569a3b08c40074d1b8d7e1adc5584d198dc2099c1c54d1795c2100a68ac50d162206345cb4d098dde3422689c209116d344625e84fa9a1f289c1b74d0d882e2fa2685c4c909d9342637889709a0f172c3604d0589e200840994d0381ce2b8c35884fc9a0303145514c5584123152623c5490aa6311a67fc41f0f871d943e14cfd8302163267dc6fd0e3d302e605886899f3)) (q (ReplayFast.packedGroup 6 0x229c53e8ad7122a207c37c8bad021a1a84585840d12122c142ee4bad9212189446e4ad7820a098c3618519089218c44f1861094fb0414131881f021a1b0c31785c514fa18343498cbf14be2c2a39bc3d9071512c6211848285b31344360410590be331440f8105079e2cfa082ccc51d3e207c36384b105b2033408288e885b3331474f881f0d8e1d2474d89fd0e0a0b64082ce9f198a207c3a4810509623a6c2c1873f0d2a2eb44a28cc089631d243618da71d36160c4fe873f0e02120c35e85830e92145c56b8ebb0d2a2512082ce9f198a207c3a48ebd0e021c0c082873707a60f44241807f128a12c42d74105998a3a7c40f8e9b1d7a1c0c38087050d961b1c3618ebf019a0b6408288a685b324fc45c41058e92160c39f8695128a0b6408284829d7f3afc3a485830e7e23a444e84830d2a04144a285ae9d7f145c52f8d0a9d7b1b2c662881f1d7a0f3c4534ebd998a3a7c40f874913fa3a6a75dc50b0b5212bc2264ad78a2e2b5a082c4b1092e125403f89d3020a18141c54e9f8d4a3084662810d103e3a7c37c87050e021c0c75d88e511da120c6be883911621a7c3528a8106ae0014389886f03e606e432f8ae115193aee74a881f1d3e1c043818a5f15b13a7e4758e9f1d293ae6255859a9d3f1b1c48786c90d86171474f4e859d0a23da75bc7470e3d3ad62e486c09d6710bc33d85f69d6310ac0074cc59666331436488f711d63abe264851709dd3ab6133896e998b3314755c6a5184223aa64bc5d3192d331642f8cc51d293aa621584f4998b1b24363881f0d3e1a943618ea9118e23fc47885c509923a9c45a8359019202e40b68c8b192a3312754c93b11993a9e38286c09d4b297c2794ea38f96116a750c6c7121d3a7e47b84c90d813a7631588dc9d371b2447b4e998b8a08a42f94e9784020c8c1424b4b96962d9c4244e9586aa1a945c283569d0b13247424e93946a143a748c43109e93a3e2f1840d09e93a364cb8a789d17361c0ff87e4809318bc0244d9f86360a8a024c5c5132e01246cf4e8987fa0fdc1c24e8781721d92742c51912392eb64848bad11b93a0e0e5816a9d0310fc22d4bad975a23aa73fcc8d122939f63a887229cf710a427a4e798b3a12242cf437989a20de254ec6e3153939de013843a9ceb07145fa4e73817203243b24e71866a1e3a737c44109f524ce0ed89329ccf00942794e659a9a0dca72dc161003e015a6f1c3831bc60e0272cc3951caf07142004e538ae228ca718c2091c6138ce719835c9c9b1bfc3904e479c161f42722c57112cd09ae0f5826a9c7714d438a4b7f96fe29c2712c39106c538761c88360954b1b8c5524c15982a18521bcc14719b20de405a4d51864635426b4c2e3077d352e2aa841316793516125836c99f3089c7124c019b6a1dfa5f0c3bd07e60d825b8c4130bc92cde6b487d0964f029c1b94a75864e25c24fac7d5063e0c9c3ba49cb869e037c1b9474f869630021baccf9134e2e62184c26f1cca38ec10c85cd0572391c448821f05de399c04e816a84df391c15c826f17c2272c5ef830908fe293c386833713ea393434b8a75164e087c17782f50636197c24b874f119a2424475890f122e1b343738bbf12020dd40c883ee964f391432f82f30636395a53ac3c30572391c5d582ef03ca0c64523cd5b02d509be723826f148e29d44d18b271396050c0b34b2784de217a53acb2710bd291e13782b91c8e0ee40a18e5884df0ae41388a4704de396c5aa86bb0e0a07c410f8d44948f0ae472382ef03e6087c729469d9a962372137c30704dd0c264fa82b91c8e39342418b710b9e1c1c52382f505e619740f9831b061239bc59b869d17be243c4538a7512112cde52382b913ea120c70e81431cc62cda737c2b913ea120c70e81431c8e39664e5885e948f27d4241865f1c8e0ae470e81431396173c726885f1cb22f1c523821f05de07c4736c31b048609fa523c9f50572391c7268bc7112239945234e598572391c4fa81f316e2396417743758b5e16cc2b68591163e147447789130c3623821b6c3750d4a0db2733c2ef03e20c1c1a04e65843227d415c8e471c9a0d545c28e511cc7086442f82b913ea391c72689091cc60ae42e6826703e20cdc4fa8e471c9a07cc5ef8a4f11d6245c3738bc71aca0d742f084df0e29398e15c85cd04ce07c410f88909c77391c0b582b91756391c177821f03e60cdc52781cd038a23ac4488901104a03345dd4b378572391c17989f509062dc459b8e3a9cbb12f407384fe9cab1abc350836e965b2cb43964e4381821d62527c9f5149e308c48a4a4f922a0ae472382f30dfe39641dd43379c8624544fa82b91c8e393419b821910be27447338a4f0b9a398c0f881f305e6197c5e385f91122242473287250dce1b1472a8b1f0e560ba472e8d5d0a6a16e4735c48b0f6d399644889171cd62f7c4668e65114d39ae4d381c902d539a60538d4c9ccf0ae418d8bab1cad398e19b82191c8e217c4e889f50572393412181e505de0c6c4488e631211399636582729cc7189c104827e949f391c4fa82b916aa2dc435e8a4f03ca2f9417a4a4f93ea0ae47238e4d066e17345b88b550d7a08645f383b9028605ac35a86bd149e18345fb84f308ce18ea723c9f500da391c5b8421984ba0862730cdd11ae1272e4f48b26866f0cdc5aa86bb13ea2dc454782b91395) (ReplayFast.packedGroup 6 0x396e158851b194220ec62688329b4b35b4423882b13be20ca66dc32315952ab62ab8aad154e02fc06881f90eb93036606876280c30c8c13f405980c2369402c8cda9b5b152c2ac897099b7336c72d889499b7245c158851b17430edc43ecb3107da165c58f43b791f2313445e42b19742215202ccda500c2016444a8893110e1b9c28d89ed111101666d2806100b2218c42a88610a361b9c4f6885680b3016447782b1182221f2158ca0d066e003c0348b1d1bfa05a409483b680b30ea43708c951b5a146c76c8ec5064608044a483f1068e06440cd81af02d6016466d82b09db3283419b8b1d14361af4383870909e6003c21884829d8b21ec43886e713d936b629588ed01fe1b9c5988e9f16f621bc56e85970e592dee1848ed919bd22fe45f8dad10c522fe45f8ba10a363b145408b7a9d8b21c462688689b4b36943a88cb29b4b018459f8da51cb72204443851b1c2731344444da5967e01846d28dad90aa213c28d8c4d10ad369659f8061174234144fb86e10dfa3a6c72d8a8702c934160948cb193ee05ac37d86fd076a2b6452f849d08752e8645883450de60fb4524893f075a0fac10386a4967f1d447274a2391c224645118555167a1c5c59f871493bf0d1437983ed149224fc1f582071d8922fe43e8a81117d0b3e1678cb110950b3e4ef884f10920d143798a4907560b3c1f549df93be32545bd83ed149231cc5d0893e96f73044434406180c2245a59fc6e90dd629ac20787cc93bf081c06a835c9283163c28a4379882608245bd406b8dc23692030cee502520de40308ce31126218445e8c9518e60fb45248c3d127d0186030830919c60fac4ef886080c31b8426b8ed90a5603fc756800f00c201fc50c814315ca01ac0b043799dca04a426b852b01fe0de44a08d19167e311e00686fd1c26059259fc5cd0a561b8468286c10a0a18ec74549419dca04a426b852b01fe1b844a084d11d2a02d40a4848302d6127c73e494186f23b9409484d70a561b843ed8b3f188e250259fc011001d1f6e425884f068a1f6a4a0c4f70bf232546828e3912822234442888108261bcc639872d07d60fb40448599167d250671c89410d5e0d1445788b70412310a4a0c35906ae250406086f307da36b41f54d058b8a1b0426789751dd5311e00783b58dfa1bec241806b02d50de63868ee50252135c29580ff0dc21bfc1bc8c470b9a099c52783b50d8208ec2828b790ea23412623ceed001d2dee2f08aa7186216e42dd8c46954f104c5bd8aa693071d444c14eed8dfe018450c4eeb8ea21c72774c41509c12e860d781f717413b9e020800e9dcb135c29580ff1cb525064408941116d3b1e4ba89088fb7212c427800f0de600443ed83589cb71b8474d8387070a04b413482671d8e0f8c03c81851cb53b1e1eb807f0082023c763800e9dc71bfc38e4e4590ae2154722882a9dc332543db4edf818203546d643b782861b8450d807f076e09a41c14e9b823e3a6a660c6ff19813b6607b81471d3e0592763c14702c1283607b8a0c9d8b03046d643b584ce07c468c83b502c93afe0e1806094332864756c6e104d20f541c54e9f82523a6e0e189a09993134408180b5146a376a3b8ccc90ee13a4e26881031d2602d274ac6fb1a0d3a2e2e68ebe9a0b1bfc51d871c9937003475641058d8e04144874b67872e0e1a4c4c147016904163658105114d1b0e22d8a310075041674f86c31d3603fc7458104903f03fc28d8d04820b041442f47db81820fac1f68dad06ad1a960548dac820b1b2c4538e9f020a207c36183cf1d3603fc70446a195c221e234fc06702d5041608289891d361a7c28f88248d3f23343508e9b13121b24363869f0d4a3a7c28d852111d62d9c48188d70c560d6464d87130e2a1f143ed848f09be111c22b8a3109592d9e4c486a11d3e3a6c28d8ec711d51a8674d89890d963b7c74f8b670a3614843504b679dbe207c74d89890d4a3a7c28d835906ae08245b388e701a6326c4218ec51d8222da59fc7cb08ad1a86451889d0d42226a4c4c8cd1d3e3a544c48b3e9daf109424149898d86207c74d858301fe27bc4c4850d0d7a26e41ec8b43010223ac76b88ba9d2b3b641388e949db33b644808edf1d8f3b1c48a4edf903e1be43528949192d3b760208edb838604ba76cce9b13de23aa76bc69f0d4a05b464a8c9b0ee93b563e5845c8713098c1c44ed38e0a3362768c435046a17d2767c2cb05e51a8610486a09d9b03fc4ec4ecb808a32ba764c51b13dd3b1e34f86a29d8b1a7c3528c9502da1dd419483ea9d871c0c52f4ec18e0a330275fc2670c213af65a189d69d772fb452f4c9b8d4a0d641ab80190182326a755c041026d36b60cd8dac9d43013403f4e9f820a2092745c39704c60e1a6dcc0450265331631f898a8d431a846624da7848610fc6dc4cc58c52310a660cb1d143504160828eaa94831854520860c820b041474d4b338d26172c30a41059d5e041253ec7451965041659988eb020a3a8239ac6710be9041636588a70d86041440f87350726098c1e783828e6b23343638735121d1fde3808bec8e6b1b2c453881f1d3629f4480810504e21a7c35281ad0e6a0d641f880c901720d5c389871505aa152c74589088e6b041413184c90d8618bc2e28cf715ae183438087030e6a297c1c585070fed2b5e2e286c094fb1b1c74d890f0d96)))) (q (q (q (ReplayFast.packedGroup 6 0x1f6a0d8c0630dc603fc28d81b111de23b459882b1192a33b42ac854b1d3e24145bd886e920b354c69b8adc836314840318a2300c6338c02c81b1120a22f43798345127e0fb45248edf07d52416290844d01fe1b8c1378e9f1992337a0d8cce3182221ea031c05900c6220c46888c7119606c441a8905118a15c46008ac6920b20d4463851b1ada230a0d8c063118e2344428888300b2232c310810d120a23142b881b1158f230c29388c1088237323ccc6a9187106c646388d10ae2056442888cb06d212f465a8d110362211c4358799115a1bcc1a287e90bf61aca3ccc85111961bfc64788c9041225fc51384df06b506c6563859d0b3606d4690808b0f0e1e640d84905918e214444186e301fe146c29088c3089a23041bc88c9120a21ac64786bd0df61bf474f8515090628d47034cc1836e0582482c8511106211e5408b3f1159018e031888b120a21647888859021a05646588c11116a3304439406380c603fc06d80591e3e391444a8863122623ec4238d6d183a2b2c47783290642149c4708d6308821d8c2b985009c8b3c7c03180ff01b6016478b885d10ae39142b885271a9e214a78bc06301fe036c02c8f2106d2016403180ff1e3e036c0868f1b1d7e15c465a8f169e472cfc7854f21911e22242b88501196a1104443852711093c7e031811f167e27dc0b286fd150d3c5665a88ea80c7018c4804f11907a3bee60e8d63192a3bea658c6f3068a0fb464a816d16ea02241f5406380c6245a0f5c1eb1e21018e6588ee51962018c02c810d1e2a3c6e2938f1b1e313c762208eff09f53c6e2b88c391aaa1cbc37786f11e26069c4208441106d3c66650883a9be30d741428347069237c278ac3690a56114475f85711e2a221c78bc83919da37ba78ac3691d7e344478a80ef111d3c562b88cb506d22d7e25e857118721cbc37786f10d1e2d7c7894ebf911220ec6b688e299633afc2938eeb1d3e32c2789c3ef1cf20b6c19084410f6d3afe0318b3f1e16016475f4eeb8d6a27da75fcc3d187f313445d4b5f833606bc5af4c3d9112238c47a88b30de6292463983ed127e36fc61e4b5f9a121de461f87891a411f6e67680af0fb61e22498c32707e11f6e676872f07da1a3c0d78778876b0f541c0830d07750b6e1f78e790b3e0ca462942cf982221c211dc14716be01fa033cc1110dd018e03180590a42113428d86e3070e0e14189826d00ce369411d884b10aa35b4415423b8dfe003416d40678dc6018c1c38059070a0c4c13681ed0a42113403382cf07c6063428a86bd188d019e3718e9b070e0e1418986ff142e01fc096808f02d5018e09480590a42113428d8063109621546b6882b00ce146c03188550a42212c6b6882b00b211346648129001e1f6c1da86e3142e3c441ea8ebe80c70164290844d1992146c031823b1b4a1bfc16dc6e303d60f5c78382b912620efa11dc06302520164290844d00cf019c16786e305b608ec1c581ed188d0b6e35e82da988f1b042678c231dd508ee371816b188e08ec78983e3030a0592789cd930d7e0b6e28a8a3502c908ee176872080cf1b8c13786ff00ce07ae1c581eb0775019e37f8a170dc60ddc1ea807f04761a1c0b2814b00ce05aa11dc6ff047607a436084cf02d6318c033c0670905018e02c8521089a33240958b470a360b6c00780631b4b32844178da51071018e3718062926328d4498815280c71bfc78883d707aa3c1c03f80631e2600a44c184370cfa1c82789cf07046a328445fc82f107220dc1bc883e85b70164290844d19923c4c094816b05b60b3e28d82cf117e221a789c44d19921b8c37f8a171e220f540078ebf9d7e01fa788c38b07760c341364f0f8cea3baa786c5711969394e47c8e5311d9016670e80589e17215c626884e9e130fb40d38eed10713c1e1f583ed0646069c4164d8d81b632d2600c5571b190166466890100b2224448b8ca118013c162b88cb51e03036c1c34c019e063c0429584d70dc2098c781844b19ee0e5c086838702462eb41f5831b053207cc1ab835d0d561abc1a383491872235460088f29e070e5c13180510c620a8418d83ea9e030e5c13180ff157201ac1f681911acf359c0964def9bde1cb20d2c1a51bb137be60e86ab0d520d646f784fd0f0a34823bdc0af0f0a1dec39686e70de215aa77fc6b1098a0d641ab820703ee1dfa77ec11f1d3d0166466805912013bee1f68e0b832a068c3b14d639c1638ca60ec3491ac527263778c1c80b317e402c84510a42149c4e488951096222444385711a2211143e28efb1dfa066c0d78c95186d3bf62ce8e790a921f5277dc6ef187103be6768d6d01de20ea723c0c1091a391c1ab4ef38ae232545988a3d1de637224e4c059122e149c4758ced0a4211442fc8369021a3bec42b80ef8ae2344465a8445139202be69080ef015e0d6277dc5210bf20fb464a8451033606bc61b88f71a2315c46884ef5835e066c64a83eb064621c461b8d54998f15c461c8d5516ae166c37786f1088a121c6634e5b869203ba02cc0591cb63bd477cc8951126366c4174ef59d8a3bbc77a8ef790c2366c4154ef58bf2325477a8d9b12293bd641c88450a361b9c5988a3d10761fa4779c54b0ab23bc631f87b69ddf35b4776cce3108938ce71983569cb7016459f8e5b194220ba72dcda51cb53b96650882a9cb7396c762cca1108d) (ReplayFast.packedGroup 6 0x2cae5fb89f688cb0e44448846510bd2ace3738571166215642a58dbf1b9233b43458971035e0fc447dc08d0b3d1196026810d08ca036c07f88fb194220ec2b88a999dfe13f247dcb3f11f528b676c887091f7056431085f906d2043448c84ff1db21e0227fc323040237c44a4446588ca2692235cb1f07da069c4224465809a2cfc136c1590bf201641b4810d08ca058c76c891882c709bc37184ff02c60e2c13681ea88cb188423584650f0111ae191820115ba11ac142478199da3254310887b10e21b9c59887130ae2123c2a58d3688cb1b8c608846488d706445b4446599da3254310887b10de1b9c59887130992123c2a58b2b1a6d118611d8ee68577338c449404d809a233213ecce3119d09b613686bd0e1201f42c7850e82c70f5c1ea807f1d423b6a026c04d19c631340b18861167e213a0b1c10d06d2049e688857116be32d2026c8f7009a0e44448404d9c8a01642328a2d04fa01642fc84ff11f6011c689804d024e1e043718e9301fe0aec0b1427d91f6344c093878107ae058e2fc86e301fe00ac671827d00fa016427f804d008e0e2c121826d03da058c23085f308d61a942db86190c051a9635288b682c717e427f80ff0dc62ac4559850d099e28d40b1846b1696311c430820912150aee3718377031a061428786bf099e003c0f881631a9e0aec54c8c1a9a9f2d2c5bd427d80fa0f5c1c5824304da293c59f887b10c20c8c100827c9a2701642fc84ff11f6011c3c086e31d2603fc1c88ea11a26003c132838b1b2617245c24d1b95ca27523c0c0590bf213fc3718e9301fe07cc3c080471a26003c0f2838b07ae07cc5bd4d13808e03fc3718ea1001e09941c583d516f7292445d4b1182ae05a2516c5f909fe03fc371843f1562346c5598b110a1a133c03e8079036e28d429f812f071600ac023824304da37ec0f283c102c6344c235ca4916f6213c30e88b682c717cc2f884250f9e01bc0b1446580b217e427f86e31d2603fc47d802b008e11ac2328ab11a362acc588850d099e003c03e8a350a7e0e2c1218dfb03ca0f0430b8ce3145a2dec689c6a51a26213a352c6a5127d2dee5248281109d28b62fa899d92ea245247dc0590f0303fc74f812e89ff03fc371844d15622c44286807d00f206dc29f812f0716368402b44c5898a029c27f405980b2245a3b3c44111b9016602c89008e530fb41f58089063e2dd221cccc91459016670e805887c73be427d405980b22332031c045199228b4096405987c601640868b7b133a018c06d80ff0ece0366783815901b2223c4428d4f1111036606c8b1f1221036621c84fd0a021ac435484c508821ca446f868b1a7a0d5c1ac878101b110e647c88d50dce2cc46e48dbf19da15642a5868b12e206bc6ec406396f60f8c0318059089a23ec29584390ecf15c447c88d1166110e61b4810d08720ede7778a231c0e0edc6768a3d16623724057848f0a961a2c3b348fb91f63b7a783cf1909fa3be6354872c9de73bbc5b085711c262222777c72d0d521bcc27e88b296f70f8c4ce83e316f63bbc7794ef78a362222779c5711dbe3c62777cb7b0ae20164226806311f6222459f8b611c270d141ac83570d4b00641a286f3075a0fb435283ea96f701644878e13134b32844214439934a3a7c21c49a5872e2dec1cb89e5008a012c03f83d713493b7e28d8ca11071384e02c844d00c623ec59f872d0de6384a74fc19107d9384e45788b31b9b11046aa4d8d8882116a664c04b1c250f8e1f18e9f0a42332476285711b1a3732762cce311f133267768d6d1991373603185211b9a01441cb89e5145e04b274fc3e309ae018c02c844d0a5623ec7844cc99126155c59843e387c633242908e4781b6391a74dcf0d11e9391e6f78cb511ed39166b6884299933bac6644e13838604b2703ce13110133261f18cc900c537366e68def8ae223da6e6c72d1acf1bcc45d4cc98a42014426b839719923afc2b889671085332674d812c975f12ec3548baf0a292dee69983ec87c7018c1cb84d70a5603fc3718385070e0c4c12d8059089a33240078045025a05fc59f83e2944722e4489c6f30e5923ee07f86e3072e0e1c74d8cc904b6359a477c68b187523462cb83ec80c73874031489599c62442431c3bb070606c61868dfa80c7016408680630362220c4688851118e232c4678d9b19c6230c28d8527118a288c46041b183622402351c3eb07da0ca45ba41b180c601641b481b11df23b1477b8eef0d46149c5a3851b021a3c6478382cd0ae2325467688631b362cc451e85590a9634dc42048638ae237bc42246a39072366c47641b180c606c444a88930d46392c44446a39126146c67188868363018c02c8369021a06c4431885d10c233b43738ce310aa146c293885710a615c43f484410d1614042b9cd3d0f0e02ba0d8c06302b201641b4810d03621a8c5bd891311f623bc3108eff0a4e238422084fb09fe38dc2b980af0f1232543bc4b7b80c606c4086836900b2056435189190a4e21f447a8ef3122121f60ac810d10fa2dea69bcdc90d161f344b8820906523486041828496f723e451188de958f304443b4a238ae23c7248cc8e911da238c3738b310ae23bfc67687e90ab2152c27e868b0faa1e1405746a39446246447d86a30aaa2cbc35586e90dd62d5c72387169447135c1b4810d19c6244447c8e530ae2)) (q (ReplayFast.packedGroup 6 0x23a4290844d11b62d1c58e8907146a1ad41b281f316e22a9c32f85550e42244251ac413175e13842aa8165122228d428a83650d7a07cc390865f16e12c761f58323157e21da4efc04d13be279446085211189279608689e50a42227c42b8a2d8c42292a4f2c89b10a62d1c52549df809a0e8409284510a56113458e804d074204344ef8a2d10aa279442d4ba1982617825b4c89d16cf338c45449df809a0e840868b6710aa338c4308eeb13bd2d9e3118a4b16c30fac19188e6963b226442888c304961d3c4568919156627944644ab392ba0d9254cc41312fd28b63118a2d1497092c53d8d4514120d3c513868f0aea03c43c2878917a228ce3bc832904ed28b644e88a313cb104c609897e93bf0d9411b8223131326240074061849601824c4c4d11b9602d248cc4d11311239e55f88668f3300640ed877e88d7354c6d6871481b3083c1ae404d809a245a031c235195d01664b084ee809b387448088cd00c6013402c80d911ce11ac48c8f1888d711ac3708a3301b61e6413186e111f22cc41f6859713c637243448a4088d7288c1db80db0f310ede13186e116cd036603189df01b20edc2b8846a876f23e46cd883a81b3016452586b909de018c4ef804d072e01641b4810d144615c4516804b00a20edc06c80db13ca01fc0db8130945b018c4ef8a231532036c0938ab31ca50366511857101b23a6c4828a2c953301341cb80590265292e4ef804d072e016451980db01f62a640258a4a953328cc07d80db072e04dc0e18a4b80fe37847794a33872e04c466489a0945b237c67188d294473b1447149df93be0132031c06311991e662b8879909f9260e3178997139924662b8804d072e1b84131891880c70164026806311ce098c370839711ee15c448ccc390d523c0427e48e784c61b841cb80ff157226c46dc800e8fb7239c4468d6d107d11ce02884290c6611ca031ceeb134a01343ed805913062cac031453f881a1792031c39700a2246429f8889110e15c47828cb504b6097c06d8063001d14fe1cb8051144615c4626853f116232d406d81328a7f0e5c0288de10dfe285c03f81c30a7e04d2511c39700a2238c45f8de10dfe285c03f81c31c8e04d24efc39700b211924c1c39708c9246607b8132920b11041f148418cf239f23edc059009a0e5c2268841021a1d441b48e4f1c0e22fc2b88a23117e15c43ed8ef2917f384c459487d95ce04d2420c0ff1a291e06184800e809b240402688cc8ae70a940f844d58dfe260a229c54309a909b62ae8b2e824f225447440ef81de223a026ce1d009a049c42b857104da2c7c430426d809a049c7914163897a114c5ab4127809a212c02c8e13109e2cfc4308ce313de2152057c237044626fa026ce1d009a049c5d0804d024e381c02c810d1656058c1b48ced192a34d44ef8b6111661de45198789015d049e0268059024e09b44f781628563384c45e426d99c622f44ef8892824f01644f7812682c70ac44434127809a369407f86e300b227dc35e86fd0a1e28d42c781b702c903be4ef88b8809b38740268efb11210136026805906d20434093857102c620bc60880ef1dda1e0442240ef905a20bc27b83690dfe15cc41c826d08a203ba2b9c82d076b13bc2658e4082c7049c0268059167e0ed40868369108215c42b9816301b632d454c41639db215c46768c9502c62c7c4764163859a15c41b4810d19c628cc0b180af028e1e2405a87790d7a020450d457386d204346768c110ae221ec3738ce3147a15cc6e448418ae2223c44a89110f031b9c51e8dc919da15ce77f863f0ae613f229fc0db1e29049e0268059024e210441d8c11105a14fc77689ef107114fe37f89ef04da03fc5258b6f09ff28d429f83bc84db20dc3158983117d049e0268b3f024e3b1447c88e3147a2cc46768c950a96123c4828a2c824f016437180ff1d26049c7568c1102c6338c4f7826c88c335942f0426d90de398c58e800f00fe01a40db816a82c73ab443d8e63001e01a476e807f02863302093c0ff1222058c51e8b3119da325443b854b091e2412026c04d1201019e60e8d62809b2334093806700b2344c093806709ae013402c89ef06c209b2137c97f10b509b65b48e06824f0164026846500ce2cfc093885715662182093c36100b211940938f1919422acc422412780b21194093826d1566224a136c05908ca049c2b8815909ae043413680db1531049e50681590c42135c2fc8059021a222427f878109ea09bc758887c80cf0164026806706d20434232812708ca387444483b59c96224a093c5f91942049c48c8854824f338c762812710c1019e026805900ce0ed41b08059110231342328888876b0d8444384650dfe22242b88a3312ce036c4178131036e0ed2033c04d00ce0ac41aa85f900b20da408684651e16049c61e40679942016402686ff0e1a306c42a883900ce285c5028a4f00fe070c2308136983701640268c1a876b04cc09883b5012e01fa60dc4650dfe306c4158857142e15c46888cb50882036c4298133076a3a8260dc4650dfe0d543868369021a18840938ebf1d3e04c409b80f70056306c74b88709837286c5278ee688cb1b8c07f81330262025c4d0404d919a1194026839100b2306c4438881189a27bc4444c1b88ca013460d80590562344e4f78ba0988f08245244c1b88ca013402c8b698562) (ReplayFast.packedGroup 6 0x1bbc37884fb1e261cba19bc831105620ec41b8571126e2e8a092c125118e216402688a101de20f44728efb11163044439805f12060cdc29088f109f223fc5638579107e23f45fd88c711363bec445805f1206229466b8c8713ee0d2c37f88b4914b226c06880bf1a9a229244dc32903460fba41fc62d0b8a273a416c6e513ed0cde295810d118e013445088e509ee235c31583a1182221cc77d888b157e23f42098b3f116a0d2c379874f19e205b41f5832904ea3a8a092c12511990b6e3968b25144e1cbc2cd86ef0de20dbc2528c1a824b03bc0928ee482c3034c497412581de3c24077804d021a049427b85710a5611444478839034e365c37786f105b5049607788f7194214840928c11105a20dc3158839157e20fc4fb86e511b60d92092c4d5009a227441881a71ada155c43f89670aea15c444f8521113618ac2548c0d155a228c56e804d11cd03be026810d02b203bc28d89e51142216446388f113c2240c58f8c1104e615e4439888b06c204a40928161116a33c4351416186ca0cdc0b049e193ca231c42c80ef02b204344f08361111632c459f88b493cb2334077851b009a27946188d0590ae392c4304c31986234142b884f91747248461c8d55144e1cbc37786f117460dba682c51b11ed058611881609863146c44f8e4b11512e8e12489c9035e3c4a3bdcb310ab213f4676877a93cb03bc4f0836101de146c4f28b778ae22b1e4fb86e51b2d29864fb8a4b98c628d635e8a6093cb22247098b3f116527862938d0484f3009421d40ef81de231c02688a110b209e413983611115211e4bf89e081df03bc42f43798aaa2cfc46740ef84f20d84077412781f22462077c04d021a03bc44c888311862d9409384510a4230c44624127935209241218b651196184c46181590a56230431583791192049c46786e70aaa2efc58f872b036a18fc3448c3b16f2168421f8e3716ed049e46188c10c560de44648847108221aa077c04d01de17e409384510a42279444e888711c615c46cb86ef0de226a449082db049206bc4e449e58a4211442fc804d13be2224139889e824f0134093889d04e6221a47ac5530a922ea2474cce312290f960bf83e4824f013426a812691b7365c0f98ba089ab09cc448412790fe226c6718e13182218ac1bc88a9112e219c26a88a281df013408680ef08a21484093888f146a23a2447ca3513bd049e4f288f481df0134086852b09ee229c5a380ef149623a2077cb47009a229c29584f7021a223c0778a4b024d223e525888f11b60de448340ef821a292c0778ac716c31bfc6474001895206d43ba876316c21e1c00080f084f309e4480416182c2003a452cc1311492df624785e4914b0dbc4528a269467052c0b248a586de395413f86ab176e178419483210e5618fc20c8b7c8f27184430581e50f2513e61258621164a351472a84f88743092c53d8b251a8a28241a6834f02ee1a3c07887850f1228cc3ac4279809a0e8445285f904f2226442888c3174614ac46284511863344422287c70ffe30c247dc08911f530c62b88c39144e1cbc377836f04921a425d1c04d113204940948521118218ac46185f91a2623246188d1510d60d9436f81f3043e2a9c007855509a202d40a4816b119e3a545d14d15882608141568aa70bc2154c2a486a71caa306c3954c319186104c0088cc110d608145538c310bc2154c2a486af1752029c1b84d138b8a1b7c55984d1123202d436088ad02721b94663c34b075909e613c885e93c3104c2f28aa70bc2123c2a486a70b7216ec72a87d10e560c0c3d2825484f309e427b852b13c222920b0c147016a058435e8d68998308c41b24c8786de0dc40758d4c8a0b141427149e18bf2114447589df9a2230e422286ef0de2331c3e285530fa916662b68d9687e330444364279914a01341d083f113be17e408682790a56238c47984510c4e34d41f6819b1dea32541b2876313a21dd40f982310f0e003c0528cc084f317e40928129021a148471c8c9507da0fac67681af0f9609e446987751392166422e803104ea26265e8836e84f332542fc83ed035e33b41f5832319c627242fc87cb1c720d940f989890462087c13c800f0ec6029448c8787190e22ba13cc27913c2242a4e4cd9713921cba660c0f106e21abc5e88caf88361782621c62707de09fc142819b035e09243b1876d007a004c66b42798826115c22d85990b2a0fbc13c8aa6987b38e46cb8b1f0d4e21ec48588df040a310a4f0c16b05da27825b0c75917a213041b880a709c5262671c887510da26245d085e10d4e365a4c4c875082621b2282ca270b3a0dbc1b8819b035e39a21f8c5f9157e0d9411b82230a0a14ac438845106463bd41f84505824a0fac191886f19c621ec36f85c5131214143608e950dfa120c33b8e7c93131b7c4c449df913e2274290889b16c2228c209862b13be2ebe6098ba18aea15bc20985e1154e1a9c2dc85530b2e1cac3ea83ef05d20ca43ba49df8e5a1a9c5d048a5809a277c27b85710a5611445d7885d11d222946cb8cc70d561bbc37885530e5e0dbc60dc2490f6d2ebe4ef8571009a2ebc44c8b2510a12ebe02689df183601345d74c1b8ae221345af8854975f043451a4b5f9b2e1aac1b78d110bfa1cba51ac5711872355451386a914f613f45af889c93bf01341d081250252277c42e88cb11ea))) (q (q (ReplayFast.packedGroup 6 0x1e24078807500e206d46d886ef188110de1ad80d501822104464862508262a9c47a85e0849b01cc126852b08a204941a18379009a350c1218841087226b43dd84368873350c12184510686035421bc29f0b3e277c49081af14890a7e02883550e1a3afc45f8a4f07ca003c113806900522a0c2338427053e120c0948a32865f04a421c8437065e2b3a126c52109ee04941bc870d00e601346b68e051a86036c12188410f0a1eec1268e130f0d09360f98d431c0a0b341aa8271021a093405280c10982139420684130fb61a945278ecb001d1eee1aa870d0022084c3ed86a50f43293c1f2800e849b076c12680070c4a1e8410a47859a86090c70280db1ada148427b834314920d6c06a80c10f0a1e1e3868837115e293c1f2800f008a089c66e8129143e10e23c2c2cd04e204345d6824d849a01d40388575033606d46cb83ef0dde0cac3dd8c40849b03c43c287890f0e1d643e4824d049e111c3b18a3915f50de60928343021a0de4461886f06b238146508af1014e07ec106877e86f30494039887909fe0de426ac52b118a34442b889a90e5e13542fe8a0289ab15c44d4872f09aa17f4465437986860de4309483d882620b21bcc4f7021a0d641ab80d5018207ec3af878901e231cc0da8379115920d6317890e905b189442347b9844e2e6a3c1c39d1975165e08f8129087216561978e1a89ff33b41f583ed063e0c9c3b1877509fe154c2cb8d090e5913fe58680d51c8613e65f481fb06ad01ce03989008743188427c83a084e72cb4309407380e62332077c3bb09fe0efa039c07301de013413985950f72341441a810d0f0620b42cc88f88953120c38384a8906b22a443f8365106a228c4e18867043e08c402c483586ca254c4ae459f8ae2365c35586a90dde1bc41b7892109f61cbc2cf83030bfa129e34887b7100a129c3be482d8ae22e8a3bdc027001d15de4e284490aed09ce03980ef009a16543dc8d0504e6135c08688a909de227c77d84bb0ae21dea3dcc0ef165601ca3c1c4f9145916663738b3111a2365a2cac07301de27ba282c0c1184913fe0c2815289ab26a46888da70e5d0f9637f814719b20efc15a83e502c912a60a38df3090501ce03988cc866f092c5ea432989be2ea42f042cf84961d3a0b1c57502c608ce17e82ff18f60dba0b1c08d01af01dc3dc832a80e73284421807301ae215c2b88ac71a09035e0398125009a043406b816311c6392c47641639bde2c7c5928a2711f22a2c0b140d780e6035c5bb88e281af01cc26a8125009a043411982cf0ae223cc1b286270ae215d40f98ba118860ca4190832301ae1de4438878913a208c407880a5001d0b3e3968b25144e1cbc35386a90dde1bc41b7824902c623cc31382db106a14120b1c72f0e5a1bc4377888f106a058a119c3370ae20d9411982ce87e301e4037407380e6217a19bc82d0e590b6e1058cae80e701cc47542758d561abc1a6834f176e1cac2f0863f1ba1035e1b8836d0d561abc5db82490e56178431f848d185901ce27b84d5024a03bc0868a2d07e20cdc06b80730951035e19b810d09ee28b41aa812701ae01ce2b6856f04ea114443b8911120e1b9c5df862700e509d62b784f7145a38e413a88df11b21b9c5df80738cce1cac33087b70eae262c03982490ed20a0c13b803c84eb15d42b684f704ea0dbc1b686ab069e036c39580f10a1a1e2421f8e3706ca387c3bc40d789ee28b458f8d97144e244448586e50d521bbc1b880db09fe30f446f830905b6104c0078c4109ca00443c180a701ad0cde08684f7145a0cdc2ca883f112a15b443b459589ee043419b84a90b2a338c46f45958aea28b43158275157e20f2254cb1f199a365a1f8c10d024a13dc51684d501de0fc425484510b3220fc2b685750b2a21de224857716dd165627b8a2d1172288406d834b09ee28b4483836503e6165462184d1016a0ca409c8c1e907f365c513872f0de60dbc1b886891172090c06d86df08922bdc4e2459988a2043427b8a2d0dfe049c1b28595089213fc2bbc0db0aed16560f9890718860c8c68e8876895312a436f859911b220fc4578595182228842b6886d01b6274428784d110b33304007483f821a049c1b281f318860c8c68e886c8b3338e408684f7145a2cfc2ca857504ea1d3c5d788b68b2b359c6cb44a9889a27dc77586bd0dca166428543f1809a043427b8a2d07e2312458e43f189ee043455f833707e228b43158ac70aea20f413ac249048e00042cb859507de0ca413a8ed4800312a4000877506e22f443588ee8907b1d3c43483650646328a41ac5530f6d135626a885e8aef1b7c1b6837104861aac513872b0ada1a2460a44ff96de13fc4e244d589aa049219bc1271565049602688a681df013407781250a36149c19b88a110b2231c41e88f111ae18ac27c889b106a15dc41f89030dce28f43958b3107d6123c662483f918e30444398a6111fa20fc4fb86bd0dca1bf4279872b090610342428a371dc120fe37d8f0e906b228427c891f144e1cbc076836f10570c0c4e44337824a146c29380ef009a0cdc44c8851106a23144608571034a247c61c8a270e5e0b6c076836f0606156c6844337824a149c28d80ef009a0cdc415884d10ae214c2b881a71b2e1aac1b7892107de069473c82fd1a1120ae02681250a36149c0778337034e23dc2b88d970d52) (ReplayFast.packedGroup 6 0x130c27d49df882e116a4e7c63310151c9e3438a5e87c710d427a4037888204141f18726806300c401b49c9891e19ba4dcc6c506f126a633385dc90630d841c7836512462c8c418498b8cb207bc2e84453844a0d92059c0b308a52466081891892cf05bc63b86ab06e105ce0ba8173144e0dc2423c3ed07d6022442344bf863e12fa36ac62516e10b4e37682d2866f1b5419b49378dba3af2499c6e11935236e37188da920f1be475b4273820a09ca47fc6d7190d167e373859e91fb1b744dc47a384e21e8a40fc6e115ad1876264881e800b09c400243378c3a0cda367c6cf1a210e26370838891eb0414581404d8b8a0132473c39d1bed239628c8c6e91b70e5476648d78dba3a9a317c62f1d3123460e78dce9197172454748c7820a184a39bc6dd0e6d230636e89e6917f1b6459948b58dc23a2a24ec5d31cfd09e624e827884d70c3413544e78d5a139a452c0c111470d241ac48a19c6620bc1ac47f597a20dc21bcc37912291f7e70283ed125e1f7c578437986f209c4373872b065e164c45083eb05fe1fd2450cb310a9a157c3738b1f0e560fac1f6857905fe12fc04480d6913f166445348378dc20e0a1bcc3791229167e37786f10d52167a1bcc37910be20dc1bc885f1df61b9c19785930fb50de648a83790dce217c5988c95147a157c2a68ef10e55225641688788fb71f6c396488f9c3a229a445cc5f022d0de644589150ba61b9c42f871306f21b9c3898b31091e153460887cc9117222c48a86e710be24246df86e70e262cc46458d870cce1534670488b9116217c1d088a6911b1b8c53f488b912221de70e882490df19342e84787832e1e1a41bc3ed192a20dc24844a99bae01b4254484782e22dd2248c197092120b6184882c90830c246fe483f80720a0a41ecae51c2e120a41bcb7f184120be00e8be886830ad41a0482d86ca08c4007882b828e375c0b2806d00ca275438484a88fbf05bc09247db992a0fb40b886a2820304040a080b48f4f012c09b47278b6e110425e83690d661f6c6198dbf068e1e9a1f1c6a70e4e0f8a3edc4bd06d20f8c3598b3b0af2396a3e4c1e9001d1eee6f3890e8f43147c23247278e4e17fa0a6c14d00fd1e66548800e8f131b84566478783521dd23c2c22314151dbe0ed874e8ec322a41c78860865f1c941f4832e8ebf032c63f4735807218ac14246a58cc21c422cfc76115e50cbe19789008b330e3c1b045978dfe0eea22cc45908be187c22344ff8e3e1bfc60544e9871e32ea197c93b065d12ae33b8720807f13a42d08119010e09ec22a84ab007e1dbc3ef44d588362fa225fcd5314e9119e04181168873082410087cc886f12fc260813e884f30847158a7087df106427443e58b8e17c21bcc63f0e550cbe000882485771bc4158c56f0e5909f62458b7c84eb07dc63e424d99da27d41f541b79a7e35fa0b1c6bd0e121c1c7524063808a10d403141258032184c0538124815f10a40578a62824f049c59d4037806e3532000c001122d04961f583ed024a26a2093c7c50889049617e808912650006000890080e7171c39a404d8c5e17ca000c8cd00e62654000804d0b32224a000c0010ea203e638f80f18e461af437e86fb00e32f94241404d824a000426b810d06860d646a18e0519422bc405387988003000402688c30b3223b2026c00100e60134466824d16d203c40388a2281e32da407c83791e1206dc702812701b601a41138edd01e2337207cc163065e0aec158805106ce04cc10d822b01f2003a126c24d19422332126c24d04f906d60348227036909365b3824d04ea14841974379856232ec15d432f85760ac41b382bb045a07cc1388ce311be20f448542b1873a0aea126ceed02c609d40db812700d2089c2cb824c84eb14ac2288275144509367768163036e337409341b799c60ac20b1cce309fe21ea093c1270f01000600088ea81e306440db83ef00fe0c6c70d4001919a00044ca80728003000444840718ae203c46874001824a00043868073009a38146a180db00e213fc07888bf10e23afc52783e5001e01141138069025e2a0c0b4819102960fbc241831b159d03c62b8859f04ea2484688872f035e11044154071824a000477589f70d7a1b94139400180e603c40008995110d00064668071024a03c403980010a56114413a87831111000603880730f06049403882cd01e201cc1388001105e069c2ab896707de058c2d040018a4203c444284f7024a01c40398271009a0434420888d082620b40008881065e337408f824c8003189420986f30e9e31cc6cb872b03b60c0c51b80011876310422f8a390ef90cbe38687a080e30494078807300e214ac2288275132a222213ac57116be277a038c12501e21484039832f09ee09c40868275132a2194442888d082620b40fe821100e2130405384e484eb26541b88a270ade1abc4328885111a09d431284130bba0d4e16a83ea84eb2214446862504e90a7e116829e865f27dc6138e7c853f0e741af40f1824a1c34039804d06f203c44618e13116238146a18ca101b6090c41c8a4f07ca003c022822700d22d840148a83049a148414f84270b3e120c0c88a32849b089c022806900520cbc66e40f186f20494039824d09aa0d0c08684f70a42230421b88411192104c0ff821301e201c430941b5930a0bda078c0c106a501c63b2875f0eb2)) (q (ReplayFast.packedGroup 6 0x20ec23b866d1bd610da41dc83b12e2039c37584c31c7613f221bc83b01ce1de421b84fc92cf3b4c00748ff87da064447f459581ae23aa021c22700d21654218804302d625464f5807e927b132c24143e58ce60f9247fc517179d2256062892e8a531be41ec852890df1f443758d3c8f672fa41ac80b902ed1ebe2e48b288f3f084c6af458b927a019403f45498b16355a194c5530a920ca23c6c169012205923c3c3db07760c443a146f782ca08ac10d89f08087010c113802881af035c3d946958dba0e2c3a188fd0c0a11c2271c86f0d81035e55b80d6865f0f842c6421586860d1444b40d781ae043e49d890081af035c53e8915021e22440668c2107d61aac1a3834907da065c0d48a7114561c4c47f801d065e176c58d879f042a0c8424844378fe215f2168c3d90705043e08783ed032204341688c11086e2254421443789ae0012168c59910bd04fe34a890e821f254416888a906961b2c1b8836f19d60fb41f580df021e0bf40d487870efa1e3437b83ad027e10dc29c84e285a32544453834b0dda1b2c675837106de0eb41d583eb0c921c4c06f82fd03be190c16887ae92a322ec421891507d60fb40d48197112a23fe32486011aa60c7c4b848a186b2216e1a188a6875f18ac310862719120eba112c365044a0d82423ca970e4120f60f383649063195c1888698905f3304401482d9c7e21e2401c87913a2003a1f7c55307dd1f9e0c385410b191f8e324892a8fbf2f3448747db9092270442d47b381ae245a3d0c54112e51e6e15f82c30906249434f807e8f2b12142414729846e0d92300c55f0c011a8e36e8a908c37195c66846018cda1c5a2b4c705122d13e64a886a91ab113a63338716884f106459e43a584e20de61d2836086a327ec421432f905e29c206bc6c506f2035c30d86c501ae13e455b83eb065e0fb40cb8593084d0aa61a882a91451109e04486c50e1a22ec379872b05fe13a408785991442229a06bc0d70ad20fac1f68089032e224443c84270b3f0c7c3b1456981ae1c34362832f0b262adc44880cd14e230845868a2b003a2fa424587e70ad214cc72040d789f21c34362832f0b26035c55b887907d60fb418f80890322065c3c384e9021e351c418834d06e113a6362859f0fc61cb206bc271059a13a4453882d01ae210a27cc4d709f2180230dc891179622ea300c70d021a0fb40c8805a89f313e4300889110f2217c30cc20114e1180627c889110be033472f8b61121113e627c856190f2153e608885e89f320b4230cab710850cae181872a84f718645d485e11a921772129c7071be5068e0b4816500da019468d40e9801e27a467c4007806e03a40038efb112201366088cca800f03a401b88250346217c46e8007053e2242003c6c510be034c5878c1d02c209ec27c8a2b06b215842a781f30fa2103420a86ab0d5e0d1c0268007121e1ea430f8dbf0d16094c30041a381d2209401b885f065622ec0d188790f062244069893e8347014431981a3112208b41ce8d9f07d50cae41280371372217c2e9899511220cac6468e4c865703a40d1c3ed07d6068c0ca831f09f21d8a074c0e9006e26e436284610b26304443c8c8f0dca1f6a074c32b137200dc230859301d21bcc43c857b96c222ea195c82508c2164c1f583ed06560c7c42f88a7108e1ca41cb816f196a1e8447b45298956318c41e44f981a6228451544ad82ee11e606a83a1841a0d720bbc4f90eb903a6362879a806f23ac01b890880eb210445d403782ee00dc074882500ea1b1442f88790f061f7c448407580ea05dc230859306571b141f689670e5106ce4ca889080eb05dc01b80e9104a217c03a88790f060caa03ac03701d2217c0bb882508c2164c03a88dd03660cae0b0889083670144294839d07da064409b407587d60fb403a81b281af1b141f583ed0346065411980d682ef00dc45340e988c2164c07484ad114d03a623086c50c4e164c44d88a7074203a4395872f0d561a9c378837106de0b6c0bb82490ef21fc447f857a81d30cac362862711361aac35386ef06e20dbc16d8249048e1a4440288030efa03a4003432b8d8a164c3968627113632541f681950ef201dc3ba87f110061a4423c85b90af60b6c19546198a9a334a1d0c6c5074112b63628c9507da259c351432b97a223fa01bc037121109ee069835c836706540d184130c4a186c18f8e0b0f961db422b86c3095a034413d407588262aa40ae8b56806f118441285931c3a2244527885f140600dc48788a51e062eb446e841307d60fb46b0808903fe084c1078b1b0f2a1ecc0d98075065500de2308843038e217c1cb80370a522e2a01bc61910be0e5c23088dd006e23dc28f80ff0261280e42f889101a60fac1f68a4506ba0d640d181951e06083c3558a03121d293e6238efb1822293c45d461b8c360b5454c479b8e560fac1f682ff011231dc195879b0365293e4218879038e2102522c8dd1122034c51cc41314551186362832e84a30824230424f86de0dc4128824f15dd089611283a4946f15c468144ed896213b210fc21f10f128ce35e84cd03d6285c083432380720c8a516c34b15c50c8e1918c02944703141ae4a1f99a20e2a505ca3d1662123c29a8cc4940736fc06b49f78cda19943eb49f58b6a38f23ecc27909e512b63b987d90959279e38486c093cb1c2452f49e18a6a) (ReplayFast.packedGroup 6 0x2c5c1c346958de61caa33ac1f3041e26ba32cc34b19d63992329c0cb180d17a6311883e836b0b340da458b8e0e27922bbc6e90d4915ce38283bb10621cea278c3570d5e3a3a271c6e70d8a2c7c3958a0b07d5105e27a84cd1d610b4636e82d087e30d2c1b783ab048615ca0bac3ad02ea1cb21f0cd530e2e15643e843b1868a251a1c8c9a717050cbe6ad82b507610c5636e8bdf07b2235c3d78a3e860336ac2fa42ed85860eea11ec00d0b9a11246e341f187560c043954181992632ca0bfc47d09021a0a07ac0f5025905ee27e84fb01da30da083cdf909e503866a98d3c813b104c3128aab018203541948aa6812f0d8404e8391071e1b7437c83650e4203740bd80e10cea193432886c117be13242668181020e025c013823d03ca0e2c1f0817f1685025e1b2817b0df21c841c880e10cea1b7432686c10ca22f7c0c084cd0992037438f8745012e2c2a0c0c16502d615dc01183f081c30384241417b8df2037438f87450e420e445f2849b093e13242668b0b02d6025e0c0809681c31b7437c80dd0e3e1d143908365158a11f42658a650d0613c401382ed10ca05aa06ec3650956318c49e8cee813b0e441c786dd158a027455f80dd01c21724111831506ee1af426484cb082e138c1978b470b16103431c85f10cbe19440f882430bd205ec48845e98e261a9c37688b3115e10dc45c458b8c7217ca197c42915fa0cba271c6dd06ee132c26486bd071e2b1452f85f50be618e457e87530e761cf4628807d0b19105e2e486dd14c6099c22581f1117e185418882c686ef13cc3fb8ec30d810c5604e80e10446172455f80dd071e1b741ef837703e20b1c3808bed0ca213243c282d70852112c45f863882f7218441388f911be00e46c640e1813a1b7407084f309de1fdc2148435001e297c2f4814912f21fc408185810ef103862668729001d03761ec870506ca33644ae409d87220e3c36e809d1d5e03741ec870506ca0eec1de8cd9142e38643298a330f36201c0078a1900463a0a06ec09d01ba27441b2823101c2148c02c40e19d5e0e4436e896109e613bc13c84e302d205ac40381cb1042169c2d2807f062a0e2a06ec09d1d5e164c1c8838f158a056426b817b10e22044435887b10ea212443486c90c4e1bb434a87130cc2199c2b38c951916130c29a853901ba13f41d680e10d5e082c2f0840d082e2bf4436417b922a0e3c0bd88b7109e09be31381d7840a19a453b417b8dda2ce4389409d84de132427984ef0a3209e4329809d001a002c21d847d02d205ac0bd8156813b09bc26484f3013a009c1b2409d84de132432984f309de146413c843b09c611fc5f2836507220e3c562816b047a075c03d809d0b15194e27983d90e0a0d9446b8cd9004e1f22137c6dd0722196427984ef0a5e108c13784f106c909be1c8865909e613bc297842b084609bc1c78dec84df27441b2826f09c605940b58065124e1b74360865302923472329c6dd0b1a120c3298b430e85196656286bd099a132c1b288230dba19641ec83bb142e079c2c68dbc8cb30e441c786590fb61e3442c885d12061d8443d485d9b0e354c43a47db909e218437687da90b33044408887310f6326464588fe865f1b742fa864b0ea61cec19787388f1b1a54481887b0f1a21823b0c36907221d843c6cd51104d1a5638a86ed10d222dc334871689e3249c617418195fa0f841ec86dd158a13d477e81d709e605fe2bb878c812f05fc04b84f482ff166457e86dd158a05f40bd8181071605fc35e873d0ea60d94390816903ca0bb4632417f84de07941b2409782fe1b7477e810715fa2b140eb8097013e11c42788a650b1913c62cc8637013e025c68c86950d7a13c20bfc6dd1dfa041c57e844f10b205fc68c84f10d7a132c67e88fc82ff05fc1ec8b4301222994588485992ba298a411c9d110b1041e0be810689e32bf4278851904dd20861f083df07b21664411882104f210ec23e847f093605a40ab800d13463b3c11e482187be0e44410482387be0e440138821924a2c2a32cc8cf10d622b44648669125109be1b0839104de23c2271c101001d09be36e886709c60d942cc836107222b142798423124e009c11e82cd081a07cc36e86c110ca16d432c863d17be09bc5fd85e112d109be485826f126220844bf882284df09bc42e490b921625fc4884931928624c44da4943917225fc45b49318dda326438a8d3511ff32546d644e38df2138c390486786c20e4443388f18a5e13ba433c6dd06ca0d841c88ac5107613cc0138423124e2196241854903ae2f043c6483b8e02341a3f8c7030a8d17a623e8703087617a4360477986c60e442974577899a132c0ab400183a2253400044378d92110430f860287070e341c14197899214642bb410f914e21e408786cb0e4a10dc2c981968b2b122c2ee410f8b2a043c1f48eaf0ea510de3658c9908ee06a449d877911e106a60d48930821f043c21b89148f6705942bec78d13a910de2ca88ff086e15f443388651c9221c22becb630b261c94453819787da065c0d4857d11ed1bde3d9820d1a6115f607384770af910de2ca88ff10f22d8c1f688a70352065c0cf81910b261c943f888bb08ee1bdc21b47f18dda0d2c4a146f78dee0d923bcc0e70afb1de43be87f10afa1c5438989f7098614d427e457d8d521bac2be84fc88ef0c7c1f544379aa6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23341208811059a0b9448a89110a8237fa172c8cd17be20441708705140a23fc480824117061b74386875111220e341728c4b1b6e2e5c5d9867f08fa054a47fc94516b91d4646688110e0a2d545028751104a35f44218ed31ab6337a408cbdf17061b7432f887919a237941c183931122217c100876b1aee24523b5c7051d6d1d461ca82d117062f7c668830d11fd0b9636e8bd9078a0e341c18b831182334440382e51c491ca610286d488ef03fc1ca8130854f110c65341f197d6210a0a2c71f03b207c429e8c910e8e1c8476384cb121229942f386c1085223742f5847d10ba32246468105028a22ec4648a3b108603144128ec911ee112c2b8847710be080457882a688ef241418ac25d0c1d05160828315104a03140a28842862b3b244c088f6854f229c48286e083e31c84763898d0e3e132c4848a650bce1b046448c8d119a07c415388bb08ee2924412852512021d4440886dd114d0a9e4c688cd08fa217426588c91086307406280cf0eb22094764852511ee24043a88acb062a0c7c19388a712421dd20f8c7211d8e132c4848a650bce1b04646842911ba103423e885d191224fc1ac88a106ba22ec1a486e10dc6083410088c90eb2187c47b88430ed62adc22086c2828b043416681f101022a041d8885f1212318c1538a3509561c84241885d14ca38d403784290bd605240a2816b00aa003c4cc83fd13b511de46681a9835211da2c0c9170b022402039c90911d61034039842083e304141a28359019202e41ab81fb0eca128448a847703021bcc0ba81f10e511286376871313760b4c29c89f688ef0d141ab81fb06b2326423b8728886310c4250459d8aea31dc2ce4a338a32142a4acc0c512b10186310806092831b8c55880ff0a3e2502399c6890ada1cca4c5c6e701c117e62fc8c448b3317e42cc490f8bf2262a418c5f9106120de41b890e832f065c48745c58b8a243a411c823121d15ce2fc8572847b08f44874a2b8bf23142514cddd121d1e263c4890e815f02bc48748638bf2218a4c1c983121d07ae2fc81ea8f271e4c48748e591ca243a50ccead121d01ae035890e87130e2448749339266243a4afc95f121d23f647e890e917f22fc487481f903e243a317c62f121d22d645a890e876f0edc4874a0f9482243a0d8c5f90361282e746890e809301244874a03941e243a10cc219121d118e231890e93fb33dc48749fb9ade243a4e9c9d3121d27c668c890e93d7320448749cd939a243a3d5c7ab121d279652d890e93ab319c48749cf9986243a4e4cbfd121d2716624890e938317e45a349b596f2243a4d7cb13121d268e52a890e9323298c487491b94f2243a43ac9c5121d09a6134890e84c3098448746098c12243a303c607121d097612e890e84cf099c48744498892243a302c605121d1a4e349890e8b9b1734487426384c6243a36cc6d9121d1b7e36f890e8c6318c448746e18dc2243a316c62d121d1a662fc86988c2b1854487460f8c1e243a306c60d121d1846308890e8c17182c48746978bf21a5a31cc5f9123517462fc85d08b97172c487444f8bf2113a31bc5f90c6d18d62fc8634889b17e422644b78bf218e222cc3c90e0a21d20b7c16f07d905760ae8116881f103c22c4499893212da13fc6ab177d021613f8085050126062b8891288cf00e45e1408780721cd45398087050106ae0d5846692f30324673469d904a217c47b869d114d25ce376834514721c4c06a835703fe136a45cc35901aa030445c496987c601624a1c563161924c62a88b2e924b014407f887b133e2532488c6dd0df20f3c3a3873c8e8b1bcc3a2490b872a100418d8ae101f604b4573838092071bfc5f98a05129923fe4a68bf281531bcc05448f187860eea46bc1c5073e01442908136823f253408f899e88e7149c23948c9829638d245cc1770c010a8e028839f054522b63cf87d090f714845a048738816101419c89a6900b149c4e747bf8786396237bcd5b065e0ad40af82f281c31bdc07043a181920e823cac0a7174901ce0398a650f291df6375854b0e211dde34888050ade15d425387b70ab216840d5877c8eaf16343c3468d829626422bfc19d1c41121e0718193022511561e487050e9227f2043c2fd0f95005e2ab86cb018e0464089898118d22bcc2ce887308aa021c0718017090e107c3df87770ee61d5c346857e90eb1b6c39d48738aae2b7a2ccce1d0dfe36ec1dd85990362378a435c40b080a0f344cc486981b62a12433c39701ee332449b4811820a33b4092415b8dda0d2c3658371075a05b41f687130e2a02b429c815b139103ce368834b0dce1d3c12383b30e56191c07982ae8fc70cbc0b3400781ae001a26dc93f068a1c5424781050fc6136c4084865885236a242ecc6319e52166532848290931f3c16b483f8f3e34c210dc21b06c902360d580330b420234142483b9a4e179221bce55086d208e36c883a9043003c2bec1470af9204632086b28fe302e445147e3914a1f8a3edc34518421f263768345020a26ec6c38713091e159c2eb87af8a6e1aca2e2c5c515351e6e028851b072e03fc09946019aa6180432487d08f1b150456a4779820a0d1437986b28ec3102c20181cf134d068e0a581a2815307c400c8a29075a1cac32381dd0152305a3a2c1f1003228843a78a290e56029c0ed8c188e53006469646a58976) (ReplayFast.packedGroup 6 0x161e2c389008b07160c48044af895e24020e3c1c71201072e0e589008b47168c48045258a4a24020e6c1cd1201148e2918900901719c450947e78cee27523f1c62b007211723edca490f6a24a23e4c4a50ab2168208cc7f1020a256406281a106b204641ae892f0d560d1c00a8c711872290a3dac8ad0f990cb604487b509220cb23dec4290a4e25ea3d3c2091a511e865d582ee8ec3253412f8a95133d1d5e3828dc312a10a961a5836f0756090c15283188ae708a4178830d05360a64319805486e30f6436e8572824b0d0c0828af106b204941b8474b92e61f2452447498fb629223a0c2bd0ce60bd2087c70d012e043a34ec6e11bc91a061cc83608cfb073c3d346518a4e02ba327c1cf13c919366ba89488c2710a42398d0b089d174665f8a5e89d710a440584eb09e517362ea86c08b5f2eac57082df02861f8a2cbc51910e916561c986ff1b660f0c120840506663652281c263103e133450544fd969a275a25dc94d0269067608c8115033a2bba231c5cd0dc21b021e3c79b089a36020cac19507d90e464d383bc86bf0e7c1fa8999061f03ec1c0424f88020ef40a1899883df0e5c3c441ed872e370c49b8a2f0ff105be2818edc824b05bc09241e98dee21020dec405060e05f45344197887e112472e88f682a321cc3b081bd15c1053e15f804f0d0105162d7890081df00344e8892080e3003415c830901dd013e45d88cd057e00840a78e4f0dfe28ec48b81450d7e0544027835f0b9a01c45f0404f82a2174c35f85b50d8a393c02086ff0cbe2244027800f0ba2029403883bf04820ef4453839111ee2b444128197135623745d685dd1bd21b1461182e70a661ef43f1856d1086031439689ad03b61bbc6e840718fda01c2027c5d303d207b40f785cd07762f5c4d383f507e62e1414d8299009e18d20a8c90919123b1c2e48151001d051615f891711762334010814f0d8a010437f8a3b049e24246448ec702a2132c00786c1061e22440a283c70dc623dc2b88a2506b10f1e37f814511410c3e0a88ab2849f393c02086ff061e2094127889106be0b8447b8ac5146e229a1afc65f17ae07cc1af83f307320f1c49c885e849f209436286ff08c60b341e389a70786020445383431c9225e447b824f05c1118e02088250ba61b1437f865f10f21a0c107849b17ae0b8447b857108c6229c1e1824111e21b844038a1e88c7039c27e84bb09e510ae370838a861f010437f865f1b22224418788f70856229c1e188f1072a240c1e38cd1041e2f5c41b442b8cbe0e421e3c6ff077a21e46ff8b550fd90c3e264830f0d810e4636285710c2603b44d58c390e5e090c35386a90de21bbc18184fb087e17f430784a70f6e185c2ca859a861f174c28d86df160218e42db8dc4829f245c32f84810c9e193432888f1114e0e4404086811d8e37fc020814f104a0c3c195cd9111210c3e368820f17ae0b8447b8571135630e439786a70d520c0c2ef862502f5053e02088f1114e053c448820f146e23dc5eb82e189920b1636f86c0829f23c44538a3711ee132436086df12722f5c42f81f31581044e44a889080fb18ec30640418a7a393a012ce150721008601088cd0d02002437f8e4f11e2229c2cb83f3134e0f1c1fb8e1506c2210c4488895104a01043f94021922e233432886810dfe393c29e874b02260f0c1208ac5112201f4241814f09962fac277884310ba13cc3418025004210ac15a82e1120612d4297807f104a028c37181a1018a31ac744407d8ca2002c004847d093e19f466882c500fa0c140a98e5902d60ff46f141138ca21bfc00580090cbe044c23e849f093619f47638dff19a22ca4162807d061e0cac0a983bc8657393c3a58e9102d613cc0e283fd0d7e1ae4585836108c622441078bd68227194424184cb0226210c7338e028227194424184cb114e393c3a5853d0022197c42e84f312121a0c2068027004a10ac15a82e106ca23745d684b5112235742ee885f0d4e16ec1958825018a044a195c94d0e82269c5fa41138da206840898119006a2bbc19589aa8d03245c48a82e58cbe28f215fc8cd11761c141e4805305ca1d1c3a483c5077a194448083c90d023b4c70c81430906127c24d869d001e0afc523469d879238643828e1500fe13cc35c84c90ead1a0642189150aba197c38b449788aa2242172c8cd078a23341e4870505ca1cfc39e845990621b62172c8cd0792014c5ec8b830a82120c24d84f5119a0f24172805317b2061c5c1845911fe14942d28405080e0c144cc82c5107a0e8a22cc8cd0792014c5ec85410ada1c1448087e70db6132422c85730622125c4d78b28892f308c1708915080e06446ad894b108511566be882480a723341e482e50e0a24144488eb707922e0c1e28bd911d6229c38289810e92115447b88ff0d021a1456184970936251403d8305062227ec20184070e7e113c1cd81cd0f42169434e800900a525163a48945080a16bc1cd856d0fc2209247fc2e1056a23fa4c0c8eb1202245432f891092432acc340490591d623341e487050cbe24144218ed30ed624544908b55001e01a43f1814315c226044808555177e1e3c35481c51c5e20924c0c1cd16b9248648a83c90cbe244448081cd17062a5c34249118aaa1c5a482c8cd07920b94408c161114d1d462b187168cff2bc44978801041a02f40bb42e58e0a)) (q (ReplayFast.packedGroup 6 0x185c4ba83f50be217dc30f85c71dae23721a0c1c7108100a621a80690052380c3a084830cf610c45698a8d01360d02397c3e51d660c1c24146f18e2e20042ae875d0a4a07644b442ef8a0618fa021c70506123b4c00780690086380c24182bd05de0ee40a189e887b737fc391423b81b6231a0e1c70519b227fc1ed83dd038608ea377c693122d1aa630986388c8b304c39a8039063a0c9463a81168c1f14944a94607931e2e2a2fec6ef0c8917ee0e288428b37210c43c85af117513ee1cd8e56894f0ccc4a643f58baa17c20bdc5710c0e3482076c83510bd03ae2b886ad09f61a9c2fd87e881071bfc641871e80ef23ac01dc14f0e4100c60288527026d000e51b85710d96247c61c872f144e03b407586a90de21bbc344836f09f6090c181843f0bfa183c25386170b36020c3b9807702f634243b487a90916117c018803b00060952041c5710d9630e4378872f0dde247c0768a2706de0c0c35484fb0bfa129c2cd82430d1210fc307861707ea020c3ff43f58ae230e439786a90dde13ec22287c707e91ffe735845e8c0f15c447d41c1872614f443586070382266420147b39aee19841ab8d611a1a21ba3b1c39304c61a72273c207019226b2153c0e701c61d8c57787c7054d0676123819d181202dc08b81931a99078e5e887f506de037c1238758829b05341c841e18aee1d4433387d11256078c0f0824706dd0346068841b09ce0b6a0f1c75d175207e41a6824703c51d462bb8ca50e221a9c2ee82db12590b7610582dc8c8303144a1463f8e261aac35386e90dd60d642ee87170ea202f42458e608a07199c3308d3f183a1ed219fc3c3048239646f1430b8c6626ca0c4c6e104c6207c09088350a060624266830b13d2265c19f45ff8dd21c4c320863f02d90cee4cc833b02860e42000c87b01fe00044d0410181ee3324080807e803b007400d835c895b22942564491914a192438a8b3d0e2e2874374848d06ae22e43da43ab841e358217dcced1a6a32543b141dd868a0eac1f583ed149224fc3f882fb03ba124400c875c876f0edc07b898282db187c22085fe81570d14082816d0d6602ac3ad83ac8f3f072c03f4795934e0eea12ec25d001d190e37386c506de1cac58f82491a7507561e989dd133207542054607969a0754435452b8732100c20281c1133114362c1850a88b31c1439e83bb08b21cfa283c1c103aa01fa27ec66917ad1396125803908ce17a46028203063a0c9457744958db6160c39e44398872190c1d544338e0a286a1fbc1050f3e175c1a486b301560d62090c6e102410fd63ff869087cf123c31f87cc860f1c240a587b285f30e6c09842f58a82163a152c6df099223fa11cc40d14c9015e02b892480b703341ad405780b6224402b81f30dfe2dea0bac009001a08e2095c7bb04c62ae4225412184c6257a07ec2cf193d016e02b822d184e292c37f870d1b221c8c02d83fd06c1015e1b288910dfa1bec24186bb0cee17d42068a4b0dfe015c1ac86b1068a139445840578d7619dc55e892514961bf437f86b500ae0d1410a82f50e4605a40b58a871d11015e35d86770bea10cc2128abd124a292c54986c50df21bf437f80570b8a113407e872302d205ac6ad81b90a7a2a1c1fe81c907fe07142c78531133e143402a88a70532090c09540fd9086034c47540998d6a13f202bc0fd0d7619dc2f886170bea10cc24a8425081a2af44928a4b15261b1437c86fd0df61bfc37286b50d7a1c34391853d096e0d5c00c80570132048402d816b021a279417a8d8f02ea1b4451082a9189a1e52090c6c507fa0fdc090894d13ca07146c782f50d2a1a2415242f59162034c419412180321b142988d9d024205a46ad81b902ae2a1c17c858f014a0e142878d8f089604ac12181db0c2a1d6434487c51b621a543f48447146222ba095c74f06e62f1440b409980f61a6c04c80011ab63674090c8391842203204cc0790b1e0d5c02d80a301320e5409581211b1e143c2258615048626aa04cc07908020f9c61c809910ae22cc540887081332234303894080af0ffc1fd83f51592016c02b8099026e04b429580db0a0e2a944da8ba71b1d015e02b833d026e04b4183852b0a0e185207ec6bb0cee17c42fa8433084a2af44928a4b0df21bec37f86b50e1a1c8c17b82f5066a2b8419c83ff07f62b2454484b700ae016c30a844b01fa04b2492c8cd14962a4c00388ea8a8b12dc13345438a86151436049218a8a055a489c0d7104916c625981d50b61208e11683628ba3132441185d50ba124160e98130815f148c05749018c5a175450948ff889228ca2d4c5ad013e16a23a2c83d0e3d1b5e4c781d30b651b463688744802f068400b417b8dae05ea0bac6f302e9188e1f48e7088cf188c23348c988fa23220b9c6d102e51d861cf87608c27149c30948ad8da639ba33ec39f0cf91a563688694912b1b444894875872a2492435c39310d520f62918a50800301ec00045938a4e3aa2295c5930a5514c62c985308a5f164c29747538b261d4a25cc593097112d62c984b48b1f164c2c7458d8b2616322d8c5b1120116ae2d589008b5b16b448045a98b5224022d9c5b3120107460e8890083ab075448041bb837624020dfc1bf120107060e089008b4b169448045178a2e24022d3c5a71201147e28f89008a3b147448044b3896624022c2c5851201) (ReplayFast.packedGroup 6 0x11c47581a711ba18cc21489550bed069e0f9804711d6174c014885f00ea041438a854b0ab21c4c32f85c50c3e02444128ec911ee17fc2208d3d0f9a1f043b6820d08421b0a048c93b00e9018e37389170dd60244421802910be01d402388eb07da06b40cd882500c621e40d383ea80c7018c0e18780834f0b5470784be813f2a7447b4091994201d2014c3e90e1a01d43a9804711d609c40f681251822229c43c809103e6027c37286e70dda245c45d86dd07b21cf42b680291086069c4a54029861200a44b3409f813e02440f98075182221e413881ed008e23ac1f487130e2a2c1c247854b108610e445d816310820c240148820813f02440f98075182221e409288a704e207b402388eb07d21aac1a28b07117624ec421882506122834014800e812301d46088879024a229c13881ed0ba6011c475835714921aac50e88bb0e262c1c2a585590cbe210c0b188410f9a0c2450d863d060e15f404f8091090610c400741ed80ea0d544848b8505a235dc246866106ae00745f4886e80eb011c475825100ea23742918e7a81d3212443c4075843203a4310827104a2011c47581ed108601d44128451007212dc608887904b607cc11082351492003c41588ba84b70f947598483099626342798517081a076e6c688f681d3094410c804711d607b442f80e903b61c4c51e86ab0dd61ba448b83570e2e07cc2b384890916096c46e844d08ae110447b851709921b6c286425b8c6613aa0edc6170c3e370446e8523123a016435f821d061503a61288219008e23ac32f80e90c2e187c46e852312f903a632f885f008e23ac128821903da0414074835705de096c0ec85bf03b6016430185230a2e237422088f684b701d4412804703da0864128885f0fe203a41ac80c906ae174c1a9875481d3197c4758843020a0d0c1a28a1d114e22ec24780e910f219942b3853305de0eac10e825b0e4e0b5a1d5c00f00b2246429188f7074f1d9c4f042ef845e10d418040e986120c1c0744251843207b44218075104a041448486391af216dc43c81250e92229c45d87f1107e361c18483ab0cbe199c3e885330dd61c5429b85350d660d1c12880e910bd094608287f1008e23ac128840d003a35c473784f50a2e23da10cc21905de22ea10cc92907d201d41aa8219074e011c475865f05de22ec0ad88a70dc20edc2ea843308e611e40078ed10ac111e649985170ba2342a239c4cd06ed10ce2718916876f07b403a88250e922422177c3e900ea0d5410c83a703da210c2a78879024a210445381bb03961b8403f82691bbd086602381ed108601d441287f105de24243a4883f1b0e35e445d8879024a086445383ab0cbe199c3e8853301d3210425481bb01d10eae51e89170866072c42042ef90861c3447588350baa3704147865f147a1c5c3898929122e1aac37286eb0dd222ec1ab856703e6121417089910e5e1a1422589c8851f20d44d185c513a6003c0f984cd14922bc445d88a70b16207a0f6c075037f2adc4124075808e23ac0f68075037e0494453854f10f214941f1895309ea278c4c6800f14be08845cf854507c909661ae8d53041a24aa0e8cd3f125506fe02388eb00ea07b446e852507d204141f1895309ea2fdc277898d1d92003c52f88f70312229c1a182ef04b20a3c0e881bf00fd0bbe10e86870587056c45d41898d720e5c0c4825b08821a9203ac1ed11ba24245d68d7910f20b0c421874b038e01d20f6c04711d614940f681c71b5239ec20682d10c0e0e5c09288a685a3242442f8bc904a107b609288a703da153c02388eb05a235e448442d180a21e6c239844f076d07b609288a71086011c475887903da0274161890904522012161cd29042607fc17741ed9086011c475852503da10a402384f511d507b642f87a71211027630b86a900a20e5c4e689770f71011e04e8915023a011a0b7c22f001d04762568600808f011c45d8125114e21e404e89b9122e245406b88250922158c7608842808f02744dc8917024a229c36e891501ae20945ce811d11ee147c2c180ff0a1e1af406b8825024a229c08e88f701fe02744dc8917122a2e7428f8583171e07b41a285131086071c0b7800f025e3b740238b43089a23f208ec09d122a1bb41a28105097a0d64248811d0182157c2a686b30b821f6a0f6c345013a245428988431372245c06b882510ce217c08e81f7149105be04e891503b20476376834506b2035426d8928813b035c41287ff0e3e1a4c48b8c9d1ada210c0b7809d10f204944538ec103da22ea04ec16f12121ffc38f8693193a35b4421891701ae20941668d830762229c45d86dd07b21da41dd8a17013a334439b82d101fe04742c684830d3e1e1c03f42c1908e120a04ec16f12121ffc38f8693193a360c4538d6d10860ec445d8a17128e245c1ec83bb08f22fa43ee88a5068e1d94107809d0c7a167c32b82c118820eac414807f083215b40408eb882df1ffc38f8693193a35b4421891701ae209426b880d08f222943d488bb09561dcc57888a70ed21b741ec8bdf142e120c7698dbb0cae0b0c16087f71052003c03f80b30a1205ba406cc970fff035c26b8a9300ae00da3d4ca490ee733b40fd875d064e0faa0f6c355149207b45c2476987b23862349c4d7000d167e36e86170c722f245d689c90b961a4c1318449141d0c9e193859e8e83))) (q (q (ReplayFast.packedGroup 6 0x11647b80ff0dc60e5c4d8800f11ee03fc1cb8031808a34cc018409981320644018c3ed0061026647b80ff072e04c2039c39708ca147c07f84d1020202d46ed81850a820bd446081548063002c46640238c3e2372005c397001604d404d829102360622005c00b01fe068a005c00b0046069c07b809b02de008c33e8099072e04dc0e28191024a026c0d380f700161dec018811f00e6113c08381ed13320a8431a846f094612e423e847f001e054c113812f03ba1d1c2d085570aaa2112097c3cb0d2e0c641c882c88017047c0118073089e041c1cb81ed133200c426b809b0016079c10e812f024a19f41e58dc306321a5c23f843d097211ba097c09b043a041c1cb81ed133206a4150411f80460e5c0e981368047047c0d68022823f026c10e811f020e0e5c0f68999054201cc31a898f08020f3c1e188f7187e245a011c11f020e0e5c0f68999054201cc04d800f025e08bc011846d0c69041e1cb809b050e068c1bd825f129a1002011c02317b5029e1e78916806300c447581e51336253404d8073072e0f1c0d681c30ef6073c1178023044e068c0ed80db01f6266403f82a117b6090c1bd837f14de029c25a847d08fe163434c8ad90e85029e47b810710da236447089c3014d079604d839703ca276c4cc81ed879a0c3a0e7c1ad001d070e03983c7089e06b44cd894d072e149c5298d6b001e26644ed4031872e070c0f688eb0a4e25dc018867d169a2c043cc41a7872e069a018c39712ee18cc04d828b052610343bd81e703de00c41e786a2806321d4039809b03e600c40e7894d01322d3418c8689077625fc48688f3116e1bcc3f44031872e00c20f7c39703b507b62c988ea83bb1b741e78397172610242c681d2838707740d681c3001d0776039809b045e18d20edc1d30a4a04da0e1c09b043a06a20d6c0f7034506a631a8072834f267c25d41a3872e267c4a6812c826b026c1cb828900962d341c0409b813621ac2538760820f110430f86c70f39026e083825f01360e5c07d8999129a0dec200409b820e097c4a68397013604d41468189809604be5a68400824b25341cb867d1721041e1cb835f0532012c5a687610801029e46e89151b9a14f204dc11f072e026c4cc835f01f60a34096409b823e0e5c2008b4d00960a641bd812c810723dc47588431802224203ac56317a501ce03983970dc2098c3b18389117601d447b81ef13ca0e1c1e7804b01ee245c14c86f3189a248c39588910d120d1450785b50d6612f447585250cf901d61318397111901ce1cb86c70d92098c44688f6808f13d45f18079013604dc09789531d920e540854029820a0fa402388eb008601cc0148345024a229c03a88250a4a183c04188f7014e23744a4885f09de2fdc4a3890907c6062400740a78086011c4758075104a00a403980a701570ec448440a78a4a39ea041c04711d601d4764882480eb00a40d48072805322ec01489150dfe01d4041872080eb22ec03a88430086011c475809d8a4a06fa041c029122a011c4758083131a3b1a041c04711d601cc32f820f09e101d601489150dfe01cc02388eb00861c8432f80751d8e25d410784f10a462eb46954075808600a448a804711d6393c2658e010b4613ba039c073104a020c03a88ba810701cc4128029122a010c0418dff0dfa1c7c64e86f303b9020e01489150e421b940ee407590f200a448a8e4d1bfe2adc0d1884280e7010c02388eb0a4a21e4014891500e60ed445d4073808e23ac0148915008604141a28a49127e26345fb8dff0e3602a464e40439276010c41240639d9223da021c063005224540218057008e23ac1f4810d1942210c7648865191e23dc22588dd10f2153c1f5831f19da0c9c0398af11492229c45d8529010501ce3d2876d0f8209c42e981f303f608343ae8be900e60d6436180a708821eec12a88f5114d018e021804711d6018c46e84290c2e174c014891514ca3b1c083406380c613dc021804711d600a448a84510c56187c225885f0baa1eec453800315e2245c0f986d90e82132c1bb4063805224540218057008e23ac47b84c91d0a237430f85d50589010e4848029122a011c1f48043059a083c1d889471b0622ec35783470692229c37f8e4f0e42320c32f83d91a56178c5c18625003a1a0c2428d708087010c4848ca1024a229c014891507d2210c0318e131492245c10981ff008e23ac014891507d20494453884300c624fc37c87211bfe132c29986dd0d8216d40554063917613fc37f87211bfe1da464140438dca00a448a8b0512121aac4a38125114e0d5c1aa8b8503e600a448a804711d60fa44d288790d4e1b9448487210e3e37fc641898d099629942a4840d13d2177430b8639175a098c234829c8053011c47580750052217c0318909013a35e435586e70dda21e40928357122e22ec45381f307b2010c421855d0a061c5a04ec07500c6242404888dd0052217c02388eb1af2375438a871310f204943e08559114e069c0d685d9013a34c441241ad87ee35820d3c01d0839024638a86250ab21c4c33087b307ee34f2031c02910be01d402388eb00c6069c3558347069206b446e87150aba0d74389865f05de0a3c30f8091104a1dfc764801b0026076a0d6c1a70d56011c475802910be18cc21487130cbe041a0d3c35700c7069c37680631175069e0f9802910be) (ReplayFast.packedGroup 6 0x7143c18a6d10f22b0c4918909167203d427d8b5b064e07544e18916864f1c343a683c9064d0cbe0148318864f24a445d432591d60c7e45c862310f104c618f81c70262036c1928029119a002c46388a6864b0c7c0e3813111220d9c0b280b11245010e0218890863f0c9409880db064e229c005831e864f231c18c4325838a0c7e466804306330d8444842c787d221e44c282c708010c5e15a8878835f1d1c0d741b79af215746948577165e06dc38b40018062215442b885301fe23943c58000862714f465942218f9e17d47688221137d0c3e36d8916861b0e6c4ae83628617015c7638720860f18845044301813623da17ac5e904ee33a20eaca1503a9035606a8cd685df1be439d8a2b0e3507560ea852a85db2d34201409981321e22168c559087104be26484cd12c2112c4cb812e8593192438a8717167a2f4c374848d00362932151c63304520a8a163c3090392356c19782b5028e057c3d0877b09e61af43ca42c5977e16bc32f86f70f1d0a3e147855916610a3e1a586ed1252350414742c18dce1b2c1b5872b0d6617f434885c30ff9049e0738d47024d0aae64880030a790aa6110887885430fe41794299845221e2149c26900fd04865a88120849f074c50a8408849b244433686651a82093211fc6c50af21cb2095cc6110f1012609582630091006631484131c5a0064270411b8b0e046a11dc4a3028908564ff873d0e76061c41883c083b315545ee877d0ea1070e18b83130c1906be1cf81af129a0f44199840283831f5c0ec8764835f101420583d3133106761a283e9033a308401241a3956a22ea0cec057191d020e1c9800b07861bfc47882411bc6020c6478c6319a1066e06280d8810716541c983c30dfe1d8c2cc81c111e2243c0cd807b07520fa4162808283370e4c1e186ff0482165403d86e3172e2ecc2a1815281172dac2104035806a1174045811681cb11044568501098603944b8418d8a2e255a0bfc0311b02215a0abc19b035e1dd2099c3e10e2605dc355820d06ad04b60dd879e815b04c46fa813281571afc35c84c9099a132c4ae85f10bea297c2148435001e112c25b826704762ee2012c00d004a237204bc3450de60eb2012c0ad004a1c7c0e187230df61a0a012c8eb004a0a1c4664025812e02b44758879004a03e4390814f0156224207cc6bd0df61bf425884f2804b10a4012409791d62bfc04b8c9f0302037600188f6812f23ac06e80971131037657f88c500060602056c8eb015a233204bc097190502b6211847f08fa13cc35e84cd05821c840dc849f02d2055c1d4814e811f0b1445d400d801a23aa03dc39303460f0c12740798de60d0c0828a21075a0aa43968c7306ae02b429d820d0eb5007e43f800311110036466800d0656233400682ab10f2007c448806f80ae0372010c4f3054213d200fc18111221a044488909104a2f2442f8ac500720814453800302f223dc39a8467037a132417e83250f962b6a006c8cd120e0aac228835501f2007c39086bd0d6a1bfc02b86fd17ee13cc206827902d605a454f81b91ab607241fe83ff033a2a1c29789210a2a0024006844d00aa08fc16882610531007e22880f910f21c64010801f18c6217471a802514be17b426588c90292003c0478ec9153e01bc03d82c7025a08545fc88d100f104b60c68eb506fa2ee2047c45101f2008400f885d1c6a318c0128a5f0292003c4c684cb0bda179c38c852f011e024e3718eb4811f04140a78181114e1bcc1f840799292217a012cc6310b1008624d849f17ca13d454f82a0803f114407c817f0d06008427984f5099213342978a9f038a059400f800f00de01e4049808f02ae1efc14983f30fe5007e0e2816502fe009400f8a87025a0e541cf821516960d5a010c451120e09e421d816b02d200240dc802102ad0b1637f803a85572334078c53d01e20622150c4c90a5d0a4e38382ec802f06842ab80cd0686005c5768979007d0a462578482833314742c184950b6227720bcc19902f10a3e3b88a20851b157456f428b8df61c7a144c6cb186a110c0f187c4850f14f43a2425b890237fa12ac6e7147a1984333835716620fdc2eb87af0fa105e607181730aea05e201bc0d7006d094635e883d00ae1f6211dc6570c2908be29e8722844f08ec096419d830e0bd208ac117022a0d2c6758cf106e631d4061819c843b13cc5f28e7706c905be376895502dd086602385b283df1b4452441e78dd21bac3e840198d5a13044d4827a8027004c00c828083cb0d3c59341dd8abe16dc2ee82db0e1e077413d40f593320a4407a41dd869e0aaa0e7c55f18b5070e02b871e837b18ac65441ad80ae17320d4c1d3131e10142058b4d014216ca0d3c1bd0805068e47883ff1ab60c3419f409984c618c404c418d953e3964049885d00dd062629e871e8237266408d416f949207cc18041558a2e342a09bc1f307e900761ab8d611a560d1c1a4801d1ae504d6291841709dd04be2e4830a824b12f42b887aa800303fc28d8d810dc61324226850f154a22340008313031a3a8208fc5251209046e50a85070811041e20084030e9a141a080c51712d5027e6f189b68137145c4f7409987260f345a68999164101ce2a18546808b07cc29f403191ee03fc37180990a4201142268263072e26c455c8031001d011602288f7013e0e5c55c825f00e5)) (q (ReplayFast.packedGroup 6 0x34a41a486670cc224c43da40e1804a041c4488029119a0054421804f122a35f448b8a1506e20382083c01510861a0407acab71199038600a8843015303144504053802a210c07080a9033e014a070c04f122a005442188910052038443c898501ea190447540f5845200944488029119a245400a8843018a35f41d4814f05e20ad44508393078603d408340e1809e245400a8843112203146be80e1122e2cc41ac8c1d0aa215941a3825881c300a446680151086031407a88a081530fb4029cac31199013e00a8843009e2adc48b80250ed62332027c04f002a1182027c04f002a210c4668399112204640208024809f0c6402788eb004a0cbc4668083114e00544218053122e005c0204053919a014c50840178006005a027c025065e23341d480151086010402783611dc6224408c8c90804b005442180a907d200940b9889101c2229c0058393104a35f408c8915122e324c1e786dd1b860bbc3c440e182e6224445d801510862ad401288bb002a210c070811b104a00940d7891700c7000c03141af815206bc412402581520094453810f0152002c41280150346210a012c0a9004a22ec08d80a9002a210c0da80c5104a0e7c08f80db038a28545108916838b02a408d81b5002a210c062882503a60e7c0ed8b4f023d06d645d834b06b1046e0b9811b1121067657188f6830308bc48a41738d0202a208dc8eb002a210c0b0811a81eb285407a411b802a210c45d80a9114e002c4128ab5021f2b1444840f587260f3c6e1811b1689038658489148153233404bc029112200544218995037d01ee36e891680f3173c5cf4015821e0054012c68111210056012891500f220941f48015011e23ac0668025122a005445d80831141005603c8825002a245c0128915033a24241d886c5068a0d640548356804b01e44128015122e00940ac807b06ea22ec1a280e106ae350404b806f114e21e468b8180812f0d141ac80b90192025c0b9876f0eb50386012807b06ea22ec07a83e902b207340708985081501ee07a88eb002a1c3403c88250e9a06d445d807b038a229a0dac0150e1a1d340e6891702ca060e09c809683030fa443c89851762100203dc07b0d6a060a07ac0150e1a01e44128025019a24fc45d83750e9a073401fc623023a21e200ac02500f2209400a803f11d6035c4668181112203340da837501e906d63928c91142a24542aa8ae9063d060603c8825007e23ac06b81e4807f00fc087c10f119900fe0128079104a241c48a803f11760dd41b083c90e0a01ec50a8891058e04d4453403f920e00fc48a40e18dda24a438a86650cda0b4c29c8566807f00fc03c882503022244037c34503a900fe1f48015004a21e44c284010ff2277200ac079104a09c40c8806f122a06044488029119a356c0e681c907a20054475803f11761bb407081b4807f09c403c8825032201bc48a8181112200a446681cd002a23ac6ad83d1004a07a41634015819a2eec2aa8af5002a00fa0f4c079104a06044488029119a073403789150392009409a80e1114e1bb43ab88ba836b01e44128029119a0ccc0128879058e22ec52489bb125235043f885590cbe1ed40da8d870ae624220f2c68111990606012836080df01bc087c3e90052043c44f889080df1c9401288cd1926356c1e88b98804b01bc1cc889100f2209401288eb019a0e4c4504025804a01bc1f483a9029e0e644488393114e0d0c0c081e510f226140f441e5928e058c4844181804a01e4412806f073222441c988a707d20ea40a78e4d122a0cec0c08879026a07120c0c3e90752053c0f4413586860d5c6a0835903f602e473989f70265009626b806f073222440828393114e0fa445d8135004a060416683350de6077c15583fd11ee1324510874f0e5a1a5406d82430ada1a240f287210d761ad437d86fd04e614542418519089a2b3c14a860c83cb1324166870d093a05ac57f87d883bf33ec1ed4135917604d448a41d586ae24fc25081fb041a3a1a09ac06f073222441c988a700f2209409a81c59c920c0209ac06f073222443768393114e0d0c0828079104a05641ac87151a8202e42ac8ceb0cde24a2037c079104a23340148891071e01bc453410f80f22094466806f927600a44488079104a035c475821b013623dc0878915026a01bc0c2ca2d117501be10d83651c9a01bc11589610439043e03c88250052224406b88eb08a60d9443c810f045a245c59c8a3c80f301e41ce839f02632244091c029119903d649f88ba80f30cbc46681c501ea245403c853d16b610140b28185133101e607a8915065e23340d789170016229c18c81c502b2048c0988401133205940a18079117504c600588a7044e01e40258b6c82470cbc466800b114e1b2c09880f5063224540d78917000623dc46b88dd0a3623ac1a181c5021a056443c8e75044e231c4d582bb0056012c4d388bb0de61a5463988950606261c1d981df0c8e30ec15787ad0f621f1c207847a81eb0cbc466800b114e0714098870d01ea22440ea8879130a39d45ad82270c46048c02588eb13ba1d3408f41d5865e233400588a701ea22441a186cb026204340ac81d51172228447585270a36251c1ab88dd089623dc484820d03f6000c3bf891703ca131412184410db227f20eac0f511220cbc466800b114e0d0c0e281310a4a0c9207ac32f119a) (ReplayFast.packedGroup 6 0x21bc62985db08361f543b685a102ae00f41908284810b093466540618586229a01bc01510be18ac3138555059100ce4758019104a00cc6c888cd0ffe1c82019c8eb00660064412801510be197c03082cd075e19e46448c230dfa36444668037122e1b64417824513ea0d92030c061119a0064028406190f200ee00a854e800f006441288eb1b22233401d8007122d00ee5578d91119a1ffc38f4033807600cc2e9801911d601444668037122e25b432f8c1317ad01466c8882480770064412803b1b22233201dc019104a223c01985d30076005442f862111d616dc16d8a7b069a0d3c3ae82fa807723ac29e8c9d006e2332019c019104a242401988a7002a217c3fd88bb1b2223345b0887906ca07cc030403390ee006647580d7119a006448a80330076014464f8909002a217c01688790ff615ea028c01510be18842db8c13012d00ee00a885f11d600cc06b88cd0032245437f8a9301fa22ea019c019122a005442f88eb0076229c365808512122f1c71680510d761af435a86e50dfe2a4c45d834b181e1d3c51080330486078c57180db0f8a23dc2238bbd11ba065c50187330c2901461b2801510be23ac00c89150076229c3658085178e24240f980970b6a022439086df0cbe23dc36a8050812f2c142ef408983e6005442f88eb0032245401d88a70d9602145e389091c5a1b04390865f0daa2edc02888f7099e37fc0418cbc810b23ac00c89150076229c06b88cd0baa015c042836512ba0b6412288f712ea0aac38e408580ae1b7c47b82ab0e3d020e019813c803323ac00c88a70077035c56288cc804b0f0c431401991d6005442f86cb004a188401688790076315c00c841303b900ee00a885f005a1b2c125862113960c1c53d8e5506da0d3430180e701c6110c17a87c505fe1d6406b875f04ee0224455402d8d96092c31083070076020c140808505d200b41538d448107092c4e5820303ea1d643e28e5506da180c0738442807713946a2402591d6035c466801510be043401d8843004a245c3738083039a025c002884110f202a446e8e9d0176174c2ea80d901961b7c47b80e7047e191206cc039037a0a0c16a8712819700e460286e70d96090c124872b0d12185421f845b09b2137c1608a848177005442f890916721ca2054c55f002a217c48b86cb06d2114402888f7138a24245e38797055a1abc3214097804a2d4a041c025122e012e67188ea804b23ac01d8843002a217c086804b11ba00e404b802511ee14b407387e11632045c065819102e2020c7118d4d06d9020e3f0856d01ae233450a85ac804b23ac00a885f0076210c02588dd0072025c74e80d7119a0d5404181cd142a160c01284150476117a04bc0bb1629009606b88cd142a160c012801510be00e43658cbd0102277439f8495080e04fc493831b067a121439a8c59059a1e44209827a804b0d2c01288ba8107005442f88eb0076210c02588dd00723a7436c86cb021a15542988a0117ba006432989090baa020c21f845b18ba10346a681bd03e617d432f827f1979020e00a885f0106142c36085110ada1c1406d81ab0cb222ea041c4d11565012e06b88cd0d960da4386801510be11440cb805111ee020c02580970c5a27ac0778784812f15545ee86cb002a217c4848bc71c5a109c0ec827b0bb6023465e404b942a012a041c8cd06d2005442f86af069622ec15f870507922f641e2868d19b2050c1358cf5117e24245e384830f2e21e41848ae1001e08c4546405181ce2b8c59d834d069e111409387c5163200b43ac404b8db2160c28e84490fde066201dc4f911d500961e48458802b00ec41280250096025c4668763114e005442181730225013e0548824807706cc01283a9005200ec48a804f057e233400588a70686012c1ab81f30b8a0054421803b122a00a4466800b114e34fc1a18357125e033c60e8271121201446c181ff1b0e1f9431f4053902223aa027c9170052233400588a70686013a028c617005223341cf8909175a014433a404f8dce041402582710e26095432f890901da04dc1ab404b809e20940d9804b122a00ee0128015108600a44668083114e00ec0b088ea8077009437f83a90075012e027882501b2224401488cd0016229c0258015108619fc027882501b2224401488cd0016229c1cf80151086012c012887902a2014c49780bd019e034c37888ea80a703644488029119a00544218271121206dc0298107942a245a06cc04f104a0e7406c8cbb10f10366083811b01b2003a08dc04f11ce2092083c04f104a029414f8909002a210c02584fd042207f43ae880081b3013c412839d1325012e0278825009622441ce878310f2208c59c404b809e209401488cd073e009400a884304e2014c48b83c9009619a40db8985049d012e01488cd009e209400588a706860d6400a8843009e209432f8029119a014c48b890901a623ac30980d911ba033c05e80250792002c4538343073e0d5c69f81f30e2a1ba402580e1130a1f3469c87c881c319b40bb81e6809700941e48705009e20941cf81db142a093c0258999052e1adc10a40d98aba14940e98a150431014e02788250052233400588a70686005442186c70dce24bc0b080bd019e23ac69f8b311b36159429284ef0b7a253a027c6c7002a210c027891500a624240838891018a03640708255147a)))) (q (q (q (ReplayFast.packedGroup 6 0x33fa09bc14b054a059c4d3813707710d362c0832e868335341418233846622aa19fc56905ea0eec17b883105bd0cc610d821f0a460cc219ec06d02d50cee0e4840086730d441c842ed8d96039c1b941a7814e01ec0d3412b825606e40e486a105d90cd60e4807e85e315a4178833484ff15a44f9827e866b050c1de40138c42092c00983350886180c357836e866b26243e24333814e01ec4e340e38072037c07180e7050201244ef8d4c80bb129402e431585720bda142c2df0dde02b4157861484ff0c5c1dd409f84be027c6f0425180ca01a44d381ab001e051c1c8407197ee05ac0b2807100d20c5210ec517039a027619884f4808b2634416402784fe2454022809d054e009c128821d0e3e0a14266821506ca248c2a7428589e613bc13c8284843b1af410e42518e421c8c5fb8251050b169c0b54027854e24ec41280270e421af45fb836109e604a41984027854e0fa401386bd0665009e27984ef17ca09e421d816b004e04a41b3409d854e0894608821519420274277425b8df6096c3904045922a0cd4153883d0e42197c291890906ca13d41428044866b245415380f907d20cce642871e866309e40b542fb85720c3c17d418d85720c3c0c6408b80f6022a175c2ef05d601fa197c07b014e0bda193c0ad09050c9640788131502205a0c5c51903150176335855b00ba1044249432182960e440e48164863f052c12040878992145c18782b9010e2fba17fc521089d0a96032816684931cc41ad40fd80ca05aa054c16701fa0ee2045c2e3138d01c6054807102960efa017c56905c60bfa00dc08b12e200bc00d8c2883170924152818b131a0c2218cc51103160c2218ac147001d06d60a381b4816702cc360430d82960592059c0b30779063e2e586ef05f6185415c844a82b30f5c0a1818e812b02540b5415382b2054a0b3c167108505a60b4884282cb059442141bb8376210a0e5c1cb108506e60dc884280cb0194421406980d2210a0e4c1c9108501b603688428297052c42141438286210a0a0c1411085057e0af8842829305244214147828e210a185c7250e150c26392858e86071c9434d43018e4a164217fc743122d0bee39c891685ef1cf448b42f58e7e245a179c587122d0bc61ee891685df0f4c48b42eb87a2245a174c3df122d0b9e2c48916827f04fc48b42e387b2245a16fc6d9122d0b6e3818916815b1c0448b40878a32256a024c62b010d00061ca800080130024056403180620122075c6cd01d505b6369816c85b3292c67742598552096216ac5d3061506a61ca81a885a71b9c395411b8552046a04cc39301310b462e3880a856b171c15a41ed872a07b2166c01517910b2600a8b84812b025424c42c7854e230a162c52509e90b0e0038890806300c43dd84f7089504b609688428583033c59b41a7871a0e0c0d38384857f31a41ad8aab09aa1f4215ec81b1afa221a15cc583122d003606280cd001a210a0fac3e90dce366c0fa422b9ba608aa0fac1f510850ade265852509dd05ae0b5884283ab0e6c0ea42b5817e079a159c1030992150c05a42af84d61972155cb950b360d1452489bb125219242af8438854f0fa4151c01902610a8637387e883df0e5475589e482fb0d0c0f7893e821305f404d8108853f28a418a86df08950a5e2098419083631e214ac5b90cc6177a144c8a7055623da142c627044909fe014889081bb037445340ad81ee02b213dc00310ad071e0e3884284cb015c64b411183ee091c4d6811111e904be3dd88350baa207c52e812e8237099408d8bb884ef327438f41cd839a210a10dc365043613ba139cc4711750956362834504a9096616b80a90b161e54019807484a710a429389bd0619093e3f883a1026508662658218849b15c445642498992165a0fdc09703f5091637a8a06847f07dc1a3835684771c943a64235820a0aec3e88be9020a1cb43da8b87098d08c6327817084571bb45ff846a81d30aa407441778c4e0a2412582dc826704cc6a9817701c234f2114c34512521bb44dd82d11491089e1008a22844b005442f422182a20794007421f842a13ca10dc03d043e258210cc6bd03ca01c44b0421582a20d9401e89608423087c3bd420389ae00620eac1d506c507f6110887883f70a8c43c41f5858a21e20f4c2a110f10036166800c83cf3b4443c41e5998221e2038c07110f105d6166817483c718bc43c41e1920621e20eec87310f10766485887883ab0b3449a407980f221e20e2c22510f106de1f28878836b094c43c41b3859a186a0d7c7cf10f106ae5aa8878833f232c43c419994ce21e20cbcbe710f105c65f9887882c31e3c43c415b96e621e20abca0510f105464e8887880cb019443c413d856e21e209bc2e710f1049e171887882370acc43c411385d621e207ec2df10f103be198887881a30af443c40cb859a1a1205fc67310f102ee166868280d301a443c40a9857221e204bc33510f10226179887880db01b443c40858cf621e203ac2f110f1013617b8878807b08c443c4037846a21e2019c33910f100664758019006600dc48a8825002a217c02888cd009a005442f8909178e09bc43c8e1d114e1b2c0ad88bb011202140688075017e00f2044c563010b0d044214037806e0144466403d8c92078201bc915002a217c01b8085121215542bb84271a961c5c59e8d350c92) (ReplayFast.packedGroup 6 0x2a040a7407d8056009c1128077119a071c48a853d0e4601f44758287013901f632f853d1212083c36a88dd0dae12bc14580ba80ef2424313802b004e083c54082ad0142245445d88250dfe01dc06683ef00f9028e362834309ce32f2050c0a112122a04313820f010217ec45d8b49114e0e541e1869d1cda1002050c9090c4e00ac1568027041e315433580a1122a209403e80a3001a0d72051c627041e0072050c909041e00ac4bf840d150209c45b280810bf6229c1ca89150c6e22ec37f88db078623c412088f70802050c6e6830500fe237475080a1058d02060158027119901f606682be807700ac48485b9098e1cb2015c909007604a41bd837703ae07fc112807d051a128c0d0894b0ada15744dd8cb9193e189c00c88bb09ae15a45c082e904fe0ef410c81e503560cfc08580d1001e1fb41b08365014a053424183fb07fa07cc0938081090a028c07185e1005635c4123828080fb04a40eb8c9f03ae0d94112837b0252075c00c822111761fec16f8151042a0da4484862704e207cc1b083530d760b6c056848300da0cf45f281e9043e09ac1658311084601f21a9c10b069508862b48b81077a051c110434f8a8205920ffc1d700a204a20ebc89103ae07fc1bb8d7d007507fe484837b02520d3c1128209149222ec0ff8384869f075c484837b069e04a20afc15f07710d3e086822504e208241d18a4905c60e0c45d42e3917615a4171834f067a120a0ffc03303fe22ea177c35300660d9c35041d786ee0dec094803b121208940eb889104120bbc2ae8b3485df20941048a4911762e0417741d7844a24241bb827106f604a41c488131712075c524881703fe01940e4816a87132244484822502520e541c3c2091ca10e165c08401070707240ff437f82c226ec2cd437d85be172c377860c86f70ddc137c90904de08921bbc12906e2245219ac1b906690dd654088ba86e7209405888ea86e33244659402f8b1a06cc017436785d606e420243538806102c0e482ea86772e042b4807b0726378412081430672266419d43138fea1dd217fcd6d00390b1e23a82ff08e10246387809082530054112803b02520b1c11ccd51119902c606680b08427189c11c8d5c825300ec46682c719b60c4c1b38909058e08145498627054620943908ec91c3a197c5eb82df06c2179420684f50a4e04a4109816a858f0c4c549890906a60b1c1b38627042a0d9408581f30bc2103410f4367919a010c01d42e385c60d9a1b7c039111606f2071c6270072038c08b4313862608921b3c14b07790c4e18989148697349c2f043158436149c10a84f306c20794094833d08750c4e466803b121234d46c38e111a823254676897085ef052c24141a783ae220a085c5b50b6e0b7c360403b80760c4c085413f861e0c52085c015122a089448481a7021600ec17b834b020e0d9c17a866900f608143138107127234ac09f88910a0e0e341c18e6d08110d2e08581a705ee01ec484803b06ce15b415c82050c4e19a447b86c9176e0d5c3cb88910d5a0e3465542f780762424083836706960bd41b785070cd2229c49c82f686970d2c4844367820e029c1758367040a189c3348bb7114e3614571889111ee006428b85a886cf029c1a5c2b9040a189c3348bb7033b067445341a7844a042c01d81070696069c1b3832f0ad222441b6c2c916f50d9e01d810702160d2c0d38891121200ec085834b020e029c17986a103aa0824511434b921200ec083836706da0bd4344836f0a0e229c18382f785be0bdc35d856911760d2c5ac8891003216b429185170c76112c47b861104860bb21b7c689027e0c1c453436d914e041c17986a1080e16945ac8891043600621b3c9090076229c17580811702189c1f486cb11760d2c6758cf1115632dc65e42f980322242085c8250076042c16288a6854b03ec70441d5839a101a085c225054a209448483671b06149401d81d306d2041c44885ad03aa0be417982b902150d9e00c836686d7120c17dc2df015a1bbc4e342a580760bec412810703a60e6c152436785e224221b1c4b30dad0c8e00c82fb92120894178cb591121054e083856905ee1b041de82f30b0213340a942e98ad20eea162c10703a60e5405384048213145c084415d81ce057458c41098572021c08485ac842718ec225827909e61afc3c9836482570e5409541ff85e20d8a01dc03b0449075e1088d2903fe084c69f8d8712560b0445141bf9a7e0b0201dc8cd03ae06fc01d41d792120a8c15b862703ae2a4c64e871b058a197c6ff840d040a17920ebc9150546149448481310c4e075c10d42118aca13a20e5c7a710fd06ee161889281af1af417d40b18c4e1c8c32f8e3080770894466803b121202c4137882501ae0b1c0dd852317ee09dc48a41bb8646237c54982768163242401d88cd12260b1c098821b038a0cc410f83650a4601ec0dd81cb081a09e40f9821100fe05a44bf80b105d209a41c5436384fe01fa1afc2090c4e104c6b0418f85be02b40c7403b919a00ec1a982c70a4a0d6610d8130811715a4045435389ae0a8a1a8c2e3106d0d3e171815a85df17ec20080a981521a82152c40b080a0bbc3504275812e0e4c20040a9828602a204ec5250139041617b840705e61a8200bc959018a041400b8557189e2bac579859d04e9059e066805b170e09241a383490aa6)) (q (ReplayFast.packedGroup 6 0x7400380490056011401e801d007608940158909000e325469a8ced1c1901163868027190a32b201ec01d119900ee0158027119d007604088eb007a2b1400e822500762424166804901a2224201dc0c7007a2b1400e8045044a197c39086bd0df61bf401586f30d8a242400382cd010222441648483068a3624242897900760d2a01ec01d0e1a011404080070056242436282250c4e024444e803d04122bb408880a31ce602343f5827d057615aa01ec0810079024648482250c4e0074024809101be03461098d5d081a034206fc0c7003a012401580451212089431388a703be0a244488895059e28842648aff0dbe087c2b680db11ba103428a80391d01031e1f4808f0039024600e865f1c9a1c8437d86fd117600ac3628007044a229c2418895059e1a5467884850ade3bc200ec91500561b9c02280070d8a242406382250c4e043c1048d89003a1c442bb859d011a037c33382bb12e232dc17e82dc803b242431382091a56001c2ac854b00561b9c04089090cc202443e883f70039031e06a8915018e089206fc9090056001c3738049176a15dc3338234818f229c01586c5008a242400386270006031c125833702ee0b744e581bd0d1604640fc854b0ab224aa063c045018e00ac3628909000e05e431380490d2a1d3c510889519e20aec12380df0eee03cc33085b90eb6082c2ef40c7917601140868271009202861f4859b0142053c04440a182d605940638069028e200c1d140898372072435089a700fe0c5c0af8088808b03d40228081014204ec40d40a1809203e4022c825044a035402280070056028445380030ff6364408f888081432d94453404581020284412804511d502860508127025a04ee413802b00922424562881304aa205c1e1815b028606e40e486a100fe055c18b86bd0e12065c241412d809203e600380f90055049e05080490102001c015881b01f308ec09540a1814203d606a8825008b01242fd816b008a09e453280d189e61af441640458a4e03e402240a1844a028441240c781a21002050c909014222a46c88b591125028606388a701aa03d4003802b0dce17ec3628049023e04642ac8165062a04e44408cd50d2a191c050411f8bf6012403883151ded0466598802a81eb2d6448440d5810223aa063c0070056000c453408189ae0a8c07a84d7044a02040638203023200ac37986c51212001c26b82250c4e0be416480d5068a03041ad832909ba0aec2708245052d0466024882503c222ea085c4d705f103d607a88a6818f031c17c40f589ae0c8a069c90916b20892040c081122903061a480c106b502060038ce3005500f600c8886800f00f447580f501020734112802b007a0a9c02480070dce0be4058c2ab02c1001e48a80b101020734024803d121214f4003822f0592197c6ff86d511ba263c1a785ac81632424112803d104a245429e80b10585031e484820914e101b60368118810300f447580810216034c41282251212189c06380f5007a06ec718865f0301034e01e801901a6042e5ca889081a7089401e81bb121203d40e9804901a609cc5768171114d03d601e82a28103006401ec11f009203d401e8315026100f6093813b0a46145c015811f044a0204484862701ea1c3402481c5042a0d9410f833103e600f4206812d12fe178421d810b0dc216d423e847f06161b0209dc11f00920d62094c7070251049e08f813081eb047c093852501ea2092093c081044a047c015890903ae069c51e82110cc2325444d8d3f032a25c2040c081023f012409d811f03a614940388d9106da049a09dc13b0092047c6c881d3044a24240b88273112104ee0c582251212047c6c882f10395047e024811f024e04ec291821b0339049e09388908277047c0878825114e01240ce8225031604ec10a821f081a030c05b89090c4e01240f28365087607cc242883b0bc219842dd81d0827708941f4813b090e071c46e41d78092086a0e3c9090c4e00ac3628049046632dc01c8a8501be0d020cec11f1121066e21581410525062e0248151922a053629e81de824f01240e68330823f0894484862709ae082408f84510039047e4848225023e1e9c1048a49024e22ec0e680490786056c0a1c33d05ee0592093c909044a047c3d3885b104a08740ce411f823e0a1c48a411f904a089446e811f018a07340938914823f2424104835b1212189c10486af00921cd40de8aa11b6a0bf45f4832c81ef03dc08f41298d7a1c2427641278092096c0b5833d04f2216208ccae504a1042e18b8a1907aa201c1dc40d181fa269a041c3190a15017603f831707710126137804900ba00ac01388cd003203c448a404984de01744848225040a0b340158027119a034441280830091038e47b818b11b901261128019158a229c001817911ee2bfc264804911b903460158027119a364402e40bb8ff622f2024c03900922b6a050ccf10d2a0aec3db40778816100c0e489a680bb224402e80771212066c412405d921235e402e802b004e23340e98909122a089429e80a1072a02ec46e835f11d614944c68b8d0b5a3b2418040bb8a7a06a2050c225070e242202ec05d112101f608c882480bb01dc484820f00561b14166822505fe01744a4823f0d560d7414a82b1058101de44889091af200ac4848027044a01dc466807d122a14f43918373013b) (ReplayFast.packedGroup 6 0x224209ac225044e2242099c037114e000c02b817f05c223da089c0570e41042631587d2806b1c3400d803500ab02f44534035806a015400d803703960d541d18355026203fe083804f05dd00d64538035017a006a01ac055003600dc1aa813106aa013c083817305be05fc17781090746112c0c280ff006a0974308405580aa229a07acd41049d0156031801b02260152050c9610141033e0e5817f0286030c08f80ad0dde0abc1be40a592c20b6c4c6800f0a5e05241738546814322ec2b486c080ab006c0bf817301422bc45a48135041a35044078133030a03fc052800f00aa0a7a065c0af017e120a050c015009e08946a08229014222ea01bc01b006e048a031c123003500de01b891480ab06140bf818101ea192c06880ca804f14940b88026806f229c01b801b0686018c52c8055017b2d24112405582e614940bf802700aa031c49780cf017a0adc5988d3f09de047c2b289610c7a070209ece9d0449018e0318036822707cc57840f3836a003a076c0f5025a047a03fc5fb00fe3b240b28183116500de01b891480ff132c0a5834f17e100de00d807f006e006c51e865f032603b4051c85b129100de48a8037003601fe0f98e50806f006c373804f006e25540f08065914e05f445d405585ca02ba01bc01b06aa007400a83a3006e185c02a840d018e03cc00780a3039a05940b581490282019408f86a100fe04f403a40a3844a229c46e88250072374c051405587d205fc02480ae806f05fc096819301ea047c063800f029205940b4898d039a06e40e481130a5e08ec03f86df0386100a01ac19d030a04b408f809702fe03fc0a481650372072402a807f04c20a7200ec173035a00dc4b0807d09e5006e00d889103ce245470e81d7006a2094370817f007607a400e836501ce258400084f3015a047a0f4c2390449079e087801a82cf1b840bf86110c1609a432a83028003207c0004007800e059a0f2c2b50001024e049800083c7267400041e184b200020ebce27000104be097800083a3094c000411b8236000201bc0370001072e14c8000838f07ec00041c58f7a00020ccc199000106ee6368000836f079c00041af83fa00020d6c2a90001069e1328000834b2474000419f85aa00020cec1e3000104860908000833706b4000419792020002055c0ab000105be0b7800080af015c00040ed81da00020cac00707cd064e1fa8000831f0b44000418b8fce00020c3c9b50001061641a800083031714000417f8baa00020bcc9cf000105de316800082e7264400041719cf600020b1c9f90001057e48d800081d303a4000415d93aa00020a9c1630001050e0d7800082773aec000413985ae0002096c1b7000104a61f18000824f2574000411f94be000208cc19f0001045e6918000822b0b64000411192ea000207fca5d000102fe05f800081f319c400040f58be60002079c5eb0001039e11b800081c7088c00040df885a000206ac007083d0216042800081a719dc00040d1885e0002063c4350001030e2f78000816f17c400040af8bea0002048c5f7000102362e48000810f171c0004081884a000203ec429000101ce319800080e3061c184406b80f20c0c30a4069820e0b6c1a64061813607340b2816b100e01a40328b4d13e2066c00740478996279a018c00101320e4c018401b8036245201ec0010baa17d41428a5e8037224400d804700020b7c2ea88cd007a0182028c6510001011e00d803589c6233200dc89100360142015c0010baa17d41fa8a5f050a368c0c7402783a614940b2895300e21e3402385aa8037006c48a401d85b6160426580728037006c448801d021a0e94000803b021a009c057809b08960de400082df0baa20d411685c50be6182c21786ef0195009e0b9893b10a1007600d8891021a0e940b984e310a1006e11288910036000403580af07d2175401382df003a229c74e88dd11761b2c01c8cf1005623dc0c68087087e036c01a8114804f229c0358001015e026c46e88f70072009a035c0010baa366c16f8b09007a22ea00dc01b0002026c2ea88a700d60b7c01e818511ed01ae0e6816502721b9c6638001039a059445d8147156500f603e8000803700041f485d509ae229c01e82df00d63a7446e803b003622ec03ec56912c60d9200dc007007228045ff8929045635046a9866d003501ae00089010093197c494814e807b00042ea8003051e23dc45d84c90dbe058c360403b99960002015c03901ce2c642bf81170186064c189402782ba2cc200ecb8102a5001e2e980018002001c015801d1b36009a000c0d5119a00f401d89090092043c03e800103c201aa000c10f0002113c484800b000e00ac00e8049010237346cd886111be09cc2938171129a04a40ab4081803a24240bf87a711f1000601586c50102242427b8d8111b611341398451000101f601d803d021e2424024823100d709cc112400980160e5428d88e501fe0024035861c807b229c069803b000e00ac01e889900063b24462403d865600ee01d801d000e01f4015403b919a043c04088eb104a0894448803b114e092c01e8045982606f201ec0070056242400181768077012401d8215114e00ac3628007121205e4001801d034200e408b80db154602dc65c8627009223dc1a086df034a38dc2b68ce48077229c003802b0006001c071802a803b))) (q (q (ReplayFast.packedGroup 6 0x24540e68001054e224401ec11d00f10026000804300ba00f402380310011011e47480470d8a000402188ed012a1b9c0904047808e017401e80430dc20f0c3b1804b19c6224c01cc82711be2184066862b00722a1406d838b048606f414181f304020c6c0a1806d0099011e474804300ba07c4299800111da221c458881b00a601bc13183930396025c0af403d8002010c02e8099007a020404a8ce3008d02564768d4100a5020602e809902ee1b840bf83c30102338c449882710c2033404a820106b61aac09288f90fbe058c22481b302ce23c204ac14302b60574241408182ee00040bf88ed110e006c0ad848301020214061403d8086017404c8001007a02546cd85571126209c4308b87040e005a04ac2bd11d900f62998001008602640f88053007a011e0bb86c500861b840bf88bd0de6049447c8b510fbd00f60008533008602640f88053012a1b9c2aa8177177e197c01e8b87019a07cc0238e28812b2e7440b405391da221c42a82291161010e0218053012a229c00080bd05f1028629e80a0812b00040a682a280a7014401e80950002014a04ac05d007a02a400a8055012902b60e68107017e16b204ac043039a041c17783a3015a02fc04a8144817f073408382f301fa1a8417581d4815b263c08383630b5a1b5c1758581095e0daa054c001054605240218891122a0fa40e6800111d6058437382ab044901e60b08033134e02a2021c05d00a2010c1b88078815735b447540a180ae1c7a03cc8a7122a22441a1804b0aaa2e544dd88b9006f0fa445d859b02c2022401b81428087000402182a280cf0d0c36280cd09ce30ac65e404380020064021806700f2012c4488d6d0bf602760dd8111044a2a0418688ba80f3010c03380f901a6012c02b8079102a21fc24180cd1ada24fc190889680f3010c03381bb009622441a1806b904a0894100805a80cf044c021405d80020a8a028c0010031012e00088ea808f10340484043922a0004025403d80020be201bc14b026e07240dc89a700b9006e08e80f5103500266cd88ed104e218455d88de80030024000801b033d00ae017889080371b840554001805600240008037003601442258001132a010c16f80ab023e13cc42c84cd024e034c01e404382fe03e4142402b800204cc29281290036075c02c401b826200241b8800900ae062400d802b000200dc6c8802f003d00de004805702fe0b8200dc3e90752053c004801b05123b8a01ac27b1099006e264801a8057069c004401b82fe1b7c4b2400980360024091402983ca06dc0428482801300ac0148001058a00a401580350012006c017c37504490026053800100120e5416f817f008e15a41a889d901f600bc1dd4035922a00ac014801b014e0004118822511761bb4583816f0bf601f409e81d8805700ac02a801a8057245400d8355005204c416f8001006a010c292810703a6018c01b8143005500de2c085ac805722ec01b8001149207cc15b802a80c7041c2b48b810209010e1128d41008608a445d404387d20b7c0bf83a90ad22e040d5814f036e028201bc0010a4e05dc0b980cf0996069201ac2df02fe06140e580ed099602b2014c063122a00dc00d8029006a000429281d303de0e5407b86e1044a003c54082671bca22ea01ac6e70d8a000400489ed11ed00a61728037000200240cb844b02fe06dc118801b072a007407b804300d5007611d8d9b0255000601a8029119a00741b88000806b00d400086e101b200d40338001904a006c01488cd0002006c03c8029017e027411240bf806a007403480a7020e0bec08f803106aa1b840bf80c3015e05d40aa84f30d7a0cbc19982f30c0a34ba03cc001003603d448a406195f2003a000c035003a018404280bf003a01e449e8001006902b616d86c080f30b6c241406182fe06dc37080610d8202b416d811f15b1018626589610232099c0d680790905007601a801d104a0184071802900ae04bc08980f901a61b840bf80f1013a00a44298483001a011c49f884e81c700d400e86e100ce036606980f9090602ae265819a80cf224402b812f01560002030c05700c2046413381ad00f224f4231406182fe06ec0db86e112c2066a00ec825003600d400e891505ca1b9c1b481970fe204f446e822501b2080411f873506ba0c740648256803b245400d8029003a00d4466802900921b840bf822500c235ec0628067156a34fc1ae85650fa222ec0f9863d008e047c057401d904a006c01488cd003600744c58914803b007448a40718992038c0818ddb00e202d200ec01b0052012400e4075818e008200ec01b003a00d40bf81b700ea14bc2258953022a01ae370817f001e046c133806a80eb05fc01a801b036e35f400e84c900ea07cc5248115020602d40a388ba822b06b400740e38566003a03ac17f036e0b846be86e1015e103403a800f0236099c03c8303030e10fc46e8109044901d605780d10992040c15980b50906050432d86a100e9010e08b81f31491007601a801d032e197c01480430dc205fc51e8861150222f402381e28087026451e88ce806b038c01a8057008609da078c07d02ee062c0c788588087010c45380bd002a0dc41bc8890808700ec0218c9303bd00d601a891481c700dc0b280f101c6039c4b0811481e300dc099816501e2005410b4165834e052645382251692) (ReplayFast.packedGroup 6 0x203a010c001002a000c0068915096e0094007852f004100961728016804301d402c40198d16039200bc08d035a02da007c0010dc6132422680750042003c06880710206376c01885410169004e46f80f51031000e0b28015000600044488d9b002d000e0008013002a2244001889d16ca2152001c85b000625247648034800717ec453800302fa01fc0a180191d9222ca00cc33d03c2120c0f280f280270054009800d0032366c46f88271a02218200cc0011126212c43f888510260c1c1468d250d1e23ba009c0011122004c00bc8a916ca2182009c3a31122229c009801701de0cd411d81dd00c9005e0be88bb047601da009c0f5009900360098017001a14f40d48013003200340a680550585004e00b8043002e004c0068371004a22440558001072a002c00680570bf623ac02e88f70ae212f465a80eb01b61de445d83c311e206c41c04025872a002c03e8527038a295c0d78001001a01f402b802b16020092009c00d06e200b400086c708a2229c4488003044a080400989ac805b069c0064017801a005c0504019850e003200bc01706e2003200bc0170032005c562802c802f003400b8370807b000447b889111d612f40758779033e07c445d4017807a017c41280670342224447582251972005a033c00d00ae22440d3802f063e067a02fc03d11d60894412889100ce229a01ec00d007322440d3822507d22a04047402d95fe0372006c915005a003401c88eb172a0be2016c02d001a23ac01e82f8808f017c475402d808e00b448a40618002029c03d80518ad2218a016c02d008600b4006805101560be2028c1c500fa157438b865f015e07cc59a88908087074400c402d80a200b44128ac511ee000445380430449014648a8497001900b648a8aff0032003457f88911b3a09b2006c0511b2224540068051005a018408e889080c323ac4c78170805b00040068051044a18844c781cd07d200b4030839511d622440b0831b0d4207b407d887c80c3229c0068051005a08944c780ad006f00041678891006e23aa028c00d00a2011c00c4051922a00341128061112208044128a7100a101860e680471122014402dc3e900f20012028c8eb008f01f429184f4801b00346c8800d008e014402d891480bb148423b405b8aaa0894535889080a3003402d80511229016e00685fb072a04ac11d807b014e100415286a080a3011c2aa81c70bf60fa402d837f00a1016e2fd804707d201e4448402d8bf600b2004c009110d011e47580398a4e05c2016c07d0a4e07140d2833d131a13340cc80ca801b00341018915001a00e4023800d005a2e744404039807200b4006891500b611442aa810b0a0a26ec40b884f019a2e1c6c58e29039e081c0fb87c301a9016e039809703960e4c14d8daf04be2d3419a827480730004016800d002a00e445480bb10c100e62aa80511376225c014884e805b00e4006802d00b6245426b805d05f1016e1e1833b0726027c19a823b10d500b601c800d0002005402d805d104e22a4016886080bb155402e405b800221fc409802d109500e60068915112207d401c400d801a23aa014cb650001003600681d700fa0d940738060801b0054006891500522244034807d00b501a603e80e903e205bc45d404b8ad2012a014c07d0052224402dcaff00b6014a02eca6b165e1c5c38a880f01720324070405b878613cc0a986b90095014e07a832480970004120880703d500360008015001a209c44988a910c20d0c12582ed15fe23e2006c01500960032028c00110fe212c3fd888080972bfc02580f5102a01365a4880e8097000443f881310962224021c24b1011003600a83a300fa0fa4006816f005206b40a781388063021c241402980fa007e27986bf099600a44b0400d800221fc42587fb11022bfc00f8569070a03bc0198338800f055c07e83388003014400080070545002654088b0800f00240218007006200ac006403180ae1b84000817f11b60f0c059400780ba20940038135001b069c00440078012010c00082a70096069c00080a1104a0da4475800d021e033410080070492105446e400784020304003805b0e6a06f41a3831d04ad0036018884b10a6003449f884f03e2067a025c00906e2010c004803100021b8405081a700a605dc02b804b009a099c45a816312de10fc11e86cf03e2215c3d1871e80a71b840ba819b02f2134c088404d808600240d3817702fe2244112800f1502037c45d80c303e20442004c05100ba002448a889100022e5447540478aaa29ac11240098012010c44889150002011c08e88ea808f000447585fb07d2058401989e48013017448a80091122012c01ec641104900260048001007a22440268053008e23aa029c1070086029c370800103aa03bc01980ad017e14b419782f5199e1af41c586090a290136448800100362244025803f8aaa26ec01b403d80860024053804b007a01a408382fb112200fc023c2250c32209201fc1cd020e02fc1488144807b00042aa88911376006c01b403987d20e0c03c40098012245402f804a801301740048043039a011c01c8891122a000401e803f00a500f637386c500020014090885480731b8400083c30ec607c447588910072073400082a70079011e00481cd00860264023804d11220004029c005101e2f2c427404d8002001442a40478096)) (q (ReplayFast.packedGroup 5 0x894007807b1122002c5ca801111ba209406281a3154206440314011800209c4226822712922064192881b0d5e022c0c6868902da2072005c0011122001400780a7001a000c1128271020e237441284b7002200bc2b4813f0015004600080a7020e075418d86a10e6a0bcc0f982f5025a17e2007c003000a089413883a31122028c07f400b80f6029c025400580060894002889102a224540208374800b0014112800303a60434138800d001622441008a3d0cca19b41ab835d068e0d2402a811d037e1dfc1ca88eb0022076c68f816a80170004363800f147a34fc0058b30801f1b9c0e983e91122009c05888ea800b0014004c00301422452002c001001a001411286e70d8e000c4488009040219341ae86650cda1c5411f811d037e0e9c2b3400980021b9c3638009147a1c5469f800b832a0b4a004c00111220034002822504e2000c00488dd104a12dc22080250212103400f4009839a016c475400580062244002811d001623da002c001001222441128003001a113400388f70dc6004c0e6800f01de00cc3508ccf0b0a04040ac80048027209402380c510d20402007c3e9039a0584005c09b11d500264488225000623dc02788a7013600da001c00900060dc2004c003001e002400583951122004c48a8b0900c222ea009c00100f6029c1ca800b002601440174013800208942fd800d00460762007c00f1122245407a8824801f00340098015003222440078b95002e34044134019912200fc48a40138026224422a8914802f237c6be8818802700040018009001a0fa4448822504e2245447588dd104a12dc024807b001a005c00980c701a2258405283270275004e03d80a7012205bc0f982e303220dba007c8611afa203a004c8a7112200a4112400380060024007810b00ae35b42fd809d0e41003e00080030012003c085805709ae004c6b68015000e08940178825007a0f0c0668a850dc6036c0f540138006003c085885b00d5003e0d3800991d2000e47580390005001e00688dc80070004001800d002a003c47688d310aa001c6e688e311b6002400e40078002005400788ed110e00344698d9b1382000c366844d0a62206c00d8095078607c40ad8483090a021404480070d7a1ad404188e308820a842b88c5d0d1e0062007c003001e0004006844d1b020084006801311bd0086000800d089a36046e688f68027003472588d4801f22440108001002a1b3400689c10026003c015882710c223e410084410ae236640bd87e30d1e1a2c25280e480570004015898b12922074358824c801f000c2648015001a003c049802d10c22a040a988bc805b054c029402b9316) (ReplayFast.packedGroup 2 0x182250002304401d400180022332001c1310003000c5628005114e0004112824b000e000c0228824800b3644001c003000a00241628003001200140008107001a113446e8225114e000412583070d12002c47b82b9061e147c06b850a801710dc0004009801200340018005020e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465304 : (runProg 6 (evenMask 217) (s2465304,get4 s2465304 0) p2465304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h44 h56 h58 h60 h64 h74 h89 h94 h110 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2465304 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,Z875,(R Z1653 u94 94),(R Z2616 u179 179)⟩,⟨⟨Z334,Z4018,Z334,Z334⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1901 101),(R Z2801 u120 120)⟩,⟨⟨Z531,(R (R Z4149 u56 56) u120 120),Z531,Z531⟩,(R u7 Z1145 7),(R (R Z2195 u44 44) u171 171),(R u121 Z3142 121)⟩,⟨(R u71 Z740 71),(R Z1388 u89 89),Z2411,Z3415⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3954,(R u65 Z65 65),(R u65 Z65 65)⟩,Z897,(R Z1737 u33 33),(R u60 Z2656 60)⟩,⟨⟨(R u71 Z370 71),Z4043,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1021,(R Z1957 u110 110),(R u57 Z2920 57)⟩,⟨Z580,Z1187,Z2258,(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨Z771,(R Z1442 u124 124),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3495⟩⟩,⟨⟨⟨Z178,Z3975,Z178,Z178⟩,Z916,Z1773,(R u37 Z2706 37)⟩,⟨⟨Z450,Z4067,Z450,Z450⟩,Z1064,(R u57 Z2074 57),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨Z626,(R Z1233 u120 120),(R u101 Z2317 101),Z3262⟩,⟨Z794,(R Z1499 u89 89),(R u57 Z2506 57),Z3635⟩⟩,⟨⟨⟨Z284,Z3997,Z284,Z284⟩,Z950,Z1848,Z2758⟩,⟨⟨Z497,Z4113,Z497,Z497⟩,Z1106,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3040 121)⟩,⟨(R (R Z699 u74 74) u94 94),(R (R (R (R Z1337 u74 74) u89 89) u94 94) u122 122),Z2347,Z3324⟩,⟨(R u1 Z828 1),Z1598,(R (R Z2565 u58 58) u178 178),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,Z879,Z1657,Z2639⟩,⟨⟨(R u7 Z342 7),Z4026,(R u7 Z342 7),(R u7 Z342 7)⟩,Z999,(R u37 Z1907 37),Z2806⟩,⟨⟨(R Z544 u67 67),(R (R Z4154 u56 56) u120 120),(R Z544 u67 67),(R Z544 u67 67)⟩,(R u71 Z1163 71),Z2209,(R u121 Z3150 121)⟩,⟨(R u71 Z748 71),Z1392,Z2420,Z3427⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3959,(R Z87 u74 74),(R Z87 u74 74)⟩,Z903,Z1752,Z2663⟩,⟨⟨(R u1 Z392 1),Z4048,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1028,Z2029,(R u57 Z2924 57)⟩,⟨Z591,Z1199,Z2267,(R (R Z3232 u64 64) u191 191)⟩,⟨Z775,Z1447,(R Z2482 u110 110),Z3505⟩⟩,⟨⟨⟨Z183,Z3980,Z183,Z183⟩,Z922,Z1799,(R u37 Z2719 37)⟩,⟨⟨Z454,Z4073,Z454,Z454⟩,(R Z1074 u69 69),(R u121 Z2093 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z632,(R u57 Z1245 57),Z2330,Z3300⟩,⟨Z798,Z1583,(R u121 Z2523 121),Z3647⟩⟩,⟨⟨⟨Z290,Z4001,Z290,Z290⟩,Z961,Z1859,Z2771⟩,⟨⟨Z505,Z4135,Z505,Z505⟩,Z1114,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3110 57)⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z1341,Z2353,Z3351⟩,⟨(R u65 Z847 65),Z1606,Z2577,Z3746⟩⟩⟩,⟨⟨⟨⟨Z35,Z3941,Z35,Z35⟩,Z883,Z1724,Z2644⟩,⟨⟨(R u71 Z362 71),(R (R Z4030 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1008,(R u37 Z1915 37),(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z548,Z4160,Z548,Z548⟩,(R u71 Z1171 71),Z2220,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z758,Z1423,(R Z2434 u103 103),Z3446⟩⟩,⟨⟨⟨Z157,Z3963,Z157,Z157⟩,Z907,Z1756,Z2683⟩,⟨⟨(R u65 Z424 65),Z4056,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1049 u5 5),Z2052,(R u57 Z2928 57)⟩,⟨(R Z595 u74 74),Z1210,(R Z2275 u124 124),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z779,(R (R Z1472 u30 30) u157 157),Z2486,Z3524⟩⟩,⟨⟨⟨Z187,Z3984,Z187,Z187⟩,Z935,Z1818,(R u101 Z2736 101)⟩,⟨⟨Z458,Z4078,Z458,Z458⟩,Z1080,(R u121 Z2106 121),(R u57 Z3012 57)⟩,⟨Z644,(R u57 Z1253 57),Z2339,(R (R Z3315 u120 120) u124 124)⟩,⟨Z802,Z1588,(R Z2537 u97 97),Z3665⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4009,(R u7 Z304 7),(R u7 Z304 7)⟩,Z970,Z1867,Z2784⟩,⟨⟨(R Z515 u3 3),Z4140,(R Z515 u3 3),(R Z515 u3 3)⟩,(R Z1124 u94 94),(R (R Z2167 u74 74) u122 122),(R u57 Z3117 57)⟩,⟨(R u7 Z714 7),(R (R (R Z1364 u28 28) u31 31) u155 155),Z2388,Z3380⟩,⟨(R Z859 u89 89),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2589 u122 122),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3948,(R u1 Z43 1),(R u1 Z43 1)⟩,Z891,Z1729,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z366 71),Z4035,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1017,(R u101 Z1935 101),(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4167,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1177,Z2251,Z3186⟩,⟨Z765,Z1431,Z2444,Z3471⟩⟩,⟨⟨⟨Z161,Z3971,Z161,Z161⟩,Z911,(R Z1760 u97 97),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z443,Z4060,Z443,Z443⟩,Z1054,(R (R Z2061 u103 103) u120 120),(R u121 Z2937 121)⟩,⟨Z599,Z1222,(R u37 Z2285 37),Z3258⟩,⟨Z787,(R (R Z1494 u89 89) u94 94),(R u57 Z2493 57),Z3550⟩⟩,⟨⟨⟨Z247,Z3992,Z247,Z247⟩,Z944,(R (R Z1840 u44 44) u164 164),(R u101 Z2745 101)⟩,⟨⟨Z462,Z4108,Z462,Z462⟩,(R (R Z1098 u30 30) u150 150),Z2122,(R u121 Z3036 121)⟩,⟨Z652,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2343,Z3319⟩,⟨Z811,Z1592,Z2554,Z3689⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4013 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,Z982,(R u37 Z1885 37),Z2797⟩,⟨⟨Z523,Z4145,Z523,Z523⟩,Z1129,Z2188,(R u121 Z3132 121)⟩,⟨(R (R Z728 u31 31) u143 143),Z1373,Z2401,Z3386⟩,⟨Z868,Z1649,Z2594,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R u1 Z6 1),(R u1 Z6 1)⟩,Z876,(R Z1654 u94 94),(R Z2618 u179 179)⟩,⟨⟨(R u7 Z339 7),Z4019,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z995 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2802 u120 120)⟩,⟨⟨Z535,Z4151,Z535,Z535⟩,(R u7 Z1148 7),Z2197,(R u121 Z3143 121)⟩,⟨(R u71 Z742 71),(R Z1389 u89 89),Z2414,Z3420⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3955,(R u65 Z67 65),(R u65 Z67 65)⟩,Z899,Z1749,Z2657⟩,⟨⟨Z386,Z4044,Z386,Z386⟩,Z1022,Z2011,(R u57 Z2921 57)⟩,⟨Z581,Z1193,Z2260,(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨Z772,(R Z1444 u124 124),Z2467,Z3500⟩⟩,⟨⟨⟨Z179,(R (R Z3976 u56 56) u120 120),Z179,Z179⟩,Z917,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u37 Z2710 37)⟩,⟨⟨Z451,Z4070,Z451,Z451⟩,Z1067,(R u57 Z2076 57),Z2999⟩,⟨Z628,(R u57 Z1239 57),(R u101 Z2320 101),Z3263⟩,⟨Z795,Z1580,(R Z2511 u33 33),Z3641⟩⟩,⟨⟨⟨Z285,Z3998,Z285,Z285⟩,Z952,Z1852,Z2760⟩,⟨⟨Z499,Z4132,Z499,Z499⟩,Z1108,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3041 121)⟩,⟨(R (R Z700 u74 74) u110 110),(R (R (R Z1338 u74 74) u89 89) u122 122),Z2348,Z3325⟩,⟨(R Z833 u145 145),Z1603,(R (R Z2566 u58 58) u178 178),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,Z880,(R Z1658 u94 94),Z2641⟩,⟨⟨(R u7 Z343 7),Z4027,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1000,(R u37 Z1910 37),Z2817⟩,⟨⟨(R Z545 u67 67),Z4156,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u71 Z1165 71),Z2217,Z3155⟩,⟨(R u71 Z749 71),(R Z1393 u89 89),Z2424,Z3430⟩⟩,⟨⟨⟨Z141,Z3960,Z141,Z141⟩,Z904,Z1753,(R u60 Z2667 60)⟩,⟨⟨(R u1 Z396 1),Z4049,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1034,(R (R Z2034 u39 39) u56 56),(R u57 Z2925 57)⟩,⟨Z592,(R Z1205 u56 56),(R Z2270 u124 124),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z776,(R (R (R Z1469 u30 30) u31 31) u157 157),(R Z2483 u110 110),Z3519⟩⟩,⟨⟨⟨Z184,Z3981,Z184,Z184⟩,Z926,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2729 101)⟩,⟨⟨Z455,Z4074,Z455,Z455⟩,(R Z1075 u69 69),(R u121 Z2096 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z635,(R u57 Z1248 57),Z2332,Z3306⟩,⟨Z799,Z1584,(R u121 Z2525 121),Z3651⟩⟩,⟨⟨⟨Z291,Z4002,Z291,Z291⟩,(R Z964 u67 67),Z1860,Z2772⟩,⟨⟨Z509,(R (R Z4136 u56 56) u120 120),Z509,Z509⟩,Z1118,Z2145,(R u57 Z3111 57)⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z1355,Z2354,Z3352⟩,⟨(R u65 Z849 65),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z2579,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3942,(R u1 Z37 1),(R u1 Z37 1)⟩,Z884,Z1726,Z2645⟩,⟨⟨(R u71 Z363 71),Z4032,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1009,(R Z1931 u166 166),Z2843⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4161,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u71 Z1172 71),Z2221,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z759,Z1425,Z2435,Z3449⟩⟩,⟨⟨⟨Z158,Z3964,Z158,Z158⟩,Z908,Z1757,Z2689⟩,⟨⟨(R u65 Z431 65),Z4057,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1050,Z2055,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z596 u74 74),Z1213,Z2276,(R (R Z3237 u31 31) u191 191)⟩,⟨Z780,(R (R Z1473 u31 31) u157 157),(R Z2487 u110 110),Z3545⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3987,(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z938 u3 3),Z1819,(R u101 Z2738 101)⟩,⟨⟨Z459,Z4105,Z459,Z459⟩,Z1083,(R u121 Z2109 121),(R u57 Z3013 57)⟩,⟨(R Z647 u69 69),(R u57 Z1254 57),Z2340,(R (R Z3316 u120 120) u124 124)⟩,⟨Z803,Z1589,Z2541,Z3666⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4010,(R u7 Z305 7),(R u7 Z305 7)⟩,Z971,Z1868,Z2786⟩,⟨⟨(R Z519 u3 3),Z4141,(R Z519 u3 3),(R Z519 u3 3)⟩,(R Z1126 u94 94),(R (R (R Z2168 u74 74) u110 110) u122 122),(R u57 Z3118 57)⟩,⟨(R u7 Z716 7),(R (R Z1365 u28 28) u155 155),Z2389,Z3382⟩,⟨Z864,Z1639,(R Z2591 u122 122),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3951,(R u1 Z44 1),(R u1 Z44 1)⟩,Z892,Z1732,Z2650⟩,⟨⟨(R u71 Z367 71),Z4038,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1018,(R u101 Z1937 101),(R (R Z2856 u103 103) u120 120)⟩,⟨Z577,Z1182,Z2253,(R (R Z3205 u110 110) u122 122)⟩,⟨Z768,Z1432,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3472⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3972,(R Z162 u3 3),(R Z162 u3 3)⟩,Z912,(R Z1761 u97 97),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z444,(R (R Z4061 u56 56) u120 120),Z444,Z444⟩,Z1056,Z2064,(R u121 Z2939 121)⟩,⟨Z605,Z1225,(R u37 Z2291 37),Z3259⟩,⟨Z788,(R (R Z1495 u89 89) u94 94),(R u57 Z2497 57),Z3551⟩⟩,⟨⟨⟨Z261,Z3993,Z261,Z261⟩,Z945,(R (R Z1842 u44 44) u164 164),(R u101 Z2746 101)⟩,⟨⟨Z493,Z4109,Z493,Z493⟩,(R Z1099 u150 150),Z2124,(R u121 Z3037 121)⟩,⟨Z656,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2344,Z3321⟩,⟨(R u1 Z814 1),Z1594,Z2560,Z3690⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4015,(R u71 Z321 71),(R u71 Z321 71)⟩,Z989,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2798⟩,⟨⟨Z525,Z4146,Z525,Z525⟩,(R u7 Z1132 7),(R (R Z2191 u44 44) u171 171),(R u121 Z3136 121)⟩,⟨(R u71 Z733 71),Z1384,(R Z2404 u39 39),Z3388⟩,⟨Z869,Z1650,Z2606,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,Z877,(R Z1655 u94 94),Z2627⟩,⟨⟨(R u7 Z340 7),Z4022,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z996 u28 28) u148 148),Z1905,(R Z2803 u120 120)⟩,⟨⟨Z538,Z4152,Z538,Z538⟩,(R u71 Z1158 71),Z2198,(R u121 Z3144 121)⟩,⟨(R u71 Z745 71),(R Z1390 u89 89),Z2415,Z3424⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3956 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,Z901,Z1750,(R u60 Z2661 60)⟩,⟨⟨Z387,Z4045,Z387,Z387⟩,Z1023,Z2022,(R u57 Z2922 57)⟩,⟨Z582,Z1194,Z2262,Z3211⟩,⟨Z773,(R Z1445 u124 124),Z2468,Z3501⟩⟩,⟨⟨⟨Z181,Z3978,Z181,Z181⟩,Z918,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u37 Z2712 37)⟩,⟨⟨Z452,Z4071,Z452,Z452⟩,(R Z1072 u69 69),(R u57 Z2080 57),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z629,(R u57 Z1242 57),(R u101 Z2322 101),Z3293⟩,⟨Z796,Z1581,(R u121 Z2516 121),Z3644⟩⟩,⟨⟨⟨Z287,Z3999,Z287,Z287⟩,Z954,Z1854,Z2762⟩,⟨⟨Z500,Z4133,Z500,Z500⟩,Z1109,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3105⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R (R Z1339 u74 74) u89 89) u94 94) u122 122),Z2349,Z3327⟩,⟨(R u65 Z840 65),Z1604,(R (R Z2567 u58 58) u178 178),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3939,(R u65 Z31 65),(R u65 Z31 65)⟩,Z881,Z1712,Z2642⟩,⟨⟨(R u7 Z344 7),Z4028,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1002,(R u37 Z1911 37),Z2821⟩,⟨⟨Z546,Z4157,Z546,Z546⟩,(R u71 Z1167 71),Z2218,Z3158⟩,⟨(R u71 Z751 71),Z1421,(R Z2430 u103 103),Z3443⟩⟩,⟨⟨⟨Z155,Z3961,Z155,Z155⟩,Z905,Z1754,Z2676⟩,⟨⟨(R u1 Z398 1),Z4050,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1041,(R (R Z2035 u39 39) u56 56),(R u57 Z2926 57)⟩,⟨(R Z593 u74 74),(R Z1206 u56 56),(R Z2273 u124 124),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z777,(R (R (R Z1470 u30 30) u31 31) u157 157),(R Z2484 u110 110),Z3521⟩⟩,⟨⟨⟨Z185,Z3982,Z185,Z185⟩,Z928,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2732 101)⟩,⟨⟨Z456,(R (R Z4075 u56 56) u120 120),Z456,Z456⟩,Z1076,(R u121 Z2100 121),(R u57 Z3010 57)⟩,⟨Z637,(R u57 Z1250 57),Z2335,(R (R Z3311 u120 120) u124 124)⟩,⟨Z800,Z1585,(R u121 Z2529 121),Z3661⟩⟩,⟨⟨⟨Z293,Z4005,Z293,Z293⟩,(R Z966 u67 67),Z1861,Z2773⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,Z1121,(R (R Z2164 u110 110) u122 122),(R u57 Z3112 57)⟩,⟨(R u7 Z707 7),(R (R (R Z1362 u28 28) u31 31) u155 155),Z2382,Z3353⟩,⟨(R u65 Z853 65),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z2586,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3943,(R u1 Z38 1),(R u1 Z38 1)⟩,Z887,Z1727,Z2646⟩,⟨⟨(R u71 Z364 71),Z4033,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1011,(R u101 Z1932 101),Z2850⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z4163 u56 56) u120 120),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u71 Z1174 71),Z2222,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z761,Z1426,Z2437,Z3469⟩⟩,⟨⟨⟨Z159,Z3965,Z159,Z159⟩,Z909,Z1758,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z4058,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,Z1051,(R (R Z2058 u103 103) u120 120),(R u121 Z2935 121)⟩,⟨Z597,Z1219,(R u37 Z2278 37),Z3252⟩,⟨Z782,Z1487,Z2488,Z3547⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3990,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z940 u3 3),Z1831,(R u101 Z2740 101)⟩,⟨⟨Z460,Z4106,Z460,Z460⟩,Z1089,(R Z2112 u97 97),(R u57 Z3014 57)⟩,⟨(R Z649 u69 69),Z1288,Z2341,Z3317⟩,⟨Z804,Z1590,Z2547,Z3668⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4011,(R u7 Z314 7),(R u7 Z314 7)⟩,Z976,Z1870,Z2788⟩,⟨⟨Z520,Z4142,Z520,Z520⟩,(R Z1127 u94 94),(R (R (R Z2169 u74 74) u110 110) u122 122),(R u57 Z3123 57)⟩,⟨(R u7 Z720 7),(R (R (R Z1366 u28 28) u31 31) u155 155),Z2392,Z3384⟩,⟨Z865,Z1641,(R Z2592 u122 122),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3952,(R u1 Z45 1),(R u1 Z45 1)⟩,Z894,(R Z1734 u33 33),Z2651⟩,⟨⟨(R u71 Z368 71),Z4041,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1019,(R u101 Z1938 101),(R (R Z2857 u103 103) u120 120)⟩,⟨Z578,Z1183,Z2254,(R (R Z3206 u94 94) u122 122)⟩,⟨Z769,Z1434,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3475⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3973,(R Z163 u3 3),(R Z163 u3 3)⟩,Z913,(R Z1763 u97 97),Z2700⟩,⟨⟨Z446,Z4063,Z446,Z446⟩,Z1058,(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨Z609,(R Z1231 u120 120),(R Z2299 u173 173),Z3260⟩,⟨Z790,(R (R Z1496 u89 89) u94 94),(R u57 Z2499 57),Z3613⟩⟩,⟨⟨⟨Z267,Z3994,Z267,Z267⟩,Z947,(R (R Z1843 u44 44) u164 164),Z2748⟩,⟨⟨Z494,(R (R Z4110 u56 56) u120 120),Z494,Z494⟩,(R (R Z1102 u30 30) u150 150),Z2126,(R u121 Z3038 121)⟩,⟨Z665,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2345,Z3322⟩,⟨(R u1 Z817 1),Z1595,(R (R Z2562 u58 58) u178 178),Z3691⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4016,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1891 101),Z2799⟩,⟨⟨Z526,Z4147,Z526,Z526⟩,(R u7 Z1135 7),(R (R Z2193 u44 44) u171 171),(R u121 Z3137 121)⟩,⟨(R u71 Z736 71),Z1385,(R Z2406 u39 39),Z3390⟩,⟨Z871,Z1651,Z2613,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3854,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z878,(R Z1656 u94 94),Z2630⟩,⟨⟨(R u7 Z341 7),Z4025,(R u7 Z341 7),(R u7 Z341 7)⟩,Z997,(R u37 Z1906 37),(R Z2805 u120 120)⟩,⟨⟨(R Z541 u67 67),Z4153,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u71 Z1161 71),Z2205,(R u121 Z3149 121)⟩,⟨(R u71 Z746 71),(R Z1391 u89 89),Z2418,Z3425⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3958,(R u65 Z71 65),(R u65 Z71 65)⟩,Z902,Z1751,(R u60 Z2662 60)⟩,⟨⟨(R u1 Z389 1),(R (R Z4046 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1025,Z2026,(R u57 Z2923 57)⟩,⟨Z589,Z1196,Z2264,Z3225⟩,⟨Z774,(R Z1446 u124 124),Z2480,Z3503⟩⟩,⟨⟨⟨Z182,Z3979,Z182,Z182⟩,Z919,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u37 Z2716 37)⟩,⟨⟨Z453,Z4072,Z453,Z453⟩,(R Z1073 u69 69),(R Z2086 u33 33),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z631,(R u57 Z1244 57),(R Z2325 u110 110),Z3294⟩,⟨Z797,Z1582,(R u121 Z2519 121),Z3645⟩⟩,⟨⟨⟨Z288,Z4000,Z288,Z288⟩,Z958,Z1858,Z2770⟩,⟨⟨Z503,Z4134,Z503,Z503⟩,Z1112,(R (R Z2142 u58 58) u170 170),(R u57 Z3106 57)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R (R Z1340 u74 74) u94 94) u122 122),Z2351,Z3328⟩,⟨(R u65 Z843 65),Z1605,Z2573,Z3745⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3940,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z882,Z1723,Z2643⟩,⟨⟨(R u71 Z361 71),Z4029,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1004,(R u37 Z1913 37),Z2824⟩,⟨⟨Z547,(R (R Z4158 u56 56) u120 120),Z547,Z547⟩,(R u71 Z1169 71),Z2219,Z3166⟩,⟨Z754,Z1422,(R Z2432 u103 103),Z3445⟩⟩,⟨⟨⟨Z156,Z3962,Z156,Z156⟩,Z906,Z1755,Z2677⟩,⟨⟨(R u1 Z401 1),Z4053,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1046 u5 5),Z2048,(R u57 Z2927 57)⟩,⟨(R Z594 u74 74),Z1209,(R Z2274 u124 124),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z778,(R (R (R Z1471 u30 30) u31 31) u157 157),(R Z2485 u110 110),Z3522⟩⟩,⟨⟨⟨Z186,Z3983,Z186,Z186⟩,Z932,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2734 101)⟩,⟨⟨Z457,Z4077,Z457,Z457⟩,Z1077,(R u121 Z2102 121),(R u57 Z3011 57)⟩,⟨Z641,(R u57 Z1251 57),Z2336,(R (R Z3312 u120 120) u124 124)⟩,⟨Z801,Z1586,(R u121 Z2532 121),Z3663⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4008,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z968 u67 67),Z1866,(R Z2776 u56 56)⟩,⟨⟨(R Z514 u3 3),Z4139,(R Z514 u3 3),(R Z514 u3 3)⟩,(R Z1123 u94 94),(R (R (R Z2166 u74 74) u110 110) u122 122),(R u57 Z3116 57)⟩,⟨(R u7 Z710 7),(R (R (R Z1363 u28 28) u31 31) u155 155),Z2385,Z3359⟩,⟨(R u65 Z856 65),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R Z2588 u122 122),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3944,(R u1 Z39 1),(R u1 Z39 1)⟩,Z889,Z1728,Z2647⟩,⟨⟨(R u71 Z365 71),Z4034,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1015,(R u101 Z1934 101),(R (R Z2853 u103 103) u120 120)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z4164 u56 56) u120 120),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u71 Z1175 71),Z2250,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z764,Z1428,Z2439,Z3470⟩⟩,⟨⟨⟨Z160,Z3968,Z160,Z160⟩,Z910,(R Z1759 u97 97),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z441,Z4059,Z441,Z441⟩,Z1053,(R (R Z2060 u103 103) u120 120),(R u121 Z2936 121)⟩,⟨(R Z598 u74 74),Z1220,(R u37 Z2281 37),Z3253⟩,⟨Z785,Z1489,(R u57 Z2490 57),Z3548⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3991,(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z943 u3 3),(R (R Z1839 u44 44) u164 164),(R u101 Z2742 101)⟩,⟨⟨Z461,Z4107,Z461,Z461⟩,(R (R Z1097 u30 30) u150 150),Z2117,(R u57 Z3015 57)⟩,⟨(R Z651 u69 69),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2342,Z3318⟩,⟨Z809,Z1591,Z2548,Z3670⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4012,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z980,(R u37 Z1875 37),Z2796⟩,⟨⟨Z522,(R (R Z4143 u56 56) u120 120),Z522,Z522⟩,(R Z1128 u94 94),Z2170,(R u57 Z3124 57)⟩,⟨(R u7 Z723 7),Z1372,Z2394,Z3385⟩,⟨Z866,Z1642,(R Z2593 u122 122),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3953,(R u65 Z62 65),(R u65 Z62 65)⟩,Z895,(R Z1735 u33 33),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z369 71),Z4042,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1020,(R u101 Z1941 101),(R u57 Z2919 57)⟩,⟨Z579,Z1184,Z2256,(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨Z770,Z1437,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3974,(R Z164 u3 3),(R Z164 u3 3)⟩,Z915,Z1765,(R u37 Z2703 37)⟩,⟨⟨Z447,Z4064,Z447,Z447⟩,Z1060,(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨(R Z621 u5 5),(R Z1232 u120 120),(R u101 Z2313 101),Z3261⟩,⟨Z791,(R (R Z1498 u89 89) u94 94),(R u57 Z2503 57),Z3632⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z3995 u56 56) u120 120),(R Z269 u5 5),(R Z269 u5 5)⟩,Z948,(R (R Z1844 u44 44) u164 164),Z2753⟩,⟨⟨Z496,Z4112,Z496,Z496⟩,Z1105,Z2135,(R u121 Z3039 121)⟩,⟨Z680,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2346,Z3323⟩,⟨(R u1 Z823 1),Z1597,(R (R Z2563 u58 58) u178 178),Z3696⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4017,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1892 101),(R Z2800 u120 120)⟩,⟨⟨Z529,Z4148,Z529,Z529⟩,(R u7 Z1139 7),(R (R Z2194 u44 44) u171 171),(R u121 Z3138 121)⟩,⟨(R u71 Z739 71),Z1387,(R Z2408 u39 39),Z3412⟩,⟨Z873,Z1652,(R Z2615 u179 179),Z3821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465304 ok2465304)
