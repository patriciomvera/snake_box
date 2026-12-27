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
private def s2478454 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 92369177608216) (lf 155653) (lf 155653)) (lf 29140078338053) (lf 4362584096) (lf 131407277777063)) (node (node (lf 11678236816) (lf 138550545711156) (lf 11678236816) (lf 11678236816)) (lf 97318121808009) (lf 110514274869385) (lf 1135037413930401964)) (node (node (lf 118209782145171) (lf 139653412798566) (lf 118209782145171) (lf 118209782145171)) (lf 8781505959783715651750) (lf 14295916741) (lf 17114816747)) (node (lf 10671579287) (lf 106115288719529) (lf 53332690034775) (lf 3195157))) (node (node (node (lf 9463472261) (lf 102265050841116) (lf 9463472261) (lf 9463472261)) (lf 125906229469349) (lf 1153027619828400288) (lf 7047258153)) (node (node (lf 7674638256168252833928) (lf 117660227125306) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102815948431523) (lf 181426532859980) (lf 974931)) (node (lf 101715631349897) (lf 106114751766673) (lf 9076798002144061571222) (lf 69826438225983)) (node (lf 53330676293661) (lf 105015911211163) (lf 1144037465621479582) (lf 3227943))) (node (node (node (lf 9740205143287027277828) (lf 109962437656616) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 56628540153895) (lf 117111478853765) (lf 7449960547)) (node (node (lf 15944596496389) (lf 116561655005256) (lf 15944596496389) (lf 15944596496389)) (lf 3984712917445207425036) (lf 13758931085) (lf 2023543)) (node (lf 120407060603027) (lf 29140413874196) (lf 6376087579) (lf 9445881521099197104318)) (node (lf 123708011454621) (lf 69823350956063) (lf 6913040483) (lf 3342661))) (node (node (node (lf 9887797121270329483268) (lf 123156845821996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1035923583082487970) (lf 15436677319) (lf 68726792429645)) (node (node (lf 30238650343447) (lf 125358687682646) (lf 30238650343447) (lf 30238650343447)) (lf 7449485359) (lf 6107619411) (lf 16577650871)) (node (lf 87971467575436) (lf 531458844581478422) (lf 16980386005) (lf 3293443)) (node (lf 15235080355) (lf 106115691372703) (lf 486445941139456068) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 102264782405656) (lf 1335443) (lf 1335443)) (lf 88255274378863047984037892) (lf 106115691389089) (lf 8781695141208057757862)) (node (node (lf 2214731785) (lf 109963377180726) (lf 2214731785) (lf 2214731785)) (lf 8560118009301034123428) (lf 128106595131529) (lf 69826438324271)) (node (lf 1253401) (lf 35737416622121) (lf 47834326425623) (lf 16846119099)) (node (lf 14966579351) (lf 106115288703129) (lf 53332690001951) (lf 3277079))) (node (node (node (lf 13221601413) (lf 117658213859356) (lf 13221601413) (lf 13221601413)) (lf 125905692565637) (lf 55531042054213) (lf 128108608659625)) (node (node (lf 1812127763) (lf 1523770) (lf 1812127763) (lf 1812127763)) (lf 129205167022243) (lf 15705260236) (lf 1007667)) (node (lf 972865490711134344) (lf 864788446912512144) (lf 123709622509781) (lf 572024230268092478)) (node (lf 53330676293649) (lf 1126004372998013082) (lf 6510329936) (lf 3244331))) (node (node (node (lf 92919001325701) (lf 125355600674856) (lf 92919001325701) (lf 92919001325701)) (lf 10846928735012546469922) (lf 125908377182341) (lf 15906726115)) (node (node (lf 46730922074117) (lf 126457259802696) (lf 46730922074117) (lf 46730922074117)) (lf 97318390292621) (lf 53331750395977) (lf 974903)) (node (lf 981871590655615122) (lf 12349513892) (lf 1794203) (lf 141304359002305)) (node (lf 123708011454609) (lf 69823216705583) (lf 6913024035) (lf 3342663))) (node (node (node (lf 95118293049477) (lf 138550008840236) (lf 95118293049477) (lf 95118293049477)) (lf 26940786647049) (lf 40136939708425) (lf 13429788191944845590604)) (node (node (lf 47832446984211) (lf 139652339056726) (lf 47832446984211) (lf 47832446984211)) (lf 7449468967) (lf 14295916691) (lf 8389615723)) (node (lf 6375612447) (lf 105015642742935) (lf 16980385949) (lf 3227913)) (node (lf 24741763391523) (lf 105015911309487) (lf 1062977070778040516) (lf 3244397)))) (node (node (node (node (lf 1409359877) (lf 117657945423896) (lf 1409359877) (lf 1409359877)) (lf 125905424130211) (lf 141300197695665) (lf 1908841)) (node (node (lf 5436088337) (lf 125356540198966) (lf 5436088337) (lf 5436088337)) (lf 8560118009301034107016) (lf 7969930299079227113608) (lf 140203773485287)) (node (lf 17593863946260) (lf 35737416572945) (lf 531472590289027094) (lf 1024122)) (node (lf 53328528793629) (lf 833265998702641304) (lf 12913153249393756520478) (lf 3277083))) (node (node (node (lf 22541666164741) (lf 1277980) (lf 22541666164741) (lf 22541666164741)) (lf 8412490009117514285188) (lf 55531042021381) (lf 128108541542568)) (node (node (lf 14161240211) (lf 116561118134336) (lf 14161240211) (lf 14161240211)) (lf 1417261) (lf 5436448781) (lf 549504032302579762)) (node (lf 972878685320454280) (lf 3557187603) (lf 123709622509721) (lf 141304358953151)) (node (lf 106113677910173) (lf 35738356244535) (lf 15101321433) (lf 3178801))) (node (node (node (lf 110511187435657) (lf 139649252048936) (lf 110511187435657) (lf 110511187435657)) (lf 100616656707747) (lf 1026937276964839556) (lf 16846282987)) (node (node (lf 46732801187861) (lf 117661971955796) (lf 46732801187861) (lf 46732801187861)) (lf 1062946280693907620) (lf 1513262256791060496) (lf 7986798679)) (node (lf 18143888187405) (lf 34638307680295) (lf 16846119067) (lf 141304291655872)) (node (lf 6644080675) (lf 96111964126363120197550110) (lf 15772459235) (lf 3293515))) (node (node (node (lf 918828891648401540) (lf 105565196386356) (lf 918828891648401540) (lf 918828891648401540)) (lf 468396903785332744) (lf 57729796874249) (lf 130307900350637)) (node (node (lf 10256777044239291965458) (lf 138553498501216) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12819243183) (lf 981902380739747986) (lf 8523833435)) (node (lf 4228112407) (lf 1107989974287311014) (lf 16980222109) (lf 3260685)) (node (lf 55528357404707) (lf 140200551866527) (lf 1062977070777794724) (lf 3244399)))) (node (node (node (node (lf 2483134469) (lf 92369446043676) (lf 2483134469) (lf 2483134469)) (lf 99517413531813) (lf 1153027620231119024) (lf 7047274569)) (node (node (lf 11879456905) (lf 139650191573046) (lf 11879456905) (lf 11879456905)) (lf 10994736874783114616866) (lf 8560262142083443753096) (lf 139654017663150)) (node (lf 88520954929289) (lf 106114751783085) (lf 122609976631495) (lf 140754468946156)) (node (lf 35736342732825) (lf 549473243359494186) (lf 140202833862875) (lf 3195173))) (node (node (node (lf 40133852274697) (lf 98967321215016) (lf 40133852274697) (lf 40133852274697)) (lf 30239321546787) (lf 117111747322053) (lf 7449976939)) (node (node (lf 46730922074131) (lf 126456722931776) (lf 46730922074131) (lf 46730922074131)) (lf 26941055082509) (lf 1712333) (lf 2056419)) (node (lf 10404369013426501148690) (lf 3959840803) (lf 119311307448473) (lf 140203773386943)) (node (lf 88521223381137) (lf 35738356211759) (lf 17248821465) (lf 3277119))) (node (node (node (lf 900812294115631236) (lf 105564659515436) (lf 900812294115631236) (lf 900812294115631236)) (lf 100617059360931) (lf 179227241021511) (lf 1941613)) (node (node (lf 83418980840614172431630340) (lf 1736788) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1433647) (lf 1728595) (lf 17114783959)) (node (lf 15944663597068) (lf 279253416822489110) (lf 16980336853) (lf 3195139)) (node (lf 11208532131) (lf 106115691405487) (lf 15772442787) (lf 3342673))) (node (node (node (lf 148437157003280) (lf 123157382692916) (lf 148437157003280) (lf 148437157003280)) (lf 92919941079177) (lf 468418346611163144) (lf 130307497500845)) (node (node (lf 100615985504407) (lf 138553766936676) (lf 100615985504407) (lf 100615985504407)) (lf 16040452267) (lf 5704925204) (lf 17114833147)) (node (lf 10805829787) (lf 1107989974220062870) (lf 1135030266031079580) (lf 3260687)) (node (lf 55528357437477) (lf 9371810785588483047582) (lf 4353927054535982596166) (lf 3252619))))) (node (node (node (node (node (lf 141839281831940) (lf 94568200896536) (lf 141839281831940) (lf 141839281831940)) (lf 55528894341157) (lf 35738289045536) (lf 127008828350631)) (node (node (lf 1187857) (lf 139650057355316) (lf 1187857) (lf 1187857)) (lf 128104984289445) (lf 114912455614601) (lf 1135037413527748780)) (node (node (lf 118209782210711) (lf 2064508) (lf 118209782210711) (lf 118209782210711)) (lf 1450033) (lf 14564368581) (lf 17114816731)) (node (lf 12819095707) (lf 106115288719513) (lf 69825498701915) (lf 3277077))) (node (node (node (lf 11074084997) (lf 105563585773596) (lf 11074084997) (lf 11074084997)) (lf 125905424130181) (lf 1613893) (lf 57731139051561)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (lf 129204227498147) (lf 1794253) (lf 974899)) (node (lf 119309428072601) (lf 106114751733905) (lf 9076770979996205891734) (lf 572024230805094494)) (node (lf 35736342700049) (lf 104466155389082) (lf 1144036915530088606) (lf 3260711))) (node (node (node (lf 9740205152083120300036) (lf 116559507521576) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 30239724199971) (lf 125907571875973) (lf 8255299691)) (node (node (lf 29139004497941) (lf 117661166649416) (lf 29139004497941) (lf 29139004497941)) (lf 486415151055323148) (lf 1941709) (lf 1040503)) (node (lf 120409073885339) (lf 3557064724) (lf 1827035) (lf 9445881518900173848766)) (node (lf 106113677861009) (lf 34638576148527) (lf 7181475939) (lf 3211591))) (node (node (node (lf 86321394720901) (lf 125355869110316) (lf 86321394720901) (lf 86321394720901)) (lf 1384489) (lf 15436792007) (lf 68726792429613)) (node (node (lf 47830836387863) (lf 126458199326806) (lf 47830836387863) (lf 47830836387863)) (lf 4228243499) (lf 5839151123) (lf 1144050110474928310)) (node (lf 2214846491) (lf 105015777091751) (lf 15101239453) (lf 3326211)) (node (lf 15235113123) (lf 140200686117047) (lf 486445941139456036) (lf 3342687)))) (node (node (node (node (lf 10872832132) (lf 105563317338136) (lf 10872832132) (lf 10872832132)) (lf 88255274414894044026257412) (lf 141300197744825) (lf 9076843046387410583718)) (node (node (lf 3288473609) (lf 116560447045686) (lf 3288473609) (lf 3288473609)) (lf 8560081976655523119240) (lf 128107668971721) (lf 69826438291503)) (node (lf 18143619768341) (lf 35737416605737) (lf 52232641372183) (lf 2072701)) (node (lf 14966841503) (lf 101716973658265) (lf 69825498701855) (lf 3326231))) (node (node (node (lf 13221798021) (lf 123155772080156) (lf 13221798021) (lf 13221798021)) (lf 125906229436549) (lf 46734143692805) (lf 128108608430249)) (node (node (lf 3422740499) (lf 138550948364346) (lf 3422740499) (lf 3422740499)) (lf 1053937981860438178) (lf 1679437) (lf 811091)) (node (lf 972878685320454294) (lf 3691421747) (lf 119311441764553) (lf 572022031244836926)) (node (lf 87045020344130017658339344) (lf 137451504222362) (lf 6510329888) (lf 3260715))) (node (node (node (lf 110511187370117) (lf 126455112319016) (lf 110511187370117) (lf 110511187370117)) (lf 10847144907794660253730) (lf 1026937276964864197) (lf 16846266603)) (node (node (lf 46732801155093) (lf 1638472) (lf 46732801155093) (lf 46732801155093)) (lf 95119232770189) (lf 53331750395921) (lf 8523800679)) (node (lf 981886983952629915) (lf 1482916) (lf 14967070931) (lf 141304358772929)) (node (lf 1335331) (lf 69823216705567) (lf 7181459491) (lf 3162443))) (node (node (node (lf 112710479093893) (lf 139649520484396) (lf 112710479093893) (lf 112710479093893)) (lf 57727649128457) (lf 44535120453641) (lf 13429720636300764741676)) (node (node (lf 47832447049751) (lf 125359358771296) (lf 47832447049751) (lf 47832447049751)) (lf 7449600047) (lf 14698602707) (lf 8389615707)) (node (lf 2080595991) (lf 135802505322647) (lf 16980287693) (lf 3326217)) (node (lf 29139809902627) (lf 105015911309471) (lf 1062977070778040484) (lf 3309933)))) (node (node (node (node (lf 2483101701) (lf 1245208) (lf 2483101701) (lf 2483101701)) (lf 99517413499043) (lf 141300197695649) (lf 7047274597)) (node (node (lf 5436219409) (lf 126456051843126) (lf 5436219409) (lf 5436219409)) (lf 1400875) (lf 8560226109437932765320) (lf 140203773452463)) (node (lf 13745371906056) (lf 11215841098488869093392) (lf 531476438915268630) (lf 8389607532)) (node (lf 35736342749209) (lf 864792845495894168) (lf 12913288357932669026334) (lf 3178785))) (node (node (node (lf 40133852209157) (lf 138548935098396) (lf 40133852209157) (lf 40133852209157)) (lf 8412526037914533249156) (lf 11953868503918762827780) (lf 128108541313192)) (node (node (lf 115459056910483) (lf 117660629778496) (lf 115459056910483) (lf 115459056910483)) (lf 26941055131685) (lf 7315497029) (lf 2056439)) (node (lf 1269787) (lf 3959873587) (lf 119311441666201) (lf 141304358887615)) (node (lf 106113677910169) (lf 35738356244527) (lf 15101321425) (lf 3309873))) (node (node (node (lf 110512261177481) (lf 98967589650476) (lf 110512261177481) (lf 110512261177481)) (lf 127004935774371) (lf 1630279) (lf 16040943787)) (node (node (lf 46732801122309) (lf 123159530176596) (lf 46732801122309) (lf 46732801122309)) (lf 1062946280693907596) (lf 123709085524113) (lf 7986798647)) (node (lf 144131132739452940) (lf 34638307680279) (lf 15101288661) (lf 141304157438144)) (node (lf 2886000675) (lf 96114251527134608856825886) (lf 15369789603) (lf 3342667))) (node (node (node (lf 253969) (lf 109963242962996) (lf 253969) (lf 253969)) (lf 468400752277372936) (lf 468418346611163204) (lf 139104127639725)) (node (node (lf 87421443301523) (lf 139653010145376) (lf 87421443301523) (lf 87421443301523)) (lf 16040468655) (lf 1744981) (lf 8523833403)) (node (lf 6375596055) (lf 1107989974287310998) (lf 1135030266031145164) (lf 3162383)) (node (lf 55528894275619) (lf 140200551833775) (lf 1892455) (lf 3285391)))) (node (node (node (node (lf 2483200005) (lf 94568469331996) (lf 2483200005) (lf 2483200005)) (lf 95119098552453) (lf 1153027620231119008) (lf 7047274537)) (node (node (lf 11879587985) (lf 105565599039546) (lf 11879587985) (lf 11879587985)) (lf 10994736881380318609451) (lf 745549) (lf 139654017630382)) (node (lf 119307817394327) (lf 106114751783081) (lf 122609976631447) (lf 2089087)) (node (lf 53328528777241) (lf 549473243359494170) (lf 140202833862871) (lf 3260709))) (node (node (node (lf 40134926016521) (lf 100066832859176) (lf 40134926016521) (lf 40134926016521)) (lf 56627600613411) (lf 125907840344261) (lf 7315742819)) (node (node (lf 29139004465171) (lf 1572928) (lf 29139004465171) (lf 29139004465171)) (lf 59926672416805) (lf 15906513101) (lf 2056403)) (node (lf 87421711769747) (lf 1482805) (lf 123709622395033) (lf 9445881521099734106334)) (node (lf 106113677893785) (lf 35738356211743) (lf 17248821457) (lf 3350935))) (node (node (node (lf 24740957888517) (lf 109962706092076) (lf 24740957888517) (lf 24740957888517)) (lf 127005875298467) (lf 179227241136199) (lf 68726792478821)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (lf 3288719403) (lf 5839167571) (lf 17114783927)) (node (lf 88521223397517) (lf 531458844581576742) (lf 14698586269) (lf 3227907)) (node (lf 11476967587) (lf 106115691405471) (lf 1053968771944571042) (lf 3162463))) (node (node (node (lf 1302673) (lf 125356405981236) (lf 1302673) (lf 1302673)) (lf 128104447402149) (lf 468418346611146760) (lf 139104127393965)) (node (node (lf 118208171548823) (lf 139653278580836) (lf 118208171548823) (lf 118208171548823)) (lf 12819226791) (lf 46734747664404) (lf 16980599019)) (node (lf 10805829783) (lf 106115288719541) (lf 1135026967093543068) (lf 3293455)) (node (lf 29139809902597) (lf 1581121) (lf 4353927054535982596134) (lf 3187075))))) (node (node (node (node (node (lf 1204357) (lf 98966247473176) (lf 1204357) (lf 1204357)) (lf 55528357404677) (lf 4362469408) (lf 9076870068535266394310)) (node (node (lf 2214731789) (lf 102266795671606) (lf 2214731789) (lf 2214731789)) (lf 128104984289417) (lf 128107668906183) (lf 1957999)) (node (node (lf 963857191877664914) (lf 2080894) (lf 963857191877664914) (lf 963857191877664914)) (lf 26941189365801) (lf 118761551708356) (lf 17114816699)) (node (lf 14966579355) (lf 101717107875993) (lf 53332690034719) (lf 3211543))) (node (node (node (lf 13221568645) (lf 109961632350236) (lf 13221568645) (lf 13221568645)) (lf 99517413499013) (lf 46734412161093) (lf 7047028777)) (node (node (lf 1543675923) (lf 125356808634426) (lf 1543675923) (lf 1543675923)) (lf 129205167038635) (lf 1925325) (lf 1007715)) (node (lf 119309428007049) (lf 797232803100295312) (lf 9076798002144061472918) (lf 572024230805094462)) (node (lf 53328528744465) (lf 137451705688234) (lf 1843297) (lf 3309863))) (node (node (node (lf 84122371432581) (lf 117659019165736) (lf 84122371432581) (lf 84122371432581)) (lf 56628540137507) (lf 125908377247941) (lf 7449960491)) (node (node (lf 46731190542357) (lf 123158724870216) (lf 46731190542357) (lf 46731190542357)) (lf 486413501586505740) (lf 1679501) (lf 974951)) (node (lf 102815008776339) (lf 12349513892) (lf 1794259) (lf 9408965512754617893054)) (node (lf 123705863905425) (lf 34638576148511) (lf 6778806307) (lf 3227975))) (node (node (node (lf 95117487743109) (lf 126455380754476) (lf 95117487743109) (lf 95117487743109)) (lf 26940786663461) (lf 1646665) (lf 59930162339885)) (node (node (lf 47832447000599) (lf 1753174) (lf 47832447000599) (lf 47832447000599)) (lf 7449468971) (lf 14430150867) (lf 2056315)) (node (lf 2214846487) (lf 105015777091735) (lf 16980385997) (lf 3350935)) (node (lf 1017906985415508131) (lf 140200686117039) (lf 468429893160960036) (lf 3195235)))) (node (node (node (node (lf 1089541) (lf 109961363914776) (lf 1089541) (lf 1089541)) (lf 95119098552483) (lf 141300197744817) (lf 9076870068535266164902)) (node (node (lf 5435957257) (lf 117659958689846) (lf 5435957257) (lf 5435957257)) (lf 8560118005452542083208) (lf 128107132035209) (lf 1648378493627318318)) (node (lf 13745439023113) (lf 26941055115281) (lf 531476438915366982) (lf 8389607532)) (node (lf 1318945) (lf 106115288604825) (lf 69825364451415) (lf 3195163))) (node (node (node (lf 882795696314450053) (lf 125354795368476) (lf 882795696314450053) (lf 882795696314450053)) (lf 6641602578041397330052) (lf 55530236715013) (lf 128108474212521)) (node (node (lf 10403111059) (lf 139650460008506) (lf 10403111059) (lf 10403111059)) (lf 1053944579064430763) (lf 5436448837) (lf 811059)) (node (lf 972878684850667656) (lf 3959857203) (lf 119311441764505) (lf 4686022498755334094910)) (node (lf 87046200935750735069642768) (lf 1126004372998013082) (lf 53332622835744) (lf 3309867))) (node (node (node (lf 110512261111941) (lf 1376296) (lf 110512261111941) (lf 110512261111941)) (lf 10847144912193109426215) (lf 954875284611965060) (lf 15906726059)) (node (node (lf 29139004465157) (lf 138551887888456) (lf 29139004465157) (lf 29139004465157)) (lf 130303739076749) (lf 53331750363153) (lf 8523800663)) (node (lf 981886983952621714) (lf 12349513892) (lf 14967070875) (lf 141304224555201)) (node (lf 2617548835) (lf 69823216672815) (lf 13060772241828668530722) (lf 3195211))) (node (node (node (lf 112711552966797) (lf 100067638165556) (lf 112711552966797) (lf 112711552966797)) (lf 216195324652584968) (lf 44535120437257) (lf 13429788191944845393964)) (node (node (lf 10256632915856673923090) (lf 126458870415456) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11879702699) (lf 14430134419) (lf 8389615675)) (node (lf 4228112411) (lf 135801968320663) (lf 14295867549) (lf 3178765)) (node (lf 55528088969251) (lf 140200551866551) (lf 1044961022799544484) (lf 3342701)))) (node (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (lf 125905692565667) (lf 141300197630113) (lf 57731273498697)) (node (node (lf 9731940489) (lf 1490998) (lf 9731940489) (lf 9731940489)) (lf 32438613270563) (lf 8560262138234951729288) (lf 139654017663206)) (node (lf 17593863946248) (lf 11215908654132681342992) (lf 122610110882003) (lf 1024108)) (node (lf 53328528793625) (lf 1531963) (lf 12913288357382577635358) (lf 3244321))) (node (node (node (lf 40134925950981) (lf 139648446742556) (lf 40134925950981) (lf 40134925950981)) (lf 8412526040113757855876) (lf 11953940561512800755716) (lf 128108407095464)) (node (node (lf 15944596496403) (lf 123158187999296) (lf 15944596496403) (lf 15944596496403)) (lf 59926672416811) (lf 7315496973) (lf 2023651)) (node (lf 32437539397651) (lf 3691405347) (lf 123709622493385) (lf 140204578693311)) (node (lf 123705863954585) (lf 35738356244511) (lf 17248821471) (lf 3211583))) (node (node (node (lf 110512261243017) (lf 100067101294636) (lf 110512261243017) (lf 110512261243017)) (lf 100617059377319) (lf 56630687899719) (lf 15772442795)) (node (node (lf 83417800140907063963435012) (lf 125358553464916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1062944631225090188) (lf 123159329734856) (lf 7986667575)) (node (lf 17594132414484) (lf 30239992635415) (lf 16980386011) (lf 3162371)) (node (lf 3422904355) (lf 96114251522628260181950494) (lf 15772475619) (lf 3178833))) (node (node (node (lf 385041) (lf 116560312827956) (lf 385041) (lf 385041)) (lf 468400752277356552) (lf 360328107062231048) (lf 139104127590605)) (node (node (lf 100615582834835) (lf 126459138850916) (lf 100615582834835) (lf 100615582834835)) (lf 11745452199) (lf 46734814781461) (lf 8255266875)) (node (lf 6375858207) (lf 1107986675685179542) (lf 1008926177527169180) (lf 3211535)) (node (lf 29140078370853) (lf 140200551833759) (lf 61029808365639) (lf 3309935)))) (node (node (node (node (lf 4630683653) (lf 98966515908636) (lf 4630683653) (lf 4630683653)) (lf 125905692598437) (lf 1153027620231053472) (lf 57731273269289)) (node (node (lf 14027071633) (lf 109963645616186) (lf 14027071633) (lf 14027071633)) (lf 10994736881380318601250) (lf 876621) (lf 1007735)) (node (lf 119307280507017) (lf 106114751766697) (lf 9076798002144061571270) (lf 69827243663455)) (node (lf 35736342732817) (lf 549471593488007194) (lf 140202833862815) (lf 3309861))) (node (node (node (lf 40134926082057) (lf 102265856147496) (lf 40134926082057) (lf 40134926082057)) (lf 30239724216359) (lf 112713432342661) (lf 8255283307)) (node (node (lf 46731190509587) (lf 138551351017536) (lf 46731190509587) (lf 46731190509587)) (lf 216197523944275980) (lf 1679557) (lf 1859795)) (node (lf 102815008792731) (lf 3557179428) (lf 1008925627905638600) (lf 9445881521099734106302)) (node (lf 123705863938201) (lf 69823350956087) (lf 9445746397715736690848) (lf 3178821))) (node (node (node (lf 42334217805837) (lf 116559775957036) (lf 42334217805837) (lf 42334217805837)) (lf 127005875364007) (lf 127008023060679) (lf 59930565189677)) (node (node (lf 30238247673875) (lf 139652204838996) (lf 30238247673875) (lf 30238247673875)) (lf 3288719399) (lf 6107603027) (lf 16577781975)) (node (lf 10805813403) (lf 531458844581576726) (lf 16980336797) (lf 3252619)) (node (lf 15235063971) (lf 140200686117051) (lf 1876069) (lf 3211615))) (node (node (node (lf 1433745) (lf 126455917625396) (lf 1433745) (lf 1433745)) (lf 97318121824393) (lf 119310502125765) (lf 1135037413930598572)) (node (node (lf 118209782161559) (lf 1884262) (lf 118209782161559) (lf 118209782161559)) (lf 16040452263) (lf 5704810516) (lf 16980599003)) (node (lf 12819112095) (lf 101717107974313) (lf 1135030265628426396) (lf 3326223)) (node (lf 55528894308389) (lf 35738356162593) (lf 4353900032388126785574) (lf 3219847))))) (node (node (node (node (node (lf 1335429) (lf 100065759117336) (lf 1335429) (lf 1335429)) (lf 55528894275589) (lf 106115691389105) (lf 9076870068535266394278)) (node (node (lf 5435957261) (lf 105565330604086) (lf 5435957261) (lf 5435957261)) (lf 6789194545579406164104) (lf 128106595147913) (lf 69826438324327)) (node (node (lf 963870386419851410) (lf 139654889193596) (lf 963870386419851410) (lf 963870386419851410)) (lf 35737416622125) (lf 1761367) (lf 16846250171)) (node (lf 12819095703) (lf 106115288703145) (lf 69825498701911) (lf 3227927))) (node (node (node (lf 11074117765) (lf 116558702215196) (lf 11074117765) (lf 11074117765)) (lf 125906229502117) (lf 55530505183301) (lf 128108608659657)) (node (node (lf 1812111379) (lf 126456320278586) (lf 1812111379) (lf 1812111379)) (lf 129205167055019) (lf 1925339) (lf 1007699)) (node (lf 828750302635278472) (lf 864788446912544912) (lf 9076798001593970114710) (lf 572024230804963390)) (node (lf 53330676293657) (lf 137451705688218) (lf 53332689952801) (lf 3195179))) (node (node (node (lf 92918464454789) (lf 123156577386536) (lf 92918464454789) (lf 92918464454789)) (lf 56628540203047) (lf 125907840311429) (lf 16040960235)) (node (node (lf 29138736029701) (lf 125357748158536) (lf 29138736029701) (lf 29138736029701)) (lf 97318390292645) (lf 1712209) (lf 974935)) (node (lf 120409073868947) (lf 1507509) (lf 2056411) (lf 141304359002337)) (node (lf 123708011454617) (lf 69823216705591) (lf 7181492323) (lf 3260743))) (node (node (node (lf 95118293082253) (lf 1409068) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663433) (lf 44535120453701) (lf 68726792233005)) (node (node (lf 30238650327059) (lf 138552827412566) (lf 30238650327059) (lf 30238650327059)) (lf 4228243495) (lf 14698586323) (lf 8523849851)) (node (lf 4228128799) (lf 135802505339063) (lf 15101173917) (lf 3178761)) (node (lf 1351717) (lf 140200686117023) (lf 486445941139210276) (lf 3178861)))) (node (node (node (node (lf 872488965) (lf 116558433779736) (lf 872488965) (lf 872488965)) (lf 99517145063587) (lf 141300197744801) (lf 9076870067985174806694)) (node (node (lf 3288604689) (lf 123157516910646) (lf 3288604689) (lf 3288604689)) (lf 8560118009301034123400) (lf 8560262142083443769540) (lf 1648386740300103726)) (node (lf 18143619768329) (lf 35737416605713) (lf 531476438915366934) (lf 8389607532)) (node (lf 35736342749213) (lf 864792845495992488) (lf 69825364418591) (lf 3244315))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (lf 8412526040113757855906) (lf 55531042086981) (lf 128108541542600)) (node (node (lf 14161207443) (lf 109964048269376) (lf 14161207443) (lf 14161207443)) (lf 1053944579064422562) (lf 7315529805) (lf 679987)) (node (lf 7969822190145161576584) (lf 3557187619) (lf 123709622509769) (lf 141304358985951)) (node (lf 88521357631641) (lf 1564735) (lf 6510215200) (lf 3326251))) (node (node (node (lf 92919001391241) (lf 138549740404776) (lf 92919001391241) (lf 92919001391241)) (lf 10847144912193109418018) (lf 1026932878649892996) (lf 16040943843)) (node (node (lf 46731190509573) (lf 139651399532616) (lf 46731190509573) (lf 46731190509573)) (lf 792728653582860428) (lf 1513254010118275088) (lf 8523800631)) (node (lf 1286173) (lf 1499191) (lf 14698569883) (lf 141304291885280)) (node (lf 2885984291) (lf 69823216672799) (lf 15504023779) (lf 3244363))) (node (node (node (lf 918820095555379332) (lf 102266661453876) (lf 918820095555379332) (lf 918820095555379332)) (lf 468400752277372964) (lf 57729259970569) (lf 139104127639781)) (node (node (lf 10256777031044749778962) (lf 1835104) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11879702695) (lf 14698569875) (lf 8523833451)) (node (lf 6375596059) (lf 855785096552431766) (lf 16980287645) (lf 3195149)) (node (lf 29140078338083) (lf 140200551866543) (lf 1062975421309026468) (lf 3211631)))) (node (node (node (node (lf 1409392645) (lf 139648178307096) (lf 1409392645) (lf 1409392645)) (lf 125906229436579) (lf 869299194036617376) (lf 57731273498665)) (node (node (lf 10805715081) (lf 138550679928886) (lf 10805715081) (lf 10805715081)) (lf 58826892337187) (lf 8560262142083443769480) (lf 131407344877742)) (node (lf 17593863929864) (lf 97318524526761) (lf 119311441748167) (lf 17249050861)) (node (lf 53330676293663) (lf 67624193450011) (lf 123710025195735) (lf 3178789))) (node (node (node (lf 22541666230281) (lf 94569274638376) (lf 22541666230281) (lf 22541666230281)) (lf 1368103) (lf 11953940565911115702276) (lf 1925227)) (node (node (lf 29138736029715) (lf 125357211287616) (lf 29138736029715) (lf 29138736029715)) (lf 59926403964965) (lf 486432745389064204) (lf 2023635)) (node (lf 10404368998033204142098) (lf 3691405331) (lf 123709622493337) (lf 140204310257855)) (node (lf 123708011454623) (lf 69823350956091) (lf 15101321377) (lf 3244351))) (node (node (node (lf 900803498022609028) (lf 102266124582956) (lf 900803498022609028) (lf 900803498022609028)) (lf 127005875314855) (lf 179226167279687) (lf 9224444023324234498218)) (node (node (lf 83418980732527781374738436) (lf 126458065109076) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1062946280693858444) (lf 123159329734800) (lf 17114783975)) (node (lf 17594132414476) (lf 34638307581975) (lf 15101288605) (lf 3187075)) (node (lf 3615787041520735256611) (lf 106115691405495) (lf 15504007331) (lf 3244369))) (node (node (node (lf 385055) (lf 117659824472116) (lf 385055) (lf 385055)) (lf 97318121824421) (lf 468414498119122952) (lf 139104127590573)) (node (node (lf 118207768879251) (lf 1867876) (lf 118207768879251) (lf 118207768879251)) (lf 12819226795) (lf 5704925252) (lf 8255135803)) (node (lf 3468267126628559306774) (lf 9076653869361651826838) (lf 1135030266031145116) (lf 3244303)) (node (lf 24741763391493) (lf 9371810785588751483038) (lf 61029808136231) (lf 3342703)))) (node (node (node (node (lf 4630814725) (lf 100066027552796) (lf 4630814725) (lf 4630814725)) (lf 99517145063557) (lf 9445602264933327044768) (lf 7047258185)) (node (node (lf 14027202705) (lf 116560715481146) (lf 14027202705) (lf 14027202705)) (lf 102816082665643) (lf 876635) (lf 974947)) (node (lf 119309428007063) (lf 97318390276241) (lf 8191327264458147414166) (lf 69827243663423)) (node (lf 53328528777233) (lf 4501284809600976371738) (lf 1008928926708973726) (lf 3211559))) (node (node (node (lf 9740061028098951421956) (lf 105564391079976) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 56628003282983) (lf 125908377215173) (lf 7315742763)) (node (node (lf 46732801122323) (lf 139650862661696) (lf 46732801122323) (lf 46732801122323)) (lf 486415151055323172) (lf 15906480325) (lf 137455464104146)) (node (lf 102814874558611) (lf 3557179412) (lf 1008925627771322520) (lf 9445881521099733975230)) (node (lf 106113677893777) (lf 69823350956079) (lf 1859683) (lf 3227973))) (node (node (node (lf 9887797112474236461060) (lf 117659287601196) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 819750800968704162) (lf 14362935495) (lf 68726792478765)) (node (node (lf 47830433718291) (lf 123159664394326) (lf 47830433718291) (lf 47830433718291)) (lf 4228259887) (lf 5704933395) (lf 16577781943)) (node (lf 10537361549) (lf 531454995955236886) (lf 15101239501) (lf 3260675)) (node (lf 11476983971) (lf 106115691372719) (lf 59930162274341) (lf 3277151))) (node (node (node (lf 1433759) (lf 1474612) (lf 1433759) (lf 1433759)) (lf 128104984289447) (lf 128106595147973) (lf 1067481769849749676)) (node (node (lf 100615985488019) (lf 138553901154406) (lf 100615985488019) (lf 100615985488019)) (lf 16040583343) (lf 14564368595) (lf 16980598971)) (node (lf 14966595743) (lf 101717107974297) (lf 1826911) (lf 3178773)) (node (lf 55528088969221) (lf 4362584112) (lf 4353927054535982366758) (lf 85772107743256))))))
set_option maxRecDepth 524288 in
private def p2478454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfd61f983f501012c2e07e812e8e87273c39f47418e861acc3a04acd95fa07bc10087110e2a2bdc33380bf15992c263888b078d4e13da582c4db0a212c0e33188f69603129c2b94aff809e020257eca0f067915f6507893a8aef15f42518576949701345254afb8d460cfa57cc6e70e212bde507833e95eb194c1554af3844617aa578c2a509512bbe10682a1059d2bb615081e495d7014c1474ae989c216042864ae78dce1c9a572c7fb0eaa000a3dfc7f90f7d2b8e072811295c3095c02a828e95bf037408947698ff21da256ec6d70bae1afa529c6bb0e3215145294adb82c215142628572932b0e044ca4ad98a46149427585a095af034455ecabd067d1f4e3e984a095ab08dc1bc4ad386560d7a568c4cd08f1265e1ba837305f6265a567c6bd0c1d2b3637586e912412b2e02a849495832b04564c6a709f12b1e195833c958b038406e892a958707f44d14a9788522a5a560c4fd0e1a108c32c85ee957f0d0455ec6af09f12aee383870909512ae607286d506b92ade22a85fc956b0c84559c31901012ac60cd85ae8eeb1dd403c4aaf86161012556c06d05a92aae07b80b29553095c1b84aa783421012552c4db09f12a8e1bd83469543088454fc38706892a76113834a953704041ba48998d9222623e7c7cf09412a660cc8400952f17042f04a958d761acc549c0fd0a452a460d3811094db02b45364a8f81a22a2a546c5e50d5613ea545c42909f92a2607e8372950f0ebc1b84a8583362a0e01e8116950303f41c2837294ff18a42f54a7d82320a1a53dc6f9120929e637d892494ef09441b84a75888a17ba539c1f704e929c603682d694df08f41e1835a94db06040a64a6b807a044a534c6a50bc5299e15282d4947b0cb449d49458b9e18a451e44bf9486088c14685eb0bda12fc012844c836b06d44a24a6581fa0dd2531c5cf0dba1174313860a94c31b4c120835a94bf18a41444a5d8bc6296e352870e94b3185c120826e94af090430e827094ab032c1a1423587ae0e9a117c22f000e08d2529c4c30c9a12a2528c5490291293e1c48344949b01e41ea87b98ef21fcc3dc4a4b84460a323bfc09b0101035e00180d70eaa1fec3bf4a49845208540054a478b9e10fc31385ec948b11142544a43844611242f64a4181f2020251fc1e7067928f610885ea947717442f44a398096110424a4a3781360bcc0404a35886a1f2c3fd87bc8eaf1d5c3e584a0946703f422e852294630cb419e4a2f8b82178a123c35d06b603a41238245125528b63fe87589457118c315845e94531b9c3874a278c8e1a6417f82f90749289604580890805288e0c2854d0b41288626d850e943f11dc0468472943b06e450dc1af0101286619f872b8d5e13ea394c72b0d3a1ca250bc6f30731285635186a90e4d284e35285e494231b3c1e3835c941f1aa43884a0d8df62452505c9f314130204503c13d07d60e9a4f9c29f13e5281614f89e0940710fc2f44a018ada12a24ffc6e106e527f63a4896093f7117429349f9827e25da4fbc5d30bd527d63e684a093e70fa41d249f187d602024f7c62b117127b636d837293d70f8404049e987de0fc404049e78e8e27962cd86d90e7d278e1e388be93c304f404049df85420eaa4edc3af077a276c1d349dd87de24124edc6ff0e0a241a4d5c13d07d626aa1edc3d907b527662c38726938f0e9c1d5817d138d275e18b808093ab0fb41b949d384aa0fa41b749d18df61bf425449cf87ca0f9c04049cd851e076414849cb87ae0dca4e4c2550101271e17b8080938b084414649c38b9e17a24e0c213069526fe11389bd8cee17aa4ddc257051926e63c487c78fe61f1a4dbc73d120926d622e86dd0a4526ce37386630e1d26c600589af89d214124d6c6ed0e2126ae1b989a98d660e9a4d3c43f0bd92696128837493470cac1a049a18d92267e195835a9303260407743db87b602024cac25513292676005899b84a20dba4ccc2f1132f05f4040499587be0dba4c9c53911b1264618d8255051d263e18d8080931b0844005498b87160d1a4c4c3dd074d261e29d88ee930b1af428249838db214824c0c7850f1b1ff43c6497f90ce0c7445d497d8cee1c623d3c7fd0f4d25ee2e086130bc925e60e388ee92ef13a405949758e8e22d23d5c7910fe61eaa4b9c53b038e04ba4b8c539025925be1c4838b107d1e8e12487890fe61e8a4b6c66f129925ae1e3872692d301e4250877512cf1ff43e649658e32258e339892492c31be438c495f89ca148a4aec1a10b55256e37f86be92b3254427486be92af13a400549558b9e18a430349538b0e16aa4a8c217129f08ac005494d8cea12a24a5c2410bf525262b385570951251e272851c928b0714040494380f2010c3b987fb0ecd250636985fb0d5a0d7a49fc06705ad1df63e4876580f21d943be493d8366070c040493b83ea0cf249cc203067924de0fe833c926b0cb419f493385ae0b4c0ed82ae9263069c200492f8b8224b60fc85e28463001400482309257000c03c87590ffa1dd23aec0030eb71d743ad492989d6149a493c32b067d24962ac856b0951248e2178921800612843ad87f90f9d247e376870e923b0e84169491b8e021c0c25449198382107248bc20f043e002a48ac55d122715c4254491181d616241dd890f8a1e1abc1ae490d8b0216aa485c8f70c2623f2484c20f0015) (q (ReplayFast.packedGroup 6 0x1fec3b947778ff61f6a2e6c7e50b9912863e884a080f31dec03c47738ee601e23b0c77700f1000e3b080028ebf1d7c00147638ec6000a123c6d1048d2c6e1c28b1a92231b54488492f8c2e24ba51cc53914712d963398a6696c7184c5174a11866628424c8c38113212bee1f68afa95eb0be457a4b618b8217ea5afc8a70c3222725aec69d0e212d6e564871096b31b7422e860496a3136c072850e9597117456547798ef201e2516c003145a1e123a5c74b11dd2bee36d87050e891ee6361890487a31ee41e8496781962bea3eec4a112ce1f723acc75900052d2e2148476968309041384b3d909a266631088f68e9f16943a7409b8136266259bc5d303c92cae35685e28f9704041b94755800608243aa87fb0f2d19ae25087cb0ff61f9c3354b298d5a0d02590c31f01012b3605f892a9583002c502c2a1074927ae15181e4929319e433884a88eb704dc001875b0f1d1f36250868d0f9a1ff43f74053959a014c43345b986460c6c20d81b10101014e0298b1e82071b8408183728a8f151c2a1873e8aef034457b45258c4222da119c00d0eb9014e0298233117615dc18c832113d614940e08383083616e42c6c08101f204aa2bbc1c10aee0f8c58c457b80aa04c2119c8bb00a608cc5a44577882e0e0c292c407102508ce38584f307ae2ccc2b984c504660c641908081036204f40b0448d83fa23da119c70b09e60f5c599833b140a105c1c08a050ae6131426182d314e2076c25c8b3d0a4a08cc16b80230af5120e383864d0749014e566805310cd0ea631985ea838f0f744824053838e014c2bb8483163e0ea42468407101912360a789ad10122ca40658abf09fa079c21488a50ba22b021d4c3a9101a032c2468949054a1c1c5908b41059d0ea62468949166e1c1c595874b0751120e0e3880b080f032c57b41c780a6232c45d8577135a22a456b81c710610b262c7858d12d1071e203832106321c2c27981c701020f6c16444078e1613cc0e384830e1613cc0e38b2b080e2d4259bc949054a1c1c59082d2880f101c1ed4b2b8cb21c3435386e709ee10a44a4867111f52ace27a84f68aef2b342bb8866940b06fc59e47438e8601e244cc5a908ce14322bbc9ad115222ec38584f30aee22645a58321063202040d88b589267173c36e860e913322ec499870b09e615dc19d8899167a06fc0338417166605841c88573027e2bbc2618a7112e7086c005493391761c2c2798577038e22645028b3300ce15cc0b084b9027e15ec02284c300160a84169489992660f6a40bc07903561d0e3b987fb0f2514960b082d7027e2922203c067123a0582029cacd11762acc2038867163e014c5a4848d86420c6404083db027a0e8c152894880a7070419d80530722108420b874b169207041ed806702c20e8448e82cf0cb2079c3868abf0dce032c40b405389e61c2c5a485570382014c1ed8b5a80a7134c029857a880f101c43344838e962caa203c70b09e6071c2038b310e862262203cb1f1692149418e83190642053c203870b09e6071c5ac44078a761c2c27981c7075e103420383db0102273c44a818b030e16f44b98483091a0cac4d68b29166e22b41ad85d50dce1c9411b86850c1114962928895065620c4068833e963f2b5c418452596922c7c5ad451f8a3e1adc2924b5b92922d5e1528b558e0e0e925a8c90512921b9c152870d074619645a3c15f05a51e663fe8798968b1b7422e8524963f26b438584f3163e2d0e1ed88a8963f14ec0e384d300a215ec2a185bd081604c2559cacd11762d1c5598866946b28d42504ab38e1613cc2bb8b4b16862c7c0d88ab316962d0c5a589ad0e1613cc59e88a8963f2d2c5a189ad0e1613cc2bb8b1f06322d5259fc7570f792c7e5a58b43135a1c2c279833b082e0e4459f8a050c5a2c7a5a1c70b09e615dc19d81bf0642019c5a18b4496972d2c499c70b09e615dc03e81bf0642019c0b085490ae61294261891d12652d1e5668b4710cd2d360178128968f1c2c27988bb038e2d345a38b5106322d5a5acc2c901012d5e4d6870b09e615dc5aac08111520b2609e83a3059205825a9c3d30f731ee403c47798fe61de25a8c70b09e622ec5a68b47038e28145a44b4f8a1617f25a6cb4716970f6c5a4c9ad11512d1e38584f30aee071c190805100ce2d1605084b90ae615240b04b43837e014c1c884169683079c55f4b3f8e1613cc4d68b3d1012221406589a309f213f40f386a708461c3432c85df0be2229259ec577140a05740d88081053e0e8a44cc6c311310a2e0f3828a967707f44314a059666281459cc4c30ae52cde4d68885107a229c59ac32b14c12c7e4428b1f114928162bb8b330ae613140b08a0505a52cce2a38549074d2cc636386c911192cbe45188ad0b0e2282596c06702c115ee05084c500ce15ea3ffc0cb0ffd2cae1ee841c9653252441047438a5e1d0a593c38d08412466195893687530f74152891907520c6419089e0964b136c27b4b2380d2086c16a4b2182be0eaa58fc32b0e2a2c242ef833c89eb1aac27a85e4963b03dc2904b1b86e60dc407c89c8838f06ec0e3857696332be44824b178d0a1c9258ac187010115162a285430a392c4e1f083df01011d0e3a586d90b3616f425c84d312361d0a588c20303ea2122587c32b12752c3658686250c32212a586c8410c3623224c7c323131d) (ReplayFast.packedGroup 6 0x340e0cd85aa9a0302940764cff844a002a67ec6bd0d6a2a4a67dc6a50e2133e636f825b06f133de25e845099eb147c56c818b0205335e66b85e899e71dcc3b6805e99d71bbc6754cf183fa2292677c4db0a1933b6139802f025d33ae378896899d3036c28f4ce78baa1afa672c505004a04b2671c4410a0933860728ab919bf1abc2874cdd81862a1266dc4530a25336635786a11899335e015844c99ab161c2d44cd3837e0c8c2104b2981962ca2651c455194533462e7860a999f036c2bf8b74999b15642544ccb8a721412664c3bb198f065c2004cc586be0d6c3af81710f1203ba661c7590f86115a65ec2f519793306103834095832b0465fc13f074d32f60ef82aa99771bcc4554cb986560ef41ae4cb384320d12637c1fb18dd2ca60fe8b29196532de11b8a86996b1f143e74cb383fa1792060c0310182045a658c0c3067d32be354872494830e0c589837106e609745204c898cba3222656c37f06e932ae37080fd12bd32a615481e481bf038c06f892a994f0cd419b8758994b03941b04ca38c3a328c3568a6099471b4c12085fc994310fc4c285ec993f1c3437486eb0fa5327635d851c993709041394c998d9a161c3914bd58d9a14345ea8722992f198c49642fd85fa097a64ac4290c46178435584f68c83190435843c3878a0f0c3b04c9396de2f4c1ff4c9189de1afa646c8f71196323447e4c8f8b9e23f2646c22718a1322e26f84fa9913170c4964c8782ca05cc2d54163876a058c2004c858062044a3fec3390ff9320e17482e104dd3206105827082c7058c1cd4c7f85c21f3263ec8cb11ca298c47e4a6f866629ba61bc33301c230da63dc6ab0bf9312e5728c4a98f31f3c2e2875c98ef114c2934c7586ae09ca639c309077e0ffa3d3c7a70ee931c621881ff151931be3ba8c6d83d61d62635c33314c131a61db8ae698cf0f1c3924c6580f21ecc18a4c6389421faa630ca9d11ed317e047811698bb137427b46898d121c9262dc3110346101262cc8f718af2a744334c55832a038408a49ed87c627b2629c10d04e130ae2e28c2a98a3173c31385ea93f71b744fd4a73989e1d740188a72989f07a411c826e989b0d6c5c8835c98971e5c1054c4983461d82623c5d30bdd311601881ff04e9310e034802c9883064c2004c3f84ea07341394c3d861621a261dc19b022130e6034800a986f0f141ae494d929a23da61ac30d04e930ce3638a20986310141858866983b30744294c2f8d9221b2616c3cf079a1dd2615c1ed0bc530a61378ad5875e2b52613c0370346045a612c1e704dd308e0d08400984303bc5084c1f84de004c1394c1d876e2e6260dc03d04e130662e485fc8b0b16142d5474d8e921d34479497592ea22fa60bc905182b1d1c4774c13895a13f2608c867181f19dc47b4c0d8062045a605c7d30eae1d8c3de83390ffa10d2604c3090766100a603cbe10ef21f7c5528590980b1d344774c0395462252600c4dd0d612f1e36e8627178d2ffe0c983b508012ff618483b307fd2fee45d8bf98e9224125fbc8830e9221c25fac71b17e716943a84bf189b6137c5f7ca2d01e12fb60b381690e4d0f2e379858b07952fae33b886697d3108c0164be7876e1c9a5f2c3af082d2f8e3d0824e97c3137427c4bdf86ea102c1bc43cb87961c9a21dc43b0c4e17a254cc3b715312f7659f843297b71d5c3b64bd9846e036c1bc4bd7833220c259dc1f516752f5622986850c092f4e1df83c10ec12f4626787570fa92f3e37983b713b12f360d3819910552f2e06284f897931bcc4ec4bc788ba173c531860505fa1a6412f864703b217aa5e2c2f30d2d2f0e21485e4978306a40f581fb15992efe26684c9176d276636689d8977b1d843e2845897771b4c1208617177317042fe4bb78b06162c4b44bb5806e2ece0d2811697630a542e481d6975f00c41384bad8df61bf44a64bab89be13e25d4c67b0ce612a25d3c0cb067d1eae09b87ab05312e963798725073e0b943228ba380f21fd43464ba18a4213ac2544b4b8c462d2a5cfc64500061eb414c49818152260409b4b9d8d7a14725cdc1e706952e6618583fe972f0f1c367833314220d6c5c8c23d17212e5655c87bb075e2e4e2bf873e972308e45624b8f885613f25c6c23903d209c23bec77d08b52e2e367835a97131b5c3488604970f06840aa4b8591d618844234b83830202b408347e38eca1f8a5c0c6910baa195a4ebc31f13ad2dfe07a87fb024e274c57f4b7d87ae0e0c5bd841706322ad407c8b7896f70c741c6841696f30dbc1b986b30dbe0e94150826096ab0a845aa84a896ef2d5c2544b758a3e148436e846096e7174435f4b7182861c2411a4b6f865e0cc43ae4b6d8e121f6c1d34b6b827a0fac1d14b6987da2d9e38283a4808f011c0504b518e0a26223fcc31906421fe24fac5c30d611ff62e286b08ff713a4079814501651fe61ed8081027a0e8a3f9c5490e120eaa3f2c6bb0a091f8609881270a5a041a306c32b06b9182630486b50c191f6e0a3800a8fa32b943ae87970f9e198410447bb8daa2d423b1c7bb0ec51ebe3dd87ae8f171eec3c5476b8f761daa250c7e1094101e63f0807880071f84001475f8fe61d7a3cdc7f30f351dc63f987708f431fe43d047878ff21e1a3e2c7f90f8917363fe85cc8f031ff44fa47598ffa1d623bdc7fd0f011dbe3fe876e8ee7))) (q (q (ReplayFast.packedGroup 6 0xebc04d82f1109a21fc46c8329133202647078b69120a1b0c2b884a90c6e195c34287250d521a9437883410bc6179406980bf09662482707c87f112a0e3c36489a30196383c4094e1393be0a8417f8e0911ed383e09380db0c192f8e5f18bd2964315bc48189df05420bfc7048b2115da21344e08e1b1c26175c70b81e503ce0b4c32c89991c321c6c7074e1990fe26641d789051c3e2da445d8e191129387e5b38e0e9c3b02946954e1b8542384c18187f9075e384270bcb2115da0bfc42689c113be0a84704823703b20b3c181887f1c2e23da70cc6c904c9385e31081fd04dd385626182d485ff277c03682ff16a92bb61298aec95df275c5774b219642384e4ef856d16a938160f385e29c0712347014b2185fe38140c18e1316422bba709c9c105fe277c1508e091c261236426848d10fd384e17f89df054238241d78e030cb20b4c18187f91c230ffc45d4e039c0628be47b8a2f11f9383e38686a50dce178c47d4e0d90fe382e56388949c1308544a482d494eb085433c8a749c0f1b9c4ec4e058542277c6ef8a0085ff0a844ef806d00ce12a41ed89e90bb2377c383818314160fe46bc82ff059a195a6ffc2f11bfd380e42688f71c03185c47e4dff8ff20fe26fec8f70c46232a6fdc4c30e3137e601d8ad097170f1c5c54b01894a2c026fbc40508020d0c19e831117a637d60668b6e93bf050c38489de9be7032c27c4df1819231c26f7c0b917552d9e1ee8b6687b30f641d14ded8552377a6f5c06905ad37a639382eb0e45379e0d280370229379603c87f49bc71c1c1ec82a7074937860f38c829bbf1c1c1d54ddd853e0b3a6edc7091bb3050c1d34b158842106c178809916292c762768b1c9baf1de43c480f09bab23ec1de88909ba7198438a4dd183f607ac3ae4dcf87060dca3a1c7430359367e1098cfe9a6f28545304aed8bae08345764cb986561b4c120835e99531b3c65c403980722b42519c6e114651a0e2ec8ca88cfb19f4252868299c31b346cf490f8daa243a658c6d519c132963698d3696ff1b546524a4b870a2dfa026c22300990abe00382ae897f292c25f4a338a6628ca531c62714c52ec61968cb096db0ce45d84a978e122db230ac615152d0fce36d83f295271b84549443b8b9e10ea555c4ed1555369e5d4886695371b8454d49758dc2369a3a6c74d12e92e063808b80971317545c44dcd87fe10141d981a90ec1372e0ef82608b47150c2d14dc9831a04aa6e3c21f0691371604b80589b870a941d54dc18022035a6dfc43f0a0936f633987189b770cfc19e80cd18d936e606680bb03d60c444954db78d4e1c3a6c7c42d040e1792163c065000a008c16383a7014205740a4454b8316152c2d04b6d828e002400284a716da363c1d54d978d6a17aa026c62d088601346cb85f09b6b095c36f8cd09b6719dc16b4db187ae0dc26d7c6e10209121629384850a41292e3168a4a9b5b10fc51dc62d1475360622485ef0ba22492668c62919a10a36337871880af360402b828c9b5709541f483708b7316e420c4da98bae094c3034bb98c2a2ee26d3c4ed0202149a6d2c4cd035216ba6d1c4cd0b592ade30a85c1156d3686266847a9b3f161c4ec86a70a19061e1ba818706e1367651185269b3713c435f444f8ada156c25443278a0a12f422742898512360419343f384aa0fcc1b8464f8c9e1afa63dcc7b0a21013602684430925041605681049b331b2c1df868b0e49365e25d84d69b2b2bd43a24d938dfe0e9a6c8c6850c11363e17b82aa9b1b0f5c20c4d8b8b161c9a0e7c1a907fa0e640e782db125536260d38a82820b06040824ce599ca002a6c3c25b06e9361600382609b0700942284b298c462ca26c0c28901320a326bfc0d10186203a590c2f116412636111898c9afb115436685870bf21a943914d7b8d860ef4393417982f21dfa6bcc2f705f607926bbc67713f935d61c483469ae707d441d4d7181a22a926b7c6e90cb61c3a6b6c663040634226b5c32b127135a62c185aa98f3170c63c4377871a0c8c18d8b13010203e41bb4d6781ea25c26b2c0fd0dc214b44af4d6383e6081c05d87d09ac3030c57b4d5f8406198c19e8d5d8d521c3a520c6df1481356e2598d5995ca1ef421949bb870a26ea6abc1750b5935561c280f9025d354e098817b0259354625984329a9f0b7c2d785ab012605d43b04d4d8f421d826a5c0bb0eb93526024800a9a8f095c36f838506e1351635689369a8702ec19f4d41867a1ab42f24d3f83e61d7269ec1b1037e02025acc161098a01c2531c5cf14c60bf45ac4b2783762c9a655c45d195534ee04680890b5934e663d850c9a6f298412086ad0bf534d60f78d0a9a630ee41dd8d309a671ba432f870e9a631dcc3d887110e2a1ba437589690cce0c4a697c1a7080934b622a85129a5708f411c892a9a53196c0f689208227044c693c0b901921d6263acc750229349605a875c9a47329c1af4d21877a1b3c4cf4265865609941ff4d1f837604aa68ec6b70a09346e375871084cb0d6c132833c9a33188c0fe84291427284c3884d17831a105a68ac3ff080a33241dc81a912d1344e1888d1183521012687c18d024d16062c4858112d134361a1833d018e2dba685c7750ec21d645b780b7067d3426595833c9a0f296c2f04b2988522ca2682c3bf078225a2157c21b00d20b5c167864d055d) (ReplayFast.packedGroup 6 0x2fa427b4ecb84b63abe341891494133a6c5044ead808a018c74ec02d0ae2112a74dc6df04ba0fa41bc4e69824639760dc89969cb313b408080b3144625d26e7c4ed020239640594ce58df6339a636c5d71d59008e011802b0925289e37f8a270e312d7656c851f030a05fc0b046a18d8a1a8447e4a1f870a0dd2360c13f01651a8636486a1112900fe23b8a1f007d1a8674e86c11cd203f474d86a092cf03f42968ce48d431a8442647b9817e0ffc20081cf0679029e05381ce8d431b2444a8e9d0d421ee436083e31cd203f46e7472f956a219a350c9670e5e39a4350853110251a8645d8b5d1cd21cbc36486a11d3a31b429685331cb931b635087b90df239a439786a31d3a14b419f833d03fa2cec47588d501a202fc63688311ba23abc76488a48d43173c2ee870b1cd21cbc35086a31d3a14b419e893b03ce393c2f7842309ee236274bc77d08e53976448888b1d2e2222397c72f04c63972764c3ed16ae0e9c0a189128e5f1cbc7648b5d96ba240a764c70b0b9e177435086a3067a24ec0f38e4f0bde3b1e21184f69d7f011439ac1b902511cbe73488d91d3a1b2436087b9112a13942e780fd0a421afc380872f0e6a3afa762c38504ae0dba761c4490a090dde12b83769d83019c0a64ebf8a0a151c5224ebd8e0a32fa75dc4bd0ae53ae622482290bdd3a5e0fe8e969d6f03f44e54eb58092310a4dec21d13792bfe095813101f62bfa759c1b901013ac61528b809d5f1a743518bfd02c61dd41888dcc9d5b096c3054eab87ea2c6a4e2c25113893aa6111806300593a9e5b98a4498db1a8c19f833d003602fc6364ea5808a04c2751c0511d3d073e0cb81ce9d4301440404e9f837204c274ec96710253a6e1c2825706e93a66024812c95ab0ffc56a826c9d2f1a7c74b4d91846e114c6c84e978c462f0a74ac6ff14153a4e05f8dd09457183c515860693cb27944724e898d221754307496792ce3a2446c4e918cde17ba747c6c50d8e238a746c70116e53a265ae8e889d17173c35f4e898d460cfc0618e879ce2240a742c8f70c3e232a21cc43909513a0e27686be9d032f2c4184e7f829e113a73ec4cf0b5139ee0618a85119539e647e85cf0c4e39de501855912d91106220800a8e8f1d1c4814e758efa11da739c0c31ce315bc4184e6f8c4a232a736c52b09ca36fa735cce7095139a636388e49ccf05c408a4d0b85be342a732c237075e0dba731c42308f539860fa830b04e9397e1d789e496232c4459d88369cbb0cec351848d067934d61008d349cb7353c200414d82c215240a64e599446148272bc4e50a092cce59984a89cab15bc49282a51035297e4c68a5e897f07cc3e840578c52173c4c684bf00ad394e209840f06e52ca647b8b2911953946221800a96532ca446c4e4f9822240a726c897111615bc40f444f91b6113c4194e1589da3852725c3b7080139261d883fe95031b845404e478ec61f225bdc1bb16f5391605b80c70ec5390e23485f89c8311542864e3f839a24aa71ec0e90eb138ee695835e8043058401080589b5f0dc46d7836e9c730e0c71bc1bb082d38d62c38a209beb37d41a14d4d9a9a093a603cd27180d38ce6e887ce9c63161c4ae45c58b8a075a717c1df04bd38b606d85129c570dfc1a44e2983ea0d0a713c37f068d2a263708a889c4b0ec46114e2380821da43b04e2197a634461878d109c3f00d413a4b9d973a183a70ac13f197e0d940594e11861634ba706c1a90ec9382616583aa9c0710a45844dff84820d626f5c21b1bd5377e10c8a9e99b31d646168cd88a1314242fe4d8f9b1e035a6a5c52d128d334e21485e6993f07f41384b8b9a961f3a5b5c0a506bd2d561878d3095df0c3c4b44aed861607d415f4a5b866e03741af49df86662e2a2dcc55d09510ca666983db0b710bfe1b08aed05420bfc1948b5510fd1fe60b8811086c3026c1b083af140a1b94388436185fe0a841b08b6b15de0ca44ef8e090ff2296c5aac2131c29296e701865905a60c0c708469b8686034c5b7436186520a8417f8361041a38521b0c84d06c20a8417f82cf03ce084c706436186520a8417f8e150606277c15082ff1c12079c64f432993be0a8417f8e0909522d542ec870706520b54169865703ce0c0c178836114b61a6c5b48c9f91fa225452c88f694b70ca415089df0952377c09e8e1b1bfd0d8615089df0952377c09e82ff15de2132194ce1f13be12a432c82ff0542377c09e8aef0bb23824426832913320d8410982cf03ca28be181823704dd0d864ef82a105fe38244cc887f15da28ba194c9df16aa0a8417f81e7095217646ef813d15de0794704848d06520d8c1a6432985420bfc4ef84a90bb2377c09e8aef07f6079c194808303ca08dc1678e09091a026c32c8b210606213446c88f707f60d341c981091332296a1acc3610d460d6252dca5b04e6307c2f08c95085e01043b58c9e86530b3c0f282ef06512bb657689df05420bfc704833b091a386c7054e1f8ff222ea70dc2a116d22c6404d4e198e0e191c35f860f08ba13c23fcc2a105fe2c8404d87f9059e084c1fd88d900a621fa70bc8430c4223526ffc2a105fe0b4c4ef84a916aa2e046ff4e1389b603942884e0f8d5a1a7c1ad41cb817e1d6204dc9df01362ea4481409b9c26240c15082ff05a61fe416a820d042607740f38b2113be38240e586ff074a)) (q (ReplayFast.packedGroup 6 0x3c2668d8d33155e1f4c0c7819d0ec93c1e2c38c329c6b239c71a88da8043389c0104f05908a2f3c41e4ecd880206846dc4e9787fe100418581a11035363e06d8c32950f3b3474b89b311c22f3c4524021917623bc010887f120a1b7c12b83851b1e068454384009d8b161c61987a781b60dd21cec6b107360e742e183b30f4e0a626c7cf011d8a14f42798d8e9e07095c36f8a8713b1363e36f82571e02117c668838502120dd41b8811d075e3a141ff8303050e079c19e83430d521ab4197833113b2230c6c788e09e030e1412b86df00aa18ac1478303150e0ffa762c38504ae03f454d8ec500d60ebc200818d1dff35240934dbb9a863a4c6dd8de90ec1368e0cf8da29b77350c35486a7067e36ec28787851a013bf635784e3067e0cf40fd81eb01ad008645d802111dd3bee77b840508023be61888bd29def063c0ce87609d2737445764d438662350a5d1c6ef174500862f9802108ca14cc29c8e93110620e443b88750b0e3bcc2d58197035231cc5de4e93804214e429984650be60d3c0848e931dee20d456b88dc9def26e44688e31104d26e67778ad7137220a2749c0210a7214cc23285f3069e04247498ef710a2241c46e871115ee2c2450787150dd21bac719c0bf096638cc19e4ef79dde33cc57c89b911cd3a4e01089050a722364777853308ca17cc1a781091d2621144dcc5871de630cc22c89b901553bbe1e08cc68157340407680ab067d3a4e29984650be631cc7778e93080a10047258311078222845de8ef29d27065c0d48bbd1de622843b08a311d2624d2777cc730a6611942f98ef5080a100418883c1177a3bbc779869a9deb31cc232819703522ef44728ef38b0e33ba34dc85f0ec207d434d893a9de306a40cb8c7307fe0c2c42f8bbd19c13bbe29c85331db532d62c389d919c22c942d486ef0de211642568cb4915b0cc40764021869e00844568ed110a2233c41a8907034216ac553840102ea369418489ad14993b4657c89029beb2b5c6dccaf910652bb66fa833c915b008457688ad110621bc768881c915b3b5c4568851107a3b4440c48ad9dde20d44568c2314622ff449a8aa7076a36e2777cc930a5a3b6676c8a278342289a76cc829179e208276bcad7106a2064566882095db008436f834f15da21fa76ac30b154d38565458ab3017a033c0f6875c97c71d845e9830908052bb648286ff15da339c5f14df7861609ba673c5590ad613fc76c4be38dfe210c41381a11bee2abc0fe885d1dda2352576c5f315ae209440c8625141220b4776881b061607d449d8aaf18e60ffc137832f03522f8a010c02115da339c76a8e1511053b564828c930a5a3b3e57c8ecd91ce2f3c4554c939926210a765c8831cd72be44404ce795da00846734e1f90a2361e57c884e99cf1b7c6c388dd120e15b42ad84ff0e2212a43728ce69b0f1b7c679856d0ab613fc55d8e6a99e72be446d486b90d633cc428486b90d6324c2968e97147a0c2c0fa889d1b0e189470f4e9790be2f3c42b4e1590de21d42968d19979e21da679c843107a14b45e788449927227c19686f3076e392c518893507360ffc0fd80a695db008461e44b58dfe053c639830b03ea10141ff8343032e06a41d783a505262bb415e84b5002e33ca61ec56f11b1307646789071a322c2438a8c930e212b3619686f3076e392c518893507fe07ec766486b90d628f445642b3856620e460e886e85672b3441e8837065a1bcc1db8a3107320acc1ff4acd987a31cc6c38e4b14620f2c56689349b0f3b5442b402180422412649c6e90dd615f4212866a839f073c61ec1fb01a60d0a513ce4b115128260fe8ab280d71b7c6c340218042048c0928a2700d62be4440884f115631cc1e58e4b14622f0449a406b89e614f407e806b05fe33e41d78af907fe30f4427406b8dbe13cc76b853d01fa3a6c57c88810016324c0408a09027a2aec035816099270034041806302c215242b984bd097200b405081e70606324c19e4a2789e6289c50685d70a7a1b7c5f486bf0a2e18d46364a2789e614f407e86df144e13b467280b30282244a513ca2709e614f436f825d1d2e283470a4c95992a21ca74bc00d0015097641c883d065a097270ac5070be631cc5f48dfd039e21ec439886f08521bcc1db83cb0e4e0ffc200808f0b4e3a5a0e7cdfd039e1ab4196889d114a07f45e141cf867e0cf476780bf0de60edc72581cf07fd2fa62e786bf09d625b47744a278e160084279853d01fa1b7c37f8e1517d2175c12d809b1d961afc117851712661d445134be997d2002a559c42915662a2a776c75112f92fa637f855d0ae212a42ea8be91dd608bc15287510ce6289c32b4eeb8cde3ba63a887189dcf10ac27b4acd835207ac5664ee5808a002a010c4f30a7a03f40104ecf90de24dc4524c958ea21c642ae8659192a1ee64b688f684bb20e441e800b0de60edc00687b9067d008636f8e5d06ea0dcc093825d04b63b3c1fb807b03060082767c3eb0102011404a8ecf00153b8e37f87189dc3211471888189dbf020c0404edd817e034c0e74e5d8236397276dc6ff0dbe282c03381b902c215742b8813f09e23b6667284a89daf03d409f80b31cd22b6a76ac1f5061631cc1ff8405078206a43b08ed396de0cf2768c3b718453b3e09f816093f303d44fc4ecd817e073a5f4c6df0d7e282426c804500c6) (ReplayFast.packedGroup 6 0x53c0848af903551e5669d82748357239c46685871e39057e0af890711d21c4457b86a90dd21bac5928e330e29057e279834f02122be447f88e71dd238d2076c0230a5a03b467988dc81db14cc0118c1d00462be40108533161a03b40af88ab0de60edc19689351c9628c476e83fe82bf14cc4668a0911f223fc230852d01fa1b841b08e691cb2002c034822902c22c040af814309520de459c8f0f1559057e1d781ab0afe149c2758adb1672057c48e830307fd06ae6d285ab0b521c9c394819709921a2c67540ed81fa1b8457c886906162e640fa8c28804700841a78109004621c445f883f116a22e430d81ab10461e5445985871ae222c429c88af08aa35f46d185130a1a1a2c35384e313b205c43bc878901d91e56411852d15ae22c20d5c023107e008445c861b02123bac45981ab0ade22c20d5c8b5117e161c0a7834f18662a942d585a9190e340404887870f2a06aa775c83f10e214b429988b1115e282445b8a0d02993b7e37e89129daf06bc0b040639dd612a2011c02100c603f407a811b1dae21e447988471e46211c476861b08c604240a78f111e42228c43086ff14160d84033800b02c215bc2ae8571095214f43398b6516ae08a448e8631013e008a76bc06301fa036c0108f271dae220c428890111d220d456b8d43154e237418883090a72233c74984550ec216242894ed79e4e018c07e8ee100c603f406d80211e520d3c010806301fa3c9c76b80f901b60424789886b0dfe27cc04080831dbd3c4e27985391e263c6276fceaf0b0e30cc4138eef1b753b5e0848ed709e614e45868ede9e4f3c9c4824f2990fa21dc2c385131866115443a853910e53c9e03180fd01b615bc47285871e4b30cc46c406380c623ba791c82b1df7350c7498c731df53c861858b9903ea2abc63983c104ea02243a14f118de60cb47258bfd02c61d0c1db808f07fd3c3648a8f1080c7018c482406583be3c42031c06300ca3b84032806300420d3c0848f0d09e614e478c85871e263c7e4ae881c9e27161c67083c102123c7c7898aa69e3f161c084882f104a3c7622a8efd0a1933862c38ce11e3716ac0d0882f08aa209278cc87710523be60d08d43154e10047498ef89dbf3a5c1e08f151dbe3c6418581f512762a9c6e0c34304ea0cbc1988dc09e33161c40d885b1e2f368c6dd4f1590523b5442f4f0d869e14f42328eaf0b0e3c3443a8827034210147778f13862236ea786c34f1d5e3c344dc887c9e1b161c619834f1dd30fdc5e0c4db0b0e1ca43458bc10b553b5e76b88271daa217276bceaf0b0e30cc76b8edf90a63b5440e4ed795ae20bc59d881a9d5f21dc4148ad711a101962b7806300ca3c140108837179e22a25e0c19703523aba41bc87711a2238c45086f314620f2c72589351b322f02032c06300420d3c084806506c224541d78ed7109620e44218845106e161c26d8b3b0a1d3b5e76b84b4922b1bfc1d282a912293b5e0ee858709b630cc2d58197035231cc757c77909f21e2468044b5896a21d2032c06510992cee77780ab0f121e1c7108b3a9d5b0c3c2024b3b9dde1ca4200868b03521de2032c6ff140e018c29e8065059a3a8459d88e498731a2c4b44b3b8b0e112e0938367831a16aa166c3e906de0bd41d241dd9732217a032c02100c6048c0ee86ff00ca0e9c0a182cc80cb1bfc50389f3165a0d9c032844a965b04fc596808080cb0e84032444b8dfe0eac0a184f10d7e0acc33986770bb50ace37f8ee883bb018c37f8a07069e042415981dd089621d41fb88768897112c25ac4b510b9112e37f83a5074e050c48982a7077e0f041fb8edf0d350fde1e08587154a30cc2d58d0103521e1c5e942b3875e07765cc886680c7018c010853308c214b4370837506e60bec13081dd10d60acc41c884315ae2062159c6ff0012112a0eec84d0dc2018c1ba802106e60bec13081e10a662c3423081dd05660fdc0c585270d760bc20eec6e11cba0dd411b8361024e00bc1388273061624a459d885280cb30e40b040638246008429984610a5a019441c884315ae20640ee852d00ca210c299883915ae206401084611cb20494091800b04ba28343708a071e220fa4786806280cb008429984611cb214b40328ead10d61bfc225c6e103be0ebc1f58e970542112c1d54ead80ca048c010853308c2077675681dd05652c5e1db88a883bb1b8450681dd06f20784178c6bf09d60b365d48ee883bb396437083af06c6111c50681dd059a0fdc0c58527122a1af44f542cd85ee0bc46bc82d10c9224520eec1dd03b60b3448a88a90cae1bcc58b4ead8dc20d8437f822f03bf0de40ef83a4845f0d8c757822f12531bfc0a6ceeb12290196010853308c239640928b0d0a5a0534005806510d721ac61183b710de3b5c44f486b903a3b5c41340658dc20192225ca2312520522032c6ff1e220ebc1f583e91d2e0204032886b005a3bb425e844a90d73a5c1148c23075320744138825141220b20a6c0210a66118472c8125024614b41d481230dc2053461c82b38a6614b4159886b10e90536223814d06f201fc1304447829a060c0b043a988c2396437086ff140e3c441f48f130016018e23080811d5a018c0b0802d1446050c223852709521af433783a89e273c340054f1186f20e94787c2f504c13c3637f802702c2050c2b884a91dd608bc785c6731dd1)))) (q (q (q (ReplayFast.packedGroup 6 0x192244c61b088e11fe18581f5155e11fc13a4487861607d45578ad508ff06345a6444795f221a2076c6e100b2079407643638dfe281c1bf80210ade12d4151c36113e602040dc812904c32cb47724121824222ea12ec3110ec1096613086bb0e1201fc2d0852083cb0fac1f480811d421cd2090c121069e04240f0c5871dd230ca090c12111c9056e0c681b9155e392c42f8e9511410486090837f10fd048658f802108fe2b6412e80210be601640ad804b04b2048461486e11b9e03f40f281e084bb056c12c8c2907d607862f986e101fa00bc57c825d00fe008402c8379046e09840f082a3090217b424480a705e3170430985fc814f029c45242a38dc22a4c54a84d9090e122458882f1109e07f447c41e58dc20d8c0c585210d7a136400581e5090e17c41518ba100da111a2f8cb1119e1097603f83eb06f208dc130809b122a21a4427830b03ea09b212cc0210be601640ad804b18521b846e780fd06fe3a8467e800b04b20de46bc85d30919056e61480210be601643708dcf01fa0dfc2798129031a06bc0dc808102b6002c12c83791af21af42e985210afe168425184510932131c2d6415b8dc202040c68dcf15f2392c6e58379046e0bbc17a815b107a22ac30d8aaf0bfa215c2e08069181e0b5a0adc18d02b636140068007162217c4424861304b917c630d8aaf0fce218a0adc4430be2126401684bb02b62aec4e34dcb831a34026c2c069059d30a601085f300b21b846e780fd03ce30a40258cfd001607641bc83eb03ce33c267ec04b01fa1b84750800b04b20de41f48cf1946222a2614c5f300b21b846e780fd025206340d781b90102392c3708c29001609641bc83e9115130a601584991803131c2d74ad98be603f43708453152633f454a8ad90a3e136403f81af1446152c0948379005e08dc1308dcb03b20eb42438cf1091328c4614883d0c2e2292243cec70bd911fe01085f300b21b846e780fd08fe00bc0258489090e2a4c67e8a9515b2147c275800b00fe288c2a58379046e372c0ec83ad0c222be46008c2919e3029c678883c814f029c49a4c29946209c441e4c018bde25b4481447f804217cc02c86e11b9e03f4094818d035e06e4040847f001609643f4cd0106f111fe0c6847e84bb17cc57c87e708022abc1d7825d01da213a3f3c5c115f22d8c2fc897b0d0e10bc33687e90fce2dbc3ab86f1180111fe3708ad908fe30a40168069149530a62f986310452292e618884c80b303f4370846115262b6428f807f00f606bc2a5812906f2361402c4a1b89c60294288402180422412106c20d13ae0a1a010c02111dd1d0e20083ff011e0c1c3a1404d88863aa4026479f9d96286a124c7590f3e09224c9cbcf113d008671380208897143435386ab0e4e39942fe4021804222ea011c0491d96286c09340218896008470f89930046036c07e899d933a27c656d84670a1e144c35384550e222332011ce1f0896008c0108461185214f44e4c99b133b161c233499b9d9e2724788834f02123c7c5258eef01561e1c1c2899d075e266c0058049024e06342d6840501262f4a4e4c3851d96274c4fc89f1070a3b2c4cd89c9035e3bfa614cc291e0d387e2258023070a008470f80db01fa03d407c811d132614f477586ff0ade3c442c388e310ee230c41486190342350c553830308021c841198bd301060c3c04089f310bd08ce57681e7050e08dc12885fb001617241194f119e1e3c6c2894f0f92ba20a2775ceeb165e161c78688769dd72f9c7758727076e227469688a09dd71a9c379850f1141387e22589930896008c0108e1f1dd6161c1c28f0711c6230c4148619034210041d783bf0e420dbc11b85fb0b8e2efc2d74f0d865a0cfc19e80a780360cb41db86f30736392c05383fe9c3f3bac7194a4b86ce292a4cec3851c3e0e144e98049009e02041f5899c9e0f14b441381a108020ebc5404eeb804211840118c290ade14f276ec45508ed3b2e0278eca88cf2be4473444b88ce112c29989ab81b626aa734c3a7074a050c15389129cbb3c1c47149ab9cd230cc472444b88962c7c43f444b8046119c02a8533070a39741d783b713562cbc22549ab870a26ac4e48ecb8372049a68ccd1910dd3976011838508ce0154093802308ce14cc1c281b9035e39744e980809cbb3974734c58711c927264e4836e9cbb1c9c72dc6f3115139662c38e3392ba20c270fcd0f0801119e011838509e614f407e86e106ea094411b802108c2396470f800b0092049c0c68997010630e4233887315ae209261cc87d15ae20ba233c6190b5616bc2bf85830b16132429384d909ee119c2fe85ff0b8e30e270fc4f30a7a11846144d01875e10025f3c8a70de62f9a614c0fd0dc20e141ba8e5d1cb2094477f4c1d88aa3bca556c687177d008e7138022920313242d448e9874a0dc445fc2f51b9503b637f8f0c8047008c07688bf119f2be445e48518b522fb411fc091102d03b607688ee82bf0ffc20083110e8503b6011834f01da3b2c0af8851106a06845538d431d26396a0afcd871bea33cc29c852d02123c647778af90b0e20cc78b88cc81db008c76580231c3e008c0a78021069e0424076815f155a240447488dd0c363bf429c88cf08aa14342888df90b1202ac3c48779061208fc1ff82eb0bfd2ab601180ed0042057c6798539155a2b6e57c88fe955b) (ReplayFast.packedGroup 6 0x112e1c2844b0902161c5e78be7113a2d7c243444b870a36ac37f8a070102013c74f409d808a0084225869b1042118c04e882d1c62238204ec055070a18b44e28497092a110c00580f5025e02744cb4821870a00841b2475181fa25c234dc045070a00842308361046708cc1c285871e22036c1b983af19c108ce1c288771186238c4148619154e06846a1830308023c3c1d7872116360dcc041804f01ea08cc5e94603875e308a225c045070a0084225804d10f63c344528dab0dfe281c75180808be30e141b2404d870a01542a5862d138a002c1b284630099152e07a812c889701141c2802108c20d8422588e111ea231c25ac58709131864243c4550751112e225847f8ea211fa225c021008a0e14230836102121d441a7844b1a3212042c38be70902161c5e7885716763baa240cf0d114111fe506897c88971bfc38c855d12d9111e2e88656875338b4225436181fa33d2151c2ff001501164778045117508be37f8eec812f153c27840599872235a022ce27012e361c04b8045108a161c02c856f12ba206202cc097008a211478286ff0b0e0164425802110863b8451080db140e3a6c0e783611081073e2c380ed89b622645924045812e20e402c884b1e1a20f46c388390042011440c81a115ae100442183af01d902ae11582171361025e7138097144e025c15181cf1d9e025c0e78d19021215bc117834f1dde31cc6898acd165e22843bc8a210f1202aa0e7c09700421b8407e81cf075208bc27285210afe0fac4378c6911010fae57c8f0d11550ea657c88ab159a22020e7c56f039d0a8e40e8f0d1041073e04b81cf045f324c43a41cf812e21ac07e80590042073c43e886f0de60edc393857f168a283464a41cf812e21ac37080211b9e03f402c848705460ea4506822f17d2073a1d4cacd10ad0a8e56688a6845f26d422e8b4516ba152c0348cf90015025e71380971df621fa076c6df01fa0de44af84e50c06256a022c04506c9025e02c80210212025c2c3822f105e207436f83a91b72206c40e882f0a0e0d3c37f82a3104e03b423289b88547206c36f84f30546139c274844702920fac5ab8488888f1bfc72a83aa854713cc34d422f812e016401082a31cd6042456d86df0b0e111c11780db186617c2117c2b1045e27e4240422f9dde31cc67982b10b0e0d3c0848af9144208bc055813f0f1202cc3bc86bb0106282a223c587088e0ea6243893b01b6337a151c34f021215bc15184b50752214c18583f707fd0a8e02c85070ade11fc151491581b63c9223fc5071db50ea62b78587069e042425a8a211dde31cc05587891a261de2151c6ff140e008443e88d71cba036c1d482a310c90ea60108aaf08fe3bd4586409780b2008404b882f103a20a436f80fd090e206c6dc86df0dfe24541d480ec922b13cc272869b99ca12221d4c0fd14662d140bfca230a960e9a076c8250c4a3bb41d440978042025c43b8365008a39aa04bc05900421a6c38586ff02fe281c1b2856f11a2025c07a80ed0e6b282c48a8e9e8d37119c01086e101fa373c56d848709032be411743639a8a1792117ce9b10d2386c00580691d7e020409e8ed682ff011447240ed90be077455783c1077e06a434d40458dfe281c38586e101fa373c0768e9b010206e40948045001633e404d822e80b30164477415b9a863a4a02cc05911750486186879480b301640ad85f3004204840bf8ece824301640ad84f3024217cc010817f068e120468c42598b82185c64b40598242056c12c8d87068e01647358ef91b710166735802106ca119c2c3814f09e6042402c80db0be10966010812106ca056c12c856f1dc10966090834700420d940ad84f30ade3c642c38f1f068e0d9478c8e310c360d1c1b28f190b0e1bfc1a781090e6a3bf412c850f13e6036c1b18b78906f264c468415b804204840ad834f02120d9467981e108cd056e090802102b620dc1a3802110de2f3c1b28876906f0d1c43a83650dfe21dc2c38a2112ba036c40e8261825606bc04b415b8242056c649833b0be600841a7810906ca3c140f0883682b70484010836502b6053c19d8e311d5d056e01081210dfe0cec385815b1086209c25a8a0713e6026c04081b904c204c20adc0210242056a04bc12d02560b3404b808082b70d9437f815b1032211450385871de630cc22a80db108204b41668ea082b70d9437f833b0e160d3c084861b03c23abc0ad812b026203d401789151cc2217a48aca0b01363b921b2c6e101fa04b40958097132d06ae49a889a824322ec0d5812106fe17cc010836510ea21bc5e7887702ff03f40bf4365835604841b2802119263b3c07e85f302fd1f9e0fe8a3086cb06ac090836501fa1206649856f1db10d960d581210be60084649856f1db205fe370895f09ca118429085050a8612042d0817f025106ae1bf887f035621320f2c0930b5906ae09081090356036c07e836503ca3be441485870be33bf428741e58be2053c30d81090e6a07942234735861607d46e0893a8be31bfc1d383a502860dfc2b784b50ae22bc20d5c1ab1df220c2244c925104d0d8e2c385f3075e0fac67083619d4216ac0c6812884b33c5440d8e970b0e06841e08dbb062210120d5c1210be60d8c02cc5f30042122402c81ab03cb2d5c57c8e7e83572be40a7810903ca06aa02cc3610dc201640f2837904b2)) (q (ReplayFast.packedGroup 6 0x1e1c00580a3129d05062f9811f021214cc6fe8c7308020ffc77781a90efa0504460877512e2169c23c803504ce329c1ad414198e617cc20081a91dde0ffc1858af912e217cc3be8dfd0696079c424822504260504005876101460d9c3c38c2111390506461814111f125c66bd8ba30e51253e077835d0d5a329c48ac4310bc92426310840304de09d40cb81a9047a1d843b48041002231c2461c42908e611dc2d3840304d22aca435c06902c200b42a48eba8283079c36e8da51566002c2768367016633944528133028212a419986f314de0e7c25587250c8a2eda425c759194e137c1ae80a509f121266fe88631566216a360c8630852216a28bca150b560d6c1ae8197035238721b5c5f3153a0d2c115821706d614f442f846506163bc4202436b823e0ffc1858af910d21b742e7836b0a2e1afc6728ede86d71b741b543f7911a222c29988890d822244312873487d300841f485070a7a11941fb88b911ae224c1de8cb4905f08f43e643f787d2161c010838f023e0fdc443883f1162090430d84db1a6e277c51083af11360d4c4108683116e170438fc6b10e3e17ea410c13f197e1aec05943f780420fa43d38021021220841de83f711151e9e2c3883b10860ef43d3482182121d423d3cd7b0d520d6c77985f70e510bde1d584c505ee01c403d83f88ea3161c4ec8a150d4e29842878bc111150fa6010838f07d2212c45c88e311ae224c29983bd11922c3434d88f50e6b0d2c0f38ab28d370ffc1858a9d10c90fa601083e9089622bc29988b2889704242258533111a2114243c61b077a12d2225c88910820ef458684b487d300841c7811f08ca14f4230869b00420e3c08483e9090e210c22588488a972be444b4487890e152a1f4c021071e042439a8af9109e0fa4359814c8e6b18741f487350d660ebc35a8367074a0d2c0ed894e8e6b12d4360c3ff06160d8235ac3bd076e221234dc887107e22c412089df11360d9c341844b116d1a0e4a8834a8be310a44bd4487877a121a2a5c61d090e12d61208a611bfe329419b8a150d16162c07787850f12329c24ac7790622307a243c88b1122112e2148b9b12f50fa61a5822b042e0dae1b5800a86db09046fb436b89da3674059436789da1b021b0ca9d10a90bc6193802b0a09098600d81cd01ad0836101834280430084482405997fa31ba026c229188501161c2804d0a960112026c05500920d24107822112ae0c9a022c3491b8e2422010ce2711de22ec02c804500420134130838508ce073c06d82f0839f095c36f8a1e809b0164022802107d201341b084670b0e073c02a899b01b627c20e7c4670b0e0e141b38130809b01641f480450042013435b844b0a0a156c0e7804900aa0c9c52289c901b603d41b68eeb0016084434141cf8d6e118c1c2854b025a354c09880db06d60db40ae89a91dd6073c671800b041a2a1a225c05907d201141c280210896013c02a8ecf133a036c4e98081035e04aa225c05907d2112c06d8af91c69112e0228385004204b2026c05907d201141c280210896036c07c804d009e01540408dab1dd5013622580f901ea036c1c281310372020412a8dab1dd60134543820d062e25cc143444b870a04ac765899688832be446643e9904201121b0ce6b1bea33ca02cc05911750bc62c3850f0d4e3c0a166c629131a26ea02cc021008a016413082570dbe0e1447285871e061a9c3d3850e84c3095c36f838501fa2a6c4d28e990015027646a887b15ae20b202cc09d1cb2098402c423380aa073e21f862d0929027602c856f013a01140e78055070a00841308587179e25c42c3804500aa245411942618dc223920e7c6e1008a0e1424386b30042073c46b8f0d1cba229c06d8260839f01141c28613039e161c1668bcf0752036c22a889d06c208ca0e7c6e1008a0e1424386b30e160084461848111a20d84214854b0e6a1a6a04ec0590dc2118c02283850042073c02a854b088202741f4887a813b15bc37086b305e20272220c8f507d318b424a89c51ca10bc65e785870d6a01141a7810905e2227c4528c330c5a2cec4de885685e3161c0108045070a01542a586b50466036c1b58c33135223540a1862d12da2bcc4e2800a839f01642b786e1008a0e140e7887d10e612d443b41cf80b21b8417888d711c6073c46442f18dc20114178836109022f3c44f8c1d11390d8602786b3140e02041f48e6885e31b843598045070a008404e858712be0b32119c045070a008411942cd9866144c22a88c084671acc503812f059a3aca04ec14d11c101660108045070a0274119805508960164178846300aa0e141b088e3105e161c0d084010b5a0ebc2638a7706e6124407a844086c3184c2e08e59070a20a40d08401075e0dc411b85fb0e4216aa178ceaf0b0e38c44138c3301b604bc6e5837280b301141c2844b01fa0084119805506ea08dc04e875106c2114c17880588897011411980210be215bc1c280550a96112c43b88750b0e3b14619825104aa036c011800a88970e1402a844b0b0e2f3c4358971913e30cc4afc0db025921ae1c280551b561bfc503808103722454097444b870a015446884811b561bfc5038081037226ac0974233808a0e14010846106c208cc0228385013a0084230836108951a6e471885f040625ea225c3850896121e43e887310ee184c22a85870751) (ReplayFast.packedGroup 6 0x141c24388f50ebe23221b5c0210212141c24383bd06d62f1c34d436b8a0e0ef40848a9d05920dac1de8625108e162c42588c1847a08e445acda5129e1dd41ae8ca70d5e3b9a425c9df10ae0d2c1858c24908f0ef4417426584ca2132415c6dd06b20d7411b86a9142a1c942bf8685173905fe5a2817f13690996132814c9033318c33642c986ce1a0a0a6c0211129018e010814d00c6223c42382c915f223c2164c8b5077a2e6443089250df63c2a092c2e912e1018e0a6852d0a72049401082c9110e20fc41188b3115e161c6d18819078e0f3c1e6889b119e22cc44386ff00c622dc41587650fee161c2ac856b0b5212a4264863719d61a3464c482b84822ada031c5590ad6018a40cc587105d0b26010814d0a5a14e409282c90342254c47242c9903e20644148825077a161c6518820829b053445a88470042223c1de81251056234c77d88791732218457c88f11182119429988df092a23b4425858f118623ac5c288b51df621e455283bd118a033c05e8d2b05912316188819d0805230e31385cf137d212e1de849509b62854286835b08b208e43e1884b019e2a92460c53d021222d4010888f11a6141c4628625045623b436e83bd1732218477d8879153a23ac21488c111460ccc37989df14de058c724831104ce39d2460c4f709b20fa20a6c14d117522260688abf09f2137c6e8482f8e4e34dc50a87290b521bbc378835b099220ba0a6c1250042053442ac819034220ec41bc3bd080120b606889268897065c706414d824a05341de80210212112c28385870a7a119443e895d104d112e092844b11c91fc658387248897112c0a684b5877a308a225c5330896053408484b510362094312882706762a743af882c896b0ef45cc444b829a099643f81e1877a09920a6c0211116207c0d08ad710da25742c58587111a14cc44486251b4a2f8c70a8891155e00841b04125804204240a781250a5a07844478847116a237c1de814d11e22b9c5cc82650b1e218443c83470246047c22588a314de057a225c34b164212d20f0c8bb024a14b4010814d03c208be41d8845109e161c22541e183c208bc3f88587077a1254410c911142a238c1ad47f18a5a239225ac225106d08be296888d112e2f3c4428e07075e0d1c1a5811f1042254444889b310aa2c8467f41e18a9607842c3822f08962202117c1e1077a161c24a89931a4107861de852d04ca21da0a6c56f024b053445a8021111e211c1de812504ca0d1c43c414d909a04940a6822f03c20d1c43841e18042221c1e3889b079a0f3c0a7810903c214cc4598587047f16ac11f85a883c3233c45888af0c4a282449488b6829b0494010822f077a05341a3886c829b00841de888b077e0f04084814d08ca14cc446858703c2230a0a6c6b5077a222c57c88970dfe22243128a09029a2242117c125068e08ba1b3c0f706cd112e3738d7a845f0084084822f110e21c44588b350896119429988b31de611643e287f11181112e4cf823d046e2cd445c860d1162053c29e88af0a0e189450488b7089622f4373870d15ce1c9464386390d0a2efc49985af08a637e440b444b916222bc3128a09116e267c11c860d089611fc42c444b83ea268c05f80d307f31d643c283f8845f008422585f3045e14cc25a888b10ea23442c3899f13272444471c5ab047a06a44b844b58a6612d246bce4708b112d623285f3004232d443b8265111908be010822f1116099443a43f9990e03ba0bec17d07f108be01084b5045d1d7e2148ab3151613dc0f681ff09be1d7c3c180d4896b099443f422f90da222457c8f0d173218945048897110a215411788908897008408484b508ca14cc225887d0ea2235a43ec7511969112e22588e2896b0084084853d0a0e2254586887d096a235a43ecb0d0042225429e8507021212d443e88c90c1a267c11e89738472253e6d28c870eea1d844258787000203ba092c12511dd20de41b800a85932e6c1644525885e2c92164c3bd06b628541de835b1c1e09bc3548b2b0bca0c4418487250c7210bc16442fd8c1618140ec82fc892b090430d8d371bfe383c5a743e992b60d2c2df81e70bc908ae1de824114c234dc6ff8ca5066a0cdc0b9868b01de1e143c484950eb1049608f8021071e0fa42f98125110e20fc458822b0a7a22cc232858714423bcc07584590f8a1fc446083af078e0f341ab889b177a34ec0f2882104e61a0c29241e5811e0792460c58713b2285439486ef06b608f4346422b8042221c08f8533115e1894458822b078e226c1b38683116e253c00582ff1181253e312894e84571894458822b0e6a22da4a7c8b10b4e230646088588457173c36e868309da0d9c05986bf113604cc37283330735049642683e90be6008409285070b0e14f4232822b077a0f041df888b11873bcc5de81a90b5508ae09285070a7a08ac1f44837827e02cc0b086bb1c11169e112834a8a2f0d6c1ae80e91a550bde28b84f8845717cc2328cb511b1050654e8837069608ac10b800b027e208405981610d760bda092c021071e047c092812302820ef435a888d11160d9c29988890c4a1a0c6ea88c110aa0bfc00582250b4d23060fc8ab28b4f21ac1fbc0691d390dae5cc885a82830fa4010838f06d60fdc2f98109028214f446888e108ca18846898401032e3bc4639834b0ec227043ba81e7044a))) (q (q (ReplayFast.packedGroup 6 0xf3444d824b013605f430a800b0cb201a416bc97f05ad120605f8c8a835719dc23f882301a20acc0d5424786820344411847f0f3e22da04ec063013a14f4232814d077a0cac417802102121a6c24089a3001a091a240c3bd08ca0cac0698247890216b465a89110352091a240c05506761c2c7578481013605f4005821b00d200b45b2879b887a16e234dc1cb014f161c34d409d8a66141c0a6882f0e16018c010810915ae072c3cd800d013a3c34412409d83ce348465482b10676098c084884b014602fc26f84fb084610a404e80a701363ad4005400d86761c2c0068207013a029c42ac09b02fa002a425c1cd03ba000c30f879d04111e6e6908ca915ae14cc283832b14620d0406980bf0f3620963858825113a026c0be800b0f8f012410d83f68f37042474281dd877a321c07787850f121e1c3ac87c70486091422d8761144a2b420e5cd2119520ac419582630bba072c0e6833f1992034c05f80ef04121e6c3c441cb9a4232a41de832b04c60d0406980bf190e03bc3c287890396090c3bc81a9080607742d7482f829a0cac084882f116221741de833f1952308c56380a503de080406b482f829a018c0848867105e212c3d3c53d1166161c6b88ef3144203ac42a8587133e1ca43d385f713dd21561e6823e8f4f161c4cf87290f4e17dc45c484b8a6622bc42588b704061e7a425c855079a0f3c195806304c6212c56b833f067a0d7c41180d3017e079c0f780030eba1e943b0855d0ae2092c26684a90c3216bc2e88e910112398a42ac32b0c1a212e2838109067e0cf406980bf03de0fe2417c3bd0ae5206e1de832b08020cfc0cb80d3017e32a456380ef03de28b2314c62911f90a2e1de8d2107fe2b1c11b830305151fce42c8ad710363c3449488568f3f187c5594317871632ca091c11b02461e7c18b8ddc8ae73bbc1ff8307061e1d843ba8abd01a6072c243cb6f03de0cf2036c16100da0b2c3f9857280c7018c477422b877a186c24a822a845f187422a8d3883c3333c393406380c622ea076c3a5105e0eaa031c02100c603b4117854b0212121c23383bd03c120862b6855b0f9b12a4383878e8b5b161c1de8d7b0d521a9c37786f106b6244428687290b5a0ba42fb83618d1a1f343fb84cb0ec903b642580ec83c3161c41040ed80c603b4010870b03c100ae015800a83c322342c384f30b56068472640639da2213401080ed03c2018c1b0881f877a0fa66118e7086c315bc272886d103e141421183611122188442a834b07d2079c36e897b1125215635a8c22903312bc40c436183422abc1b0484b877a212c6118830909715bc0764487877a125424341e18042212c6c381e10a95212e07680210ade215401080ed0ade078477d881e9093136c26f80ee908f02fc5d5482f830605223d3c99f1de63644394417d8dfe04fc65f83ab054a0a7c0be816100da16e23c7c13f1b8612a23a8c55d0ae201a41148b650951067e120861b0bfe25042298ce882a7034444484f90f1e1d8426f819f027216bc043815281db03b445d436b84822d8217bc24113bd0b262c581dd04cb0b741708caf06b50776049814180f21ecc18940ed81da12d40a640ed906205341de80210592050442188450b0e1e9c0768cb4828300841648265029a0ef408481dd11a2161c4ec872902821a9437786f11c2e23541a5875103ce178c2f28c8309661f320a0c8d10b0e0ef450a85ab06ba063406d814083bb0b24132814d004204240ee82f70b0e23841a586210b0e162c1de81e715662424188830906160dac3bc885f0f12270411280ef0ebf028c00542f7877a1c9c35286a70ebe2384310844105ed1d7e076887c83bb0ef434d85870696089c0ee42c98592213239ac1a9061e100a34dc3bd0e4e285439486a70dde1bc41ad82e90b5216ac27b84ad08961f4a220c1ff12290b2616488d886d70d741ac86a90d5a2cac11e87250bca18e42598bb68593141c132814d077a018c084848706d60b2422087350d35110616481090a0e121c1de84410e6b15fc2c1873508ca1d7c47f88f50dce1c34310882e8e6b160c2838487077a37f439a88cd118e1b9c386882f8cc21c9432d87cd0eae31fc03a823d0ece20ae1398c1f00811cd62c5857f077a141c460835b06b21aa419b80db0e4a03bc28f878908a637e41a58de10ef111062838487077a2b9c6bd8a1511fe1b941ae80db02fe20bc46642c98212141c24383bd059211044238adb0afe1d7a220c50702120b2434d84410b160ef431288c1153a212a34dc3bd15ce32ec6bd436b82120534283848704ca0ef4031836b0d36119441588470afe162c39a875f88ba1d7c5a247358a0e121c4538a1101b60ccc283848711ea0ef41a581e70e6a242427680b3062204cc5d24847877a35ec50a87290de60d6c1ae8685114e08dc06d86dd08ba2b3c4da482b88ca0ef40848507090e1bfc1b3834b0e6a11740bf875f81b620aa39ac1e711ea24241858d9f10c91a6e1de810906761a6c36e8735118e1d7c44e8847173228442bf885b01b6270429084ed0b4e002a3afc10906ce0d2c0f389090616367c42d47359bfa0424283875f108e162c1de88c113be1cd445248479cb635ea3afcdfd0a0e04241b3834b03ce1d7c2c581e71bfa0ef44238d9f1091211e1858c4f04de08f445a475f877a2854394835b06ba320c4b9469b9bfa) (ReplayFast.packedGroup 6 0x1ac41f58bb91b320cbc3d143678d4a0d9c1d443eb89b60d3c1d486b1160a163c45641b58a7606d4095813101f23a821e0cdb511f90efe049808b08f10d9e38e85f885af136c72042c9828a0202160c6df1551085e0d18774840b085c4fb408787f61c6c279820510fe2e6c043402980521132043c71b07f6021a159c0c91819021e0438ed0852f00f43128274843f12bc2d74087810e23ba078c37d068d021e16b821f0592069c1e083b7077a37bc6b485ab0b5e161c1b384cb061e02340438117022a03c43c287811a4e0a5c1608659056622a21b3c1a70b561c842c385af1bde0efc1e083bd17a61dd43c387a101e22a4408a80c91a4e0fac185894308da2efc235847109ee0a5c2e5836687d7069c1e083bf0eea37bc2d58587077a2f4c3c380f11522349c08a87650fb21e8439085af076e0ebc1f584b1095e0b0414988a90dfe0e921f5cbb7052e172c267803d08da11ac23884f706cf17e4357824d03ad0d1623a847b0c32116a16bc21f0592069c2d782d70126101216bc1a70b56161c2d78def077e0f041db83bd17a601e43ba87870f5a03c45488115080a349c0a082d704ce1274256829b09ee1abc35581d685af1d943ec8141007a133a164c931043d0b1e3b28bb70fb239f215cc2e70bf5081610288ba808713f42d78117011a304c23684cf00861dac3ec428b88622dba130cd3315dd097669d8114826f137426f8136848b19cc15282d0841f10bc27e41cb8ba217aa04dc6ff0e16026c3a881ca840b08146798205001a083c121c0cb1579083e57c8814840b23bc0068eef1e1a0814107880f104e069c4988d43080a35a41df809c841f2b5c3ff8abc840b00347868eef040a203c44f81a712621bfc20285af075e0ef41df83031a9e024c263888b074e050c107885d1a6a3432102c00d1e1a2af442380cb01a62024121880104ba08140f7875d048909760068abd0196211c069824310023c34404833d16de0914102c20510050916710857284873bbc6898c730ec23744769421f801a204a107c6ff140e27cc040870b01362d5c65f83a50952002c33d82c7127d0816385809b0dfe15c42ae878f0952002c33982a5164507c637885830e4d072e2b8855d0f1e002a0d7c1eb17e106ae68d8d6282ff33246998aef1a2901360248449009901be00d860d014a01ba055c43f0156291a0a6c43f01560d2a053c0a7160900ee01d8d2a801b0034482412583de1d64688877480df0ffc200806f133d048e202815b04b9029e3e1845880df0b740478e3e801b003447740638ba23a42006c00d1175008633982a516ca0b4418f806e801b018c4c5800d014e39aa006c00d0042207c44a40a7829a00342798109077a0cac19f8d211952308c56380a504c102762d78d4f01262bb43bc87730f221db409c815502ae033425882b900c100360068cf3001a018c01088bb0246152c04e80a708cd02762a5812503960ef476683eb195205fc06d804900d2086c75f809d10d504960d581af1cd6049402a834d025a083c10f81dd81ee002a091c1230a9612d445d41238246233a0bec06904360b5a091c54b024605f429981ae839704946598e6a835f39ac092834d1cd608840f38af9119a1e7c47c4125871639aa091cdb9035605f41f5817f009201a410d8123024905f629e846502fa119a092cdb903560fac092817e83570ef457c857310d105fe1b382a2824b086c435400d801a236204ec18d035e100c04083031bb9003645d800d1316018a006c87f029a0ef403180210212348404e8573024a003442f4125877a161c2d6817d12223bcc39481a908aa049204ec507029a018c0108109013a00360e5800d077a34846548847190e03bc1fc878904861de406ac1a90806024c2d7400d81a600344d1409d8a0e053465480db1a420cac04e80630212035402a81ab1036218c78688570dfe05fc432824503ba211c1fc41dd81a633020d5c62d051503566908ca901aa206c43186c110b6187c240879f040e077206ac3bd0ae61fca04ec063013a03544c5887481ab22ec06a814d013a018c0d5853d08ca05f418b8876835703540318317029a0ef406a82b1013a018c13181ab103a06844ae8403059216ba0d5c533013a21cc283814d01aa018c010810908fe21ec3cf81e7040a21bc0d581f0840b0ef437989df07961c940e682e9116907c6385885481ab053404e806301aa14f4232817d131621da0bec3bd0b0e32d47798729142a17dc1ad40d5829a0274299806301aa141c084817d1316214c439887b08521e7c0f8820507f2137c05284fa82fb04244c583bd06b20d74354872505d228542c58335116a21ca06ac3bd00c603540be82478442091a0becc23103903562838109029e05f41de8c87068a03541ad86af066a0cdc27b84f9003a0fe21a2c1a91b4a100c187885a81ab035427c86a710921c943c482e90ef1035605280ef0f0a1e243bd877901aa0ba400e87f082fb0ef4283806306b20d743548335142a1c942c582e902f9091e1c5834482fb042445a898b10e502760a6870b00c60084417809d11620ef4786889f1846209c04d817d0016012410d80690ea200b45b2879b0f8d06ae02483f6813b20bc0a68063021202743d382b106561c2c0318263004204242838533115e091c0f381ab116e10a454781f3040e208c240800307f21e943068a1106be)) (q (ReplayFast.packedGroup 6 0x13cc2da888f0db6077c15545b5874e04242838105074a0ac42da88948be3021c48285f100e6069c0cc8831075e0e941d382b10212185444688df020a16d636d81df15ea2bec2da873c8c2b0ebc30988ee85572c0415546138db2376c1d2859b0e8a194c15f45f180e6068c0c983b90b97346c699829312d1171638287070e1223cc41a82bf8ace12a202fc2c3057e006402f45918db629da2bdc653197911be04383bb0f760f563ee85928527199c38a407387aa01cc202424d8e0a2412039c073010e0c3c185857b072a346c69987110e2a1a7435286670cc60aec15a8a4d161205c408a81111bde12843e7801105261e943fa87bf086a0934347846f1c8515ee1dd8d1b16121c54259826087f31c443538bca80e701cc1eac2df08090c4e68d8d6f0a7625a2039c0730ff201cc1ca80870626309c526831300e60e5420283110222045c159807906ae0d4c1348ac50f5a31646b7829b0b890c4e039840507f2045a149cd1b141e075c4904073875e0f540398171019202e4202811505262c242178c588527346c5848711141e1c5437286e909421f3c1d287b30eba0a4c62c83130bbe099c2e2453b885e2c221eac3d5072a021c1fd8109080a29341a7814104c613ee1c9834687ab021c202808b022a346c27d8b090e2a12cc1ea44fb8dd21c421eac0c901720e543c087d30f6a1ebc3b183d505360d5c19a8b090e221c54352866b0bbe075a268c9e11061119e2338a5486730ce40d18968867309842024087810e3b4214ac339052a285a24fc3070ec1021e043849e87f3022c0a040878d86021c44483f90332172c20043f98d86021c1fc88a915322222260c1f514a90fe61fc849f848621fa1fcc6c3010e22241fc819914950fe6361808707f220c40cc80c508020ebc6c9813302a9121e48b834a8857317463c85e51a5217821fbc7071b85091e21584768053130401441b59026000c0da82471df621fc27d83b79732315a1b3ccd70bd5091e0da80031026213456b824710fd0d8e6a482908457034449a41b59da22224445415f81a6039e100834280ef121c3ae400391b223dc07381b500ee000c409815f0d862134433831707ee21fa0afc15f01ce06d444585a50d86100440e8742833b262c43f415f81ce06d403b8003102621340af8867062e08aa0afc1b500ee000c42680e71026222c2d2815f11960674115c82d10fd067602a853b071610040c6813082bf0ffc20083670339039e03b88948007222c2d2800302be2252001c88b0d8618842d288c5112a08ac00187250e521aa435286f106ba0d6c2208173047a1de43ef85170b21000e1b186c30c42231435486a50dde0d741ad8441047a08e434687f70fea1d94073800286c71b0c2d287270c4223146398401031e1de403c87750fbe1fd4346849f0b861644220836284571b0c115415f8d8631cc200881d02bd0d8e653851680ef01dc47b419d831e0674214861f06c60c1c77b877d0ed211cc01f84d1019e304a1b3c429164901de0da888b1da2204c2d28e2710fe0edc42685f106ce23f44238f011d0a232c21483ff0802350404781f3040e080c57287930f6206b403b831286cf222c41881bd109a0e141b3853b0af50d9e309884d070a222c465836711ca14c407e812a8be3213443f80d107fe10044488343067e06740c78f0104061aa443488fc876f3bec44443638c2a0aec2f841b591b20ef444a83b7115223dc4458ed11026389c1b181b5111315a441841b59112034477d8343109a080c0da88669113389c43f4363875e21fc44488cb08520d8c426838515020b04472836711f922464658a8f10fd222e361871b07f60034043880e86c707f41b144bf83fa12fa444c6130c42187c4648d471081086610c839290fb161c65842138426219a43dc0c3068521a66cc81408cbf199c32f87d290cb1c1c5b948638b7e3812268c7730faa134242ec7090d7d216e3848a4483c31bcc0f08a1090ab158c418442d885a11da360c62d19410ea618886c086cf11543508367075100ee01a803a90a7015402483269097009409845db8cc217820b5c16b0152375a0f1c65503c6176a424c37d13fd20be10c834a904f2c1408a803d006e2ef204bc0b1012d20760b28bed0d520d720b7c16f02d628541ae412584020492130c30704c11b4e2ea881c833f1b4c0cf48258c3e334a1b5c6d306d5207e36d8eaa900718ac40147cd8dc21f3204ec2df0139145e36a8516903b129c70c44958d9a1252117c6d1045d0086252802090371b7c745461789ca259a1b5c61706d50dde36f8376900714cc56547ff8d422b4a16bc6d105ad1fce29c8ce28fe31b4455b47d98a5632aa3e6c3831d6d1f1e2e98a748c1b1a8430647a78db627523d1c6d71d111e6e36f8c6c8f231774727478f85ea38ba3b5c3850c22242c5708e848ea3013c143471d86620cfa360c19d080906d61c286ff13e606d234dcca706b919ee0cc80c502210fde6548401124e0fdc56345cb877a16b607888948ae71b7c1b8454b87f2219a27dc3bd09bb389c44a44cb844a01a453384a8896b2f6408a44b18dc22992240ce271025085e0c9821688ff064c62443f985fe0fe223ac03d04e511c655d8dd90951119e00f8b6e87f30d2c112800b0aae159c3e643f782ca01ba09dc04b026103fe07f813b01650fae02781308753170422a84db069e) (ReplayFast.packedGroup 6 0x3245c744758c3a11d20bec2b102f91a76383885a8b97161c28940878db6021a2dac32d12710f661ed8482879334f414f83d8873300242eb845d1b350b961e4839905ca1c92251c4a3094e19fa079c0f3024d164e26d8c330a1a03a446b447f8a1e14340758bbc880f0ec4635437187622e6218fc62105b707e43318a5c856b0c2c42641638dda1c3c1cc816307fe0b6c15a814082e705cc306400d838a24f400642ab8d8e115430c85fc84130dec1b841a382ce399a0c9c89510ce068c364871b063e16940c941a390ce172c10483fb03461d4a10bcde50d1d068e29484e50b36260c06d856317ae1b242038693034604540888855002202d43ba87651a36329c3ac82ab0cbe0d7c0e981cd00ba0b12104c903112a085c38d8209063e217c43080e5034e1d0a18fc6c9080e1a4c0d185c5063d101e1dd8c40863f1a7446f41a383463ab2104c2170db2082418f85b50772101c23f8592863f0c7c43045b58d2624c4200847f90f2119c23f4209842e219c10483b10b2616d40d388a28b6b0ebc2c985b51799164e5aa8404863f24c469783af076234c442b81e50e0a2e4a10bc2171205064e3a3819303460c7c472446788ce0804686431f81ca1a4c2c942178b960c7c4338b310b4a1c6c3d588950346064c0cc85a50e361a4c2b182168f572cc444a87478d261014200830f07761a744724743822a1014200808b07720eec0a0469d81ca164e3bc87df0e221a9c37585930a1d1a4e1dc830707fd085e699867b0936199c6db82168cf7346c4b44217905203943bc82170a1d16d62da834a8be33af4005431f8cf617c418f88948cf7066442a45f1915217c42004613834e101418783071262184c3b08a4d08ce031c49a4613834e17ee0ba85aa8be31c1472f45cb80da23622e2c1a7080a0c3c69889308a97258c771454781ca239a242c4e70951072e33881ca863f0ec420042af80fa0c7c15744718186249a237cd1b0f9d119e5b7833f016e01da203cb551a5d0de61038d3e857f25242f7406d80da0afa039c527090a1182036c06d033201ca121c32b065a2212039c073080101b60368073041324c4477406d9112240c036807310fe032c5d383ff0d520cbc19884010326068c52a8a190e1e0de400f84670bbe2b943cb8209061211fa10bc7df0b25021e1f6837080db240c036808700e610040d1819307fe085c1848d1b164a1c4438a84b30dd225a2043c243010e23ba121c0731261021e41888e5010e090c3098b4884870fb45a4421781e2213209bc69311f9021e2b3891a80db01b4043889701ca01cc6198ab906b210041ff833505ba064c0d181a7180e085a043c06d00e6021c20083ff1a36064c0d181a7112a03943dd83590b260b743f1406d80da090c44b83330d9201cc1ae835b186e10041ff810b05ba085c3c68ac9073604dc27c424380da225419986ed00e61b2461b835d06b60e6c1cc83ff1a361c3c06e82dd03a618fc15a87aa80db01b438288a880db01cc454806d0cb2101c38a8242880f01cc0aa883311ce101c49888f0880f1b642cd873b0aae191c1d9c4c30951055632c871480db01b40aa42438802069c3a388f080db20c4481807307fe0c0c20081a70326063427983b3048627a44308067127e247403643b380e60ffc20081a30326152c1bccd1b052634cc183896882ab20c40aa807308020ffc0c981a3034e219c18385cb080e23c2121c2931a360982039c2bf048601ca189c33f04d70cac44a42198c4a186c3108c0f191904061a58219068d02662a184a880e70404039887f013205ae26d8e8081bf1cf42a3816a81331b1c0438569075e29ec04c86db062623bc0d3840505be037c6198a91022a15fc045874501e21dd4342884d1a4e099c413826b0b9217ea06fc5690db61b1c47781a7080a136c06d837306f20df411b846f109a22a4159830b1a26037c433834b153a079c47b8b3d04e21ff40868ac88133136c1d783fb021222545e583b1106222a475e8099068d0e4e32982f90d2d05ae6fd847082ab169c560410191ca01cc1c9887f075e021c53d8101034e17c2080c3af07660ec444a85c5010e29ec08088950b8a20c442680c5184e05540b5867a820315742b8884d0db212a4202830b0d3a219c08087098b4e185234ec3030616219c5d485a70c2a13b435f80b30caa2d1a30ac8671382002a2f8c9e711dd171636c884906fa29dc0808dc7001511c638c8647095101ce039890287270ebc03984070726240c43f88a901e211be6c9813311de069c2378831018a0552237c57108e221345ab8c3087270ebc039840710fe225445483b9077623bc1fd810908de03141a3834b10620e4c2dacebd122d11be0d38405010e045c5f0808b0ef21f7c2ca85aa880f101c3a389e4880f1be438288aa80e7101c039433982ce1fe2189c17102ea30ca039c07310fd0afe043890480e726b403942ab9a660ce2039c0731151077e3638cee81330d2c48b839280e70ebc03981df055606340cc81a7010e13cc41885c5074a1c2c6ed8cbf10ce2814152831314160afc0058225167221ac04c893e857f17146ed83a5054a0afa189c2bf111d0aae0ef80730772068c0c982aa85b312ac25442ab862631620efc087049a01cc0d381a303260e541d780870be2346c699829308de293416c8087120a069c0848507074e04141d282b10e16))))) (q (q (q (ReplayFast.packedGroup 6 0x19d421d49f38dba11743054931843a173a25fc625007a11e2233c1a7080a24c438a87110b5e353c25f86eb095e119c33548f18ce623c22c0c5af0b56024c2c043d1899216ba19cc71d0d4223f45d880c303360cfc08b8343124e1aa4197801306722fbc2c389d91a7637a41e843398672362a1bcc3790cd527c6234897a93df10fc29c898488d3295c2348bba93cf07f457e49e58dae1cfa4f0c93d04aa29f44ca49d5870a2752037c32b0d422b1c19f806f06b9275607a87a685ab0a9433882d493a71b7c6d849c994e609cc01b8760938f0e1c1a343eb83860faa4e2c53901550a4602782909387070c46440878bfa08dc043468f85d61a3a4dfc43f0466395c23149bd9a36197e32f87149377323c35f47dd88ba1f72451c26f046e363c656452b8a56228a4dcc66f0c5223520bcc3810dfe36341eb823508360c6c0bc48eb84ae206c27488ea936b2c4c58d49ab927a04ba4d4c5d70dbe1afa4cfc7fd08c235924cec5d50dae19bc31485cf11aa22b401584e912b5266e1da818f080125ae17182bc90530f6c1d3440d871a10344c7877f81f20dba28ac417074e04f44c743f5870a0b02177c38510520fcc40f8a1d00f63b0213fc5151d7d059607e827f07ea0dba037c16500dd05ee20d82ef02f61dfa471c33b0bba123443e833b0bba12344d1884d11c60cec2ee848d12d617045e1496b81a62134471833b0bba1234045c24106561a841af8b3502e2296464f82df0116388a43ec0cb134519f6229845d1c262392326c96707b225aa325c009138219f2324c00905420bfc07643d9915222ec4b383d91249187e54b868287b3241432c84a70c961924326886b112a120c1ec83af010625ac3dc8da70ac221f4409861f12e735d443f461f8d9e080c5b1899311ca161c4d089d90e521a9435382e90bc6187c23f487d8ac221ac44a897310fe080c43e88e516c6264e27289898dba1afa4b9c86b112a21f447284e50d7e1b744978b63109a079c54f497188e221fa2b0c56111dd130e2618549095125ae48289030cb228a24b3c9451151258e4a7887e92ab0e4c36b494f9ac2204a4a2c8bb07ba120c2618b328cfb1a0c33e45b9898616e24a1c0fd070604aa49fc457183124ce5b888309253094c30445998b3223ba16cc8f711b2108c16c8436923b162c5f685aa922b14ac28e48fd818630ea1b6c61b06d912fe6b7871d1abe283c3888715067a224437584be8e5b1a142bf872c8be717cc5e248338be620ca0f1c5f303c50e4e2f983928ae715cc47e45cf8b9e23f21ccc39911f901ce2f98072921736a447e42c1858223f2055c0ab11f923a62f988e89213339c47e42cd859a23f2032c5f300c90bf617e88fc9187230c47e47d98fb223f2035c06b11f923fe67288fc86ef0ddc47e48f58be63a3a479c95511f923c675888fc8f471e8c47e481b903623f23cdc79b11f9200e40188fc839f073c47e48ed945623f245fc5f3117d1b4e36988fc91d7297c47e405780ae23f2471c5f31c01237e4fd88fc91af334447e48d5938623f2469ca6311f9233e5ea88fc9193290447e443b887623f2463cc5111f923165c088fc91832e2447e48b98be62c3245acadd11f922b64a288fc914f291c47e48a3936a23f2129c25311f9096e12d88fc88bb117447e46018c0223f2348c69111f9175e2eb88fc84af095c47e46d78dae23f236ec6dd11f918ae31588fc8dbf1b7c47e46278c4e23f234bc5f30d2d183e30788fc8c13182447e46078c0e23f2305c60b11f9181630288fc8d2b17cc34a489d8be6242a2eac5d511f9118e2f984628c6317cc318462f8be618ba230c5f308c118ce2f986328dc717cc371416582ca10021a2c4250689226e137808b04e1224e01e8b4085bb00f414b8a5705ba09c212ec1a504b922460638cc08f5f0e343d7841b06460f6a447c33f01a602fc430488b80aa03f442f89951279222636d86f907c61d2439f42e58de60b9243cc6ff16fa27cc49e486b87ae0e92434c1bb071a01542998130823724f408d8994846714e411941818302263a430c0770ff10de61bc87ce90bf14cc585485b8842106c19083da8d8314e43604857871a1eba42ac5591b4d039e06380e68f7b14e465040599a2601623bec33f065e0d0c0d38111022e100420281710116004c685409d9a86346c04e42d980c6156416c47778dd61c32344c6f312d512b60a1898885bb0b743be446d8d92031408b811109fa2f8456485ab156211b404680e1002a12b421a87bd0eee1dcc3ab8595079a1a22424cdf104ea09bc01b823919b120d636c873c832306442d548339c4e1bfc6c983a501e222fc6d747518842106c1f0898e84a30e141288751103d20a61c280f51d96207a0dac06d0369209e0d280370b5e024c13a47d38efa09046eb422f8c4a1b1c1208455045e0aac57485ff0b121ab42e485c71c1e0d7c17580e90fa51c7605b871c8b9f173c53f47fd80aa14b41c280fd02591fe6699829308dd1fde0f481f712411f8e350832d0de61ac23eec4ed01ee148a3e9cdf912d21dd42648759006a11e23d7c4210832070c1ed40ef86be0d6c0b880ee85cb0b9400d83c71422277c50b8725014a07345cf464f8e02193c39e47ab84860cf20f0c3c703c114463798c668227039426d85110f760d7c55c8239048208f40ba8bbd08b200dc08987c28e8f0ccc61b8e3a8e87) (q (ReplayFast.packedGroup 6 0xf341e7801300b600d403c87f5027232643538ceb120211fa09cc6390d19004e2c386c90a1213fc0758013003316a404885aa8027161c1e683cf078e0ef461687730f62075c009850f0a1a03a41ab803b0dc609ca009c0790fea1dcc3d8878d0ec2161c35384e309c2326401d81390d1a12742fb801304e634ac00d801902b1004e271878d09c204e46e884db0ef61dbc009875901b2313c030815883af0f3c1e687730f621d9c61683bd0b0e2ef423f85cb09c60d5c415803b84d20c540fb8b8d0eb100d6364858701d60d4c28484ff079a0f3c1de805b185a1dcc03c87670f621fd401d835f04e209bc0748315006a11fc02086a7001e32643468645058900d62c380790fea00d43ac871f0a1a1a9c3558c9903ae1914346471f8b0e1b8e23585a8807703ac1e683cf0b0e1b2402d80790fea142427f83570a1e144c35384e319322ef434686450075016e2c38a770f2900ee07583cd079e0ef42c3803b04ea29dc3b98d2b0f620c542fb805b058917de40b85aa8a1313fc07583cd079e0ef42c386c901ca0d4c287851304ba0d7c35384e308a62ef43b98079046e32643d887f50d0a18243088509007a34ac535801b002e1a3413a86450c720b1418a45098b0e0394364851308a603ac1a9835f046e13fc28786a719321a1430483cd079e097403c87f50f4a1aac12581cd0c221a3431c85e311ee18a442644ff81d6161c36484ff01ca0d4c287851306be1a9c2fb8c9889ff03ac2c386c909fe090430d854b0a120d4e35783530a1d1426284835e8a97161c355854b0a191426284871e89ff13fc07583bd0b0e30cc16b80db107e35c445d884d1026232c418838d00aa06ec093454b8d4a17d464c44ff869e03ac1e383bd075e243c19588a9109a1c6c28386e308c6161c27f881311b208cc46589250d9a136443244ff8e361b8c27f854b116d13fe27f88128a972fcc458854b1272216227fc6ff071a0e941d388d903c62e0c35f84ff1b9216aa487c0eb077a20fe4878839100235d441f490f90fe0d1c1c3896f10150d8602a8539026103ae2c386c9121e27643948a1501d61a9c37886ef06b6143417485f706c216a253bc58703c929d61de806e94e70c4464d4a29870230142d28a29036e263c20c4a678702095c4e94a6583f6031c4d1493f81ca03843b08ac50f8a24fa164cca70d360d6c06e82390eb10a6e164882883ab35bc2f0866109421f3c49087ad0e1a075411c829b05c60d6a491c0cf18e11c363ae8c7903da0cd411c81d68bc335bc615870d0d4a17842208922879324f4098415d82ba0f224cbca7b12c907fe0ff8bae91d7030c55e43798cc2196c68d8d4306f11f463e8871485e70f5c11a8e391b5d0a2631689a6830f1b7c12b881b04ce18a4475818709d20bcc4eb898d0511217e31d86390bf1003642f80fd001a265a07fc0f51d9603fc040401f803e00741a14a63908e346c3888b090e2a283c37484b3067a223c1bc4a5f84063502166ccc91a261d8418483b907fd073e0e780f5059917e630c84550bf129661d8806e851b091c1464a578616186c120840517321a4c1398c1f189e34cc1dd8089042e1dd471e894094970f6c1d24a47848e1c62520c1f906162962519c4b90b7925762bf895d0b3512262c38488945b09043f84a2b87ce273c4c781c9084128a658981c90b49289e1c38419083606dc4c74a25876a331a511c45d0c692556382873f074a25543a04a21877225a250cc241007a187423a8b8d03ee0c141868ac482c73924200808f02c5285e36c859b0e7d099e36f82668acb15542b284a8941725e44a14a09871204aa178c38905e20d2248ac54d0b4123ce36e84e51229091e1238a0a8fa7032c1a04247848e21fc50b81e70dfe33c2116c005001208b21aec3c104ae2a6c22f426784ae23ca123ca170442213437f88a9142e089c4338a091442286450b81e7048e35d414b8812848f091c53d803d04ce277c5518d75100d091e1868305142e29ec60186c30c22079c19983c704e225440518d7506ba204c07280e117221f4c1234a219432285c110884d14f61bfc46588a90c4e287e17b8c0294332eb437e86fb0d7217a425e84a8942f1bf437d84a90d7219d425e85ee936b1acc4da4a0d81f6049a505c8bb14f229ec0da88d8941329e446c45518d5a0d542fe454f8a9e154435f49ff89a607242de49fb84420d224fcc979025502ae29a80aa922b117448a49e18b361cea4dfc6cf05c911b60cd846c8b271b542c944898d96122223fc6d508fd064e131819291270fec029481d82ce207230ec61d112505be367816e91df0e344f0488b8a7226fa366c6d11c81172e36685ca87d70e341f547dd8a661f72288c6cf0a211a2636786888ea30e0c44545a587021d42006c07d001914f62d2853c8a7f169429f45798b4a15e22bac5a50ae91d4e2d2875289af169426b44d58b4a13522d0c5a50b41167e2d2859e8b7b16f447741c5838a23ba0e4c1c911dd06de0db88ee8b2f165c47745578aae23ba2aac55511dd154e2a988ee8a5314a447745318a6223ba297c52f11dd16ee2dd88ee89a7134c47745b78b6e23ba2d9c5b311dd16762ce88ee8b37166c477455f8abe23ba2b3c56711dd15962b288ee8ac7158c47741bd837a23ba2b4c56911dd16c62d888ee8a6f14dc47741c1838223ba29ac53511dd27de3378a028877) (ReplayFast.packedGroup 6 0x266c3f38813120a05044268083103d027673888d8810f016446c8e87009b016446c8187109a013447b87111abe1aa437386ed10ce008419e8905115222540f383ed0bed0136507833d0e221bb445481e7010e013446540878dd2061c426808700b2236436084671025013635086a9067e006c37389050d4e1b940f3809d1062061c42683fb0e16021c3a9805911b209840d38813009a219c0f7826701ae0ffc05283af054623942878a1b0afe11544f242a38a5a139436c85050ab63a9a026c04d07de0a8a133c2bb0e29098635086e7120a1bac3538187109a021c02c88d9080a10041e883af05be0b3c433826102fe184c0b88175112a204c28781cd9502239204ec08703421c442028c230dda17ec04e418787f61c2c043875300b2236413182af030e099c44a886715fa079c38886e50dce1bb448288a90db60fb439f857f1c660bfc0e685f084cf07d419e8331065e0d0c0c38263056a021c02c821b1c22344c5578b9901ae065c00b8011057a09d413682e30c363532043c05911b2021c11941558abe12a2043c94f00b223640aa82ef010e21347378187112a158c4188efb02b6346c48287150db6099c64782d5088a246c28086be85ab1c5432c82d50bdd099e35088cb00b223642308d6511ca217c22a87cf096612bc2394187961e0082043c2ef02aa232c02c88d907f61a842af85630aa612a41bc8895070a061c30c899f11ca115457c8711135a241435280871151061e0c3865104cd0de631b883100420cac563833f0e2a08040f780bb0cce346c49042ef80b2236447b8d5f06f208ce2b1883082ab016446c85631062055444a82ef0436016446c81cf1abe23da0e7c0550ffa08cc23181ce85df20c402c88d910ce0bbc1bc88f7043a1b021bcc37915f90bbe02c88d90a6e0abc21f87150cb20b544c285ee85ab079c57e42af909a279c47b427f9b7e085411489568437213415a8b99155e07d4714815b02a225ac77b4155843605542cd8b1882ab008402c88d904fe055419582ae84370084195805911b2086c13f8155055f24e447b41558c4e323c0aa8a0284ff00844728a7500b223646af8a5708c623dc119884c8437086c36c8b188437016446c84e50a6e2c7429080fb1abe23dc2a98ec30abe2944254800b135a37b445442078446002a02cc059043505964d6890282bf33ec358405980da204c2de82d5120a2b5c418805902be219c01088951d920bbc454415f80b223dc16a8ad7106224146b585b5112a22a4238891300b223dc2de849f05aa305c6b5889515ae20c42da88a9140e24e448283ed074a057c5b787d704061e7c1038653054e297c57d8081085e15fc0418e7c80b316f424f82d5182e2b5c418890500da204c279805902be211c28688a90ae20594563889508e21b6c1f68b69140e12a475e8d930ca60aa41538e8d15f6002c04080970a3609fa0b2c1ef03ea1d744268165032e10046a7840482cb15c4036881309e607441ff8405075e06a475e87610772225436d8a810aba12a42788e8c80b316f424f82d5182e2b5c41889050e1601b440984f310ce00843c8855d013615c444a88a90952211c5188a250ba2079c02c85eb0bde21343168423089a0e1459282af1bd6059447245bd80da13cc53d8247000514365188a2503de1d740e88dcc893f0b544828ad71062127c38c86590aba16e44b684e30f72225410182071a11127e2ae8da70e310bbe19d839514620bbc246447187da376a16ac4f3036907160e284d30b79081e36d8611113a2cf474288c10baa1a4412b845d11d90746187849e8043074401088d9105a20c410388670136086e531890280430cac563833f0042074652c88a88043079c103886700420bfc28681cd80d2156c16a8a008043006c10385dd106202ec0e8884d0eaa00840e68d21120907460ad806f07720eec77b8122804320c40f3820710ce074448187911b02008449241d1840e1774131875508e2204c38a81e70d82232c4338659126211840e881cd0556239436c895d1a95081e433832b067623dc52c88a90436240c53a833d00de24140f3848d075e081c46c85f7859e20c41bcc3790e290b3e17f8ebd001601a42b6855b09520a9416783a3027a275a103c32b067a081c0f989191ade346c42387d08437296445488f710ce17dc10d88308bef296445485f710ce0cac416833d00de23640f383bd182e2a9c1818245124917de37f88670bee20c4416896511b117de43388f704370bfc2b788d900da204c001890507de002c2ae80690ae212a44788b650436238a2e5c0db0c190fbe3828cbf13d20fbc1f881b916591436410800a8a131a4448242538bae094c4f944ff91162272271c7b91ad6369a24ec6ef0c8111fe0dd8830862b138c074850e84d32be409c890283af0e2471b4159863624f209cc0eb09fe1b241e683cf0b0e16a400c80790fea04e446c89250c6e1a3464c86a719d6132423f41398032136c27b889908fd004e27f80eb079a0f3c2c380130c4a04e43b9807908fe1f543fa86a719321a3424e8e7c8273004c364850909fe03ac1de858714ee34ec0ac8c990d4e143c1ab813904d9056600985090b0e34ec53b86c901d613fc308868502b209b41de813882b308dc1ab8cdb0c1104e60f3813903ea22ec43f8a4f102504e631086111822266401acc8f0bd5004e2c384ff01d6))) (q (q (ReplayFast.packedGroup 6 0x5bc2c58176802b10cc00e8015022d000e036800284a7194c30742518b96049a125c1950b0909262bf86cc844726fc518421b8dd21bac3e7401b8d56137c2ed842a8023004400d827084230cdc5b540f3931e0a040794207860609ca0ecc6c90c36252a0e8cc2d1899073e3128c1a839b091c4dd418b92f2261c505841b07c60f8458985a3038905ee0bd8418830f21ac20a8d3d05ea0bca07fc2570c5603fa00fc33d1a8234241978331003e356a0c1c62b04a5056e2e982888297160c3788d691bd22142092c705074e0e9409e81db0b3e3652091c587119d003607e852d1aca1b8427284610a422a24258800d05f6062c750411b8a6e27e208cc9ed0312222207fc38107c22c4c4c78aea8167175432b404d90623894454404791ca03f437080b30a6601342308257070a269454d80470015013607f88e5039a0e1454d8255009903fe47280fd0dc20e144d2800b11ca03f41c280478092343c0238d01039902ce0e680b3031a340402340b391ca03f41c2812a809b0e141b2853101fa13b407f80b312ea060c2a689150f4e052a023c8bb000f0e14003821b024a0a0408c81d0800f001c07e8248800f001c023824b01ea04941038047070a04c40c68125049603d4003802b0236013423181d904f6263c147862f18021242003c11b008e013423181d9070a09ec4c7815b09e6049400381db0422048c0c383eb07be0fcc1808695094a114426b84908247049410881d9070a09ec4c78251051d046e023838512f204c2023c11b04c2011a08dc1250422046c0ec838504f6263c147804d0c5e261c20b83af07c60f5c47281231209011e08d81d9070a09ec4c7828f009a049400581cf0446011c245862e83b30e14092827704920da412a893d082d011e013804683870f8c482415b82b623640ec8991127a04941c281c304ce009c124827901f2263c0408047097213520ecc125070a07644e6898f04f70f843bf426784c2002a0e1c04d133e118c1308991127a0e1429c8a391aaa002c4c789cc82b70134133875108c6236429c81c30922056c1f5827c82b701343a884630a7212444bc84d3162616ec0ad424b870a092a0e1c3851ace18b4092827b0506108c01581db04fe070c1f1859083871d44026812503ce0a1c0e1893d136a2c4c1808685074a25ec47d88e1114a1bcc64c4287870a0d8213fc38504f109f625c84d684cf09f41308267001509f60268125044618ba13cc9790a6e04c2133c12504220942130c0f504910946317804c849726544d54249870a265449e8126843704941c28279009e2c4c1b74125824a16940ac88ee82b70e1420f8d55131d04be3628c7a824b056c12a8125070a03e44c7893d06d2105a092c15b04aa24f41c28125025e09f40e8c04f039f2c4c20b4187927a0e141f5858c82b70e142068287009e2c4c477841682831224602412582360e14092898f081a03e413e8126824b046c1c284171626013c1438369024d048e5e488a8810f239446c88311ae221fa02cc5430b3d013602683850dbe095c53383771152016447283f511920dd41d783e3009e03d448282870de62f2448b872510fe1a1419688ed0b7e1ac426d88d90a6e0faa02cc257070a12c2026c3850d8a1b1c12b84b111c900fe02c88d9009a240c2b08021809a240c02c88d90d42061c13382af1026056c01f8867004222542b7883103422a9c61183af05be021c4268123144a0982043c2630c5a18a4465899f11ca086c22a83bf028100fe01f8aa7010d00fe02c88d9009a240c092803f07d10496350805911b20abc4098267039e061c0ad86290c5a232c10d8307009a240c44a8313158e049405d8e70807f1a8402c88d9055e204c13381cf030e056c314862d1196086c0e8830f060e11840268903069e0e144cf88e50912293401f8a30843733240cb88950802267c0b881751a5a23920adc04d1206016446c815b1ce100fe3d087690f7e098c2ee81e703de08043ae8b6f05b20cfc01f80a508aa0f0412587ff1129073e42682b51a262abc49d8b9903ea38a413a826f032e0cbc198801105ce24aa0adc1a1154e308c0e7884d02b6353a0e7cc23075e2a9c1818187009a086c0e780210f2222546cb838505222c6a0e7c1cf1196092410d8d43154e0c0c611830f03de08043ae850d03a22f4c4548cc9120a22544ea8251070a0d8a124c2631a86308c1d78aa705be2b1c19e8343112a1ab419780cd15020fd412482ab11c9086e553818703ce08741118211158e28c457688670016225445481d113aa3bbc48241cf830e016446c85390f7a079c13f8ac710ce22540e7821a84cf061c026890300b22364308826711960abc40985390ade1ef4418827f154e219c15a84ff05450abe02c88d9009a240c739877c854710fc2ee89b911aa15644a6426784ce141c0c3805911b2013448184650c4a186422f884d0782225409c8a59120a22a44ce892484cf01344818187048e016446c88e509ca099c4658619191e2622133c43f1cf2186c492884d0cde28ea0c3c04d1206016446c8e7111ee061c6b5889512720cc419786ad041a080c02c81a1154e308c10d80cd01862abc18182df075e1d8c40982490f821dac54083f514be178c47287f11aa1061e02c88d9009a240c433808718460ebc0c3826191522d5c492418791ee021c6118aa705be008444a8bb11e1a) (ReplayFast.packedGroup 6 0x4465843f0aa60afa10ac9490bde3ae410a89b0857f07645878ac70b7e219c0f382be8417240c10582f3117600040ec86ad0b8223dc5308407075e0ef44548c171b26291c14684c284170004131803f117630142b088d911c60bec47b41a988aa17fa045c1fd0022022a052c6d9120902361c48951069101be30d8ca48003090430d86c9128207642ff8ca502e2172417a83b9000203a4285805f07fa16aa02fcc1f04e61d7469d87608003186c65282f507720ec41de81d90b8e172435286ad048225040b886c90bfe0dac049810900de0004388805e80df0ee40b882410c361b24037808d0ef21e2407780a5124d01be364806f183e0b3419f82110eb900061dc824100020ff4151826f183e1e641054001848202343bc80790eca1e243ce87c90b5e03bc22b800108d63202046c08d14e5017e1858aa7183e09cc02f81a9011b02342d7405f8ef201e43b987df0f5a1fac3b3876d053a0104235805f093616542d4405f8cd2017a17cc26f11360b7c63242f585e207642e486a50d5a090430d86c90126042417a8927042200443ac87110d92249c108878501de09a449d8867120a240c6bb88ba85eb22ec179c9730125042e21e8cf680b31be43a483890836106449e81b3146e0162049c81305f20bd417882410c361b2452d894103b217fc65280e10b7e172408682df05e6115c01e861d1432079c04987910216368421185ee82170b7c070810b1b123192049c2410c36250440986c905f217fc52d81d90b92329435282f10bba024a17cc2410c3603944a042f590260bd417885dd0482186c3648a5b128207642ff8ca50d4a1724049c61b0482043416f80e10126115c3e187c90eb21d94018801118bd024e16f80e10482186c30e8a190126042c63283fd1505024e01e808f01262a0c23d80110ec62b943e087970416032c21b84b30e250bd617a82f78ac2240a17ac90305ea0bc440982410c36098c46586330c3a07640f385bf128217ac50c879085eb0bc412385dd10262364472806d0a5e22ec602827d033e24142cb82f70f723b8c45442f38f861f243ac876500222ed2178c36b11ed043623a8c1f1985042e086810b002231d416f8ac485cf084466242618e960982156c6f90e7e1cf434b84a5094e193c2ba84e50b3d09865158a26847b08e42c940ff81fe0b020b1c3330762058a076c2a901d9056e27284e912ae117c4c6815a844f346c388871516122d6c37484b3003a28d20bbc53109ca0bc20b7c58b079e321c0b7881d02ed05ae2ea86dd0c8e183c51186068157266417386c90c22090411b8c8f02d61c2c73780ab11b2089c768803f120a21fc36b860b08a62c141ab83b6844f0b9c11b82410c2205ac73780ab11b2136c64786210c4a1b2411c823d1176089c36b860b08a62c9458284f901d200743b187c1086a12cc38a422789b61b2411b89050dce0ab45088b05186622a422984590b1e182430587c3177a1a1435980830e4a0d4435885cd0c6e1a6417c8a4a8157323c4d3822705e6241413480ab10fe0cac13042f3991e280c4b38659123d089e01f887f044e02ac0bf8866855b1b9c364835706aa1c94358849d0d1a17343f740a781ca349c053416b9cde0904173861112060bcc46c816b10260ab413482f510fe00fc45d830185de0bee523866f0ac90bd646c8d75036a22ea156c2410876091c6478611046e241436b86070d2204dc25482f510fe230c64889510bda110c0058b37055a22d42a78a530e66364a17ac905007e22ec5fd8d77148e219c51e896685e7323c73b416b80da22ec177816b154a24140628831051a16e44fe416b84d215a40b542ef97f209a460242e7933208dc120862518f90b6610a886685ab36fc27383b284af25e43a5841e82ff346c349829302fd00666f480190ee9015e1ae825700ad0b3e36783cf185a34ac691401b8c4610a46f8801b09ed09165ed8060830b27a439f873d030a0e4c1d6421d9bde1ddc2f04179871a05e449e83e506361062106c38912f2301420d4179883610841f3898e82830cb45d38c3c82072ec4454408794520e04003817907ae299c37f883310d608d40c38daf010e087465e84a5094e19bc2e88575020636b44188bf907f621fc106814106722042106c3391019021e003838107ae1bfc0bc818714ce20cc0438867102620c447b887f0293030c106408782f20e041eb86ff14ce20cc43581e30206061c5ab8925010d040e1c083d70dfe08d40bc81870dc2040c3e5854f0291087618e821d1b6613141eb824516650aee59f843681c71154366851309c2038c4b442b98a52251a157c0471aca2112151c19703521dd214ac2eb05710a460958dc50259094e35e86b709ca13a427389510bd617bc522843f0892002c22f863304b6094c59b428f84d22392144c2691021061e1c0818707ae1452054c6f306561a84508839b052a1c9c1e5833d01521504100875a850f21b41348876850713a424340438336032c195846d1586224402142818d72175438c8dfb0cfd05660ac87ae84ff215438c427d8a5e166c50b89ff139d045e0ca83cf022d09ee5bf835306bd07b631086c904820dac5dd8a5b08ae1f0c1648759194e0bac0f6835f113624fa13bc38900a20f2202cc07f07ca20d402c874084cf129c6d341d18eb20742130ca3f114d0956321864080df0ff4037411781c2)) (q (ReplayFast.packedGroup 6 0x3ec44a412d8ade059208ec9c7117503ce054834681af058c44a40a981520e1c43f80231026035c46c80cb07020c4a06bc0d70046204c054838710fe0e0444a856f120604741fd83950c9a2084079411d90ce03ee195833d1a360cfc0f78e450cbd03ce17f817d0015035e2798c3d02ca22a2054c0231026098c45d803f10fe0df444a80a901ae240c2e2882f10cd035e45d8023102601b461e40a98046204c036856311b1008e011838b071a015643f8049807e22ea022c9351151008e02489030ad2012448180ad117603a44828007112a03dc0dd814f0272239402282b100aa105c4c78323063603ec0118b59027a22a41e380a880ab001c44a83af04a202a40278b42808b02b445d8007112a1b24022804901ee240c07489050272239443488cb0a5a236419581bb0212053c4338b7b075e094430689a103e200bc02783db11521bcc28883cb0d120ba44c0839f03a619145df82990f521eb43e283450941012605688bb000e22540dd80450e16012443f805510ce25fc5bd8b27075e0944449811d009e23644e7874f0235015605688bb000e2254024887f06561b240228109029e0154447831311b214e42968939067a232c22f88e511ee08040f7826901ae24141088a1b046e115436b88d680ab012443f80ad1176011429b8054809302b445d81bb062e293c4338aa1122e23dc58180f303ae2c9c024826113662412024c70b0e9e0f7402440ad807e03da024c91f1151011602288f7009227ec43f4049807e22ec0dd83eb02560124098405591262362024c049007e22ec003889501b606ec30683af16f6105c0c08b58808b01140de812b01b6015401f88bb000e04b444a4055808a06f4098804f009204ac43f8317069a2d640568916808b03dc02a88d9008a225401f88bb1a3e036c096c60d075e2dec6b58866808b001c02288bb0043008443f405582b204ac09880db00aa232c0ae8895000e04b20aec0f7007e22ec3cf820312fe2f943064159837604b645d802101ef0d1c43f40ed87f6219c4bf815d082d01fe123897c801315bc2ac856b0ac21bfc03f800901da12a203fc38d09ca14b41f5807f07b603dc02a87f303ba04b203fc38d00fe06cc57f40f78a5a1684040807f09ca2dd407b8a5107460a9c2544121853e219a087c15910ad03a63a4817881330ba417589a0811705d40b940798482022c561405f9abe2bf46b78af703561c52006c0471086211442080fd0fb227b400640599706041c03d8828801f0ccc364840714de29841d783c5033e00ec0ec800f04160594084806f0d0a1d243a0857f047d003e20388bb0482277c1998a610076017c11589ad03b20ebc203806f0d0a01644408079001e219a02cc33314c2067c01d89ad03b20ebc02c890280f335d44408bf70df21d046de8dfb0131017e0ec803b033e0ccc53083af00f2043c37c805f041601643a4896510e9017e01d8079021e101c43388bb001f076437c803b0d92186c120819f066629841e283af06be277c537806f0d0a01643a48741106a15fc43b80e900be09bc1388b6d02420afc1e186450c721d7400782c480bf0f140fb81e90eba017c18683c2821f26b420388811aea22f203cc6c9033e26b40ec803b021209041998407146207d40fe8867012608bc03c88db11f2233429c815e80f322ec6bb88f6807709044ef89050076204a039c8170112023c139403b8d920904199835f01ca186c06d8a61075e29bc0378685007615fc47286d90e8a1ae435d89830a4e01cc229846108fa2eec2328079006e00c449f407984e2079c2f688f68077067c364824114b60ccc53083c506be29bc20385ab0482186c0d2810f00f21dd413982710f6600ea0cfc33314c20f141d786c904820d7c4ef840700de1a1430d89ad0352067c48286c906660d7c4ef82d50e82166c0ef85990d9229bc40986f914b627f46fd85b70952107433983031392219a0cfc3af1016067c45e80e505aa1be450b88b283bf151c40a41a98482277c482806f0d0a101c12089df066629844d681a903be25e41d782d505e21d0451e859d03f6219a0efc8230ad222f20d4c9ad04820ccc53089df080e01bc34281a9117620b451e8867075e25e40ef82d50e8216740fd41df920e23746028996835326b41998a61075e09044ef81a9033e241c1068882835326b4364824106660d7c06d8a61078a0ebc4ef8a6f080e01bc342861b05aa1d042bf82e70b360bc445e88b301d2136c16b81a904aa077c45788670bea261c35886f7072e0afc13782f30fee063402e815685e72d3413942f1866629841d7806f0d0a101c12089df135a0b543a0859b0d920d7c06d82e70afe186c4bc82f111ce220416b8389119a095c4c3830319d90bc61998a61075e083443f42e791b214dc45d8979141221fa16ac74d0e9622f215fc30d042d082e20388ba83f72ad420e41d98482277c482419f8762278a049c32b03f607ac19e406f8126000403785310d9207640cf86a50afe166c3918904835325842aa8ba882bf27bc21f833d03ce17bc33882d480df0bc40d488e502be082c43f88bb00de0ef452b8c56835323940af8093000225e4364861b048206a4465887f130e0e240ec86ad06be036c095415f8416057c47241fb86560cf449381fb05cd057e364832b057e236426d81d90d4a057a15fc61b0d9209040d4836b11ee) (ReplayFast.packedGroup 6 0x3182026c023109a00c436482410c36296c037804d14c2383c1ac83350bfa03940708457021a1f0c170804f0eb10136011884d0062219c36482410c3601bc175804d01ca038402781ed18c1013e03682b3183e023c632404d8482296c1af8335009e349c642875880631b24120861b14b601bc02680a704e2226c6418031127e37fc1af8ca7009d029e1208a5b03ee07a43ac87c3014e383c1ac85fd01ca115a053c1e90482296c0fb875905d6013c1af80e1158a0c344e4404f85d61ed43e1806d0d5a0ccc2fe84570f761c840ba83d2809b090401e861d143211d45c681f71bfe0c34182875d03461d8201cc039163101166f38d2b059e0d6201cc8d900da013441886c90046213438d86d7009e232c737803d017200e447280e50f762b8c08a80c902d201146f38d2b0e8e09cc1ac82df16a501163dd857f00da22ec3a58045172a159c48d403991b2008c426804d1062013c465803d017239bc03688bb067600e40e08743014d02e605c8ade814f01b445d874b0b360114011884d007a1b240538083139e1d0450b841d026e246c181832509560a5c61f82b1189610a421540a7989a0ebc0d1841d1a56081a022c333008a22a201cc023109a23640268831009e232c01e8e6f0dae01b436481090a7e31546f7801b0e8623dc64780a708a611dc01c84231a56073c13981e70bde19646ae8c4d06be0b7c56281e918c9029e011884d014e147435f85230afe1c1406d825d0e8e22a2053c4ed0d05013e03688bb0d920d3c3858023109a119433e808711ca029c02780bb01c203a431388d30c960812074cdef0d92008c426806d11ee26646f8853b043a10ac58185df104e34ac17c8c4c817737bc011884d06be08dc055823918fa23dc6f88de70a7635bc490824b1a55013e3a5804e814f22ec1a78023109a1ab419988a912ce1c141ee8b5116ce12b465f813d0f1e31f43d188f7133212a464b886705fe2ad4005822514e1021e0728113160a0cd419b8459014e1f0c57180310eb1013e36b859b0a5e117464e827c809b0fe446c404587ba2552011c00910260114026804f1176299c44a8023106225c408e804f807e21fc2d68009102600fc43f804f12060d3c0788b18809f008c418808710fe0114026804f1176299c00480ad81d6204a043c11d009f0024409806d11b21584027803f10fe0024409806d11b20fec0268bf30dae0a0c47f8924809f0114004881300da236437f80231062158438c89250c06120a004c19d008a0e5401f800912062c644b388bb000e2254195804d067a079c2e7802310620024481803f1176001c44a8d1b06560cf449380cd1a86098c47b8d6b03e635bc3e8404d809a204c0ce804f120601344098009808a008c418803f1176021c44a8009105a2362004c8bb008a021c44a810f05de2394074800880bf1d2c482404f8e2a0134409804f10fe0e2c18b886713f62c0a027c0231062098c02f803f117601344098007112a0cac19f8023106201344098659007e22ec57c890511ee034446c888b1196033405d804507ba001c44a832b071a0cf468d81e70e221ba4027807712fe19ac68b83d080ef199c03b821a809f01141ee8705009a204c1c682790e96095c027898f050a365c0c2404d815a01340118831138e22ec0cc840112060d1c1be8895077a2414078c82f032503ae0618312815b013448180231062358443f404d804620c402680ad033234040268905008a02b40118831033201b446c803f10fe03cc37f83a5124a18dc152865510ce0d2c0f38917044213a447b895b16c62a9c36c866511ca0c1c2c040ad920a03ac022404d815a00fc43f804d004620c40cc837d106e2252056c04d004620c445d838710fe0ce4022808701e22252026c0f7009a236402280ad1176021c44a8023106203ac482804301e330140ac855509c503ae45d894513f9010e1348042809b011405688bb072a008c418856107b20d1c771887f06722fe2022c023106201341fd8045028221fc0758895000e0e044098d610672240c4828bfb07c61b6c1f98119055a0b02075c14110fe013445480231062046c0a0887f1152008c4188bb1115205940788813028221fc45486a1008a04b448283c701d62394272852d03c236fc429895f142104b602680e91025046e1c6812c808b0134022889501ae013400388130046040c4184045809a011445480f1009a008c418815d0186204c1c6811b01b6057c3a58a111209057e02680f102ba008c41880c3102625e41c68279162a046a0aec8a906660cfa078c14101e221fa0acc7190df615920a0c9c7009904e66ef8866825b2ec440940f191b2008c418882d004620c4454804d112a001c4098bb101af2a8c43f404d9176008c06b80f1009a2252078c03f01e221fa06bc8bb115203cc481803f10fe098c1a3837d01ad03ce01f887f0ac22364036898b102503b636d8904815317644f5402381e6008c022c9c710fd008e02289030046204c2b788d90196011448180a91152021c18940a98046204c022814112050116054804506522d22022c89311b20114385874f0ac501160548023102603b446c806d117604b443f80cb02720ca402241398e362fe44498902825b008c40980ed11b201b408e40ed81da03ce45d803f01e621fa076c0a90046204c2b78903025a22a4194834707ba1c140c3887f01da)))) (q (q (q (ReplayFast.packedGroup 6 0x22a2016cc47008a1a7452580130059023621f8539135e0232073c71d01ce218203ec07d04ed0496273812482e71394295416983061f7400541658dea27d20b1c1eb065e0cf20afc71b0e9d05764e1809a825b04b428241598c4207b412081fe82a307d443d4145889626f20a0c023109904de0478101001504b6013821312ad049635d810101ee255a08ec08f0696009c4ab411b89e6000a074c0e9069101fe03f886682330854433411385620a02087cdb310cd043675c88668203169c43340f78c92219a079c2b1045903c643c886681d7216c43340e9856208c2054c0a910cd037e080886681ab072c43340cf87ee219a064c2b10af502f64a488668177281443340b98f8e219a055ca4910cd029e5bb886681372df4433409196ae219a047c9c110cd019e0338866810f0b2c43340858632219a03ac2a510cd01c6158868080d319c4433404b856219fa022c2a110cd0106158807080770b4c43340358cf2219a016c2d110cd009e1128866803708a443340138642219a001c8d90026000c00d89031026008c426804d11763b444828027153a219c15a8b990ff20a4c5578d331a361f143d081670eae12841ea87930f5a1fd4347802d035a01d40448085012200ec0f381e90fee010416186591c562254364806f062a00d4463845b0c2211e44654041856e247c14e403b84ea09b415e861b0156074c127402d9a3634cc557829317323c245ad80bd02a20b8c3fb82bc804f008c42688f713320c7c4338e27112a1b244d688a9004e20c417f83ef0076002c32c822500d200b4683402792462d6c05e802680770bfc1f7800b0aae159c265401b8036013445d40279a36075200dc9031026008c426801b004e00ec47b402d884610a4016804b119500ee6b7853b1c061c545848d131a3611bc5e885df08621e043b485af054601041848274804f315c0bf84dc8037008c42686250c42089a001c8d90062006c00988130006011404388670046213401d84dd07f616f438c8bf30dae021c4338023056a21341a78aa7106215742b8834b0952079c2ea8691118a23fc15482a70f1e136450e87a30c0e13e427b8611003a09bc04783af07421cd42018161032e009c3af8d2a811f1d1428c8124810f1c2c011884d056208646ba834711760dfc2de88950e321b245f986d70b4e18540518a9d069623dc0f38ab311961f7447284db154a2c942928911003a021c45483ef1062068448685af18f2178c40c863d0c7e1ac438687d7099e03541a8889a810f0ccc1d880d50a2d000e46c801b0026204c011884d0cb2021c15882190cee303c5d486fd1aea22ec00189050dae1c2464888630695021e04388bb00260132043c8670cb2236400d80131026008c42682b5010e23dc4cc8003094607e448286d704de09d449685e7046e00bc2df84230852389c46588951c9222a44ad834b046213c4369853308ba19fc25d8490810f219c0118013102621344b6861f007722a4713803a8063006c009881311b235d445d8031036a241201dc371112900c636b8c15004621346ba88bb0b7a05642b486590aca1554418866f0c8e1ee46d3899900621cec15a81f911ca15fc55288a3104a09bc067823d1129006e01d801b0bba004c46c804d1176000c48289610cb22e6c5b1404d9aea204a01dc013102600ec022cd75117500ee009881309ba006c2ee803b07f62fcc011884d0c3623642e084410c62004c4098bbb001e290422988a910ce169c0268a2d1196011443388d90b7a1c2c1d789db074a2814152829f00161f6c67b84a9028a12e47508492809b22a443385a70b7a008c42688e50db201141d783a5140a078c741800a808b298419a83370eba0b3201dc8d9180a305c00188ba80371b14011884d0c36004c40988f71aea22ec00d88950076011460b83bd14c237fc24a8a1501b61544472857f08a614c428f40458046213400788a91aea22ec02288310136219c1a581e706d901166ba88bb004621340d08aaf18ad00ee01188f705f6291c1468c110b720ad4553883080631b644f0401b8902004e46c806d1176006c4818013008a013460188f70046213403688bb021200c4433897d180a0bbc01d846d1152026c418404d80462134362861b0b82013444a8b9b014d0116011884d11b2004c03688bb0036240c37f8a7b143e22a2009c01b1206008c42688d9009a2254364801311ee26646f880450d721aec35986e50dfe29ec4548333172e277c1e38a11006e08dc1648ab901b61f0c472845b1696232c33e88df0e5a183a022c34b0046213446c801b1206013444a86c90026266447b8df103ce029c2df86ab011e011436e865911ca209404340a7804621346f8806d117617942f18429085e19644fe8719008a241460286af09be045c4138849189a0b7c6328c89058d023e0f38023109a236400d8903009a22543648013133223dc6f886bf09b2011432c88251656021c47284eb1b4e013c62683af011e037c5298905074a2e5c454408f8e2e240a022c06d1176008c42689fd0e32241460281171bde13e44138d2b18a60112009c8d90036240c026889500da22ec647824700260d2c4a88e83192223944b682ef0e31004e011884d0dae1b7448288e500260c02027c0371869006e46c801b112a01360368aa3117500e61eb88e880372364011884d007200c4433804d0036) (ReplayFast.packedGroup 6 0x15fc0ee8225044609540d1820711b2044c0ed420791b2081c0f541e9825a01ec02f81e8830b117c0c288d906660d6c4168237107201bc30541e994f607a20edc8a9066606140ed835b19de20b411b84531072298430741db91520ccc422893710ed06de05281da80f7008c03d419d883610640db8a3680f7240c0a0807b063e23da03dc14100f604b402f819d02f60a84136824d10fe07cc67842a1825a017c03d819d02f621fc47b812d00f6067402f81c3045e1cbc07481fd10f5067647b812d00be06741508895123221fc15980028543017c117872f0b6e10720cec8f7025a225413a8083038e0ebc31083fb0d9222a41998c3714de31946228c4c82f3000c43f407b902604b403d807d1129041e0fc86210cc63422074c179083901ee4818141033a01ec40988f7054235ac29b812d12f20d3c02f887f056603a4504822f03ba041a150c003054101ee0ce881311ee188409682751ada0d3c029887f01d201ea0ebc21d043214244db419d825a0674409805f12f20e240eb42b384621a142af855300de0ac628484a88543066447b429d8006067647b81410333246443f4177849a0e9203ec05f12f20e0c0e1841a80f725e429b8a0900f601f40bb810682ab0844150412d828204b417b81b4825b22ec0da812d053a23dc0ce881303322abc202840106120c441d782b1115209340808091074e02ec3ed815485631bb46e984010e1e0ed432d867a825b06d42b08903036a14dc47b80550c420b6c096418f831e0eec20042ad93ce21b2154c1eb11010a9e11080ba854b1aec13d42a383fa2afa150c12101010a7e0fe86210852350214ec299046607c207bc24d01ed0a6627981b4808b09340224291844215ca11ec2210121075e210841b04561cba0d7c23d083a08bc39741918ab2075a021c8fd01861a840218bcb157e2b2448e81ae82a7071c4db408b82a6022c0c8412788fe049c0b081bd14d901f629c807c842734ac139821318c90a3e1268231074a08f41c9821c8517134441442858d9203941af417b838603b40bd422d837e020208fc005027e25dc067811f0366141421c8326842309341168210824309344ee812084cf1c646fd826704ad084609e83a68023186c120821100220a1422b85fd0d5a172466242858f861f24653878b01dd0a0e0e180ed136d08560cd895281c3213c14180dd03ce07f41a5888081bb00f406e80e101ca09c410a842d1a550a0e07288e709ca036c46681590a5505ce42786211bce00dc0b98b9b04e105ce07280db06ae090416487c311ce05cc22d8df911990176264805c83b7077411e41d3955e0502025c647009505f610e85090432074c307412182420e920b4c17d02d1009e0ce89030506009c48181bb18461582013c90303760ebc1de802305060a2c41d86b50dfe364c1d2834b03b615840d08aaf004e15ac03a828485170a0c1d78b171c4e204c0dd834b05021bfc1d281db1b26009c048856b050b1f6c25442839ce206ea140c14103322aba13eced50281005600a85e70bca18ec336427b83ba029411f427983ba029415c40f781da03da13bc84f00de225a13ac22b04520202136c0ed038608f2132c801100a28f440442618bae1afa02ec66500ba109c25b424b8a66118a122c72b068103de11089b6808b011407b8143075500ce12682210489007615d8969006600745d9418982e623cc0c485590495097629181890495033e09f80ce812f1afc04b83a684af06f4254414f829e15e20b0c161106109562b48830836306c4418406780ce20c20dfc1bf106106e60dc883084a315b4418424f8ae220c20a1c143106104f609e8830827f04fc418424b8e361682122c745120908fe39d8904847b1cfc48242318e822412117c59d120908b61f8890484570f9c482422987ca2412113c7311209089639b890484471ce4482422187da241210ec6d71209086e381890484331c044824019923a006210ac62505b907be36a81ee801b0e0c0064213879a09920b5c03f067103d600280f480af19bc0b54047808e015a106c6cb0a95082e36885f8805b0b64016418b8706062a104c6a30aa1081e01188e2840b2ca40a040b38e0e02ca07fc38101fd07164c381c483ff17444fb41ed8df607b20eac5d103a907ee36e87dc83ef008c59e41f3804612320f8c1bb116107be072827a83db19bc22341eb806221fa0f4c71904ce1592023c0470782141c22f40938d42024a0f1c0cd171505ee1bd820902f60dca0f0cbe106822a3414587ce83bf346c6b78dd3048902ce03a80b283bb166c48241d98186032c04e41d78f721c6204ac095024d03a61c480e883ab01a408641d38f1e195a0e5cc0505f507064738269112d06f62ae883083770fec0dac00300a906ce2ad8830835b270c1c18ea5119106ae1958223126906a648589290dba117a0d1c86d048635cc19e419f885210bc2188c0a8327170c32e85e280a7000c43f803f00a505be44a82ef11c900060b7800103261c8459a419d807e21fa029c87f1206014c46c4193847e37a434586a5052a1ca20c3c6a10d9e21b20c2c6a1185d060e147889481eb03d4148410b891e125c0858d8283032e0c1d5417f83d608e44d18c530ffd05f6221880282d31b740b4415b878218a4647881b1486056a0a2caaf0d2605120bcc1c1106104b61a581e7025a108c50941758fce)) (q (ReplayFast.packedGroup 6 0x5940cf40bf8032204c07888a8814313cc0bc4081810205e204fc09f1129005e00b8178813f13cc14e409d91ee24640a0408f80c2240a040c08f11ed01e611c833501dd01b619880bf0681018657c801480a70184036870b00a501b6481806d04a9005e00b88f680db018446c806d010201e403088f7102603140a082a3055101e6030800300f202062bb887e80f3050403082a911ee01e44bc801901a205d4561809b112901e603081b480db000c030c01515f20bda02bc35f06b20cdc167404f8a8a097428e401980ae013c00c82f70005013e02b8019000613cc47b814103f207dc00a8027120622ec03c8813009e02040cd806d1806005447b8141102609a4030808391ca062446540819ce2000a03cc015004e22ec6ba801880db23dc0fc819b002a35a40608621191224bc4bd86650f9e2f740e78a850476349202ec135068d00be2108419037e0f6a00cc87f003200bc47b81491025006647b8d5f0032005401388bb11ee240c0a0805d00da232c14f856111b101b6602818a80bb050409688f68033006443f404d82d6205200fc16b1025006601788f70406005436181f70282007c02e893b1a86058c3548343032603340f187590b060062017c87f11ee357c0a0802f00630954481402f91ee18841018c890062240c409809d0196083c017404b8d860cac0bf8a6503a100c602588f7147a1884101803108fe22a4587889507060f5c4e98a2f082d012e47b82030096240c40981d90685012e47b8203002a25ec2118a3d04c6042403c803108fe22541c189030c6222a437f87cd07ae21ac11a88e5082e04f424482ed0102232c750809f00d900c600a8027117500be06581e0802b23dc018801500960324099804d028204fc55884c7033616ac2bf89ad0182300c3108003115213cc12681c702ee04841d38125020202ec147810b00ea002c3ed83470696028c14d84a90822104c0f38087010612ac05080610bca00bc6ac823904e104fe00a81331806050402580150266000c09f88a9001e04740a38113843608640894147843a1afc2ea81438366044a09fc24d038e0e9c09f8136826b0e1c426404d8266013400a407b915201ec46c411384a212a2083c1070026044c3974133819223dc0a089e710fd04b60fe8e0a80f307f431089f100f104460e38417037e055206cc62104c62ed407081108193032448180d900050326064890301b3012c00a8bf914f609fa047c1fd011d0326064887f11ee05040fe808f11b10326481801514f62fe4133804b8096015e47b831f0281012e0a082630192036410e80150062240c0018bf914f61c642ac804b124a05ec4db823f045608a42cf84e500ae098412f40dd836208b2064c87f0192037447b411f947a22a2064c01501b208745fc8a7b028228f4454804b02a500ce2cf80c90065044e13a81b10835041e20c8421037e09d206fcb530d361dd206ec141020e240a06cc01511ee05040fc80d904b2240a06ccbf914f61c6432c8b62803f2b5c00f406d8932092c24940158046050401880d9002a384445d401781960a8a00ac0d90212005c53d870b006223dc45d806d03e2008406f8e710ad603b400a88a9020208f41538221001612a40a38d92802b069c6048bff18460ea43b283af17361f043f6801481b300c445d80d91daa005c73881b481b322ec00b8a7b006223dc14c81f101b218842b58e711026389c08e88951c4a22a413f834b0216079c2f284230ab2332c28280a71196089c234890881b322ec010803081671424059408f81a22afa00bc84d002e240a00ac621034e0304036808f01b2087c00a40d9807a12d40e7408f8c422ff44cd877514d22cac61585e30eb21a7c35581350739005e00b88bb006223dc084831f0042037c1a580ed03ce023c0d3862114ba196c33084050802316c68d830917a2355c4b4408f8696079c0d3803d039e045411b80db0fd10186310803d01ba045200bc141002e240a022c26f196e0ffa00bc813008a22ec0da88f7063e2d24126833b09e600c40808125068e023c09081370146047c3fd81a10102020c61183af074e04cc3ed8b8702ae029c00b84ab01b201843b88782808b22ec0da803111ee011401888f713ce0c7c089807b10de344c6b78dd31a362ff45128968822706846118d1b1ade10146898dd3061225a40b68b8702ae005c0ef407b8442093411e83a704a2050c2544045871e01ec022803f100901ee0cc886d0fce2212022c1130c420b6c03d804482270ab46118d6f1ba6344c68d818f1441011631082db008a08440aa806702c204fc77287e0821716fc2e0821d0d7d01ee0dc81548063008c085807b025a15840c280310225061602f841b033a16dc1184113825a017c0e382750392042c21081c3025a004c47b81a31ad621fa085c023025a044c1c1807b10261584096805f00f6070c0c2812d00be01ec53d826d0b6616c40e181b70c62118c085820503d5012e38c8dfb0095044e44a812d022601ec02f88f70ac2081c0c2c1d70ac9044e03d8561022600c41c8411380f629ec096805f0ac210240e388f7071207a40ed81130aaa14c413d8a330346081c158411383d204b41c481c7034604b413a805f03b6071422f807b0c6a07a41c48561038e0ebc47b8207043a044c302868504aa061445441db83d204b41c4807b00be15840e383af11ee) (ReplayFast.packedGroup 6 0x5044658847004a2b5c0fa814b037a093c4d184a901a618dc024842512421f3c3c38078809313dc014c4d90271009636e801d027e006c024800a803b04cc38c8009022e01ac01484bd089a043c0128411082a2834397400d912a09a44728ed1001a009c08b801d02d221fc195804b08460134035404b908e012a026c1e70fa6204a006c0270012045c09080bf023a042c08a800b03ce108c0268069097a2c9406c800d111901a601381210216045408b80bf001604740f38423009a01a4563828680d30454004811703f6015e25e80d8809b0134403886d01960912026c04d050e21f4056404d8dba01262768138807f00240da403b801a0072016c0090005009e00488d880432be4026401f815a0a1c07381c0803b1b7408b80ff08ba0bf40804009804e002400f802d018a04d2004c0550076007401383830012007c36f8021121203d40d6800b04b636c4019c05310fd00b636f8172804f02d400f801d006600b4013898b08be249408b809d02f900b60168054807704b400f402d803e055c00f8561005a008400e80331aea014c1434033803e04cc08b8992805b0fec1ca864d003e00b40b78ee2805b13940194021803e01c4010801900a9008600f80210032041c0c3802d04861eac19f889505ca22a2016c56b0ab2050c099807f022e043400e802d12ae00cc00587fb014e12a439783db0816103c03a803b03020252019c1170dba256a010c01910fd007e00f804900423b4400e807d1da2008401f8033003e014e08f81408067070c00e80570706087408b8053049a0a444e580f900660e9201fc903004200740ae8b4880430084051801e8043240c00f833b1da2008402a403580be09340e381ae80432d241fd821d022e0e5412681c701761934086809a8013002400ec021007e22ec0b5815700390086010801d0dbe023c010814d003b204c00e801f01ce240a00ec01f004205ac05c803500d205ac0898485003a0082089c21b095102e64818117021a1b7c6b080b902261afa05cc4e712ae02e4054c25b027e02a4254416b9da2204c0ba856102d639c20bac0211da21b7c0a6808f811e0274254817389ce04e20a6c87f026b04cc0a68135003901c609980710172096c09f80a9090a26a2038c1170286043436f89570271008605a807100421582096c0ff024a04b46664021804222540b6802302ae13ec43f415782662fe40ab402180320082083cbf900fd00860108bfb00fd01c60388902816b3b4405a856081fb22540a08b0f10fd03ee0a8887e816b3b4444a82690266045c4c988e4815b0a2440340718e1601c2051c16d1129020e02f80ad020d01c644a8083003e0594038409b92ae22a412686be80e3007c768811701fa026c5638b0f01f608044008861024202d4051800b00e206a2059c06b00d212a204dc3fb015a26b4454864d038e02cc1288b328107012400f40718242045c08e809b0c8e020c038416d961e05020b4ce6f028105960f38ac682b709ac49d4159912a06ac454404b828222544658813007a3684025400d82d2003200ec81b0019005600a801c82af00540c8415583aa00320a9c1cb0019053e0f6800c805b00b4006414d82b600320a4ce6d00190236046800c8037006c006414793de0032055c0ab0019050e5f5800c80ff01fc006410d821a003208cc119001904fe16c800c827b36fc006410f821e003209cc1cd001904de146800c826b094c0064133848e0032096c1ff0019049621d800c824318a4006411d8b9e003208bcc8f0019045646a800c821722b40064101918e003207fc627001903f6453800c817b02f400640ef988e003206ac0d500190386432800c81b30d9c00640c9829a0032031c063001902e605c800c818b25b400640bf95e6003205aca43001901a6034800c813b19bc006409b8bda0032048c443001900d601a800c811f19d40064083888a0032036c5e9001901ae2f7800c80c31744006405d887e0032029c4e710b9011e00680ff0702011a013c9c50019007e481887f001a323c57c821d135a22a412689590695006662b800c802f017441c40158bba0036006801515f2009a006c06d1176014c00f88f70032035c035800d01e20182006c0d7001a118c47b8007002a006400b8af9109e05d404d818d0121005e47b82af13ce239a006c0150d86005c47b85071aca1f34230817508ca0032035c01f00a6035c47b801902ba01860ba814080af001c1c1852d0fb203f407a806b0c2d014e44a809d003e014c00a801900ae21c44438269116613942968505097a01844e88bf504fd0186272852d0a0a12f404780530032053c2a48aab026d015e4b9801f80ae023c029801f0029015e45d80d7002e2364409814100ae21fc03088950482020c04fcb9b039d020e029801511ee09a40ac40618032018408e8895002a1b0c02988f7022e09a4047819b007a045406d8a85016a0304310801911ca084c36e8da31bf215fc63b4061912a014c00a826900a6020c00a405780a6005436188f7011e005c00c806111b6205445e88971102066c09c884f022e188406080d9016a05cc69580e100ad024602989530029023e00b88d91ce2023a040c091028501b646c801789e606d427981410102027c2798141011e005c08d80bf002a1bcc36188f700a613cc0a08621037605e40f9832d00da0d0427a814b09ee))) (q (q (ReplayFast.packedGroup 6 0x4e0048011014209ac0124011800a002476884f30006050c011887f0c66013412781bd0952018406c400991b2002400880030036232a008c01310fe000c0088e70802b000c465401399e6002400a80128037001400184611aca0e0c24488e4802b0014001838308c2359457c88cd0912239a009c87f0026008400280230d96000c45c801b002a2be440a884f11ce07d422a85871afa016c25f868b0d0e132407140158046002427286e104a206cc00e84a9109e28f407088aa80270014011800910fe000c48186331026050445c8d61002a001423084e50dc209440d9804f017a004c281806c802b0014365800315f22334473844f007a115476e8d7d12a6335431b8ae90d160654264801480372334073880c80132364004887f0046028c0028003124a18cc44a816501a900460a08e7b102500260118009000a042443f8af9112e213c13482410125002601180090006004457c88cd102a33744274011800a20e44368873100a01bc5588d030d162ab2004c005000622e443f8009119a225c40a8277109e05fc532868b166a32e41208ac50e42079423a4009872221fc44a80090022021406e815f01d60562008c1ab1152057c017400981ce006a001c01100060024602818b002200a40048071014607aa008c0030056000c0088009003e01a400f887f009a00141c18007001204cc23f88d9004e23942c384db1866083406d87e311520f5c43588bf06dd007e1c180070012017429c81470ab20464002800900ba04cc0198d1d00710046001801f001201a40848041000a1b14232889510fe09a40a081f50022268a020c0050d8a0424004846507f601fc0b7887f112a050446c85070c3601bc007868b000200445f0808a803f002400f802d81fa041a001c0090006054a014c5610011000e01680290006055c0044029805a00a4001402d801200b401fc04b020e050407d88128077239443f88d91026032c552402d8052204c016819b10fe23640a080c1008500b6004887f005a23642608140805b23640658143037a093c52a84fd03ce108c009806a805300240a488e510260854738401f8292060a004c903001200ac0168009803e002446c807902f1007e00f8535019200a200fc01f120500de00281c301da0934474401f803e00ac00f802d801200b40268178805b051c02e87150cb201ac0f38afd10fd00ae0468002803f240c002802b003e23d44098aa30012066c1fd89ad1a0623944a98589000a066c44a814100de03940608dff1bce0bac06f402b920600a64b18008803f240c0a480030012052443f8d7f15ed0026004801f0466000a00fc903001221fc449823311b100260048d75003d009e2998942803f00244818075003e001401383830282098c23f88d900ba14e43f28d1d036604ec095813100720944536805100820582013c8d9006611fc02e85390292332c3f281b309d2094425480591bc604a4028828a803f236402e8539028e04f412881b309d202ac05940098012046c004801780ea240a004c00911b1002e00286c50c3629940bf824100de2cd465c8a5b01322b143ae8037034a353c139400980122a8c0a489c70676005c1a581e704a206cc002861b112a0904037889b190612a440988e50c6e09a40f78589042d002601180090016240a006c24d0019002e005887f003b15f457b87150e22200405b80c700ed00360028235020a0192005c251036626b445483d7014d00260028023001220544408897109e0cac12082850292239a004c02307f6002c0048149001a039c403801b961e2002006c00510da201441c8877001e090403780e503de379c6ff858905d62d4a005c023072201741fd800d135a002c09f864d01dd002e4d6800b10122be40e38080801700144d6814904a206cc25481550016033c442883d04862284120828480270184254400d800a21b441c800f10de0524143824d02220214009828a8013052400f4005805a00240da800d0076001436f887f004e034401484f8800b00ec006801b007e00cc006801b007600ac23f8255000a093c0558143001a0e0c0048117003a01ac29e884b089900ae01f8033005500fe09986df0012045c3e683d7012d00ae1c180f11192019c0288126803700fc043803b001a00ac00d80091026236402384c101ad011e02386df107204e426c8df28037204c00481bd049e0014054801a800b093c0de814300ae01fc36f8009000a12a4226813900c602bc0588bdf1ca60584300804880372364005801b0952018c211887f019613f2015c00d0076011c00486df0056024407f8133011e1e6c0de839881231b7c0798139020213bc062408f801a00ec01580ff022e21fc0a0800b147a0244454806d12660312015c12501fe095436f8009022e050c0838115020206f4211813f005612a409c80cf09b213b427b88d1113e1bcc091408790fe009c03cc8eb102501d6449887e801b003401d8075112a00240b6817880eb00240da8071980a01fa01dc02d001200ec0da40578012045c02b8114801b00fc016800d00760024034c87f009a012e5fc804a809b2b5c46c404b826637ec09b82568077240c43f8893004d003600481b50012000c768800d004e21fc56b81bd01890096409814103ea1f4a006ced1001a225413488e5004e00ec012887e8093021c0a740258dba09a408486c307f6) (ReplayFast.packedGroup 4 0x1aac1248230800f002c00381408017000c000800900be050400680ed10fe002c2bb800f1196204c06181031506063401a400f800a098c230815112762034132880f0d5a03dc13c868504162042005c00510fe002400681c3000600040a0826300be232c4098633001e014c12681b70015003e00281c300be03a4181872f052e08bc0f3823101aa17ca006c00100120504131839110fe056c041400b81da070c006400980022be40a98902800f0004409800701f60004018400780e2240a000c005000e00045fc81070266000c004800b0706070c141887f0282232c342893b0d5a2a2410588e48017001c000802c8013001c000803e800f0004004800b000e0e0c48189ad006e22a2005c0090002002c43f800507f6050444a892700de32e459a800f02c6350c066817105d61d743db83d2801721fc002810900060fec44a8141119605a40078cb900de090459a82eb02e201cc5a984cd0b5d0026004887f1206039c4094009802e002443f894f120500260008009120626b403d4009912a21fc0a0800b1025000600480110142004c00080050706000c465848900a61f344724001800a042405086cb00060fec56b8895004622e40008140802700140048ed10022028409984f30026008c00a814100a6204c01d83d7019629ac37080db00c9)) (q (ReplayFast.packedGroup 3 0x22541bf8e2b01da079c022400f800a0c2c30d83ff02ce01bc120869304e6022410b400b80060064005827d0001002e73889030006050400080050c361b1400c8aaf032e346c6998d1305262e640a28d0500161c42006c1bb0001002600081bb102600040048281000d002611980091025002e00286a50dda0a5452640098002069c0e980068003000445d40078032000e02a800180022a8c0018895000a050412080150002027c40940039aea00060008009000e01f400080070012001402f800308c2232c0a08895000a09040378685001623940ee80a50a620a9428e400b800a18643628455025e08241ad82ab075e) (ReplayFast.packedGroup 0 0x34005856100023b440038903000a00240a0830b0c36000c5578d33001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478454 : (runProg 6 (evenMask 217) (s2478454,get4 s2478454 0) p2478454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h60 h64 h74 h89 h94 h110 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u142 := (R Z3452 u207 207)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478454 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3940,(R u1 Z5 1),(R u1 Z5 1)⟩,Z881,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2627⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4032,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1008,Z1848,(R Z2803 u120 120)⟩,⟨⟨Z535,Z4161,Z535,Z535⟩,Z1177,(R u110 Z2148 110),(R u121 Z3142 121)⟩,⟨(R u71 Z742 71),Z1425,Z2383,Z3413⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3964,(R u65 Z62 65),(R u65 Z62 65)⟩,Z905,(R Z1658 u94 94),(R u60 Z2662 60)⟩,⟨⟨Z386,Z4057,Z386,Z386⟩,Z1054,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2921 57)⟩,⟨Z589,Z1222,Z2219,Z3231⟩,⟨Z774,Z1487,(R Z2432 u103 103),Z3501⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3987,(R Z163 u3 3),(R Z163 u3 3)⟩,Z926,Z1753,(R u37 Z2712 37)⟩,⟨⟨Z451,Z4105,Z451,Z451⟩,(R Z1099 u150 150),(R u101 Z1938 101),Z2999⟩,⟨Z632,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3261⟩,⟨Z800,Z1563,(R u57 Z2490 57),Z3641⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4010,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z966 u67 67),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2770⟩,⟨⟨Z499,Z4141,Z499,Z499⟩,(R u7 Z1139 7),(R u57 Z2076 57),(R u121 Z3041 121)⟩,⟨(R (R Z699 u74 74) u94 94),(R (R Z1366 u28 28) u155 155),(R u110 Z2367 110),Z3325⟩,⟨(R u65 Z853 65),Z1585,(R (R Z2562 u58 58) u178 178),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3944,(R u65 Z31 65),(R u65 Z31 65)⟩,Z887,Z1638,Z2643⟩,⟨⟨(R u7 Z339 7),Z4038,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1018,Z1860,Z2821⟩,⟨Z546,Z1187,Z2185,(R u121 Z3150 121)⟩,⟨(R u71 Z749 71),Z1432,Z2389,Z3427⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3972,(R u65 Z68 65),(R u65 Z68 65)⟩,Z909,Z1726,Z2677⟩,⟨⟨(R u1 Z398 1),(R (R Z4061 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1067,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2925 57)⟩,⟨(R Z594 u74 74),(R Z1233 u120 120),Z2250,(R (R Z3235 u64 64) u191 191)⟩,⟨Z778,(R Z1497 u94 94),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3521⟩⟩,⟨⟨⟨Z181,Z3993,Z181,Z181⟩,(R Z938 u3 3),Z1758,(R u101 Z2732 101)⟩,⟨⟨Z455,Z4109,Z455,Z455⟩,Z1105,Z2022,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z647 u69 69),(R (R (R Z1338 u74 74) u89 89) u122 122),(R u110 (R u101 Z2311 101) 110),Z3294⟩,⟨Z804,Z1568,(R u57 Z2503 57),Z3651⟩⟩,⟨⟨⟨Z290,Z4015,Z290,Z290⟩,Z982,Z1822,(R Z2774 u56 56)⟩,⟨⟨Z509,Z4146,Z509,Z509⟩,(R u7 Z1148 7),(R u121 Z2100 121),(R u57 Z3110 57)⟩,⟨(R u7 Z714 7),Z1384,(R u110 Z2371 110),Z3353⟩,⟨Z865,Z1590,(R Z2588 u122 122),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3952,(R u1 Z37 1),(R u1 Z37 1)⟩,Z894,Z1650,Z2647⟩,⟨⟨(R u7 Z343 7),Z4044,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1022,Z1866,Z2843⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1199,(R (R Z2194 u44 44) u171 171),(R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨Z762,(R Z1444 u124 124),(R Z2404 u39 39),Z3446⟩⟩,⟨⟨⟨Z155,(R (R Z3976 u56 56) u120 120),Z155,Z155⟩,Z913,Z1732,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u65 Z431 65),Z4070,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1076,(R u37 Z1909 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z598 u74 74),(R u57 Z1245 57),Z2256,Z3244⟩,⟨Z787,Z1554,(R u110 Z2462 110),Z3545⟩⟩,⟨⟨⟨Z185,Z3998,Z185,Z185⟩,Z945,(R Z1763 u97 97),(R u101 Z2740 101)⟩,⟨⟨Z459,Z4132,Z459,Z459⟩,(R Z1124 u94 94),(R (R Z2035 u39 39) u56 56),(R u57 Z3013 57)⟩,⟨Z663,Z1352,(R u101 Z2322 101),(R (R Z3315 u120 120) u124 124)⟩,⟨(R u1 Z821 1),Z1574,(R u121 Z2519 121),Z3668⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4019,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z994 u28 28) u148 148),Z1837,Z2786⟩,⟨⟨(R Z519 u3 3),Z4151,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u71 Z1163 71),(R Z2112 u97 97),(R u57 Z3117 57)⟩,⟨(R u7 Z722 7),(R Z1389 u89 89),(R u110 Z2375 110),Z3376⟩,⟨Z871,Z1595,(R Z2593 u122 122),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3960,(R u1 Z41 1),(R u1 Z41 1)⟩,Z901,(R Z1654 u94 94),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z366 71),Z4049,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1046 u5 5),Z1870,(R (R Z2856 u103 103) u120 120)⟩,⟨Z577,Z1210,Z2207,(R (R Z3206 u94 94) u122 122)⟩,⟨Z770,(R (R Z1469 u30 30) u157 157),Z2411,Z3489⟩⟩,⟨⟨⟨Z159,Z3981,Z159,Z159⟩,Z919,Z1749,(R u37 Z2703 37)⟩,⟨⟨Z444,Z4074,Z444,Z444⟩,Z1088,(R u110 (R u101 Z1933 101) 110),(R u121 Z2939 121)⟩,⟨(R Z625 u5 5),(R u57 Z1253 57),Z2264,Z3257⟩,⟨Z795,Z1558,(R u110 Z2473 110),Z3610⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4002,(R Z190 u67 67),(R Z190 u67 67)⟩,Z954,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2753⟩,⟨⟨Z464,(R (R Z4136 u56 56) u120 120),Z464,Z464⟩,Z1129,Z2064,(R u121 Z3037 121)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z1362 u28 28) u155 155),(R u110 Z2361 110),Z3319⟩,⟨(R u65 Z840 65),Z1581,(R u121 Z2532 121),Z3696⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4027,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z999,(R (R Z1843 u44 44) u164 164),Z2798⟩,⟨⟨Z525,Z4156,Z525,Z525⟩,(R u71 Z1171 71),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨(R u71 Z733 71),(R Z1393 u89 89),(R u110 Z2379 110),Z3386⟩,⟨Z877,Z1604,(R Z2615 u179 179),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3941,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z882,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2636⟩,⟨⟨Z334,Z4033,Z334,Z334⟩,Z1009,Z1851,(R Z2805 u120 120)⟩,⟨⟨Z538,(R (R Z4163 u56 56) u120 120),Z538,Z538⟩,Z1182,(R u110 Z2154 110),(R u121 Z3143 121)⟩,⟨(R u71 Z745 71),Z1426,Z2385,Z3417⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3965,(R u65 Z64 65),(R u65 Z64 65)⟩,Z906,Z1712,Z2663⟩,⟨⟨Z387,Z4058,Z387,Z387⟩,Z1056,(R u101 Z1891 101),(R u57 Z2922 57)⟩,⟨Z591,Z1225,Z2220,(R (R Z3232 u64 64) u191 191)⟩,⟨Z775,(R (R Z1494 u89 89) u94 94),(R Z2434 u103 103),Z3503⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3990,(R Z164 u3 3),(R Z164 u3 3)⟩,Z928,Z1754,(R u37 Z2714 37)⟩,⟨⟨Z452,Z4106,Z452,Z452⟩,(R (R Z1100 u30 30) u150 150),(R u110 (R u101 Z1939 101) 110),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z635,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u110 (R u101 Z2304 101) 110),Z3262⟩,⟨Z801,Z1564,(R u57 Z2493 57),Z3644⟩⟩,⟨⟨⟨Z284,Z4011,Z284,Z284⟩,Z970,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2771⟩,⟨⟨Z500,Z4142,Z500,Z500⟩,(R u7 Z1143 7),(R u57 Z2080 57),(R Z3050 u124 124)⟩,⟨(R u7 Z707 7),Z1372,(R u110 Z2368 110),Z3327⟩,⟨(R u65 Z856 65),Z1586,(R (R Z2563 u58 58) u178 178),Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3945,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z889,Z1639,Z2644⟩,⟨⟨(R u7 Z340 7),Z4041,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1019,Z1861,Z2824⟩,⟨Z547,Z1193,Z2188,Z3158⟩,⟨(R u71 Z751 71),Z1434,Z2392,Z3430⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3973,(R u65 Z71 65),(R u65 Z71 65)⟩,Z910,Z1727,Z2683⟩,⟨⟨(R u1 Z401 1),Z4063,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1072 u69 69),Z1905,(R u57 Z2926 57)⟩,⟨(R Z595 u74 74),(R u57 Z1239 57),Z2251,(R (R Z3236 u64 64) u191 191)⟩,⟨Z779,(R (R Z1498 u89 89) u94 94),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3522⟩⟩,⟨⟨⟨Z182,Z3994,Z182,Z182⟩,(R Z940 u3 3),(R Z1759 u97 97),(R u101 Z2734 101)⟩,⟨⟨Z456,(R (R Z4110 u56 56) u120 120),Z456,Z456⟩,Z1108,Z2026,(R u57 Z3010 57)⟩,⟨(R Z649 u69 69),(R (R (R (R Z1339 u74 74) u89 89) u94 94) u122 122),(R u101 Z2313 101),Z3300⟩,⟨Z811,Z1569,(R u57 Z2506 57),Z3661⟩⟩,⟨⟨⟨Z291,Z4016,Z291,Z291⟩,Z989,Z1825,(R Z2776 u56 56)⟩,⟨⟨Z512,Z4147,Z512,Z512⟩,(R u7 Z1149 7),(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨(R u7 Z716 7),Z1386,(R u110 Z2372 110),Z3359⟩,⟨Z866,Z1591,(R Z2589 u122 122),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3956 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,Z895,Z1651,(R u60 Z2649 60)⟩,⟨⟨(R u7 Z344 7),Z4045,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1023,Z1867,Z2850⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1205 u56 56),(R (R Z2195 u44 44) u171 171),(R (R (R (R Z3183 u30 30) u46 46) u58 58) u190 190)⟩,⟨Z764,(R Z1445 u124 124),(R Z2406 u39 39),Z3469⟩⟩,⟨⟨⟨Z156,Z3978,Z156,Z156⟩,Z914,(R Z1734 u33 33),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z4071,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,Z1077,(R u37 Z1911 37),(R u121 Z2935 121)⟩,⟨Z599,(R u57 Z1248 57),Z2258,Z3246⟩,⟨Z790,Z1555,(R u110 Z2463 110),Z3550⟩⟩,⟨⟨⟨Z186,Z3999,Z186,Z186⟩,Z947,Z1765,(R u101 Z2742 101)⟩,⟨⟨Z460,Z4133,Z460,Z460⟩,(R Z1126 u94 94),Z2055,(R u57 Z3014 57)⟩,⟨(R (R Z674 u46 46) u142 142),Z1353,(R u110 Z2356 110),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u1 Z823 1),Z1577,(R u121 Z2523 121),Z3670⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4022,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z995 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),Z2788⟩,⟨⟨Z520,Z4152,Z520,Z520⟩,(R u71 Z1165 71),Z2117,(R u57 Z3118 57)⟩,⟨(R u7 Z723 7),(R Z1390 u89 89),(R u110 Z2376 110),Z3382⟩,⟨Z873,Z1597,Z2594,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3961,(R u1 Z43 1),(R u1 Z43 1)⟩,Z902,(R Z1655 u94 94),(R u60 Z2656 60)⟩,⟨⟨(R u71 Z368 71),Z4050,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1047 u5 5),(R u37 Z1875 37),(R (R Z2857 u103 103) u120 120)⟩,⟨Z579,Z1213,Z2209,Z3211⟩,⟨Z771,(R (R Z1470 u30 30) u157 157),Z2414,Z3493⟩⟩,⟨⟨⟨Z160,Z3982,Z160,Z160⟩,Z921,Z1750,(R u37 Z2706 37)⟩,⟨⟨Z446,(R (R Z4075 u56 56) u120 120),Z446,Z446⟩,Z1089,(R u101 Z1934 101),(R u121 Z2940 121)⟩,⟨Z626,Z1288,Z2267,Z3258⟩,⟨Z796,Z1559,(R u110 Z2475 110),Z3613⟩⟩,⟨⟨⟨Z264,Z4005,Z264,Z264⟩,Z958,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2758⟩,⟨⟨Z493,Z4138,Z493,Z493⟩,(R u7 Z1132 7),(R u57 Z2067 57),(R u121 Z3038 121)⟩,⟨Z680,(R (R Z1363 u28 28) u155 155),(R u110 Z2362 110),Z3321⟩,⟨(R u65 Z843 65),Z1582,(R Z2537 u97 97),Z3750⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4028,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1000,(R (R Z1844 u44 44) u164 164),Z2799⟩,⟨⟨Z526,Z4157,Z526,Z526⟩,(R u71 Z1172 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3136 121)⟩,⟨(R u71 Z736 71),Z1421,(R u110 Z2380 110),Z3388⟩,⟨Z878,Z1606,(R Z2616 u179 179),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3942,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2641⟩,⟨⟨(R u7 Z336 7),Z4034,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1015,Z1852,Z2806⟩,⟨⟨(R Z541 u67 67),(R (R Z4164 u56 56) u120 120),(R Z541 u67 67),(R Z541 u67 67)⟩,Z1183,(R (R Z2167 u74 74) u122 122),(R u121 Z3144 121)⟩,⟨(R u71 Z746 71),Z1428,Z2386,Z3424⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3968,(R u65 Z65 65),(R u65 Z65 65)⟩,Z907,Z1723,(R u60 Z2667 60)⟩,⟨⟨(R u1 Z389 1),Z4059,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1058,(R u101 Z1892 101),(R u57 Z2923 57)⟩,⟨Z592,(R Z1231 u120 120),Z2221,(R (R Z3233 u64 64) u191 191)⟩,⟨Z776,(R (R Z1495 u89 89) u94 94),Z2435,Z3505⟩⟩,⟨⟨⟨Z178,Z3991,Z178,Z178⟩,Z932,Z1755,(R u37 Z2716 37)⟩,⟨⟨Z453,Z4107,Z453,Z453⟩,(R (R Z1101 u30 30) u150 150),(R u110 (R u101 Z1940 101) 110),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z637,(R (R (R Z1336 u89 89) u94 94) u122 122),(R u110 (R u101 Z2307 101) 110),Z3263⟩,⟨Z802,Z1565,(R u57 Z2497 57),Z3645⟩⟩,⟨⟨⟨Z285,Z4012,Z285,Z285⟩,Z971,Z1818,Z2772⟩,⟨⟨Z503,(R (R Z4143 u56 56) u120 120),Z503,Z503⟩,(R u7 Z1145 7),(R u121 Z2093 121),Z3105⟩,⟨(R u7 Z710 7),Z1373,(R u110 Z2369 110),Z3328⟩,⟨(R Z859 u89 89),Z1588,(R (R Z2565 u58 58) u178 178),Z3767⟩⟩⟩,⟨⟨⟨⟨Z35,Z3948,Z35,Z35⟩,Z891,Z1641,Z2645⟩,⟨⟨(R u7 Z341 7),Z4042,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1020,Z1863,(R (R Z2829 u39 39) u56 56)⟩,⟨Z548,Z1194,(R (R Z2191 u44 44) u171 171),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z758,Z1437,Z2394,Z3443⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3974,(R Z87 u74 74),(R Z87 u74 74)⟩,Z911,Z1728,Z2689⟩,⟨⟨(R u65 Z424 65),Z4064,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1073 u69 69),(R u37 Z1906 37),(R u57 Z2927 57)⟩,⟨(R Z596 u74 74),(R u57 Z1242 57),Z2253,(R Z3237 u191 191)⟩,⟨Z780,(R Z1499 u89 89),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3524⟩⟩,⟨⟨⟨Z183,(R (R Z3995 u56 56) u120 120),Z183,Z183⟩,(R Z942 u3 3),(R Z1760 u97 97),(R u101 Z2736 101)⟩,⟨⟨Z457,Z4112,Z457,Z457⟩,Z1121,Z2029,(R u57 Z3011 57)⟩,⟨(R Z651 u69 69),(R (R (R Z1340 u74 74) u94 94) u122 122),(R u101 Z2317 101),Z3306⟩,⟨(R u1 Z814 1),Z1571,(R Z2511 u33 33),Z3663⟩⟩,⟨⟨⟨Z293,Z4017,Z293,Z293⟩,(R (R Z991 u28 28) u148 148),Z1831,(R Z2777 u56 56)⟩,⟨⟨(R Z514 u3 3),Z4148,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1158 71),(R u121 Z2106 121),(R u57 Z3112 57)⟩,⟨(R u7 Z719 7),Z1387,(R u110 Z2373 110),Z3372⟩,⟨Z868,Z1592,(R Z2591 u122 122),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3958,(R u1 Z39 1),(R u1 Z39 1)⟩,Z897,Z1652,Z2650⟩,⟨⟨(R u71 Z361 71),(R (R Z4046 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1028,Z1868,(R (R Z2853 u103 103) u120 120)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1206 u56 56),Z2197,(R (R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨Z765,Z1447,(R Z2408 u39 39),Z3471⟩⟩,⟨⟨⟨Z157,Z3979,Z157,Z157⟩,Z916,(R Z1735 u33 33),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z441,Z4072,Z441,Z441⟩,Z1080,(R u37 Z1915 37),(R u121 Z2936 121)⟩,⟨Z605,(R u57 Z1250 57),Z2260,Z3253⟩,⟨Z791,Z1556,(R u110 Z2464 110),Z3608⟩⟩,⟨⟨⟨Z187,Z4000,Z187,Z187⟩,Z948,Z1773,(R u101 Z2745 101)⟩,⟨⟨Z461,Z4134,Z461,Z461⟩,(R Z1127 u94 94),(R (R Z2058 u103 103) u120 120),(R u57 Z3015 57)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z1355,(R u110 Z2358 110),Z3317⟩,⟨(R u1 Z828 1),Z1579,(R u121 Z2525 121),Z3689⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4025,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z996 u28 28) u148 148),(R (R Z1840 u44 44) u164 164),Z2796⟩,⟨⟨Z522,Z4153,Z522,Z522⟩,(R u71 Z1167 71),Z2126,(R u57 Z3123 57)⟩,⟨(R u7 Z725 7),(R Z1391 u89 89),(R u110 Z2377 110),Z3384⟩,⟨Z875,Z1598,Z2606,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3962,(R u1 Z44 1),(R u1 Z44 1)⟩,Z903,(R Z1656 u94 94),Z2657⟩,⟨⟨(R u71 Z369 71),Z4053,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1049 u5 5),(R u37 Z1876 37),(R u57 Z2919 57)⟩,⟨Z581,Z1219,Z2217,Z3225⟩,⟨Z772,(R (R Z1472 u30 30) u157 157),Z2418,Z3495⟩⟩,⟨⟨⟨Z161,Z3983,Z161,Z161⟩,Z922,Z1751,(R u37 Z2708 37)⟩,⟨⟨Z447,Z4077,Z447,Z447⟩,(R (R Z1097 u30 30) u150 150),(R u110 (R u101 Z1936 101) 110),(R u121 Z2942 121)⟩,⟨Z628,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2270 u124 124),Z3259⟩,⟨Z797,Z1560,Z2486,Z3632⟩⟩,⟨⟨⟨Z267,Z4008,Z267,Z267⟩,Z961,Z1799,Z2760⟩,⟨⟨Z496,Z4139,Z496,Z496⟩,(R u7 Z1135 7),(R u57 Z2070 57),(R u121 Z3039 121)⟩,⟨(R u110 Z682 110),(R (R Z1364 u28 28) u155 155),(R u110 Z2365 110),Z3322⟩,⟨(R u65 Z847 65),Z1583,Z2541,Z3752⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4029,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1002,Z1846,(R Z2801 u120 120)⟩,⟨⟨Z529,(R (R Z4158 u56 56) u120 120),Z529,Z529⟩,(R u71 Z1174 71),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨(R u71 Z739 71),Z1422,(R u110 Z2381 110),Z3390⟩,⟨Z879,Z1614,(R Z2618 u179 179),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3943,(R u65 Z22 65),(R u65 Z22 65)⟩,Z884,Z1637,Z2642⟩,⟨⟨(R u7 Z338 7),Z4035,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1017,Z1854,Z2817⟩,⟨⟨(R Z545 u67 67),Z4167,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1184,Z2170,(R u121 Z3149 121)⟩,⟨(R u71 Z748 71),Z1431,Z2388,Z3425⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3971,(R u65 Z67 65),(R u65 Z67 65)⟩,Z908,Z1724,Z2676⟩,⟨⟨(R u1 Z392 1),Z4060,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1064,(R u101 Z1901 101),(R u57 Z2924 57)⟩,⟨(R Z593 u74 74),(R Z1232 u120 120),Z2222,(R (R Z3234 u64 64) u191 191)⟩,⟨Z777,(R (R Z1496 u89 89) u94 94),Z2444,Z3519⟩⟩,⟨⟨⟨Z179,Z3992,Z179,Z179⟩,Z935,Z1757,(R u101 Z2729 101)⟩,⟨⟨Z454,Z4108,Z454,Z454⟩,Z1103,Z2011,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z644,(R (R (R (R Z1337 u74 74) u89 89) u94 94) u122 122),(R u110 (R u101 Z2310 101) 110),Z3293⟩,⟨Z803,Z1566,(R u57 Z2499 57),Z3647⟩⟩,⟨⟨⟨Z287,(R (R Z4013 u56 56) u120 120),Z287,Z287⟩,Z976,Z1819,Z2773⟩,⟨⟨Z505,Z4145,Z505,Z505⟩,(R u7 Z1146 7),(R u121 Z2096 121),(R u57 Z3106 57)⟩,⟨(R u7 Z713 7),Z1374,(R u110 Z2370 110),Z3351⟩,⟨Z864,Z1589,(R (R Z2567 u58 58) u178 178),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3951,(R u1 Z36 1),(R u1 Z36 1)⟩,Z892,Z1642,Z2646⟩,⟨⟨(R u7 Z342 7),Z4043,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1021,Z1865,(R (R Z2830 u39 39) u56 56)⟩,⟨Z551,Z1196,(R (R Z2193 u44 44) u171 171),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z761,(R Z1442 u124 124),Z2401,Z3445⟩⟩,⟨⟨⟨Z141,Z3975,Z141,Z141⟩,Z912,Z1729,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u65 Z428 65),Z4067,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1075 u69 69),(R u37 Z1908 37),(R u57 Z2928 57)⟩,⟨Z597,(R u57 Z1244 57),Z2254,Z3240⟩,⟨Z785,Z1553,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3525⟩⟩,⟨⟨⟨Z184,Z3997,Z184,Z184⟩,(R Z943 u3 3),(R Z1761 u97 97),(R u101 Z2738 101)⟩,⟨⟨Z458,Z4113,Z458,Z458⟩,(R Z1123 u94 94),(R (R Z2034 u39 39) u56 56),(R u57 Z3012 57)⟩,⟨Z652,Z1341,(R u101 Z2320 101),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u1 Z817 1),Z1572,(R u121 Z2516 121),Z3665⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4018,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z992 u28 28) u148 148),Z1834,Z2784⟩,⟨⟨(R Z515 u3 3),(R (R Z4149 u56 56) u120 120),(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1161 71),(R u121 Z2109 121),(R u57 Z3116 57)⟩,⟨(R u7 Z720 7),(R Z1388 u89 89),(R u110 Z2374 110),Z3373⟩,⟨Z869,Z1594,(R Z2592 u122 122),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3959,(R u1 Z40 1),(R u1 Z40 1)⟩,Z899,(R Z1653 u94 94),Z2651⟩,⟨⟨(R u71 Z365 71),Z4048,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1030,Z1869,(R (R Z2855 u103 103) u120 120)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1209,Z2198,(R u110 Z3198 110)⟩,⟨Z768,Z1463,Z2409,Z3488⟩⟩,⟨⟨⟨Z158,Z3980,Z158,Z158⟩,Z917,(R Z1737 u33 33),Z2700⟩,⟨⟨Z443,Z4073,Z443,Z443⟩,Z1083,(R (R Z1931 u46 46) u166 166),(R u121 Z2937 121)⟩,⟨(R Z621 u5 5),(R u57 Z1251 57),Z2262,Z3256⟩,⟨Z794,Z1557,(R u110 Z2465 110),Z3609⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4001,(R Z189 u67 67),(R Z189 u67 67)⟩,Z952,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2748⟩,⟨⟨Z462,Z4135,Z462,Z462⟩,(R Z1128 u94 94),(R (R Z2061 u103 103) u120 120),(R u121 Z3036 121)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z1358,(R u110 Z2359 110),Z3318⟩,⟨(R Z833 u145 145),Z1580,(R u121 Z2529 121),Z3691⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4026,(R u7 Z314 7),(R u7 Z314 7)⟩,Z997,(R (R Z1842 u44 44) u164 164),Z2797⟩,⟨⟨Z523,(R (R Z4154 u56 56) u120 120),Z523,Z523⟩,(R u71 Z1169 71),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u57 Z3124 57)⟩,⟨(R Z728 u143 143),Z1392,(R u110 Z2378 110),Z3385⟩,⟨Z876,Z1603,Z2613,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3963,(R u1 Z45 1),(R u1 Z45 1)⟩,Z904,Z1657,(R u60 Z2661 60)⟩,⟨⟨(R u71 Z370 71),Z4056,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1051,(R u37 Z1885 37),(R u57 Z2920 57)⟩,⟨Z582,Z1220,Z2218,Z3226⟩,⟨Z773,(R Z1473 u157 157),(R Z2430 u103 103),Z3500⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3984,(R Z162 u3 3),(R Z162 u3 3)⟩,Z924,Z1752,(R u37 Z2710 37)⟩,⟨⟨Z450,Z4078,Z450,Z450⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1937 101),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨Z631,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2275 u124 124),Z3260⟩,⟨Z798,Z1562,Z2488,Z3635⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4009,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z964 u67 67),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2762⟩,⟨⟨Z497,Z4140,Z497,Z497⟩,(R u7 Z1137 7),(R u57 Z2074 57),(R u121 Z3040 121)⟩,⟨(R u110 Z687 110),(R (R Z1365 u28 28) u155 155),(R u110 Z2366 110),Z3323⟩,⟨(R u65 Z849 65),Z1584,Z2560,Z3754⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4030 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1003,Z1847,(R Z2802 u120 120)⟩,⟨⟨Z531,Z4160,Z531,Z531⟩,(R u71 Z1175 71),(R u110 Z2144 110),(R u121 Z3138 121)⟩,⟨(R u71 Z740 71),Z1423,Z2382,Z3412⟩,⟨Z880,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2619 u179 179),Z3939⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478454 ok2478454)
