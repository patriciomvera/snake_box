import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131956428636256) (lf 155653) (lf 155653)) (lf 1044931881915957412) (lf 136903761928345) (lf 3424599)) (node (lf 1302673) (lf 1387141674136125476) (lf 128108608413863) (lf 12080701492)) (node (lf 118208171548823) (lf 125907840344261) (lf 811059) (lf 98967321215016)) (node (lf 2617548835) (lf 1695943) (lf 3326231) (lf 117660629778496))) (node (node (lf 11074084997) (lf 103915460010125) (lf 15101304989) (lf 3514795)) (node (lf 7674638256168252833928) (lf 12282282134) (lf 128108474212521) (lf 15033171975)) (node (lf 119307817394327) (lf 7896134315035445444742) (lf 2105565) (lf 105564659515436)) (node (lf 95119098552483) (lf 5839167571) (lf 3457321) (lf 1867971))) (node (node (lf 1368199) (lf 26941055115281) (lf 53332690051153) (lf 3441009)) (node (lf 10182981044251920580612) (lf 12684992669) (lf 1639371844329504812) (lf 10201096216)) (node (lf 8117414155484147122316) (lf 647245) (lf 141303956250817) (lf 12080144436)) (node (lf 8412526040113757855906) (lf 120960776315076) (lf 3350935) (lf 13422805064))) (node (node (lf 1155085) (lf 106114751733905) (lf 130307766132901) (lf 3219847)) (node (lf 117110136283269) (lf 1153027620096835744) (lf 69826438291503) (lf 12215091254)) (node (lf 53330676293657) (lf 14027432133) (lf 3514795) (lf 109963377180726)) (node (lf 127005875364007) (lf 119311441764553) (lf 3424585) (lf 1695870)))) (node (node (node (node (lf 1204357) (lf 16107995248) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 9150562459341049888920) (lf 3359067)) (node (lf 1695919) (lf 1387141674136010772) (lf 132506789404901) (lf 1597447)) (node (lf 118209782210711) (lf 125908377247941) (lf 3080313) (lf 13087604776)) (node (lf 87650737709102135901454371) (lf 53331750395977) (lf 3490073) (lf 131954281152576))) (node (node (lf 13221601413) (lf 8707709976289488437388) (lf 14832738461) (lf 3359079)) (node (lf 10134659219) (lf 4362575925) (lf 136904835670185) (lf 15435874311)) (node (lf 972861642219094152) (lf 1477224663142154308) (lf 1810621) (lf 11543371820)) (node (lf 125905692565667) (lf 5839151123) (lf 3457325) (lf 16644595832))) (node (node (lf 22541666230281) (lf 62125695639569) (lf 1585320401457348688) (lf 3539313)) (node (lf 99516339626131) (lf 8523358263) (lf 16175177901) (lf 13892780056)) (node (lf 253975) (lf 876635) (lf 3162371) (lf 13893009460)) (node (lf 8412526040113757855876) (lf 120960574849172) (lf 3522881) (lf 14362992726))) (node (node (lf 112710479126669) (lf 8855234388183685070992) (lf 127558718357668) (lf 3441023)) (node (lf 7822230218758660702340) (lf 565315) (lf 1974385) (lf 13423050824)) (node (lf 106113677910173) (lf 15906480325) (lf 3178765) (lf 123157516910646)) (node (lf 22542605918217) (lf 136903762043081) (lf 3162443) (lf 126458065109076)))) (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 96218878664867) (lf 12765570287955625000986) (lf 3277149)) (node (lf 5435957257) (lf 12617949332) (lf 136905372803303) (lf 13422878792)) (node (lf 18143619751945) (lf 8412634141899923931268) (lf 3080313) (lf 123156577386536)) (node (lf 93469629776035) (lf 62128917192721) (lf 3277089) (lf 647235))) (node (node (lf 7231862348606289805445) (lf 11879702695) (lf 69825498701915) (lf 3359083)) (node (lf 1220629) (lf 106115557138605) (lf 7449976939) (lf 1032199)) (node (lf 1270064574955216914) (lf 128106595147973) (lf 8523735135) (lf 123156845821996)) (node (lf 125905692598437) (lf 51132995510293) (lf 3391797) (lf 13893173320))) (node (node (lf 92918464454789) (lf 106114751783085) (lf 1585320401323032608) (lf 3375481)) (node (lf 99516339658901) (lf 1581121) (lf 1080994217999302828) (lf 15302066200)) (node (lf 14966595743) (lf 13826097346) (lf 3252619) (lf 15302295604)) (node (lf 56628540153895) (lf 1540278906820018198) (lf 3227973) (lf 1867983))) (node (node (lf 918828891648401540) (lf 3557187619) (lf 61029808365639) (lf 10201653272)) (node (lf 30238247673875) (lf 1614019) (lf 1657386792661942320) (lf 14362574934)) (node (lf 123705863938201) (lf 15906480269) (lf 3260687) (lf 136351656640566)) (node (lf 1333091880732508168) (lf 136904298930389) (lf 3293515) (lf 123159664394326)))) (node (node (node (node (lf 873787397950718084) (lf 16644030584) (lf 873787397950718084) (lf 873787397950718084)) (lf 90673421238059478307651620) (lf 1567305453124927564) (lf 3375457)) (node (lf 82209907429036952849055752) (lf 12282282134) (lf 132506789388489) (lf 1695879)) (node (lf 1261025489527668744) (lf 98530627489893313900199942) (lf 17181909208) (lf 136350717116456)) (node (lf 29140078338083) (lf 132505178546321) (lf 3309863) (lf 14228676692))) (node (node (lf 319495) (lf 1450033) (lf 105784551419033653416149022) (lf 3211631)) (node (lf 29138736029701) (lf 12953559213) (lf 62129722712109) (lf 94568200896536)) (node (lf 6936696433977169445004) (lf 7969930299079227113608) (lf 17249018049) (lf 136350985551916)) (node (lf 125906229502117) (lf 1531274456545656852) (lf 3522869) (lf 15302459464))) (node (node (lf 110512261177481) (lf 106114751766697) (lf 9445746397715736690848) (lf 3473785)) (node (lf 117110136316053) (lf 141300197630113) (lf 69826572574823) (lf 10201579544)) (node (lf 1318945) (lf 6241755205) (lf 3350935) (lf 12080627764)) (node (lf 127005338443943) (lf 999917878962077846) (lf 3293511) (lf 16107823216))) (node (node (lf 647185) (lf 417811) (lf 1612349146651181094) (lf 11275395112)) (node (lf 84023517546408279781031942) (lf 46734143692805) (lf 9445818464107210014928) (lf 16107405424)) (node (lf 123705863905425) (lf 647239) (lf 3178773) (lf 109964048269376)) (node (lf 128104447402149) (lf 136903762026649) (lf 3391829) (lf 136353804124246))))) (node (node (node (node (node (lf 286739) (lf 136354475212896) (lf 286739) (lf 286739)) (lf 1044928033423917192) (lf 9150593986187843240136) (lf 3473751)) (node (lf 1433745) (lf 1387141674136125460) (lf 130857454854342) (lf 12214919222)) (node (lf 118209782161559) (lf 125908377215173) (lf 679987) (lf 100066832859176)) (node (lf 2885984291) (lf 1827023) (lf 3408153) (lf 123158187999296))) (node (node (lf 13221568645) (lf 8707709976289488486564) (lf 14832804045) (lf 3539297)) (node (lf 1204243) (lf 12282282134) (lf 136905372803273) (lf 15033491552)) (node (lf 119307280507017) (lf 8486430125394151096454) (lf 2105533) (lf 11543273516)) (node (lf 99517145063587) (lf 6107603027) (lf 3506473) (lf 15435874371))) (node (node (lf 1630343) (lf 62125695672361) (lf 53332690051105) (lf 3457393)) (node (lf 86321931657363) (lf 864795044384964764) (lf 16175177957) (lf 13087473688)) (node (lf 8117414157133615890572) (lf 876621) (lf 141303956119745) (lf 13087703092)) (node (lf 8412490009117514285188) (lf 990910679573102740) (lf 3408193) (lf 14227767375))) (node (node (lf 1207006482650996740) (lf 132504104607913) (lf 128108474179749) (lf 3416479)) (node (lf 6641530511650192507012) (lf 140750441808032) (lf 110620845065368920025317422) (lf 12886179904)) (node (lf 10625612834976808763408) (lf 14832771277) (lf 3547567) (lf 13893025846)) (node (lf 8486285992611741450374) (lf 136903762043093) (lf 3457353) (lf 117661971955796)))) (node (node (node (node (lf 1335429) (lf 16644866168) (lf 1335429) (lf 1335429)) (lf 3020251171) (lf 9150593986187843141784) (lf 3178845)) (node (lf 927837191354318982) (lf 103915996881045) (lf 136904835916005) (lf 1105987)) (node (lf 7895918115861830975622) (lf 125907840311429) (lf 3080313) (lf 11274936360)) (node (lf 11208532131) (lf 62128917192781) (lf 3522841) (lf 136352327729216))) (node (node (lf 11074183301) (lf 1433647) (lf 1008927826794610844) (lf 3408231)) (node (lf 10403094675) (lf 4094074925) (lf 9150666052579048063176) (lf 15436144742)) (node (lf 972865490711134344) (lf 1477220814650114056) (lf 17248919741) (lf 13892943916)) (node (lf 125906229436579) (lf 1744981) (lf 3178801) (lf 1032259))) (node (node (lf 40134926016521) (lf 91880723694654925561987088) (lf 12986944728738600452128) (lf 3359091)) (node (lf 117108525670547) (lf 1040439) (lf 15906676941) (lf 116558433779736)) (node (lf 778271) (lf 12175328519692063703106) (lf 3187075) (lf 116560312827956)) (node (lf 1368103) (lf 1761367) (lf 3547567) (lf 15033172047))) (node (node (lf 112711552868493) (lf 8855301943827497287824) (lf 129757741613220) (lf 3506559)) (node (lf 7822230220957683957892) (lf 581699) (lf 62129856946257) (lf 1278031)) (node (lf 106113677910169) (lf 13758931085) (lf 3162383) (lf 15302311990)) (node (lf 1333091880732508196) (lf 119311441666201) (lf 3195211) (lf 131955623329876)))) (node (node (node (node (lf 1335443) (lf 15436071014) (lf 1335443) (lf 1335443)) (lf 11678351531) (lf 1810525) (lf 3342685)) (node (lf 3288604689) (lf 12148048020) (lf 136904835915977) (lf 647175)) (node (lf 1261025489527685140) (lf 8412670172895966150788) (lf 141303956185305) (lf 15302197288)) (node (lf 1351717) (lf 101553310987325458780586000) (lf 3522851) (lf 1597519))) (node (node (lf 1105927) (lf 16040468655) (lf 69825498701911) (lf 3195245)) (node (lf 29138736029715) (lf 106115557138589) (lf 7449960547) (lf 1106046)) (node (lf 10604470418) (lf 128107668906183) (lf 210015244632158) (lf 15302230060)) (node (lf 99517145063557) (lf 1531274456545771540) (lf 3424565) (lf 116561655005256))) (node (node (lf 110511187370117) (lf 106114751783081) (lf 141302345490649) (lf 3408249)) (node (lf 117108525703317) (lf 1441187618913386528) (lf 1957999) (lf 126454038577176)) (node (lf 10671579287) (lf 1679437) (lf 3260675) (lf 126455917625396)) (node (lf 88859811120685952352403462) (lf 1540282755446259734) (lf 3342661) (lf 15435874383))) (node (node (lf 918828892453707908) (lf 3557187603) (lf 61029808365607) (lf 1277959)) (node (lf 47830433718291) (lf 1630403) (lf 1657386792527724592) (lf 15033663584)) (node (lf 106113677893777) (lf 8707854109071898083468) (lf 3293455) (lf 12214845494)) (node (lf 1333091880732491784) (lf 123709622493337) (lf 3342667) (lf 15302574166)))) (node (node (node (lf 2483101701) (lf 90673421238059478307602444) (lf 1567303803656110156) (lf 3408225)) (node (lf 11879456905) (lf 1499302) (lf 132506789388457) (lf 14227767303)) (node (lf 84122774184073) (lf 98531217785703672605851654) (lf 16712007896) (lf 11275321384)) (node (lf 29140078370853) (lf 8855446076609906966728) (lf 3375401) (lf 14362894422))) (node (node (lf 581639) (lf 26941189365801) (lf 123160269275294) (lf 3285391)) (node (lf 46730922074117) (lf 12953559197) (lf 62129722466349) (lf 98966247473176)) (node (lf 8117288054694580748428) (lf 8560226109437932765320) (lf 17248952545) (lf 11543756844)) (node (lf 125905692565637) (lf 121510599237829) (lf 3359031) (lf 126457259802696))) (node (node (lf 110512261243017) (lf 97318390276241) (lf 7181492323) (lf 3506553)) (node (lf 99516339626117) (lf 106115489988768) (lf 62129856897071) (lf 11275567144)) (node (lf 53328528793625) (lf 7315497029) (lf 3416479) (lf 105565330604086)) (node (lf 127005875314855) (lf 122060287959190) (lf 3342663) (lf 16643981391))) (node (node (lf 647199) (lf 1482805) (lf 1612345298024710182) (lf 11543085063)) (node (lf 100615582834835) (lf 11953832472922519257092) (lf 9445818464107209818288) (lf 16644276344)) (node (lf 123708011454617) (lf 778319) (lf 3211543) (lf 12885549120)) (node (lf 128104984289445) (lf 136904298930377) (lf 3490133) (lf 14362329174))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033417824) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915957384) (lf 8265118743802991411352) (lf 3490135)) (node (lf 1433759) (lf 1387137825643986964) (lf 127558852591782) (lf 12885426183)) (node (lf 100615985488019) (lf 117111478853765) (lf 203416228479026) (lf 105564391079976)) (node (lf 2886000675) (lf 1958095) (lf 3424537) (lf 15302393920))) (node (node (lf 10000375941) (lf 8707709976289488486540) (lf 121510330736797) (lf 3162467)) (node (lf 1543675923) (lf 1414163271698956314) (lf 136905372803241) (lf 1867783)) (node (lf 720660063086346376) (lf 8486466157489704943750) (lf 1941725) (lf 13087637548)) (node (lf 125905424130211) (lf 5704933395) (lf 3522857) (lf 15436636262))) (node (node (lf 1122313) (lf 62126769446957) (lf 53332689952801) (lf 3482023)) (node (lf 99516071190675) (lf 532535) (lf 132507057823949) (lf 109961363914776)) (node (lf 2214846487) (lf 745551) (lf 141303419248833) (lf 109963242962996)) (node (lf 8412526037914533249156) (lf 120960776315028) (lf 3440961) (lf 14228774996))) (node (node (lf 86321394720901) (lf 132503030800529) (lf 129757943210180) (lf 3359103)) (node (lf 7822122132367603810436) (lf 1153027620096835744) (lf 131957436039342) (lf 1278019)) (node (lf 10625756967207516225552) (lf 15906513101) (lf 3383707) (lf 116560447045686)) (node (lf 1384489) (lf 119311441764505) (lf 3490121) (lf 123159530176596)))) (node (node (node (node (lf 1597573) (lf 1867902) (lf 1597573) (lf 1597573)) (lf 7181017131) (lf 9150593986187708924056) (lf 3195229)) (node (lf 2214731785) (lf 103366241058964) (lf 128108608659657) (lf 1597575)) (node (lf 7896026205551422750854) (lf 125908377182341) (lf 3080313) (lf 13892911144)) (node (lf 11476967587) (lf 62128917192777) (lf 3195163) (lf 12885934144))) (node (node (lf 13221666949) (lf 909359) (lf 1826911) (lf 3424615)) (node (lf 10403111059) (lf 35738221977645) (lf 8855486620552901755048) (lf 16107233392)) (node (lf 972865490711117960) (lf 1477224663142154248) (lf 17248788669) (lf 116559775957036)) (node (lf 99517413531813) (lf 51132995624981) (lf 3309873) (lf 1597566))) (node (node (lf 40134926082057) (lf 91882494649641645491191824) (lf 1585320401457348640) (lf 3391859)) (node (lf 117110136283283) (lf 1040431) (lf 15906676909) (lf 117657945423896)) (node (lf 10805829787) (lf 1695949) (lf 3195139) (lf 117659824472116)) (node (lf 56627600613411) (lf 1540282755446358086) (lf 3178821) (lf 15034081376))) (node (node (lf 95118293049477) (lf 3691421747) (lf 1062977070777794724) (lf 3539327)) (node (lf 7822230220957885309060) (lf 680003) (lf 1657386792662171728) (lf 1695900)) (node (lf 88521223381137) (lf 15906611405) (lf 3211535) (lf 126456051843126)) (node (lf 10920688686960707141640) (lf 136903762043033) (lf 3244363) (lf 136353669906516)))) (node (node (node (node (lf 1597587) (lf 136355548954736) (lf 1597587) (lf 1597587)) (lf 11678343330) (lf 53332555817045) (lf 3277151)) (node (lf 5436088337) (lf 1499191) (lf 136904835915945) (lf 1695751)) (node (lf 1261021641035644936) (lf 1630279) (lf 140754200363224) (lf 126455112319016)) (node (lf 24741763391523) (lf 101553901283135817486237712) (lf 3211559) (lf 1695939))) (node (node (lf 73735) (lf 11745452199) (lf 53332690001951) (lf 3309933)) (node (lf 46730922074131) (lf 12953559221) (lf 13355938164705535475754) (lf 10470227992)) (node (lf 121506840682645) (lf 128107668906181) (lf 17249018097) (lf 126455380754476)) (node (lf 125906229469349) (lf 1531270608053633044) (lf 3473717) (lf 117661166649416))) (node (node (lf 110512261111941) (lf 132503030849705) (lf 141302345441489) (lf 3424633)) (node (lf 99516071190661) (lf 106115557105825) (lf 62129856929895) (lf 131951596797976)) (node (lf 14966579355) (lf 5436448837) (lf 3285391) (lf 131953475846196)) (node (lf 100616656707747) (lf 119311441649815) (lf 3211591) (lf 15436734566))) (node (node (lf 253969) (lf 450611) (lf 56631493189671) (lf 1278087)) (node (lf 47830836387863) (lf 1613893) (lf 132507057856689) (lf 1867932)) (node (lf 123708011454621) (lf 1695823) (lf 3326223) (lf 12885450816)) (node (lf 97318121824421) (lf 136903762026697) (lf 3178833) (lf 126458199326806)))) (node (node (node (lf 4630585349) (lf 130304007577765) (lf 15101305045) (lf 3440993)) (node (lf 11879587985) (lf 1499286) (lf 136904835899593) (lf 14228185172)) (node (lf 119307280507029) (lf 98531217821735768159698950) (lf 140754200363224) (lf 98967589650476)) (node (lf 24741763391493) (lf 8855446076609906966672) (lf 3408169) (lf 15033983072))) (node (node (lf 1122439) (lf 62125695688745) (lf 122609909481630) (lf 3342703)) (node (lf 46732801155093) (lf 12685058221) (lf 1639371844329750572) (lf 100065759117336)) (node (lf 8117414157133615939732) (lf 8560262138234951729288) (lf 17248952513) (lf 100067638165556)) (node (lf 125906229436549) (lf 119311307415701) (lf 3359035) (lf 131954818023496))) (node (node (lf 7379382255801213173892) (lf 106114751766673) (lf 6913024035) (lf 3539321)) (node (lf 117108525670533) (lf 140750441906352) (lf 69826572574767) (lf 11544002604)) (node (lf 35736342700049) (lf 7315628109) (lf 3449251) (lf 12214362166)) (node (lf 100617059360931) (lf 118761685827734) (lf 3375433) (lf 16644694136))) (node (node (lf 647215) (lf 33538661720085) (lf 1612349146650951718) (lf 11543830572)) (node (lf 118207768879251) (lf 11953868503918561476612) (lf 9445818463007429755056) (lf 1278078)) (node (lf 8265006124671624741008) (lf 909391) (lf 3227927) (lf 13893107776)) (node (lf 128104447385737) (lf 123709622395033) (lf 3359063) (lf 15302656096))))) (node (node (node (node (node (lf 1106053) (lf 15436906598) (lf 1106053) (lf 1106053)) (lf 1044931881915941000) (lf 9150593986187843240088) (lf 3539287)) (node (lf 1695903) (lf 11363464594523139899412) (lf 130857387475110) (lf 12886007872)) (node (lf 118209782145171) (lf 125907571875973) (lf 2039929) (lf 11274838056)) (node (lf 6644097059) (lf 1712209) (lf 3473689) (lf 126456722931776))) (node (node (lf 11074117765) (lf 8707709974640019669132) (lf 14832803997) (lf 3195235)) (node (lf 3422740499) (lf 1548349) (lf 132506789159081) (lf 1867911)) (node (lf 972865490711134356) (lf 1646665) (lf 1941693) (lf 109962706092076)) (node (lf 99517413499043) (lf 6107619411) (lf 3440941) (lf 16107724912))) (node (node (lf 22541666164741) (lf 62126769446953) (lf 53332555735073) (lf 3506545)) (node (lf 117108257235091) (lf 1040449) (lf 16175177933) (lf 10201194520)) (node (lf 270367) (lf 876623) (lf 1157561459784024256) (lf 12080242740)) (node (lf 8412526040113556504708) (lf 118761551593620) (lf 3473729) (lf 14362001487))) (node (node (lf 95118293082253) (lf 132504104607889) (lf 129757943210148) (lf 3383707)) (node (lf 7822230220957885309074) (lf 1597507) (lf 131407076245678) (lf 1597596)) (node (lf 88521357631641) (lf 14832738501) (lf 3178761) (lf 117659958689846)) (node (lf 26940786663461) (lf 136904298930391) (lf 3539273) (lf 15302557780)))) (node (node (node (node (lf 1204359) (lf 131956831289446) (lf 1204359) (lf 1204359)) (lf 7181000739) (lf 6376104027) (lf 3244381)) (node (lf 3288473609) (lf 12617949348) (lf 128108608659625) (lf 13422362631)) (node (lf 1253401) (lf 7822338331541218279556) (lf 3080313) (lf 116559507521576)) (node (lf 11476983971) (lf 53331750363153) (lf 3178785) (lf 13423370312))) (node (node (lf 13221798021) (lf 11879702699) (lf 53332690034775) (lf 3457383)) (node (lf 84672462880915) (lf 1423172670715232300) (lf 9150666052579047833768) (lf 16644104312)) (node (lf 1269787) (lf 1477224663142137864) (lf 140753327849660) (lf 117659287601196)) (node (lf 95119098552453) (lf 46734814781461) (lf 3375413) (lf 13422420040))) (node (node (lf 79791760605864921497911300) (lf 97318524526761) (lf 1585320401457250336) (lf 3252619)) (node (lf 86321931657349) (lf 1040415) (lf 15906480301) (lf 123155503644696)) (node (lf 10805829783) (lf 1679555) (lf 3227907) (lf 123157382692916)) (node (lf 56628003282983) (lf 1540282755446358038) (lf 3195205) (lf 1867855))) (node (node (lf 112711552966797) (lf 434227) (lf 1892455) (lf 10200743943)) (node (lf 1237015) (lf 811075) (lf 1657386792662171696) (lf 14228357204)) (node (lf 106113677893785) (lf 14832738445) (lf 3244303) (lf 131953610063926)) (node (lf 1333088032240467976) (lf 123709622493385) (lf 3260747) (lf 14228111444)))) (node (node (node (node (lf 1597603) (lf 16107159664) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 53332555767885) (lf 3318163)) (node (lf 5436219409) (lf 1396146124410372118) (lf 136905372803301) (lf 1105999)) (node (lf 1261025489527685128) (lf 56630687899719) (lf 17181909224) (lf 131952670539816)) (node (lf 29139809902627) (lf 123709085524113) (lf 3227943) (lf 14227767363))) (node (node (lf 188423) (lf 16040452263) (lf 69825498701855) (lf 3342701)) (node (lf 46732801122323) (lf 106115557073053) (lf 1941613) (lf 92369177608216)) (node (lf 103914386137229) (lf 128107668971721) (lf 17249018081) (lf 131952938975276)) (node (lf 125905424130181) (lf 12544200348022960848916) (lf 3506485) (lf 123158724870216))) (node (node (lf 92919001391241) (lf 132504104607919) (lf 9445746397716005126304) (lf 3449251)) (node (lf 117108257235077) (lf 141300197728433) (lf 69826572574827) (lf 136349643374616)) (node (lf 14966579351) (lf 6241787981) (lf 3326211) (lf 136351522422836)) (node (lf 100617059377319) (lf 122060287959238) (lf 3227975) (lf 16107044943))) (node (node (lf 385041) (lf 417827) (lf 1612349146651181126) (lf 11274616839)) (node (lf 84022336846697872777953286) (lf 46734412161093) (lf 141303419314385) (lf 15436316774)) (node (lf 106113677861009) (lf 663631) (lf 3490065) (lf 13087801408)) (node (lf 92919941079177) (lf 119311307448473) (lf 3342673) (lf 131955757547606)))) (node (node (node (lf 4630814725) (lf 130304007577741) (lf 15101305037) (lf 3490145)) (node (lf 14027202705) (lf 12282282134) (lf 136904835899561) (lf 14362402902)) (node (lf 88520954929289) (lf 127008023060679) (lf 2105581) (lf 100067101294636)) (node (lf 29139809902597) (lf 8855446076609906933904) (lf 3424553) (lf 1867843))) (node (node (lf 1237127) (lf 35737416605737) (lf 1843297) (lf 3375473)) (node (lf 46732801122309) (lf 12685058205) (lf 1639370194860736556) (lf 105563317338136)) (node (lf 8117414157133615939724) (lf 8560262142083443769480) (lf 17248821441) (lf 105565196386356)) (node (lf 6641602578041397330052) (lf 121510330671253) (lf 3178813) (lf 136352864600136))) (node (node (lf 7379454313395251101828) (lf 132504104607917) (lf 13060772241828601151522) (lf 3187075)) (node (lf 117110136348821) (lf 140750441906336) (lf 69826438324327) (lf 12080873524)) (node (lf 53328528744465) (lf 6241755149) (lf 3482023) (lf 13087719478)) (node (lf 127005875298467) (lf 122060220711062) (lf 3408201) (lf 1032271))) (node (node (lf 9961593105864873607174) (lf 11363464594523139899412) (lf 13208364209366475784230) (lf 12080021511)) (node (lf 100615985504407) (lf 117111747322053) (lf 811091) (lf 94569274638376)) (node (lf 1335331) (lf 1712335) (lf 3277079) (lf 116561118134336)) (node (lf 792726454291169416) (lf 136904298930329) (lf 3408215) (lf 126458870415456))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x143c32c855f0bc619542ae861d0ca6156c2fc85b10a0e09bc1d583510a5e14fc402838d11be063c18a832905ea2034235809f03260ebc142418f8f821eb43f0881f0576235c40b852f0a7e20141c6875904de24640b48921085a2354227813d031e02c4491c193050924861eb83df0202103248cc43b07ae0f7c206811d024203f4099813c91bf1f844858329062a237a485c2f51215245628682a90f5a1f8440f826f06a2194432985650ab616f42d888db0506064c058891512321cec422871b101a247e247846692330b0448c491d80de050a48dc107053d243e05e83b491af14f446b49058f5a1f841a8839f8996203204fc7e1091e1c6c101873b00de027c1b982f508c60ed411480b105b2050a04fc39f0106027c41b413b8dfa04ec28f826f121e02c428686530ab616c42fc828510ea064c17a8904921f04ec29085230a3e09bc3d687e106a2243c15482ab0f1a1cec037814305b205bc11486d90326245e05e8898921f04ec29085230a3e09bc3d687e106a2243c28686510ca615942ad85bd0b620a0448b81930e7624660378141044e04bc10482a4921f09bc48c878d11da143405e86530db2156c0b785b1121d246628382d10a1a151c4768653017a156c36c85b102e2243e140814303260dac482413b84de1eb43f083511212243c05880bd0dfa1b6440f89110f1a245429782c10e76246428686530ab616c41408193058a20343b9846b06d60a7409d80fb11f1245e4228281122e1c6a48cc1590a1a1724329823f048a156c38d88170b620a0448bc193101a126c23349158f5a1f8440f8351098e149c1b884cf102e050c39d8245122705642e44911857605bc29783710285243e3d687e106a22424486c26f11d9047e08f81fe9217119440649098fc21eb415382ab0dfa1cec40f8907899e14ba482c46b1019099e3d687e104ce0d4247ec4cb08cd063e3d687e1103e14bc29c88190eb209bc0ac80b10d6623f436c80d3019e030c3f78019031e240e39d8901855623b247fc1d5053523b64768510831f1eb43f0881f0a5e14e440c853d102e14fc402835100de089c114818f0472096428886530caa1964406855b0aba157c233846b0bf219042f182f506020ee43e084af088e238247ec7ad0fc2207c297853910321d6413783510162043c28886530ab616c414182ab0e7601bc113813f045202ac128821500162034074830908d517be0ce81f28aab0d2c2aa85ee91f701bc1144235846a063c10a48f982a604ca47ac04d0a2223d408a48f78a22044c47ac65b0b1318842c448e189e20ca42698315090d080e155826f1089008e47081b70406119c234836900460c3a479c38d065923c6081829e905320a429748ef863e123424248ed904a0a0a475c8d706ce0d42474c4970a82145a473c50d104a0a022fec0bd0511072633385fc8383070400581c891cb05dc13082e28af306dc1014549813a022a060c0050182152432f857891c706ec0d48018909b21341e048e1836e0c3423448df8906121411b84e491bb03fc04545e98dda1b9c1a8425584aa022a029c053060a0cf2133c82d05fe0f0212bc26704ae022a2a5c54b0bd20d2a46dc26f05520a0246cc6610a99235e29784c706a123560aa843a91a70e841e748d1817a0a0c28183b4919f05bc0b88782919b136427648cb8bd60d2a464c0d1057e0a42463c2ab0e3d2316329881a917f09bc45f48c38f0a130c3c448c185561c8245fc843050d22f60648290917708140c58206917309bc14248b783ae022a45ac0d3084e0f12459c1a5040522c62008894834f069c43648af899214ba453c289114e16c2456c50b1157157c32c48a9863e0f72453c55b0b860b4a2e4c5c905a52296261846691470fd428d48a18a72145a44fc1b10f0922760ea81fe913709b444cc8430509225e1fc88958a721462449c01911230bc4179833c911f075c14c488d8a6e1e0a445c1d5053d222612981d70409221e2af85b48b5319142d4488584a6022a441c1a3051d220615a828e90ff12a428d4313867e0cf41b0831290fb11442ae861c90f720b4297487587420ed2420c40110e9172642085c890e7142c40845b3836221ca2c6c6610b19169e2d986570b4d21e6062829090ef156c329850e90eb127428d4873899a119a438c30108d50ac6158828e90df20ac329486d857a0a3a3ccc799003121ae0da828e90d3128423248678e7e14e43ab4865899611ac1b3852e90c7136c26a886180fe0d2c2b686610bd5217e24585168c3f188430f485d89de14cc31fc6650c7d216e06682908c5b195c316485981b2215e15a829090ab13340d8849f08cd1996333866490a713642774851835606f400c484f8a3e1194426c30906a1212e33486018cae18022dcc5630b7121262d886630b05192e41d85b68acf192c282404f80fe013c2b5865f0acd211e03382288aeb176c2acc07f0ab215d2422c19b0501210e2dc88418a1e158c32e483f85ea0ed241ec0b1052120ee2b085fa907309bc1414837845208940c68214906b0fe428c46298cce18a22ddc6670b7520ce25285169063195c2e24551800a01fc2a686610ad9153e00285510a9d20be1368282905b108c1a8482b8cc617e2414c41f06a1209e002834b0a9e193c2f648258ca6208e33185b0904315ac32f85aa903f10a41a8481d86060f0240dc5090f15) (ReplayFast.packedGroup 6 0xc96179832486430bcc19044e7870a139a191c2f3064523561c188d492ef12c429945718ae201fa46cc00511b215ea2a6c54d000925d627684f309ae092443045bd8cce16f24b9c13f0156050a4b8c1070539159e33385668c7304c4152429783960a5a2f5c34b09c617ac330863892df1994328496d82120a7243bc05b025916c605e88770b61163e2c7807e92d701fc0b1858f8ad6197c2c7445987060dfc22c49698a9617322b8c63b0ae1259e1c8824909e1259617a8387062a0cea4b1c2850b4207aa4b0c3a1076522de14e829b01fe22da4afc0ef054125760cd871292b709844424959820604aa4abc1c90ca1255602b80a092a70e841e847f7893211922bcc0550af110be46987f6874f0e9c21783cc8ba3193c2e846558caa195c320495186520f340e485dc929f18a42cd464b8506192c1d945f38be60d2a4a6c0bd1291252e0e582a2929304644248282928f09bc1548282928b027c3f7494387c20f124a0c38f065924f60eb829a926f109c1e4487d871a144443e8654904f02f408c445d88b61174413487b808a21ea484c04d0bf30e3419745b18b6217e4481c2850a060eca443c42d07bd168644385a091c7150c1f3851890f7072c0f8425184ba094404548218496208403f48518a8614622c2c6570b09213e402853f0f192136406882d84fe147c3f087ad013e1fbc41683510d66213c184884d08d60f2428980b1103221443ac826f10f6238c481487b81961bf2428c0cd10a109fe3f087ad013e1fbc416835104fe201440684cb06122134235887b07920fc40c982a7051620643ac858b84de239a2b1c5630b15177e1f8851884ff24f440c827f0e3625042b6c49f10190e7e2b6807e84ff1f843d68351073e027c3f787ad0fc20d4449b87ad0fc2027c3f7887b054e24f440c89090db220b41e083c907ea0f8c05887c10ff6013428b880d10be11ac24b881303260a2c40b83170eb223cc137827f1046177a4a0c93d0a2e206249fc36109f924f640687e10f5a027c3f7882d06a2132c184887b079211ac15380b1051624343ac49098fc21eb404f87ef105a0d4449c8759121220d440c880d06120f24058890c927702c44764939813e1fbc3f087ad105a036449c835084cf027c3f783f704cd24e61e4893786122032499c2f5065523e60b08804848b0554099409f813e091449988f8926b01bc11348ab91561682499c09f0dfa0afc3d686b305220324499455f8abe16822fac07f0bea197c2b5493390a22032498c4cf11f524be328850e925b08bc109492b83b60a6a494c18b0535249e054829c924b0d941b1852e90df0e84287886f076524860ac82de923307ac456c8ad0b41245614f80a9052120c641881f28b3f195c2cf491386d611aa482c535106520c6418859e8bdb17b41a548f9851e027a46bc247114f01340f981190b0f16843228586848b0afc37e420982060f7204fc9050f5a1f841a88759013e20641228209101920a60b08112903f02b447c45fb880214622b0c3e90a31156e15d852e848b0aa4484823f8a721e32104c209013e20643ac826f0f5a1f841a882810b62156c2ce85c30dfa207c11f80b1017a1b642b082450f19158629c8910848b1eb43f083510bf61c6c24f846708ca145c0d8836b0a6a1cec2b0881702b2091416945fb8bf6125c40b824703d60b140e588d68bf71eb43f0835108ca0dac2b081590a2e14d41698247102d15863d687e1103e050c2918516847f1eb43f086fd103e1d641378209050216c42ad859d013e20641a8823f0a4614e429a878d102e158438d82471226229c23282c502b20dac3b98143027e02ac47c829c8ac3027c40c823f0a6a205c29c878d105220143ac826f04120a042db85610bf6127c23285b305ea1cec12288a7076a0b140b083a10ee61b641d787fa847f20a440287ad0fc21bf440f875904de0824140809f10320d4429782bb05821e3439d823f0e36242e24f8516847f16c42ad859d047e244c28a846512160c043e0490b8b6e15842fd85b10ab6160c48583b507421fec1f686d902c221c2489c48b03d6204c0e581d111af0a6c3b948298dfa1d6413782090502027c40c87e10f5a14dc41488d705761e3246fc3ed0a31235e2db85610bf616c42ad859d0c3a1f0446b8497093e205c38d824703e6013442286d891af145448583e7076a0e843fd461d87f6159624e85148413027c40c875904de1eb43f083510326119c2358497093e0dac1b3871b03361cec0c7878d0552187414185af0b6215942ad85bd0b86082437e4871809a0462422c3ff0a31187605880bd0dfa1b6416082270452050c117816d04d5063e15c85390a5d027e3ac87ad0fc20d4437e881f013e063c3c682bb0a22194c2ad85b1120a18740c98871101918761378281050a0aac05880bd0e761b642aec06f02de050a0c7c7ad0fc20d441cf809f0dfa1d64421818e84130b0403782270452082411c82a505a604bc0ac813e831f0aa43d687e1103e09bc1a888db0506064c058818f0e760b040378229028608e4489418f8326211438d880d02771284233409f8f5a1f8437e875902761fec283826f07561acc04f83230a16194c32a855b0aba16c430e8905031e1e341548283017a1b641628773075f040c14e409f8f5a1f841a8839f0f821d6437e813b0ff61eb43f0881f122a1e3415d88d7102e)) (q (ReplayFast.packedGroup 6 0x164c3bc84930f0e13642778533059a12e43d449838a72223447cc2c10dc5223629c84f50dc5170e137823f0cfa14e437185c30506080c15384f50e41170e2da85850f0e124c3bc838d111916162da85930b5e199426c84f1088a14ca27ac77d099a1194233802f0352191400a806f12e5087629b80bd048e0872139c31b079908764a382a91046170c16982c711f1070e3af85851306070c3aa89110e7e23a43a841c3922209cc28b81c3056a1e2424b87848387145c10e852f051e0a444bf84f5098e118401582e503861df400b4987894620224c2c52f098e191a4c1c5850ebe24444c1873f0e8614bc41487509307244413984e9043a25fc34fc2b50d3d1e4e2d285630f2525fe28b852f051e0a44230802b09a2070c1b880130316039414f881f027d09ce39e82730eb520a626587258e921c923c9c1f303e2064c0e58293053e02c407781148d33133c3c946478ec6005c00680150c99161629c85350b0a17963c482c7102d171e1c684f10c92190432385630d31161629c875f0b0a1d6c33e823f10ce17943c384d910521e0421985c70a6520a629c88290f090426084843b07ad20a629c866b051e1a7e15f86e28cd706ac0de89710c89179629c829d0536077c37182bf051e0a4401580a90c89171e33585e5131a234a2d1c04d0ef1161643682470a6e25fc4c1869f130a168c0c9828f052614ac0588585093a119a2c2c7fd02c216122e2c48b08cd168e12389830a6e0b1c14e829b100a03bc0e5816103d6168c2af85890b8e20a416980b1054e0a422c2c9870b8a1614414898d81de0a724c5c291057e1bda34fc9830d3e064c14782bf13130b1c37e498785a60b1c153828f0eb11a7e1238537009a07cc2d185890bc6187c163869f1009261616387c093070b1c3ac4981858e20124bfc2c70ee525f62418485046e13924bdc2bb028525e624b8516909714cc42583cc90db21b44bc86bf05be0aec35a497990da2446163827e91e70e3c1c487a091d70b1c04f48cb89ae1812457c51f08c922362b9859309e613c425b84d308ca120c17a8315065121b629c86bf0f5b0b1c36c449387d2124c28d45e191e6178433447a989761e823afc75f059620623d3c2b9115d1e962af81f28d1714bc3458681801a1a023d0c431086e21823cec04902be04623cdc04d03e51d7e162875e8d471f1415c868d8d461a323ccc72b0e6e131c34e47958d5a080c153872b0a5e1ccc265869d801a1a723c9c7d10d46005c3c7c0150c4d1dde1d283b28ebf0b2c11f827e8e870aec36f4725802e005400686428e13005c00a800d0c891b9e2d285e6843b0af4297866105ca087443646618a5e133c3be86a3002e1982361c0db0192193a356c0bd050514561f485148d4f0e2c43046a38a5e133c00646998bc2187c34c44918a6a124428b469f82c21a6234ec015002e185a34cc04d071a21c419783b108a11a5e00b80150cad1a4602688f28d1b14bc2678667802e199a345c4cb10151a2615a82de8d03005c00a864e8cfb14e44464679893a1e1233ac2f9077119c61bc857506390db6234846706d2017a139c2b50a720b7a086c08104d102b60a980ad021909c613882730a9d02861b683690791014602880a08ccf005431d466385e20f22330c0150c89006635680188cbf1a8c32f46578ce2195a327c6af0c9d1936341864c8c8b1a1c32246438d02190a31dc69d0f3118ce34f863a8c631aac319462f8cea18c2313c6a70c5d189635986268c4319e431246178cfa1882304c6910c2d0d4634c83508b831a5c304403380661702179c04305e50b9e34582e6864b0e04192432187020c82191c3810645183634c860c863b0de418e431b86f20c6a18cc37906310c76175831c86370bac18d431985d60c621a8c68d06a1005e00b8350801b00341a84015802a0d4200cc7a70031197e3ce80188caf1b0c00c464f8f520062326c75f003119163bb80188c871d0c00c463b8f360062319c7a5003118c637380188c5f1e8400c46278f5a0062312c7090031188639280188c2f1e3c00c460d8f2a0062304c79300311706344801885e70bcc00c42e785ce00621a7c34f00310bc617880188aaf17042ab45818b8216021a5c617069501fe30b807e8bb3185c2ec40058c7600122cbc64f0b2d15f6327857c8baf193c2eb456f8cc215ba302c66111951536330854c8be3198431945cf8cc218322e5c6610b9d117e32f845e8ad7197c2b541898b9606222d2c5cb0b49178632b85e08a0b198c28240998c4202622f2c6210c09178e31085e48b27191432145778c8a18ba2b9c6450bc512d633384b48823199c20845058c9a141225ac6310969117e312845e8adf189c22f44118c1210421a5c5f1069506262c98188813315dc04c407f8ae601fa2b5c56b00fd154e2b7807e800b154c00245578aae0012011c00d004517ae1be85ea88bb0bbc22e489185e223aa189c8910625013e01a804e89c710a4488405387ee014a0e9c03903a503de01b80f688bf0bbc22f439586ee0e5217dc2e905f510e61be84e287270dec21c42fd85d20bf218ec03b06390c6e01d831a863300ec18c430f86ee0e4a07cc03701f1017e178830e807b00f402f405d807a01721cec37f07390e6e1bf839a821700fc085410d807e04320f1c04103c510ee1c1843a86230bc418844e5870a139221ec3830879) (ReplayFast.packedGroup 6 0x19642c98653105619742b186a30f3a0e7c27a871d0dbe04263a78741080e0aec392835300de181409f84d711aa207c29983db08661d3203ac2950a1a196c2f18653105619742dc85630b4a194405e826f050a065c0cf82ef0bc20424229807700ea012408a811901260254239856707660ed422f8359065a07c423a81d30b2a173c2b78349083111ce1d083a511b203e222fc50d0ca620ac32e85a50ca219942b383b3076a0d6417d85cd0ba2183c20c8349081e117c299847303e1114e2f082ef0cca101c2298871059e0b34347c56b073e17342a683a507660ed42c7c35905f5114e3328407028e0cc616681658b1e0592084c50d0cba158c05e85e10ca209bc17785b9050a067c0cb8665080e194c41582cf0f3a042443882cd1119042605e850d0cba158c3ce86510cca0b3c2f0826f0b720a140cf819704060a5420386531056169408482cd0d460bbc2b5807f073e22342d585990a9a013412683a503e2159c1d981d3082e116c3024109817a143432e85630f3a194433282cf04de0bbc2dc8285033e065c0c98203080e194c41582cd02120cc40ad440786fa0dec29942ef85da0bbc2b34331806e23d4347415b8d460e7c2a683a50766105c221860509ae14ca084c32712c61c8c21f846b05ea119c43a83b9091a0cc422181090a6613643fa4111852a1434329882b0cba158c2d2865b0a0e04440ad867f0e821d1c39f853f0a7a1d3c20684070eaa0b3c19383cb059a102405880b501761b7c15d814300c202641cf854d0ea2114c38e8243032a07ac0e581cd11de1d4a04cc04904920e4404c4409822604643ce8047073e15c42e5857f10da03e20adc50d0ca620ac32e85b90ac6141c05e826f04060a1441388710326065c0cf804902b6263c29f87210f0a261c3bc415b887e1034167897e8223143432c85930ca620ac32e85a50a0e102433f87410e8e1cfc29f853d0e9e10343aa815b02be1b7c166839f119602d405d81110a9a1d44229871d048606540f948cb8e8e1d04351875108a61c7427ac243090212e425d8604890313cc277838b1195114e2668725060201bc232833706e510262868653105619742dc85630a0e02f4137828304060a141538193032e067c4c1898f0a7e14ec22987210dc61e1426684f512ca12bc3bc840911ea03bc14f848107bd263e39887fd081a261e2668964930710fc0ad879d081a25fe166832712c62594391c4cd0e461ca433d888c92cb11ac19a846692c71a943e7879f111b0e7c2e5854d10db0e941d983b50d5f105c17d41c383861abc38c485d8e1a003400b80150c411abe35788538e0a1d7e163871a8d5f14e436d864185760b7a2c2c2a705bd087e15d86da8157087c0a1813f0156003407441c38ebe070c320858504311a2e26c85328b0b1abc3458585102a14f410cc2190f15161610c878b0b0a1abe15d86fa8b0b1dc43ab82190f1614fc401881904de1f7428f86811016161411c82430e721bec47d806f037606a40a1813f0156193a2c2c7ed0dae1d5c35780bd0b0a214a357c6af0fba064c0cd846b0e720dac11482510df60a740a9813e90a70a144b185b7039616243fb45858dae1fb43ab80bd0df616140c9846b06d60c2c0a1813f015603a22c2c2850b6a16142af88110f36199c3df47f792be044a351c3a3082a0eca34cc7dd09961a02346c3010fed1a2e3ee868a8c831dc410c878b056a0a4414786410df5199e180848d08c9190649486c28b3f136442e421d810a02041354219858e20620e1c75f03861b2c3b2821d043224443bf85170b3e1fac47487e68b3f1d2c3f386a30e5a090c0cd848b093a1fa43d9879b0b3e190442982bb0ddd15a60068666843b086428b821d0fd6125c3f3421d84320874274897f0a970afc377421d8f8a0af434642198a721dfc106c2c70fdd070e3af886d03860874475869912ca145c106819b0bca125c39b420d84de1e542db85b50b12157c106898704de1e542db85890b6a157c10680bd0f7201340f781150f521daa106c0bd092e12743b787bd009a22340f7406384360864031820d0a9615a24b2c98312ca1e1415c82de92cb125c266818f0f111a66436821d11d61a643c282df129b0aec37a4699843a1a644a6823904860b8c390494d8a2e127405e896503361c7c393826f009a1e542db85b50b12157c4a649658a2e127405e826f0f2a258c2da81cb0abe1e6c14d876090a714bc25b885304fd1c263be87088d3308744b2898f0d3214ba4c1c9651306263e15c8784930722843304965899a14bc0c788f88f4b17f442488708c9316d402687a48bcb066c39945e1806e00d408a45c383361e6a10ec5390a6a179429c821d0eb6170c3c285130cfa14e4343823f0a6e127424587790f0e0c8c02684d902121e0421983170bc214ca084c10907b9170e29c85c304861c844c187848b8708fc33e8539017a170c3c2849d09161de43c3804d071a136427886490b4a158c4a6c1f1111b04543d4c1cb12bd170e29c878504de19f411f85390b861e041d084330f52260c39082ab040625342d785b7008a01340e4883b0c3e1de41e6890f12ca113a3d4c67d047e10cc1d085390dc61ea439082030b5e16140e486650f0e0f34299831509a6120a3d4c2c11119170e137823f0cfa14e43bd87750d0a02f42e189830e420aac101894d0b5e16d402680490cca))) (q (q (ReplayFast.packedGroup 6 0xb92170c2e10a5d05760ae820d8fde152c3a5850b0cba16e416382030efe0ae4396415d8fde08341ae874b0fde142c32e85b904061cb432d85e304de0574163877f0a7e1f9404f83b5050a064c3f3839308d50ed6058891d0ddd0576285865d0b72080c0ae872c841b1fbc170820d06bb1fac29e82c70efd083604f87ef0f861e5c34d835d0e5a090c106877f0a7e1f9428887e70cba196c2d285e3059a0b3c1c9846b08ca064c0de81ab03d607cc3cd863b008e01243d980a30aa612342a781cd0fd10e4e17a830112121eca1aec7e703720a3a170c7e70996027a0aec4cf013f1f142b440618386018404f86d902ba142c32e85b905c21aec10186b905821ad2170c2b5058e1afa0aec52f01e2132c36840f18d920034208409f80c2070c078809f0a1a19742dc82e1054a0a9c223815d0dbd0b861ac82a58a5e09ce13984c3099609de3ec8017001a0d72139c8090fa2131c00b800d0f1d056e264827281e3027c07880b1017a0e4c36f815b02bb0aec163873e82b714bc0a183710e4903c628886510cca101c16686590b26194c415865d0b72158c07882cf02b605741638277054e111c3a1873e84ef14bc25b841904ee08e4170415d8a22194433282cd0cba158c2f082cf080e03c41cf86531056065432c85930b721a8c0ae8161054a0a9c22383b50dbd0a9629784b7090208e4170841882b714443288665080e19742b182cf059a03c4329882b0cb2164c0ad82c706b214bc25b827704720b84330818284ef17842ac85f709e60a94187816510e1056e28886510cca0b3432e85630bc20b3c20380f1073e194c41581950cb2164c351815d09ea058413b815b0cc21c821dac2a705760ed439f444784de1ab220cc7850e7e13341378794876b091c0b085c88307090c123872080c3070c03087ad0d7e142432e85b9030602c41da86bb04061ae435a82b9028601b403784118d921a5a1dac0b110ae1afa0c1c6d90d7e14fc367853d0daa142416782cd0cb2164c329882b0cba16e4363866f0d821a8c0c186bb04de080c14286b903261b440cb819f099a11ac17a83b507720e9420b854d0aae17cc1cf84d712cd103e266846a83071afc15a81830d691026279848107220e7a0c1c2cb0d7a0a44147892900e9026604c83b30312060a03ac0c901b6195a030c06100ea027c1c9c35910790d7600a801886b30b1c34f42ef8d3e0a4213ac2ef04ea1d7203ac061038601d404f42bd86ee0df427842a586ae0d541dc4277857a0afc36e4273899a2022105c38b082e13cc1ad83b8833b0e2c20b844880eb0b1c03a418987660d641da41838aaa184420c4131813215ac2b8860b0c2a0e4c1d0887507660d6420c40758a1a19742b180750f3a04c4078c50d0cba158c0248119012a024c08a80770ca620ac0ca86510bc219642c985a509e607c427881f3096213640c080f10a0609d413c83b503a6007c2a6859481e306040ca80f1030617c42a6801f033a0ee41ae84be8307165416581d281e306041d280f10ace074c2b7859480eb0a9403a8131825e1e0c29d8788825f14fc29e880080eb1434329882b0ca219742b182cf0bc204bc43881130232011c16582cd032a1994203839f0822199420385530bae15c42bf81c900ea03e41d08433079a159c2998471063504be166850d0ca620ac35181950ca2199432e8563059e178420381c9073e154c2eb81310a0609d413b827907660ed42a6841708860be4302812f0a66137c13941318a1a1944332865d0ac60b3c20385e10ae215fc1cf858d0ad616fc2d5865310561a8c0ca85bd04f6102427f83a1074a04c416580f911ea0454023854d081e1de43c081830b4a082c0c481cb039a1e1c47787848417082c0c2824d03d5103e29e82b50df215340bf828f052200ac064801888131a8c0ca8665080e0ecc2b38417088618142598532854b1434329882b0ca2199432e8563059e178420382cd054a102447b88710232011c165840e882309dc13c854c881f15c42bf856b0b9a01d407c886f0b1e21d203ac19500e9102628686510cca19742b182cf080e178419842af8e6206e43fe42a58a1a194433282cd09d2194c415865d0ac60b3c2038507087e05742a382b502b5065617682e90769057608c804710e217842b585cd0596102443786af10e9056e165827b0a1a19742b185e10ca219941678407059a15ac2df86590b26194c41586a3073e065417684f5055e16f4281858d074a04c41d085710afe169407c8115008e056c0c1815c832b1a8c20383b3076a105c223844305d225d44bb860482bb000c09882a5030a0b6c11c81ea80c3018404f412f8bc215ac2b885cd0afe0bec000804701f20452084c53d102d01860e18061021202f408841098a1a19742b1810900921e7408c815d05961d6c29f876882130b3c163850d0cba158c3288653105616e4084811185961cf2084c5e10cca101c137828505de065c0cf82cb08a61d6c29e876f059a056c438868e80c30b1c03040998746103c1d9407580061a3a030c1c30a1a194433284070cb2164c32d811100ea19fc39f853f0a7a1d3c3aa82cf059a117c05886df0576050c0308109073e057c04c41098e9e02c415d813d025e06543a08665080e13d4084871c832b0e8c20a84310821060e13b819503060abc152445f8a1a194433282cd0e9e0b3c3a0867f080e) (ReplayFast.packedGroup 6 0x6bc273425f8fba097c437c76305961f82316c381070a121a12fc77d0fb2234429e87c90c5a1d24287865d0b7209cc3ec837f070a13ec12f82030e5518b63ec8273069a17a415988dd0f8a240c437853d0c59237606f841091a31df446886c907020e0c36c88dd11e623dc3a44903869a02c420885e891ef09cc3ec853d056a12fc2978291026b04d416f48f391ba1f143be82730fb202f4479872b033614f4287865d0b7216c41448413054e14ba479c77d04e61f641bf838504be23be29e84fa91bb1df41c0838307ae0f7c1f080ef0f62013413987d906fe0d341c2853d09f6143c11c825f0cba1cac2d288f503e602c40cd85e908221d2246cc34d114617a225fc2b5051e12fc14848d18fb2144432e85b90a7a1f641bf8273070a13ec12f872b11a2080c3a448d184e61f641a6853d056a14bc1478879052200ac30680d101b2062c215829f023a1162466c1cb090d232e0e5891888b305ec22c48ab80561832452c10307bd120e1c083850905228e29f81751137108422b4891834a068426846558caa13ba446c7e7017a1b422c3c04d03e2161c08a484983be0a6a272c849022508ce11984e4910b0c743d3476d91361db243fc7830f121de43c687070f0d21b6267801690c70fb420083208f4f012c4a047a187ea2072275c0bd076502d605a877689bb13ac26e84510892057c2bc47998a2222ac3cd468f92ae1422239c53d08e62612273c06d045108b61168532898b057c0248116890320ac48144738852191a0cac19f032e153a04cc19501310e8e26284e685df0e8c17742eb85d61202176c2ed08e50bde0ca868e85d30ba417b413186f604c21dac2bd076902661bd80988be70dec479459f86fa17ca07ac3770b3d00de01b80f48af30dec3d04365836e0d92240c37b09010416007810488e700dc239430f8dd60c3a030c1e500c1008e2bc802280ab128402a46a789421a9a346c4c50d190d7615b835c8ce300ec33844f5898613d203ac0d100e9056e0ad87988d3b14f43d346818e561a72192c7dd0d01010e02183248647010c1914853856a1412425c2ad0e750f1e18183c6908f0e34194483d8e8a1c1c3a64831862e11b22d5c2b705b511b60e486290b560f421b2c4a1060e01541b2846c84a7076c129468984c21a223d6c0dd0c9d0cce1ef833307b512062198431090115e625085788f4b037406586428f2f037449b4795861a11aa129c48f0909080624f88a0804322240eb82530f2a0084100432180860c823cac08300ba22223c7c96d01151d7e21985cc8ebb0aec3a1c4290a5d1c8e24e88a08e2f14e415d82e48e0f136407646e583660a3a36cc10707bd1a6e37a80db0d351b061608720808300fc020829e86970d2c1e846af91421dfa02ac055060e0cea353c055036e081a1b2c36507391a7e0d181b30c491a6e31380c90de91a5e29c85350f110ede29c877e820b022c082829c85d30bb417483b68d13016410346778986224423545498012004c0e240ed862e10cc07684ff109505360a685488ce70dc4489466f8e3e066c381466184da239a31cc0fb053d18d6130825301160a8607f82a087bb040c1f283dc8c5b104c297461581fe04aa2cbc5970aa5184602d820689eb1224232436f82e605a40454071827a04e41b78070803b007417e409181220234227449587c617d428d8495064613d2307c0b50176153228ec4a50a821472305c49f0a3509c6245851a81670e7c2a9854d04e202cc14145f58952228a2f9c4dd09ae21822f8c38d119917be0e5847c87130e2443045ed87d221fa2f0c0a501ed177e18b832c8b9f077c15145cd871a113a2e4c1db053d16562ca84648b7f0e841e645ab89fe11da2cfc3910d4d145605e87a489cf125c232836109fa13e411984e68947128c28a4595805e017a2c7c4950a2d15d61c684f08adf10cc2cf40ed88ee18b4334841881cf039c00480ec85cb0b9416f8169110a0b72172c17304c20b922b5c5370bbd15a62d2879a8aab14dc4224551893a11922a5c1ab051d1416261889108c913d61f183d707ba055c21d42d390620b4a276c49b114909961f183d684ab099412a44c9904620ac46844bf80560392240c3190bae17b223ac47908ee073c2ba831888bf0a6c14e81e111b903d607a80f30aa1114e299863f09d91066219853285ef0ee435182f710c110461598290876b13cc27783910716218a1c9c96f0a190d7612e884684f309e41d28504869713fc23d430f8ce61b9443042ef8a060e9431c42b183720ac2125c2db12da09420e1c6f30192036c32f4119891a119a055c7cf0f3e1a94430404f8386018438786b70a2219742dc804f0e1a244438286890e02111c15382ab0a5e1bfc36d84cf0155013e387804f0a7a214a027c6b70e2e1d7c382853f0e361c4402780b1017a0bbc380404f8a220b3c16687050cb2164c32d861f0ca620ac32e85b90ac61c1c33b870b0d460c3c38084470556013c1c8815f023211440478417081213c426b820b869618d425f404f8a22194c41586a30ca2199416782cd0cb2164c32e8563073e15ac2d5824b0416181426b84f10a660e34222804e861f0ad436d8291051e032406d862103561c4a027c2cd0232044c1658553009e15f4000801d10ea03e2170c0470bdd08360f9818103e105762fa830e80c3070c03086cb02ba083417040ab8156)) (q (ReplayFast.packedGroup 6 0x21e309863d08360d2421c407f8f061e343c084330d0a1dec0878419045a134c03b82cf12d501de049804b119a07c2000c21904ce1e0c3c687050a1a196c30f86510cca072432987750ef611bc14a810f000201dc19383eb0f0210cc3e888d3063617542ed86050b021064259814904f203da03bc2670e0a00041d582190f06143432d861f0bc6141c2018779020601fc03b838f0f4e113c18a888680ff099c167878c80ef099c3c182190e0a1de439f878d0a1a194c3ba86850ef61e141d5850708060f2c000882b0cba16e423782030e42133416685590aa601fc33886370b5a01dc0c9827d032a11ac1d2883e80ef143432e85b9040609bc32d85e3050a02dc05f854f00ee2464126838d10fa0ec419440778a1a196c30f8651030a061c2b383ad089a114443e85f3010e14c425a400184321e0c3c6850d0ca620ac32881c908de0a540878077064e0fac3c0843307421f44469831b028a17542ed85cb0b02178407b818910ea000417d407787561e0c286865b0bc619742d2850708de0a54201877907960c7403b809300961e9c10681d303e10c763c686850ef60b3c0b18591059a15c20e9c1d3063a17642cc4605889a058420a860484cf1f241638266814f178407b80a711d91f4621985be8f93262410c87d50fa20b1c3f780d3084e1f2414e881f02791f56286865d0b720b0416387590e36080c39d47d18432141c1d583af0805124615487008433086443187d109221f3440645eb845a17ac29947d190c60b1c24887850f9b122c4be47c982420a723e2c0c3019e18ca1c1c107070602ba3d8c30909e91eb621180f08f2f01a40a147938996005a159c03905651e3e03381388983076c26082048efb21243274763816204923a4c17702d6022a395c1b7034a193a38bc00d002a005c313470d819e030c327406583aa22ca018c1b700ca00c2123c2470ae9008e24780228ddb0c241e046c992e2193a34ac0cb0f5919de15486e28c6b0aec172462d88520c92311c4230bad187626585fa8c1b075c04545fb801a005400b86328baf005400680170cbd0c3600681be86130c34184835186a2005400b82f08b8f005400b800d0c6113962728284878703bc08b4305860a0f0a2cbc30907910d0e2dc83428b0f108c384405580aa256a282c05510a513e602a886c829b01540a644c180aa18d225ec0550ced120e02a8716820b0154082445f80aa1e3a172c05505c90dbe02a836e88b30154282441180aa117a12ac05504a9092e02a824a801b0154006401580aa0052128c05504a1005e02a801687d3015445b425780aa095a045c055011504e60998138870723541ed43818b72248a1bfc3c1005a0f121bac5390f0d0d5e1f0881c869b0fa444a4343854e0a02051c57d014603e2169c2f5121d097e266868082c311341ab844e8217109c21185e8810f12f41a184c080ab021c3ee851100aa1f74043c08711a21df429c890b0fa10156477886f0a0e19443328629010e097c1c0837f07061f8447f810b0faa136414d868b039611f43e8816105a61b641eb860d0dda0154451840d061a1e5a169c37f07061f2421988d90f99058608587d50fc20ebc3e48433062e1f343d8853f07fa1162085c92b010f1c3443788d10efa05843ee8087056a0ae43a4872b0113210c101408791a21df40b087dd069a1f84044810b0f920a7414d80fb03960dd43a4850b0ca2197433285b90b4a0b4c10187d50e56077c04385e886eb0a3c148818b1155042e1c08383114902260b087dd04be144432e85a511a21df408587d50c5a072c0448749051e064c0f582430e560ac43e8408982161f5431681df039605843ee87e10d92144432882cd0cba16942b185b9039223443be869507020dd41bf8383069a080c2f4872b11461f3416780870db21f24219829d01de02a426283d311a6154c3e285d7084e0f1418d83270815021e0448215010e04cc306806d0822064c01581eb028208e429288368823089c26687d0821705843ee825f0a2219742dc81e509d20e040448087070611bc14e829b03c6004c0c587d102160a3c1eb874904061cac266846708d60cd425742d384be136420c87cd0a7e05ec16f42c982de0b6a159c59703a50996332868a82c3058429c88ee82c30d342f4851909061d24464851711ee13e43e682b30efa1b240b084830e92099412f82470f62101402685fb01be0a9c149819305a5099612f82b30efa091c241874907020e0c13287c50fb20fa41f687b10d9201340b085c70fc20b2429887630822173227cc2b30efa120c3a4858702e21b2427c815904be0afc2fdc28f0522064c05888d68b0f0dfc1c1889a89f31ec430e87d0856721bc2418749069a0acc2f444118f26188a159c2b3117a104414780db12521832241c7e111a21df412f84830d9213e446f87cd0bf61f22241c7e109060b2c3b144838a3223443be825f07020e0c1a684830f9209941f487c50f6202f42f4829d053603bc0e585870472090c16e82b70e55120e0f2810f07960224043829d0536042c009848303c517ee2fd87b10e0e23ca47bc49d0fa123ce3ea84838906122c3e847d987020e0c1eb44f987fe116212fc25f0fa10e1607783d284bf1f6412f838506fe09cc24b853509f123be3f082c70ef9097e12f88d1858e1f8212fc2730fb20dfc1c2877d04be1c3413188ee89cf) (q (ReplayFast.packedGroup 6 0x192a0e9c53503a50866189802f067908360d581bd0c9d08260d581bd0c61074e24b8458835f116c23c41678356059a0c4c309079100a60148310830f00040c0c2c701270b2c3ad4031812600c20b6c1bd035618820b3c1bd0c990006000884c810f06a420740678ae61962000c0670002021c3058129858e1e12043c0870431029e284896f0d15021e03382c70f1624ac03380010f0e0ebc3c086e30866021c3bc805b014e03bc28486510392234c45a877e814f029c4458129019e1912036c4a700d903de06b864e80cb016c2508065067a0c1c44980c181f60a72053c0fb018604a2052c433010f144418b80870ca1025e383860880bf003402f4091929e11f2043c1c9070a0622033c06700020b1c04382710f09021e00085190a6a146c33c832310fe08243c0407786ca1bda036c399067d019e10c8001058e1e2c03383af0f0201b43bf80d90b0e0f12036c3a1125e10cc0e4898d079d019e163800100ce22d43714067858e1c1403386e30f161cfc3bf850d0cba16e410187210ca21994167826f0cb6187c2d281c90f0e1a143ba877b021e01b43c0843307420f3420c8087045a159c18a84d3082e105425984870bd621840e58249012207c2036c2c10002040c1ed842d00da033c06185cf0c8901b6000838302061a143bd810f010e104c2e7864500da050c0a081670265019e10c846f058e1e2c03383af0f02061c39f86e301a601dc3bf4067858e1e2c38287750ef6000414a83af0f02019c3bf80a70ef20f1c3c240678866043c28486510ca6196c0e486650c3e0b3c3e888d3083211c407784df04f2049c07b81590c0a15ea01fc677107100c604b844e803b042c37740018002019c01f880510260ebc3fd801d0dfa00c408e80cf0186222c312403188021f0418b83f90fde0a74077812312a6180c2b9856d101a03fc07d86b300ca18940db820704aa0fa440b803105ea211a00ec03f003a1d6405280d10df90296033803f003a1d6414e80fb0d3e0a4a00ec03f0f1a201440c800100ce0ebc3fd881303a61fbc1fb87c1003a029406986fc803b206428686510392204c3f783f70f820c5c1d386590b26196c2f186290d6603bc07d80ff02460f4c1e8846d086a140c27f847b039600740c980c111ce1894156825b0e75007640987c1062e1acc3ef87ab0d6207fc11c8255102e0e341da884709aa177c1ad8969003903060c981af1096239a052c50d0ca2072418b83a70cb6178c32e85b90c521bf418b87df0f561ac4087816d008a0cac19688db128e0d5400f80c1075202941e840c188ba03040c0847a83a700fc3c688190a1a19742dc800100ce0ebc02183ab08061bf40e9820c84b706840ff824f04b6022a106c05b02da03ec10688ff0c49083607f805b0d660834406416d82da04940b3813882b71a5c419403f82b610041f6806700020a7401f80fb01fe048c163878110fe129412a88bb040e19140db878486cb1ba438386f886931e1434b890a863b20f43aa427d8e0e0062133c1d703fd09360d181b30cbd056e0ad8219858e1e0a106c30700620d9412a86a6832b033c0ca41d38162251a0cac0c30cbd061e06886e282b70004163815b085a10cc3c0810307d60c8c1ef415b858e1e2c0008787053a03bc081878102b61dfc1fb81870ef1056e3c0815b0f1506260e48629079a13fc4a5847a830f0c5c284895707a505b602b816d0249056e34788d282730104306829880cf04e449c806681db1e1434b8978814f03b42708433062e1a143bd8295021e0b3c28486510cb607242f183cd07a61e9c1d480a682730b1c03388c90dc5019e000806702721e2c1f684010f0221fc05f8784829310a42eb413980ce0b1c40c83f9128902fe29a8978810f08b42268449028e02544b5406780ce021c37140a78ae215fc07b408780ce1e0c3c687050e7e143432d85e30ca2072400087870d0a1dd43bd83af0f0210cc03b877f07ee034c2138779062e03b41e983a70f4e137c27083c905ea05241c4832880ef1e0c3c6850d0ca219940e4878707421f44137841908e2159a033c989053a048408e80ff01f600fc16387590e36143432e85b904061cec160813911b601b403381930c4a022c0ee82110321000610c85090ca2072403b87830f1a000402083af0f0210cc14e80ef01f6047446982930efe0a6c38481df08460d3c01783c880ef01dc4c4407f8866234a03bc8c9000324ac000821904ce1e0c3c687050e7e143432d861f0ca2072434287750ef60a54087807f0efe0f941fb83210f021de42198077089e0e3c04383cf059e14343288665014e15fc1168570810f143432e85b90a060ea44768281033e065c06040778866143432c85930cb6178c32e85a50d0a1dec03b8147010e25aa03bc09300960e3c03b81f3065e134c0c9819b05ea15d43c2815b08d5021e28686510cca08b203fc0010432099c3c1878d0e7e143432881c908de0a54087807f0ef20fac3c084330fa2234c18d85db0b020524053407f84ce08643c180010f1a1c1439f83ab0a1a196c2f1865d0b721a143ba877b0a0e11bc1938403079609bc16788ed050202dc05f8197032a155c16685db110a154a000c21904ce1e0c3c687050a1a196c30f865d0b4a194433286850ef611bc000877f07ca0fdc19087810ef210cc03f85cd089a0584227838f083208b404382cf0ab1) (ReplayFast.packedGroup 6 0xf4e0cd81ea81db03b43c440bb817619d21dec0030f190ea621983d286931adc15382b9056a1ae435d826f0336239a162c53d09790b0e001827e847f1c242c384cb0792063423542258e42060c2e141c58a6e000c11f418d816200fc15383e30e7e064c0c68289104623120c6c2c3038a1e140c68705007e0a9c1f1873f0162064c11282890ef216d42af82c4858707143c2818d0e0a00fc15383e30e7e02c40c982890b6a157c1618779058b0f9437142c3807e0ea43c241c58f121a5c3c287b1038908961fa8564838b0e8c384418d844a227c01f83e30056191406582c282fb064c45f403f87c605f401f802b032606340e081c50a921cfc05883db0002038c1de8697058906361a4878b07c61cfc0588193082a063445f441586921e2c1f1873f0162064c390850b0cba0fe62dc82ab05110d2601f834887cb00ac0c980d301961afc322879b0352060a1dec427034313e4297403f832602c41f1873f034200fc3c288bf0f16127c485860b077a22ba112c1a50f09068601f83e30e7e23040c6c3e30e7e00ac0d08645019619da01fc03f02fb0f8c39f80b103260c24384826f0846132c37684650a5e144c44c878a807f13a41f1873f005602c40c981c1038a15240c6803f01a609bc14288230ca613e421387090a1614bc037878b0a6e089410e813302fa04fa01fc0b101c600fc1c2878a807f1cfc421803e87c700ac066864503561e121e0c3e307810f6e3c4853b083a230c297433b858e1ce429c8720841713c427984b1041505e60bc874900010cce1ef83330645016602c833a87a309bc325417d813a05f21e3c41300c10ed61bc85bf0f8d0eb62ca846686ff0b2c3b2435186fe0f0417f8350875314b43d0413786120dcc09b83c881c3038414943a780520f2207bc0c701ed0c1606b8304874b00bc1784395899a0e3e184846a87130ffc00043878e0e1b321c2c55500010bde24785b281230ddc04842ef8a7a141201ac4d709b9006e01a801a812300d4048424b8082092a036c05900d90ba620e8622857b0ad4441402986d600a2138c0150c61057620f890681230124026815c8077101c31f82bc807300ec01a8039012207c2135c8ff0d9108b602b812c841f0e1c19c41c3835606f400c416d836a05b20c2c6c30df5058602687b681f30afc37940b59106070c14840a38a420182023c4c70a5d000e1638003008e0e3c0018001058e1dfc35f80bd1036197432985b90ac620ac01f82cd059e111c15382ab0e42028c138870481471afc3bf8783017a1a143ba877b032e067c3ce8385073e02d42a6404780060004163878301f2028c38286bf0efe011c3c2415b8b3e14ca023c2cb0eb602f41d384470b5e16dc2de86650b1220ec30f8047041d028e37184e9014503e616384e9000600043bf86bf017a206c32e85b901f21c1401f8447055609c439040f98efe1afc05e803f014709e41354003858e1dfc001878901461c140ad82e881470b1c001878900021e0c3bf86bf017a1a143bd826f05960b3416782850b6e208c2c4883b0c3e194c3ce881b0ab2154c34b85f70afa05840518413082e1a5c35f879d0f1201840ac88710ef20e54251844f08661e02051c0bd045a258407c8781022a128c2d1400380020b1c3c1877f0d7e02f40c280a30bfa16bc2db86650b12000c38282cb0eb6011e49587870d16110c4c681128007000416386bf0efe1e0c05185fd0b6e187c41d8589030a104c05e86850ef61e74030826f05960b3416781590ab2154c28a89490226174c2be80470005028e163877f05d2028c1d4870481470b1c3c282a7058e1dfc0008783030a1b8c20a841708261afc05e86850eea1dec13d806104de0b2c15582cd059e056414287210b5e16dc26686650b120e243ce8113037606a42cf85530c8a106405142e980021afc05e82c58f160ab6286865d0b7222e20c2c2c70f0600043bf86bf017a16c4162878b0c360e942fe85af0b6e16f441d81850e0a083e4b08781016a0ee41d986850eea1dec16682cf0bda1de41c682f908a2057c1cf82e90b1a153410782ee830b000435f80bd0f0617f42db883b12c21e041d984ff016a0ee42d785bd058a186c2c1862b0b621e2c342877b0f3a0b2c16682cf0ab20e7c2a985db0ba616342be82ef01f2045402680470ef20bec17b8319092606740c282ad0f0d0e963bf83a50e0a1afc2d8878b07531e141d3c2ab10aa1c821d2c77f0d7e02f43c182c50b061e7433b877f0d7e02f416285830d0a1dec13782cb059a0b3c14285530b6e15f441d80b512c203e4089815904f201821c7c78903261e14461849708cd0e163718413032609ec0cd838507121c82135c19b0d8209aa1c4c6870e1201bc49a88fb045e0854009800b01d2050c0a6814084d7064c0f2819b0f0a1c84266870900c224d447d822f013a09aa1c2c19b0f0a13343904161854e19dc46187430e11000e17b800301f210cc43a816105f50e0e20b838b08a10d9621480f0858b208c240401b803602f4024804d032e0bda0c3c1bd051900060c380010ee60b143c6435590f2197a19fc48f08d101de03b86f0867b054421d43138ede1d9c3838760855b14c423f427184e21e12116c0b704590a56147882884e30b0426681b104e209e6214870884e3119c297849b0a8d096e0db81a50c99095605b877681eb12e407a422d874a))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc39881e305561e0c02d83bb0ed209b417b882f05021bcc0588193119e0aec0738125067e1a24056830700e111be07f808a88a302043c742c388a20b4416144518ffa11443c1445f8602154222ec805058e1e0c33e87fd08a3175c265875d0de50d2e0e486290695113e16f8231029e0274045444581aa21e400c444384c22552220c3f70021001e003863482b7001c0ad408f800e023a00fc007003d05e60038178874b001c1d24065800e019221cc0070cc510d600387488777001c1dd4055800e01520a6c0070299107600384828837001c22f42e5800e0b921b7c00706dd0bee00382fa84a3001c12842f1800e0bc220bc00711250d3e003834e87d3001c1f44257800e095a045c007011510560fe846888230aac137842711da02c40c48808854b0aec21382a487331d6c37084730edd0166253839900b1103e26c895f1061000648f8000866711bc199425384a6000217bc2f700010cfe19f800080ef11bc03b44098f9a00021f5c5cf00010f8e4958000877f1df400043bb898200021dcc5c90001008e011800087472124000438392fa00021bac4f500010c8e2c78000863f11bc1d142fb8822000215bc6670001046608c800084471714000421191c20002105c8a9000107860f0800083b3076400041df83be0002104c31f0001076e0ed800083fb122c00041e3891e00020d0c48d0001067623781e282bf121c000415d890a0002021c46f0085054e23784aa827b11bc191404189120002008c46f095d003e42f8000800f01040088007001e0b2c312404180821a0a090c15f089d00060908811027a00043ff82230f0e14fc4224121824202c40a98209121a1d4a090c0010ffe088c3c3853f024204f20a9c0010ffe067400087ff044614fc3c3413d83421c5409e865d0b721054104875302a600043ff853f057205720d0c1a1082904f609e88728343068435586350ded0686000841a827b105400087ff027a15ac3f4413d8da608243a980bd00021ffc29b88070342238c3fa83a107a2104c09e41a180021ffc0cec43506e9056e02d8103083a223c3a4415384061cd2047c2db0472094407f812510f60a62001c3bb077e04b2000c6f708ba000440884170006000440881530fd2023c1fa82230f0e1bdc21c83e282a7000440888eb0f0e201c09ec4390ded023e0008811011e1fa447588950f0d048637b84e30b8d039e0b7805b07d604b2000c001100d023e00183c4806b06c42074031834a227200fc7490242223a000c00300021fa42cb85c680031054104875300021c54286865d0b721bdc00182030e6a0adc1048753099a14bc2e3806f028605040b782d9103e1b4c47d829d017a064c3b64001800223ac3c382090ea61bdc15582110e69000600086d304121d4c286865d0b72111a000c43f0002000c37b86ab02de007c09282bb027a0b6c0a98054803f1144407850d0cb6178c022805b0f760e3419782f50b8e132c23581fd08c9000e40981a10fd2039c408820901621d4c228880f0a12194c41586a30cb2164c32d861f0cba16e4238843f000600d41c182b9003e1bdc018880680c3023c4104031842e08243a987d30f46133410585c7047209bc49188fa803f0684104875301ce2044228880f0fd2142416780350cb6187c1c180310162194c415865d0b721f4c354838d072211041dc83b30a060b342a985d105f6007c142403582b6057c08781a10fd2039c4088451101e1424329882b016200c422183b9088a056416782c70d4619642c9865b0c3e11c410b87d30f461aa403082cd10421024278835b0069056e0d087e901ce20442848653105602c4018844307720bd423886d30dee033c0618631010e201a018c2cf03421fa407388110162114440785090ca620ac35186590b26196c30f86510cca11c410b87d30f461aa40ce815b072200c4105447181ce204410480b10ea61cd4236c26f120110761f5895885ff0c0443440e7841206843f482ff01ce23ac3c38439100d0dd61048753054e14bc2e384cf05561cd217fc37505fe114421f800108da14bc2e388a10a32132c20e446d85761bda1bac375093e201a1bac43f1142000217fc1a10fd223ac1ba41a188da204417f82090ea60a9c15482ab0f0e1bdc39a853901ba032c0d0863085ff11b4408847104121d4c13780b108f60a0c2db85890bc61b4c3fa843f0d56204c16682cf05fe125438a42ff8fea0f04228880f0f3a19c434887bb05fe171a23dc46d044611ec3c34471882a11c43dd846d10220fd444a447b912e2042238c6f704121d4c236881104de02c4228880f050616dc30f82230f0e0aec29c884d086624842e64439857614e421c446d84121d4c13780b111da0aac37b873501ba032c31888070612021a22ec4290b8d114640382230f0e1bdc261853d0eba171a226c427098614f42ad43e585720b12104c20907c90b8612182e0887314bc26585c684130ad4104415d82ba171a21ac41f0b8d107620084ac8413201c37b828f117a082220dc53f0ffd0f963c3898b07ca1bda20bc813058e0dd220ac2230f0d0f9606f88eb0fd109c6069897a84470b1c409421183620adc12c86ab099a139c47d85ab04460dbc10882708437066c12182870b4e086a181c2bb058905f6181817d08d50f8e15d8427062314bc1e480a1001a0c421edc4db039e11f2124c24903e1) (ReplayFast.packedGroup 6 0x90c158872886fb14e40074137884a04da138c16f04e10dee0bb844282f3020c0bc430587ee0c12070c53d01c10dde21f840286db10fc2064355887e10aa1a8c43f08150d3621f8404867f10fc2a3433d887e0e72198c43f07350cb621f843a8047115c011417b82f6008a183c3fd00450be622a802285ef0e5c01142d3883e008a0b8c17100450b2621080228587151401142af87e6008a154c3ff0045093629d802284930f9c011424787e2008a0bac175004508fe29f8022812b008c1f7809481c314ec07041d1802e005400685c0825f04bc0cac1890fb5019e033850e825f141c0e8812f032907a61fd802283a3001400787ce82c7228428b853701c104be3ed8543047902de450877a800b07443e180050e1606243ed87cf11d608043bd400583121f6c3c8807b00f21a4c1bd837d06f20ddc11f87c7076a0e843038603039216e42b985770b26186412487af03e22544196847d025e1b1c3e782f9039a07a42808281050a0a9c05b83b10aaa074c00280230fae1644225824702c509261bd823f076a17fc41586070b721f1c1d081890fb608b43bd853911621b1c2758413088e080c15387290a5e13343e7423f847e08f40c4834d0fb508fe0c487db06f20ddc3d7823d0a72237c36380bd009a0cb42ee85e70c5216e42b1812f10e214040ac85850d5908f63bd822d858e1f7a0f8c37b06f20ddc026832d0bba072431483cd09fe04ba0e8c18903a2008c3ef87db07e20b1c428877a83a3074430c8665080e1f7a0e8c37b06ee11240c487db087e0654209837b06fa0ddc37581d105760a9413f852f096e114a0e8c43f01c1065629c80e083131f7c0b0c393080d05261bd868b0fbd04be1bc837d08ed0386070811f858e2132070c3bd0f0a037e184823e813b04cc045809d027d002e009800b01c5035621a81d7023e223a05ac4a70c2102b60bb822c808f16841444023804626043c1402381aa011c40185390a32011c40180230e461ff2011c0230e9e0ad414780b5008e200c011874f080a0384056802b01ca02a43fe85390a2e0ad40078333067a0b7a056c0230e9e011c40182b50a720a3c0a4852f114211843fe4047808e05244c08783015a04bc40080df00461d3c15a81610ed20a4416f816b030f249c25f416b85ba05ac12b41618596201207cc04105dd011e4c08783015a008c3a782b5008e175a06ac7fd00461d3c15a88790a96197c06a8186815b175c05684cb0ff902b63fe80230e9e26043c182b5015a1c441478193052200ac2a582af01aa197c12186cf01521e6414e87b712321da40e882b6808f2004097804681bf26043c180b580461d3c15a829100461d3c06f86f2815b008c3a780ad01f2220a056c0230e9e02d43c188eb0fca03e405640d580461d3c06a8354816b008c3a782b50169038601188570e9d02b642d865f049a038204ac2e906a1008e04a802308ba02b418487fc815b1cc40568802829b015c095414785b614b41714131886a04aa056c2e9079209bc155893a812b1bcc22e8023015a1e0c09880950e22096415c89310bad04c622e8023015a1e0c04a871103621ff204ac803012a142c32e85b903ca0ae413d82e90a5e09bc2eb8131050a02c4379818900de050c0a082d902d224c42a481328263064c1c787fc823302c414240ad8046117440182a904de1bcc49d842703121ff204ac4cf0bad008e01182c2811b08bc0a640238fca117440189810f06213c29e812f0046142c32e85b90b4a09bc101873105720b2c3b4808d012a0a12046c2cb0ed21e0c22e88030a1619742dc82030e620ae42d2808d012b02c405e86cf0de6233c047408d88ba200c285865d0b72080c39887fd099a064c16587690f060ae42d281e50de60254056808d0d9e233c164808f047209440ca81f101fe021c0ef80450256119c19a8010811b1e0c04a845d1006142c32e85b904061cc43fe84cd033e065c0c982cb0ca620ac087813109b2023423582cf05da0b4a056c09505961da422e88030a1619742dc82030e621ff426681930de60ae432d85e3028e1b3c09884d9015a04640b0413188ba200c367850b0cba194433282cd0ca620ac2d286a10f9614cc167801b049204c204ac2cb0ed21174401850b0cba16e410187310ffa13340c986f30572194433282cd0cb2164c32d85e30ca620ac2b186a10396079c0f482cf015a14cc27881470d9e209c04a8130828f0b2414c80ff04a102b626984d90232057c23587b701330c54499408d8a1619742d2808d0e6202f447a87b70132064c3fe84cd0231026605e850b0cba158c08a80490226169435087cb03d608f40a38164811b090c1e940239302213c3f2845d10061c4401186cf0a1a19742dc80990ed2111c3c1845d10061b3c286865d0ac602f40568113022a02340a386a10f960cc2056c2a701de223c15586f30e620dbc12c82da81332604165884e8047260442780ad08ba200c4c08783109e04bc011850b0ca21f941d787f100e21edc02d809901ce081425087fc81cf0a8402a40998ca20ebc3f880710f6e016c1d08653105618a426c81cb03ae11e4132843508b6026405881250de603fc15d8055059101c631484d9062e17bc20740239006142c32e85b90ffa0bdc0f1807101ce008c1b68193034a197c183876901f60ee2183c73104db0aac33040e783b602b6165876880e3)) (q (ReplayFast.packedGroup 6 0xc2411680e308460f24066817d007e007404a8461001614bc29e8755075602dc3768193006620b4043871d04861e6435d811d07d60442066c1ab019a0d3a01fc0e30846002c18483c9007e04de163882c81bf1e9436f400b905a002c16380de80170c24071842307920a2c376822d02fa20b400e82bb057206fc0c5800b023a074207ac0e308461bb404a846100660c9c184882d058e125c0fe851303660f0406f852f003a0ad418e40e3861208b404a8461032600cc0be882d002a005c42e82c70c8a007439281b9056a216434080f101b6042c29740db8a7214f4192827701b3090c3cc4095806605f4184846508d206242658273099a149428f819310ba1a0412183c901b2145c07887990d3100ce0be830901b6119423481890996130c292822d0356005437682f30c120e0c1fa80330129036e18481f108d608b407180db0c12005421183c901961ba206dc1f101c60c24235882d03561d1406d82c70ef1038e184846b045a05f41d581a10932127404a8221002606ac00b84230dda0f241fb833701c604dc07a422d8056003421183c88443025424e849903420c24235817d075600cc211834f0dda0f2419b80cd06e606fc11080f58a5e0cfc00e80b6806720b40be801510ba09dc192803305ce0b1c26c8645003a1c940dc86810486143432886590cca164c34582cd059e13bc278843101e907c60be882d096e132c13984cd0a4a005400b800d10ba1a0437686090486068404a83e10ade18ca0c6c2c70e1105f6184882d02fa11942348525036a0f2441482c7003a06320bec309105a05f423584cb0a4e005400b800d058e1914435801d105105f624f81b7034a07e40da810b061220b41e4803502fa190c05481d1853e04420bec19301620ab201ac82d0eae0b1c3c5801d861209ec01a818902fa0074235839509961a6442e80890d0100760e882bb0612042c1e480d304f600d40c480db02fa0074058882d0326118429781f10e321b5c34a808706760aac1218649051107c60c982ac83a30c2413d8035031205f408583c9016217a437d84cb04de142423581618702197201ac309006a05842f486dd09960aac137846b08ca064c0be88e70df505861848035003a13a408583c90162058423284690996147c448868104de242c480869482c30c2408583c9006a02c40be816108d6132c11641618196037405881a50d2a11b430b401d8612042c1e4827308d61194015801d0936069437c827701960d3a00ec273061211940be810b079211ac0158161021e0744226801c83a31be440a80cb08220064043873682c30c24139846502160f241d5827b02c2010436a80d30df1007618483ab04f6130c235801d07921a74015800b037d05f606d8327092e07440fe40db8612042c0f883c9016208f4184810b079202c40f8846b0056036c37487bf04de032c304808711da0aac39340db861211ac0c9810b079202c437683ab105a06842508499012a0d5c19b824906e6036c40a86fb0ff213643ae806f08320cec1fc866c81b70eac184846b0326036c153817c84930c942f482bb01b508f626584cd045b1a64236868083e30c2408583c90a72127437480dd01960aec30487930a5d07460d98539061220b408583c100ee0a9415d87070c3a14ba0d9c2e9048e1bb20a4c09f0996052429c81b282931c3c04f87ed02920744008869d01121cb20e8c7ed04de027c265830108d6142c0c9865d0686036a0d9c75d0ddd05ae38382a882c320b4184818902c2125c29c849d106a1b543d686c50dda0f041c3824682c30c240b580e1098611ac0b0807b03260c2441682a7057214a437683c9023a00ac0df818b053e09bc473819585961dc20b0c30902c206220b5c309031205ac0b0c6d70f5a0d240b0416b86120624008816b07ee14a440e418988ca11a426584cd030f005c186416b821605860b084cb0986147c04f80f10dda20d42204161905a14bc29c823f0a7a004409786ed06ae0fdc36686d50dae029e21980a6825f1fb436587eb0a16136416586510eca199420c83af0fc5036e4168161025e142c32e85b901b60dfa0b0c1490216027a0a4c429003904be285865d0b72036c387826f04060a7414286ef0e5a207c058814100de027a06dc3c9016222e205bc82d05a21c943a584230dda14bc289823f0a7a219c3aa801109b20d5c3a68393083102ae0c3829080fb1c04148892702d901ee0b582de80f305643fb4005847a0014055823f0fbe01e40b087da80f3092428c403b85a614ba002c03b000a1d1c05b822d0ef60af415a8347068a0d0403e807b00f2036c2e088bd061d036e01d80050e8e08b43bd82b5016e0d1c1a2834100fa01ec03c81b3051a036c18740b783121c2c05583790fb604bc3eb822d0ef614e446f85610d8e1ebc34885dd0cca052401d40ab8f9e02dc0ca87d703121f6c05587c7007612743d787070fbd02de0c487db0fbe0b1c05b4195831204be3ed87cf092e06243ed8535007600143a3827f05de0b1c3bd40ab832a1f1c116877b047e02ac36380f985521462055c77b047e00ec1a38345068201f403d807901f207a43d781f10e16242c05540f98ef608fc28c403b8fbe0d1c03c807d06820d1403d80ab025e1d1c01d870b03c606d4234800106d2074201dc34700f201f41a0834500f602ac163877b025e1d1c07c87d70076) (ReplayFast.packedGroup 6 0x19740e58563006a0d3c0b380db05220b7c0588078806b0ad416889150731007600081ab056a0614148401180220ad4000882d006a0834165801d0ee100d615a8001036a09ec416803500fa0b2c3814035856a00040d581bd000e002c41680350a7a1264304801510f21d7405580b6806b118c0dc81ab037a00d443c861705e618240e1829104860684165816709b2142c32c8593053a13c408e811b041d00d60dc81ab037a064c01a81c3059600743b74035806a195c165801d0d7900d628886510cca00d413a80b703421a2c0a5803900930b2c38f403989b2144432c85930cba1694121891903e600e427784f1039e012425d84b90af2024205bc2cb0ec100d614889270c2e0a6c12188ca803b249c1484011856a00040dc81ab036a001c0c9800b08ca0bbc1d2801510f20d9c180804f02b20a4445e80b10dd2004438c8739102a1b5c12188a68023142432e85630db621c435a400784e620b400084610986132c00a800d002e0bcc1c184d9058e19142668681096e001c414816d04860044450820c8023195428440078002132c00a800d002e20b41638645099a1a0428f827b037e242c00386988003002c41682c7006a09bc0008011019a038c00e84cb04e6133400a8017001a02dc42e868105e2066c1218469082a1274304805f01e2237c28c816b0bf5017e05e8649050d0076005882d058e00d400880e3003a11ac233852f093a0d9c02f40e38a720712066c01d002220b4163800b013e0edc432401d8022000401a882d058e002c2938467044600740a4877e803b00442938467093a20b4163801d0ef20aec374401d800220b4163801d043e1c1200ec0350022149c233849d092e11ac17a82230a4620b4163801d010a0aec046c8df0a3201dc15440858712146200ec2a7003a1e2435f86e309920b042ce8224803b0a9c15d82b90d6a1b7437c84c90336090c2ce879a8023000400e882d058e1a64192878b08d6119c180808500220c0c37d4085803a20b41658771064a1a642358301061619cc2338001001600d419282c70f16038c3df832506ce1c643f68523010a1ce4155819b011a0efc14e82db01f6056428a86d6811b0b64496804f011a0a72042c227046a0a6a000c01d105a13b404282010d320c9440a846b0276000418580cd01c71d7437d40cd8f7e08fc38387f9059609ac3b84085905a0074163878b0e12127c47e404b90ce242c3ab4035803a20b4163804b006a22040c0882c809720b400e82c7009622043c5882d058e002c14782930a4e0ad415f892708d60e14384830b01c9012e416801d058e00d643388290e4a00ce06f873e803b002c00e80350e4a20a4235830108ce19cc019882d019a01040f1875502221d1428487010cb6178c17a8725010a012c11f80df8eba1b7a025c2cd059e0e34194832f009619c2042c74b0a12194c415872506ce0bd443a80b1010a1b7a066c01d006a1c94414846b060220b423385090ca20c2c019806106061b7a030c7450a0e1d5400882cb0e7a23fc14e8071069e041c3a64035800a00cc168882d0a0e00d415382c5016e132c339846b08ce0bd418083670a5e08fc06682ab0cf61cdc393838d0a12196c32c85e30c3e164c16782cd06520cbc06f801109b2079403084f081bf001433d81e30dfe0134025867112d61d7a066c5070452089c11c8259046a004414d850b0cb619642f1859305961d843b7838d042102de00a8017001a0bc4155825f08d500d60198035002a005c00682f108d6133428f80070d01026e1658646800f142c32e85e90b72001c101885c811b026c0bb808101f60bc40c881df011a0384008409b85360a7407f80fb01160774178408786f60fa201ac90d04de00d2042c2bb007b050440f829c806b02c4265846b06ce0d8418086730066002c4168507006a13b4000813d007a0aec3ae814102860dbc0b4823f103e05bc196836d111e0f641658312807b021c1bd83e9012900d601a84cb08d60c2c18084670066002c41680850a460aec01e80878a1a2094043403d86c2141c01e817905aa10d416586e105f60a6c008823709f500f6058836706c2141c01e809585961b8201ec29d01fe040c07d843d05e2008c1bb812d011a00f40c88083042502360ef801104ae0b8a042c0b1006a132c233846b06160d9c18086730066002c41685070a5e0b1411f80110a16194432e85bb0b720a04042808d01360bec04a409b8162021c0a0881f053a0256165866e811b020c16d817906de021e37786ad0d69021616c8233009e021404d812d024a0ddc07783d5075e057c14b866e810b00f4134812d024a08c41bb83d502bd00fe042810c806b132c233846b06160d9c18086730066002c28383e5057214bc114822704b2094412e82d9046608d4008803d009e057c190826f02021d8c4764033803a00cc09b87090e0a1cfc265867304de11ac1b3850f0cba16e41018721006a0a0c05886e3058223ec49a8141011a050a01ac2a70cee14bc114822701c20874117821500260272019c13709da20b43848789099611ac09d800106161de404985090ca201c447f878112e20d3a00ec82d06b20a3a005c82d0612002c23584cb0a4e0b1c384801d0529002e0be8309032608b40718423079203d4066803500161c04137801d0e0a1244473400b81c6108c184822d0792033401f801d01be))) (q (q (ReplayFast.packedGroup 6 0x8609b800d000e20b40c680210f160d3c035870500161dfc00081930a1e19742dc803903721c8403886bf00821e240c1891903960b2c31c875a808300040dc872100e21afc0628007105a063415b819300820dd41b080750396246411c82910a4613f203ac15d064203f414f809280e3001c416818d056e1de4287865b0bc619742d280010326013406c81ef0f12072c02083750132057201cc78b03261cfc0df826f122e00e435f406b801a1e2c000819300d5008600681370f1600040c980210e0a01ae0d881b500c31c84030873e8043003409b878b00161dfc416818d069e001c000819303ca008439f81bf04de245c35f8843007309bc14082850dc60a9c058842900de14bc0a180e1067e05c2010c00d00161dfc3c5882d031a00040c981b90e421dd428586510cca0b2c3ad80c10d7e008434687890d160b3c01c40218a160b2c3ad865d0b4a1dd434287790f36013411d824103de072c0e682cf05460084077860f11e9001600282b28037001400d4069800a25aa031c005016500de0028036809f001423a4049800a059201ec00500c500ee0028558804300141cf4011800a154a006c0010326002c416801100420794024800d013e0c94392818704de245c0788843050a02c42f4816f0a1619742d282cb011e191a006c0490042002c00880070002064c416804f001a00ec01e86b5017a1bba01ec2ad0df500ee0c9875d0146056401d803d01de0a7413782851046194c2858194807b0ab436b826f09c900ee21481e5016200ec14e8929007a207c0df8027028100ee1bf80bd012100360278007009200d4416800d0042002c000810f0076065404a875d01c201c4097403b809e001c0248035105a0034005829d01de040c07d803b0fda1fe41d08433079e180433486fb0eba038434588148077013c0038049006a20b4006802103ca00040c9850b0ca219740e486650b7201a4219803a80d309bc10182850e5e1bc4058803c807720b4003800100161a2c14d892900760e94118846505ba0524070842e809f001c0248035105a002c00887570e96142416586510e7a0724027829d01de040c03f874c809f001c0248035105a00443ab800b001a0084284865d0ac61944332862905961cf436f86bb0cfe1d041a981e508521d74027853d053a0dbc3aa829b01de08ac26c868b039613140d78578801b012401081e5001600440038075001a0adc03587570e8a142432e85630dbe10a43ae80690d76028c026815907860a72034c2fb02de01a4040814280d7001c00682b7009201d4010800b002200040c9806b0f7e1bec3f681e5032618b403e802b01060bec03480808107249c0744081810205cc027813f018604ca03ec75d01c22054137803d0e720aac121805f00fa1b5a035c06b04de239c28582ab0cba1cb437785b9023200f2035c50d0cba16e41378203050a02c405e806b0dba1ae4214807d85f605bc3cb406b807a1ad417d808300d6097441b403d885201bc01e400d80ea012401081e5001600440008193013e005400b800d064a1c940c3826f0bd2142c32e85b9050a02c405e865705f605bc2284075905a026c008882d02220124010800b000220b40ca837f00e309bc0c9850d0cba16e414280b1017a080c16586e10e3e1af4214855c80930aec37d80110576012436f403b83160672010c03b0042087c008803b00420aec00382ff0df620b4291807d000206dc0d2834f0092142432881110eaa1d1403a807112e21d3203ec0070936098c49f846480eb094c0ed891b0641012615380010326162a01dc007000220b400a801710ba0e9423281f905960a6c12d40218022001c000882d006a00ec0db81a5069e012401081e30942126c0fc87bf102a1c1c3fc891b0329008600081b7034a0d3c003882d08ca0dac1b3830106c206540438021020a1bec0b98972809300040d88193001601243a5872d00c309bc15588e6809320b400081b7034a0d3c024807503c6128424d850900c2194203ac007006a20b423282f506ce0c0429787450a7a1d541c685090ca2196c33285e306520c541c1831d0d160b2c21686d90e7901262868007006a20b400081b7034a0d3c0d881930ca2197433285b900ea02c405e804908ca0dac1b3830106c209bc165807d118e0a0203ec08700421ad41b78142809306c40c981e30942126c024807d0e6e09b43b7407d8d160b2c21683130d7a03f4199407584de0584000404983f20a6a01dc00700221c0438c801d0002064c005870f04de00ec29085090cba16e41378285050202c436d82ab02de247437f403b922e1ada008c001036a0ad4008816d117a1b6a01ac23f007500763ae86da8023004400e882d056a00040dc81ab037a064c01a861710f21ae402685090cba16940f781cb122a012201ac011003a20b415a8001032600d403a807d10f21e64048c2cb0d7901f6165816680eb004415a8001035606f4148807d009a01d414e80a90c5d01f600e80010326142432e85a500f307b40e5829a806b090c03c88ad006901e641682b5000206ac02682cb00fa0a4403c84450da901e615a8007001614f403c852e80fb1af443c816680f314f415a807b06ca02aa01ac24304720ad4000882d059600d443c81c30a7a0b7201ac2b5000e002c01a80f10daa1af429e875d015500d615a8001035606f40c9850903de) (ReplayFast.packedGroup 6 0x764478130801f0074012800f04021ee2012c00307c6016c0ad84a90bea21042008043043100760018025003901b605683e8805b223c21a8124804b003c3df805b01f6223c21a812501861bea007c003001e040c447802d086a04ac09283ed005609aa007c003004a03ec007801d8e56202a007c025001e007c07f80fb064e000c1f182a900da01cc0db81a5003200743194073804a03fc007801f00da0f8c154806580ca1fca036c0550a820b8a032c80d0e0e2022007c085001e015e0bb83e8801f009407f805501f60c9c00183e3025a00ac039808b05b6015c444828b00da019447f800f00ed01ce001812d0056009407f805501f60c9c1f1806d00e6193c03288ba80e7015c036812d083a009407f8055000600ac07d832700ee06b40d1834f00e501de001802b004a03ec44b80ea80e70cc4039895480db04b428e80030056009407d864f034a202a032c64f034a054a02bc23f002900964478435005a04ac001888f086a009414c81f5047e0b8a012c025111e10d40168125064e0ddc44580f6804b00b401282a8805b000c0fb8298804b223c21a8125120a222c1f18327000600ac012800f801e1f14061827c804b01dc37e401d812e1892001c003010201e200ac01d05c5000e001808703aa075c04680150a72020a00ec61500a90056001808703ae10d400a8025003a1fea00ac103029a005200ec02500ae1f04001808703ae023421a802500ae007408d80ff00aa0b6c04580fb07c60f2c02181d500ca02d41e58043005a189200ec01d0255015e1f18003010e075c21a81cb00fa03bc048402587c6021c0e5802500ae03bc036807d862e0d2c497406d810e075c02b8003011a03ec01281d507c601f406b806c80fb0f2c021860900ca189a036c003010e075c0468057023603fc02a843505b6022c07d83e3004a0f2c02181d500da1ecc31d8065016a00b2036c0ef0a1219440e4807f047d015e001808703ae10d40484025804a000c04381d7011a10d40ea83e300ae04ac30a80fb0206015404580430f6a18cc16d806d00ca00b6016833900fa0bda02bc05b00ae00543da40258006021c0eb8435004a0246042812a804b0f8c19385070006021c0eb808d086a075407d80ff0206046c02a808b0c660b6c103802d004a014427b81530a5611aa046c435015a11bc093408781ce07fc042c05707d100c6018853d047e029c3de4031814a08fa001c00300b600c407381fe806300c4001840100b6007c0ea808501f603fc32780550d4e202a042c1d5024a020e38686fa800708fc00f83e3075e020c0ea829d01f603fc091811d00aa081c16d851306ee14f4295800302a5020e0738299024607fa03ac13d07ba031c03a40318062020613083e8806300c400f82da80630f8c16b83af00620c1c30880b5094201f615d85090ca21bf43f9843304ca1be2018c2d707c6141c018829d0246081c29e815280eb18cc30480a50c4900c614e852b075e0b5c283801f01f6048c08e803100060ddc11f400380ea000c235407580ea10e203cc0d505c501d60db879480e30c1c43b406b8a7a1162025c05b07ee04b2020c0010ea100e6161817b05c500ce00086f48043015416e401d80b61f0200ac93d0835003e06780c30c49002e00087e6800f066c121879b0dce1a42000c82d0002003428382c7000e06d424f81630095001e006882d058e001c000800b003a06f40d581b900420054382885d0a72215c15a8519001e23a4297813d00650056000801d035600840dc800d105a0b1c0038193002a03b41c2877909d2060c35f804d007207f42048465062a0bd419585690bcd00e6006882d058e000400e81ab004200543bc83850d7e013407681b90306064c26c82cb0eb619ac3c080390b3601e201cc3170c5220c43d4847c802b000400e81ab004206e40de800d000e002c29c8857056a003c47485190a5e04f40198015026a0d5415480e480670ad41a7803510f202a41a683df065a00fc0a88146803b003441682c7001600743a5877f006605240fe40338016003441682c70d5d007641682c70066007439f800d105a0b1c00580e3000e00e447c852e80730b1c13c86e2803b000401981a90042003400385390072007442e4021801a001c000849d0042119400a83a4807300cc003800d031e002c01c846506ce0eb201cc039001a00cc15c81d3000e063c29c8001037606a40c9882d03fa0104035807500e2237c1b286b480eb14e416980f901e101c603b842904ee1c1c2fd406b8a72182400a875d0dd1010609e826f082602f414285b70b6a162441d855f0596258402086090ec2005416989270f6a041c36c80af00c305541964041809a21c408a81ef076602ec0a281cd05d900e600680070a72037c3924033801a141c41682c7000e00040c3803910ce00ca01cc00b001a20b416380e30002061c0038039003a1c1201cc0010016003441682c701c6061c00380390e421d7436e40398002002c006882d058e038c0c38021000e0aac01c875d0dd2001c005800d105a0b1c071875d000200840c9837d040616d42af831f011a1be4121879b0d6900e6005800d105a0b1c071826f0002064c07681830ef2017c04286be80430034003845e801b0004416800d007200840d581a503520b1c3c587210e7e02243824039905a00340008193037606f416380610f15)) (q (ReplayFast.packedGroup 6 0xeac087879d033e065c00d8011104e153c0ac83c704a9003602b876b00da002c29c880b0a7a202411f884d0da2000c389850b0cba16940218053009e00fc31383a30096029c3f94007821e00143a880b1000e2232005c00b00da0b7c0288020800f001c08589430f71002e0028751001a002c4ae858b0e2600143a8800f0da2002c4ae800d00b612dc168880b00aa202412180170a3200743f383f50f721e6c0038046803b01544048243000a1d443cf80bd0bfa16dc2da85891076157c3ce86a30f360b843dc85610fe60e8401240178e26002c40580551012090c00786d1000a1d444ae800d0a32091c0f487e700b21ee2007c713003a002c00280890ea100360028041001700ac02d40058016047c3c28005056a01a438b400b823e1e14002823f001a0ad4005852f006224941b88065004600d2005c00b000b003c405811f0f0a00cc404803d0e26015c42b8881016200e434d801703261b440bf82430a22194432e86590ac616942c9879d03d600b442682cd059e001202bc2cb109900f608f8785057a1a6c42b4033823e015c3c2402d9012090c426879f0d4a136400a84f0805300a40168034801f047c3c282b50a722134165800f0ed5008e032803d00460914019401d803a202a026c04d00ce17e202ec2cd059e018a020c2ab0081015e29e800109d2015a02dc06f0e2d00ce09f803280a305a4019404f819e00ca024c1730065010e0b78032807f030c019403d819200ca01cc0d1006500b6016803280531094019402780be0122007c027053500263dc84e90da2143c32e85b9001209bc019803d050a0b940c9851f005e013c028804306de017400740098da21ee440480390a1600f400480330cb6178c058888d084e00fc030838d0a0e0f241e282f500520d442fc83290286011418a836f11fe1b641d2800e807f109c00483a7028100f601c82d1000e11b201cc75100720ad437240398ea20af415a8627117a00ca003c0bd000e00ca01ac14300650096121826f05560f44101821b06be16d42d4803c80330a6c14e81e10049003602a800d0026015400c805b00d601c401a82a7056a0154169800d00721d4401f858a80e30154006871680b7093402d806b00df1d74019405b90ba016c036c2bb0065016e02d871680d713a4139401d803a0e2429c806a805700ac38b406b806605bc320401d912a0072034c02b006901960ba803280bf19c4348806880b7126c035405984de017a02ac0bf09d2015407684e90a82015e37a82730eba1c5a013c0270539015616880bf002500760008012800f085c003400f801e0072029c08f00390146273801c809f16ac00e404b84960072021c35d003900fe10b85e480731a7400e4031842e1342017c259003900b6037801c8057133c00e4017834e007200ac62904ca13641c68391071610cc21b804f08b615e417583da802704a4406400b85a60b242f4400985720072003c00b000e0aec00a4007802a001c00088dd0ea1001e00a802b084e0c9c00e827b002e00b429c853d00020f141e482f50052050c0a0827102d20dbc0b982d900c2207c1a8813307be00240098315027a01740e3802f000e2022017c1d903fd001e1c683290bc6196c28886d7000e1c62016c42700020c4200bc27b002a00ac21380cb005a14e4000852f005e005c1b484c70782019421385390a5e005c263837100020c8c0e082dd125a00fc0c88231013900be06580dd0c4d00b600e80b108da0062015c015047e05d40008717084e14bc49280a106e2008c0658245027d009e22782dc804b053c045401f87c2082410583d702ae0cb200ec0010e650066000880a802b00043c2400f849e099a001c085004a23c400780190006007c00e80ef01f6005447f802d005618cc28486510392009a016c01f00d9005600f823f02f6005200fc02511fe18e400f802505420154001802d036e253416d402d8c66007c012800f00320f8c284865103920a64077811d12a60c5c3048071004f01fc3124025800607d40eb843505b6148c17140198032014c01880250c7603ec01680c30ddd009600c8031111210d4007850700060f8c0db802f0056009c016808d01fe040c02a808b0086014447282f906ee0164012403180a62224007800307c60ebc01c804b036e00ac01680ef01fe01540458205039623943f9807d00621f02029c0030316039c45d404b810200e402582af040a072c02d83e3075e18cc304800f00fa03bc03a802c809700e402d83e3075e222421a800f003a18540778055117608143048633039601f201cc3e3075e010c02d8889086a0fdc0298615082e015445d4019803200e425080570096034c37a4039803212843f34025808600bc01587e707ee0c1403b80ad06720d8c19e4019800607e40fd800f0a0e0f8c03980190c7200e40db802b02a600b408180248073000c00781f903f6141c1f1863b034a23c40a980258fc61fbc05280388033016c01280190c4a003c1f185070006064c0d281a302a613a43ac810900f60a9c2c54019804a016c1f1813d07ba01cc00180190c6606943f9401980b60f8c00181f903f6003c03c808300720064207892e8107000c0fd800f0a0e0f8c0d2803902a501e600780a507c501de0bd82af025901ce00187b300b601cc30481b70f7101ce00181a50f71016e07d80c700590096001802f0459) (q (ReplayFast.packedGroup 4 0x202c29e8809047e213416887510f3e1a9402b876b0012000c368850b0cba196c2dc861f04de0aac23682810172001c0cc87f300ba10cc1c88120800700143a8800301121c4a004c0570ed601b4005853910160034087850b0cba158c00787e702160044389802f00120b6c0ac804900a2022c09c81d701de044c08b80b1008a0f241e2833504090046007800b0a72202c0028751047e2134006850b0ca214f440482cd059e09bc32c85930cb6178c32e85630b7218a4168879f0d4a005c142879d033e065c01d85db0032004405384d9002a0c6427881e708f90046352879f05a2002c426823f0a7a202429c880b001a00143a8850b0cba158c32d85e30cb2164c32882cf059a003c00b826f0b720a140cf819700321ee43ce80110a9e00ec2ed87e703920c6c00f87f301e60ea200cc79d0076174c47a804d10e200dc17e802706b617c200bc00f0fce042c0058539101608fc00680570ed614f4404884d0162005c02483c9078a0bd402687b907c21fcc0538018802f02c400787e700da00a438b400f801614e440580050ea208fc426800d0a160b34167826f0ca620ac32e85630b72015c3b5806d0f3e1a9405e8285001e1c4c01782db02b20124028811301de04e2004c0570ed601b40058539101614f4404823f000a00243a8400f817a) (ReplayFast.packedGroup 0 0x2004c002800b0a72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h28 h29 h31 h44 h50 h52 h58 h59 h64 h92 h125 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u93 := (R u29 Z1447 29)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4149,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1018 u92 92),Z2269,Z3719⟩,⟨(R u71 Z320 71),(R (R Z1310 u28 28) u58 58),Z2630,Z3904⟩,⟨Z526,Z1750,(R u57 Z2927 57),Z3981⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1997 71) 101),Z3430,Z4071⟩⟩,⟨⟨(R u65 Z64 65),Z1119,(R u126 Z2371 126),Z3763⟩,⟨Z386,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2689,Z3925⟩,⟨Z579,Z1813,(R u126 (R u125 Z3187 125) 126),Z4002⟩,⟨Z891,(R u57 Z2067 57),Z3512,(R Z4092 u50 50)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1194,Z2437,Z3828⟩,⟨(R Z462 u14 14),(R u126 Z1546 126),(R (R Z2779 u50 50) u62 62),Z3946⟩,⟨Z703,(R u37 Z1873 37),Z3308,Z4020⟩,⟨Z912,(R (R Z2164 u105 105) u122 122),Z3613,(R Z4113 u127 127)⟩⟩,⟨⟨Z247,Z1225,Z2580,Z3868⟩,⟨Z486,(R Z1656 u95 95),Z2824,(R Z3963 u14 14)⟩,⟨Z777,(R u101 Z1932 101),Z3337,Z4038⟩,⟨Z961,Z2251,Z3654,(R Z4131 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4154 u50 50),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,Z2273,Z3733⟩,⟨(R u71 Z332 71),(R (R Z1314 u28 28) u58 58),Z2674,Z3912⟩,⟨Z538,Z1755,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3986⟩,⟨Z833,Z2022,Z3437,Z4075⟩⟩,⟨⟨(R u65 Z68 65),Z1128,(R u126 Z2375 126),Z3784⟩,⟨(R u65 Z415 65),(R u29 Z1501 29),Z2693,Z3929⟩,⟨(R Z596 u92 92),(R (R Z1839 u44 44) u52 52),(R u126 (R u125 Z3194 125) 126),Z4006⟩,⟨Z897,(R u57 Z2080 57),Z3531,Z4098⟩⟩,⟨⟨Z158,Z1201,(R (R Z2456 u44 44) u64 64),Z3832⟩,⟨Z472,(R u31 Z1560 31),(R u126 Z2794 126),Z3950⟩,⟨(R u31 (R u7 Z722 7) 31),(R u37 Z1885 37),Z3317,Z4024⟩,⟨Z916,(R (R Z2168 u105 105) u122 122),Z3619,Z4117⟩⟩,⟨⟨Z288,Z1231,(R (R Z2591 u113 113) u122 122),Z3883⟩,⟨Z490,(R u37 (R u1 Z1666 1) 37),Z2859,(R Z3968 u14 14)⟩,⟨Z787,(R u101 Z1937 101),Z3372,Z4043⟩,⟨Z973,Z2257,Z3661,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4159,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1050,(R Z2299 u61 61),Z3746⟩,⟨(R u7 Z341 7),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2678,Z3916⟩,⟨Z557,Z1761,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3992⟩,⟨(R (R Z859 u89 89) u113 113),Z2031,Z3472,Z4081⟩⟩,⟨⟨Z87,(R u71 Z1161 71),Z2385,Z3801⟩,⟨Z440,Z1537,(R u37 Z2703 37),(R Z3937 u127 127)⟩,⟨(R (R Z621 u5 5) u14 14),Z1847,(R u31 Z3231 31),Z4010⟩,⟨Z903,Z2135,Z3564,Z4104⟩⟩,⟨⟨Z179,Z1210,(R (R Z2461 u44 44) u64 64),Z3858⟩,⟨Z478,Z1606,(R Z2802 u117 117),(R Z3954 u50 50)⟩,⟨(R u71 Z740 71),(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3322,(R Z4028 u50 50)⟩,⟨Z926,(R (R Z2194 u44 44) u59 59),Z3635,(R Z4121 u50 50)⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1244 57),Z2606,Z3896⟩,⟨Z496,(R u101 (R u65 Z1692 65) 101),(R (R Z2884 u52 52) u64 64),(R Z3972 u14 14)⟩,⟨Z797,(R u101 Z1941 101),Z3386,Z4047⟩,⟨(R (R Z995 u28 28) u52 52),Z2261,Z3668,Z4140⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4166 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1098,(R (R Z2353 u14 14) u62 62),Z3758⟩,⟨Z360,(R (R (R Z1388 u89 89) u92 92) u95 95),Z2685,Z3920⟩,⟨(R (R Z572 u28 28) u44 44),Z1787,(R (R (R Z3101 u92 92) u122 122) u123 123),Z3996⟩,⟨Z869,Z2056,Z3505,Z4086⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1182,Z2404,Z3820⟩,⟨Z454,(R u126 Z1541 126),Z2757,Z3941⟩,⟨Z699,Z1866,(R u126 Z3303 126),Z4014⟩,⟨Z908,(R (R Z2143 u44 44) u58 58),Z3570,(R Z4108 u50 50)⟩⟩,⟨⟨Z186,Z1219,Z2486,Z3862⟩,⟨Z482,Z1652,Z2811,(R Z3959 u127 127)⟩,⟨Z758,(R u37 Z1910 37),Z3328,(R Z4033 u127 127)⟩,⟨Z950,(R Z2218 u105 105),Z3649,Z4125⟩⟩,⟨⟨(R u7 Z306 7),(R u57 (R u29 Z1254 29) 57),(R (R Z2616 u52 52) u59 59),Z3900⟩,⟨Z519,Z1727,Z2906,(R Z3976 u14 14)⟩,⟨Z802,(R u37 (R u7 Z1971 7) 37),Z3412,Z4067⟩,⟨Z1000,Z2265,Z3708,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4150,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1020 u92 92),Z2270,Z3721⟩,⟨(R u71 Z321 71),(R (R Z1311 u28 28) u58 58),(R (R Z2641 u113 113) u123 123),Z3906⟩,⟨Z529,Z1752,(R u57 Z2928 57),Z3982⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z1999 71) 101),Z3433,Z4072⟩⟩,⟨⟨(R u65 Z65 65),Z1124,(R u126 Z2372 126),Z3764⟩,⟨Z387,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2690,Z3926⟩,⟨Z581,Z1814,(R u126 (R u125 Z3188 125) 126),Z4003⟩,⟨Z892,(R u57 Z2070 57),Z3514,Z4093⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1195,Z2439,Z3829⟩,⟨Z467,(R Z1547 u93 93),(R u126 Z2790 126),Z3947⟩,⟨Z704,(R u37 Z1876 37),Z3309,Z4021⟩,⟨Z913,(R Z2165 u105 105),Z3615,Z4114⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1226,Z2583,Z3875⟩,⟨Z487,(R (R Z1657 u92 92) u95 95),Z2829,(R Z3965 u14 14)⟩,⟨(R Z779 u14 14),(R u101 Z1933 101),Z3339,Z4040⟩,⟨Z966,Z2252,Z3656,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4155 u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u29 Z1028 29),Z2274,Z3742⟩,⟨(R u71 (R Z333 u69 69) 71),Z1331,Z2675,Z3913⟩,⟨Z541,Z1757,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3988⟩,⟨(R u65 Z840 65),Z2025,Z3439,Z4076⟩⟩,⟨⟨(R u65 Z69 65),Z1129,(R Z2377 u109 109),Z3786⟩,⟨(R u65 Z418 65),(R u29 Z1505 29),Z2694,Z3930⟩,⟨(R Z597 u92 92),(R (R Z1842 u44 44) u52 52),(R u126 Z3199 126),Z4007⟩,⟨Z899,Z2117,Z3545,(R Z4101 u127 127)⟩⟩,⟨⟨Z160,Z1203,(R Z2457 u44 44),Z3833⟩,⟨Z473,(R u31 (R u29 Z1566 29) 31),(R u126 Z2796 126),Z3951⟩,⟨(R u31 (R u7 Z725 7) 31),(R u37 (R Z1888 u5 5) 37),Z3318,Z4025⟩,⟨Z917,Z2170,Z3620,Z4118⟩⟩,⟨⟨Z289,Z1233,(R (R Z2592 u113 113) u122 122),Z3885⟩,⟨Z491,(R u37 (R u1 Z1672 1) 37),Z2862,(R Z3969 u14 14)⟩,⟨Z790,(R u101 Z1938 101),Z3382,(R Z4044 u50 50)⟩,⟨(R (R Z992 u28 28) u52 52),Z2258,Z3663,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4161 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),Z2329,Z3749⟩,⟨(R u7 Z342 7),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2681,Z3917⟩,⟨(R (R Z569 u28 28) u44 44),Z1763,Z3095,(R Z3993 u50 50)⟩,⟨Z864,Z2033,Z3486,Z4083⟩⟩,⟨⟨Z88,(R u71 Z1165 71),Z2388,Z3811⟩,⟨Z443,Z1538,(R u37 Z2712 37),(R Z3938 u127 127)⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1852,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4011 u50 50)⟩,⟨Z904,(R (R Z2140 u44 44) u58 58),Z3566,Z4105⟩⟩,⟨⟨Z182,Z1213,Z2467,Z3859⟩,⟨Z479,(R (R Z1632 u28 28) u64 64),Z2806,Z3955⟩,⟨(R u71 Z742 71),Z1905,Z3323,Z4029⟩,⟨Z943,(R (R Z2195 u44 44) u59 59),Z3641,Z4122⟩⟩,⟨⟨(R Z298 u69 69),(R u57 Z1245 57),Z2607,(R Z3897 u14 14)⟩,⟨Z497,(R u101 (R u65 Z1698 65) 101),(R (R Z2885 u52 52) u64 64),(R Z3973 u14 14)⟩,⟨Z798,Z1957,Z3388,(R Z4049 u127 127)⟩,⟨(R (R Z996 u28 28) u52 52),Z2262,Z3670,(R Z4141 u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1102,(R (R Z2354 u14 14) u62 62),Z3759⟩,⟨(R u71 Z366 71),(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),Z2686,Z3921⟩,⟨Z574,Z1788,(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3998 u127 127)⟩,⟨Z875,Z2058,Z3508,Z4088⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1183,(R (R Z2432 u109 109) u127 127),Z3823⟩,⟨Z455,(R u126 Z1542 126),Z2769,Z3942⟩,⟨Z700,Z1867,(R u126 Z3304 126),(R Z4016 u127 127)⟩,⟨Z909,Z2154,Z3572,Z4109⟩⟩,⟨⟨Z187,Z1220,(R u57 Z2499 57),Z3863⟩,⟨Z483,(R (R Z1653 u92 92) u95 95),Z2813,(R Z3960 u14 14)⟩,⟨Z765,(R u37 Z1911 37),Z3331,Z4035⟩,⟨Z952,(R (R Z2219 u105 105) u123 123),Z3651,Z4126⟩⟩,⟨⟨(R u7 Z315 7),Z1288,(R (R Z2618 u52 52) u59 59),Z3901⟩,⟨Z522,(R Z1735 u50 50),Z2909,(R Z3977 u14 14)⟩,⟨Z803,(R u37 (R u7 Z1973 7) 37),Z3424,Z4068⟩,⟨Z1009,Z2266,Z3713,(R Z4146 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4152 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1021 u92 92),Z2271,Z3722⟩,⟨(R u71 Z330 71),(R (R Z1312 u28 28) u58 58),(R (R Z2644 u113 113) u123 123),Z3909⟩,⟨Z531,Z1753,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3984⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z2000 71) 101),Z3434,(R Z4073 u50 50)⟩⟩,⟨⟨(R u65 Z66 65),Z1126,Z2373,Z3765⟩,⟨(R u1 Z389 1),(R (R u29 Z1472 29) u61 61),Z2691,(R Z3927 u50 50)⟩,⟨(R Z593 u92 92),Z1817,(R u126 (R u125 Z3192 125) 126),Z4004⟩,⟨Z894,(R u57 Z2074 57),Z3515,Z4094⟩⟩,⟨⟨Z141,Z1197,Z2444,Z3830⟩,⟨Z469,(R u31 (R u29 Z1554 29) 31),Z2791,Z3948⟩,⟨(R u7 Z710 7),(R u37 Z1879 37),Z3310,Z4022⟩,⟨Z914,(R (R Z2166 u105 105) u122 122),Z3616,Z4115⟩⟩,⟨⟨Z284,Z1227,(R (R Z2588 u113 113) u122 122),Z3880⟩,⟨Z488,(R Z1658 u92 92),(R (R Z2856 u117 117) u127 127),(R Z3966 u14 14)⟩,⟨(R Z782 u14 14),(R u101 Z1934 101),Z3341,Z4041⟩,⟨Z970,Z2253,Z3658,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4157 u50 50) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u29 Z1032 29),Z2275,Z3743⟩,⟨(R u7 Z339 7),(R (R Z1335 u89 89) u92 92),Z2676,Z3914⟩,⟨Z545,Z1758,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3989⟩,⟨(R u65 Z843 65),Z2028,Z3443,(R Z4078 u127 127)⟩⟩,⟨⟨(R u65 Z70 65),(R u31 (R u7 Z1149 7) 31),Z2382,Z3787⟩,⟨(R u65 Z424 65),Z1511,Z2696,Z3932⟩,⟨(R Z598 u92 92),(R (R Z1843 u44 44) u52 52),(R u126 Z3200 126),Z4008⟩,⟨Z901,Z2124,Z3550,(R Z4102 u127 127)⟩⟩,⟨⟨Z161,Z1206,(R (R Z2458 u44 44) u64 64),Z3835⟩,⟨Z476,(R u31 (R u29 Z1568 29) 31),(R u126 Z2797 126),Z3952⟩,⟨(R u71 Z733 71),(R u101 Z1889 101),Z3319,Z4026⟩,⟨Z921,(R (R Z2191 u44 44) u59 59),Z3632,Z4119⟩⟩,⟨⟨Z290,(R u57 Z1239 57),(R Z2593 u122 122),Z3886⟩,⟨Z492,(R u37 (R u1 Z1677 1) 37),(R (R Z2880 u52 52) u64 64),(R Z3970 u14 14)⟩,⟨Z795,(R u101 Z1939 101),Z3384,Z4045⟩,⟨(R Z993 u52 52),Z2259,Z3665,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4162,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),Z2330,Z3754⟩,⟨(R u7 Z343 7),Z1341,Z2682,Z3918⟩,⟨(R (R Z570 u28 28) u44 44),Z1765,(R (R Z3099 u122 122) u123 123),Z3994⟩,⟨Z865,Z2034,Z3500,Z4084⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1167 71),Z2389,Z3816⟩,⟨Z444,(R u126 Z1539 126),(R Z2722 u61 61),(R Z3939 u14 14)⟩,⟨Z691,Z1858,(R u126 Z3301 126),Z4012⟩,⟨Z905,(R (R Z2141 u44 44) u58 58),Z3568,Z4106⟩⟩,⟨⟨Z183,Z1215,Z2478,Z3860⟩,⟨Z480,Z1646,Z2807,Z3956⟩,⟨(R u71 Z746 71),(R u37 Z1906 37),Z3324,Z4030⟩,⟨Z945,Z2205,Z3644,Z4123⟩⟩,⟨⟨(R u7 Z304 7),(R u57 (R u29 Z1248 29) 57),Z2610,(R Z3898 u14 14)⟩,⟨Z500,Z1712,Z2898,(R (R Z3974 u14 14) u50 50)⟩,⟨Z800,Z1958,Z3390,Z4065⟩,⟨Z997,Z2263,Z3689,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1115,(R u126 Z2367 126),Z3760⟩,⟨(R u71 Z368 71),(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),Z2687,Z3922⟩,⟨Z576,Z1791,(R (R Z3103 u92 92) u123 123),Z3999⟩,⟨Z876,Z2061,Z3509,Z4090⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1189,(R (R Z2434 u109 109) u127 127),Z3825⟩,⟨Z456,(R u126 Z1544 126),(R (R Z2775 u50 50) u62 62),Z3943⟩,⟨Z701,Z1868,(R u126 Z3305 126),Z4017⟩,⟨Z910,Z2158,Z3589,Z4110⟩⟩,⟨⟨Z189,Z1222,(R u57 Z2503 57),Z3864⟩,⟨Z484,(R (R Z1654 u92 92) u95 95),Z2815,(R Z3961 u14 14)⟩,⟨Z775,(R u37 Z1913 37),Z3333,Z4036⟩,⟨Z954,(R (R Z2220 u105 105) u123 123),Z3652,Z4127⟩⟩,⟨⟨(R u7 Z316 7),Z1305,(R (R Z2619 u52 52) u59 59),Z3902⟩,⟨Z523,(R Z1737 u50 50),Z2911,(R (R Z3979 u14 14) u127 127)⟩,⟨Z809,(R u37 (R u7 Z1974 7) 37),Z3425,Z4069⟩,⟨Z1012,Z2267,Z3716,(R Z4147 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4153 u50 50),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1022 u92 92),Z2272,Z3724⟩,⟨(R u71 Z331 71),(R Z1313 u58 58),(R (R Z2646 u113 113) u123 123),Z3910⟩,⟨Z535,Z1754,Z3052,Z3985⟩,⟨(R u1 Z827 1),Z2011,Z3436,Z4074⟩⟩,⟨⟨(R u65 Z67 65),Z1127,(R u126 Z2374 126),Z3767⟩,⟨(R u1 Z401 1),Z1500,Z2692,(R Z3928 u50 50)⟩,⟨(R Z595 u92 92),Z1818,(R u126 (R u125 Z3193 125) 126),Z4005⟩,⟨Z895,(R u57 Z2076 57),Z3530,Z4096⟩⟩,⟨⟨Z155,Z1200,Z2450,Z3831⟩,⟨Z470,(R u31 (R u29 Z1557 29) 31),(R u126 Z2793 126),Z3949⟩,⟨(R u31 (R u7 Z713 7) 31),(R u37 Z1880 37),(R Z3315 u127 127),Z4023⟩,⟨Z915,(R (R Z2167 u105 105) u122 122),Z3617,Z4116⟩⟩,⟨⟨Z287,Z1228,(R (R Z2589 u113 113) u122 122),Z3881⟩,⟨Z489,Z1659,(R (R Z2858 u117 117) u127 127),(R Z3967 u14 14)⟩,⟨Z785,(R u101 Z1936 101),Z3351,Z4042⟩,⟨Z971,Z2255,Z3660,(R Z4134 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u29 Z1041 29),(R u37 Z2278 37),Z3745⟩,⟨(R u7 Z340 7),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2677,Z3915⟩,⟨Z546,Z1760,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3990⟩,⟨(R u65 Z849 65),Z2029,Z3469,Z4080⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1158 71),Z2383,Z3789⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1526 u14 14) u62 62),Z2698,Z3934⟩,⟨Z599,(R (R Z1844 u44 44) u52 52),(R u126 (R Z3210 u122 122) 126),Z4009⟩,⟨Z902,Z2126,Z3563,Z4103⟩⟩,⟨⟨Z164,Z1209,(R (R Z2460 u44 44) u64 64),Z3854⟩,⟨Z477,(R u31 (R u29 Z1569 29) 31),(R u126 Z2799 126),Z3953⟩,⟨(R u71 Z736 71),(R u101 Z1890 101),Z3321,Z4027⟩,⟨Z924,(R (R Z2193 u44 44) u59 59),Z3633,(R Z4120 u50 50)⟩⟩,⟨⟨Z293,(R u57 (R u29 Z1242 29) 57),Z2594,Z3895⟩,⟨Z493,(R u37 (R u1 Z1678 1) 37),(R (R Z2881 u52 52) u64 64),(R Z3971 u14 14)⟩,⟨Z796,(R u101 Z1940 101),Z3385,Z4046⟩,⟨(R (R Z994 u28 28) u52 52),Z2260,Z3666,(R Z4139 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4164 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1076,Z2340,Z3756⟩,⟨(R u7 Z344 7),(R (R Z1365 u28 28) u59 59),Z2684,Z3919⟩,⟨(R (R Z571 u28 28) u44 44),Z1773,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3995⟩,⟨Z866,Z2055,Z3501,Z4085⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1174 71),Z2392,Z3817⟩,⟨Z450,Z1540,Z2753,Z3940⟩,⟨Z695,Z1861,(R u126 Z3302 126),Z4013⟩,⟨Z906,(R Z2142 u58 58),Z3569,Z4107⟩⟩,⟨⟨Z184,Z1217,Z2485,Z3861⟩,⟨Z481,Z1647,Z2808,Z3957⟩,⟨(R u71 Z749 71),(R u37 Z1907 37),Z3327,Z4031⟩,⟨Z948,(R (R Z2217 u105 105) u123 123),Z3645,Z4124⟩⟩,⟨⟨(R u7 Z305 7),(R u57 (R u29 Z1253 29) 57),(R (R Z2615 u52 52) u59 59),Z3899⟩,⟨Z514,Z1723,Z2902,(R Z3975 u14 14)⟩,⟨Z801,(R u37 (R u7 Z1962 7) 37),Z3397,Z4066⟩,⟨Z999,Z2264,Z3696,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1118,(R u126 Z2369 126),Z3762⟩,⟨(R u71 Z370 71),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2688,Z3924⟩,⟨Z577,Z1799,(R u126 (R u125 Z3186 125) 126),Z4000⟩,⟨Z878,Z2062,Z3510,(R Z4091 u50 50)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1193,Z2435,Z3826⟩,⟨Z460,(R u126 Z1545 126),(R (R Z2778 u50 50) u62 62),Z3945⟩,⟨Z702,Z1869,(R u126 Z3306 126),Z4019⟩,⟨Z911,Z2161,Z3598,Z4111⟩⟩,⟨⟨Z190,Z1223,(R Z2511 u50 50),Z3866⟩,⟨Z485,(R (R Z1655 u92 92) u95 95),Z2817,(R Z3962 u14 14)⟩,⟨Z776,(R u37 Z1914 37),Z3335,Z4037⟩,⟨Z958,(R (R Z2222 u105 105) u123 123),Z3653,(R Z4130 u127 127)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1309 u28 28),(R Z2620 u59 59),Z3903⟩,⟨Z525,Z1749,(R u57 Z2926 57),Z3980⟩,⟨Z811,(R u101 (R u71 Z1988 71) 101),Z3427,Z4070⟩,⟨(R Z1017 u92 92),Z2268,Z3718,Z4148⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
