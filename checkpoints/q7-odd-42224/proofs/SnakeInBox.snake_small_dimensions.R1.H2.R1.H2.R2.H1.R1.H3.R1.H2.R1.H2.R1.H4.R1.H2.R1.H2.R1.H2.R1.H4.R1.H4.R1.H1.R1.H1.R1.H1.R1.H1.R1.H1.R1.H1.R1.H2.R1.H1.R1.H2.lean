import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2294978 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16644243480) (lf 286725) (lf 286725)) (lf 123705863954585) (lf 11806208975238779502624) (lf 140754200363224)) (node (node (lf 112711552966797) (lf 105565330604086) (lf 112711552966797) (lf 112711552966797)) (lf 88859811084653856798556166) (lf 14832771277) (lf 3473689)) (node (node (lf 99516071190675) (lf 123159530176596) (lf 99516071190675) (lf 99516071190675)) (lf 4228243499) (lf 136904298930391) (lf 3490121)) (node (lf 32437539397651) (lf 34638307581975) (lf 195720318304324) (lf 3473779))) (node (node (node (lf 4630618117) (lf 16107405340) (lf 4630618117) (lf 4630618117)) (lf 8265006124671490523280) (lf 1597507) (lf 17248952545)) (node (node (lf 1695919) (lf 1695802) (lf 1695919) (lf 1695919)) (lf 1333091880732508196) (lf 1712209) (lf 3211559)) (node (node (lf 7822230218758660702340) (lf 15436071014) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1450033) (lf 53332555816989) (lf 3490133)) (node (lf 88521223348365) (lf 11584834534455803985946) (lf 1071984270166769830) (lf 10201653272))) (node (node (node (lf 581639) (lf 16107503656) (lf 581639) (lf 581639)) (lf 3557072931) (lf 1630279) (lf 3416479)) (node (node (lf 14027071633) (lf 16107700288) (lf 14027071633) (lf 14027071633)) (lf 32438747504683) (lf 5839151123) (lf 3359023)) (node (lf 118208171548823) (lf 132503030833321) (lf 69825498701915) (lf 3375457)) (node (lf 6375596055) (lf 12953559221) (lf 13355938164705535475754) (lf 1105987))) (node (node (node (lf 92918464454789) (lf 11543756844) (lf 92918464454789) (lf 92918464454789)) (lf 99517413499013) (lf 876635) (lf 3293455)) (node (node (lf 46730922074131) (lf 1597566) (lf 46730922074131) (lf 46730922074131)) (lf 90673421238059478307651596) (lf 120960574849172) (lf 3440955)) (node (lf 84122774184073) (lf 3959840803) (lf 53332555735073) (lf 3506535)) (node (lf 53330676293663) (lf 69823350956063) (lf 131407076245678) (lf 85772107743256)))) (node (node (node (node (lf 1335429) (lf 98966515908636) (lf 1335429) (lf 1335429)) (lf 123705863938201) (lf 1441187619047604256) (lf 1810621)) (node (node (lf 253969) (lf 13893025846) (lf 253969) (lf 253969)) (lf 100617059377319) (lf 15906611405) (lf 3244315)) (node (node (lf 117110136283283) (lf 14228111444) (lf 117110136283283) (lf 117110136283283)) (lf 7449600047) (lf 123709622493337) (lf 3244363)) (node (lf 87421711769747) (lf 1396149973036613654) (lf 195720318058532) (lf 3449251))) (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 6644080675) (lf 811075) (lf 141303956250817)) (node (node (lf 3288473609) (lf 15435874362) (lf 3288473609) (lf 3288473609)) (lf 1333091880732491784) (lf 6510223377) (lf 3326247)) (node (lf 47830433718291) (lf 35737416605737) (lf 53332555702301) (lf 3424599)) (node (lf 8117414157133615939732) (lf 35738222026805) (lf 136905372803303) (lf 11275395112))) (node (node (node (lf 1630343) (lf 100067101294636) (lf 1630343) (lf 1630343)) (lf 29139809902597) (lf 1035941177349128326) (lf 3490053)) (node (node (lf 1543675923) (lf 14227767363) (lf 1543675923) (lf 1543675923)) (lf 10994736874783114616866) (lf 51132995624981) (lf 3424565)) (node (lf 6715326495144419672198) (lf 132504104607913) (lf 69825364451415) (lf 3514795)) (node (lf 14966595743) (lf 103915996946589) (lf 1639370194860736556) (lf 14228185172))) (node (node (node (lf 756683911430455428) (lf 12080144436) (lf 756683911430455428) (lf 756683911430455428)) (lf 810742502000967812) (lf 13826097346) (lf 3457297)) (node (node (lf 15944596496389) (lf 14362992726) (lf 15944596496389) (lf 15944596496389)) (lf 103915460010125) (lf 1540278906820018198) (lf 3375425)) (node (lf 119307280507017) (lf 1387141674136125476) (lf 1585320401457250336) (lf 3244397)) (node (lf 35736342732817) (lf 69823216705583) (lf 9445818464107209818288) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 10469531676) (lf 1335443) (lf 1335443)) (lf 123705863905425) (lf 141300197744817) (lf 210015244632158)) (node (node (lf 1187975) (lf 126456051843126) (lf 1187975) (lf 1187975)) (lf 6715398561535624495238) (lf 663631) (lf 3490077)) (node (node (lf 99516071190661) (lf 16644751446) (lf 99516071190661) (lf 99516071190661)) (lf 12819243183) (lf 1008925627905638552) (lf 3178833)) (node (lf 15944730714125) (lf 12752183462) (lf 1612349146651181094) (lf 3359103))) (node (node (node (lf 13221601413) (lf 11274838056) (lf 13221601413) (lf 13221601413)) (lf 11208532131) (lf 5704884293) (lf 3187075)) (node (node (lf 5436219409) (lf 12885450816) (lf 5436219409) (lf 5436219409)) (lf 97318121824393) (lf 132506252353681) (lf 3457321)) (node (lf 47832446984211) (lf 11215841098488869093392) (lf 15101305037) (lf 3359067)) (node (lf 1302559) (lf 33539064504349) (lf 136355549880550) (lf 12080701492))) (node (node (node (lf 1677795333) (lf 11543371820) (lf 1677795333) (lf 1677795333)) (lf 3020201989) (lf 180325276237892) (lf 3383707)) (node (node (lf 82814444134824463330082835) (lf 15033172035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1417261) (lf 1531274456545771540) (lf 3359031)) (node (lf 18143619768341) (lf 8855234388183685070992) (lf 105785658223678075989245982) (lf 3424613)) (node (lf 12819095703) (lf 864795044384964764) (lf 15906480301) (lf 15033491552))) (node (node (node (lf 24740957888517) (lf 116560312827956) (lf 24740957888517) (lf 24740957888517)) (lf 56627600613411) (lf 7315529805) (lf 3277077)) (node (node (lf 46730922074117) (lf 15436734566) (lf 46730922074117) (lf 46730922074117)) (lf 8707709976289488486540) (lf 122060287959238) (lf 3506497)) (node (lf 720660063086346376) (lf 1387141674136010772) (lf 9445746397716005191840) (lf 3260783)) (node (lf 53328528744465) (lf 106115691372719) (lf 811059) (lf 13087473688)))) (node (node (node (node (lf 1089541) (lf 116558702215196) (lf 1089541) (lf 1089541)) (lf 8264866511433774596240) (lf 1153027620231151776) (lf 1720444884026638398)) (node (node (lf 1302663) (lf 12885426234) (lf 1302663) (lf 1302663)) (lf 22542605918217) (lf 1712335) (lf 3359011)) (node (node (lf 117108525670533) (lf 16644833376) (lf 117108525670533) (lf 117108525670533)) (lf 12819226791) (lf 6376087579) (lf 3375445)) (node (lf 85835946946058649289785356) (lf 104465886920854) (lf 131407277777063) (lf 3473791))) (node (node (node (lf 1105927) (lf 116559507521576) (lf 1105927) (lf 1105927)) (lf 24741763391523) (lf 565253) (lf 3260675)) (node (node (lf 10805715081) (lf 116561118134336) (lf 10805715081) (lf 10805715081)) (lf 1044931881915957412) (lf 5839167571) (lf 3260715)) (node (lf 84023517546408279781031942) (lf 132503030849705) (lf 14832738461) (lf 3244383)) (node (lf 6375612447) (lf 35738221912093) (lf 7315742763) (lf 1105978))) (node (node (node (lf 2751602697) (lf 123156845821996) (lf 2751602697) (lf 2751602697)) (lf 99517413499043) (lf 180325276237832) (lf 3162383)) (node (node (lf 84672462880915) (lf 1966147) (lf 84672462880915) (lf 84672462880915)) (lf 59926403964941) (lf 121510599237781) (lf 3506487)) (node (lf 1261021641035644936) (lf 3557187603) (lf 1843297) (lf 3359079)) (node (lf 35736342749213) (lf 69823350956091) (lf 69826438291503) (lf 1966215))) (node (node (node (lf 112710479126669) (lf 16107601972) (lf 112710479126669) (lf 112710479126669)) (lf 30239724199971) (lf 5167947789) (lf 3326231)) (node (node (lf 46732801187861) (lf 2031823) (lf 46732801187861) (lf 46732801187861)) (lf 3288719403) (lf 122060220711062) (lf 3375433)) (node (lf 972865490711134344) (lf 12617949332) (lf 843875) (lf 3482023)) (node (lf 87046200935750735069642768) (lf 105565935485086) (lf 17181909224) (lf 117657945423896))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201579544) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454623) (lf 1441187619047702576) (lf 2105581)) (node (node (lf 918820095555379332) (lf 12214362166) (lf 918820095555379332) (lf 918820095555379332)) (lf 88859811120685952352403462) (lf 15906513101) (lf 3490073)) (node (node (lf 117108257235091) (lf 126458065109076) (lf 117108257235091) (lf 117108257235091)) (lf 7449468971) (lf 123709622509721) (lf 3539273)) (node (lf 50031738724379) (lf 1396149973036711974) (lf 195720318304292) (lf 3506547))) (node (node (node (lf 2483200005) (lf 16644276252) (lf 2483200005) (lf 2483200005)) (lf 1335331) (lf 565315) (lf 17248952513)) (node (node (lf 927837191354318982) (lf 14227767354) (lf 927837191354318982) (lf 927837191354318982)) (lf 10920688686960707141640) (lf 6510223437) (lf 3227943)) (node (node (lf 7822230220957683957892) (lf 2031856) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 26941189365801) (lf 51133398294557) (lf 3539285)) (node (lf 103914386137229) (lf 11584825526706189451290) (lf 127558852591782) (lf 10469212167))) (node (node (node (lf 1122439) (lf 16644374568) (lf 1122439) (lf 1122439)) (lf 29140078370853) (lf 6912925767) (lf 3424517)) (node (node (lf 14027202705) (lf 16644571200) (lf 14027202705) (lf 14027202705)) (lf 32438613270563) (lf 6107586579) (lf 3309873)) (node (lf 118209782161559) (lf 106114751766673) (lf 69825498701911) (lf 3408225)) (node (lf 86441664369572614550798358) (lf 106115557073053) (lf 1941613) (lf 1105999))) (node (node (node (lf 92919001325701) (lf 100067638165556) (lf 92919001325701) (lf 92919001325701)) (lf 810742502202319010) (lf 12175328519692063703106) (lf 3326223)) (node (node (lf 29139004465171) (lf 14227767375) (lf 29139004465171) (lf 29139004465171)) (lf 90673421238057828838834188) (lf 1761367) (lf 3473723)) (node (lf 119307280507029) (lf 3959840787) (lf 1585320401457348688) (lf 3539303)) (node (lf 18143888220177) (lf 34638576148527) (lf 132507057856689) (lf 92369177608216)))) (node (node (node (node (lf 1597573) (lf 100066027552796) (lf 1597573) (lf 1597573)) (lf 106113677893777) (lf 1441187618913386528) (lf 17248788669)) (node (node (lf 385041) (lf 116560447045686) (lf 385041) (lf 385041)) (lf 127005875314855) (lf 14832738445) (lf 3277083)) (node (node (lf 86321931657349) (lf 123159664394326) (lf 86321931657349) (lf 86321931657349)) (lf 91277957943850287122169894) (lf 136903762026649) (lf 3293515)) (node (lf 10604470418) (lf 11437260579116744491030) (lf 1892455) (lf 3187075))) (node (node (node (lf 13221568645) (lf 100066832859176) (lf 13221568645) (lf 13221568645)) (lf 2886000675) (lf 1614019) (lf 141303956119745)) (node (node (lf 5435957257) (lf 1966138) (lf 5435957257) (lf 5435957257)) (lf 97318121824421) (lf 12396644407632502292496) (lf 3375401)) (node (lf 30238650343447) (lf 26941055115281) (lf 51132995575837) (lf 3473751)) (node (lf 8117414157133615939724) (lf 35738222026797) (lf 132506789404841) (lf 11543085063))) (node (node (node (lf 1122313) (lf 11543199788) (lf 1122313) (lf 1122313)) (lf 3557105701) (lf 5436399685) (lf 3514795)) (node (node (lf 1812111379) (lf 14228676692) (lf 1812111379) (lf 1812111379)) (lf 96218878664867) (lf 46734814781461) (lf 3473717)) (node (lf 7895918115861830975622) (lf 132503030800529) (lf 52232909938719) (lf 3539297)) (node (lf 10671579287) (lf 12685058221) (lf 16175177933) (lf 14362001415))) (node (node (node (lf 1155085) (lf 13087703092) (lf 1155085) (lf 1155085)) (lf 810742502202318980) (lf 1679437) (lf 3490065)) (node (node (lf 29139004497941) (lf 15033172047) (lf 29139004497941) (lf 29139004497941)) (lf 130304812884133) (lf 1540282755446259734) (lf 3408193)) (node (lf 88520954912905) (lf 1387141674136125460) (lf 1585320401323032608) (lf 3342701)) (node (lf 53328528777233) (lf 69823216705567) (lf 9445818464106941382832) (lf 10201022488)))) (node (node (node (node (lf 1597587) (lf 13087506460) (lf 1597587) (lf 1597587)) (lf 123708011454617) (lf 141300197630113) (lf 210015244632126)) (node (node (lf 1302673) (lf 16107618358) (lf 1302673) (lf 1302673)) (lf 8486285992611741450374) (lf 647239) (lf 3522845)) (node (node (lf 117108257235077) (lf 14362329174) (lf 117108257235077) (lf 117108257235077)) (lf 16040468655) (lf 1117015867454570648) (lf 3211601)) (node (lf 51129237069845) (lf 12752183446) (lf 1612345298024710182) (lf 3383707))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 11476967587) (lf 630853) (lf 3195139)) (node (node (lf 82209907429036952849055752) (lf 13087801408) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 128104447402121) (lf 1080987069898670284) (lf 3506473)) (node (lf 47832447049751) (lf 97318524526761) (lf 15101304989) (lf 3391835)) (node (lf 2214846491) (lf 33539064438813) (lf 131957033582760) (lf 12214255623))) (node (node (node (lf 2751537157) (lf 13892943916) (lf 2751537157) (lf 2751537157)) (lf 3557072901) (lf 1477224662940811272) (lf 3178761)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (lf 26941055131685) (lf 1531270608053633044) (lf 3408183)) (node (lf 13745439023113) (lf 3691421747) (lf 123710025162911) (lf 3457381)) (node (lf 14966579351) (lf 1564735) (lf 131957301805228) (lf 15435874311))) (node (node (node (lf 42334217805837) (lf 117659824472116) (lf 42334217805837) (lf 42334217805837)) (lf 30239724216359) (lf 5436448781) (lf 3211543)) (node (node (lf 46732801155093) (lf 1966159) (lf 46732801155093) (lf 46732801155093)) (lf 8707709974640019669132) (lf 999917878962077846) (lf 3522881)) (node (lf 7969714099905612644488) (lf 103915996881045) (lf 9445746397716005126304) (lf 3285391)) (node (lf 53330676293657) (lf 106115691372703) (lf 679987) (lf 10201194520)))) (node (node (node (node (lf 2483101701) (lf 117658213859356) (lf 2483101701) (lf 2483101701)) (lf 8265006124671624773784) (lf 9445602264933595480224) (lf 17249018097)) (node (node (lf 1433735) (lf 548922) (lf 1433735) (lf 1433735)) (lf 26940786663433) (lf 1695943) (lf 3391779)) (node (node (lf 117110136348821) (lf 15033417824) (lf 117110136348821) (lf 117110136348821)) (lf 16040452263) (lf 12765570287955625000986) (lf 3391829)) (node (lf 85837127663781805736280084) (lf 34638576050203) (lf 128108608413863) (lf 3506559))) (node (node (node (lf 73735) (lf 117659019165736) (lf 73735) (lf 73735)) (lf 29139809902627) (lf 5704884293) (lf 3293443)) (node (node (lf 11879456905) (lf 117660629778496) (lf 11879456905) (lf 11879456905)) (lf 1044931881915957384) (lf 6107603027) (lf 3309867)) (node (lf 100615582834835) (lf 132504104607919) (lf 1008927826794610844) (lf 3277151)) (node (lf 2080595991) (lf 33538661785629) (lf 7449960547) (lf 12885426183))) (node (node (node (lf 2751668233) (lf 126455380754476) (lf 2751668233) (lf 2751668233)) (lf 99517413531813) (lf 180325276221448) (lf 3211535)) (node (node (lf 1220629) (lf 1966275) (lf 1220629) (lf 1220629)) (lf 33538393350181) (lf 120960776315076) (lf 3522871)) (node (lf 1261025489527685128) (lf 3959873587) (lf 53332690051153) (lf 3408231)) (node (lf 53328528793629) (lf 35738356211743) (lf 13503516619794991923246) (lf 2031623))) (node (node (node (lf 112711552868493) (lf 16644472884) (lf 112711552868493) (lf 112711552868493)) (lf 56628540137507) (lf 7315628109) (lf 3375385)) (node (node (lf 46732801122309) (lf 1032271) (lf 46732801122309) (lf 46732801122309)) (lf 3288719399) (lf 123709622509781) (lf 3408201)) (node (lf 972865490711117960) (lf 12148048020) (lf 876643) (lf 3359091)) (node (lf 88521357631641) (lf 105015575691422) (lf 17181909208) (lf 123155503644696))))) (node (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (lf 88521223381137) (lf 1441187619047702560) (lf 1941725)) (node (node (lf 918828891648401540) (lf 13087719478) (lf 918828891648401540) (lf 918828891648401540)) (lf 100616656707747) (lf 15906480325) (lf 3522841)) (node (node (lf 99516339626131) (lf 16107864148) (lf 99516339626131) (lf 99516339626131)) (lf 4228243495) (lf 136903762043033) (lf 3162443)) (node (lf 10404368998033204142098) (lf 1396149973036711958) (lf 195719646969892) (lf 3539315))) (node (node (node (lf 78582687194285503361908741) (lf 10470015004) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2617548835) (lf 581699) (lf 17248821441)) (node (node (lf 1187857) (lf 14362001466) (lf 1187857) (lf 1187857)) (lf 1333088032240467976) (lf 5436448785) (lf 3260711)) (node (node (lf 1237015) (lf 1966206) (lf 1237015) (lf 1237015)) (lf 35737416622125) (lf 53332555767885) (lf 3359063)) (node (lf 121508719730837) (lf 11584834533905444192282) (lf 1071984270166769830) (lf 10470088732))) (node (node (node (lf 1237127) (lf 11275321384) (lf 1237127) (lf 1237127)) (lf 24741763391493) (lf 98531217821735768159698950) (lf 3449251)) (node (node (lf 7674638256168252833928) (lf 12885934144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 58827831877675) (lf 102157552558725185994768402) (lf 3375413)) (node (lf 118209782145171) (lf 132504104607917) (lf 53332690001951) (lf 3440993)) (node (lf 10805829783) (lf 12953559213) (lf 7315742765) (lf 1695879))) (node (node (node (lf 92919001391241) (lf 12080070708) (lf 92919001391241) (lf 92919001391241)) (lf 774711505958748292) (lf 1695949) (lf 3375377)) (node (node (lf 46731190509587) (lf 14228774996) (lf 46731190509587) (lf 46731190509587)) (lf 90673421238059478307602444) (lf 1540282755446358086) (lf 3522875)) (node (lf 88520954929289) (lf 1482805) (lf 12986944728738600452128) (lf 3539307)) (node (lf 35736342732825) (lf 34638576148511) (lf 132506789224625) (lf 94568200896536)))) (node (node (node (node (lf 1204359) (lf 10469457948) (lf 1204359) (lf 1204359)) (lf 123708011454621) (lf 106115691421873) (lf 15906611389)) (node (node (lf 385055) (lf 117659958689846) (lf 385055) (lf 385055)) (lf 127005875298467) (lf 15906480269) (lf 3326235)) (node (node (lf 99516339658901) (lf 126458199326806) (lf 99516339658901) (lf 99516339658901)) (lf 11879702699) (lf 136904298930329) (lf 3342667)) (node (lf 1286173) (lf 105015642742935) (lf 61029808136231) (lf 3219847))) (node (node (node (lf 10000375941) (lf 11274764328) (lf 10000375941) (lf 10000375941)) (lf 6644129827) (lf 1630403) (lf 141303419248833)) (node (node (lf 3288604689) (lf 2031674) (lf 3288604689) (lf 3288604689)) (lf 92919941079177) (lf 132506252353741) (lf 3408169)) (node (lf 47830836387863) (lf 35737416605713) (lf 123709890928845) (lf 3490135)) (node (lf 8117414155484147122316) (lf 35738222026781) (lf 136904835915945) (lf 11543830572))) (node (node (node (lf 1140924421) (lf 105564659515436) (lf 1140924421) (lf 1140924421)) (lf 2751766533) (lf 4765294601) (lf 3522821)) (node (node (lf 1812127763) (lf 14362001475) (lf 1812127763) (lf 1812127763)) (lf 11678351531) (lf 51132995510293) (lf 3506485)) (node (lf 7896026205551422750854) (lf 132504104607889) (lf 69825364418591) (lf 3375461)) (node (lf 12819095707) (lf 12685058205) (lf 16175177901) (lf 14362402902))) (node (node (node (lf 24740957921293) (lf 12080242740) (lf 24740957921293) (lf 24740957921293)) (lf 1368103) (lf 5436448837) (lf 3358995)) (node (node (lf 46731190542357) (lf 15034081376) (lf 46731190542357) (lf 46731190542357)) (lf 8707709976289488486564) (lf 119311441649815) (lf 3440961)) (node (lf 119307817394325) (lf 1387137825643986964) (lf 123709622460577) (lf 3211631)) (node (lf 53330676293661) (lf 69823216672815) (lf 9445818463007429755056) (lf 105563317338136)))) (node (node (node (node (lf 1597603) (lf 10469629980) (lf 1597603) (lf 1597603)) (lf 123708011454609) (lf 869299194305052832) (lf 210015244501054)) (node (node (lf 1433745) (lf 16644489270) (lf 1433745) (lf 1433745)) (lf 1384489) (lf 778319) (lf 3440927)) (node (node (lf 117110136316053) (lf 126458870415456) (lf 117110136316053) (lf 117110136316053)) (lf 12819226795) (lf 1117015867454554264) (lf 3342673)) (node (lf 51129505521685) (lf 12282282134) (lf 1612349146650951718) (lf 3408255))) (node (node (node (lf 13221666949) (lf 11274936360) (lf 13221666949) (lf 13221666949)) (lf 93469629776035) (lf 696389) (lf 3227907)) (node (node (lf 10805715085) (lf 12885549120) (lf 10805715085) (lf 10805715085)) (lf 128104984289445) (lf 1008921229322190992) (lf 3522857)) (node (lf 84022336846697872777953286) (lf 106114751783085) (lf 14832804045) (lf 3440987)) (node (lf 2214846487) (lf 35738221977645) (lf 7449976939) (lf 12214919222))) (node (node (node (lf 22541666230281) (lf 116559775957036) (lf 22541666230281) (lf 22541666230281)) (lf 95119098552483) (lf 1477224662940811272) (lf 3293449)) (node (node (lf 10403094675) (lf 15435874371) (lf 10403094675) (lf 10403094675)) (lf 59926672416811) (lf 12544200348022960848916) (lf 3424567)) (node (lf 10330320810210796666888) (lf 3959857203) (lf 123160269275294) (lf 3506533)) (node (lf 14966841503) (lf 35738356244535) (lf 1957999) (lf 15436144742))) (node (node (node (lf 9887797121270329483268) (lf 123157382692916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628003282983) (lf 6241755205) (lf 3227927)) (node (node (lf 29139004465157) (lf 1966287) (lf 29139004465157) (lf 29139004465157)) (lf 8707709976289488437388) (lf 122060287959190) (lf 3547567)) (node (lf 972865490711134356) (lf 103366241058964) (lf 9445746397715736690848) (lf 3309935)) (node (lf 53330676293649) (lf 105565935550638) (lf 203416228479026) (lf 13892780056)))) (node (node (node (node (lf 4630585349) (lf 123155772080156) (lf 4630585349) (lf 4630585349)) (lf 8265006124671624773776) (lf 1153027620231053472) (lf 17249018081)) (node (node (lf 1433759) (lf 1597498) (lf 1433759) (lf 1433759)) (lf 26940786647049) (lf 1827023) (lf 3457315)) (node (node (lf 117110136283269) (lf 16108011622) (lf 117110136283269) (lf 117110136283269)) (lf 16040583343) (lf 1810525) (lf 3424597)) (node (lf 85837127663781805736280076) (lf 11584834534455804051498) (lf 130857454854342) (lf 3539327))) (node (node (node (lf 188423) (lf 123156577386536) (lf 188423) (lf 188423)) (lf 2751766563) (lf 5704818693) (lf 3326211)) (node (node (lf 14026940553) (lf 123158187999296) (lf 14026940553) (lf 14026940553)) (lf 1044931881915941000) (lf 5704933395) (lf 3391789)) (node (lf 118207768879251) (lf 106114751766697) (lf 1826911) (lf 3318163)) (node (lf 4228112411) (lf 106115557138605) (lf 7449960491) (lf 12886007872))) (node (node (node (lf 79790579942186610048679940) (lf 16107536428) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 95119098552453) (lf 630851) (lf 3244303)) (node (node (lf 15944596496403) (lf 2031683) (lf 15944596496403) (lf 15944596496403)) (lf 59926672416805) (lf 120960776315028) (lf 3359035)) (node (lf 1261025489527668744) (lf 3691405347) (lf 53332690051105) (lf 3424615)) (node (lf 35736342749209) (lf 69823350956087) (lf 132507192058031) (lf 2031751))) (node (node (node (lf 95118293049477) (lf 12080627764) (lf 95118293049477) (lf 95118293049477)) (lf 56628540203047) (lf 100344827939109294114897932) (lf 3408153)) (node (node (lf 83417800140907063963435012) (lf 1695870) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228259887) (lf 136903762043093) (lf 3424585)) (node (lf 1269787) (lf 103366241058964) (lf 811043) (lf 3391859)) (node (lf 106113677910173) (lf 1581121) (lf 16712007896) (lf 126454038577176))))) (node (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (lf 106113677893785) (lf 11806208975238779502624) (lf 1941693)) (node (node (lf 918828892453707908) (lf 12214460470) (lf 918828892453707908) (lf 918828892453707908)) (lf 127004935774371) (lf 13758931085) (lf 3195163)) (node (node (lf 117108525670547) (lf 16644735060) (lf 117108525670547) (lf 117108525670547)) (lf 7449468967) (lf 136904298930389) (lf 3195211)) (node (lf 10404369013426501148690) (lf 1396146124410372118) (lf 1603340847549022244) (lf 3252619))) (node (node (node (lf 10000343173) (lf 94569274638376) (lf 10000343173) (lf 10000343173)) (lf 2885984291) (lf 680003) (lf 141303956250849)) (node (node (lf 2214731785) (lf 15033172026) (lf 2214731785) (lf 2214731785)) (lf 1333091880732508168) (lf 53331750395921) (lf 3309863)) (node (node (lf 30238247673875) (lf 2031742) (lf 30238247673875) (lf 30238247673875)) (lf 35737416622121) (lf 53332555767837) (lf 3408215)) (node (lf 6936696433977169445004) (lf 1548349) (lf 130857387475110) (lf 11274616839))) (node (node (node (lf 1368199) (lf 98967589650476) (lf 1368199) (lf 1368199)) (lf 3020234789) (lf 963883583311200390) (lf 3482023)) (node (node (lf 1204243) (lf 1695939) (lf 1204243) (lf 1204243)) (lf 58827831861283) (lf 1744981) (lf 3391797)) (node (lf 118209782210711) (lf 106114751733905) (lf 69825498701855) (lf 3490145)) (node (lf 12819112095) (lf 12953559197) (lf 7315497005) (lf 14227767303))) (node (node (node (lf 684626317392527492) (lf 105565196386356) (lf 684626317392527492) (lf 684626317392527492)) (lf 810740302977712260) (lf 1679555) (lf 3440913)) (node (node (lf 46732801122323) (lf 14362001487) (lf 46732801122323) (lf 46732801122323)) (lf 130304007577765) (lf 1540282755446358038) (lf 3350935)) (node (lf 119307817394327) (lf 11363464594523139899412) (lf 1585320401457348640) (lf 3178861)) (node (lf 53328528777241) (lf 69823216705591) (lf 9445818464107210014928) (lf 98966247473176)))) (node (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (lf 106113677861009) (lf 106115691421857) (lf 140753327849660)) (node (node (lf 9961593105864873607174) (lf 123157516910646) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127005875364007) (lf 8707854109071898083468) (lf 3391773)) (node (node (lf 117108525703317) (lf 16107880534) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 1117015867454570708) (lf 3440973)) (node (lf 51129505521691) (lf 104465886920854) (lf 1612349146651181126) (lf 3416479))) (node (node (node (lf 11074117765) (lf 105564391079976) (lf 11074117765) (lf 11074117765)) (lf 87650737709102135901454371) (lf 1613893) (lf 3162371)) (node (node (lf 5436088337) (lf 1032250) (lf 5436088337) (lf 5436088337)) (lf 128104447402149) (lf 132505178579089) (lf 3424553)) (node (lf 47832447000599) (lf 35737416572945) (lf 15101305045) (lf 3539287)) (node (lf 8117414157133615890572) (lf 33539064504365) (lf 136905372803241) (lf 12080021511))) (node (node (node (lf 22541666164741) (lf 13087637548) (lf 22541666164741) (lf 22541666164741)) (lf 3557138469) (lf 5436383241) (lf 3547567)) (node (node (lf 5570224147) (lf 14362894422) (lf 5570224147) (lf 5570224147)) (lf 11678343330) (lf 1531274456545771588) (lf 3522869)) (node (lf 1253401) (lf 7084346957107568115856) (lf 105784551419033653416149022) (lf 3391845)) (node (lf 14966579355) (lf 12684992669) (lf 132507057627309) (lf 15033171975))) (node (node (node (lf 42333143965709) (lf 13893009460) (lf 42333143965709) (lf 42333143965709)) (lf 30239321546787) (lf 6241787981) (lf 3391763)) (node (node (lf 29138736029701) (lf 15435874383) (lf 29138736029701) (lf 29138736029701)) (lf 8707655931444491223180) (lf 122609976533143) (lf 3473729)) (node (lf 119307280490633) (lf 11363464594523139899412) (lf 9445746397716005191888) (lf 3244399)) (node (lf 35736342700049) (lf 69823216672799) (lf 811091) (lf 10201096216)))) (node (node (node (node (lf 873787397950718084) (lf 13892812828) (lf 873787397950718084) (lf 873787397950718084)) (lf 7084274890716363292816) (lf 1153027620231151792) (lf 1720444884026638398)) (node (node (lf 1695889) (lf 12214845494) (lf 1695889) (lf 1695889)) (lf 26940786663461) (lf 909391) (lf 3178785)) (node (node (lf 99516339626117) (lf 16107962464) (lf 99516339626117) (lf 99516339626117)) (lf 16040452267) (lf 6376104027) (lf 3227987)) (node (lf 51131384602653) (lf 104465886920854) (lf 13208364209366475784230) (lf 3441023))) (node (node (node (lf 13221798021) (lf 13892911144) (lf 13221798021) (lf 13221798021)) (lf 1351717) (lf 5704818693) (lf 3252619)) (node (node (lf 11879456909) (lf 13893107776) (lf 11879456909) (lf 11879456909)) (lf 792726454291169416) (lf 1080978823360118928) (lf 3195179)) (node (lf 84023517438318590189256710) (lf 106114751783081) (lf 14832803997) (lf 3211615)) (node (lf 4228128799) (lf 35738221977629) (lf 7315742819) (lf 475143))) (node (node (node (lf 1677860873) (lf 117659287601196) (lf 1677860873) (lf 1677860873)) (lf 99517145063587) (lf 180324605132808) (lf 3195149)) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (lf 59926403964965) (lf 1531274456545656852) (lf 3473719)) (node (lf 1261025489527685140) (lf 3557187619) (lf 122609909481630) (lf 3539301)) (node (lf 1318945) (lf 35738356244511) (lf 69826438324327) (lf 1966087))) (node (node (node (lf 95118293082253) (lf 126455917625396) (lf 95118293082253) (lf 95118293082253)) (lf 56628540153895) (lf 7315497029) (lf 3277079)) (node (node (lf 46731190509573) (lf 2031695) (lf 46731190509573) (lf 46731190509573)) (lf 1433647) (lf 118761685827734) (lf 3342663)) (node (lf 972861642219094152) (lf 12617949348) (lf 9445746396616225063072) (lf 3342703)) (node (lf 87045020344130017658339344) (lf 105565935550622) (lf 140754200363224) (lf 116558433779736)))) (node (node (node (node (lf 1409392645) (lf 126454307012636) (lf 1409392645) (lf 1409392645)) (lf 8265006124671624741008) (lf 1153027620096835744) (lf 17249018049)) (node (node (lf 1695903) (lf 647226) (lf 1695903) (lf 1695903)) (lf 10920688686960707141640) (lf 1958095) (lf 3522851)) (node (node (lf 7822122132367603810436) (lf 16644882534) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8781505959783715651750) (lf 53332555817045) (lf 3473749)) (node (lf 85837127663781805736230924) (lf 11584834534455804051482) (lf 130857454854310) (lf 10200743943))) (node (node (node (lf 319495) (lf 126455112319016) (lf 319495) (lf 319495)) (lf 3020202019) (lf 112163408068740) (lf 3350935)) (node (node (lf 11879587985) (lf 126456722931776) (lf 11879587985) (lf 11879587985)) (lf 1400875) (lf 6107619411) (lf 3522861)) (node (lf 100615985504407) (lf 97318390276241) (lf 53332690034775) (lf 3342687)) (node (lf 4228112407) (lf 106115557138589) (lf 7181459499) (lf 1597447))) (node (node (node (lf 84122371432581) (lf 16644407340) (lf 84122371432581) (lf 84122371432581)) (lf 99517145063557) (lf 876611) (lf 3260687)) (node (node (lf 29138736029715) (lf 2031811) (lf 29138736029715) (lf 29138736029715)) (lf 90673421238059478307651620) (lf 118761551593620) (lf 3391803)) (node (lf 88520954929301) (lf 3691405331) (lf 53332689952801) (lf 3457383)) (node (lf 53328528793625) (lf 69823350956079) (lf 131957436039342) (lf 1106046))) (node (node (node (lf 112710479093893) (lf 12214288438) (lf 112710479093893) (lf 112710479093893)) (lf 88858040197222780681601030) (lf 14027432133) (lf 3424537)) (node (node (lf 86321931657363) (lf 117661971955796) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 119311441764505) (lf 3457353)) (node (lf 32437673631771) (lf 1499191) (lf 6913024035) (lf 3424627)) (node (lf 106113677910169) (lf 35738356162593) (lf 140754200363224) (lf 16107372568))))))
set_option maxRecDepth 524288 in
private def p2294978 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ab611b83769557036c1bd4aa98a3a135a552c3ad15491c863908926954f08dc1bd47098e12118a552c1e508092a5615f839c8e4329cc39049798d621de4340471b92f21c6a549c5890ea71d3c356472191c223f42348a9f0bf610d43908a950ea6191c38f8a9301b60de41e6882501da200c28685051236244c29384b9099d2a4e26b8a930a3a246c3078527079a209254ac721152a08dc4d98861048e2a8e422895712492a862bc8580952b10d454a4a9f8b96249218dc5f90b3a168c30d831a94f3050c27b472190fa238447e84690e42170c2e88a7910c21b2c12786470ea62a7621a858895370e4c44b408190c202044124a9983e6055a390c9270e4229ce30d892494cf035c533492f81f22a3a390c8af11c223f4234887d124e29cc1aa872101f22094497860f079e218412783690d96191c3a984350bf221841278a958b0a15e449285a912411c8645788e111fa11a443e892714e62a54412892f0c1e0f3c430824f06aa192e1b586cd0c961c8436586470ea62a5e21a89c2952b22bc47088fd08d221f44938a731529270e4e18584952b0d541b586cd0e921c842fd8a8f12362a4e2808913152310d44e44a8f8a4e2a3621a84d6951724bc1e3860e94e70ea45398a898c3e2312543c1f315012a1628285fa9507079c540c05b02b929fe28685fa94fb0f1430f860e94f322bc1aa88e111fa29e42344a7b82860e4a53cc6030ba229cc4b8886081030f3c0404a77828a0e52179c0f309a501e603c81aa810302040d682f302fa0afc1d14a75869217b20b2c165056d29ce47e88e1074e0ec41d7882510c224bc538c5d10c1d29be142839094db0eac2014a6b81020bd2534c27307c60e0a533c1cb03151a0e3a4868294cb0e541c8812507a6055c2008a6392aa19fa108c3af06aa25ca100c201042129860a1839494bf09dc1c14a5d807a00fc1c34a5b84ee0a8252cc2770549295e31485f88e4b03cc1b8426b8f261c92131c263001209aa52ac20f068e107218dc31b0bbd294e09f80a28f231e443c986c494a3205c409846886730ce40514705869a0cec05146318c621c142314a4f86aa0ea41b44a4d8af2160a13ec385070604c413e827b12a108863c686328437086c0498220949702a405384089493073c2aa4a478972139a522c45701561142521c0f306d617cc2694a418af2164251fc94f06d128f6125887a9477241431089008e3b1e2438e4a3987ce0e1251bc70708c5282e08d8a0a8d23192c3484a35821a28ce1e683789463190438d84d2945f095415b4a2d8dd228ae32886dd073d28a61ee88ae944f150c30a4a25821a0de2511c3d30725288632887910c29287e1038170943b0ea44164a1b820a0de250cc3b50752212a50bc3a91019285615d82310579284e14480a2942325dc2694a0f904628360878a0b8a6e1372504c97706dd281e2c287530c8e1b2c1b84a05879609641be4a0384b226ca347c78f0d1d28061e589ff8b9a183a4e3c341138d085e2b785770392085a4fec341057927ee1b886c70c821bac20549f984b626ca4fbc61b0bf127d630f85f893e70d4c1b649f18a1627be30f85fa93db084c286817893d70d4c1c149b98d961de42bc89b893d31d4c3bc871e93bf0a244ef49e7862227960e380a293c7187445e49e1850a0e524efc3f1071d27761f9839293b70cdc14482ba93b3191c36546938c9e1a4a4ebc33701451d3e3c7874e93ab095c1bb49d3883e27460b68378939f0f041bb49cd8c8a1d124e5c9470c1d272625c84d2938f17342f649c58ce61a1e3c686868d7b1e3c35e49c38bde134a4e0c51d09b926fe080837892cf259c3a749bd8d9626ee32389b98ea616124dbc9b7067a0d0446049b7909a0d2442e49b5927a1baa35bc78d0d6d26ce1e583768c03186c30048cb9196005a4d8c7c911ca028a3bdc4b90af217d43bd86510e32134a3a8c7890ea1227644e87b9002d1ae634587730d7126be1a482ba935b219c30f887a8d4b1dcc35249ab92fa101a4d4c98b0e81269e4af86aa934b13f42fd49a38da21e4c33d49a1811e118c32d878d0e0d267e1c8839503a2052a4cec42f09bd266e29784dc8e8f1d243a349998a1617f24c4c10906f125f64be87908de71bcc4c486148ebb1e243ae499787820de24cac52f0a12137236dc64f0db5264e1db899183da10124c7c52703da159a4c6c60b06f1262e3c987909313193c3ce49878f2e1b563c486d4930b1e5c4c1c7890e51260613b859092ff07cc204497d8f261ba2367c64f0d9d25ee36389798f1e19f24bbc9690d99084610880a292eb1dec2fa46638dee18fe047863f0cc525ce121836892e3093c1b4496f81b60de24b6c24b06d125ae0f9840492d3192c390423385ea0bc411982ce92cf1e3c37549658a1617ea4b1c3c1082d1d663c9875892c31ba44afc7930da1257600b829301a60e524adc00712b3004413249578b5e17e24aac7890dd9254e0cf819b00e206040bf89518006023c319878d0cb518de00186358c6e18d24a7c6cb129b1de43a9494b86a60daa4a4c64f0de5251e29a8468928b1bac4a1c78f0e35250606d837c927f000c23186350f0e1c22364c6450d9124f63c786c69277096c1bb49398b560a2c15d4937914624d621a84ce926709dc2c889318be20e0a497c53908d124b6099854507b624ae27385f3070924a6290853f0acd) (q (ReplayFast.packedGroup 6 0x1cb2373c7ad0e2d11a601c86e6885b012421644218f821082223c49b088d112624d8448888b1f143874425892610942224015802a11a2005c00b08d1004e0098468802f236c00b477991a6005a3b9c7f1002d1dc646f80168ecb221400b475f9166005a3a4c86b002d1cf646780168e6b235c00b47339026005a398c8e1002d1cb641980168e2f213c00b470f918e005a373c7bf002d10b621680168843108400b446788ce005a215c42b002d18f6373863c8d531b9c354468d8dce1a3233cc6e70cf1118e39e8462811f1cf404740038e7a000a32ac73d0ca918e63b986388e171dcc3b844c58f0e1312351c7870d4519d63c386748deb1e3451b46338f1a18ca32bc78d0cad19363c5864c845f1bd411740258dea009235ac6f50d691afe37a86be8d331e2434c46438f12190a37ec7890df91a563c786948cdb1e3c33646678f1e199a332c78f0cc91b7e3c786de8cbb1d2432e463b8e9218ea380c7490e591bfe3a487008cd31de433446618ef21982360c7790ebd1a7e3bc86fe8cdf1e4c337430b8f260c2a335c7930cd503463c980d08beb1e042fa469d8f0617d234dc7850be91a663bf85f48d2b1df42fa45c18eca170228dc7350a3519be398851a8cdb1ccc28d44c58e2e131223ec70f08f9118e385846286171b04185422f8d3e08ba335c699045d19a634e822e8ccf1a6c11741c38d2a070a068c66d01a1199633780d08167199c05946618cd202ca32ec66b0165196633280b2811f1984047464d8cb2023a324c65d011d009632680248c87190c012463b8c920092001c63b000518e631c80028c7b18f400149538766254a585c04516152576009895c957b00f455e4707892e1c1a566c52d159928e61ad8a38850700fc141427f807e09fa09ac03d02690a0601f8280898b109c26245db892e176a2a8c4950aa1153e24a854e80bb00ec02e444580821112255c491095504e601e8138826f00f409b4069808601a2033c04300cd12de24c84b6896b126425a44b3893212ca0a5c04502950536022814c829301140a44293808e0a4a148c0470521155624e8554887f10ac21f45df893e177a2abc49d0aad111e21684468bc3127c2f04449885a11220b5c04302d5292624e8a48967712e409784e6967319dc32fc65f011d2cde09b82218006088433946338c66000a030c061056d2cd621a84569667049427b431f8baa0c7a372c6f50dc92cc61cf8b2f8d8a1b763c986dc93cf02fc4f34b2d828a0e4a4bac79312e918d6073895087ef061400186350d110fd61fb809d07e91c1e23185db0e0e1e343b64b2b80ca2c0c0bd848b005a021a594c53d09e12c9e0a38392964b122424582f09647092c3f14b21890212242f44b1f8a9a15244d04b1d8996133a34bc697011d112e2b1844b09c92c6e2ea85a683ef023c0fb86978cb21e2c34b4b19812a024c1fd4b178282154c2794b15893a12642ba465f8ee6197a589c35314bd2c4645388af0a862292265c5ef0996161209ec13d09e92c3e0a184f4961b12e42684a1387260e4409f8a129617106420f81d113ad2c261f983f101452c1e1a98972960b0d1c4eb4b0380ca0312580c4b909d12bfe014817095fb049457dc53d09e914fe25f853f09c901de03b8205035d18be3c5862f00052be609284e8939b09ac37c47298ace27343944af7867a105a0b5c0b9004e05ac0334af580520dd2579c50109e92bc63ac86aa95df0dac4bb84d08c0316bc3004aed87820dd2575c0eb15c91c36386846295d3092c154439984da0e62573c57914b61d4c2c14ae582ba25ec1b54ae386aa0ea41b54ae18e42242256fc4a908b127961ca83930632279256ec28907212b6e1df837495b312e421a84d313d21602568c3d506b610044b089ca957b04ac09389509547092c4f94aa1886a2a824ecc53d09f11ac64ec86b0953f18ac54dc5010bf52a2e314895694e70a144cf49cb825e0e124a3c4430b250d0e1a1833501451b1e28386af8c5617ea342c6ed0f121abc33fc05b0551196e3c4867e8c9f249c53980808c8f193c34240818102246c3908909124e191628385fa8103249c0408aa28c83196c047408191fa23842348a9f15a2200c36387211212238447e88af13960e9c02d8ad9010221f41e083cb118a2184194824705521abc35886450c8e1bb4340840102b60f4c1ea81251535020606d88e111fa1c8448489cb074e2b44401894708d222bc12580eb010220943208a8b079e1ab44628abd10c12b6602d83a715ae21f41e083cd07962314412886106522a0c123897905512b5e1aa824b06ce1b464bd815c8ca31b4432886e908092b56136839495a7110c2bc858e95a31c845688908952b08d41e98a948d8f1c8448486c710062b464b28926959f0f3408d83788d8f238447e84690e4224244a386c71236075c5668507124d1b1e0eb88fd11c2079c0f98825118a2a2c1e38419091a06ac0e681af01aa062a040c3550d8e1b7c1b5836901d608dc1278080959b15dc23f84da839f073c0c54acb8c8e1ac2186c61d0bf50b3618682cc95930a2c1c84ac78462267a4aec01101a625741ca831907252b1624184810c1d2b0e1e98418958325541544abf8f121aba55ec32905512aee0768a829573211455bc61b12ad2ad630e891a95670aa4557c40912ab25543574721924e1c845574ab194e6249a557ca730bf1) (ReplayFast.packedGroup 6 0x4c00a842c96fb1ba44c586130baa2dee42e85a90b3d2de63d286e90dba262c3098b730c292dde3fd88031472185446b81c10a8615040668b75830a271409b4b73831a0eac46b839d0a320b140c2868b0e16176a5b8c7a510b929b63a982a8945b0ca41d588d7080605f437581ab0d7a01ac17248d786520eac51684028f7f08dc4a047a5865229b239cc37f0f7e1e9439c88d70fea154442947a591c21e9446987a096d3183c2e88b5c968b0f9c1ad8b4514712d665ac8b69120d2d665ac87e707962d8c5b6c61b0ffd2d665b68b5910ca0f2c5af8b6f8c3622aa5accb590c3a186c4108b6787aa0d6c0f28aa50dd21bac37686f112be250c32d874716a12d665b3880907962d625b6c87107962cfc5b5c61b12092da640088ad10462d9e1ea8b6581da07944638aa496c7183c2e88b61802a004c3b84b5f8c1e17445adc015002622725acc60f0ba20054009872c96af07941ea8aa50dda196c1ad86e912be1bc43a386eb128618745a8c0ed02ba055c027805516a2149c2b584d70922108c5a24b5191a223ac5a2c8cf07052cfe30785d10eff00543bf47398f7e2d1439c8829105a20ac40288431636204c4174b1b8fc603b41ad83d503ca2a9437486eb0dda1bc44af89430cb61d1c4e5815d1076140441e85270ad628de22784d68e731efc39c885f108e1f944248a371026213251bc80711c2234a39cc7bf0e72218c44a87e910fe202c51b8813110128de1d98a3a8e732d143df87390fd61f9c3f088010f82204c3f647c187aa0d6c1d9832908061ba44af8a5f0ffa1b743d686f10e8e262c3e087fb0a02111c1c1826d0e42237e4c58b1b0c251f061ea83b30fde149c0f6856b0ace128c401835b073a184c2a082c50e0d1ce63df87390f26230c46e87db11ee22b4411887b06b603b41d983c10f821894493891907ce149c0f38b5702ba055c0278055119e0e0c36986df11bd233e1398b508f83183c5ae85cb12451e4e3f887930766203c30f87c08f271fc43c9861f13c62d6c40747938fe21e4c3e0c8090f82203a3f8c899102621923c9cb4101da1e4c097805b146d1e4e3f88501119e2d6c02d81e70a4e03b40ae867b0cfa1a0432d86dd0d1e250c5658745033e135c2b3806d00e2108c24a87930f5e2d623c9c3c1083202041e98b3f0f262d2a5adc1e70a4e03b43dd88b1116a016c541867b0cfa1a0436e868f1596067c0368b59967e254c5a9c3e30f59233e45e87c110e91fc645d88730f830f043f8473991c20ca42a888dd11ee22b441183d501da079420186e90dda196c0ae8b5302ad154619488e111a620343d1881510220d6c1ea805b08061ba437686f112be1b744c5865b157e1d1c4e587ad1036140440e81f3119e056c07080f102562d1c3e0812b157a18dc25487390ad615a428f8550968f0d6c1ce839f0c2a0b0c28c83f6968b1efc46b8b4716b22d6c5a2889513de22025aec01500261d924f1c61f13c52d6e41789ef10852d6642f8b4993de21325a2cb4516912d1e3f689ef10012d165a288ad0766208a5a2cb4507662d1a5abc35b0cf619f44af86dd0d1e0e0c3d6819f04de01b44a94b55858225425a9c055009e0d6c4af86dd07061eb45a8c26f15792d3e1238a4c95cf091c5734b499686230c456882316922d363118922969303b402d88f711ba02045a5812f169224425a5c159134628e25a4c3e701da0d6c02d812509ea14f430a879d0f2a1b6c372864712860e0c3d6839f02ba09bc0c781e3157a10dc26b4b4793de203a5a2c9ef11312d0e2fd8b418c3e186c4604a3782b219ec4af8a36967f09bc11c82a48cc7124c331842491af1efc47088d7109220ac3f48b3d901628ee19481e508161bb432d80ed150128de51c872091c3238440383ab1019257607685270ad6135c24884231579235e46b8807101a1f84402832907560f5402d84030dda2afc3e248d791ae23861d683b91095235e46b8827105a20d441887e306b60f5455280ed03ca1ba437686dd0cb6055c0ae805100ae237e3c988db85860e723c9c35b0f262af246bc8d311662002469c0ed03ca233e46583d510960ca402d840b14c60572465c405118f1bb432d8a8091671f943f5832906b60f5420186e912be297c442c7fd10d71ffc427c61b106716a42fb47bf914621c43fb8839120e222c40c88550f7e1f2445c88138782187c3f8c60f13ea106420f85e306220fec3e8c09306a11f261d988e311920f5455281e506521ba437686f115a21b7432d8abf11fe1eb4280890100b62a0c0ad80e90cba1f0455e465d80da12a432e47c5848e0aa23dfc855103220e43fb87bf00221f1445c83c104ca0dda3e2c3b307aa2a940f283290dd21bb437886dd0cb62afc3d6805b0f1e1f061378239053d1efe40c83b30fee047c39a8223132e22e41ea8aa503ca0ca437486ed0de21b7432d87ad0f1f238c464805b02ba056c3c780e915791eb61ad879385820e723c7c06d0cba12842548901147615da0e5c1cb01ae05323c6c33d08291e2e1a9878106d61e2649e86d28f0f0d5c1ac86368f0b122424284e08f07092c402478186a60e123bfc0130e691df600987488ef300344ae40178fb2005a3b9c7d10ef11dc63d087728ecb1f743b8475f8f6a1d923a4c7bd0ebd1cf63d887488e6b1f2446547338f9a1cf2398c7d50e691cb63d287328e2f1f7c398470f8f52))) (q (q (ReplayFast.packedGroup 6 0x1b7c1b3812101d620625a8c8e5078a2cfe2a88b3e8e770d6c5bf8b8b0d8a1b344af86dd13161a0c4b4874714be27ac30a861304da17543858b7b10b51c2e4f58273147204ac093835b14be272c1d7839d073e0b142ed870b0a321cec345854f16a206125c6c85310ba172c5be4b518ab2079c5a84b8b81e6092c1b64b7d80162df25bfc0f306b60f1453e85d10b9a092c1b686c512be262c52f89eb0c2609b42ea891d11ea169c2a88b7e97032d0445c835b171621345c0821097170d6c3be83a716f22e06362895f14be22fc5bbc5f90b5223025acc4bd09a11e4e3c988df87ce2a24040479391be2d641bf8813108e21c45a0887916e60f1c3c98b4296e721bc30785cb16cf0054009800b0e792d6646f88c516b222f445c8b4106b623045b989cb14be22ec5b388be96e7219c426837f0da61b543a787970c2a14f42b88793079a183c2e1824715392d665a0884d10ce22e45ac88b706b60dfc4608b7314be0e0c45f826d109e1e4c1e6860f0b96002c5c04b7390ce22dc45c86d90d062aec540880f01b60f340d7860f091a0df400a800b04c92d6645b81e7101e0f3430788c10b962d5e00a801300161d2246fc8df12e7219c4d6886f078a29f42a885d1002a004c39e48df96820b9e1e5860f0efa107c17389b28efb183c2e888b70aa200543be48d3930e184a3d6c37f0fda187c3e488130f5a0f9c40147ad8fce187c3e487e5075e0d6c3fb89730d8a1b744af87f50fe61e7c3f787a114be1eb43fe81210fc203e44698b570a4e237a5abc6cd0d221b1436e819f00da236c4a948d38c3e1f243f283af06b625cc362895f14be1ff43d088d311bf1fec3ff884f0a02111c4f5826d11be200a469c6c512be1b7430f87c90fca1eb44c587f30f3e07ac0ed865f0cee200c1ad8a390c2a0e7c2a18181026d04861e3860f073e05f40d481ab005a123400981208f931fd41e28b568117022c4838801115a0f543e480f307522b8c49e86eb154a1e94202882310be07cc1e7892312321734310860e8f93022c4568801120e1f2442f83ab16b2234c4114b5987aa1e94374898b0dba257c5b989268f93022c43d88f916be1f245ac4b5f94060f2c514c379048b045c0828764811709141a9808b11461fac5b78b5f1432212c5bc8329127a1bac514840296c72cec4524b5f86a62d1c1d383cf16f2203449e81e50dd610141ee8720968f22845af408b86a60ea41ea808b16c62ddc5bc87c71192238c42a87a504861ba41b3895f0dba262c07580ef168e24225bbc3d50d8a24f44af86eb1396297c3d2840510ae216c0f9885916ce21725b1c3a90fca1e9440bc6eb127a25ca045c3a906a60b445b1881716ee2de440c80eb06ce09240454b7981e60daa5bbc3d50d8a24f44af86eb1396297c55284051036207c0f9881d10422d9e280884e902f2d8c1e788170c3a186c5b389048d73061435c82c896cf0f541d4835301e60dac49e86eb080a07cc48b4b6387aa0ea41a987f716c61f8407c836b0d8a24f44af86eb14be10143fe81ed0ff61ffc5b2c61d17052d8e3fa83cf16da2d5a5a3ca39024e2d1c0448b44874b184c1d28303145b16f404787758eea176a412c25906ed1ce6412815c848b0914516873896bf15445af4b578aa22d8a516c3cf102e186c516807d035e045c43c4a2d8c36235e1e788791406286c00b48b394361dca412c6810d3e115a40bc60f0ba217343c7c8f50aa2004c00a80168e73091439c88a110ca2d641e58b6f0aa11ce612287390fce1fd41e58b5916da154239cc2450f1e1ce23e4c3cb04c20dda3c7c61b05a21e3c5ac801901162d5c410408b87aa0d6c3e388c911c6206448483ad154a1ba44af86dd131628e45a28383073a184c093808b04de16f43e0c0030d760b223c7c8e516ae205a39cc3d5048a1ce45ac8551079621c45b288088e73127424c88e5102e15cc5b345518c1e17440054245848a154439c878f10c91ce639c878f0fcd1ce639c88470f1f0f3408b81af005e0df239cc7390c3624941ea87a50dd2262c36e895f16e51ce61ea87a50dd2262c36e895f16e602022a8c8e10aa2203445188d30fd5154612280190f82186c3ff861d0aa2201c5b388548aa3154439c882516ae242239cc3d506b6186c5b886e912be262c36e88e1073a28e452e82c3024e04ac39c878e8f8323841228019000a1f243f287f70fc21f0445947c991c2235c40388d310a915462a887c91031235e04083d50f4a1ba44c586dd12be0d6c470839d14722974161812702561e3c39c85510f911ce60f283d50f4a1ba436e88e10f5a1bb432d86f111a61ce23c7c811168d1ce6194878f1031091639c824508ca025c04f886f010a0f340d781ab020a062a122c24510ca2dbc1e6860f16b6172c4554245831a0d6c1ea8b790fca1f9c3f7879f0f4a0f34374895f1316091430e8b76848b0f543d286e913161b744af83ab06b6063430780810b86235c51c8a2d019a06ec1228b4696f30f541ad8b79079a211c3d286e912be297c5c4c877170f21e45c2c61b170716a42fc4b7987aa2de430d8b710dd2257c36e898b124a21745b9c3d507561eb41ad8a5f1472184c30a812702562dca5bcc3d50c1e02045bc895f0dd21e945be85cb16e12df600980150dcd2de61ea835b14be28e41c18127025609b41398b7910b62e045be8b70970316a42e585a316ff) (ReplayFast.packedGroup 6 0x91c5ea88b911af0f0446b4bd58f92215419483ab05522b2c3778403174f0f6404047c991ca0f2c59f41518f9205445d385f91717092c0798b8b115616a445484350af22f4e2c287570eaa1b3c4b4836d0be60bca5c5c35517162f4636686cb129a25a40798a96979f09b40928394979b06041d14bcb883e10645ddc3f3068513b6276839496af22dc5ab497395c60f644b94baf8d9a25a41794bab807a00ec0ac46b18d620aa25d3c0f30c3e187430d89251156230448b8ac787b22b8c1d481f312e726d42024147828e13da465c4e50c2211042ea859c8e731b0436542e787be0f84324415181161f245d382e710ca21e45b9815110ce25cc1e388470bf617e440482470b5203b443b805b086a15e42c287550dfe25a422b84d70886149c439850110e9054643c8b73074e1ce443984b9119616a443b805b086a15e422184570df21c0c37d826b0eb225244a1874f09d2164c269858502a20a5c20548cb90f22dcc1d385f71196211c194824710e612e443487af0a22016c21a855905521ab43598acb12861d3c37f86ef09a6133c2c2845b08160384078846f0afa02bc25587158c7a1c52465cb73074e0f3c404808103ca03b41ec88ca8e732dcc1d3805b0e72211c1e78809178e2d9c43a84ad17551ce6194824715822eba173c7c90e722b1c17385fb0bf2235c1e083cd1182213440785a901da22fc2bc824714ca22ec221805b174b10d45a3c4570b0a2cf63a786fa94cb140445e8527151a10d44ddc9bb0e3d235e2fc82e70c1e0ddc1bc8b470bc6172c019841f04ca22dc00a47398f922cf42fc8a6511ae0e9c1e583cd174a16a45dd832910ae201c42d843500b6079407684430e712eee5d285a917760794403881f00b610d42bc8247177e2f263ab8584974b2174410832903ca2eea46bca650c1e0ddc3dc8379010208dc01983d9174a2f241948b8d0b9a235c2e888f50026047a5e4c68508052e961d583ad171a17345d24a658bf6140453283a707960f345d68bbb065221644038bc7957603b42938bc58cfa250c5464bbb9776102a532c5fb0a02183c1bb837901b600cc53288a111562dc62e58b5a94cb0ff45b885cd0b962e341328329075608c400a8a6503e623b259ec89317860e9c1e583cd167a21225e1c60f1783172c5d44bbf8d6a191c5db4b478c1e0ddc1bc80330ba6099424680110462047c1ca8a6703552b1e431888110270b9c40947b98f722d1c1bb8ac706f12ef61ec8a2696cf21bc5b34bbb8dda196c55f805b176d2ee61238582976f0aa4153823704da0dec1ca80db024a05625dac26d17670e441ca81d11763034c0a54baf88060f6443e4bad83e6079440e4bab8a0215da5d4c889002a002c009875e974f1f2430f861d0c3622ac5b8c8c1124a0f6448b81f310f22dc41d383cd080a2084376865b15752dc648b81f310f20ddc1bc80db00662a0434186f1154a2dc45d2c8d710412e8e273826b0cf52e861c98395063208c41494147828e15542784b9f820a1d225cec31905252e6e123885697330f643904b97944e22323f8c26d0b451f263f587f106aa2db43e487f909722c8c3ff85f90b521ff421a85790b0a25d43a64b9581ce03ec49f4b8f8c222b0e4c284e48f932db41aa83650fea2e3c3f687c90fca17e41d78243086a1ffc2d487fd0af216143a687570dba1b3c1b780f90fc20f1c5618120971f1ffc5918a4f0d9a1b2c4b4894d171e213c3fe8b938af22e4621a8584971f1fcc3cf87ef0a021fec21a8585138617bc2bd857d01ce03ec5c0c4cf0c7a2da628f85250e1918d60fa823b049218d23f8c7eb0fce2db43f88b68958f00cc1328011158d2da63fc84b90bf22d8c3fd87ff0b521ff422184350af21c2c2c2874d0eaa09ac37f84e508a214f4250857296c717ec5aec5590a211fc63f385f90bf614043fd87ff0b521ff421a85790e1616143a6875513161bfc4b487470fe21fb41e0860f0bc6107a3f8c7f30f3e1fbc40183d90c2a184c2ec85d70fe22af625484a307351fc62a3843508b60164029865f073619c42928a8d099e15ac25e81ed01f91c2e11b824713661f9220dc277070315e42c942df85fe2af2045c08b06fe0b7c44c88ad11461fac30f83e30fe2212c1a980f304860db436286cd0d9609ac34186910e8e2b2c38588af0c3e227c3db88a107de0fb41c083a7078e203420d88a711562d6c25685730aee14f42808b6296b7002c5ad441b86ce079c293865f02ae159c0cd868b024e15040c3438187a6187c20d832115e60e041504af380b60562385c61f07c6212c121835301e60db436686ff0d061b144c5895f115e272c4528385024a016c54086150a7a13e45798441114e157c22c43e3878a2d1a16fc08b05be0f8c1f3892687c7230c1f189271002241c49187ad10be2d341e0887b04221b14366895f0dba262c34189690e8e18543858612969b23e430788df8b961e4a3d6c3c513fd1e4e0058b5c898723e42a88b6887c72d34461439b8a82151c4d0436780aa07c40ae42df81161eb43c988df06cd03461f283e30c7e19241ad82e505be01cc038839b05860b143868637157a130c0684b7f858615fc3354b7b897a049c068436796822e041b380808e770cac03682e486cf0d6c39d8b5110aa090c1b386d30f2a297c4f58613120609b42ea859f0b5224121b3cb5110aa0ebc4728365127a)) (q (ReplayFast.packedGroup 6 0x294a5dcc5c51771318e25f84c1127d152e27484eb098218dc384854b0c9104a6096812912a131861ae835f0c65317e62f85f10bde297c62484e498bf09dc2c987630ec21b6c3808a5f18bb17cc2724c5b8cb61d1262bc62918ad31662a18610919709ac4c588ca853f056c0ae812501b60e541bd826d046e0a7a62bc345077a107a62ac3bf06f1314e28085f68e37134c38d815898a310d42c085ef099d313e1cf80cd189b0e741cf85b9030a1a343864c4b81da07945404c498e021b62623c8090786211a622c915153e2432621c779023d31064038a1b0dcd30c640f8117186130fe40581170ebd2e7e1e48b9e987b16ec4ba4c3b87ce0d6c513898713952e7e1bb8379006609645cf4c399612106261bc71d0ea216242c082370bde0dd461ac0db09a52cbe1bb837904c20964597495d83062572619c0db139130c640f81050e6130b625e84d2977315ec5dc43d787ae30b4202476d8eda176a617c30705fe0a82616c1b3073d30ae2bd85809853175c2c74a6986b629a21f2c35b02560f92613c5ef0b253096384857d0c6d308e0be81a898430c9c1ef84028d6f1adc3204c1f851a167a60ec74f128610f412689c286030e7c18082c898371f5c46c89a098330cbc0f7840a982f077c095815a982b0efc1de8806982706ec1cf4c11903a041408b877297f715f45fd4c0f8782183c2e5881282a3107c0a88418919f0e0c467838487cb0f941c24bd793162f5c2b84c0d8b961dfe472877e96c31fd40058b6098172c442724c098b962d9a603c32b055130165ab85cb1181300e02a81e302b930062e685d117e323d400a800b17e11df63be884c97ff0fbc1f6864097fb151c30a4bfb847a160a1ccc3d307312fe602a81ef02b92d863fa8b6097ef08c41c84991875a26425fac25914d6005200dc2a100360a9a5f9c105022e1dc25f8c013002d2fbe1ec87a497db08dc1be4beb85fe184a5f4c51f0acd00ee01e803b02b52f9e1e08be5879a203a5f1c46f08da135a5f0c3cb079a201a5efc491092a15a25eec6250c46245a5edca5f07492cbe082801695f708c41ca466f8976060c2918afb0cdd2c6e30a854f15f712ec28b84d0937303cc571495d8976147c2a0866e8823070420841b9836e06e430a47c9892e12543084603884e10a44ba43d58a8e1042090c361047a15f4265897480f301e441688391086180c090884510560f545ec835b0fc61f244ae8b1b154a1ba44af898b1472272c30a812515f620ea4aec805079a183c40985cb1081204e41b89b88f9320ac1ea87e3105203cc1d489730f1607cc097883d153620ea090c82d0c0620ac5ec882f102621141f3883917b20d6c3f1882901e6048440283b106d61e2c3628125025e257c36e898b10760e0c1ce86150c260c1c115853d0f9213d4097883b01e60dac366874712d21404572883d00a2015c4ae47c983ce2f6c2b8883c82431f8c41c882901e620dc1e3860f02420ebc41385510ba21f22090c36b165e04825edc3e70762079c3c5883d025e140441d4bd98c3621025ccc7990d82163a5afca3913462a62563c6990f2d299e130837492e703cc46bc3a912e5180e41b88390fc620b4301882914ce210430d85f90bf6235c2d48a3b107e10d42bc8b5f17760f344028bd117322b1a5e8c4d309ae12e441d85010a4e20f25ddc61b0c1e0ddc1bc85cd0b9600cc00a8264958f1c8c38f8949129a101c2c0858505ba2b1a5afc1f303ca20f44028501079a20ec30785c315b12b1e41382371365235e46b882e94cf036c0768379079a201251dc3a707560eb41bb8379104e2014019810514061c3a301c8390c061f8a4dcc00b0f930054009870e8c071f2441780f313722b8c36689690bf6180c41e8501152220ea301c0f30752180a4dcc3a90c3a20f4301c60310891f261aa80f3106e1ea430f85f90f92256441388410b52093c41f843513720dba4acc3c517951f2641b87a9074e0ebc20c841f1776209a0a8c3f30e09022e351828280f3022c0a888ad00f2249c49187c910f60d54400890701e628ec5a683a706d624f4375895911860f641948aa510be0f3c4114a3b92461f2443d83551002241c0798b4d074e0dac49e86eb1476230c1ec840294772004483895981e60d541d3836b12461eb442f824317a11f26400890710f603cc49186230c42230c48c8ac7124d180e0f98972891f12ec28f84d088230fac30a40799002241c03c8923169a0e9c1e083cb079a230c42f8a3b104501e644a88f9091e230c1e0837906ee00cc208879300f2256408f40798fba23e4122823107220e545848a6700f110461e0837906ee00cc3ee88f914061d9406986030ef20e541c98793051e1044584807b80f608ca247c8ad1002241c49186211232249c1ec848f10be0ca43e486ed157e091c33f448f83e622b447c85cd0f262d7c41183ad01da149c55286eb0de21a3c4a18747033e135c2b5806b085e12842474bd78a7a185259fc31d0bbd1f263d283d9124d0546045815111461fdc44587c910e20d545b58b3f117217e45a8885504860ebc48285a912060da402d85790d8a1b2c36e8acb129a0aa42c1832105aa10741e9839c974f0f1c40c4b3f914621c41aa87f707522cfc12589b506d12cfe59f8855174e1e923bfc00b0efd2cfe4728b3f079e20640408bd587b22a923e4c7f711462dac3e4885500b6) (ReplayFast.packedGroup 6 0x5e266ec17b038a05da66dc28b057605ec0bb81c50671281e26e84db01b610bc5034cd98d46192266bc0e306d53356125858899a7054c45641a78416069a535c34114d5069e0fe80a2810b06a40d3848b01093346103841e984f309c2724ccf86a60da2666c4fd0bf9332e27e84dc9993075c20e4cc792fa25aa5d1c1df0a8a2e8c0ad4cc5888613aa661c27304de2542660c125197f110427b4cbd825e110c65e84e90be617bc1c38c690b2532f6397872b0db61b041c385f10b2532ee0f98a2702b6191c3ce49a98c2a26a42b34cb9825e110c5804cb781c203c43194cb386a6252436786db1966100a469c5a30b3a09b42ea88d313d52cf62c08b3d08a132d62d786290bfd32ce1c1829706d132c64a184ce995f09dc52c844d0b2532b6360871e995703ac0f286d18da20dc264cc20b03fa2c2464c4ca994220dc2653c40514c6056a2d2c5ad0b4932366468742994b032409a444b8e8e112c2674ca38cea04d2650c4f5072a0c640ea83f8993f0c641fc4c9d81b6137264dc2611139321664284ea99330d0c20b4c7f89ee13c40e980d3029131ee27b8c7b18e5302e36a8797144d2dc6145839496df12e42724ad987ba1852536c4510b1e1d6437c415396de054a452c4df09ba14d421f482d8226137c0158176837b04bc4e585f309cd054e0a988a718161fac45288a3037a226445585f912ae2dc42d4882d101a22a421a857900b6320443283cd18fe2b641bb884b0b8608dc1948a6d0b0531fe45585cd114a228c60587eb02a6229c1e58ad9101a2dc64ab8bc7105922960de88991156302c3f5815316e232641d388650796212c45389a5114a07cc4ab882d00b60ca41238c7e993322ac5b881bd1132302c3f583a702a6229c0f988ab12ae20b402d824b15820ca442583cf101a25ee075897a992f17bc2c34c9581d62a0a648c24b1499321e64386e8981722ac6058b8311512e5628f85251729302e60589651145302e21a8153115617ec4ab8505105a229422184b9181630e62bc8c38991f16b42fc496d86a625b2646c94309a130ce07d8950837b06f44554b118e3e25345568584837b30cc0de81531622187c5b88c798a2217ea5b8c8a116e231e2619cb110fd627d40a988a7074e0f041e383c510ca203442580eb115616bc416824f12f70dc44bd8a82962327d458888a90b5222aa588c9ef0a16228c21a8c33105a06f445284b9088615e458884e518731c9c395874f0d3e1b042c284570532164a588c1bd02a62c42619cc9513e92eee2c7875d0f2e31620dec61f037a2a143f541bd93ea06f464b4ad991422b643074b8b92ee2a324ebca9d18722c240fe89d7082d2a761058347083d06f630f85fb09fa228c0de80f3153a21920dec29511422e2c40683c7086a06f44328b5b177622aa5c5c153178e229a5adc8a115b314e45ad4a9d878225ba392c5270972134427283e392861c9a0a9c8a116b618742988ad90c1e170c39283e310962ebc45189f5153617ec452850d0fd610d40a988a90b5a20b41238c81153a21943aa837912d230ca56cc7250c3a27d42fd850d0fd632544168baf11461c941e08b8b10c91c963928c8c8f7310d464047b781e61e2a392c7b70b86226430e8a9b114a2ebc45187250f7222a40a9c5790972054c21a851d13d3160449bc9e9099d1ee630e8a9b114a12e42d685fb105a143421a87eb126e320402d88650f720de443f80db025e1c6a392c61d153622945d788a30972226456c88a90b5a17ec416850d086a1fac64088650e4a0f2c406884b048e324256cc7b70c1a2ebc451861d153622942e18153888612e42bc843515b216043a6875504d61bfc27484e508a2115c29e84a102a615bc28687ea975f187432247b78c3a1edc32288a28f6f22645d787b6990303cc0de489b8ade07242ab47b7991a187464088a11536229425c85fb0a1a1fac21a872116b611ac3db84d305e6036c1bd88648f6f10d430e8a9b114a12e43db889b113e1c8c3238c991152323c392880c99331c7c4a6869f0e321d64135857908861604272858f148a16d42ec8b1e926f187454d88a50a3a14cc49b880d0e46191c6258c97905a32562d788aa992725d43624725874e0f341e788651096093c3924baf8c3a320444c85f9046e0e9c30e8a9b0bf6229428684b90fd610d4648880d079a2eba648ca9b114a12e464880ed09a524de25c84c7126d3246391871f0c8e25346478b931151323e2d685fb105a143462587ea990322846404baf90ca1c965d787248bef14342fb4c8d8c3a17e2645c61d14fd31e663c860e98a718746294c79914231e2644c1e702ad321e4c58a2698bf110c62f4c858e021d825cecb9d0725320e376840099032d6c298860e92f3016c154897902b531fe15486b3157e1a0c376815b0802049409783d3072621fa305c3790c1617ea63ec4fd09e213dc63dc1d30aa92b06560840a98f314d45ad43db87b631de0f0840498eb25dc1b54c7389fa13c2638c435151a27a42c44b3b84a60db21a5c9cb18922cea19cc34b067131be31385f70b521122636c05112a12f4e1a983dd0709290e49e89431485195e019811e837b092c5e985f10bde28441b640758336067c0de80750cae19025e9c24b17a531ae0e2814898d31b0436b4c6789b6137401a843e8a5b14b4256857698cb013c074815c94a72c241c88393051e)))) (q (q (ReplayFast.packedGroup 6 0x25c45b86290bce16bc41b85e9068a214c12385a911e215e4190849b093a1d743fa805b08ca23a463988e5086a16143a687570eaa262c35a86ff0546115c13682770b1a222447e839107a6184a232c4e30eba23d447c849f0932027c04b88b70c52179c2ac85af106e1fd42fd851100b617a41a2885308ca2284557860f0a6e1364528899703ce0ecc43780eb15ad2abe23283a707820f1c4378a5106aa079c575475d91f223d424f8499013e025c45b86290bce16a447888fd0b5e20dc4b28d990bf5025e47c809f11ea126424f80970b5e365204bc3fd11f2027c47a8499093e20dc30d85e711fa16a4478875d1112025c2fd886f155e23b46c887f512ca366628288e511d2365e21a84b90a86110c61c84e49b2323d447c824b093e126404f861b0bd20c8423287b900b607cc4728c6f158229441d385370c1d2abe47c86450a1a23943dc87f48ebb23d447c849f0932027c30d85e70b5223c441b875d11da2a6c4748cbd14fe1fd23aec83711f223d424f8499013e186c2f385a911e209dc6c885e9064223f422288e90bf6141455787f4888b150c221875c81430494275409791f2027c47a80a1012e126424f861b0bd20d3c1e584449b2b186c2f34d9384860dc26c3c3f914dd35a60fa863e99df09dc1c44b1586b635a2573c11b18a9195e1e083770cae0de24b1c10d18a9027e04f88f88bc7084c58a409f9b0e170c47a8c0110a6186c4fb85e30b5223c44b18ae70c0e17ec14a849b0142027c24e837706f200cc132823107220e541fc8163083e1fd45d881d700b631cc69c88e50cfa1d3c5504ae791e221bc64887570d9e084466949638b5223c4429888919de22841ad896310de0ebc6c249638c36214c573832912c622da6c8c3dd11f92b9e4448ae710a511161bb826104b20de43bc84449b1f0cbc2034d879b0e20da6c6c11506f5362e1278355075e28fc5264d8986a60f741c14d8791ea2adc47c4d85849628fc6484d838a7200526c0c501088d35fe0df81569afb26d44a54d7b934e296a557c1f300b62aba6bcc28d07212bf64af898b17a6194e57e861486270c4c2ef462f8c5e194a6bbc0f31001022e04582e6844308846524d759082092c43c4d7386a6272a6b8c5d100292e5e5cb888e9adf14142234d6d936a25b26b5c05915bd35a61f383828f0f03d43c34d6781e6134260ec0f118392d660708b589acb2f0c4494d638972150c5618a269787188c6af8bc29ac30c742f44a2b82fa28aa6afc539175135762e682f49ab70f741ec887e9ab3197c33b81388d2f092411d863683f31a5c0fc4c83957e320a3aec57904ee164c3ae8d578f2e1852557caaf054d05262788c7f03a622940038148995f092c2bc835304ee0e1c36986d70e9e2b2c3608caf0b091ce62bc827715461ce42c94d1f80ca05c25bdc0e116f503461d980d099b716ac66d4cc38846347a55ec495157932661e18c98995700fc6614129807a04a258fc495163d2fd61e48bf4873712541cd4c6f876e32aa631c42718c5306e4798c1a94e70a5403c465d83d619724f2cd1513c929ae0078a728b9f173c5354c47809231ba597c3c9165d303e3118c0e96ff0d845bf4b7b86be2dea3bcc0070ef1018619f80608cc701043314b8d98022e3260acc15188d2fce0868bf28f5b188c3d64b7d90a62df23c9c8f90f25166e023859a889301242244d5583ea1922656c5790972110c21a8593195a134a6a9c443097215e421a85850e9a1d5413586ff12d213a422b84d3024a012c06d81769aa309b41c04d4f8222097c1bd4d4d8b5e17fa4cec0db133932260978c888ca319444f54d4b94c6055a65ec2771979352602c8d4780a625426a2c14d02f1350e21c82530b0935061d481528697150c1a54d3987820de41ca80db1a71018612e80609a7f344415c82550ec934f629c88129a7713f40a34d39824a05525a8cb5110a9267e68a899e9a6f168c223c049088d2c9e5848b27014534d61e38d338a72183a698c61f078e275a57bc3c515ed34be20b8419066e069a696c0ed151d29ce0088a729a5709ac2724d29839a0fe2693c14509f1349625481f50ad5348e2548568928f15e44a34d218952116a68fc433087224fa68ec39503a20e422f5c1d509f117862f085ea9a370d6c2bc827b058608fc2c986678cce1d6a68cc4e90d3b1c0434e4d178e021d5268ac045008e0e52689c579086a1c743a88a8d0b0a2a9e06d8aa69a230ae401482ba9a1f0f7c2ec8612991b07b42938c8c9a0f045c6834d0d874e054c5de83d91355342e1e989a89a130f640a94c3f90160f3461f4d0784be0dd261fc80b14360ddc1bc8257187d2b1e5de835b158d341630d89169a07189c31588c09a031d24314801697fb2ffc5fe8640991b32342b34cff8a860ffe29389a887170d6c1f3838a85f307d41ff839d044e0be44a848ad878222b41ec88c281df03bc028815c99fb13ec4cd4cfb851a0e5267cc06902f1009e0ba802702f1166e2cd844899ef03e407587f6967f2cfc1c844ed89da168a67ac5ad0b452eee2d685fc971f110c2a18bbb0bde2e3a679c4fb0a5e319a46fc8f911bd33c618a8319046933be04f80a107f533b61d9839e99d7092c1ac80df06d933a626985ef0b01339e29085410acd30962bd8c2499cb0d1c19b8b0901460e5e09f839699c7050c27f84f699c314743074cdf827e) (q (ReplayFast.packedGroup 6 0x1e1e3c38368901b206c5de880c9bfb149c4a18a8f163a039407b823d0c6d373632482e7064e1022124c83911c623243e388a306aa0f644728a4f15c60e7c20182491b9937765278ae3080609246ee4b95886a1d3c4a1824b172918d631a8ae29433286443283ab108d37ce17c8402913b227439e4b958b0a2c7454b857b0afa2e5258ec4350e9e250c58e8a8c943b07842b34229943a20a203bc0771be60a2c11483951bf704ec0b18df7989e0dea6f9c0771be624644618df7104607b449388431bf6241c27f811506f224444d5c3a7115a0f2c42f8cd3065226ac5de4dfb898e143c0a1839507260a3c1468df906f60fe4014c093038e05c401480689bf3040408887649bef28d403b4df3970a230451a8917124a142c48285051be62bfe0a983d915fe04944878df58a86289c4c28a4695ff0de41e5837b072a0e4c147828d07f209940e38afe9be71414080811102c60e541c9828d07a61cb43998def8a4e150c2258a2680ef01dc1148def09fe111c6f889228bcf1d044c585e69be30a2c2d585a29bdf0a2c53082290a1d33d62728b8793061e5c2f34229851635bc67a407780ee2e1c1144ca9876e03e41258435195123c62a188f092ab25543094b87970e2e144924b87970e37a24aac707184225546174de9970a245a4dac9b5149d2e1e5c38de91bd932c621a8cb0889712e43ca879b12861c042254ded970a23026f4cde91bd72e144204de98a160dfc0a78153170a379e6f1890e9bcb092c5274de387520d542a18bbd0f3a1e6c4a486cf0dca1c0461088e507ae07d447987d7120a197c5238677194a2b8a6f0c1671bb5377e07f810b0e6508a603b89191186249c4218911045236cc4888cd3177a1e744a48dae8453246449380771222230c1148db39046334c619c3d9184726444be8bbc91e312e46e742298452058c478422990f6230c493891900ee2444114853719a60d541d483d9177a1e744a486e511ca0e7c0eb8c22845321ec4618843124e246403b89110fb6237447b89070972334c1aa83a9177a1e743ca89490d9e1b9434a8c2111ca2b8c1b483d7045207d40738c3280ef050c28284ff10f6246446189271086241c6ef807701b623c46d9882291e303fc08588f09bbf01fc1e7885f19a635561218d549bbb039c17c4d55949e26d45f740778a0a21ec4618843124e24643ed88dd11ee050c03b80c701b205f466989fb86aa0ea41ec839f0dc21b7436f86c90dd21e541b48c21080a0f5434b8d5480ef1414421814300ee23c667d876480ef141443d88c3124e246427f890700ee01fe411807d83da03e447840778a0a21ec03f885f028601f403b407f8a0a230c48c84ff120e0ed4194824313f614140a18da500fe376c0d7407f80fe1e4a4fdc82303da03e44fd4ddb840a1c1203bcda5035e01dc3824dd9927a375e5278cd29a4f051406c8a491a4d313e12b825f0ec9304e6098c4e9bab0dec12f88a49b8f27541bc8dc706ed366e0088d9a9ba7115c522805c9ba3093c42c482d828613fc671882d0859373e07c8c8c9b9b032c17c4dcb8a6a2d823fac03f0fe93726145838e99cb0a2c6724dc780661d926e2c55509f1370e10781ff014537066d28822945f05d40bd814100ca028a19fc33912710186030833f145e1d926dfc28d0b45087604a821c80bf017c0bd4dbd949e054a6ddc063004e05dc4f38033056d36e60a184f71b6f17f46dac5ad089136ce6698db183da235a6d7c3cf19a62fbc42f4dad965a1d926d4c4470b4d285e6d483b7142d22be46283a9115d22761d4889c9b5722e41d488a29b5322641d8880e9b4f0f1c4eb4da58a721e4a6d1c5351b3d06b60d481ad038a02d410f4da18016004c00a87329b3f004c00580150ee53676009801500161cc26cdc28d133d13c622484f09b330114023838e9b2b32645e54d91954224526c1c9010a6620626b8c4db085e116a148c231052105260a484f69a63093c1258826812f025c6c14b05812e2c12697c0971ae1339604b8ce499b7025c6974cd9812e34c2593c097164d275e04b89d69933025c64c4bf5812e336a0d3c097034d2f2e04b8bca94a7025c5294339812e0ce2585c09717e9054604b815092b3025c4ac400b812e002a009c0970025154604b85508687025c1a14015812e0052584c0971611279e04b89e69427025c58549e5812e284a18dc09706351c1604b89e48def025c3824201812e0802051c0970145109637b8424974b0ec46694aeb875e0dba56bc5350f25030e30f88be817b02f406182ba955f1a0c0ac495192ee2de247ec5310f2523e60668185138a04e23a9c7530b0923d63dc890491e3235c6694569920e14dc411446f8ace11bc2b448ed8a6e14d452848e587b22392179c43505e523a648f85af123923961d48404916f141427848a18c3a2a6a17cc1e105f11bde31e86f69113097c2f1486f825e1eda429c44309c920de11289508cf319e45b447878f0e0dc23faccd905051d760eb8a728d8f07cc4b98cd28bcf2ef466945e382220dd224fc67d093b250c548449b8782107a24cc35519a511961ec8cd2813f0ea4669409791f223d404b88b70c521194476809f0fea14342f1409f91ea23e424f8499013e025c45b86290bce16a4478846511da2a7c47484430b5e20dc2f4834510a6091c2bc805b0d8e2e94472446591ea23e424f8499013e) (ReplayFast.packedGroup 6 0x3e4293847309ae134421885f306de1e444b344738e321c8c38e898b0d261d140cf856b08e6259a0c4c395051200345c380a303120362116c02902fa27842858505045a1cf40318cf48e7b1cf4399873511e21cb267ac22d02e20e4c10ec1c7043a0fe244ec3ad075220222f5c54307fd16fe4fb8820866721cc1db881a845b00a40be89e10a16141403b815307b20ccc44e88770fa623544778903121a1cc41aa84b91bea150c5de80190bd61e743ca85250a3e1b9434a839f073a16fc11680cd127d22760be802902a6278428585050d0e018c3998735177a110c3cd87011c090cce44e8a19000a018c1f0833304ba0a2415b4c8d86720af20bec17d123107e62028403015a0c940fc43998c661a8413f424993160e620bec249005237ec0be4c5d938a0dea62cc25704be1cd24e2c25704be1cca0bec249005201dc0be45e7946a208c2f3898e82fb247c22489c51222143c2a18443098e04541bc837b04b6313c42f80d902fa28d46d788ad19a6289c3ce879b0dca1c0462e8cec938b27846fc8d271bed1a1e6ed81708b2f09b44a342498492230a1ccc26b0eb213942f786150732164a1f0c06302162e1c0b881fb0145092612483e110f50676221854309d6260c3cb819c87c3241c27f8de300ee247c22187db11ba23dc1bf814f138a36bc66982e7876e07b42a1844307b22ef41aa89a90f3a1e6c3cc85290a42252437287010e8e1b04203839f09d61394691817f019a17bc09a86730cee1bd432f85d705f6165a0cec1ed0a86110c275826b0e82339c691846f0c2a0f84646418783da150c22181870f3a1e6c4a487010e8e101463b84eb09ca348c173418783da150c2218cf509d614fc2728a2709820f841ef8c59026a175c33986770d0e1bd432f81870a5201bc237819d0d261d2a67ac1ed0a861cbc13589490e82101463b8ce71a4611bc646c3df1342175c62c49c58a860dfc0a7818d19a60f645de835507521e743cd86e50e020e7c275853f019a06ec0c289c502692e1e032820502e12bee2a189d9970e291a124c4c700ee00a4124850f028611241c983d3104627641ff49678c26343c2eb839a8493131c2878143049203fc0858395050a1d92124c4c70a1e112412445eb91521cc403183d902e2075c4d44249828634541c983951bc20c640b880650bd6028a014c0291c26249c014c077005220bc45e88bf1186141428588bb1b2e22e2014c029107a09246468afb079621641948cd3146a207403b89150a0a242c285890119ea148c29589671c4e0dea4b3c915088608dc4b3879b0e022c040928ba092cf0eb41ec87cf11a223ac68786150c2615342eb89a103d215e421a840712ce161267acc8d049200a4282890b0a16240425c8077122a33d4713c0db02c60e54711c26d195933d61bd8237126f15e421a89370b092bee1bb8379020204440b18afb0ee5323648c802980ee33d41248077005214142858c8d1bc6389c51a83cb103221540f683291a191ca622181ed0a4e1ca47024c8d946a334c1ec8c8d0a862ef43cd87011c0a38641ffc1ed07fd323666983d9146a141471187cb119a243440d81ed0a4e26a464683cb10ae0ca420386e90de2262c3a38d0f0c2615ac2eb8abc991b14141bc8377020204440b18afb0e6500a61248029146a32344838daf022a07b44d583789c4f0de41bb8101022204540b18afb0e6938961d383790202044408a87351032280c1dc8854991b244427f89068053092403b8a35104607b429380290a8612e44d5837901b63232014ca35104607b448f87db11ba23dc4888e2302860e541c98cd306320f4c1fc82930052088c50180db10be0ca420386e90dd61bc44c5868f0e8e343c69289529c470e9c1bc837702c62e82124c0770492219c46188b511621eec462882f117a22fc282850b117622e42a184b9088613945ca8726849301dc12488751232142c4808505121612e441e891519a60d5412585791927324c5274e21879e186c2e6860f1c3f14e46cf424980ee092443d887d10ee20a42828e1b8a1621cc43885430972110c2728871187310d461c42498492249c709c50b15c1092603b824919eb210c41f85050a1620ec41c8ce18a8612e42218cf4849301dc1248ce11b5e07b4709850512fa378a709c1ed120e13fc488897d99a62ef44be88e49b5f208c285881899c301fc2828ce100fa206a670c4c70a8612e46e7881f0886381470987268493027c70d8ce11bc6334c1ec8355177a1e744a486cf0dca23941cf81d702fa36bc28582489b5f063428785691b5e043c0d44de39222142c47f4ce19c3601dc263837f029e143c0a98e1f1aaa131c486885b0a862ef46f183cf0b9a112c30d8ce09c3f355470f8e1d90ae0f3c70e4e1f86aa2ef425c87950af21a5270ec857121e186c2e6860f0a72368270dc07719a60f6428284ff120e11243ed88dd11ee050c70d89d90c29386e5ca8794994718cc2a3864085cf130465182e69c33110c40f4e1783da26442028e15942e2192709c80910221e8c40a8b95103138461da83290805383e1458395028634741c883f91c1b0c746d44e0b84c21dca014c02906f51ade35b82c89a4707ac6914e09865e0b9a3c3c1d903d2192234bc6970f0d381e1ec88a68acf159c237851f0de931de1f08c769c0b150c5b74e039316289c4664e0186b204d26ffc3d910c9))) (q (q (ReplayFast.packedGroup 6 0xa403e8b8705ce11cc092815307b2180461a447393c2165c102c70502e9042e0148a0d005201f41738b5b170e20b409f8125161e31dc051820502f6042c2398c931b0e1cc2649c5430b2e3314537898307a6355a63bc28902a60f642f58c35921e150c5de8df50f36240c3808cc48bd716bc61a4473827e377c53784730bd520b60bb89e10b2d0b9e17389188173050c05c89e1020620b2173c8c3005201f41738b5b18ee0a2c1c8828b072a04fc649833f1245324e0328c859c1a028a63bc28b028629e453b8dc913c236ec2164b87817203fc5c34c3586720aea5f4c04302ed2f66089876485cf00a41bf814f089229e443d8bd905ce24425ecc029089229e45ec802914192f6648f8aff12210b9e47b88dd0fb6247c66982e710452e1e0a180b914f22784085842c96b7026404d83f91b312c3e09d80ff02ed2bfe670890685930d54649407d859201f40148a499a0a17ea516c393072204944d5c26d0b350b2603e8029059217ec30589ab1681182e08a860b09b926ae03e80290592054c1ec85fb0c3628d4516807f121e150c51387950f36250c3a389ab146a206425c8aff086a30d2516c3d9089229e44878543144e1e6c3808747049226ae4c78b6a8493206470c8e04814309ac050824885930b2403e80291685166e4a3844319090b2603e859b12ca186c43c802900fa166c16489650c36054c1ec890f144e1e743678d75149d166e03e80290b361d9e5ec85fa8b3700a403e85fd0bf6186c1bf814f0b36054c6f388788b3700a40a18a790b360e5231ac63502a501f648c807d118501fe0a180b909ee33ec0808111085901f603f8029123e210c03e81a91222179c08a89aa8bcf06a448885430bce241a0d4c143017233ec6fc407d805221ec03e81a9104607b466983d911ca1ba44c58bbd0c2a244429e8b0e8d2f252436786968353131c014818d021e2fa203ec907108621ec03f891f0fb6237447b807d104606a406d810b01fe1d946bc83d3013e334c1aa88d715c61d9c0f081f50d8a1b243ce86dd0dda184c1ce8c21145901f6483807d10f506a6483884310f61f6c46e88f70052334c1ec86351aaa1d9c488885f0f3a050c0d449298baa185a0fdc865177a21ca0d4c3cf09ea14f452485550c2a07ec1ec8b5b035101fe03f89188d2f0edc494869706b2335a494cc210f0e1014704840a80ff01fc461446f88de24a44d0407f805201fc4218cd307b22e1c08788230592308c4884b878b1600a45c3891118ee26ae1bc8a35135607b44114c778052162c2638c7699430eb470a42c9828632841c9421d97de215a03fccf501b6241c669807f1222150c5de879d0f361b3c3a3898f10460434571887a80ff33d466983d9120e210c014814300fe37e451a83950726280c411826d043a217c47081ed02f20ca402584070dda2afc12382a280ff0f6442187db11ba23dc06d887b013e2b8c3b383551aaa235c03f86c50f3a07840fa810b01fe1b743098d0f011e1d941ce85d70d76088c16443338eb20cca67ac02919ea210c43d8a3501720de4411891103da26aa67ac02911ee23743ed8843120e334c31a89110173050c0bb817501721c1263bccd307b22fa40c68e170dd2262c5de8b8712212fa6483856909b92e1e0a1844909ed1d9e1d4835512921b3c3728ddd080918d61d48bbd0f3a252436788e5184231dc31a8a4e8c6318c43b385c895f715045f449b58d321b82343ccd300ef26d44724029805201dc34388f1956e2492343c077124d05f626080c909d101de0be8077005217d62df89f7122d16fe2d7891683131b042fa407782fa00a403b81890d0e16fc39ec8c11682255a2dfc5430a161cf41bd85bf04ae097c4818731146a04ec40f839303da149c685473d8a160404086811102c60e4c4f083d30e6a0ffc39645bf8a1628d42df8ab702a62ef43cb88210a4e344a343c5050d0e0404088816313c21cca343c50506f6271409d8393072a0ab40b88687043906260be850b0a0a00a403b818902c6278439e8867117e22ec45c85430b2e110c116880e8e7b142c282873d10ee240c48684b90a86373c40f810b01fe1cc239ec50b0a0a1cf42cb872913b223c44fb89048b2f042c07f8ab7002d06260be850b0a0a00a403b8189024a011409f81690b2e22fc45d88c11172150c22185af0672291c15d872b04da1b041c048f193ee23c24ecc5af120a23c62a184b91b9e20822cbc189024a05f4285850500ee165c4818afb1219165e0c48169027e0114092817d0a1600a439e854311e2110c48284eb0b5e0ce439582bb0d82165a478c543024a276239ec5050e4b11cc4fb890e8bd701141c682bb0672243a239c5af121d06260be850b0a0a01dc0c488bf117622e42218e050e561b04199cd51072908b607c8724831305f42858505005201dc116839307a606241998903121a17ac40f433383120e4c1e98395001a142c28287290e7a11cc0b881d7066511ce1e9837f029e0acc23988e30f8e232440c82e702a51cf6282850b03121ca41c983d3072a003440d81ed0e7a05c4199c70513ce0294199473d87260e54144800d00ca028c0e680d88e5321cc43888090a861ca2199c50b06660af42d7873d120a150c1ff88208e7b141448743338a16141411b82af066611cc2dfc90516d6255a239c54307fe16fa199cde30f96233440d833307fe) (ReplayFast.packedGroup 6 0x1f2a2dbc01f0202202c0808a3510c6054c6aa8849079e224c30d85cd1abe183a00fc01f1185165e13b8a40895309dc58a401f803e210a198c0b10537023c3618330803f1fc400f41f79bfa10d436986fb0b7e115a085c543131d03f61db80f91afa101200fc8231086241c08581f70ac224441ee854305361e7436d879b0e0224ac098892d0f2a262c08687db11ba23dc1e68365029e0df411b874f128610d407e8a970b0a1624292851f0b6e24c437a870d184a09cc320895500a6007c19784a90cb10a6e1ee8a268217210c0808561120e07dc1e6810d00360a6c29e810b0b1604f446e83dd06fa165c42f82e70bcd165e50282610ec9042e1ee810b123d0a6e483814f07ba27f421a83dd0fb623741b28ad90f3a1e543cd894901fa1bfc6698b151472330414d424d849a165a4fec6d51aad27663298a388997098439841f79086158448383dd099502ae055856a8037006c28589190036142c0fb88c2905b09dc4a341f78202006c28584ff03ee131c6d7889512220f743a2cc870e89006e0fb8101003622f440e882d111e2404282890b0972276443a883d13fa18d25adc193099d27f6282890b04ee27f44b78cac93fb0f741e588a710b21e944b0c9611629276641e8ca9120120b600d8918902f0cbc0f48408803707dc080801b110222e440788c30a0a22ec3948dee803707dc080801b105620e440283dd0a4e07b44218505105a20ea00dc1f70202205c28289d91ab627f400d88ff190e2bfa00dc1ed029e2bfc37486ed0de2257c7018abf0e8e0e244c7854317be243c5c2801b12192c3e07c894a95ff26440a949fd83da222c67f888c93b31414405881b07ba150c62f881f13572e14410495583c235a2416c5431351205e0fb88230fe315840f689070a4e1f6c46e88f707ba1d1437486eb0de2250c3a7874719ce263c2b58d250a8e128c6fe8c510c921c242da85b9064e09cc18547459322334a1c4c03d007e0e222b0c101112907de2b081f70a1624622b0c1f70a16230c0fb850b159e210c08081f70a1613fc44a891110f60f74513879d1332334a018c031087d07de08081f7117a15843a28a3510e91d16447883d0fe218d66f489148ac307dc48c451788f6145c61241f78ac2141408081f7105e20ac41c83dd1bd61d120fbc561020218d42828881029e07dc51a886683ef22ec45c87bb116222d40c68ded117e07dc41646358c6a141451a83dd102e150c4aa8a2702a61e744ccc3a91965255662f8b889267302c52e481787ba21cc1a986711c3918d6282888d146a18d444545619086040440b88810e52158240bc1011ab6158651a88c30996241a14dc45708a20a6c2b08408899721ec08088950fb6237447b8a3d086a2e5436989eb04de375c36686cb12d225344e185850996039c07d857b170119c61da88171c2103f621a8943163a2a34267823d049a12f431c867101f9226629c8b668fe30f74589895f0dd2245c7088e2110b1165623d85888acf1fc458a435d846e161200dc75912be0f7413b8a5f144233bc499835d06be07042ec81370ce619dc00d863283ef0fb41f7854304ee110c702872b04d61a7c36087411ad616540fb8bff0bae159a416c443162631247024745907620fc2218d628c6b218c3d98883110e18d2394c3e711310e161c18385026232aa2f3c329048e100c37486eb13161d3c58e8bb90a4a147c4aa45bf80a60a6c63083828b2f10f42c2442b90be0b9e1d58cd282172fb447b88dd0fb6241c44a84350af216143a6875712be1d644c586b514be24cc52c835d06be18542ec805300b2328a00dc65f065e006a01bc8a5006e137a080c0290c9d01fe014807f121102e6127837080ff00a4390407d8ab61142014c02900fa02e4064807f177617f422485fb0b5e29e44608a351a0a16bc487882111d22dac2a18527131e344c3a240c9840a042c0bb407f918602e403e80290192010c0328205020201fc14589e51a3a3212102c063022a2292080c07d0192019405c802905ce040409d820485cf00a403e80c9089229e405c891905ce2bfc48f42e780c61ccc4f0816118b9032605c807d0052042c0bb80c91232042c2f38177822a05dc1bd8d4f008a095c21584de81932464014807d089229e45ad80b90192248a085c101027605da064c91f1222150c06482e701b604042cb8125027e166c19c810a8b2f0e544f0826d195a1cd2173ccdd02ee0ce4092813b0b36042e13682b7046e354c62c40c98222097c66e8177067204944d582b6817301f4014837f05ce2eec05c88bf11621eec43382211172042c025844914f2032445d4221933216bc460410b977636e445d88b9117e23046a98237049e042c42640c98886053c25c84351aa6115c12082530df21bec13589431602139426981c10192088205cc02900fa0b9c5dd80b9033911ce2df8998833b16fc2fe410b8b5e27f205cc2e700fa00a405c8877033a042c032844914f211cc394419d933216bc43c410b817201f41738b5b005236e4438887310ee21e43948d530b5e20b411b813f191902e603e82e7005202e4031859713320acc1ca8161114902e6085807d05ce00a42cb8999017216bc4ec890f024a23a441087d711b223cc0ce49d982ee27840818113002d165e03e82e70052042c6dc86010bfa2764487410b80fa00a4085806508e6018c08788a488e7)) (q (ReplayFast.packedGroup 6 0xf74001801b0202053c27185fd07ea054c1d482b38a321b143748ae311ca100c06d81d7064205ec0ba80430566049451787810da61b5436f8797073a184c15f831e85f30f742828d6f05f221cc513879b0e02381422188770b5a0c6a17cc50503eb0f740a7835301f716fc0a980898112150c25c86c3177a179c56381310f3a10a44a486cf0dca2b8c07d833081130ea41ee83530b7e239c46685190d8a1ba45718a4f11ca0f6c20180fb01ce07d417c86e10dbe1b543ca8bd301123622001c9070006230a253c2250501000e225800307ba006c0a784c9074e0f341e588f711ba1f6c4118cd310be07b41ad8c2313221ba4377895f0dba262c4ae8a3919da0e741ea818105820b0c16281370ce619dc37a86330cbe01cc253804d065a1982001c00310f509e613c86128007112c1ee835311ee23743ed8003122212e436181310e6a1e4436286e90e3224d4292851f0f06334a3c8c54308960f74510451987520d4c1ee895f0dba262c5e9839f07aa1854066851916e91e0e61289b506611cd607d843d14221cd23b3c54714390cc61d488e51be6293a13cc4090ad60bfc1984089811204dc13c8b38816307d420480b10ad51cd607d8b3a8bc727544df873518b2178a264c9d5071337e41bc408d81ce30b2044c6390c6619dc09b808d01122ff20f0ca4f0f222ef2001c44b0036053c27188dd0fb61d9c12082530f06000c6c486d312be027c49e86e912960f6c0738b3680071f6c46e83dd052a053c04f800312961b1436686c9131625a43768a8d07121012001c3dd06a6039c00186390d4e19dc09b808d0a8e0f6c0f0828113521bb42bc84c90d311e0e129824107ba1f6c46e88f70f02257c36a86e90f2e027c3c583db0806101407381f50c6e2fac324476789c6112c1ee87990ece1e0c6c44767886a1f6c47b814f013e333c36686c912d21bb41ed8403080a0bec0fa87668f330f743c087839bb21b4a30bc497092a185a3b3c65f0cee04dc2db80e709a51d7e1278cce8897006c0808881111615842258863187e356c3af850507fe150c446444b8ac2006c080844b0ebf180444942878b5a0a1c2d147299b6a13da225c88b1102221c44187b30a0a22342a184b902a60d545de87950896250c34a85250a3e2a4407d80e71849194e12b825f0ebd15760f683b908090e262ae8614803f1d3c2c2401b8712007c00d8a488ca320746088a1b1c160dd21c4c01f123107de3cd879900571c043608650803f007c0fb802b00360e24305886687130e2401581011102007c00d8729141a22ec4178881142e289c3ce86cf12d919462218c26871300ac08088810e5200ac41781010036007c0fb878310ce28344408a1707121b144b6438992be262c329878083ef230c015c101005620ac1ee801f0ece006c0fb883b02a6308c5068804843b321c4c941f787ba28343c1880503ee20a2015c02b0ece007c00d81010ca2054c6ad8817141a08741c48c23101204541e58a0506ea2624130872c871321cc08a83cb140a0dd44c482610e65087610e8389177a308c3ce880712922fba1c4c90d109e243a10ec35b04ee297c1c4895f0a861ba410e4817911a218c6118a35101519460158767003e006c40b8a0d02a60ea41ee8cb30f3a2ef440681ed0ca2243c13b884f1219205e015801f003604046ad8816913312142e948179132205c4c94899941a202a40bc6e913162e5a015c767003e006c0158783822a17ec4c68cca8057007c00d8a0d0ece0404015886307ba1a5c374895f131627640a946979c2e2022015c1010036007c3b38697141a1e0c015881f109e2082015c3dd03da0edc20286e90dd6257c49e8bd31296049406d84f509be155404981c902e600ac034478387ba2c4c369895f127a1ba40a98e170f06293a34bcd5b0d2e224442788928d2f220c506880b0f66221c34b879d0b16185429e844918e51d9e00f801b0ece21ec08a8ad709b91fc623886308f97027c4888a270f3a252420281ed141d1d9e4218101112a0f741b2876703da0edc20286eb127a28f46674767803e006c50746f3904607de04f81ed080a2bf4374401f803e07dc00d8b428d87302c3c041f7803e006c0fb87668b6f12e425e813684770f3c4ff41f7803e006c11d87cb03ee16dc48241f78de6150c2a3849507ba07b429380fd0b6e1fc436188d90fae07dc3758943163a2a9c54641f783da102440b83270c92190433181f68997280c26589b28fe30f7413b815312c22642379c3dd0de62bfa3e5c01f003604042fd861b112516de30d85fa89e30444533423b8476007c00d85fb0c3620821c4c9fd162908ee2db83dd003e006c11d815307121e7430a8bbd11fe241442784f112050e261ad83dd0db6297c481884f120908ee00f85b7003608ec0a9835b07ba0e244af86e917de196451286b98cb21a6e43c84278c3622645b9438994be28d4361423b8f96150c2a38541092a16dc1ee801f029e0d4c0a989990f3a184c11d8389147229a452f86b90d36109c25e8b7513f51ae62dd85db0eee2554338c24b00ed08ee1d483dd06a619c4369895f127a1b7c3748ae3199e0e7c1ce8c2101ce08ec2de86b889e314f42c584f08f97007c2db83dd0036054c1ad86150f3a252436d8bef14be266432c8a250d8721dc42788788cb30f341e788468bcf124c24b88e71c0a261430b45bf9266) (ReplayFast.packedGroup 6 0x125409c81850c6e2a641b0867b0cfa1b744c58943074a2f8c4b3446d86b6151c24a8b450da61b5436f874f0f2e0e944b3846d08e2162228cc6f10e8e25bc173444f9016224c6af842b8c36183a205cc5b02b90b9e2b586eb0dda250c32d8a3702b909e663088ce8113119404488230a4e112c07681f304f21bac37686f11286196c3a384d702ba113c2b542798112208c2258bd519a502260448922835b286c6e3884281af369426140898816112c010827910be02243ce894903590226010840b011209e4225800310be07cc28a8615144e14f448884f501ae1bb40d6c2e712d5035e092851d0cb6055c06d81ad01ae371a044c44b08160084044879d129225ac215827984b6173c3c940898896102c01080890e961d0c4a4894312d6146421540898c2e112c0f987db08160a540c6802115f61d9c2b584a311ba09e437486eb0dda1b744a1851910be334c1d58b59086a133c04485f31899146612d8941151909e60f9861712d60b9c13c440b8816210a13cc76704f1102e225840b0dd21bb44c5865b03e6000c02d851502b6049430a853d0a8613d4488440b889607cc010840906420ca442f85cd161628a2010c0fd004220a428c8075956e21e2010c44b01fa21d428c8561074e07cc43687af0ace20242938c4b01da19f432d868f12861bb40cf84d7081610146108c19004211e419480748acf19640a9832907b21a143d24561889603f443a8561178e20222b0c51901fa1a6a28cc0fd10f511d60698b9d14ed11ce53b811e8897000c07e87e70ffe0c7c3fd83ff0fc234242938b1d0dd62bfa1ffc3cd07eb186c5b0853907b7172c3074147828e1fe21ebc3290fc90cc61e68379079a27545f9431f8006200218dc3d90fd50be6182859085a70e9c50b8c051a662d5a159c957105d03f607e88c305661cf441742b381fa000c3f687b9117109f625e8974840b1b0434040fd81fa000c10287f7120207cc0a98dab07b20d5447286e90dd61b744c5893d073a184c18185bd11921f1c5718a4f0482094c06f824f0f810816001820501fa341448b87fb12ae08863dc883c840b1b1c102421d8876135a102c21d000608141e787e104421faa102c21d01fa000c3f582210fc21ffc30d85cd040a183a110ccf71b61087607e80030fca1fac6aa81fa840b14e45b041fb8fc607e655b87fe81fb000c40089190d8e241a07dc4750b29000e00180fb10fa03f439089090203142c30540fb8202000c07e80fb0a1607e4300892483f3142c4578897108a24944278921089232bc4b681250d8a13dc3ac882d122507d60738c75011907864de8cce833b016465541339af6297a07ec003124d02b6201840513d602b417d883681f72b84001c0fd0006006c23980fa81fb000c00d80fd033a03ea07ec003117a0404447801b01f6141448580fd10ea229c09e83cd103a0d6c48084b907ba1f3c46888eb086a245c5c28915088615e43bd86951a3203dc36986fb0266291413e418f8dd2257c2b3413d93aa22244df877281fb040400188bd01f6229c44783531202141448584b907ba0ea409e881d01f203f4577836b031e2cc209ec18d027a21647108916831316b446941778af2062209ec3a9111e0d4c1ee87cf11d6053c3af86c50d921b7437683d703f103ee48c800381f6000c00d8221118603ee001801b01f604f4285860110f204546ea413d83ea000c00d81e1027a040410e83dd03f6208c3a28910827b0acc15f813d040a05da15fc1c90aa90ace08a820502f5087608a8c3f1ab607b410e888d0a8627044d4421d822a137428e8c3f03da356c4d4853d027a194c6c641e18006131c08084ff112a378c10e81ed03c208740c68003098e3894124c18d1941087600184c71b5e000c0fa81fb821e28ca0fac0fb10f507861ee8c87080903ee001801b020203ec28586010216224c1ee81e103ea264c374898b144e180448741f58a16180441041e18a162832085cdb718f503ee07d856107ba000c3e583dd141a1bca07dc56107ba000c26384ff1bc61b0c09888dd11ee0d4c2df80fb19a502263a8871d192e133a001c44b011222e400d8003021607ec1d383dd11c623243e3850511fe150c0f08871079a0f2c40c815310aa07b41ad8bbd1a1a1e743cd832d064a1b943a3839d073e0b140bf846e83c30f741a981f5074e0f3c0a98855177a1e744a486e508060e7416981e08217112c04480030036042c0fdc6011209042e45c85e310e20f7428288ff0d8604c408541f5843a2062085c50511fe22e42f1887106a60f7447188c90f8e054c07dcbbd03c21e7412989490d9e1b9419840898112006c39e80028113112c1ee801b0006022407d86011776042c1ff8543121d042e1ee844916520ffa07dc3dd0a0a0ffc2a18724811303ec225801b0006022430081fb03ea20841e6810a83f7006c001844b01f60224300810103f620841e682be83f717f41d3835309c60f740a783f50566054a044c14f0a0a022408583cd103620343cd870113560922085c87303f61e6c3808e0508862e22044c15307ba0d4c2df808881f7112c1ee8003003603ec4ea89bf111210b4512872d07fe14f42a188b70e6503ee22583dd0006006c07d81ed01fa0afc293850510e612e40858cb10e8503ee225801b00060be430080fb10f10afe300887881f7000c22583dd029e0d4c07d844b06a6))))) (q (q (q (ReplayFast.packedGroup 6 0xaac2f0405180e20944028802517910d5e5378dac853b10d42bc86df05390cfe28184471be1058614587dd072a34740b0833e863f155c2b942e791fa2d3216dc58119d217c42f78b5b073d0a763a7839d15420b5c2c2424580ca05ea0d4c579088612e41bf8759131625d40d483811a1e0d5c33b86a504fd086e2a6854909721bd458f8673148a329451886fa835312e41bf826b014225d4580854d1c01039601e80e507fa322c707891e81cb00f4645891f108606a410f885f048e0ca451a8823077210d447b87db11ba244425c82450b0a2ee42c485f10b8e334c07287190e461b744c58949073a184c30a821b06062c7a072c4350b0a2a5c26780f701ca148c61242458eae1d544a48969080e134c0ca84ce8353140c0d44135877207a41968406816710d42bc88f711ba12e422180b306f608dc2c289370e9a14ac291875918521bd2059c0db1bf22a4465682230e3209fc4c58d0e80df110c25c837f04d6262c05084e90c26343c2a4854d026a175c33986770cea1bd432f878700de12942188059148a1bf4059421f8796280c1c4421b83d2363a0d0c4b910a506161458bbb1b022cfc2d241398a622d82055c395063209b41498cad04622aaa04bc62715361fe4221808998722c0203acc4f1085013e027825b04ae097c373404f904e098412c870e807b007401e883d0bea246201ec01d07fa000c3fd84c701fa21d401e804f0796216419483a7079a20745d684010dda196c625404f803a0ff426380fd012e21d201ece07003b0ff426380fd007a21ec1fe84c701fa00f400e8075105100761fe8003098e03f400e803d1bfe1f9c02788090112091c32c4089807a0ff426380fd00061f9c6ff804f0d362022027c3fd031a03b429382e70d2d00f6232804f015604e401e8bed003900f602780ab01120614027803d1086208c4ea8244830b02ac0c28cd2807b02ac0278465007a04e61e583cd10be04e4411403d87fa131c00e8465009e02ac00181f3046e0df406d803d0a3a29cc10d81a1118e08dc4b5897f06420b6c42f8d5d124500f60f9803d178a0572055c04f07fa0c7a027c01d046e0ddc0a9804f07fa000c1d081fa809f054c02781850156025e556801c809f0ff4001870b003900f614e82e712fd00761fe84c70039008601e8d58803b000c2258021003a102c0278d090bea20f40f28097111e087c42c83b9065210040f280ed0dda196c37589430dd2262c4af87cf11a223ac5fc8c65084609e4095812f0e6e2c6a10fc83d01da07940c683cb043e0c8448b861b0b9a183c18bc53b05ff2c942458b21062e08ca10fc8c70811025e41e80ed03ca063404b83b90652231c200409790b20f2c4d98a0306f200cc08f80d307260e5418c8de90525013e205801d004220741e68d09009e275468388b2809f0074010840b0896000c17f8097111e20f4194881d009e075c210404f88121bb455f82a900aa013c374895f11a223ac5a28152812f20741e6837906ee30441188d1d07220fe404a821f012e01e2211cd4b08110bfe40e8859079a0bfa210ce1f00f1102e00e891885ff280c328401d8042112c00e82ff02a60e860c280aa853f097c12b8016830b149c07683d905ce2a92055c3cd0f46204440a8be102a60f641d381f3080a1ba4378895f0dba262c3a383d50c262bec14f880b06b628e458a8127073a0e7c183822b058a0614344868b0d1a18dc32f8b6901e202aa14fc15307b20e9c20286ed157e196c1e6829f156e208214fcbe1079a2014194805b053d0bfe010801d0112112a06cc37b04be095c6278dad028a29dc06c83191a5102261e688230796217c456813880770f6c00a401d8112112c010801d1a1200ec09cc0ed0a4e0b9c2ae403b83e6054c1d584050dd21bac37686f10dba262c4a1865b0e8e185c1ea8a2715f600ec1bf837906ee036c0ab812511f20e541cf83a1046217cc1b182c505fe134433c8138807707cc1d584050de21d1c57d86ed0cb600ec374898b0c260f5430b86dd12be0e941ad8a39162a0e7c183896f024e06140ae868b00ae197a1d2c8931782113a173c6f10e8e07cc173401d8112342400e4327956e2172058c10501610076001844b0042022400e85270a3a0c9c1d2800300f2086c08b800304360ddc5c6860f0856186c597432786f2008217fc811020a045c21040b1822e005a00ec1f3003a25bc0558a4b081602c2055c6ed0de2196c3a380ab02b90a6e40288271082186c2e68d3d0c1d00760a981f30a322f5400e87ab0f460de45018a1b022e11a200ec15303e614645ea84091352150c2a3849512de0c9c3a0874b0e86257c4c586471286184c0ae815709ae0bfc00e84230c9219d421b829b168a2e34227443786fe2d6409c432782a607cc28c8bd5064e0e961bc89d506ee27e40198c40864f07cc2b5896f02a6146420489a90a8e12541d2832710560a6c17f82fb0c26261c58a432783e614645ea84091352151c2a08495064e18fc32f876b0d162e34227835b16be049c0c2843703e626a4236845d08be17246384437809e057433d895f0dba262c5ed43a583e614645ea840912d626a42a18547092a0dfc51d83271b9a197c33a868b171a158409c8a990cfa250c26b8423086e0e922b0c37906ee00cc06384bd023e10ac12c8b2f170a24dc618442b84ca217404b842a874b19d42a185470a82) (q (ReplayFast.packedGroup 6 0x7043748135080a100c0ec83250c7e023c39f87770d4e07a43ce86db0dca08aa0f4c6130c2a176c23085bd0b76153c1ce84b9136907061ad895f0dba262c58a839d0c260c1c2de822b0bb606e6354877681cb0d6c5f786e90dd6257c36e898b0d1e28e458a8b53073a0e7c3098615038209bc2de81810306176c383876f0eee14ac03986370c7e03dc0f4819e8167007c01e892305ce334c1ad83cb10be0f3441183a711ee1f6c2bc829d086a1bac3698795080a100c51c8d0f03721e1c33a85b712ea1d3455082dd0b0901be00f880110f600f423283fd19a60394140830d049201bc0a18a7b072a0c641fc8449080d01be00f891f06fe24440378295016618544c281a08167007c21a8443097223dc46e87db1002153405986e90dd61b74135898b12861d3c16d8b011a1e133c23d85c5043502ce00f88f70fb6100c2028135064a1e1c32086a3016501be00f88430f4a1bac3748329122223dc46e87db00de0d8c14e40e58b160392227c1bb019a00820d6c823079a06b2115c35b04562c521c4c8431002132443d4281904628d443d4249831a0e9c1d688e105020922074c2af07110146074805088531254214424987fa0922225cbdf08dd0e26145838880a310e402844298852145a21bc12d174510c624887f0821713f4085442b88523092173c62105cd035e1e780d683eb0d640fa43e1800a0f82210c3bf1ac9102e1078d1e880f140c58b43b98a5e368a1d2c3c113a90e8631585f686bb36046234031890e00c21a7c5ef09a90c3642f821f10f50a0650189b3137e326a0c4c1e501da055a056c94b12ee2a4200fc03d003e02b430e8956830b015c57240ad869e0d7401e8d41003e06140c480ad0a02314c6da85ad07422242056c0f3086a290c33e8bab0da61bac44983dd06a61edc4a5886f03ea04ac36686cb11ce23344b4894d1386094c0564189807a007c0c2861d05022a6c01e861d003e111c53f83dd03121ff2140c7e9050222420c2c61d14fe061454d87fd121a03cc54887230d9e0c321aec58b007a0d3c6a084350892102c521872706ba224c65c890f0a020e8621a8a430da62ccc5e9435d869e00f420580f30c3a2a6c199890e869f007c1a78ab7007a187400f8c8f12390d3e00f834f156e00f430e8a9b06ba243c449812f19721cbc36d8a3902a50d764878879097210d42bc8333063e036c3a6835d06f50d3e01e801f0c3a255c203433389722a4438c831f888609ac57c8332850314345dd407986a62de200fc01f007a0d3c03c8829061a1b24376814f098e054c4b98bd503ae0a04402430d9372054a03cc01f007a18740a98079074e0eac18f882680f300f400f834f061a18740a983d9029e131c21a83a1100a14cc1e680790c1e075c2e18405186e1bb21d0c0ed154a25145e8434f803e10843f1431f870a204a14bc60f16ce174450c40978af20a0a00fc0970f72007a140c53300f1007e04b801f0501063e5c2837906ee00cc621401f807a007c0a9818f113a0e9c213418f807a18740a983d910da1ebc43481210d72211c404818f070a2d9a090c3d9086a016c01e85590652091c3e286ab0d5a1acc55f89430e9e1bfc3768a970b12116c2008121196e171c0f787130955063e21a805b07fa06340768c4b07a219ec33e868105a21b744a1874f0d3e134c33782db08b617cc3f885b90739007e30e8153003e0eb41d583a7077214cc055cb8d0c1d007e0a983d9003e0d6c1ec805b0c3a10d414b818f015614cc18f40ab8c3a02ac1d088068157016c055418f80b60f345f080ab865202ac3e2881f0d56213c4af85011396206a00fc05b029e187421a818f069e0e941bc8377170a2a6c5d9823704da08c41528c310d5a15e400f434f886a18740768c4b069e19f42e689431552183a0c7c61d0ab20f341e5834f101620443d188071536063c40d434f886a18740768c4b0cfa250c3a78a9113862a6c5cd4281812e00f41408879007a18741a783a702a60eb41d5882110ba14cc1c2878e87730e9c47083a194a20e162988a70869f10d402d803d0c3a054c14b88210a660f3418fc60f0b862e34194824715261f1214bc3dd03ca03b4625867b0cfa196c4af89430e9e1bb458a8a97052e100218dcc4b14c62f52140c8791126016c0a7861d0ab22a6c6848281074e0de41bb80db176608dc13682a5121e127435642818fae2364487818f10ba2cbc41080ed093e312a0c7c43500b60ca412387c505022efc35686ed0e061c8c3ab8c1d0802116c4e485850b1207bc23884ab01c215f438a4097807a187453f809682732c4c3c4896c812f102c04b87f30fde1e7c01e8d41164610d46de86c50d9a1b2c4b4894d19aa16142f885ef0af21ff442785a90a0207d426787350ff2145c4654097884200f430e840b0fce1fac1ff87e107421f941dc832906361fcc3f783fd086a025c3f4824701561ff442785a91b0214043fc835b031e10040eb81e903b204e42e185890e9a1d5c4af86bf070a01c4172413982722d842ce84ad0bba0c7c2f68093069d0e861e585cd0272183a055c5790652091c3a98a5a812f1f9c5b283a10ffa2a6c04b87f9024a02aa211c533079e183a210cc8b0079102e01e861d080f29fc3ff43c985021bb21d0c62714fe0e4c3fe8125012d0a0632d8abf176d08ae1ce822b0501013e41383c91436013c1bb43898512) (ReplayFast.packedGroup 6 0x10120f4c14f10e2040c1258d830eba01da080c0290202063e43c89171aea07cc03b4101805206a429785070c3a21e46ba80770202293a014c18f03d207ec30d8029107620f40f98543177a26a43ce851d1292280441383ab080900a6567805b175a07d40f68029075a30cc653812f111d07b630d881b075a07b450085351b4107d65d681f50652082442c88071866215a104c61b0bf60f2c500820189b20de20fdc1e9031e07de5678917121e30cc41041f5879210220f6c1b910ad07a65d7818e83c3206c4058cbd103d06ee29785070dda196c64e815c831f053c0c785110352213c00f883911fe2404481805b0a862ef461d8cbb03ee2f3c44541b98652320c3e2418f8c3a06a400f883911fe016c0c783cd0a6606d6606860e831f20e40a7881903ca0eb40568ca710aa04bc1e5818f111506a600f8904833b03ac3684187889231f20b9c95712090586414805b0159051e4c48dc6815b091c05641138c9a1c44255410383ca03ac46b40fb80b6196c37e8a87133a115a056c329158100a6405881d00b600a2045c11d0212005a02ec4fd029100a61ee812f1975006e1fe801b00522004001805d0116248c284899b013e044c310852f046e1f7443d8a3d049e210c42f84db0f260d0456680ad05960802064c26d12be27aa056c031087e1214177409f82062f62046c5cd0bd1022e014801b00ba21ec1fe8801000614bc28488f711ba119466983a906aa293c50389230d8a1b2c2bd899b05ce1b744a6810f07a20e7c41182d109b61e4c0c1842f08d618c42c4405d8052006c43d83fd1002000c491862100ba247c04588430b560234127885f033a271a046c0291002006c43d83fd0006248c02e808b1086027c44a83dd123e16ac6eb86c512be27ac13680ad0b3e067404640ad803600a443d880107fa000c491805d0116210c04f889507ba375c362895f13d609b448f85ab0a0634da04fc91f0b561f740b0833f05162fd41ca8063028604ec2238dbf0ec9023631087dd0bba080447e8576811700a400d887b120e092c04f8dd70d962b2c36286dd12be23dc3ed88dd086a061c2f8857b0afa022c44a83dd13d62f4c1398cd3073e0e7406681bb0191022e014801b10f620041fe8003120e248c125809f086a061c2be857b0bde17c46eb86cb129a16242e186c90dda2b2c36689690dfe1b144c5826b0dba188402e87dd11ee1f6c46e837f011a02b40a1808b10be334c1ec839f14f211040f4857b0bde10d4125858901f2060c0c084d5086203ec22a80530855022e21a83290f8a0a840258059011610040eb817301b6135428e85770ae212c429e85530146186417b85db03720a0a045c3df011502b62be85ef0be210d42c487db100223744888a9103ea133c39a80f90c72147421488230cee291c1048ca50ae206c42ab408d9002092c04f8435030e15f42bd85ef0be2375c365894d0b121b2437686cd12d21b1413587db11ba140c0fa84d3099e1cd448886370c7203ec21487690cee291c2e48ca5065206fc0da840080bb00a402e88950052006c43d8801120e248c2c58579028e02b41fe8003013e18843ee8449086a02340f08911049e101c42f83390b9a06a4362894b01f207a62118822835300a449185cd003621ec1fe880100060f744af898b17a60494279853d0c3218842ea85e9033b12b43c940ad87fa000c04f89070a062444046c4350c420784056824f01f2217c41185cd0845017602e80291002051c14a858b0036241c43d87db11ba112421a8a791222354c22181a904a6090437c87191ba60234317405d805220040a382950af2006c483887b07fa000c3ed88dd0a06244421a844303521be438c874d08ae29140468d430b0a0174120862e830f16144a78dd6828f00a400d887b120e210c12585791bae1b2c4a68b9082031b140eb8bd6819303241548329065e1ada064c0530339017e089805e81430e9c14b402983d2006c0fd87e7014203243f483dd003e1fdc014852f0a6e1fec3f083b71ada264a014c029110903264358295164604043fd837f003e1fdc3f987ef0f3e1ff401485370fc207b41db80770892061c0a34029803e1fdc3ff861b01920e9c0144101803e1fdc2978d41110a032614a8b230af2281a050c01f0fee141c27e87fb0ff21fac6198bbd0fc21e744a48bef0ffe1f941e783f480ff041c08c877080df172c5b040298c1e2d8424284da80370d9403783fd003600a44838115043500a60f4801b80360d9403787f7100200a43f1807f0c021ffa03fc0290fc6141c27e87fb0ff20cc43f08c330fd500a609a87e90ffe186c2fd85070ff60f7427e84450ff1006e1b2806f07fa006c050807f120e210c0648509005101fe05083fd0202322c03f40a1803607ec400401b86ca01bc050801b120e04541fe821b932a000a00dc0a1052a0ff4645801a83d30ff40eccc8b000502861b2806f0fee200405081358ffa2e143ff40a1975e1fec3f7879f07fa1ffc30d83ff134a1f843fc81ed0a86110c5c78a2d0142175c2ec86f90e8235ac22581b1026a0de41e583d71a1904d664f8bb281cb189c3224041808200fc2c940b386b60e7416182c10dd21bb44af822b0d421a9c319808f01ee01c4128843d009a190a037c01f10f6119403788950166007c01e892305ce334c1ad83cb10be0f3441183a711ee23743ed855901ca))) (q (q (ReplayFast.packedGroup 6 0x47445c82171536255c5c2801c842f23040ec835d01b62d0410488bb0a0231fa104c1d90fda220421a84b9025e2a4438d871900b609ac4178cb9191e22fa08bc03301b61564104811d022e203c45c81d9168223041bb8c7912ae17ec5c283cb117e06b42bc8a64841315640018b4110ce1564104880f10ce2d0416980db0fda079c0fd4209823207ca0fdcb411182255c417824b00b61b4207ec0fd118907de2a184ea83eb0d5412783af06d107ce07e808083df187407e8a88803b00745d941ed8036036448441e99a5e183a068c3b30d561ab44af86bd14d20f9439d82e50c820344038827883cb301430741dd8a0e14bc26d41c1820e1d220dcc01b10be187c42641b7808a2fa20d6c84d048e20ba0d4c90109fa242a0c4c24f1499061e292851f099a01da0b0c4350e350576138866a81df03bc4864121889213e2085c1ad10f50426292821c82070d4c1aa887e82030b0418540ef90ee21bc448401d803a0a4a06fca5f18d2106a06ec587087a0fda06cc01b0e41035e11c80cb84e22dfa059c1b71afd028654883e3034101de215858480df01bc307403d801a00143b8402984622eca008c01108e900765d9809d06322ec41c9401b803600a446e87db11ee00f443d8cd307b20ea41aa801d123207cc4b586e90dd61bb437886dd131624f432d8747073e0e741ea86130c2a03bc05085bd0606150455e856b00ee089c527407787ee18dc2948708803b00a40598077003a33f406d852f09f6136c01e887b19a60d541d483d9003600c4081836b11ae208c36281d7145606aa059c077005200f443d83fd019603f2050c0df019a055a03bc029007a21ec03b8cd2807b00a405980a1028e00f2059c03d005202cc56788228167006c014801d0166028448c81f31086016c66983d909c623dc46e83ad17aa329c37486ed12be262c32d8abf1502319406d80dd06fa08dc1528ab305f60cbc5a283d5004100f601480b3007a241a050c029079a208c1e5885f19a622b41d3801b016624640f9801d11ee1f6c46e83fd0142157406b86e90dda1bc4421865b0dfa1d1c67380d90202225206cc0d901b6047408481570eca04944f041019316184c30a895f03822c5451c8d0f0b1a175c13d81270201028601483cd10460f2c42f8cd3115a0e9c05040b3805202cc06540fb86c2236a06bc05b03d102ce01483cd10460f2c42f8cd3115a0e9c00e801b029e0ff455286e91316028429784fb19e6136c23f84851246188429682170ade02fc29e89290bd1028600d8aa50dda196c37589430dd2262c36e802903ca007427188f70fb62374483843501da0c6c0c4815d09a6015c2f984bd073a0e7c14e841101660b04227401d8052244400d801d10f6028448c81f312f9028601480a101970b9c49140a18052006c488801d10f6334c1ec80a11246188406583410b9a0f3c41180eb0f262b8c25686c5138e17a43ac85ab11d2175456940cb922221ec66983550752111c47b87db10be093c52786c512be1b744e5839d112a0b1416180d7049e293c365894d0af229341648d430b8e318a03bc35507520f6400d802911ee1f6c0818823079e217c1278077149e07740f786c50d961b2436e898b129a1bb41ce861308060b1416082d5011e29343ba401d814200a448880cb123200744838147079a36ca06bcdf1123d032e05080290036244447b87db11ba053c1fe8cd307b2035c29780fb0c420b9c50083a7079a217c41181e5021622541ad812f15a2272c192832d0daa1b643708683073a0e7c0ad8157058605fc0658c6c8217188429787dd02160dec270825f087e172c25680e90722347419c8d6107f1042e08e810914d61d9206bccd307b200a400d8911120e248c17383cd104603b4548872312922a92050c0290036210c06b891903e6028443d8a3d0d0d028600d802901ae24640a785130142131c4888cd31866208c2b4811b09b9035e01480a10036210c02d852f19a60f6407d862105ce042c43d8a3d03da31bc194882301ae217a085c3a700b628041e6885f104607940dc40fb8052248a056c1290a95028601488430fb6237400d8907007a1ee4491887b05ce0e9c1e58cd30242217a014c029015a0284450810a814303ec0148465003605846698ab7014105865d780ac81f702b40148baf021600a455b80fa82032af4661845081f702b45d781f719a502b60148ab7035100a60568029003e20e4420861b134902b601480fb0c362694056810100360ff40c381f319a607d418d897302c1061e48087b910e902b608080fb005202b427e884f030d02b608080fb08ca006c669805b0c36007c48081f3015a07a442a8a010efe14e440c89910dda196c4b78a8683d30eac0dc40ad874e0f2c0568854831f280c618837881f7006c01484650202334c0c781a909fa282c5d6805b122e20841d68991194e1bb40928cbf01f504064508028814321e44878917075207ea014c4650036334c014801f0202028441d8839045207a441e81fb998e2ef20f4c61b0a0e14bc0f488128143040401480a103f607cc5d688751c42355442c41fb8ce221cc43a8c3302c306ec1d5816083eb03f443841ed84961ac46f241e9895a226c56640a18ab2016c080861b0052007c0f485070a5e02840eb81e50ae214f430a879d12921b3c5f78de503771ae440440a18a5e186c0dd88e50142) (ReplayFast.packedGroup 6 0x7ee3fe80c311220f9c05f815f06b6245410c82bf013a07ec4c4890302430d2c090890c83f700cc0ab811f06a214d41ed416d86f2104c0b685fb123d07c60b685fa83cb105c0e1c61f123d06d620f841907e62c1208ac11d0e61030e48f81bd0c3e030c0e1837706f200cc2fc85fb036a04540c6811f01a60e541578ba0822b070c2fc837906ee1f5440f8c3113ae2fdc584820b02a216ca061c1c306ee0de40198989022a1cc4118899f134a248400d80c283870f040dec105117d06d61bb8379137e00cc0b1873113aa2e820acc37502221cc20abc26104b21cc2082c01b124102ce0f3819c8043198c13b8020814f000c461408f825e03cc1a987190e46257c13586cf0c8e35cc1c38b0106da05640ab80b3060a029c04784430d4e04120d8c35512e9057656b8b4c826306f430c85ef1585037e1cf839d02fe06045aa402b838607940f8862901be21c45c18903005617ec31483c113a500ae06f887107820d3419d89b103fe06c404c834510aa0c8441c89090c52054420c888b03a2228c0158027804e33e2015c2770af2091c3e388c911c61434282890111fe00ac2a18443105a0e2c0de8d1b0ec61d8409885d90d6a1bfc1518d6b1a8d037e484883902ba222c1a981b50b52240c2248caf01be049447f850509ed06d61a986290bfe141447f80df170a240a06fc44301bd05763148a8511fe2e1464589031202110c2a182090baa05743d683c5068a07ec107841e82bb240c2eb89010a8615e441c824b0f8e23244718855040a086c0da83c7114620641aa815d01ea038c3bf846b043a03ec16182710cd21b8a10ec93f18c614840c186990a35086e1d788a2841315e40de42058baa07ec107834d0c12107a0aec355088615e4125836f035a1b14161815c83f707ec102833b07e217a43068416840b26c409f89dc83f7120425a41f18c5225920f2c9f1120900ae2a186d700561b620e1c9f1151624120decb990c3106b612783bb042e0dbc21984390d8a318c6954137870e0e0c0df813682bf057c0698c6a8207040c1b441878b8e0b9423c858882b70f1c0a5c5370c1e13843c2800b087d041614c84a680072d0400140898a8604bc02d81e712f2056c195867b0d02257c1358acb037a139c15283ef0bde13040288caa80fb15e421a875314b1000e39e8002802303ac64440038bf62ddc45f807d0022269428088bd117210d40ec87ed0af2000c1bd8379046e16143aa8be712d234b2008c07d03b21fb45bb88bf105e000c45d8443197a22041bd8ba1024a00442838089117100465bb807d105e22fc0ec87ed117632f4440800306f62e841bc88bd020a0044516410583b207440a583cb12b5025e2a2817f09d6260c0e1407d91822ddc45f882f0f7622d44588867020a092c45d807d0fda1ee465e88b91102039445e8097030e17cc1698368830f092c02d811704e209d404b8ceb088615e421b81870b1e06b418f874c835b110c12585791922350c2c285b50c6e330c324853f139a35aa0c3c75b0ec21d3c37f87011a8635ac09484e8822f251c57882a480fb110c12587bb116a22c4285850d117222f425c843518722e5449b84e50df601f2082c9a5117220bc43387b9150a1fb207ec05b14b21ab4056cc1d0e9e250c58e8a9701c2061a04bc57900b6110c36286cd0d9609ac3ac86ff129a0e042c78d6b08b229346a1827104ea16d425180ac806b110c13b835306d21b14365895f0eb22b2c52f83870b2629641f783ed026215fc6a440118a862312004c9bb1521000e08b803500062d040ec8c78800700d445c84350006045c45e800901b62d044608a850fda025c2fc89570b5220bc45f8011178e15e408f8b9f035a16143aa8be712d2079204bc11701fa219a01acb41134a000c5a089650fda23044ab882f00b6045c45e837f0012036c3dd88b5116222ec0828867006a092c0fd837103be079c0f886cd0d96203c3418acb129a041c0ac8ae9054a1d2417d82230c9204a435180971a85041645d8003168223044ab882f12ca1fb408b88bd01b617e408d85a91766203c45f826d150608144a340039682230400188bb056607643f688811682230465e82088007000c43381d90fda045c45e8b411182255c41781c111722f1c5f281048383017427e8833089104164628b411182000c4338957105e138c0ec87ed1102045c45e800901b62f1c40781050e9207040f2ca8d0a3a07920e0c223086a016c45a88b10e321c8c38f81c11316191c34f88bf15020d9c60b845b08ae16a42af84410cc616741f68928838309dc2bc87190e461c7c3ac86470d6a25342cb836702b20a9c12682de8007070445f84491102045c45e80db118a000c07e8c7d0fda00d445d894b088604bc362826b03ed070606d81170436220445e80091682230400187ed01fa00d4419894b09fa1b3445d84470d06322414381c1101d086e4408b41118220bc0ee8209970622fa08bc1d9022d077655186cb129a2b2c12585790e7229642268584822f045c45c80db1682230454d88bb04122d945d98e23117d045e07288c0815f110c02d824b0af21b441b886c50d9a1b2c3ac86830dfe2b2c2c7815908ae11640968433015e30bc089403596820b4a004c117117a00d400481dd10cd085e4de836e83bb2d044608a7f12ae1fb441787b903ba22e2004c117117a00245a088c103b2)) (q (ReplayFast.packedGroup 6 0x1d5c42c86cf049e2baa151c3a7078a374410b41e9950a242c0f4815306aa0a8c1d383c5078e216440e824f01f2282454842a38c1e367c2e5891683d314740a98355150a242c25c8435099e1c6439181b10d9e15e40ce883d0496367c29c881d01f206fe1d8836e815f246c00d89e3015e20f44ab8916815f006c45e83b902a606a442c83af06aa131c31a8d850b86183c1e3881d12ca02bc3fd41a9878a07a42a88a7d0ee6174400940af81d60eec00d88bd122e02bc545883c815f1f3c47580af035217ea0a4c867153e21d20a0c141199a36d44d289251a76006c681414189fa33344d281bf1b6a05246398141124a006c6818554826304944f781bf0a16141c48787ff088e245c096812f13ea224c02e828b104224942bc88ab088604dc098875915aa164a098c443054e079c37c874100ae0a8c2eb8a2302610a9e1f485d902610a8e15185650946306c25f853f030619b439342a38a4214a460d405780ae2b7a0dfc4fd0e52333209bc53d0a8631cc48740e788320c3c0e280bf0145016642087b91082077442083651aea23cc3eb80e704ee15e41a98caf086a01f42c280590e9a1d5c4af87590d6a2c4c4168a5b037e0bf459c8136822304444df80168543248c01587fe836b14d45f84005800a06d214ec0051b4d055e0028156853300146ca4297800a17aa10ec00504390a4e0028dc2851f0014582428d800a336a145c00519b10a1e0028b268507001464c41a7800a069a140c0051795063e002818e84f7001419c4151800a054213cc00512b109ce002834284bf00142334259800a2c22129c00513cd094600289e48493001437b40a3800a028a06fc3b301bd09061dd8d92847329e40a185031b8908ae1f3835b085a257c4c58b151472297c4e5826d024a011c39984f90baa14f430c415f8b16057a044cb83011100762c5801c83c3162c0f04229970a0222113ccfb0111087667280888437366c044420995920222102c58b1b2107ee6df808883cb2dc404441c39b5202220decd79011106de2768088833b323c044418f94a602220c3cc1f011105be2c5877882db0a3c0444105851a022207ec5990111026e14580888133162c2d940918b56022202ec5ad011101262c58292808f169c04440458b420222021c5a3011100f62c585b08073162c224400f92720222006c5a9011100163ec809b0132024401c89b1007a1f7c00d800d0fba003c0028d0112ca1f7c00d87bd02da1ea402e8088807b1f740248047007900e63ee8049008e00e43ea803d8b52168a01cc7df00361ef401c87b1007a036c07980430f4100f60b687a903ba041201cc7dd001a003c00287df0036340401c87bd02da1ea40828277013201240228cad0f9a2a6c6e2403981b61f743ef801b0f7a05b43d4800d001e001468081050f8600e4021803d197a03b43e6872d15362b6c3b9823701f9010e3ef801b0f7a05b43d4800d0fba003c0028043008a27b40db87730a0a365c3e6405d8fba04141bf8049001e00f402e8cbd0f9905b63ee85af008e010c4d7415b87622c3a0acc05b14b104563a4801b0e2d041668a87b481a300541674089923e02240688915020a22fc3128a7e81df07542ab4089923e06f4068891501122ebc481408992421ff4044887702b21ff4044887701e6034448a861d11de1f4c54d8c4502b622440478b0d0a3a045445483e701dd056e0688c450ffa022443b80f30faa336440f88a915220d541d8895082b31ee441f41579b86059c4ef4115811221dc1d3860f1b3a22a42e883af10b5034648e8105117e188c48f808910ee034441f824b11520d5408a881f07620da436689690d06325449787fd12ca240a08ac105117e3674072c5cb1a69034648f8105151622fa063c3550745030e02d819c811302240de40bb83022dea044c3c1123a247c04489150176039448140bb8176247c044891501862244622812f01a2207c0768a910e46191c5458af3107d022648e81c3018e216c48f80bb0186224447787d30bf62a2c41f824700b6022427189a5120602b433e86ad0df6305c3e282a5166a0cac17d86628113091c06188910ab2053c47788d5121a14444908089103e046c0ad40c7923e02ec08a8903031e23bc3e9861f02ae24540f384351a5a1c64391871f0c8e25340408d9d06ee27e426588a908d608dc41f80c712ba319403b4157870a3672068c62501a2030c1068533083e183c18883fb1b3a073424681aa822b26240ab8825022a0dd205dc91f0c3e1ff44df8159123e02ec0afc5b30bf102ee06887fd123e0f4c01580bb13a217ea090c5c318e102ee4df8159123e1f5406180d1024202ec48a885b107e091c1e9889111aa107c19086f7069a24840e888a906b6009c282890d0a8612e40af817101b60434548881f0e321c8c38f83b312ba1b744c589750d7e25341ce81870c3215ec160870682bf01a40b78af48177084c3158a9f0742143420f83110176028c1a881d50bca15d205dc093017635120acc9d511121cc2090c9bf104a055c0ac40d181a2070c20c40d181862244454835b06f2057c0f2841301020f9c0b687fd01a2207c56781fd041a240c2aa8121122903460f2841306ee034415a85f9123d03460c681e5115205b43fe8d9d0186104c040889106ee0de419080db046e23bc46a87d3107e07ec29883850c1e216c2e180d10cfd) (ReplayFast.packedGroup 6 0x37a0d4c39702ca0fbc03282b103510f6e27183df072e09b40b2800f07b60fd41e9825900ca102c0bc80db065e32b401543f587be0e4a1edc3db072d0f7e1cb828907de0fd21cbc3ef02ca00141ef828f081a0e5a1edc3ef12ca05941448285013e0f6c031817107eb04fc1c68a5501450f6e0b283ef12461d9409d8349081606a20b2c3db02c90fb61f6841c87df188c30f892287db337c147421d80ca08820e1c09f120d003e04d8a61031e025410e800f0bbe070a1efc2b702ca01940d443dd998a243a182c47708e21142077c30501de0c921edc33705250f6617b821308390f365ee8005079a080c147841687af0d241eb82f7082d0f5e17b83cc87ab218c210880a869f18a4044424d81ee10f41a7824c87a323c4493428784b22b74143412985ee04a21e7c3c103e50f3612c821500090e0e36e8196867706040c183a88643105c20c8203051d0c5614c8906861b096c04d809106820ae214cc90501660f220fec41f038b0bd417680b502e501ee20b83f100f609620b9c1c70629059e10182150145045e181877e816708a448480b30056045c059802b07a6059c124813f0725059e059862900560f4c20e85fb02ce0e4a08bc1c5111502ce08b83d30c5202cc40c83c7082e10640fe8248816705cc41c813301660ec445141738c5205ca0e2c3e71145045e08b8a8b107104a6185830d0351045e3fb81330c52045c451812910320ec4059415986762c4a094c35500b6092c0ac888b053221541d782111b0a1b1436586dd15960e7416a87c4822f0e9c5d380b38fee016c099862919ee045c47f85fb05b6092c059411780b604cc4648443049615e45a38371022e1b4421c86cd04ea09c40f18129155d04ce43883c11146295c2d7883910e218a40448133082e107c1e9802b0fee01244458aad02b101261f8825906ee0de42fd81a7042a00cc024847316b9056613b835b02b2269c1c141339146295c2d788390c5202244848321068a092442a8247038a054409941c58642094c0e28393026704cc4454315862a028a1e4c909003622e21dbc2db088d0ce61818338875b0efc106815083b70efc50d40358f3e1fbc3f087e90ff20ec401a4197832e076a01ac19700690eae0cb87f4811f065c04740df832e037a056c19701590ea60cb893e8227065c0894077832e01da1d0c19719850e660cb8c128717065c6314129832e04a21c3c19713410e160cb84628703065c37a437d832e1c321bdc1970c7d0db60cb864086d7065c3844369832e19221aec19712a508e66bb890684630fcc11c4049846201221a1c305063506b65ee81ac82670d6c1f38132867f12a419dc9a702b107be30f81ee813b02743e8433980362d5a198c82117e2041c12f416f82de0de20f9c1f302a10b2600d88028553080c051423b85b617ea0d6c3030c1d065e47988f7035a065c30d89a50475065e47988f70c3606b4473857905521d8438082c911c60cc42d78835032e25943f9433193ee23da164c49509262dba128cbdd0bf507262ab81c9059106b647d88f7003622d430f808911e506560ca81ac83b70ecc128409783b6025a010c493004100fe01f83988523188c148432f8ab2143a196c5590a2908662ac82188657156428943298ab212ca02ec57500b90c962b9805c863f15c402e431b8aee017210ac21500b9080e101805c8427084c02e431789f60172186c56d00b90c2e258805c860b12b402e43038a62017217ec53300b90bde316805c85df189c02e42e78a120172172c50d00b90b7e310805c85bb18ac02e42db8a020172169c50700b90836106805c857f187402e419591ee0afc2fc8195001a23ca167c9f5052106560ca823b91c6125c24984910af210d45364197892a124c248805b08b21be4135875909ca17bc1544195832a017447d88f70a0e006c35788b4832b06543a0898b0f9223ea0cac197093206520cbc6c50eb215e41544195892a12442b18bdf11ee0afc28e823b102a065c0ca836a8477227c0fa8851047623ca15fc61f05210ace1dd89708553124c24b858e8547006c32742918522029c00d8ab08523029c141c01b0101062e1d78cd2817f062c05180bf035507a61de837882cb0a4c144816513bd003e0f4800e848b083c1224177861e0a4209ec4350ef502be25c81771059017602e88bd0036246a02ec9190c6a246430f80af10ea0174542890b078204f441e82a30a3a0acc4b2815f12020aa425c8859048e24da02ec2b3103a1fec15f890101da0a8c28e80af10ea24641e0861f0bf20a0c02e8579086a2c4426b4283815e21d41e08377057e246430f80af10ea0a0c15982a30066047c4ad82a9122d0b260ea8418857f0ee4151c0af10ea0f0415142b587820ddc4cb80330c3e256c1328657046226944cf42b3815e21d41e08e1f05470a8c6cf416f82de195a0f9c1f303fe0922154c3c10b9a0d1418b42a3922e2f741ed4283815e265c43a425181f6037a110c25904a108161aa83b106d107ce0a8841707e20a4a0f4c20900ca09620d4c259083902e61dd80b881a30a0c13c40af923202bc48080d113c6007c55a40d1815e03441fe81f281a302bc45e890103d21fec07988bd086a08840ce85790352147426b871f129a08142c285c3046e093c42c83c5067a2bdc17a82ed09160c5406841a98af210d40a983550546183c2e18aa10352)))) (q (q (ReplayFast.packedGroup 6 0x53c303860516fa1ee4241884706f20ddc0e4803312b60c94106811e827f217c06082dd0246033c41380ef16fa06b41e088470f7203fc42a412390be03045c6884b02160b4c42a82dd01de10d45be8579035a34d41d383c1100e211c07580df1a620d5410b410b8182094442f408f811e0bca07fc2d30bf503be074810b10be03fc42a87e501de209c2fc8123001a2172091ca8510c2365c42b410b90c21f9442f82e500362d2207fc7e501d2259442f40ef864e217a074c1b910c1037e545885c819f067442f40c190c2006c426409b819e04bc262406d80e201b4043c35b01bd01d62eb82c50b821b941ce4067908603fc028813f00a2210c03380ff006e01d4488826d0782051c1bc83db120d01d60288365108603fc091880102160f0404381e7028e2cb448383d30a4e051449389a90a7a0cb427a40519086048c01b809b01fe019c03a8801124621ec13687db11ba03041d38291078e0f14411885f19a603ac127800f0d8a2dfc075824f001e1b2c4a686cd0d221b1436e83550af2062402881430b8a11dc19d83a319da0b641e98cc90331030648380bd8522057203ac87b0512200449182910182217c0748075017903a6079829119a6030442f829d1046149c12780a59716003a03ac29119a60a7441183b10fb623741e98259014a01d2060c3c515ee173413c8259038a030407440bd97ba03bc154841c80cf210c04d80ff024600dc03380bd120e21ec11c83911246334c1aa8291053a15e421a882302860ec442f821704f20f142e682370389050e1d7824f042d04a621a8216817b019c42180ff006e048c40080bd072103be10a8128817b21ec3ed88dd07a609640528cd312460a4414e815d10460e9c1e2885f00eb03ac1aa8579049e0dbc02883830d89019e42180ff00ea019c4834075817a01d453b8911046e00dc1ca812501dd04fe1e083cc817b273c07f409b81fe210c1a48922810f01d44e740678782051a022c6cd0d9625a44a68ce8806f210c04d81231246024409f830d068221ec04388c31a7e0aec15c8d110412019c53b83d3017a24445d98447124e01142ea81430a860cac30c80370f2a241c11c849c82870d0417b83d705d617b209fc8431246024404d813f03ca347413d82b900ea034c4cb80fe827f217c42189230122026c09187db11ba21ec09f808711860d2466982bb0572344410483550096019c1e980a5124e05541d7823714ee050c3b281fb030e06dc22085d502ae0dbc06d803682af1b1436686dd13161bfc1ce861905820b141cd8abd0866114a0aaca6b04d1050e18b809101360d2417b83d714ee3444104840f0eca0e5414381fb017a13bc02e413f90f6248c048809b10021f6c483823901b2230c1a48cd305760ae46888209075e0d541ca804b046e019c1e9812506de029449386c50d9a1b744c58683073e0e740aa81b305820b141bd87770bb6184a09dc9470ec21c043ad874f0ec61b3c2218579049e0d540c48d4306de171c2e2817d06fa18f4161822e8247210c00280ff810e230a051c01b10f9027e0c1817f070d021e00d892680cb0c0c00940618866171c59e403d897e346200cc7230d9e334c007c355037d0016002800f007200640a189df00ca0a4c0bc81710a0a00cc11883568033001411b800f06fe0a5404f8125027604fc147806102d2021c46e87db122201d4221887b0af203bc48382e700321d941118255142a217c01e89270a8607dc2cd87270e561d3c34f86c10b06350c182858f0b8a17641c58623053a00fc6d78cd306b2038c0c086648033021c4938087000a097442f801900c2003c11b809f024a244409d80ef120e0b9c14a807510f6110c3ed88dd02ae04fc14781f712461cbc3728623053a10746d78cd307a609641aa80a5032d021e04f813f00c2055c0b480a3001e142c0928005046e021c48280ef88862c0468b8b9281470a3c3148297071a1072043c061013e0b9409d8005046e003c6f189c5086a15e443985850eaa25a4497828b1035018610e8061041e0882030c09f027e0a3c002800f02f600cc03082590146105407789db06e6059401e8a6f01fe048a030c00502f600cc04f813f051e04ec007806102ca021c3b2803d1429021e030816502f60a2c04f813f051e0014019813b0246096c12b825f010d048e0028033013e04ec4f88122810f0ca40438b0282cb05ec65a800f000a00cc06d809f0276049411b837f052a23743ed891100ea1d94493844310f6088c12a854303ee217c05087270e5615e42cd89070e9e1b0408785831a86163c41185b50bb206541ac803e80c305ec04f813f051e04ec077838d057605941eb82f70b5e0c2c030831b034a2caa0b2c00f04a200f2077cbdd07d9027e4ef829300ca05e400289df0526027c077838f055604a65ee841c81df059404f892304b20d1c00289df052601940b8803307ae0bdc0948b0305d2068c077409f82ca277c149806502e20cbc4f0809e80cb0014156806504b20e3a0b2c005072a0abc16740ff81fe005a002c2b1000a243c1ef8165035205e400285051245001600783ef02ca00141cb828507be06a40b88349057a16bc06d83a7038637e4669887b0af210d41aa8217049e0f1442f42b1872e09b4158800f02ca0f7c0d4817107b7036c65640ef810e122c07742b1835205941ef817907b60b9c18a40df81f6) (q (ReplayFast.packedGroup 6 0x3bc150810f0a160f4c122817502f605043c681cb00c602120d4c3bf14362754683801682f3248c0b7c0d91681006646089230032224c5a0816f1246249449780f90e321c8c13586cf150a243c2a18179154621020bcca85121e06840ce401991820014420824b02de03e400c892e82df248c09ec2e513dd01e65d280d91182248c26381ef0e3e253439186cf01d601e4449813d033a334c0078aa1046e093c2e180ab136e0f1457b81c5050104f61b28d7506e1032649181870036093c2e18b4119a6039441080c90d9e003c07c80eb01de25943ff40e59a6a2fc2064c923030e334c1d7801b1682093c029884113de0324077850b05a625ec3ff40c98eae1c8c07c8a9680a71d5c397819d0bf227bc6da8b9301de0b4c27e813702620f72021c24b040900d60bc80d302f500963ff813d01561fac07287e1076604a43f4880307ce188c01287f71b9606cc3f3824f10022a2c3f181c1006a2c1c223800d0d8a03240214025900201bc07287e10a4e04f405587eb076604a43f4835b10060f9c5b0846b0f3e1fbc54587e3048e10d40b78c7109ae171438c87230dba01b40918053004905be06d80f9132e1f9a072cb610ffe188c072413d96c21ffc09ac5d1078a188c1a282ff0f5904a64008b6d026a06a440081b905921fb44f7813d0af22d843f585cb1a6a1f840b787e706aa0ec40e487f719ee04a20e4c7eb05921fb45b081b90b9634d43f08801035227bc0b787e707620d54235806f100615e43f1879f0fde26946e587f90f5a110c2a180ab037e12fc09d826d04e20e440e483d30b8a01d20b7cb610b9634d41e08997036613640b741c983920e2a030c4a300c1072600080f5032906fe34e84e4837712fc1c58271027506e640085f903520262014c029003906de1e580aa835307e4400413d846e2c8c4e787e680df1ffc16f880300361fb40d4806f100206cc3f387eb06aa0f1c3f0834f0bf60b6c16987f90fee33dc09e406f85be06a403741b3878201ba0a1c355028506a61818b60834f280c05541a3940202aa0c3c9250036000a0bec5c70e0d05261818792825b0d3c487411593120452083c30305fa2942070c35b07ce0e72046c87d0036219c43c808d069d008621a86d30df62c545348b351a420082051c05b14722d2c36986d701e20384056869f047a109459a408d90f2028c04681a710f2068c2d78829020e091c0964107886a041c3f3808d10f2068c2d7882900b615e40518b47088608ec439412d90f221f400d81070fce02340d185af105206ec076814910e632f41998862811b04b443981070fce21e40d185af105221f4051801b10ce1ebc4d2887102fa1d6c33e8187015602342ea859710c6034455d8808830f041c3f38879034616bc414887d0036219c1238186811b04b44398879014626944388435034616bc41481070fce016c3d7887d0036219c0be86fb08b612841a2808c82fb250c3a780ad1a5a2a8411b82470b8602ac60a834503fa105a096c1070fce21e40d185af1052016c2bc887d10d21ebc2a18cbd0886218c0be88530a7e07dc2f984c1025a2f3c4a388650ec61d8415386ff00ae115c1bd836d087210cc1be8633058e08f4117417d820e21e443e801b10ce1f9c0d185af105232f4431872b0d82251c136817d1a3a09220bec1070fce21e40d185af10521cac36084430af2163c2ea805b0d3e116425080a3181217a2083c879034616bc414887d014605f45428e1b020d069e07f8870834b034400a41a390fa006c4d685f883330d14055418980b601f20c3cb930eaa25a46968809078e109a0bec2e5020d05c604981ff03a6009a051c6290145041e08380a38146219a083c3fd020d05961e280aa82af0b6c4f740c18d3e1b0406041558886214c27584bf025a0e1a0a5c5c50b8e0e020a3c4bd09760ea20a2c30905f103060608dd30caa1a9a01bc0371129048e1d98ced01f60cea083c9ef10cd005600a8907117203be0598904802b00541e380a6802b029c00a80ef00fe187c0a5811b10f103be053801515ce21ea03fc5370c462dcc08d814a802b029c00a83ef029500561b280a701de14dc05581070246193c30f81530c1e170c03f8d8b0a6e187c30780150b9612340ce8263028a0b3404e8235061e02fa0a2c41f082e33c40d3407f8b860d5405583af020e046408780db00fe097c2e9824f12e22a2c36286cd0d96204c1158683159625345a7805b15020d9c15287c517f6077c17d83aa824702f4491410b80ce2252077c0ef0a6e2d5c08582bf1185042e30785cb01ce0b4c46140ef8a6e2f7410680ef002a004c633800b05a61d92077c5370c1e2b143c2848d064a041c0e781aa81d32f7430740e78c1e226426d40df86be09f2067c0e7082d03062c78593060e09fa055c0c101d2217c06780ef01be211c1e080ab100e042c413819d074a0de40918855027f0f04696871f129a2ab45c9412393120474373410b90be21741a782950156037c42383c110be03a4077814f01020ddc15a884b046e0cfc42440ab81be211c1e0885f01d2042c06d811b10aa0ddc11b885d069e2e4c3aa8969151a1474055410b81be265c42340df82160f1c06f882701d203bc3dc88550a6e02aa085c80701de033c0f380df1a62209c42583b10185037e06f885e819f217c08582d310aa0b6c09f80c105ba048c067882701de) (ReplayFast.packedGroup 6 0xf04009883b108a150c05087bf009d004e0778017048e2a141148b9300ae1d544b48963132e206c06d8a8e800f001c006c2830005001e172800506fe17fc01183d916320b942ff802307b2084c03c800506fe009c0038a850299001e00380690069001600282ef05ca007c6a685ff001a008c1ec83d30056017412c808910560234009823b00ae223202ec00505ca0bbc00f82131a9a17fc01183d900f20c2c02e8a850aad022612c882b00ca2a144464079812607440134023842609242f2817100b9007e1518002800b08a40a7801f19a601e43148005112e20ac2bc8d4d0a161414077888d086a12e42a18443009e068405081bf00461cac1b080c0800b18a400281f3150a028c41d804f07820594127808c80f3007c001801b1571007e0a9861b00f2023405580650112007c0018a85111a36842bc843503e6023c09a40ab8146000c00d89651211028e4b280b2811f050c1e380f910350226542891280f317ec4b28505062a0a8c0018079079e223203cc057002d01062bc80410886251c2c782710b6a0e2a032c24b009d015e123804f97261d5437f874d04d610d42218d530972068417284510ab624da025c0f90096287c40d402d8972023a010c03d1081005e032804f002e07c400b805703be01e200bc017004a015a00bc057005a005c03283150112004c11b8021002e019418a8057009e036c1a78b930eaa25a4546851d03450226032808080af015c0014065802e05bc5b54057802e07b2027c1b706f1011e21e80f11385005e00b81b7034e045408e813106e9005e0db861f034e26240238017036a0752023c1b7039e08044f7402d812e0dda00ec1e10fc1004e15f85fb057e0b4c18a82e5003a013c04b81fd047617e40f48089008e1fe441d812d00b6004c04c807d0e66066409b8237005a0502009c2bf009e0b9416981db00ca004a00ec2bf0bf6013c15f823b05a60b9400e888d008e265a00ec04f012e0afc11d837903f20072027c2bf015a02aa023c2bf00ae02b405182bf008e013c044c097021e0c840dc841f02ce05ac18c82b6809f0afc02780130606204a009c09703aa072c08f81790025011e16d8295003a025c1bb8237062a036c02385790011011e15f809706ee0a541db8089015e107c0bb8313008d02be15f8097076e059c0e2841706320c740234009886a002200ec09703fa0afc00e4057857e02b41e888c5108a03fc2fd823b012e2424172891303fa200c1bc80db015e00760f2801d00ae2eca057c05b0972225c0978160815b03fc0f640ab918a028e0db83390ef90216242848909b5018e4928923007a007c0c38b410782018c410803f015600843ff82070832107c58c83110351008649185f9030e018c41080ab112600f4420803f048e00f442087d711b222ac1ad83e7010a0d2c02d80ad0146049c095802081570f0450d80e518aa0ddc0588bf704b20fc41f9820b083e02dc30280be80c7131c4918187078200f40c6852700c6224c1bb8379046e036c055865703fe034c0f283950726094c3828319016a04840ce40ab86f217ec01e81630222057c11340639246061c1e088ab007a210446c80ab0ffe2a14031890f0a8612e41d9824707ce0d6c29380af086a2c7426787950e321c7c30c86dd12ba253461e839d0b120b040be40ab807a2f1c420407980f202aa031c063015504d609a80aa81cf0b44073401585a20052102c2ff015501ee03d80aa81a30344055409d85a202720f4c1e9015507fe16882b483fb209405541fb85a2256a0fcc93b015507d610f80aa83df2bdc05541e5850202aa0efcc57015507562a880aa83a709cc05541cf8f5a02aa0e6c4c30155072e53e80aa83930b2c05541c5866a02aa0e0c2d10ba506e619e80aa83670b4413241a985a20d420cec233015505ee17880aa82f31744055417585a2098a0b6c2ed0155050617a80aa826f1734055413184c202aa087c25b015504061e180aa812f0ef40554085807a026203cc3bd00c726fc2788825002d015602a8c0680af05b40b340538eb230bc1918275028a040201ec03d124500fe5c680e4807b061c1fe803d007e1ffc0318821003221e41e083a5137e04440ba403f807e21e401e81a9104205e40ce80530e3209ac09f803f10f20f0401e8179033a08ec1e6890f1972224a029c03f10f200f40d4882102f20674076813f04762a44487403f807a00fc02980791a59014e669803d007e05e407983b100a602ac03c83c515ee067454883cd07a600e448788930f160b6c5994053807a05e40798053033900fe01f882080a715e421a8142807f334c1fe8b4101ca24945c681f5049e1b3c029403d99a603bc1fe8085168205044498005124a1ffc487844702620a540ce80ff0886043c09b85790b360a9c393872b0e9e1a7c36080570b1e175c0bd85790886224c46c87d706aa350c68c803d098200fc1128a4d0b0a032423b80ab070e03441f58097104105ee0bd8878821f07dc4924085924a021441080ef07ce0a840a0890f07fa2d040bd88791ae6268c087417b874a0f044c4808b02eb0a7c576410f802203fa042c3fd1682005460080e480c70f1c3ff820707fa018c5a08a9d051a33445098085066e0f82042c925040e2a74668833d051e07340ea808501b6043c0ce8a85121e150c050410f85ca017418f8481096d018e3ff8005040e))) (q (q (ReplayFast.packedGroup 6 0x38467680fb00f20b040c0817f03060e842c485c705aa01dc060804d0cb902de319876c808b0d4c1a480470006241c21a8623026e017405a8045007608e2022c137049e170c022809186a6062c1b7405d849e03e454783bb1411015602b83c1071100ee05b841e806b000c01a87930c460c541e08003008e11ac2e58ac5019602bc669805d108600ec5e380888077011c4cb803b0e321c8c38f86dd0d26253402a405d812229d202ac0db0c4600241d980030fb623741e08365008e053c0f98df9071222541118bb906b60f9c02a81eb00b900d602b8003120e000c3c98135008e188c2e580af125e1c8c3678034815f02d4057860e8197147429380c3816a183a060c36d070e052c61540bf849628fc66a4085810a319a014c37900520dda05ec18d043102e60c6811e8107063404140118232004205bc207002102d61e3801081670efc00840b1821a0042057c539002101761d9805c810f0ecc043406d876601b203fc00300fd016601e8058815b23d401040ab80062d32054cb510791028e00180bc8143000c46f409f802e07d2049c7db00061f5a044c80100061ffa038c8dd0006236202dc0f501c60ea202ac19b00e2067a029c355000605741d3804711ba1f6c40080eb03ce022436286cd0d961b740658691159625342bc8bb91b0a171c02a805306ba1484327805b070d01c6038833a811f02a4690408981d60902040c369070e18dc1628363179901ee1d7807a80ff149c0088623078e36945a6407d962a1e240ad407b92da1e2458a4069808e230202fc05f041e063a02fc05f031d013e16182c50751011e3278003008e013a02dc3eb00b9014621a82d70b8e048c02e80f7009a18ea023c2df0006237c3c98303035a34d40e783a7078200446698057049e0d54023821306860b9c48380f90c95011e00182df060606b41e0805719a60d540e7824f1a6a00441d3846b0fb62374327806f01d60dbc36286cd0d961b743418969129a01e402d8907008e19bc091838107ce0fa41f5889506da300c028405b835a334c16f8d3500220f041d38303039e11ac02b806f01d60d5402d81e30309016e0018057049e0d54075836f0d96253403c86cd0dfe1b144c5826b0dba193c3ed88dd00ba0f9c1f483eb112a044c03480511222016c18b8d7080f315ec2e2858280d301741f4837b163e05543bb85db0c2101961dc811680bb0e7467682c1013d007e1d383c7003e252a02bc08d10f5013e00d88c28097010c421404982360042021c003004100ee06d810d151e004201ac0f90171009632780030036009446080350076023201fc01b0006230401dc0190022081c001803d0c3e0f1c072803f0832107c188809d035202dc30281ab035e035405f40358c9e006c00188c1004a018c09e400f8d9e003a016c179102500ae2dc87c0804b009418a40278372059420f402593e20762011c101002100561da83bb002a004200fc0eb0021007610680108027010c66940119046000c410400980120c5406c8003118604d43c94009836e001e001815c800b0f9c09c40038546000c4f780070546000c00282d305b603bc0088009002601bc11480ed156e20ec4158a9107c632e2009c00900220a8c001800705a603bc16d800500de08a455b80ed066620ea004c0110546000c00382d301de00140048129052a1ee400e808c801300441518003000e0b4c07782db000a01bc11487b901da15e40468017048e0624004888c80230a8c001800705a603bc00882a30006001c009800500de08a43dc808d07aa005c123818880270a54314800500de1ee40468017075a07fa008c22900220a8c001800705a603bc16d8629000a01bc55b883b100a0eb404680f3066500461518003000e0b4c07782db000a01bc55b87a71076201441582fd005a303c046400d84860032003c0070026007c01182a3000618a405989a5156e20ec2a1834f0886004441581a5100a204c15180030c5226940028cd3069e20ec22187a7106215e429a8135181e0ecc04680eb06aa06fc0a184bf085e04ec5da84e0802318a409781f70e5e191c40985350b9634d4607880500220232011cab70546000c009801f004602342638629000a303c1e080170c0a265c1bb881303f600cc69a811e80470a8c0018023151604d4409402381e608a42bc84350286054a00fc2a30006001401240138546000c0028013004900760c68017000a07fa009c2950546000c0028013011a005c1a7801f00460f04013807f03fe0072013c2a3000618a40028b628047023400b82470546000c1a7805b052a18a44d2813303122e4c1ea87570c8e0a8c001834f0c5200141e0815103ae012469c80cf0725007e151800300260d3c0468017052a18a41e0813f0166265c1bb85fb023a136401d81b28027001c15180030c52092c3dc80b3134a0d3c0098023003e079c06183b102a5008e15180030c5203440808cd317860f9c0ac401f8546000c0cc834f0c52001400e8165026e01ec52840138af226943dc824b00b6005400687a31022206c2a1844300c22d1c21c8153088615e41aa83af1b0a06fc2e281ba801b079c1dd80c2800f0a8c00186290101001655b861b12ca00340778a850452001c0028013011a007c1258065195e077403e812501b6012a00fc83b108a150c221804f045a093c40281010535004e11480ef150a) (ReplayFast.packedGroup 6 0x9400082a3014e003c0008007013e015c15180470031001e03780010546029c008800b003a008c00982dd002a1ee400340158372107a009c0010546029c005800f80462f7408381cc8017334c00782a3014e000403780110496004c1d883550d8a1b3436586dd0c061a0c3488969129a002c05f858317f610ec21e85ef0af6359c1aa83b101da148c1c28bab0d760cec18080c68017000415180a700220ec41b280ed052a170c0b28bdd01d206b428e824d002a002c0b281e51751002e15180a70002075c1018167042a067c0e9802f00d607240a0800b04cd00561aa864f0c061b744af83b1000201f452e80bb14d20384137802a8023015c00b809717ba05240e6400f808e0082004c64f001a0004004400d8036029a004c16517ba03fc1dc81cc800b00140254007805a02bc40940058086008400082a3014e05940028067037204dc0e786230012032c11b814109161e4a002c04b0086042c01080010546029c0b281b9013e015c02281cf0c46081405981ef004e083c0b9802e80030014151806900020f040238bdd124600f40128157010600cc0028047007a00045ee83c1003a028404e8557017100160028089001a079c0038021048e193c00d80a70002248c01e809300e2018c5a083c1016e0c544d285c31156003c06789970052086c045400f876600841bf835b07ce031436986d90d7a1b7c341873b18ca021a006c001000e193c00d80a700c60c540248996800f0014327801b014e00041b283c1006e188c003800d052a00ca006c01b014e0f0431180070006012c03383490936105c0e383fb012a02f2003c0ab00063702002c081000a000c0a7809300e2193c00d80a700020d941e080550c4600c401a824703e615e403f8cd3019e0ecc1ad83e717262c743a687550eb61bec36e8981009e038403685d700a10016000864f003602c40534001800e015c327801b002200040218b410532009400680fe8003004402b80070776093c04980710c9e006c0538923120e011c31180310af2334c1aa801500a60014067803919c624442a1844300c206fc25f800f0b8a007c00082c304e2199c020401f80b60652007c24f1922007c0078756803f038c07a83550c9e0eec1278c910e9a1d5c36e80d70d7e034431b873b0582065c1f58368800b0014327401580ae193c00d80a7002200d46698355124600c42bc8907008e001c1dd809300e2042c1f38015011203ac00f81e70f161b1436686dd03621a44070806d073e0b140cf81830a52026c1b540158c9e042c1f3801b014e248c02b8355006215e402380070776093c0498071009a024406d80f5002a171c2e281230dc21d4434c8585085e137c27f89110886346c1c540158c9e15e403a8a4d0e9a1d4436e839f0246064c21980728023001c02b864f0036131c008800301a60162008c923008e015c003864f0036029c02e8030800f001c14a864f0036029c05a8015019e00ec01a800316820a644b285f9134a23b430781c101321e1410d8011066100d64918035120d00ee01d84c700ae000c01f8059815a022201fc03f0c9d00ee00a80cf0c9e006c05380b5000e024c03880571246188c01881f30112320421d843d0af2015c669807904220d546c286c50b8a035c0a381b0802b001c02b864f06a6005401d80470192241403c80c2802b0d4c1bf864f0036029c05a84c7014623b400a8923160e2d040128cd30d8a183c04483e712be021427e80c480770c541bf864f000e015c01d800300b2032402b835306fe093c04980710c9e334c03c810307ce01ec36286cb04de257c36e894d017e28e41cf8bb9087610f406683a90a8201da01dc00706fe193c00d80a7052a248c018827700bd001e02b80430216193c00d80a70042012c1a4824f012601c40238623016a00c401d80070af202244838239011e1b1436686cb12d22534084848f0dba257c02b8353049e193c669807907ce28e41cf839901be03ec1f280dc8167008c0dc803a80b3241402c8878816302cc0588378801b003404440d38006006414c40cb80ae000c00380cf008a023c11c890701962e2a047c057021608e44f9405d849e149c02e85f3126d02060128922809f10d42938579154227a43a687570eaa1d4425d84bd0dba1afc4b48a8f01ee01cc02783a3073a03440c8817f028a08fc170808f010101ce03984a308f9034617181910745016602c8892819f225400188928173011c08380b9064a2b140e040c59126272c48740c3886a02fa060c017013e200205cc107018502de30f83c1002e183c4cb803309b227ba041c00307720b4c073402f82f605b4017808281430074059841e806300c4327407999a60ebc02b403386ee265c0fd80330171017e4218cd3112a01ec02b40358c46001a018c035006200de31180570782001a018c0350146334c1aa800302ca093c05a83a706ca131c0238079112a00dc14a800d02ea2004050836f0d8a1b74018805f0386041454a81bc8063000c26380310386058c11340a1800600d403c8895014602d40b28047006e003440080db00be00c6311800301421e4c304818f095e13841a6820f0bda00c42f480c501fa05a41ca405f80be229203cc0a319a60d540b2824f016a0e9c00187db11ba011c02682b280ef0f9c36e898b01c203ec30c82c5058202da026c3e70d8a1b3436586dd129a)) (q (ReplayFast.packedGroup 2 0x1c0018bf10c9e003400081790a6a072a003c64f001a00140008165006900162638001000a000c00b808d004a0162002c0090016001c2638bc70009002e00080c100ae002407c80070a4e131c0028a3d014a334a004c2a3014e00044918dc1039d001e00080090546029c003890705ba01940544007800e) (ReplayFast.packedGroup 0 0x5062a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294978 : (runProg 6 (evenMask 217) (s2294978,get4 s2294978 0) p2294978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h36 h44 h50 h52 h56 h58 h59 h60 h64 h92 h100 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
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
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2294978 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3957 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,Z791,(R Z1627 u28 28),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z293,Z4035,Z293,Z293⟩,Z940,(R u101 Z1933 101),Z3436⟩,⟨⟨Z469,Z4133,Z469,Z469⟩,(R u7 Z1143 7),Z2255,Z3658⟩,⟨Z605,Z1358,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3839⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3976 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,Z810,Z1659,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z332 71),(R Z4055 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z992 u28 28) u52 52),Z2011,Z3500⟩,⟨⟨Z490,(R Z4161 u127 127),Z490,Z490⟩,Z1182,Z2333,Z3713⟩,⟨Z689,(R Z1471 u61 61),(R Z2643 u113 113),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3995 u56 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u50 Z873 50),Z1765,Z3331⟩,⟨⟨(R u71 Z369 71),(R Z4075 u56 56),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1025,(R u57 Z2080 57),Z3536⟩,⟨Z526,Z1221,Z2385,Z3758⟩,⟨(R u7 Z723 7),(R u126 Z1539 126),(R Z2722 u61 61),Z3913⟩⟩,⟨⟨⟨Z179,(R Z4016 u127 127),Z179,Z179⟩,Z907,(R u37 Z1885 37),Z3388⟩,⟨⟨Z444,(R Z4102 u127 127),Z444,Z444⟩,Z1100,(R (R Z2168 u105 105) u122 122),Z3593⟩,⟨Z574,(R u57 Z1253 57),Z2450,Z3791⟩,⟨Z768,Z1563,(R (R Z2858 u117 117) u127 127),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3962,(R u65 Z22 65),(R u65 Z22 65)⟩,Z797,(R (R Z1631 u28 28) u64 64),(R u126 (R u125 Z3194 125) 126)⟩,⟨⟨(R u7 Z304 7),Z4040,(R u7 Z304 7),(R u7 Z304 7)⟩,Z948,(R u101 Z1939 101),Z3445⟩,⟨⟨Z476,(R Z4139 u127 127),Z476,Z476⟩,(R u7 Z1149 7),Z2262,Z3665⟩,⟨Z626,(R (R Z1366 u28 28) u59 59),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3981,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z821 1),(R u37 (R u1 Z1678 1) 37),Z3308⟩,⟨⟨(R u7 Z340 7),(R Z4060 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z996 u28 28) u52 52),(R u36 Z2029 36),Z3506⟩,⟨Z497,Z1193,Z2344,Z3719⟩,⟨Z701,Z1501,Z2678,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4000,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z878,(R Z1814 u100 100),Z3336⟩,⟨⟨(R u1 Z389 1),Z4085,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1046 u5 5),Z2124,Z3566⟩,⟨Z540,Z1226,Z2394,Z3763⟩,⟨(R u71 Z740 71),Z1543,(R (R Z2777 u56 56) u62 62),Z3922⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4020,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z915 u114 114),(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3395⟩,⟨⟨Z451,Z4117,Z451,Z451⟩,Z1119,(R (R Z2194 u44 44) u59 59),Z3614⟩,⟨Z581,(R (R Z1310 u28 28) u58 58),(R (R Z2460 u44 44) u64 64),Z3813⟩,⟨Z772,Z1568,Z2909,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3966,(R u65 Z31 65),(R u65 Z31 65)⟩,Z802,Z1641,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z319 71),Z4045,(R u71 Z319 71),(R u71 Z319 71)⟩,Z964,(R u37 (R u7 Z1962 7) 37),Z3456⟩,⟨⟨Z480,(R Z4144 u60 60),Z480,Z480⟩,(R u71 Z1163 71),(R Z2271 u100 100),Z3689⟩,⟨Z657,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2616 u52 52) u59 59),Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3985,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z840 65),(R u36 Z1723 36),Z3318⟩,⟨⟨(R u7 Z344 7),Z4065,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1002,Z2057,Z3512⟩,⟨Z509,(R Z1205 u56 56),(R u126 Z2369 126),Z3733⟩,⟨Z705,Z1506,(R (R Z2694 u100 100) u114 114),Z3904⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4006,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u50 Z883 50),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3341⟩,⟨⟨Z410,Z4089,Z410,Z410⟩,Z1076,(R (R Z2140 u44 44) u58 58),Z3572⟩,⟨Z547,Z1231,Z2408,Z3778⟩,⟨(R u71 Z748 71),(R Z1547 u93 93),(R u126 Z2799 126),Z3926⟩⟩,⟨⟨⟨Z264,Z4025,Z264,Z264⟩,Z921,(R u37 Z1908 37),Z3417⟩,⟨⟨Z455,Z4123,Z455,Z455⟩,Z1126,(R (R Z2217 u105 105) u123 123),Z3618⟩,⟨(R Z593 u92 92),(R (R Z1314 u28 28) u58 58),Z2484,Z3822⟩,⟨Z776,Z1584,(R u57 Z2927 57),Z3947⟩⟩⟩,⟨⟨⟨⟨Z35,Z3971,Z35,Z35⟩,Z806,(R Z1655 u92 92),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z327 71),(R Z4050 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,Z973,(R u101 (R u71 Z1988 71) 101),Z3477⟩,⟨⟨Z484,(R Z4150 u60 60),Z484,Z484⟩,(R u71 Z1172 71),(R u37 Z2291 37),Z3707⟩,⟨Z673,(R (R Z1393 u89 89) u123 123),Z2627,Z3884⟩⟩,⟨⟨⟨Z88,Z3990,Z88,Z88⟩,Z865,(R u50 (R u36 Z1728 36) 50),Z3323⟩,⟨⟨(R u71 Z365 71),Z4070,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1018 u92 92),(R u57 Z2067 57),Z3522⟩,⟨Z519,Z1215,(R u126 Z2375 126),Z3753⟩,⟨(R u7 Z714 7),Z1514,(R u37 Z2710 37),(R Z3908 u93 93)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4010,(R u36 Z160 36),(R u36 Z160 36)⟩,Z895,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3382⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4095 u56 56),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1086,Z2156,Z3578⟩,⟨(R (R Z570 u28 28) u44 44),(R u57 Z1245 57),Z2435,Z3784⟩,⟨Z761,Z1557,Z2824,(R Z3932 u56 56)⟩⟩,⟨⟨⟨Z288,(R Z4030 u56 56),Z288,Z288⟩,Z928,(R u37 Z1912 37),Z3430⟩,⟨⟨Z459,(R Z4127 u60 60),Z459,Z459⟩,(R u7 Z1132 7),(R (R Z2222 u105 105) u123 123),Z3652⟩,⟨(R Z597 u92 92),(R (R (R Z1337 u89 89) u92 92) u122 122),(R u57 (R u50 Z2490 50) 57),Z3830⟩,⟨Z780,(R (R Z1603 u93 93) u127 127),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3959 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z794,(R (R Z1628 u28 28) u64 64),(R u126 (R u125 Z3186 125) 126)⟩,⟨⟨(R Z295 u69 69),Z4036,(R Z295 u69 69),(R Z295 u69 69)⟩,Z943,(R u101 Z1934 101),Z3437⟩,⟨⟨Z470,Z4135,Z470,Z470⟩,(R u7 Z1145 7),Z2256,Z3660⟩,⟨Z609,(R (R Z1363 u28 28) u59 59),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3840⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3977 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z811,(R u37 (R u1 Z1666 1) 37),(R u126 Z3305 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4056 u93 93),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z993 u52 52),(R u36 Z2022 36),Z3501⟩,⟨⟨Z491,(R (R Z4162 u56 56) u60 60),Z491,Z491⟩,Z1183,Z2336,Z3715⟩,⟨Z695,(R Z1472 u61 61),(R (R Z2644 u113 113) u123 123),Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3996 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z875,(R u36 Z1773 36),Z3332⟩,⟨⟨(R u71 Z370 71),(R Z4076 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1028,(R u57 Z2083 57),Z3550⟩,⟨Z529,Z1222,Z2388,Z3759⟩,⟨Z728,Z1540,Z2753,Z3919⟩⟩,⟨⟨⟨Z181,Z4017,Z181,Z181⟩,(R Z912 u114 114),(R u37 (R Z1888 u5 5) 37),Z3390⟩,⟨⟨Z446,Z4114,Z446,Z446⟩,Z1101,Z2170,Z3594⟩,⟨Z576,(R u57 Z1254 57),(R (R Z2456 u44 44) u64 64),Z3792⟩,⟨Z769,Z1564,Z2898,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3963,(R u65 Z23 65),(R u65 Z23 65)⟩,Z798,(R (R Z1632 u28 28) u64 64),(R u126 Z3200 126)⟩,⟨⟨(R u7 Z305 7),Z4041,(R u7 Z305 7),(R u7 Z305 7)⟩,Z952,(R u101 Z1940 101),Z3446⟩,⟨⟨Z477,Z4140,Z477,Z477⟩,Z1151,Z2265,Z3668⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z1367 u59 59),Z2594,Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3982,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z823 1),(R u101 (R u65 Z1692 65) 101),Z3309⟩,⟨⟨(R u7 Z341 7),(R (R Z4061 u56 56) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,Z997,(R Z2035 u56 56),Z3508⟩,⟨Z499,Z1194,Z2347,Z3721⟩,⟨Z702,Z1502,Z2680,Z3901⟩⟩,⟨⟨⟨Z141,(R Z4001 u93 93),Z141,Z141⟩,(R u50 Z879 50),(R u36 Z1819 36),Z3337⟩,⟨⟨(R u1 Z392 1),Z4086,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1050,Z2126,Z3568⟩,⟨Z541,Z1227,Z2395,Z3764⟩,⟨(R u71 Z742 71),(R u126 Z1544 126),(R u126 Z2793 126),Z3923⟩⟩,⟨⟨⟨Z247,Z4021,Z247,Z247⟩,(R Z916 u114 114),Z1905,Z3397⟩,⟨⟨Z452,Z4118,Z452,Z452⟩,Z1120,(R (R Z2195 u44 44) u59 59),Z3615⟩,⟨Z583,(R (R Z1311 u28 28) u58 58),(R (R Z2461 u44 44) u64 64),Z3817⟩,⟨Z773,Z1569,Z2910,(R Z3944 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3967,(R u65 Z32 65),(R u65 Z32 65)⟩,Z803,Z1652,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z320 71),(R Z4046 u56 56),(R u71 Z320 71),(R u71 Z320 71)⟩,Z966,(R u37 (R u7 Z1971 7) 37),Z3458⟩,⟨⟨Z481,(R Z4146 u127 127),Z481,Z481⟩,(R u71 Z1165 71),(R Z2274 u100 100),Z3690⟩,⟨Z659,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z2618 u52 52) u59 59),Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3986,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z843 65),(R u50 (R u36 Z1724 36) 50),Z3319⟩,⟨⟨Z360,Z4066,Z360,Z360⟩,Z1006,(R Z2058 u100 100),Z3514⟩,⟨Z512,Z1209,(R u126 Z2371 126),Z3735⟩,⟨(R u7 Z707 7),Z1508,(R (R Z2696 u100 100) u114 114),Z3905⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4007,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u50 Z884 50),(R (R u36 Z1840 36) u44 44),Z3351⟩,⟨⟨(R u65 Z415 65),Z4090,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1077,(R (R Z2141 u44 44) u58 58),Z3574⟩,⟨Z548,(R u57 Z1239 57),Z2415,Z3780⟩,⟨(R u71 Z749 71),Z1553,(R (R Z2802 u114 114) u117 117),Z3929⟩⟩,⟨⟨⟨Z267,Z4026,Z267,Z267⟩,Z922,(R u37 Z1909 37),Z3424⟩,⟨⟨Z456,(R Z4124 u56 56),Z456,Z456⟩,Z1127,(R Z2218 u105 105),Z3619⟩,⟨Z594,Z1331,Z2485,Z3823⟩,⟨Z777,Z1585,(R u57 Z2928 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3972,(R u1 Z38 1),(R u1 Z38 1)⟩,Z807,Z1656,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z328 71),(R Z4051 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,Z976,(R u101 (R u71 Z1997 71) 101),Z3479⟩,⟨⟨Z485,(R Z4152 u127 127),Z485,Z485⟩,(R u71 Z1174 71),(R Z2299 u61 61),Z3708⟩,⟨Z675,Z1461,Z2630,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3991,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z866,(R u50 Z1729 50),Z3325⟩,⟨⟨(R u71 Z366 71),Z4071,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1021 u92 92),(R u57 Z2070 57),Z3524⟩,⟨Z522,Z1217,(R Z2377 u109 109),Z3754⟩,⟨(R u7 Z716 7),Z1517,(R u37 Z2712 37),Z3909⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4012,(R u36 Z161 36),(R u36 Z161 36)⟩,Z901,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3384⟩,⟨⟨Z440,(R Z4096 u56 56),Z440,Z440⟩,Z1087,(R (R Z2164 u105 105) u122 122),Z3579⟩,⟨(R (R Z571 u28 28) u44 44),(R u57 Z1248 57),Z2437,Z3786⟩,⟨Z762,Z1559,(R Z2829 u56 56),(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z289,(R Z4031 u60 60),Z289,Z289⟩,Z932,(R u37 Z1913 37),Z3432⟩,⟨⟨Z460,(R Z4130 u127 127),Z460,Z460⟩,(R u7 Z1135 7),Z2250,Z3653⟩,⟨(R Z598 u92 92),(R (R (R Z1338 u89 89) u92 92) u122 122),(R u57 (R u50 Z2493 50) 57),Z3833⟩,⟨Z785,(R (R Z1605 u93 93) u127 127),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3960,(R u65 Z19 65),(R u65 Z19 65)⟩,Z795,(R (R Z1629 u28 28) u64 64),(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨(R Z296 u69 69),Z4037,(R Z296 u69 69),(R Z296 u69 69)⟩,Z945,(R u101 Z1937 101),Z3439⟩,⟨⟨Z472,(R Z4136 u56 56),Z472,Z472⟩,(R u7 Z1146 7),Z2259,Z3661⟩,⟨(R Z621 u5 5),(R (R Z1364 u28 28) u59 59),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3841⟩⟩,⟨⟨⟨Z61,(R Z3979 u127 127),Z61,Z61⟩,(R u1 Z814 1),(R u37 (R u1 Z1672 1) 37),(R u126 Z3306 126)⟩,⟨⟨Z334,(R Z4057 u93 93),Z334,Z334⟩,(R (R Z994 u28 28) u52 52),(R u36 Z2024 36),Z3503⟩,⟨⟨Z493,(R (R Z4164 u56 56) u127 127),Z493,Z493⟩,Z1184,Z2340,Z3716⟩,⟨Z697,(R Z1473 u61 61),(R Z2645 u123 123),Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3998 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z876,Z1791,Z3333⟩,⟨⟨Z386,(R Z4078 u127 127),Z386,Z386⟩,Z1032,Z2086,Z3563⟩,⟨Z535,Z1223,Z2389,Z3760⟩,⟨(R u71 Z736 71),(R u126 Z1541 126),(R u50 Z2760 50),Z3920⟩⟩,⟨⟨⟨Z184,(R Z4018 u93 93),Z184,Z184⟩,(R Z913 u114 114),(R u101 Z1889 101),Z3392⟩,⟨⟨Z447,Z4115,Z447,Z447⟩,Z1102,(R (R Z2191 u44 44) u59 59),Z3596⟩,⟨Z577,Z1288,(R Z2457 u44 44),Z3809⟩,⟨Z770,Z1565,Z2904,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3964 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,Z800,Z1634,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z314 7),Z4042,(R u7 Z314 7),(R u7 Z314 7)⟩,Z958,(R u101 Z1941 101),Z3449⟩,⟨⟨Z478,Z4142,Z478,Z478⟩,(R u71 Z1158 71),Z2268,Z3670⟩,⟨Z652,Z1384,Z2613,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3983 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z830 1),(R u101 (R u65 Z1698 65) 101),Z3310⟩,⟨⟨(R u7 Z342 7),(R (R Z4062 u60 60) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,Z999,Z2051,Z3509⟩,⟨Z500,Z1196,Z2366,Z3722⟩,⟨Z703,Z1503,Z2682,Z3902⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4002,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u50 Z880 50),(R u36 Z1822 36),Z3338⟩,⟨⟨(R u1 Z398 1),Z4087,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),Z2135,Z3569⟩,⟨Z545,Z1228,Z2401,Z3775⟩,⟨(R u71 Z745 71),(R u126 Z1545 126),(R u126 Z2794 126),Z3924⟩⟩,⟨⟨⟨Z261,Z4023,Z261,Z261⟩,Z917,(R u37 Z1906 37),Z3401⟩,⟨⟨Z453,Z4119,Z453,Z453⟩,Z1124,Z2205,Z3616⟩,⟨Z585,(R (R Z1312 u28 28) u58 58),Z2479,Z3820⟩,⟨Z774,Z1571,Z2911,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3969,(R u65 Z33 65),(R u65 Z33 65)⟩,Z804,(R Z1653 u92 92),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z321 71),(R Z4047 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,Z970,(R u37 (R u7 Z1973 7) 37),Z3463⟩,⟨⟨Z482,Z4148,Z482,Z482⟩,(R u71 Z1169 71),(R Z2275 u100 100),Z3696⟩,⟨Z665,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2619 u52 52) u59 59),Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3988,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z859 u89 89) u113 113),(R u50 (R u36 Z1726 36) 50),Z3321⟩,⟨⟨(R u71 Z362 71),Z4068,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1009,(R Z2059 u100 100),Z3515⟩,⟨Z514,Z1210,(R u126 Z2372 126),Z3737⟩,⟨(R u7 Z710 7),Z1511,(R u37 Z2703 37),Z3906⟩⟩,⟨⟨⟨Z158,Z4008,Z158,Z158⟩,Z891,(R (R u36 Z1841 36) u52 52),Z3357⟩,⟨⟨(R u65 Z418 65),Z4093,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1080,(R Z2142 u58 58),Z3575⟩,⟨(R Z568 u44 44),(R u57 Z1242 57),(R (R Z2432 u109 109) u127 127),Z3782⟩,⟨(R u71 Z751 71),Z1554,Z2806,Z3930⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4027,(R Z270 u5 5),(R Z270 u5 5)⟩,Z924,(R u37 Z1910 37),Z3425⟩,⟨⟨Z457,(R Z4125 u56 56),Z457,Z457⟩,Z1128,(R (R Z2219 u105 105) u123 123),Z3620⟩,⟨(R Z595 u92 92),(R (R Z1335 u89 89) u92 92),Z2486,Z3824⟩,⟨Z778,(R (R Z1601 u93 93) u127 127),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3973,(R u1 Z39 1),(R u1 Z39 1)⟩,Z808,(R Z1657 u92 92),(R u126 Z3302 126)⟩,⟨⟨(R u71 Z330 71),(R Z4052 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,Z982,(R u101 (R u71 Z1999 71) 101),Z3483⟩,⟨⟨Z486,(R Z4158 u56 56),Z486,Z486⟩,(R u71 Z1175 71),Z2329,Z3710⟩,⟨Z676,(R Z1469 u61 61),(R (R Z2641 u113 113) u123 123),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3992,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u50 Z868 50),(R u50 Z1732 50),Z3327⟩,⟨⟨(R u71 Z367 71),Z4072,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1022 u92 92),(R u57 Z2074 57),Z3528⟩,⟨Z523,Z1219,Z2382,Z3756⟩,⟨(R u7 Z719 7),Z1537,(R u37 Z2716 37),Z3910⟩⟩,⟨⟨⟨Z162,(R Z4013 u56 56),Z162,Z162⟩,Z902,(R u37 Z1874 37),Z3385⟩,⟨⟨Z441,(R Z4097 u60 60),Z441,Z441⟩,Z1089,(R (R Z2166 u105 105) u122 122),Z3589⟩,⟨(R (R Z572 u28 28) u44 44),(R u57 Z1250 57),Z2439,Z3787⟩,⟨Z764,Z1560,Z2839,(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z290,(R Z4033 u127 127),Z290,Z290⟩,Z935,Z1931,Z3433⟩,⟨⟨Z461,(R Z4131 u127 127),Z461,Z461⟩,(R u7 Z1137 7),Z2252,Z3654⟩,⟨Z599,(R (R Z1339 u89 89) u122 122),(R u57 (R u50 Z2497 50) 57),Z3835⟩,⟨Z787,Z1606,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3961,(R u65 Z21 65),(R u65 Z21 65)⟩,Z796,(R Z1630 u64 64),(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨(R Z298 u69 69),Z4039,(R Z298 u69 69),(R Z298 u69 69)⟩,Z947,(R u101 Z1938 101),Z3443⟩,⟨⟨Z473,(R Z4137 u60 60),Z473,Z473⟩,(R u7 Z1148 7),Z2261,Z3663⟩,⟨(R Z625 u5 5),(R (R Z1365 u28 28) u59 59),(R (R u50 Z2566 50) u58 58),Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3980,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z817 1),(R u37 (R u1 Z1677 1) 37),Z3307⟩,⟨⟨(R u7 Z339 7),(R Z4058 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z995 u28 28) u52 52),Z2026,Z3505⟩,⟨⟨Z496,(R (R Z4166 u60 60) u127 127),Z496,Z496⟩,Z1187,Z2342,Z3718⟩,⟨Z699,Z1500,(R (R Z2646 u113 113) u123 123),Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3999,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u50 Z877 50),(R Z1813 u100 100),Z3335⟩,⟨⟨Z387,Z4084,Z387,Z387⟩,Z1041,Z2117,Z3564⟩,⟨Z538,Z1225,Z2392,Z3762⟩,⟨(R u71 Z739 71),(R u126 Z1542 126),(R u50 Z2772 50),Z3921⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4019,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z914 u114 114),(R u101 Z1890 101),Z3394⟩,⟨⟨Z450,Z4116,Z450,Z450⟩,Z1115,(R (R Z2193 u44 44) u59 59),Z3613⟩,⟨Z579,(R Z1309 u28 28),(R (R Z2458 u44 44) u64 64),Z3810⟩,⟨Z771,Z1566,Z2906,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3965,(R u65 Z26 65),(R u65 Z26 65)⟩,Z801,Z1635,(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4043,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z961,Z1957,Z3452⟩,⟨⟨Z479,(R Z4143 u56 56),Z479,Z479⟩,(R u71 Z1161 71),(R Z2270 u100 100),Z3674⟩,⟨Z656,(R (R Z1388 u89 89) u92 92),(R (R Z2615 u52 52) u59 59),Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3984,(R u65 Z67 65),(R u65 Z67 65)⟩,Z833,Z1712,Z3317⟩,⟨⟨(R u7 Z343 7),(R (R Z4064 u93 93) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1000,Z2053,Z3510⟩,⟨Z503,Z1199,(R u126 Z2367 126),Z3724⟩,⟨Z704,Z1505,Z2691,Z3903⟩⟩,⟨⟨⟨Z155,Z4004,Z155,Z155⟩,(R u50 Z882 50),(R u36 Z1831 36),Z3339⟩,⟨⟨(R u1 Z402 1),Z4088,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z2138 u44 44) u58 58),Z3570⟩,⟨Z546,Z1229,Z2404,Z3776⟩,⟨(R u71 Z746 71),(R u126 Z1546 126),Z2795,Z3925⟩⟩,⟨⟨⟨Z262,Z4024,Z262,Z262⟩,Z919,(R u37 Z1907 37),Z3403⟩,⟨⟨Z454,Z4122,Z454,Z454⟩,Z1125,Z2214,Z3617⟩,⟨Z587,(R Z1313 u58 58),Z2482,Z3821⟩,⟨Z775,Z1572,(R u57 Z2926 57),Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3970,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z805,(R Z1654 u92 92),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z4049 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,Z971,(R u37 (R u7 Z1974 7) 37),Z3469⟩,⟨⟨Z483,(R Z4149 u56 56),Z483,Z483⟩,(R u71 Z1171 71),(R u37 Z2278 37),Z3701⟩,⟨Z668,(R (R Z1392 u92 92) u123 123),(R Z2620 u59 59),Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3989,(R u65 Z71 65),(R u65 Z71 65)⟩,Z864,(R u36 Z1727 36),Z3322⟩,⟨⟨(R u71 Z363 71),Z4069,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1017 u92 92),(R Z2060 u100 100),Z3519⟩,⟨Z515,Z1213,(R u126 Z2374 126),Z3752⟩,⟨(R u7 Z713 7),Z1512,(R u37 Z2706 37),(R Z3907 u93 93)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4009,(R u36 Z159 36),(R u36 Z159 36)⟩,Z892,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3373⟩,⟨⟨(R u65 Z424 65),Z4094,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1083,(R (R Z2143 u44 44) u58 58),Z3577⟩,⟨(R (R Z569 u28 28) u44 44),(R u57 Z1244 57),(R (R Z2434 u109 109) u127 127),Z3783⟩,⟨Z758,Z1556,Z2817,(R Z3931 u56 56)⟩⟩,⟨⟨⟨Z287,Z4029,Z287,Z287⟩,Z926,(R u37 Z1911 37),Z3427⟩,⟨⟨Z458,(R Z4126 u60 60),Z458,Z458⟩,Z1129,(R (R Z2220 u105 105) u123 123),Z3651⟩,⟨(R Z596 u92 92),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2487,Z3825⟩,⟨Z779,(R (R Z1602 u93 93) u127 127),(R (R Z3099 u122 122) u123 123),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3975,(R u1 Z40 1),(R u1 Z40 1)⟩,Z809,(R Z1658 u92 92),(R u126 Z3303 126)⟩,⟨⟨(R u71 Z331 71),(R Z4054 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z991 u28 28),(R u101 (R u71 Z2000 71) 101),Z3486⟩,⟨⟨Z488,(R Z4159 u60 60),Z488,Z488⟩,Z1177,Z2330,Z3712⟩,⟨Z678,(R Z1470 u61 61),(R (R Z2642 u113 113) u123 123),Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3994,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u50 Z871 50),(R (R Z1761 u100 100) u114 114),Z3328⟩,⟨⟨(R u71 Z368 71),Z4074,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1023,(R u57 Z2076 57),Z3534⟩,⟨Z525,Z1220,Z2383,Z3757⟩,⟨(R u7 Z722 7),Z1538,(R u37 Z2719 37),Z3912⟩⟩,⟨⟨⟨Z178,(R Z4014 u60 60),Z178,Z178⟩,Z904,(R u37 Z1883 37),Z3386⟩,⟨⟨Z443,(R Z4098 u60 60),Z443,Z443⟩,Z1098,(R (R Z2167 u105 105) u122 122),Z3591⟩,⟨Z573,(R u57 Z1251 57),Z2444,Z3789⟩,⟨Z765,Z1562,(R (R Z2856 u117 117) u127 127),(R Z3938 u127 127)⟩⟩,⟨⟨⟨Z291,(R Z4034 u93 93),Z291,Z291⟩,Z938,(R u101 Z1932 101),Z3434⟩,⟨⟨Z467,Z4132,Z467,Z467⟩,(R u7 Z1139 7),Z2253,Z3656⟩,⟨Z602,Z1341,(R u57 Z2503 57),Z3837⟩,⟨Z790,Z1614,(R (R Z3103 u92 92) u123 123),(R Z3956 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294978 ok2294978)
