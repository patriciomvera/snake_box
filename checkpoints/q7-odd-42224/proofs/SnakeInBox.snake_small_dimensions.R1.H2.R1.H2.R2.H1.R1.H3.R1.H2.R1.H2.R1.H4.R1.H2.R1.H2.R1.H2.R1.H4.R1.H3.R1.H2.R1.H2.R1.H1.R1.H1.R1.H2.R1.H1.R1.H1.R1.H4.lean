import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2467953 : Store4 := (node (node (node (node (node (lf 155653) (lf 1531963) (lf 9445746397716005191888) (lf 3457381)) (node (lf 1187857) (lf 98531217821735768159698950) (lf 139104127393965) (lf 14228185172)) (node (lf 981886983952629915) (lf 53331750395921) (lf 141304224751841) (lf 13087637548)) (node (lf 56628003282983) (lf 6376087635) (lf 3408183) (lf 14227767375))) (node (node (lf 1409392645) (lf 4228309023) (lf 1603340847750594628) (lf 3539313)) (node (lf 5570224147) (lf 8560226109437932765320) (lf 7449747505) (lf 100065759117336)) (node (lf 10805829787) (lf 51132995510293) (lf 3482023) (lf 13893025846)) (node (lf 58826892337187) (lf 105180088500219139439820828) (lf 3522881) (lf 125358553464916))) (node (node (lf 22541666164741) (lf 401441) (lf 136904835916005) (lf 3416479)) (node (lf 47832447000599) (lf 1925339) (lf 8121147447) (lf 100066027552796)) (node (lf 6509830169) (lf 12618104422856248573974) (lf 3211543) (lf 125356808634426)) (node (lf 1450033) (lf 139103053717661) (lf 3244363) (lf 136354877866086))) (node (node (lf 918828891648401540) (lf 55531042021381) (lf 7315742821) (lf 11274616839)) (node (lf 10330320810210796666888) (lf 15906611405) (lf 140754200363224) (lf 102265856147496)) (node (lf 1400995) (lf 136903762043033) (lf 3211559) (lf 15302418532)) (node (lf 3959840803) (lf 1008928926708908190) (lf 3359067) (lf 3959840803)))) (node (node (node (lf 9518817198302440767492) (lf 483357) (lf 9445746397715736690848) (lf 3424615)) (node (lf 5435957257) (lf 8486466157489704943750) (lf 7449960551) (lf 15033491552)) (node (lf 6241394717) (lf 5436416017) (lf 3162371) (lf 116559775957036)) (node (lf 88859811120685952352403462) (lf 1810651) (lf 3522871) (lf 15033172047))) (node (node (lf 13221601413) (lf 34638576148527) (lf 1892455) (lf 3252619)) (node (lf 46730922074131) (lf 647245) (lf 202317522141232) (lf 109961363914776)) (node (lf 14966579351) (lf 12544200348022960848916) (lf 3178765) (lf 125356540198966)) (node (lf 1053944579064422562) (lf 123709890977949) (lf 3227973) (lf 123159664394326))) (node (node (lf 40133852274697) (lf 581699) (lf 128108608430249) (lf 3539325)) (node (lf 84023517438318590189256710) (lf 6241787981) (lf 7986798679) (lf 109961632350236)) (node (lf 88521223381137) (lf 122060287959190) (lf 3375385) (lf 13422362691)) (node (lf 3288703017) (lf 9298167940976811278492) (lf 3211601) (lf 3288703017))) (node (node (lf 647199) (lf 125907840344261) (lf 59930565189677) (lf 12214255623)) (node (lf 1261025489527668744) (lf 663631) (lf 1925307) (lf 11274936360)) (node (lf 1417385) (lf 136903762026697) (lf 3326247) (lf 16644595832)) (node (lf 11437512784544503578662) (lf 53332690051105) (lf 3318163) (lf 11437512784544503578662)))) (node (node (node (lf 1204359) (lf 1024045) (lf 6778806307) (lf 3391851)) (node (lf 82209907429036952849055752) (lf 1477224663142154308) (lf 7449927727) (lf 15436144742)) (node (lf 120956816408716) (lf 5839167571) (lf 3252619) (lf 126455380754476)) (node (lf 26940786663433) (lf 53332555817045) (lf 3195197) (lf 15435874383))) (node (node (lf 188423) (lf 4228341791) (lf 13208400238163494748198) (lf 3449251)) (node (lf 46731190509573) (lf 1695949) (lf 974899) (lf 117657945423896)) (node (lf 6509830175) (lf 14497259716) (lf 3260687) (lf 12482797626)) (node (lf 11879686285) (lf 123709890928845) (lf 3342663) (lf 138552827412566))) (node (node (lf 79791760605864921497911300) (lf 1630403) (lf 7315742819) (lf 3441023)) (node (lf 118208171532435) (lf 7315497029) (lf 25233924214) (lf 117658213859356)) (node (lf 1008894837821472912) (lf 123709622509781) (lf 3490073) (lf 1695939)) (node (lf 401453) (lf 6510338139) (lf 3424597) (lf 401453))) (node (node (lf 1302673) (lf 125908377182341) (lf 8389501005) (lf 1597447)) (node (lf 972865490711134344) (lf 1712335) (lf 208915598770268) (lf 123156577386536)) (node (lf 1417349) (lf 123709622395033) (lf 3457321) (lf 13893173320)) (node (lf 104465886920854) (lf 1585320401457348640) (lf 3440993) (lf 104465886920854)))) (node (node (node (lf 873787397950718084) (lf 4228341815) (lf 59930162520133) (lf 3441009)) (node (lf 1204243) (lf 128107668906183) (lf 7449927727) (lf 16912539772)) (node (lf 6375612447) (lf 1744981) (lf 3326211) (lf 12214362166)) (node (lf 1333091880732508168) (lf 68725987057749) (lf 3408193) (lf 16912449615))) (node (node (lf 1237127) (lf 105015844192414) (lf 1071984270166769830) (lf 3187075)) (node (lf 17044108140563) (lf 1794255) (lf 1666396739890462770) (lf 136349643374616)) (node (lf 2214830097) (lf 52232641372183) (lf 3457297) (lf 13893058618)) (node (lf 4228243495) (lf 123709890863261) (lf 3457353) (lf 138553498501216))) (node (node (lf 95118293082253) (lf 55531042054213) (lf 13355938164705535475754) (lf 10200743943)) (node (lf 18143619768341) (lf 15906513101) (lf 3080313) (lf 136349911810076)) (node (lf 6644097059) (lf 136904298930391) (lf 3326235) (lf 14362894422)) (node (lf 401425) (lf 6376087639) (lf 3424599) (lf 401425))) (node (node (lf 1433735) (lf 1630279) (lf 139104127639781) (lf 1695751)) (node (lf 87421711769747) (lf 1712209) (lf 210014640652382) (lf 138549740404776)) (node (lf 1368103) (lf 9150593986187843141784) (lf 3522861) (lf 125357748158536)) (node (lf 1384601) (lf 141302345490641) (lf 3539297) (lf 1384601))))) (node (node (node (node (lf 286739) (lf 4228341811) (lf 8302034753247350751392) (lf 3506533)) (node (lf 5435957261) (lf 127008023060679) (lf 1067481769849749676) (lf 14362001415)) (node (lf 981886983952621714) (lf 5436448785) (lf 17249042680) (lf 109962706092076)) (node (lf 56628540153895) (lf 6376087579) (lf 3424567) (lf 14228774996))) (node (node (lf 4630683653) (lf 516151) (lf 195720318328900) (lf 3359091)) (node (lf 82814444134824463330082835) (lf 8560262138234951729288) (lf 7315529777) (lf 102264782405656)) (node (lf 10805829783) (lf 1531274456545771588) (lf 3547567) (lf 116560447045686)) (node (lf 58827831861283) (lf 105181121531399715726917660) (lf 3547567) (lf 126458065109076))) (node (node (lf 40133852209157) (lf 175926021586976) (lf 128108608659657) (lf 3441021)) (node (lf 47832446984211) (lf 1053962173398220994) (lf 974951) (lf 102265050841116)) (node (lf 6509830161) (lf 103367511432038389123694614) (lf 3227927) (lf 126456320278586)) (node (lf 3288719401) (lf 139103053652125) (lf 3260747) (lf 138553901154406))) (node (node (lf 139271) (lf 97926090784102505085681668) (lf 8389501035) (lf 11275395112)) (node (lf 1261025489527685140) (lf 14832738445) (lf 2072811) (lf 11274838056)) (node (lf 1384611) (lf 123709622493385) (lf 3227943) (lf 15435874371)) (node (lf 11289668611578869858322) (lf 1004422578034032798) (lf 3178845) (lf 11289668611578869858322)))) (node (node (node (lf 1106053) (lf 1024059) (lf 9445746396616225063072) (lf 3457383)) (node (lf 3288604689) (lf 1646665) (lf 909419) (lf 15301640199)) (node (lf 87971467575436) (lf 6510223377) (lf 3187075) (lf 117659287601196)) (node (lf 127005875364007) (lf 14832853147) (lf 3359035) (lf 15034081376))) (node (node (lf 1613957) (lf 34638576148511) (lf 61029808136231) (lf 3375481)) (node (lf 46731190509587) (lf 745551) (lf 202317387923504) (lf 10201194520)) (node (lf 1318945) (lf 1531274456545656852) (lf 3162383) (lf 126456051843126)) (node (lf 1417261) (lf 139103053766869) (lf 3211591) (lf 125358687682646))) (node (node (lf 40134926016521) (lf 680003) (lf 136904835899593) (lf 3359103)) (node (lf 84023517546408279781031942) (lf 7315529805) (lf 7986798647) (lf 10469629980)) (node (lf 123705863938201) (lf 118761685827734) (lf 3408153) (lf 13423370312)) (node (lf 26941055115281) (lf 9298154428528259072156) (lf 3244369) (lf 26941055115281))) (node (node (lf 647215) (lf 125908377215173) (lf 8389501029) (lf 12214919222)) (node (lf 10805780631) (lf 647239) (lf 1794235) (lf 13892911144)) (node (lf 15369347241) (lf 119311307448473) (lf 3375401) (lf 16912449603)) (node (lf 11437512784544503578646) (lf 53332689952801) (lf 3342687) (lf 11437512784544503578646)))) (node (node (node (lf 1335431) (lf 1024029) (lf 7181492323) (lf 3285391)) (node (lf 10805715085) (lf 1477220814650114056) (lf 909359) (lf 16643981319)) (node (lf 120957017759884) (lf 6107603027) (lf 3260675) (lf 136350985551916)) (node (lf 1333091880732508168) (lf 68725987057755) (lf 3277117) (lf 15436734566))) (node (node (lf 319495) (lf 4228309039) (lf 13208400242012120989734) (lf 3473785)) (node (lf 10182728842672787832836) (lf 1679555) (lf 811091) (lf 123155503644696)) (node (lf 18143888220177) (lf 14765695172) (lf 3293455) (lf 13087752250)) (node (lf 1062946280693907596) (lf 139103322218709) (lf 3375433) (lf 125359358771296))) (node (node (lf 6198790635083801870468) (lf 1613893) (lf 7315742763) (lf 3473791)) (node (lf 118209782145171) (lf 7315628109) (lf 25233924214) (lf 123155772080156)) (node (lf 1335331) (lf 119311441764553) (lf 3522841) (lf 14227767363)) (node (lf 3288670225) (lf 6510338135) (lf 3473749) (lf 3288670225))) (node (node (lf 1433745) (lf 7822338331541218279556) (lf 8389500973) (lf 1105987)) (node (lf 1269787) (lf 1695943) (lf 17249050861) (lf 125355600674856)) (node (lf 1876141) (lf 136904298930329) (lf 3522857) (lf 116561655005256)) (node (lf 1499305) (lf 1585320401457250336) (lf 3473761) (lf 1499305)))) (node (node (node (lf 1089541) (lf 4228341807) (lf 1603340847750594628) (lf 3457393)) (node (lf 1543675923) (lf 128107668906181) (lf 131407344681134) (lf 85772107743256)) (node (lf 4228112407) (lf 51132995625029) (lf 3350935) (lf 13087719478)) (node (lf 162730942472200) (lf 53332555767837) (lf 3440961) (lf 16913129596))) (node (node (lf 1368199) (lf 105015844126878) (lf 127558852591782) (lf 3219847)) (node (lf 30238247673875) (lf 1925327) (lf 991351) (lf 138548666662936)) (node (lf 6509830173) (lf 12618104422856248672326) (lf 3490067) (lf 116560715481146)) (node (lf 7449468967) (lf 139103322218653) (lf 3490121) (lf 126459138850916))) (node (node (lf 95118293049477) (lf 46734143692805) (lf 16040960235) (lf 10201653272)) (node (lf 13745439023113) (lf 14832738501) (lf 17249018089) (lf 138548935098396)) (node (lf 6644129827) (lf 123709622509721) (lf 3440927) (lf 15033172035)) (node (lf 3959873587) (lf 6376087583) (lf 3473751) (lf 3959873587))) (node (node (lf 1433759) (lf 56630687899719) (lf 139104127639725) (lf 1105999)) (node (lf 102814874558611) (lf 53331750395977) (lf 210014640652350) (lf 100067101294636)) (node (lf 30239321546787) (lf 1794139) (lf 3227955) (lf 126457259802696)) (node (lf 2039977) (lf 141302345490593) (lf 3375461) (lf 2039977))))) (node (node (node (node (lf 548883) (lf 11584834533905444192282) (lf 9445746397716005191840) (lf 3539301)) (node (lf 2214731785) (lf 7896134315035445444742) (lf 1135037413930401964) (lf 14362402902)) (node (lf 1286173) (lf 6510223433) (lf 17249042656) (lf 11543371820)) (node (lf 88859811084653856798556166) (lf 12765570287955625000986) (lf 3473719) (lf 14362001487))) (node (node (lf 1122437) (lf 516143) (lf 15638241477) (lf 3391859)) (node (lf 10403111059) (lf 8560262142083443769480) (lf 202317522370640) (lf 10201096216)) (node (lf 10671579287) (lf 1531274456545771540) (lf 3178761) (lf 117659958689846)) (node (lf 10994520702001000833058) (lf 123709890978005) (lf 3178821) (lf 136353669906516))) (node (node (lf 40134925950981) (lf 1597507) (lf 128108608659625) (lf 3473789)) (node (lf 47832447049751) (lf 1679437) (lf 974935) (lf 10469531676)) (node (lf 87046200935750735069642768) (lf 122060287959238) (lf 3277079) (lf 136351925076026)) (node (lf 3288719401) (lf 9298167940976811344076) (lf 3342667) (lf 138555109113976))) (node (node (lf 253969) (lf 97926681079912863791333380) (lf 7315742765) (lf 11543085063)) (node (lf 1261021641035644936) (lf 15906480269) (lf 2072795) (lf 13087604776)) (node (lf 1417379) (lf 136904298930389) (lf 3260711) (lf 15436636262)) (node (lf 1499191) (lf 1843297) (lf 3277149) (lf 1499191)))) (node (node (node (lf 1204357) (lf 8389091373) (lf 6913040483) (lf 3539303)) (node (lf 5436088337) (lf 44535120453641) (lf 7449960495) (lf 15301927012)) (node (lf 120957017759898) (lf 101553310987325458780586000) (lf 3195139) (lf 123156845821996)) (node (lf 6715398561535624495238) (lf 14967070875) (lf 3391803) (lf 15301640271))) (node (node (lf 1105927) (lf 4228341815) (lf 13208400242012121219142) (lf 3408249)) (node (lf 46731190542357) (lf 876623) (lf 974947) (lf 13892780056)) (node (lf 2214846493) (lf 120960776315076) (lf 3211535) (lf 136351656640566)) (node (lf 7315267629) (lf 121510733455517) (lf 3227975) (lf 126458199326806))) (node (node (lf 40134926082057) (lf 811075) (lf 1117020815994978472) (lf 3383707)) (node (lf 118207768879251) (lf 5436448781) (lf 7986667575) (lf 13892812828)) (node (lf 123705863938193) (lf 999917878962077846) (lf 3424537) (lf 1695811)) (node (lf 3288703017) (lf 1826911) (lf 3342673) (lf 3288703017))) (node (node (lf 9961593105864873607174) (lf 117111478853765) (lf 7315693645) (lf 12482723847)) (node (lf 14563877015) (lf 778319) (lf 2072701) (lf 116559507521576)) (node (lf 1384581) (lf 136903762026649) (lf 3408169) (lf 16913031292)) (node (lf 11437512780695877238806) (lf 53332555735073) (lf 3375457) (lf 11437512780695877238806)))) (node (node (node (lf 1597587) (lf 1423205655862673436) (lf 7181459491) (lf 3375473)) (node (lf 14026940553) (lf 1477224663142154248) (lf 7449960551) (lf 16644104312)) (node (lf 2214846487) (lf 5704933395) (lf 3285391) (lf 138550008840236)) (node (lf 162730942472230) (lf 68725718605909) (lf 3350935) (lf 16643981391))) (node (node (lf 581639) (lf 4228309023) (lf 130857454854342) (lf 3506553)) (node (lf 10182981046450943836164) (lf 1794253) (lf 811059) (lf 125354526933016)) (node (lf 2214830105) (lf 120960776315076) (lf 3326223) (lf 109963645616186)) (node (lf 1433647) (lf 123709890928797) (lf 3408201) (lf 126458870415456))) (node (node (lf 1155085) (lf 46734412161093) (lf 7449960547) (lf 3506559)) (node (lf 6715326495144419672198) (lf 14027432133) (lf 25233924214) (lf 125354795368476)) (node (lf 2886000675) (lf 136903762043093) (lf 3195163) (lf 14228676692)) (node (lf 401449) (lf 53332690001951) (lf 3359063) (lf 401449))) (node (node (lf 1695889) (lf 8412634141899923931268) (lf 7315497005) (lf 1597575)) (node (lf 10404224882845128286226) (lf 1827023) (lf 140754468831452) (lf 126455112319016)) (node (lf 1876101) (lf 136903761928345) (lf 3195179) (lf 117661166649416)) (node (lf 1499289) (lf 1585320401323032608) (lf 3490145) (lf 1499289)))) (node (node (node (lf 1409359877) (lf 4228341791) (lf 195720318328930) (lf 3482023)) (node (lf 1812127763) (lf 8560262142083443769540) (lf 7449976913) (lf 92369177608216)) (node (lf 6375596055) (lf 51132995624981) (lf 3416479) (lf 109963377180726)) (node (lf 1908905) (lf 68725987057693) (lf 3473729) (lf 117661971955796))) (node (node (lf 1630343) (lf 516145) (lf 1071984270166769830) (lf 3375485)) (node (lf 47830433718291) (lf 1794243) (lf 8121147495) (lf 92369446043676)) (node (lf 2214797329) (lf 12618104422856248672278) (lf 3227925) (lf 117660227125306)) (node (lf 16040452263) (lf 139103053717709) (lf 3162443) (lf 136354743648356))) (node (node (lf 112710479093893) (lf 55530236715013) (lf 1941739) (lf 10469212167)) (node (lf 18143619768329) (lf 15906480325) (lf 17249018073) (lf 94569274638376)) (node (lf 10699552943005631823907) (lf 136903762043081) (lf 3178785) (lf 15033983072)) (node (lf 3691405347) (lf 6376054815) (lf 3490135) (lf 3691405347))) (node (node (lf 1695903) (lf 98530627489893313900199942) (lf 139104127590605) (lf 1695879)) (node (lf 120407060603027) (lf 5436448841) (lf 210014640521278) (lf 102266124582956)) (node (lf 56627600613411) (lf 6376104027) (lf 3309875) (lf 136352864600136)) (node (lf 2039961) (lf 141302345441441) (lf 3391845) (lf 2039961))))) (node (node (node (node (lf 548899) (lf 483373) (lf 9445746397716005126304) (lf 3359079)) (node (lf 3288473609) (lf 8486430125394151096454) (lf 1957999) (lf 15033171975)) (node (lf 2214830101) (lf 53331750363153) (lf 17249009888) (lf 13892943916)) (node (lf 88859811120685952419553286) (lf 14967087323) (lf 3506487) (lf 14362992726))) (node (node (lf 1155205) (lf 516127) (lf 129757943210180) (lf 3424627)) (node (lf 10335994003) (lf 8560262142083443753096) (lf 202317522370608) (lf 13087473688)) (node (lf 14966579355) (lf 1531270608053633044) (lf 3227913) (lf 123157516910646)) (node (lf 10994736874783114616866) (lf 139103322218715) (lf 3195205) (lf 138552693194836))) (node (node (lf 22541666230281) (lf 565315) (lf 136904835915977) (lf 3506557)) (node (lf 84022336846697872777953286) (lf 5436448837) (lf 974903) (lf 13087506460)) (node (lf 123705863954589) (lf 999917878962077846) (lf 3326231) (lf 138550948364346)) (node (lf 401455) (lf 8265136760400524181660) (lf 3178833) (lf 401455))) (node (node (lf 647185) (lf 117111747322053) (lf 68726792478821) (lf 11543830572)) (node (lf 1261025489527685128) (lf 1695823) (lf 2072763) (lf 109962437656616)) (node (lf 1876131) (lf 123709622493337) (lf 3309863) (lf 16643981379)) (node (lf 11437260579116744491030) (lf 53332690051153) (lf 3277151) (lf 11437260579116744491030)))) (node (node (node (lf 1597573) (lf 368669) (lf 7181475939) (lf 3359083)) (node (lf 5436219409) (lf 44535120437257) (lf 909415) (lf 15435874311)) (node (lf 990879889489084556) (lf 941365585509941392) (lf 3227907) (lf 125355869110316)) (node (lf 1384489) (lf 1810525) (lf 3522875) (lf 15302516836))) (node (node (lf 73735) (lf 4228341807) (lf 13208400242012121219110) (lf 3424633)) (node (lf 46730922074117) (lf 12175328519692063703106) (lf 974931) (lf 116558433779736)) (node (lf 2214846489) (lf 14765719765) (lf 3244303) (lf 138550679928886)) (node (lf 11068532859376786292748) (lf 139103053766813) (lf 3260743) (lf 136353804124246))) (node (node (lf 79791760533807327459983364) (lf 1614019) (lf 7449976939) (lf 3408255)) (node (lf 100615985488019) (lf 6241755205) (lf 2039929) (lf 116558702215196)) (node (lf 725166411895472272) (lf 122060220711062) (lf 3473689) (lf 1597519)) (node (lf 3288702993) (lf 53332690034775) (lf 3391829) (lf 3288702993))) (node (node (lf 1187975) (lf 125908377247941) (lf 7315693613) (lf 12483354682)) (node (lf 14563942553) (lf 909391) (lf 8389501021) (lf 117659019165736)) (node (lf 1876137) (lf 136904298930377) (lf 3424553) (lf 13422420040)) (node (lf 11437512784544503480342) (lf 1585320401457348688) (lf 3408225) (lf 11437512784544503480342)))) (node (node (node (lf 1597603) (lf 1564735) (lf 1876069) (lf 3408241)) (node (lf 14027071633) (lf 1477224663142137864) (lf 7449960495) (lf 16912449543)) (node (lf 4228128799) (lf 6107619411) (lf 3293443) (lf 102266795671606)) (node (lf 162730472685576) (lf 53332555767885) (lf 3375425) (lf 16644694136))) (node (node (lf 1122439) (lf 105015844192430) (lf 130857454854310) (lf 3539321)) (node (lf 1237015) (lf 1925325) (lf 679987) (lf 126454038577176)) (node (lf 53328528777241) (lf 1761367) (lf 3375377) (lf 12482895930)) (node (lf 7449485359) (lf 139103322218701) (lf 3424585) (lf 136354475212896))) (node (node (lf 9887797112474236461060) (lf 55530505183301) (lf 7449960491) (lf 3539327)) (node (lf 1253401) (lf 14832771277) (lf 25233924214) (lf 126454307012636)) (node (lf 3422871587) (lf 119311441764505) (lf 3277083) (lf 14362001475)) (node (lf 3288670225) (lf 6510338079) (lf 3408215) (lf 3288670225))) (node (node (lf 1302663) (lf 8412670172895966150788) (lf 68726792429645) (lf 13422878792)) (node (lf 10404368998033204142098) (lf 1958095) (lf 7449862207) (lf 136350717116456)) (node (lf 1026915284316078212) (lf 9150593986187843240136) (lf 3309867) (lf 123158724870216)) (node (lf 2039991) (lf 141302345490653) (lf 3514795) (lf 2039991)))) (node (node (node (lf 4630585349) (lf 516155) (lf 195719848542276) (lf 3506545)) (node (lf 3422740499) (lf 7969930299079227113608) (lf 7449976881) (lf 94568200896536)) (node (lf 86441664369572614550798358) (lf 46734814781461) (lf 3449251) (lf 12214460470)) (node (lf 1400875) (lf 68725718556749) (lf 3506497) (lf 123159530176596))) (node (node (lf 1122313) (lf 516129) (lf 130857387475110) (lf 3391869)) (node (lf 30238650343447) (lf 1925315) (lf 8121147479) (lf 94568469331996)) (node (lf 53328528744465) (lf 12618104419007622332438) (lf 3277077) (lf 123157785346106)) (node (lf 8781505959783715651750) (lf 121510330736797) (lf 3195211) (lf 138553766936676))) (node (node (lf 112711552966797) (lf 55531042086981) (lf 1941613) (lf 10470088732)) (node (lf 18143619751945) (lf 13758931085) (lf 16712016089) (lf 100066832859176)) (node (lf 1368227) (lf 119311441666201) (lf 3457315) (lf 15301640259)) (node (lf 3691405331) (lf 105784551419033653416149022) (lf 3539287) (lf 3691405331))) (node (node (lf 927837191354318982) (lf 98531217785703672605851654) (lf 139104127590573) (lf 14227767303)) (node (lf 120409073885339) (lf 6510223437) (lf 210014103650366) (lf 11543273516)) (node (lf 30239724216359) (lf 6241869851) (lf 3359031) (lf 138551887888456)) (node (lf 136351657033880) (lf 141302345375905) (lf 3424613) (lf 136351657033880))))))
set_option maxRecDepth 524288 in
private def p2467953 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x57630e815c81231874048455f8c3a186a2adc61d0c1514ee30e85b888b3193422c43858c9a0e1225cc627097114e631284b888b3183c22c45378c2211621c2c5e10709078e2be81e28a6715ec0f1415d8abe057208fc55b023d028e29d80a2812314e4048452f8a6e0242036c53300d914ae295806c8a2f14bc03640098a2e0022289c5130011146628c8008915700c44554221899a0882292c02f0a4923961ae883090b7076c42d418980660622063c031018d06160198184830f00cc0c34265848e09921efc2ed07bd098e123826280a300bc028404f805e013a140c035050109fe01a827e84fb00d413e430d85d20c32065c0310195032601880c884e7093c1394053806e014a187c2f1061d035601c80d4831b00ec0c643e185ea0f8213ac24f04e9126e17b849a87c70bd41f1428984a20a22142c25105090a1e1288286824f0bd409347fb80721fea46ac2f505e22352471c48f11c3103421748df869e1e1a46ec2830869236e18880c1067923662a285318a6201b2434c00910d2150246bc2830e791436286800891ab100c3c547dd84b20a4a311c3990c4518fe31987dd0845163e2d1858e8b1719342c546238c7e13c211cc64d0c4508de11c807b046d234e27e88d1900618aa467c3cd068922e639c88b88fab21743ea84f0919b0f741ec881091970c7c191455d8aba01b2464c487087d157629586390ab9231e17a82f108110d36141834c8a63184c2984339867210c2462c73f07a61cf213bc24f04ed176618885d909a90c7e259831f083d230e066834891830c44192443d807600f421e48bf895e0c9245ec311067d22ee18284aa917319bc03f48b7816e0f341a443cf81f6043218bc317079e0cea40fc64309e1052602c81490225142631c8509001116a631485a88c5f18bc31886188a4f18a429345d9903e0c8a28fc3f10a3e176245ac35906911716303856a855f171415748b3881a21c4449841c91630d4c4234839860e0a5231fc8390c7d209e18284d9104e18ba457c31104b20c9c2e9841a915b0e6419247e58fca154a455c0bf01761442454c4b70649229e2ea856a8aa7030426681ea8a9b18c42a645238a46154a296c52d00d9229613d88a3881a10b241ac44709c115c641a85708a4314842b848a180da171c31c852a913f01cc0b0489d85b20b5c27a489b897e0c4426b881f064915be318856e913320241fa489783361f7e12187df0add22561828141052e090c2fec7df0b6d173e18283f48a3b173c28e862d09ae12b4257841f0ba60c9a2e0c5c1055d173e2e785fd111d152e2a585ce912720a42b6489184b2108a092c14101c502960528124911f107c2598326911b09641954137826e2222445c44b09c1222602680e8910f017c0894885897a135a441c2e50225170e2f28515855e14542e1422982fe08a40f4488184ce0d4c1964125824a040a43fc04d09b221ec072487d89b2038c43dc6350aa317dc2a84879860a0a5243bc283088610ea43ac4cb030607a2439c031006607b2438c1830329065e0c1819690df0ecc1b283348bab19342ea45bd84ce0cb2285c50b0b7a0aba436c48f07a613fa435c40d083921a631d850c90cf131c111848f0f9d2196043808504850e3622784550835049e093838d07c1218e188833c90c30a4c044829090bf12c427e485d897613522e8c6310ba1216e263822d03d520ee41d86bc90b309ac2134857891e1292429c21110a5215607d80a690a705a434f45bf8b7e0aba428c4e70d45213e1038746909b1ee4425c2110e192126273872e908f0f04197484587a613f2421c4e70d85210610886f8907f130426a483d900618f241dc20909ce1b8241cc51d0c5a135241bc4e70d7516be30985ae906b14843194833841e1c32418c283069520be3e984d28c03103420f45d38c0218742e9482d8c2e12aa3e9c7d30bf920ae25584230c2e20a632085fc904f0fd428fc51f0be1209618883268fc31f8412145a18a3e18bc26941a9848606a42d04823850610ea2aac63b0aa920862a085758c7615d240fc7d90c591d563aa8018903b0dd41b587a490371a043c1807e8bff18c42ff47338e6619bc00c481986ea0d7c3d745658c26159240bc44109c1205640185ec90271f8c2b5457f845a13f22a4c57f0c9a1522244c489102301b4157852d0c7616fa160c2c10791203e1298330901b0ed4197480b87660cba404c59f0beb17dc2fa48078fd2185a3f5c8030c29192e3f5864a8feb16843fa84fc8c1318c430445898a461622402c39b02760fc2401c64d0c9520060ea82428fff182431886508ffb18c43174445888a10da3fdc125014a03523fcc48f094d1fde1e983f08feb148c32b47f38ca2160e31885828fe319443f7c6310bb11fb60a082428fd719342cb454b8c82152a311c6230971149603680510a5618e42924535871e13c228dc5b1073b01b428d853483670e741f841a989ae148c31b4161836605840d447e98c8218fa3f3c5fb0c0f193430347e58b2e1f8e326857e8fc318bc3efc6310b351446004806d0a1a18ec296450f8012144428747dd8c3a18023edc5230b411f6632085ce8faf0024157850f0c5217023eac63f0fa7190431647d1829a051c03f42bf857e00623e7c183085e12d40f447cd899a0f56060833e844303141ea82210f970cf425b81ea8f931d143e3c2070e25) (ReplayFast.packedGroup 6 0x16ce09e80d90eba14c4344825b0bce0a4c2d985b510061f6427e832b06fa0f7a3a7c5970b36167c401854d0b6e17d427d84fd090e0f343a7814106921eb447c8437088e1dd23aac2ff10211d3e28083490f51120e3cf879d0f4605040ea88e504861dcc2cb859b009a200c2db84fd10f20f3413c834680f713d427184e508be12043a7867d00f6120a3a7c21903b60bd417882f3080e07543c581410486165c3f1885b0aa602dc46f407b898e086400a801703aa1d3c12884c703b6216c2a9887503d202dc307860b02f20d641a7843f07c201ec24d44838432076c24182f505e623541a2814103aa1e1c3f282428907131c10c8015002e0754241874f8b0a1f8c2c1855f0b2e1944255824309fa0be40a083cd080e0062241c1db0aa61d3a09bc2e509061b0c39c873b0d4604d405681370cfa140439f839b0446075412185970b32166c2cf87e30fb215342fa88a90ea9120e45f84830a0208640ed871b04121b4c0a081d50486165c2cd859f0fc615342db85f50aa621d442d88f90da21b5c05b88e50d91120e1728483026e19f627a84e309ca1204007448384121b32172c2e50d02009c08942e58d020b94158807500c2044a172c2e509061bf439d86a30446072444185010e7e050426382430b2e166c2cf87e30c0e200c2a685b70bea219c47c87430e6a0d7433e88c510bd220e27a84e309ca220c3b24483890623c6103869e89070b9410c84830a0223c42cb859b0b3e1f8c2a685b70bea23dc103870311d21c3447ec14111f1120e10c84f509c6139426384830fc6160c2cb8651040e13f41e6866705b2101c4784667802a005c2ee44838432076c2a982070e121c2c1ac870d02820d7447887030b36167c2a685b70bea23e2172c48305ca199c103866e89071a7c10386a285cb0b9428084830dfa1cec39f81c90282131c11188fb8486165c2cd859f0fc6181c401854d0b6e17d4433874311f21cd4223867d10be13ec462848711b919f62a981eb0cfa1cf247cc04d060a222414b832107e923de10c81db10ea154c42d80b7040e1c2c47287108907086447885970fc6120a47ac45f095523c6103870d11df050440044838432076c42d8553016e120c47748ed809a075444888930335120e1a4812702190b960f284f509c6131c11188f105ca1bf439a81c9009a23b439e84830b0a14840cd4483818213d40f781830e86205c24148ed91da23ce3fd810c91e3222c241c88309050b9611184c703ca23c43f185830b2e194427e83cd080a0b9447983d3040e1c32479c70b0f5207243f642e589ea0d241a287fb050e043c40b82e5090523c60ed82230aa6216c05b88ed11df081c38548ed89ea0d2c1a48287102e120c16c82e50816049c08748eb8e7623a6103870891cf13d427184e509021b1a3aec22d098e076c42d874b8d4e07a209bc13711ce1d2c36d82090e8d1d2e3a584dd0ed11d2e26e82090eb904de3a5813711cf1d1446dc2090db104de09b86a3117f082434d476d89ea138c27284810ec3005c14fc0150c3504de3b086c30e8e02b409a87690a021cfc1cd822303aa090c2cb85990b36167c3f186070fb215342fa8867065604dc07483f507e21d0c1298735007e0be44628283053d1da627a84e309ca12043b2c017002a1cca3b0c1db0432082436d875d0a021b4c0a084c703aa090c2cb859b0fc6200c2db855310ea216c27e86d10dae02dc1e688e5068e1b2413c87008ebb13d427184e509021d6600b80150bed1d5605680e901c60104023875507360fd419582e9048e1a9c45f81e88eab1d6c3c486a70cf51d46270874f0f86111c3bf474f89ea138c272848110b6005c00a80b70c1e09441a5474b8e761c6e10486ce8e03013443c4631802e18c2372c2090d791a9e0bf86a68d8f005c00a86128d4f05ec455468985d6146c14046818d021afc10386c28d03082410786fc8cfb02dc472467b898e07a233ac6e90dc61442338c4631021197e274801687130e241df864d89d20052320c2df06650b8617082dd066518ee20882388c7311ac3794631802a1892314c24f0665189e26688da80331a2400c461d8d32187230dc65b0c35184e34a86128c2319ac30846258d021d52307c6850c1d182e348860a8bef197c2fb45e98d1a17a22f0c6630bc1177633385dc8b7f19dc2df42c38cfa0b0a2dcc67b0b711656016859484a300f412842458ce60912144c2f305110a161798284850f0bcc14345bb8cfa16ea140c2eb050109fe175827e84fb0bac13e428184920a0213fc24904fd09f6124827c858719d41614017802e0b0a007c00f0585005600a82c280331d7400c461d8eda006230dc6a70031184e3b480188c231c6c00c460f8eb20062305c765003117de36380188bd31d8400c45e18dca00622eec701003116fe3a580188b771d4400c45b98e9e00622cac67100310af615e801884a3094400c4245848a0062159c2b30031093e12780188a33165428c45698b2a15a22acc5950ab1151e2ca854680db17a403640098bd20022289c6130a2514ce31485328ac718a42b145438c52150a29ec6290a7916b631485ac8b4f18ec2df450d8c7614322d1c63b0b4d164631d85908a5718e429545738b4615ca2bcc5a30af112e631884b88b6f18c42db45398c8214e229bc6410a6d1636320858c814717dc051457d8bee17722bdc5f70b75)) (q (ReplayFast.packedGroup 6 0x2542045c4bb09aa18dc291804701d2022c2b9819a928b13f44a783de926b092c1238326926303a40208889120e14ac2d2852d0fc6252c3ae8935113624c441242978886063205ec4d50c5a1f6448f862b128218dc29189070c6a15ec2968517129214342d6804d10fe0c1414b8295062a02f412a8281128a08e24adc04712b304f40744957928e2464071495583a604f41214953825e047407149519286133c4a6822f091614b429885a70bce0f7c44d82cf1049253e189837d064925361f285069297247c49b438586260e441e8838490d30c4418a88690195246608e8918929314ac29685a50a1a0c541928327059e09924a3c117023213f24a2c4130b4d250e17782ed09f12506125824d047124f60f0893c926b038c074891f0b66010429685310b4624dc2a28935019524fe1eb8918927b104418f823890e712ac25382ff10e508be117893b892613ea49bc923126e223a49cc923084624de12f85a6926b0c54192832712630e5c132405980b21b8449886f8926713d427184e51252120410386dc92531bac4944931841224be35e82070dba1bac086811302ca017c02d85e101fa138c00a492d90b6152409244b989721942495c21f09f924a60078017002a1782087c21f0fe9016602c810f0f8a236e0fb872e821f043c46d4927891e130c27c492587e6128427f492388c22486207841c923f0c4c1c88324923b12a41f584fe9237122c23084a6923308c427e426984d2110c21348db8e8a1f1c3a2890f11b5245e0bc8194922b13143d74913832a05e421b49118fd6129a487c79709c6139444386c6921b1d140b987c6821f016408781f70e4518c600786308ff313d422f87f8921705e405b81f0921310fc3c94759801e1d62483c031005e0392482c2791207121c21a48fd90061fd2473c225044e145a087c8e700b223f2052c0a5021d23f647c81f711f9240610f884491ff050409a86d291fb13d427184e511f6120410386fa91f71c8400b800f002a1842479c1d5028223cc12148e780b2239c47cc1f70e2d239e02c88e68c3f17d430f48f7815a0e6c19248e790f207dc47348f38b3e17d42cd85b70a9a23f2473c1d50a021c9c0a0821f0486165c2cd859f100615342db85f50fea23e4395871d11ce211439248e7888e0a0c24dc4e3037b10d421d81bd093523960ca88df82f210ea0c6c28310ee057e21a81bd02be063246ac4f90fe20cea415c1cd08de0c1441548a987220e5c157489585f2101a445c8290c2e1fe2441c30705f616d243cc1f70d4121ce24585a6908b131442247f58986123c27d47e58a2e16b413f476d8996060c20684308ed30d74445476584b2223a3a8c00f0ec91d3e22384368d8f003c36346678f2e19f4473457780da14c42bb8557034e03dc10245b587a20f5c40845b3808e04fc074458d809a066a2a7c0e901c6011c4554483801e199a229c3150649016602c81e503fd01ee39c845280b301ec3a38059026f081c38a405980b20e0a04ec44701230d74270405989061e9c09b821903b61aec3cc876b0d2e027402c85530f620d741ac877f01221ee2172c04d03aa2252048c141009a08640ed84c710b60b940f4824302fe05ec2cd859d0a9a03a4057811311560154183809080b31aec3d385870afa153c3dc835906de1ec431383cd080e044c02c805f061d153e3f18597043223bc35d409d826e08640ed86bb0f361e643b58697013a154c43a87510f86013440b87bf04b2075444a87b9080a0f3410c81db10ea154c263885b03d205fc2a787f5048502762c186510432131c04e84fd0f720f342024137826e0e0e10486da826f13740d586bb026e08640ed88750f86154c3d887990ed61a5c263885b03d202dc0bf88e50efe01341c181d5112e153e02680bf098e08642d9438387ca1412172c04d03b6086426381e902fe216c05f88750aa6074c3ae8689015e153a09bc5830ca21f8c2cb85870afa161429d85210b02163410c86bb0f321dac34b84c709f613f41e6809d0f72100c17c81d50926123c2458243025e04f40368531073a15dc2f385b107060f7c157831101820cfc13f804d04aa0a5a04ec5830ca2131c10c84fd079a07941e9874f0f6101ee172813700f61ce439d86a3013a114e33e8768813b140439f8141098e088c0ea88fa80f701ec35786ad05fa1374263821903ca02742c1865111e616d204ec1d5098e140435986ab0cb21a9410c81db035621d442d81e90d6e02dc0bf817b0b6a195c32a86530fb6163c2bd857d0abe090c0a1813100da14c41ce85170aee15142d8809d0622030c1e9850f067609fc182804504b60a5a04ec0b70d620324472809d0d52081418281a708a612aa2dac5010d6613f41e683d306921ac217ec67d0ed901ee17e807a8907016c08942fd89ba14040d58483043216042c285870fc6160c2c685210a7615f42cb86510b6a086426384fb09fa23bc17e474f821a1fec1a442fd85de131c10c86870eb60754249848f0916090c097813d00da14c41ce85770bce16c41c183df055e0c44060833f04fe013412a82fd052d0e0e0ed8383040a069c0bd81948b6b23bc3cf44838432076c43a85530a02131c42d81e9016e05e4241874f11de16d22a7c0e904b6153c29d82928b6b076c10c84c703d205fc42d80bf016e21cc43a85530eb61e243d487b511ca07543bb8243009a) (q (ReplayFast.packedGroup 6 0x1ce427a84e509c60edc3a8499589c61d424c7c39b060a04ec4c7498b932601ec23d898a932713d4271898b8e720eac4c5498383aa123c4c149918e72139427184790ea20edc27a498f87ea187c25545f38a7617ca4c6c1d50b1911e639c847908fa1d424c5c3bd0ea126261b58330930f157c2ce498586aa0d124b4c55312d2189a4c1c4c30306088c121842f0ab616724c0c7e30c0e219a2d6c27d0b5a170228dc42f085a060428d827c92ff156c2c2497d86620b6c197492188d224824bdc1cd08de22ca4bcc1dd03be1432252c4f90fd612924bbc3cd1006088c26384fc92eb1cd4223874292e713141e984f8920b13142ea88030676241427c497186b213824b7c25912db106c259832292d702b409a888892d315f42c34959845a076c42287f30aa5170e0ed822d10ea12363f987f4880f0b7c089428185020a5205cc95900b2084437e848d12b21a8c39d84d90c66157c0ea84ab05f218b43f4862b10061cdc398866d0b8601644a584f107320e5439f8407079a12ec27e8223017205cc3a04115822a04741f8493d808e24f4074496783c2104429c4961837606dc0ca495d881e106a114c1db045108ae0ed80bf0455242e0e2890a92b3082c02c487f8b82104428748698cba1b1440845cd817e038a246c48d08d61d0228cc5c10b5a20441ee827c891b08440b986fc81731364319855f03aa129c31688290c6e15cc4a88933017202a41908519071a0aba05cc4d90c5a20a449986370ae607544a886330abe129c25587d90a46256c43480b9061a21f42e485cd025e169c246839c90d3096443f8889064e0454434495790521f64130888e925f08b427d45c3925e01621d0c5c30741056e11c815b0409252e1cf847109e124f60eb808d095524e617482ed07dd092e1258247064524de4a882649267104420e40b98956129c18685cb0b92171c28785a701721234295492f899e13b428146a7920e24d440845e58e0a199437f881084371e343af868b1021016602a86e10436016210ec4e51251086e10d89330df1086e376869d0df2086c056892e8437136431687d90c6e148c3ed862b1006198437484cf097608bc10f894b0412141c27e83e50bc621944ac40bd83d21a9c0f5405580b2015405e87a6840704f428b413791e2039a05ec6bb0e8e087426c86370c5a20a43ed862b10061e643b58697017a02a405781370f7e12ec117821f12aa24e209bc173026d02f635d87470412087426c862d0fb218dc291862b10061e643b5869712b612ec117821f0bca136431b852312b6075410e86330abe18b441487d90fb618ac4ae8141127a247c31d80e90436080c1ce852d008208e41578937082a02f24a5c6370a4618ac40184bb12ad24f60a089609273145c49e850e9263011c0c481989217123425348f192160662115c22b03d523a6491893908da169a450c1890329221e450830c85fb1e6c00b800f002a187202ac05505f91c6e1e684fc8c63139404542fd8e7623a427184e50e761c6c443808b8f0618c202ac05501161a8c35682fd11e12276272876189c61ab400787608117015402c808b0e72138c272875109761354319855f0c5a20a431b85730c56175427a807b113a117c23e86fd0e8207343fc84a70b1a065420e8743090e1cd40bc84b3122610fc13c828305321cf420588c50675072e0e5819a8267011c09980e8853f12fc431408b92ce022a0dcc0470335022e25d84d90c56200c4a186370a46255c483822f01160e742f5852d0c5a1f640dc821f126a250c27e84fb129e0f7c2458311129506e626c862b100612ec11786370a46255c4a1808b0c5a1f6449a8829028224c202ac059053e0152052c235046614b202ac6a310ba18dc2b985790fb6029405680a9015e1b0c089810d00aa009c36187370e6219b439c81d50b1a06544b5819b0e6a06e411380470a5a1644286821502a605540be81ab02ee1ccc0d789690e85029642e86370a46256c31687d90c56200c25d87370cda133c28383e5014a18ec097813509fa13ec24985e28bcb178c27e40a583aa217431b852312b618cc2af862d0fb215cc31588030e6e19b410b8223044a089c47387170b5217940528135122f21f405b891703e1029639c84e509c61d44162866d0e6e14b425d87310d86178c27c848b0b4e0c4c1938951014a1bf4237858d04c9029648b805f014a07c22f2c22503aa12ac3a5822703aa0e742e6858d06190a7e2f2829e8ec31ab427184e50ec121ce2558873061614b214fc6ad040e1a7c104869b0226059427184e5004e017c14f43a3929e0c9428a83a28bcb01642f289678976135431b857312cd25ae0cd80df048525a607e84e308be09a400a4967843e075431d896581be066a4a0c94103b61c624b1c39107e12366018802f01cd17962f280588fc30ba417784a8843b0874097863a8e970b24163832a8437136431b8523120e18ac3f180e301d218ec020821b11b21d2a31dc1d50fc21362285c2af0a1614642d281e10c7609924b0c21b0485257e17482ed07e51d2e25b8311062a032c10c874a92bb0bfc1cb84ab05a20caa4a8c0410335252e28a85a68bcb12ec26a862b0c6e18b440187db0a461f644838957126a087c27e84fb12aa253c4a54515864a0b3c19343a38a2a17941d145e3929e14ac29885e30bce0f7c1888825064a0b3c1d1494b8976) (ReplayFast.packedGroup 6 0x1f4c20e43f9876a0cca1b9c8770e790dc60438089095502e61b8836301710d0e1aa832e80f701ec2e9433f82fe05ec288418d8996030413d818d067e12dc25981ed12fe10c20c6c4cb0bbe176c2c4855b03da12d4218407b83ee1c5c11183430e76063413c88b50e6a0dcc0fb871700f61d1c33687310e6e0fe427087430506137439e44e18fea1ffc43344dd898e030445e81ef0bbe175c3f7817f0fb61fa43288955129613ec27e848b11990fe60fb8717098e01ec3a383430e76063445a873506e619b439887370b021f8c2c187e90b2e19444a5895509f613f43fa848b09261d0c46688d686870fe403d8747116a1cd41b48343118a084c40686c287f307dc38b84c709ba063445a873506d20a0c3a18349016e23921a1c1f70e2e131c0c68279116a1cd41b984fd0cae19542c4857d06861cf414183f90e850d0e0608553096e0d0a26ec3cd031a22d439a836912ee13841fc874305061cf44d389a287f307dc38b84cb09fa195c32985890ab6219a0c6c8b50e6a25dc26e873d06ba13841fc818d130a26744d3c3f7065d0fe60fb8717098e193c46784fc831b1cec0fb8717098e01ec3a3818f09ba1cf44bb8373116a1cd41ae84e110520d141a583cd016e13f432b86550b1217d40f781eb134a060c25a873f0e860fe40c6829d0e82094c235841a934b05041cc83f091bf25e429644dd83ee1c5c1b980c1099a25dc472874309ba237c0f744dd83ee25dc38b84cd0b06194426e48e5830623943fa49a383ee1c5c1b980c1099a0cdc39f88c50f9b211432b86550b1215f43e648b583aa22d24d0c141108a039c2918656933f12dc19f481589fa20541f8499d86aa26141a58129065e266e1c383e091cb1fcc0f748b583ee1c5c11181f70e2e131c4bb8373009a07dc38b88b503061d0c0bc87f90cae239427d48b586e607dc38b8199133215ac2b780b70182200c2cd873d09fa1fb41e688b50e7d244648884fa9333066440981ee930302a4057850c92ef07dc38b822306e626043a184470e6a26344c0874303aa01ec3a384410e8211ac1b981f70e2e15ac2b7859b0c32090c3f684ab02561cfc17c84db09be25dc204498183ee1c5c0c1837303aa266439a804d033226042b5499983aa07dc38b807b0e8e112c3a0846b1165265e3fa848f122126562358422914b089411388109147124c2458810818f026c063480f8986123c45144dd8fea13ec481874285cb131424788a485b313f43f88340854b0c141f9407b85b21cfc03d84dd054a07dc38b822303f607f437086a311e60b94407873a91cb121c21b464b816e0d2a1bac4ff0fd60f1a152c73500f6136c16c873f054a07ec0fe81f70dc21a8c38b81d50282088c12185970b361f8c30388030ade219c1ba88e50e850dd614187f50e850cee25084fa854b265439a82a504f21cf426282d9118a1cfc1ba873b06220cec3f7899f11f10dd639e82d9118a267c26282d90e7e13f432b87db048604ec3258374854b01ec39e82d9118a137426d81fd054a26560ea85d29327160c47cc65110890a9639f86a302822684351859b0b3e15342fa83f305f20a9401f80e7018223e2139c273084d26463ed81d10485263e188833a930708940e38242813f027c06341a5926606924bdc257052125d629685910429241630486510fe922be1d5832e914f09b4198475586161d52404c0c10f9b154c25b833c8c970f0436146218c961fb2139c02b04e501ee03d85d383f61b822a5c809048511e6121864b10d90f1e18284a886eb0504351836d065d01ee0fb871705b21cfc03d873b1316264c22f837508f21d021bac6fd03aa25ec3a180910e6a0c1425586210ae626341b9c1fd0d4502461b4883480f707dc38b82d90e7e0f1c457873500f61b0c09d837308fe1d0404884470e8610344c1409181221cf418883750d46030405688f70a9604921bac37509c10dce340807b915e1cd41e385d30e821f34453873900f612041b948a7915e1cd43a081f70e2e075416c873f0dfa25ec3a18447013a138439e822307a60dd418886a3120a165c3f647cd83ee1c5c0ea845b08f61bf44bd8743088e02742708435086e1cf41ba827902f20c443518195114e1f32457c3c708be075416c873f060a263c25586c30c2e174c41488910e81132603d86fc878f0c640fb871703aa0b6439f866d0e621cdc27a84c9071e139436183c70446131c09d82c50486165c2cf88030bea13ec27e848b092616d418583f4911712ac31087f98ae62632337c40d11161072301c42d0c1219444b944c98e72132427a45d38ba613d423cc4e508f1174e39c84c9875e0f0c4ca443b86220c9419d87d90bad0dce1d7875085b3265c16c87f90e750b6647c82d906e61d0c0f2850112e219bc270836f050a07ec0afc15f08750dce28082d912e21cf44cb845f09920dbc39a837313221d02264c2d90a0213821b9c40d06220dcc12c838f0836174c191437384f61324188840d04b222bc20d85fb0c0617542bd833f06760a4414983cd05f2036c20083730d451fe61b2899885b314044c8899d13361cec3a084df132e117c280873900f61bf427284e30ea20b6420581d1025626842cc859d1052157c21187f904b225d24d0c243133f088c47c499d932e1ce41db83bb074e1d4423d86809337137c4cb899987661ce427284e3065a0b743a849978a02)))) (q (q (ReplayFast.packedGroup 6 0x1ff43a6867905ce170428b837d1232251c118811e8f0f1d3433c80230642144c29f80b48ea31d4407d85bb829e1e5c05c885d0c66157c31b85730b761c1c0e68473032a129c0bc848f13be1e4a3a8c0b905620ae415d82130d990d86108870681731e6c15c82bb05621d443cd84e70e721e6c1b087210f0e053c3cb818f05720aec17882f50562136431d8637025615cc10486cd0776100c05c877103ea2634356478783ea053c3cb81d50f161ab426c86370fb61fb415c82bb05621d4610f860989ce1d422e1c13b0c750d861b086370ae6075417bc2f70329136e0c781fe86c3053c41f879686b3200c4934281926606220a7c2810e0e053c108879a829f07dc0a789e30f26133c39085c313c1053e0a785010f160a0438381d5099e0bcc17a878f08de07dc39088b30f2627742238771060a20ac25587830c2a2614401878712022782140c1f7029e0a043cd85010f1607543908223098e0d643c98183091e05cc3c788e10c12194448e4359829e136c4ee428182e6053c0fb872103aa1e3c23584db13ba22cc3c9414f83ee1c8411181d5029e1e2c1b0878707a6279a0a7c1f70e42088c15882b905760d64366874d0cf20b9c03e807503fa1ab40a78135118e0dbc1b2877105021e0a1acc1f706b21e2c1b0878703aa1c841e9822313cf27940fe86ac93cb1fb42cb87e30baa1f3a1b0c2f305ea26143c189e506ba0d843b886ad11e6088c0fb872093cb0bcc17a834486b30bcc17a89e50f0e0d641a249e583fa1ab40fb872113ca0dbc26f877113ba06343c949e58182088c0ea874d05ce0bc417a8409080204ac1da82430f06165c2cd87e30baa15340f385530c4e039c0bf83dd1105187e255861f0549261e4c384a893c711044ee49e189ce1d1246bc8d70f0d0a6e158829a884b050c1ce429b86660cbc212802b053609d2484c18303cd0bde17982f702f2060c48449df85e60bdc21f42c183b60b022ddc16502e216ea31fc2590c7e135a4eec2f305ee10d24edc74d05ce0c842a749d98dea1bdc247885d13af18bc25349d588d619ba258c12b048507be130899483cf07bc25881e693a7124c29842a786de111c15343d586220f524e8c4b5095a07a24e7c8b709f924762cd8619123a090a4e6c4e70f4d138600f828f09c1272e3de846b0f8920be417886a9393200c42249c783aa1bc232fc4eb0cbd11e60ea847890db200c43649c5890211ec00b42d98de21b9c37786df0dea1a741e9827b01820b624e1c6f10dce1bbc47186f49073099c1df832c8cf7012c41c4061821a04440498060858308b433d42b7856e0b024e0c0af12ad114e054845287df0f4427c849d07dd26fe26c85710b1926f62ff87fd083a12b426949bb91a22112415c259105504fe09f804701cd25f61df83ad11f522060a583ce81a3088c10f871709ce1cbc27484eb11f603441c783990e46099c19940d18446087c38b84e70e5e03441e984c5028213a427588fb07e217b42fc85ef0be208f410985d50ae61f643fe885d0d821cb40fd86df11021c8c13383bf06652206460886301b7036c0cd40d18446087c38b84e70e5e034439487df842216de0b986fa81a3088c10f871709d213ac47d84e70e5e1f7c4408141058a1c7c3348719044e0894068872d097613543ea86370c6a119c29185f507e20fd41e885b50b4e02242a080e701d2026c06540d18446087c38b84e70e5e08f410982110d821bec111821f0e2e13a427588fb06ba139c39783e512fa1c8c0b881650c2203ec05380d107c20d1414185b7091e201a440c38f0732220439149b98a62151406547df84461c922dbc2230e5515761118728828b15740a2428183aa013412187df0b36060c0bf817b0a9a16dc07480e7015e260406088ab0b560c2414049b784461cba4dac84f0e2926ce0b281710c3926be20684c7030610c430686090b1219444a4c85f10e91526073854903dd1f7e3ef819881ab0d14094887f001a035249ac0ff02210e8e49a83a28a33092428c4273849209ca2ecc4bf0bb1142e123850a914724d44a445e385da178a1d1c2ed074514661768518910700bc4d744b9898a12e23ebc2470fad202617688828f970bbc451475585d21d52266c4cd0f950cfe019833e8f9f133440444cb89961f3a466c2ed119916d617685b484e70bb413944e1848e1382434c6cb10d101560c780548ceb198433a4689806a1a22241c70709051d4639c87508d8f1e5c36345d389d2174a144c03d05110a1e01e82868e8b01ec3a249b183aa06524d7c047135d0396072895b135f010446f49ad873a22a24d5c5fb083d26a61358330831b060c0c649a3874a0ec400b498b8b36090a4bfc2d5061d16b623d84f488b70f4c4b4427387a60f442d641bd886a06f415b845b04e50a1601e828492ef17d415245358fd214d2471c48f0965235e069834e91ab0c1c0a183f4918b03ec08847d784ae09743eb48b5824e0d3a43fc331065e0b6c13a480788d60e64253880709e121de2618225093213ea3e9c46b132d12e648081db0971029626380a50a5a0f5c27e47598986238a14cc437053210fa366c6cd0eb1180e22084e9037912ce13d84c507a6180c25988d48bbf12ec2edc85d0446234a2ebc3511015174e27384eb05f9137625884b509ba135a2d2c40f10fd14460ca857109ad14264c586fc89c314242d2826289bb) (ReplayFast.packedGroup 6 0x7c28e8778943718b43ec824b0c561f8c2868979062a07ac04d8324936b136431686370ae61f6c31588030e1e199438286ff0e06235e43385de8717009c0b8811302160e3c1c589b51436084446b877e94371c3c4468702936b0f0c271800e90db07d438d825181da05cc0ba816704a21c2c307820710aa1cf2128c0ed0bbe0f34436834f04a22154485c9b50416084437e486d869e094427184e5002a0f0c23e88ca8e3703b4392872306be1c7438d872910ba18b431b85730fb618ac401871f0e3219a427e886787ae0f4412c8829083e2234207839707d213ec2d3824312c2074c296471b82e605d40b3890a818f07d438d80c70f821cac26a82231375031e0fa871b1436219c19b837703ea035c43682230c0a1cb43348723110a031c424486d87a621b440e87bd0e5a0c4420684b90e8a25242b585ed09ce1f141cc83f1048221c2433c1f510ce1c6a50dc3d30dbe177c37b49498fc6200c4a44867942205cc436814f8e260844103814e8e3707d407688670f821eb4395885d06be088c315828710061c6a433c1f510ce035c50d835f10321c9450c86ee94371c74373877d1433088c50c486781da0a2c4338376942f05d40b385e093e305d430846058446087c38b4197942e13643ca87670d261e943de872d04b2103420f85fb0c0a1f8c30388030ae621d4265819703ba077c42f8499008a012c4f84a178c5a285c41487230e520964300490b8df6184410380a701f61c5a433c28b050e07d448588670dda1bdc379888504b210343168829083d286650b84d490cf07d44334a178c6e15cc31588030c0e1f8c0c188751212132c0ef885f00620bbc24c83d7142b03242a2853103a60652485ca1302e605d40b388b50c2618442ee8183121522d645a80a6942705cc36e817502ce081c2f088550dc1219e24783c70c2a18643f186070ffa219c442872c9423088c10f871702e61bec1088848941f21fc01583308a7714ec3194a0d88d61eca505c2090e7d17162e284329413084c3694a0787a61eb24d1c48709fd027e04f89a294030c642718a01065d281610986d894071d1410587c49403078c367496387a2258a4ffc4e70db527d61e989f493fb03e405349fb84261f0a2f8c5a10be121b643684d48e371c6c1a748d391a613524bbc9770ca927e62d0865093ef1ec410986d093eb0e644f749f38db20db436749f18a1a0f5c29640c78732031a4f7c4fd047e0fc249cc8d3079a0d3a042c08502890a7e48088d110b9031e31a85f51272089c31585d507a6226c14f83f1018e050c4f6c54311cd21b6436862a93d7084c30e473384121cca4f4c20b0e7d279e3d8860f042205c438549e38c5613424efc62b10b92776273873e93b7139c3dc49c5938e090a4d1c3f1046211561c885a6813f200c4b9884508aa089c04f82388fcb0f4c4c742eb85d61f924c3c4e70e75257640188450ead24f61cd888c924f145c47381c30485242e0e4851080bb0f0408984e309ca0174199826f05be09d2470c3050521235e44687be9197141c27a405d89ca138c00783c300ba044a446c25910521f64465888c84b7096c19148c782620fc2459c2130412053a449c4930a59101e27484eb0d8e0efc20383329073138c33e482382c605b430947d18426084410586d90e261d143cdc16502e2184c06988548f2f13143ce4793898a1dd23c7c68905291e2e27a8787890222723c1c4c70e5d1dc626287a88ea313143d8474d801e005400b85e8878f07541e347398986131c3954721898e131439247078226017c36346eb89ce01ea18dc3a506351ab622488228cfb0ebc1e186c682470ef41384093821a0444091809302a119e61a9883886370ec41a8831b001e005412883448cbf003c00a80170c1d09c600a800f002e0062137c27104de0b0c326c015002e093a2ddc015002e003c30543a7807200f41a543898f3e0eec367411b8236039a06ac0d506950026004865e86c300244e2431b8012268a007c009001d005600480148607002433e42f780120e2217ac0090c99005e004801680ff002403f42f380121f42093c12706910bc61e682a485cf0eac1de86c68577138c27286c6857312b4237841c8563199c1db83a709c61b1a0dec44103790a86449898c8537175c3d2425d8f4a1b641e087c484630fc416483f2841b0d741a641e387820eac1de86cc829f27843e240b9930e090a004c0b90e7200241038706817302e415885d2820300ac13a40b984221c1c004c16900121baa03ac303095500262dd80090172053c3cb810109a618b43f480750f1e040e23584f080eb02e40b98360801302e40a787970202134c319855f0c5a20a431b85230132003403a874d0cf20b9c15c82bb05620e3c27781030d9a0184086817302561e3c499811f0f060e641ca839f03de1e2c004850f02961704356890b12ba103c10589db0636078c29c411f8666094c2114103842602e2080c2f305ea130439084bf11ad01d60a78797097601d203ec46b0c4501d60a7879709a618dc2b981d500ea07d417b872080eb1d4403e82b9020601d40c7800d00a60264080810501721ce40a787970d5a1364319855f0c5a1fa441486370a4603cc3a6867905e60bc425d820d0e0e05cc3c7846b126613c41c78923132a094c1678787127a047c287825d13821dc43c1829b0541047e3158803045e)) (q (ReplayFast.packedGroup 6 0x2ac4ab882103b62772055c22309aa18dc3ed8139016202ac19f88b48273074c09c824292f7139c505409f80ba07d404f86bd03fa1bb41cd86f710ba25ec31686e7041e1b740b9888d0de5027e0fe809e927b27242cb480182762002459c39b07a60fc42fc84578fb62002212c1310849027e02e81f5013e115c50287c488af115c2e1822304261cba22bc85d0c6a17d431687e90c56200c360865d0d8a1b3c36d8223073227d427e84fb13ee0f441eb835f08ab1b2446a8298813f017404f88b30db1027e02e809f0446115c22a48d782761b2e111863a88ab017404f822308aa170c3684455813e088c2e184548b6300c401981e688ab0d7c04f84550d7e1b2436786c50d96197426a86370ae61f6c31588030c5a088c0b988d70da911561038842813f07d439687230d82217431686350bea20141e9872506be1c7449e8729041e07d42db405d813e01743dc82110e1a03b42d8409f813e07d402e84548e371b7c37b8a150ddd11561b6871b0446286c1e98a150f8a211432b86550b1215f410884cd0e2602dc105874506da05c422a4a1d84161d1250dc3570f620844385820b0e7a03b40b2817110aa183a38dc35706da1cb4392872f053e1c5c076885504221c6a4f8c16713e128561e985de80bb017404f4a1189c613941378332936b139c39e405d86d603bc02e4029805209d24d6c44102bd25ee36f82230dee0d7c22b86ee91c309e44704939816e1332415c0cd10a9207641587128cfb082c39d43ed8f3a115c3d2429385260a440c883ed048514fe38984e30cfa141c333451383aa013a000c6350bea000214cc94b0f9502ce289853f01650946397811589ce1c5a000c8d5022a14b428b8a1b0a860004064409f83fa035c04f81f50e4e03b4128881d03ea0d7c14c87a89193097c2ec82d385a6108a45ac4d50c56200c3f1822303d222d442f42998e4e1bc411187b709aa18ac19c82990f6922d626a862d105218dc2b9862b10061f8c11181e913a2065426e841f03a6070c27d844f04be233214cc2230f6e135431588030fc60a621bbc08d02890a66273873f058213ec0bc82988673181c3f18183129224244e8833884a30ddc3788105044622d413c881d0eee1edc3cf82510f6621860b984e70e1a081c39f42518446135431b87db0c6a15ec31587e30d0e1e2412c829310c2139c39f822910b60b0412885de916b1edc431c93909a920763dc82110e1a16c64f4885502ca05c400c44b989f609fe0bc88c884a304740c88145048503f630387e30446060c43a89491212132c0ef811d0932285204fc1fd013d031e392872b11c61c7204fc1f5013e1b7c37b822308ae027c377835f0dce07d437b86df018e03f421486e90dc61bb4111885d0c5a18ac3f188030de6053e12c88290846223420f82d30722103c20889d10b8213ec0dd8563030903f604f86f703ea094436f409f818e10a40fa80d701fa0cdc1e983770516053c1118227044a1cb433487190e3e1c8c188885d0c5618d42ea85f510c61f9413f82eb0b5616c40a18547013d053e07e833706ee031c0768819103a07d440c872d0d261d9c3ca828b0852041406b838b0f7a053c0b8845508771d140ed843a88ab059442a861288770c441e989010972195c3278655081e1f642be87e504fe162421d85ab072e1152436c2070e8910ee188843b04c20c8a21dc1e903d605ec061850d0a2616ac29f827f016610ea410c1e903d6030c19f4439890e05e421c48199376134222bc9bb10b903f60fa80ed01fa088c11382250c0a1cb439286690e321c7c391885506be217438e86370c5a15cc508855d08ae1c6e37d81650e0f05c4308445790520724490819b111a012c4d64299890e0a620a9c735040e1c0a07ec0ed01de054c40c877d07161ef43d2882b0e2605c40b2861310aa029c3a280fd04161f14271867d0e0d0e2e0b9814e82a7031c0fa886d0e36035c0a983770f3a1eac145885d0c5a20a431b85730fb618ac3f187570d061e1402781d30386072438585df02e205941eb860f0a2e14b404c8543019207ac25a8979034f098420f404f848614440cd8131028605fc28b8527009e00744ab41538e3603b407780d706be054a0bbc25905220f9c446415389b218d42bd862b1006162c3f1810502a619fc3c087730f4205dc0d381ab02ca177c31283d107ae026445a8855014e09e439d80f30cf6076c1608229040a13ec0bd84570aed069e3d087810ea619fc26c86350af618b441486370ae61f6c21487090392066c49085df0486144402583d107ae0fac0bf88110d1225ea0bbc7530cfe136431a85f50af618b441486370fb610a4013817102261c241c781c9124223541218511026205fc34485df0b6a0fac4bd415389b218d42fa857b0c6e15cc3ed862b1006162c3f1862d0716054c0d581650bbe0f5c0bb85bf01322154053873501e6076c160885b0452081427d817b0192115c41081a682ef0bb44148177136a0964446841f0732093434b8866936b17a43df88550a3b082c3a0417787ae10a40bb838f07d20f9c089824300be074c0e1868909c6139414882590e9905de3ec824b11aa223434585e910aa029c271874101e603f43a681db0452081416284fb08ae16d20a9c4d90c6e15cc3ed817702a626d40e482430a22066c0988143006605fc2ef82ed07d214b450d8045003a) (q (ReplayFast.packedGroup 6 0x13a03ec4570c6d011600088d7004307d439682130e5e02c42e1400180ba035c04f822300421b6435e865d0d8a1b3c42e862b0c5a18d440187e90bea000436d8399108a13f427d89f714320f341e883d70dae06cc22a400180421b6442e862b1006027c00086d107a616aa000c05d013e008435e86cf0db2217431587e30446035c19b8a190dae01141e683d70366000436440458bbe1b62000c0010582210a010c1f5029e1c6c0a7809f04460084022879d10321e92022c223008a01f43ca87670f5e1f141e983110732211440a86570c9e19540988143048216242b987d90afa22b419184cd0136008c19f819480fb176c1e987ab00fa1ec2022c0450f8a054e108804f82e61c4a022c1730bb60f4c3d882110e1500860a7809f04460fb40a7809f009e1ebc11183d302a6195c2c486550afa133406182210ca6156c32788290ae6200c1c587bd0d261d9c3ca80d7032e0084273843a804320a43ec8259111a1d9420f8423072e0e4422889d10b4e0abc2d2817f0a5a1094022802103a60c1c29741978446103443a84cb093221c40d381d311bd054e1118844809f035c0a985db07a61eac1e983d705da088c42e862b0fc616c431b85730fb62574401862d10ce013c0e981c303920db4298870b0a8a05940b880c90132183a0a9c85d0c56200c2d583d302e61c2c10389b4829f027c0a986ed0dee135431588030fc618b437186e9044601740cb86f30bb60f3428986f50366053a289c4d5053f23f4315425b8286073c121414f829e1b9a0cbca17019a284a0a9c09f044601740a987a5032e1f141cc825b053e13f41e688c3086308442178712853f1f1432782938fd2272c278425b84b628720cbc1f5013e054c3d2805d01ae0a7c3de8293079a065c46184310efa0a0c1a24431903a10be0b281710c25065e1eb83d1079a1ef43d286930ece088c3e08183081a065c25c85810b0a160c41485210ab61944217843110ee125420e841f032a0b440e98518897310340c1833710ea24240ef80b701920d1c2a0827912f210c43f381a6832f0cdc0cb42938f7a07d411187a50d261d9c19b80d709721f04149877d0a260a0c27387450c96216a149c2230a26096411185ab0cae193c32a87db111a15ec27387450582216c14980b704f20d2a2d5c22309f912e6111840d129226bc2fd84b904fa16ac0d3897910ea144e2c1865109f912e61118196853f243412dc82b02ce05d43094153866e027c111805d01ae054c33f878104b612e428987a109a618ac40184fd079a06cc14f87728a271e9c26ec21102e61c2225cc22300ba134c31587e31006139c39d844f939e216a0d9c8030fc606ca14fc3d1079a134c31587e30446113c14f81ea889f134c31688290c56200c25a81dd03be137427d841f089e1f5a1b6c4d30c5a20a431588030fc607ac0f384b509ba05fc27d841f089e0b442da425b94321e8a0a9c09f00ba054c12d885d0c56200c3f180d7066e286411185df079a0db40d987c300fa1eea1b6c85d066e28641b6877f00fa1de21b6c3d705da0f34111862b0fc616c431a857b0c6e15cc4018337000207a40f381df016e13ec06483470a8a09e433d89610a61096e42e862b10061f8c06b83371432088c1f3825b0bbe0fa41e681b284b70cdc06b83e70bbe096c3bf820b0e69096e1eb885d1432088c000817306d9000631a857b0c5a1f6431b87db02fe096c125800087d31f0c105874287cf20ac0b9816702ea0d3630e8177842217720a9c85d0c56200c3f180d7013e088c02e815302ee0a2c2ef83cd05da0f9c0d9c28303660d321f3c85d0c561f8c19b8a190f76088c2d886370ae61f6c289862c836702dc0d9424982ca05c430541778446217431587e30b6218dc2b987db0c5a05dc3bc82490e6a0eae2ef88b710b50a7e05b834884931dbc06b882b009e0724381816502e216fa0bbc85d0c6a15ec31680d7066e286427385df02ee0f5c17682230c561f8c2d886370ae61f6c401862d00020b04433874080030bb431a857b0c6e1f6c0bf817b04b600020bbc24902ee1d7a0a9c1f501ae0cdc50c8153052e0a7c3a1820702e61c4214fc82b053d054e19b80d702e6139c0a9885d0c6a15ec31687d90c6e1f6c50c82230bbe0bb41eb836d02fe05ec12d824b0001096e1f483e70486074c0c8878e800318ac3f185b10c6a17d431687d911aa000429681eb12f212dc12d436d8c6e15cc31587e305821bf40e48194853f059c0ba860a84a30a0c0d980b7106106ce25c81e6813f07d4396872310ba18ac31a88030bea027c4fa890104a1027e0fa87230e5a027c397862304221bec0b9846b0e51027e0fa86c1013e02c62738604813f07d439286df0e5a017404f80b10e560a0c46788d2816307d4396885d0c56200c273810f0e2d027e0fa87250e461cb442e862d0c6e15cc3ed862b10061c7c38c86690e3a13f404f88670e51027e0b986fb040e1c5c41589f080bb017404f80b082470eac091409f813e0db41ab81f50e3607d404f836d06ae0dac02e831912ae06cc09d829f0d9604ec111884987a6152e0ea854b05491b2e111813b0c761eba14fc6cb0ef906ce09d872d0e4a0f4c26c829f0c6a1c5c2fa81b31091255e36089f3142a1b4204fc09f00ba02c6369821312f61ee2055c2230f6e135431b87db02721e243ad868704261ee431587e30c5a) (ReplayFast.packedGroup 6 0x18d42fa83f107a60fd431687d908a618dc2918227043e088c22a808901ce032c10a85910a8111560a084d50c6a17d44af8225044e087c4ba433b88aa0cec21d44558676012c0a084d5078a18ac31b863510061f6c2fa842112c60e6c1cb86c504b510860a084d50c6a17d44b1862b100618b43ec86370fb6092c1fa82ff04b50cee025850706760e2c38983e989ce21b21c5c8390ccd0cee283814109aa0f1431586370c5a18d440187db105217d4121896306760e3c1cb84f503a2117c12d824d0dfe0e2c1f4433b89aa18d42fa814107ea18dc3ed82430c56200c19d43e9848e10843af40eb858e0b2c07543c58d26236443d84d4803b089c111814110ba18dc3ed89830c6a17d431687d90a460fc41fa8453104e0f4c18588e70a86032c07380e3003a149212dc24303b20f12025c1d304b607ec34e81d30d66096c22b83e907220e5c1c7804b0d52115c0fb8454809707540c786b30cb21a94276830509ce0164095854b048602e41eb859b0f9615bc025819a88af088c43c43ef829e1ada1f4c25b03a61acc1f483ef03f61a721f7c1f70d42053c35b86b5031e1964352845708da0fbc44685990bde185c327808f018a0e1c3e583c688af07dc350814f0d6e1ad40ea818f08ae0fbe1f786a888af0c14446882c88ab063c350814f0d6e0fbe223815f04f20a0c35887e50fde23e21f4c25b03a605cc34f8325840e1baa12dc1d30d66196435285070d721354315863710061f6c1f48325071e0e5c1c884f5113a0eac240825b0d3d0fa610f8850864b1ae426a86330abe18d42fa862d0fb218dc2b987db0c56200c3fe86590d4a023c1f4891f064a0cac18884fb0fea0eac35884870d6e0b4412a84550d521a7422488dc87d31ae426a86350bea18dc3ed808f018a18b441487d90c56200c3fe86590d4a0fbc35a831f12460c8c12f84fd07a216d43e583e887df1ae426a86350bea18dc3ed808f018a18cc2af85730c56200c3fe86590d4a115c0ea8455123a0fbc0b987cb08ea1a7a22bc16f0d39115606281d5032a247425581bb09160e1c3aa440788e21f2a1d5c4fb075613f2001c8a30006032c1e98825046209921f4c1c712390f9e10f86ea87930e5c17f83f4878b090c0e183d712490eae1eb87ca871711fc46542d387a213f2167c2cf05a50e1e1e889ee8673082436941d383f2000208cc977120103ae2ff85d112d902ce25b81dd064a0c8c13080b2818b0f5c463408f8286090c04783f481570bbc17684fe80bb139c37e400183ea0004393805d0f7202ac0fe87b681571bc411186870f12035c0ea84d30c5618dc40187db0ae613f427d82430232124c109838b02890176055800100ba0cbc2718122815707f400080ab0f72084c36982110e1a082c39f816502e2006407d80a701d6030e085810d00be13ac1e240ab800207d4393879f00ba21843d98339000201740fa87270de21edc3d4838706221d6c34388b502fe05ec06180ab07ba177a061c0010de207d439384d30c6e15cc3ed862b0b161f8c31682230d0e1e24273873f03b6216c2ef8539018a030c1ec840f0aee074c1c5c86503350e1e269862d105218dc2b987db0c5617543f182230d0e1d6c0e48921048622d4464819b025605fc01f886501e2233449c43398f6e134c31587e30756277217ec20713b903f611188850c5618dc19c857301f90a1e1a1833104d60a1c4c2834b0252266a000c1fd000101f627181e280131f8c4a488b712110006000805d03ea002403e82fd0f8a0db650282110e2628740b281710c2603ec05380eb080d0bf617e8223142a1ec41b6821307150db63d8820b0e7a0cbc1df83ad09d2197a17ec72f0e4a1354109862b0d82200c422860504221bec0b281710c220bdc19740098002017403e80090df2084c35e832f077e0eb449484e905b7082c37042b7842205cc36e400980fa000402e81f500121f1410986d9143a20ac218400981ae00241b683c9020a04ec10987c3065e0cc41c782b705b60bf41c383450506209c3bf43c981ae0db4111832f06620b6c1f386db0792217436b83870c5608440d986bf02e6283a1f3c3e709a6035c1b682230c561f8c401845508a20fa4128887f02e2090222ac62b10061f8c19882231056283c01582510f86182c10881650e210f9e1f3845102e60902228c211109d090638a820b0df90026397832f06620b6c33582130416084436087170df625f4004882b02e20afa03ec00100ba01f4423883a80fb000402e807d048110ee36c842589ce0b9e104874484830cbc27182e680fb07d4000805d084a088c12084d3027601f2212c8470d82139c1f6c2090e2d0e2e42e89bb0da10db61118a19110a0ce43154241908e2802110c39909fa223432741c38f9613ea064c311062a03220a7c223029d069e105807a832f0e64111888d0b0217bc46a819709e2190c2e885ff12dd065e1e983d707a20bb423384770b6a0abc0bf854703d2079c0ef80c8829f123c3fa848d0ffe132a000c1fd0001008619085a5083d00060fa80010276008436f86ed0dee088c1cd84d5013f18ac31b863510061f6c2fa804584860cec1fa4021800204ec0108223008a1e944598045013e1ef4000805d0042035c3d787a50736088c3498767029e165c2cc859f0fc617d440283cd07ae12e43e081b3111a1df20a7c2231001027e0228001041e))))) (q (q (q (ReplayFast.packedGroup 6 0x217438981730f7a068414985ee83431d9c1cc80eb87ea03ac028c81507a2014423583ab107a13c2047c141078a1dac3e2842110ba0e5c1c8862b0c6e023c31a404b83a6000c02581a10346210410881c902820f1411282270ed61e643e2885d0c6e18d431985730bea157c4b188730792066c23280471021068e0a083c503461be437b86e9073200720d1c1a30736084c0a083c508aa1f120d1c141078a068c0d7871302e61ef411e81b281d711dc075881e83670e6423584f1100e191c27b85f5134906be1cc8141044a089c26a86230c5a18d43ec85f50496258c1fa84630ea9068e0a083c5044a089c10f82230f321f14397885d0c6e148c2b98217047a08542c98531008e23c409f41a18d761ae4311821101ef1a7c0b9846b0d69012e0e98003009205041e2804b0df21bdc371839909aa188c40a862b0c6e18d423883d1011f200c3ed85f504b5012e0a083c50c7607543b387c50fda0e642cb8599102a014440187e907a2252c1d540498d4a196435d86b907321354311862b0c6e18d440187db0bea0e1c27d808f018a101a001c04b00060014024819303f607dc39388330de204d44e380f680930014001819303f601220c9c22303ee1c9a024c003000a012c0e982fd0091056e2b5856d0fc6270402b40498de21c340fb8727138e03dc095813d025e056c36986870f1213b427d84930a62164c10a8201009201620adc75b0f12195c32785890ae605cc3d989c102ab06540cd80bd02fe220a093c0af0152037c06c833f03ce204c0c940f78d0e1d6c3c482430b2e16642cd87e3100620a42a6856f02e61ecc4e081950336248c0bf817b008e153c4c080bd015214b425a885f0a1e0f6c20e841f05a21702002c00312f6000c17e800481d313ec27e85e30376125c0f484b70745019642e89910c6d001600181d30e1a0014031c16903fd001600184e70e7e087c00184e703e61bc436987b703a6217431b87db09da0014121812b00aa01261d783c309c609c2022c19b12c2037c2f1400583e6271a001c003064a001200dc0ab00ae0292003c1410486167c2fa83c912c6166c2a688d90b2e200c02880c507e2173c1e683d3000e1b8c1d540079006053c0e187570e92001c3b1400580060f9c001804b008a001400d86ea808715344c5401b80ca019c031814103b2090c2cb859b1006153442284fb021e13f424583cd003603a407185b3009202dc0fd86e70dea0834377401b8b160e441cb839b015e02a418e81f7128222a42e0850f0ab2078407b815a800f0d740d940058096000c0228391072e0e6c0aa86eb028207dc0fd801b0b2e166c2c588030a9a02ac49f84fb045e23640e1848b000a001c38c81db0aed006e0a082431306075433086df0dba1b8c374895903b624b405f80bb02ca0eac37780b7102214c428b86570aae148c2c780f701d208140d1850f0036010c2f086e7014e0d7409341558096000c0228391072e05040fb81550486165c2cd88030a9a23643758941075505560fd81f7063a02bc1c883970dd6071c0ea86e90cc21b7c37181db0756195c32785890a72216c0f4815911550116022814100a307641858899048501160a08045030e07dc334404589ce05040d08243102a0f5c1e882ed02aa01142f685f90bde200c29187d909f603a419581b70a2e149c123801f03aa1f2c12a8050808b07ec0a084e702aa01ec0d081f70282090c0ea86df008a24b432b864f0176148c3ec81af01d2007c195415580f605040d08209048620541eb83d105da02bc05481f703f606e42f687e30b16200c27d81b70a6207542ab86df0cea03dc0ed82c102aa08120dcc141015202bc03d81a1035f0fd4121881507ae0f4417681c703aa0f2425084a3073a19d43718045055e105432781a30a6d06862cb85990b36167c40187d90a9a17d446c881507a20f2412583aa830f00c401780330a9105760ea86de81071b7435e817110aa178202bc9790179000e19d821f009605041e2847f00ae278411e84d5000618dc2b9821f09ce18140f981b90dc1000e0a084d50c6a17d44af862d10521f6431b85230c560e441cb8225044e087c11188e70b52150c04186a709ce181400180cb83e61b82001c0e301d2257c49088890082000a041c227044a14b41ce821f063a139c3028731055e260420a81f304721b840ab851080af11fc025833b043e27840a083c5044a089c11184d50c5618dc31686350c66181c29185790ae61f642fa824b08a6257c4b183f107ea0f4c27b805711aa0c040e78089010603a407380af019615042a285a30b4e26042b285af0342105413e81af08d2099419184b702ba066c216818680af050426a86350bea0fc427b83d307ea257c31687d908a6092c31b85230c56181c3198225044e088c473852d0a86158c065812501ce02bc4c08057039214941478809051a0c8c0d084150919015e0a084d50c6a17d44af8227044a14b431687d9049618dc291845307e20f4c11188e70a86032c0928981015e02b4073852b0a520fd42bc805705f60b341658525035e05542884057849616d402b81a108ca06ba246c42d096e061c0ae447f8676087c23f838f0a0e139c264447f809605041e2833b043e13b44f08455844e088c0a084d50c6e18b431a85230fb217d4229895f07e20fd41e98455015a038c07480cb011227b222ac14109aa) (ReplayFast.packedGroup 6 0x73c138c56f13190476220811c839f11042cb87e3100613ec243843702f205cc37d870303ce0a5c060870a823b075400183e51222121c2458493086e05e408e8243025e04f40e7894b09e20e540b985e4839f192432186450ae617442af8199039e12aa08ec9110926122c2cb85990b3616743f188030fd215bc2af84fd129613c40cc84ab072a00bc023804d02c60c3408e85c903ce1c642d3425b9222090c249812f027a096c14c839509e100c6109800303de11ac01841ef8daa1c3c0b28171020617a2018c21303aa2444245849303de096c4a584f1071e0e541388243025604bc09e886904fa0a64018802f00662664334427d82ca04340b880fb048909c62cb85990fc620a412380bb04cb16c433440bb83aa16742af84ab0b3220a4499859b0ade2444249825b09e20e544a5848b00060f9447682af0b4e17042b485c9017624c4186425b83aa000c1f286490c8619143ed85730ba217fc2af8243126612ac097813d039e0664019806d0ace0624126c057048f091c126841a83df075437d86ff0cca015c4a584f1072a170415780bb048604bc09e839c8177165c2cc87e3105207bc499850f0176077c0f540578c7a19243f187db0ae6090c4a8812f027a015c29642558132143a110c2130006087c111807b042207dc106c6c10df613ac0b281710c2203d607a81e185ea017c46240e18c92190c0f085230bfe05e449981f1031202dc2b08567130201b402380e083c3192432186450ae617442ff855f12a2066449984ab008e058c296839f04be260428683150651073e01780df0e96058a0dcc003034707f40d141af81f603d408641a789e2075448884930c7a192432288030fb615cc2af82430956251c0468145034b00bc01981988347084410582130d3e1a6c03d816502e2040c30d4197844a089c2968575043e075445287cb1236103c30a861708b220a40d240eb81d6061e37c87c3029e236a075c0eb0dea07dc36f82230fea193c41482110dba05cc31c886b0de505b60ea89b1033606040b1c047009a221a0aec9430fd61f820abc035005e00cc2e2819881d7000c0fb80eb04261b5c108820b0e2201ec092c16502e2182c081c0f501ef231402f84eb05e903d61d483b905e903ae0ea814f04221bec0b989d50e51034e0a7872e819f084438840c384261b52059c0cf13f9026e3fa88d11109001e237866e800b00140b4816302da1772002c6dd02e205942f04003800e0c6400280030f7100161088007000a1bc4041c1690e19008609e852c800b001c18c8083004208440024021800e020c18c870d0042001600287b88043074c00380830f6e135431b87db004228244f487b7031e02cc1c7809b0fa902ce0b280870032016c089812b1389026e0b98a0c81070c6400380030f72069c003831900061ee41088319000e074c00187b914121c340b281710032021c1c78082810f03ec04980a681070c6400380030f722824386816502e2006407d80c30256001c386800700420c6400187b902e61ecc04182430b321fa40814083831e271a010c00704461c9c01081f70f6d00860038319000600840b9884c8043074c003831900061ee435984d50c5a20a43ec86370a46089c11282230eb61a1c3c487b30042256c447825f01060e54408840f08ce1072041c8c108a6008c11f887c8043074c003831900061ee435984d50c5a1ecc4e088290eb61a1c3c480a901060e7c1ca80208107074c003831900061ee435984d50c5a20a43d9831f01521f6431b85730c56088c10f86870f121f54191823d083214440cd8239008e055c29988e680cb16a449b40518d5209e414a404b8e5e07cc37c401d8bea257a003c3190006007400381fb03ee26dc0254023806226e2003c319003a008c18c801d000e000c267821f0e8a088c1cc81fb03ee1b7c02885ed0bf217bc29187d90fd2114c10882130df61b040b28065027e02dc42a870680cb088c1cc821309e21c7c38c8669044e089410f852d0aaa03d41c2894b0ce1014611181f702820e644d283f507a61c940288223060a06cc282871d0ed21572028c22303ee07ec0ae400786320074003802383f6008a003c31900060074267820b0e8a0e640a0881507ae084410981fb00a2001c36e816502e2020c2f080b7013201942f685f90fc6200c3ed852303d6079c27d824301ce04940ee81bb010e02bc33a40658632007400181fb0732050400382110dba05cc37986e300a2061c07540078632000c00e81fb00a20e640ea800680a307dc36f850500a217e43ed88ee80a305041cc881507a61c9438c866911e60f24028871d0ed21ca2025c01d000607dc01186f90e5e01943d8804b11e6053c3bf809d0f8501961e9845b0c4e1fc442f404b80061412011c01d03a61a7422b81d300061aec1cc801d004617bc3f4821101ee13c2011c1d30d7607dc350850504260e6432c86a50d56031402586b107a60c444fa83f10422195c327865502861a7c2c487d90afa0c8c45684cd0046026c0b9882101661ad2025c6590d4a084434f81730d6a012c354809d07dd012e0cb82208093034c1a4401d83a6000c0258049044601940a083c5034200740f9872c803b0e640c784d50c56200c4a1801c8343088c04fc1f30e5d01960f986a0809301240478141042201943e2408f84221aea024c04902820f140478399013e)) (q (ReplayFast.packedGroup 6 0x9a42e940e1809a1dfc3cc86970956129c0b1848705920b1c46e85d90f6102ee113822503aa134c31b85230ae6085c11f8137008e14b42c888e70ac6088c10f862d105202ec10a846f0502144205dc217015a245a051c02b01121be428186bb014600ac3e284d30c6e1f6c0ea82430d7615cc31588030f32000c1f284fb09fa251c24981b9079a04ac3cc869707ca0c640828107021204e444d839d0f6217ac1ad83df080a10241bd82d70795028e111821c81130224108821301ca000a044c15701fa00ac281800307ca0754044817f09a618ac31b862d0c66057440187db0a4615cc3ec87e90abe028c31d84fb09fa04ac1e6818909de092c0d2813d025e075414c8965129d028e20b81d5044a089c11f88d90336252c0ea8047009a058c49384ab095216a4277893704960c8c1898298811307540158503000602ec26986370c5a18cc0ae857310521fa42af808909a618b43f4894b0c66157c31a857b0fb218dc2b9862b100607540ae80030c7613ec27e812b025e04f42458493079a062423584ef093a1a2c3af821b01462334189894f0b521a2419180df052a24da044c94b0422084c10f817b03aa022205dc1d50056000c1f287670d261e543de89cb01c202ec12d40e184261b643ca86930ece075410b821f0446089411387450e5a084411f84eb0e26038427484f10d8e0e3c02f88c50861055e001815704260844072c0e505b5055e00183e503aa055c0bf84d30c5618dc0ae88030fb615cc109819709f6090c24981cf928e06e6042819a834f02f43a141978422084c10f82230372080a042c02f010905fe015815282af03f40ab820b09a618b43f4894b0422084c319855f105218dc2b987db0c56200c0ea815d0056140c001817f09fa090c1e6812b031211ac0bd41898faa12ac1c7889482ff07540bf8089923602220bfc6b503ea1572044c2250446075423587d5048e24cc2558395055e15a40c48199005e02240cb41578056000c1f2879513961ae4108820b04261c4c3a286d903ea052c0b2872d0446069c1c788810226016c30940fd8056000c1f280fd039e055c37c86970f321f1424781d502fe22120abc2b7091e00ac00183e503aa055c108815d009e134c04d86370c5a18cc11385730fd2157c4a5816d0951073e0e786f90d76053c10ec1f50e5d073e07e802b039e087437b86df04460a7c41f421d8056000c0a7872d0422134c3158803021e084c101c20d0e2d073e10881b983ea040e0b9869e81fb03f4081802b00060f9437c86970f321f140ea84d3091e05fe31b86330ae6157c25484a70596026c113816c8207000c108820b042605ec214802b08d6040c37b89d9047a026a0bdc1ef0e81040e23581d50cdd03f608180fd01a61be207ec02b01fa123c0bd823d03aa13ec4fc86f682f711ac24787d3094e088c30c85a10e59057e377814f0e4903f63de86f30d161e3407e87288207040c0fa86ba820700ac24781f50d3a075435c86b509a611ac4eb40eb81d6043a07ac48b0f96169c05f856101ea07aa010c12f004100ae0fd802a80f7084c38a402b8206000c015850109ce01ec10482070d7a1b741dd81250b5a08720adc7f50ffe0b92081c02b00061404081836f106a139c03d821f0412081c09383bb09ea138c272845f03aa265c388812506060d8400a860a8207000c015810302ab14040b984e700f61a0410383bb09c613d4272847d0905040e001802b0a02040c273807b0412081c36487030776049418184f50b5a13941b080150b7d040e0818003005614040aa84e700f6082410386d50e1e0eec09285ad09ca1d320aac00300561404273807b0412049c1dd84f508be23b2093c681024a138c27286cc824b0edc24084f4823b14040fb84e700f6082410386c10df60eec2d684f509ca120447d410b87de1a82081c02b03fa000c28084e70d460824103869b0d3e0eec3c540e589d6039207ac1e703ba0612075c7f310b5039635e86dd01ea001206ec589016e242205ec6d7024a1c42051c12f040500ae081802b01d604740fb80a30f7e110405e85970b3617542b7872f0df2057c4c682790efe0a5c1ea87b0817b1efc37c81d5048604ac09a80bd08a205cc38a40bd8db61efc0ba81670c3a03ec085810d05c6174a051c02b01d61be4081811d03ee1cbc0ea80a302f6090a051c02b0df2040c08e81f70e5e07543cc876b0d2e04d4097813d017a16042c285870fb220a429081d512a2154409e812f024e066c0ca80dd02fe0cfc072852d062a114c051837f11d102f63cc876b0d2e02f403d82290eba14b40ad8950817b1e643b58697040205542b5856d100620a405e846f042a13ec4e98592817b107421184b504c202f20aac95102a905ee2ce855f03aa246c2cd856f12a2165c40187e30f321dac34b81b908da11bc38a816502e206540cd861d02f6011c04c80bd067e143c42f83db0b8106e62cd856f03aa25442ce855f0f321dac25384ab090e06e43bf8447122506e62cc88290b2e1f8c12c8309083612d405e411d8446236a081c02b03fa1aea015c02b0006084c35e821104161b7403d8103000900c6002841d0846026420882610ce900ae0ea815d0372084c0ea80eb08520884108820b00f607dc0188441023a117c213816702e600ac2ee86bf09d603ec0e782430256042c08682e304fb13a424141cf8b36) (q (ReplayFast.packedGroup 6 0x23dc36c838b0e260ae43de8443093500ce0fb800709762454028805b09da035c18c84e70e8a00cc1dd80550f8e0ac41fe83fb009210ba019c0070976016c0fb843a8047001c25d80a300b5001e0288023031e135431b85730066001c02d84ed008901960b986d48047001c00181f700a2075402d84ed01ae0c6434a80230112019403f86d90776015409582f30486062c2cb859b100615bc27d8487010a16343be4085850610fa03fc08905cd01963a284290d2a000c1f2805103aa016c27680d706321ebc18882090db20eec02a812b05e6090c0da85970b32166c2ea88030a9a15bc27e84fb07ba122c03287d901b60e8a032c8bd01ce013402380348047001c00181f700a2075402d84ed01ae0c643e080890e8a043c32b82090fb61b6412183bb02560152003c00307ca01440ea805b09da035c18c8227044a087c042842901121d14336873709a618ac31b862d0c6617542b988290abe066c0268047006a14ac2e380e509ee263c01186c3077601540a681471172001c0c5807e8047075402884d50c66157c3f0818f0c6e15cc019862d0fb2148c112822703ca016c27680ad12d605ec09980bb00ca02840114085843e02243a2866d010a1d0a044c4e700b501964ad83270a2a0194473408583aa014426a86330abe18dc2b9822700060f9424784a709520b2c0b6405b811212ec263805b0e5a021404ec1fb0dbd021602d8089098e12ec3978a1d00a20224263805b0e5e084c25d872d0e421ce40428211041a1414393809d11e61c72042c4c7010a1f7c2ae408580a2131c10981d503660844106872680b7022425d81f70f8a28740fb808909761f1410986d9122a08443cd871280a3016c02884bb098e02140fa872c810b07f402dc0510976131c35081f70d71014609680510b361ff442e805a80ff1d0c3a083730e69016e01580e080a3016c0fc805080b700ac04480df000606e4083812d017e0384064805102960eec11b86df13c61b840ed81090dba198c3f1858b10060b0427d8179090e044c08681650292016c07985e1040a03e40cf807e80a302fc35181b90d42076c01586b901be04b400183e5020e1a7442e862b0c5a18d431987e3100615ec2af82c110b608bc087817912321adc04281d900a2090a084c2070211032634d81f90d79021640186ab0cb201b429885670a8a1fd4064818502b214e2028c6ab0cb205fc04284a9090e10dc21f844900a106260bf84aa825b041c00183e501be0754096885d0c5618dc40181e90fb615cc0558139839e090a096c0bf020e022401580030d721b640a583bb025901fe0d881bf00fd04b648787c8820f02fc083820902131a8c0fc86e0820f0854101800307ca037c0ea885d0c5618dc31687e3100607a43ed87d90b6202ac09c8243020e0424096889b0311085605f81b907d9080e05f82e683d3200c49d40e181c21bda0dcc1f50006037c044802b06321ae405f81b90d360eec26a84ed0c6e1f6c0f9869d00b2075425841b9817e0824351416d85d205b2017c2e9005d069623589bc83431ce416c416389862392017c02f02c505fe1748376824712f44174035806a0baa074c3b3024500a616f8028800f08f411382250446087c47385310ac6164c10a800708de24cc45040df8112037c0584033805e00cc33081d50331039625384a905960c3206fc21f017e07d435140bf89ce0222051c21f13c1026e27e89530145022601580e50f8a04dc26a862d0fb218dc29187db0c56200c2ea87e30f321dac34b8089034204f40bf872f032e03a4057809b0182154c266897907ba224c27d409b8d2e1dac3cc802b0f8a135431587e30c6e1f6c0d088030a4618b43ec819701d202bc09e800307ca026c05f80d9130614b4455853112f2179c0f481590bbe08e418983de81371a5c3b5879900561f1426a86370fb6026c31588030a4618b43ec819701d202bc3f1818f03ce07ac0bc81dd12f2037c2b081c70309065e09e800307ca04d4056817b1306030405f81898a62179c4a240e989aa18dc3ed813d0a46000c1f280e9025e1732074c4d50c5a1f6431588030fc603a206fc02b0f8a135431b87db048604bc09e86350af618b43ec862b1006000c27e87b10f860f94356877f09f61f0c34b84870926111434485e30f7e037c3ee417f83e602220bdc135015a038a09bc08901ca03d60fc86ba81cb03940bd81370112063c0f9816f09aa18dc291862d0fb218ac401894309fa1fa44a584fb0916124c3ed813d02fe02bc05488290fc6026c0c485b1032e1d7c07a839507b613c4296849f12f2090c06c81ea832f16c4249846b048e1f541ca80f483131c64334872908d61f541ca83210b4a106a0bfc953129e1a9a09ec13d03b2090a0bdc21100561c4c0b4808882af07cc302413781120844111810583e603f60b486fa81cb02240fc8853011103860fc86b8814713ec27e84930bc5022601580fd01121be43e284d30c56200c05180e112761be434b802b0f8a038426986370fb60754121813d025e04d400183e509a618b43ec86370ae618ac401819b01be178c27e404589a618dc3ed81d5048604f409781350c5a1f642b9862b1006000c1f284fb008a13f2070c02b0f8a134c319855f0c6e15cc29181d50f861e6434b800307ca085c10f8223044a089c3a3872f047e04dc026877f01761efc22180e108be) (ReplayFast.packedGroup 6 0x7401087c50f7a04243db877d02821ebc1e980c8821300740848a02823304ac09a86d9076a016c0894109803a010e3e2821104261c4c36c84e90085016e0148332808713ac36383b900be2314217401d83f6007402d802100861be43dc877f03ee1e0c397802b04461e9c4ce827901d5010e010801d00b61ee402187b102121d144ac88da82131ee414281090c061f0a084c7b111c61dfa02dc1fb003a001c3d383650086008437c81f70e5e04240a787c3102e016c40683830e89042639786f90efe0a143d8818d135a1f0a00ec1fb0039030e1e987cc803b030c021801d143a13a4275826f0661007608480c300860074010410d8de21bbc0a083d3023100761aa828503ee26b406b801d034207dc00e8355017604341e988450cae195410885890afa1f3c2db410d86aa07dc0af87ac81771ddc3d48727031a1ed200ec3550e4200741428223044e089436f871d0e3219a43928727009a050405d89ad0e5502fe275826e81770f4c13d80bf017612cc17d83070911042e1b28985134e25c202dc4e900b60fdc18d41038182040a084c0c300860844109836502e6203435f41038fc6175408440c3808602be00384dc815b001c37640a1901a1b6a00ec9430f1219540a0801c8087030c057802101ae028402180c303ee02b413c872f04461dfc08180eb0f71040e3bf802104460d5440686db03aa04d412182710b35039e40187e3089d03664d987148087030c02180af83f61be2021c0c30efe00843d880a1009a07dc3978043015e1ee2021c77f0f620304111804d06ca0754021812b026a1b6c1da811300520cd2021c04301cd030e06c810b0142040c3bc802101ae07dc2ae80ad04f2030c07587b281870d5440680c28207040c085c1fb0de504264cf855282071eac3bc8021009a082c10882130e8a07bc0fb87b3015e1ca206cc0a10042082c3a280d901ae040a083c3d3020b21144c987f10f9d040e109821103f61af400280fb141e029c1b282f7012503661058745014200840fb80d901fb0d5450740eb83aa1c042fe87ec81bf0d9440640d98426084406b80d901b6037c07283d301d61c7407cc223018203ce057899313ca06440f340eb87a6050406440e5909a03860b28171010e006206fc6c10d921b4c02680ae81b71c2c3688165010e279a06cc721050a084c108836501aa083406080d9009a063405e822308d60754488827f1331036640686c881ab203436840c988d60754182861e817f0c5c1c9851e81770fcc2f98294815b0d5406a40a183f602840568020815f088c06089a0815b001c3b987a70f421bb43cf830508d6075444540a183f60282055c0070f4502860508020815303043f1803f0872079a050c3e5014212b400387730f4e1e84376846b05421072050c02b0f021d4c3b987a70f421bb4235898d0ad615b440188290fd2248c4ca84f104ae084c1d0837d03ee13f41118722813b001c3cb4085800e1e9202dc4e909d609bc1964021800e016c3d286b903ea07e4010872d098e074c1b6880b0f89016e0fe86af03fa016c35d80850d660274457832f077a1d8204ec1fd03ee07ec34e810b03aa1a8411184df06aa0da435886a9050a0f4c48183748137121c0bc874e810b07f402d86bb06ca14041d984f5113a0b74196405b83ee07f40fd869d0346021402d86b4810b0844109869f010a1a6a043c2f7010d02261d682f4810b059435984ed03aa11ac08585050416024435186a9060a05c4255861b0c2e14d4043405b8422040a018c46f0b32166c2ce88290ade157c211819b051e12aa011c14f0e4500861ab8367122a0002003c0230976135431587e30112001c0ab81f304ca008c25d805109aa18ac04480070136055c04286370fb607cc04e80af027a200c3f18021038e074402d8030813b2504398405b89761354315880301561f8c31680af105212ec0b4816f0dfa1c3c42d831f12ce22aa018c1d1020900860ab81f304860364010820710b603f2010c0ab0e62008438b40078136022401184bb00a2135431688290c6e1f6c31588030006001c02d84ed01ae0c6437486610d7a1b841dd821f045e016409e808509f613f409580a9015e122c12181d1093e1b740b986f3084618fc018831f04be0f6c285409b8112008c25d805109aa18b43ec86370a461f6c3158803000e04d410488d90dc21cdc0f98605032e1c5a010c1eb12f224ec01040858976014426a86370a46241c02884bb09aa18dc3ed813d0c56200c31687d90a46000c1f2805b09da026a019c3cf1045008e003802300661bdc044807f82d21f22024c1690e25011601180330e5a131c1118051000e1bdc3b3869300b61ebc06080450852139c3a281db10b625a42c085870fc6160c1ec83dd105215f42cb8651117a04f43e4822f02d6070c01a87bd08da2242022c02300661cb402887af01821f0404480eb0e8900fe263880309f500ce003802b098e0272011c1f7000e07cc37b400780a2035c0c780070046133c0ff4023800e01440ea818f0046000c25684c70e721c843968727006623cc3f6871d0b32166c223829706ba0a0c414856f0e52107c12982a3007e066a019c05b000e02c2011c00700b6008c263811d0e59008e0158051000e035c26d400783aa016c02881f7000e12bc26184bb122a1f0401180330f6e141c47987ed0efa166414187d91052)))) (q (q (ReplayFast.packedGroup 6 0x96011802103ee1c84022802f004a00fc0ea810303aa1fb42cd856f0b2e07a440187e30d061d5c0ea814112a2006e00d8047112d00fe010872503aa24f43f6402580420074015836903ee008c0228025005e00243d489c70e4e00fc121884711fd00fe06085970fc600fc04d81e6808b1bc437786df07a60112012c01d00560da400488470042035c00e802b051200940fb8721004623fc027809100a607540a787ed0f221eb43b1868f00ea1eea029c72508f21caa027c7210f521a1c3ad87890326271c3d9872700ea090a012c36908960092024c7b5029e1c9a017c023003a00840688192805707dc011801d00560d7401080ad000e01fc3cf87230446131c0ea87ed0b2e1f8c4018250805700840568023019207dc390802b0f3a1c8c1e980f88047002400e836f0a0220d4011836f1015002600486f9003a00bc1ae804903ee1cbc3c1822300561e9c4ce82790506024c3e180950f7d0126004801d005e001c3d3804f030d0026024801d005e008406b81f700a6024c105821104261d1405080090d7a19e400280890685002600e899d050609e41ae80570cf2229c1a18331075a094c048809d01460024387816505ea17a2051c71102ca0bd43054009881a00244d5409d8df6059417a861080af1b5436086d700ae02564d7876d079a183406e8348812714143b44091803a03440104057803a008411180d10e4d014e00e802f06ba01240fb802101ae084c0118053050620c41a287fb0252266c04940538d9e0274360402383ee1ce401580230dd9012600e802f06ba082c10882130e8a012440686bd03ee08340a780bd009f111c141810a8093001c0fb8723015e131c02b402584d60a8c14e8095004a014a017c01d009e00bc024850501210126027802f03ee008402487b90df21ec43e1872f0306088c060899303cd0126390802101ae082c10882130e8a036c02482230182030c050c0e50da5012606b86fb0d8205940b880870c2100be00e804f06d226a400e804f06d200bc37c8213014500be00e8049004207dc390804f06d200bc3cc876b0d2e1ec43df872f03aa088c03a8243026a0282017c721004200741f28369041608441098745041a07bc0ea80d5044611ac0ae80c11222121c249802f09e218f432187e30bfe16c4126402f83aa1d3c0bc81e7133216143f1855f0b2e12ac12182c9025e00ba03ac5970b3616743f18803007e07a42b7855f0aa6122c4a881dd10be077c28783d907ba145c2e0846d00e9012600e81f7009e0da40248021041608441098745041a069c06a82230182058c051c80d0d79013e010804f03ee1c84015879d0dda1c8c11180c1014603241e980f281471c840158723015e015e00e836f00561bb40a787a3106a075411187530cfe1e0401080d70f420844235870904162444109874509261b3c02b816509e20e3c0b88625035e23141ff814d00be014c13b82a680ff001c011405584261afa027c7a70ea200aa024c6f901a61f0a019c0070e1100c600386ce803b00c400e807f00910076018801d00aa00cc273874504120c64276804e8067015418c80310efa008437b804d00661edc0a0801d09da035c1f4871309ce1d1410f80a30db209741c5833309c613cc014842f03fe044c44b80b302a2070444f40a3884a0072019c03100660074003829a809f09745084033806600c4027807f814621b2019c0b900621ebc01987b707a600840f9872d008b088c0824033806602e4018807e8067007405c8031004201143d283b302d21c4c0e880a9025604d401986d8815300c43d7802103e61cb4111877d050a090c2cb819d015102e601887af01721edc1e98021028200c437b877d054a1fe42fc40b981461d1410f8031122a01543de877d0dee008402682850f5e11340ea815b0f8202e408c82428173165c2cd88030ade13ec21c81988147139c00e409786660b840804055810a00c60fd8031003a015400386ed06aa211c27382e70d7901560188097003a01541aa884709ce05cc34040558042007404b815501460154003879f03aa0c140758141017209e424781bd0f45008e01187a2812f025c018800701fa1bb204ec4c70055025e01080310146025c07e8055009a001c0ea879f0282225a04bc031003a139c3a285d7000e14041f28209040e0e2438485ad024a18c202ac0070ee500c6051801d004200c4273874500aa031c37784c500561bb406f86e480ab055402a810902aa0a140fb89ad0176025a02ac09d00a9031e37881410dde1bc41e986e7050a270c1528441086a17b440189a2812f031c39340318146007401084e70e8a00c404b86e702131dd40ea81090eee1884480410981be08243644097812e043404b804d03ee075444b819b028215ac3d487270fc6076c2a940978062037c27386e503ee1c8428081d5012e04d4093409787660d9428082430b2e200c27e83cd080a100443782d5012e0c3a018c05500620272064c77100561e7a04ec09d00561bb4064879c80ab1e4c0158772806314041f284e709da035c04e802b0dda1e840ea82090712015427a84e309ca04ac0458243090200c4384410387a6279205dc9c30176053c0a08a070a9503263cf81411091028e051801d803a1f140a980c88153131c08180a904f61f02064c01d0f8a032410880488193007401080d703fe00743e286f70fa2) (ReplayFast.packedGroup 6 0x1aac3c284bf0071009e1d68026810f131c043406f86be01ba062c4c7125d030e263857e818301d401d40bf80f20e2205ec3e502a102ee1f283e08003100c00040b9880a0002057c40b000102b61d2800081570d4400040a987fa000204dc3b1000102561da80008127052c000409187760002041c367000101e61d9800080eb0d8c000404d89a618cc2af81d5095100e62f880388077138c01d4045809a0a5429d84d6804b009426940398282257a000c04513d2011403c803900ea00ac000821301c21b4a03cc16900e901de163826301260c3203ac84b008901261b589a8808b006c02486b3008a1bc403a877710ba18dc2b989c70b1901d64ed873f0f7200e403a833309c6139400540758f720f0419c404983ea0122037c013015901260558726808b020c17e87b8807b06b4211403b81d20cba01cc0070f3d002e00580a8806f002c314402d86a60d12002c01b10ba001400cc0190016001c31486248033002c003862505660af415f81e304121822002c00b0c3a00dc30786350bea18b43f486370ae6001c31285b90b2a0914127802d003205043148331071e0d4c3ea80c507e20fd42df8211069a0f44165830702e600142f4858d012a026a01bc00b0c6a17d40038625042617dc314838f076a02e2016c00b06a20f9412782bf07f20cbc2fb80e913d500ae25d801a800720c400140138506000a008c4430005002e00d802b00f201dc03780370026002c01c80110076206c016865b06ce03c40a585f70e6601bc03c80770076206c01584e9007a0e941d882c2807b01bc03c80770076206c016865b017600aa016c4cf00de01e403b802d0982135401e86850c561f8c02988b909ce035c01681e500c6012201ec02b00de01e403b803b10360d4401e8039068e0f342ef802c80770c64057402b8076004c005801100ea004c008800b005a130426a802b01221a1402283530cee18d42fa8019007a00e4178834e8057004c015800b0022050400c4091805a1304009802b09aa18dc291862b100617543f180450016004400c84cf066e0de4145802d01820f4c0838091067a08cc11a84b703da25cc21584870d2200d421e813f0892198a05cc01902821fda022c013007600ac1d380450026002c00880190d0a041c0164045844600b201dc0ab005b00b4100866b00f201dc01d8039047607c2016c66b00f201dc037803d007600e445c81f1042e006c25d8863005a139c34c402d83ea00e401d801303e2006c34284bb042e00f4015885d0c56200c27d8487005a10fc348402d807200ec0f88217003612ec42e862b100613ec24a887709fa18dc3ed8039007607c4276801b042e19cc0168049008a05cc4aa868d119a11dc09140af8026002c0088075800e1892028c357065d009e15a805101fe009c0304003800601d427387c280eb01d43da80030426084405e407584221c441f280750012018c03a872b00121f04055c4c103a5000e00d8743015e02ac22f80030f46082c3e184cf04121b5c2838084800701d439584c1000502ae0558742815f1d0c05787b5015702ac10587c3017e1adc05c84d8817f0ecc05dc367065d02e631587e300ea1cac10587c30432076c2a982090f5a1b5c1a888468167154c3f189de815f1d0c10483e500ea1cac3a184c1015e000c3d140af8dae082c3e183c114221eec42e862d1052047a043c23303d101d6057808702e601d2043c0b9000e1e8c05781f30dea00243e080870f6a0ecc0b9832f0e220d8c0e489bf0ef502be059800d010e1ed400387a301760d8c05786d7076a0ccc13a802905ba02fc3e182110416069a05fc4f507fa044a057c213041202bc3e140bb865e203436b83b313f502e60fa86b6816702ec05987c2810f00243e083e50976000c0e987a301721f0c109820b0dae1d0c04380bb8492033a043c3e5010d02e605c86d7041202ba05cc3e500121f0425d80030f4602cc0f986f503a61adc0a087630d1e0f0450883330f76094c26880870c5618dc316874309ca138c40187db1052087c27d84fd0b76090c4aa81b7071a0b142da40b384921c4410380af89ce1d0a056c0cd069502a613682670c99028e24881810865028611680e6813b13a405f409b838a204204ac46709e1024e2d485ca81230f4c1a04089800e1aba004c4cf001102161e084f480ff17fc3fe82b909a501d606787c280af045c08d405383b608642a94051875a24d2027c46b0f410126008800b002605dc34c404583e6198a021c04d0d9100be0fc82b70df1009631588031285008e00386af004607e43764023800e00bc012801b0976134c31b85730fb618ac401878100460f940f481d5027100fe0b88624805f001c10987a70412261a015c0110016186a011c21f0046001c4c340238446014439181f50045009600d84bb03a6000c3574023803612ec09b86ae8037008400480230db2006c29f83e90041008e21280208037002400e802100360d8c1d985bd0575008600d8009004a1f1410986d90042035c0118713085e082c0438744804b00243e28a1d0012010a011c00904221f1200dc085001307ec00e802300560da401281f7133a09e414180090dbe088c14386f50de6241440740098042008c004802b003a0da4012884711fe07dc4ce8283009200bc39c81d50fda165c2cd87e3100623f42b787630d1e1cac4a881e90035)) (q (ReplayFast.packedGroup 6 0x13ac001408d828218ec00d40678036012c37c806700721aea033c28b000e019c0418a0e80cf001c00d81f50e5e28543d88357141d012e00d80070976134c31b87db0096019c04f8223048604ac0fc86bb028204d4010833300d700a402e406783a2004a025c01b0976134c31b87db031e001c0fc804b0446019c12181d100d5019e35d8067028201fe03a806280d707cc01f4067826a03d2031c021065d0116022832e80b3008419a400182220002029c0fb000100fe0048062802f22ec0c44007800e006c267801709da140c01f40238b361ff406f40178f4e261c011801b0402133c01f821f0f4e12ec33f80170dda07cc391802d0f422534289883f0c5618dc31687e310061f6c1158053058224ac117813d00d6019c2f5856707be06141c08966802f063c06b873b043e12ec267803f041200040ea894d002e016409581a8806700cc10887be8067081c0194065810602b4197405d82260002022c3ad0001005e0488095002d010e1998253132900ae049800080430254000c02b0db6008436a846b00121b6401086d502460002015c0090db2217431588030002139c08786c2804300ec01682110db5000600082070d8608444ff40018002004c35e400180121b6442e86330abe18b441486370ae6001c32e81d500d202142fb819b0132000401d86d508d612ac499899501ba0b3c270400193fe00ec36a86c304161b6c0ea80090db22174319855f0c6e15cc3ed862b1006001c367865d043e090c095802b004212ac17c808d097613f44a383cd07d6035405f8001033601d4021402b8d86002436c885d0c56200c25d822e8043118423681d500121b6442e86370fb6090c361820b0db618cc2af862b10061b1432e84bb09f613f44a3849d00421b24015807f119a035434480448043002436c84bb09fa0f3400386cf00421b4442280c080af200c30384bd091e1d64032805d030212a442b81d70322118423687f500ae031a00bc0070f4d003e00b800e8117001c3d0400f802a003c044c0050c35004e0b4801280c7018c00940878606004a042c165002502060d5848480f70584009406982e2004a02fc047039500ee0b98012806f136431783c6804f00dc35d8027040e2142013c0370d76009c00d84cf0112004c01d86a304121a6c4a68787010900ee41b803781120844105821300261a8c34d816502e200ec30d402780be004c01386bb0112082c10986a30d36059404a817101ee00da02fc08f004f139c44e86a3004e1204034402789ce1a8c03484e70d46022444e88bf00f213d402f8027108d01a6103801280cb181c1ac848f060a0c2c17f83d307ae034c20985b504e6028a030c473094d01761e884f880ab04c40a180688067139c0168740804f02a40894013800e1c240198013004e1bf2019c6bf00f60174009c2011216082435f80330036004c37d80550d3e130426a862b00c21f8c032870a80c30f0445880610e0501561e0805480b70304016805a80c3017403080550d3e004c37d801b09821c3c26b862b0fc60194385828b014202ac1608803018a06ec061822b0c6a15ec31688290dfe199410486bf0666094c014838d022604444048121017a0a44040842b0d11019600980530df50186199825300c2027437e406180261bec00d80550d3e217431a857b0c56200c3f181db045a216c0618061016e0f343858349069e2384055406180261bec059801a80ab006c028870b00261bec50a808680070d4c001401380261c0c0f9801b0dba07d401c869e8027001c384801309c6139400580250905004e38a8055000e1c2401382408007004c00180650689009e013808b02ce05d42ee80fb00c20efc13e408b804e006c387885d0c5a20a42748483077e0ccc2738253132a1c52032c129017500ee17b80f68063020c01d402b803600ac18481d900621b6c10886bf019212ac235806480630764184801b0062133c0458143129a21744138633071e157c47a84f48117006c27386c3043e217418c80bf0c6e1f6c09e869b010f020c197407f87ae0f442da846d019d01de0e488850ae221c200fc1cd08de01dc42e807f0c5618dc31686190ca2021c2b988290956066c211830505fe0c2c00f82630b46029201fc03f0e12084406d404f809e134a03bc85d009f01fc31b862d0c3215cc414846f039a066c21184ab06e2007c1478076807f00fc02787a6807f038427a84e309ca022c1e1803e81c3013c3d3848108f618c201fc6cf007e082439d404f8cfa00fe4e681730036013c3ea838f042600fc36740df8056134c00d40dd88d6069440f40db8f4e081c4c3403f82ca13ac0f0803e80db11d4036406180c21904088402d805a139c0b9800711d5007600e88a481ab00740a240a5803a0292069c01d0a35033e00e8872819b007447340c7803a2042036c01d0b4d01ae00e839c80d300742964067803a01b2026c01d0a2d00b601683bd142100b627184e504de00b400a8017003100b627284e3001e00961de8332803b007425d80248023004442c4021802600b200ec01d004100e60ea89be803b006c00e84bb05da0bbc17480390dd205a4382846f094900e625d82ef05d2013200ec2ad00ce01ac15482ab00d2086c01c802b003a031c3f080c98b421862063c1d503a21ba40b587048073006c0038781007222bc19884e3001500e61b5835300ea) (q (ReplayFast.packedGroup 5 0x89c0ca805f000a01340be82548013001c00e8009001e1daa004c01d0012005400787c5002207cc37c801303ea009a009c1d5137e1dfa008c01100060b84009400182ce0002008c011000100760168000803300bc000401782ea000200ac015001e1cbc3e286bb03f21be400e877f0982140c11180170032007e1078002802f075434b84d9006e18ac319863b0926122c401855f027604c400b805505a601b4001401d8092000200cc06501060084015805900a202bc05c897f00e20f8a00ac0d7001a07fa009c45d0101003e1088002801b05bc00040038076000600380030002006c235885d0faa18b41c788290085002e3178060800700cc00980010426021400180690bd1000e0458003000200fc28e800d00a6029c27480ed008a0cc4005887e8007022c00080090f7a07d435a8003010a01a4044800f0282026437983190d16075431d84d9041618dc3a085230ae6014c053819b016e010402380e3019a14f405a400f83ea022c00186b50de600243de806300ea00e43bc400384260006001800f002a00642738007000201f404b807d09ea0cbc02d80a900b90006003807d003a008c0008027065e0ccc077806a8003050406b800700fa006c2678243040e0704199802900ba000409080bd00e6007c1708275129a021a00fc4e300f50076003807d003612ec267874109ae18dc31687db1052007c013814104860ccc129803d0039007e0fa80510e2e285439e401d929a142200cc0150006001c00d801d003e170c00d8079065e020c00c401f841e006c2678007003e25341048508803f001c0188209019600fa00ec4e70005006601381350c7500560078003002a087c00d80b103ea009c273873500721b8200ac00303e602c2007c003001e00740f9801503f2009a00ac0d10036217431b87db0282090c06b81d1007d003e0018015000e138c272800f0016009200ac019002a07d41038114803b03040034019800e030400a80070036285400c8051041e01f200cc0070632006c3d586ef0d06007a00ac00706d622bc0428069065e00641de84e30029000e00d84bb000e1efc02586f909a618b441480670efe0074027821d0006006c50a80350f61000e1b5801b041e01140fa872f142a01dc00187b0809f0c6400d84bb009e01941b5806304121d1c19780d901360bd201ac98904a6180403780d8803b019c3bf801b0976012c26986330abe18dc29186350c561be43df80070d76007403a806304121d1c03a85d3013616f200ec5f50ed61a5c0a0808d011e0f4c1f98231044e089400d85d50976015c0ea830b123600d418b801c811f087c3a3801b0efe1dac34b87b100ae) (ReplayFast.packedGroup 2 0x1d000600640004003801e0014001872e800b07d40004003829e0022000c01f004e006c001800d000e074400e800500021be403f8012800b002400d848f00162172000c0090036009c34b876b0df2072426c862b0c6e200c3ed8573000221dc3f68951002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467953 : (runProg 6 (evenMask 217) (s2467953,get4 s2467953 0) p2467953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h32 h44 h52 h56 h58 h63 h74 h89 h90 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2467953 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1447,Z2482,Z3780⟩,⟨Z334,Z1791,Z2799,Z3922⟩,⟨(R Z649 u69 69),Z2026,Z3302,Z4004⟩,⟨Z924,(R u37 Z2287 37),Z3574,Z4114⟩⟩,⟨⟨(R u1 Z40 1),(R u32 Z1559 32),(R (R Z2566 u18 18) u58 58),Z3832⟩,⟨(R u1 Z402 1),Z1867,(R u56 Z2869 56),Z3943⟩,⟨(R u71 Z733 71),Z2135,Z3335,Z4040⟩,⟨Z1030,Z2351,Z3619,Z4134⟩⟩,⟨⟨Z155,(R u32 (R u30 Z1620 30) 32),Z2675,Z3875⟩,⟨Z503,(R u101 Z1901 101),(R u57 Z3003 57),Z3963⟩,⟨(R u32 Z777 32),(R Z2195 u44 44),Z3424,Z4059⟩,⟨Z1182,Z2374,Z3665,Z4159⟩⟩,⟨⟨(R Z296 u69 69),Z1732,(R u56 Z2754 56),Z3899⟩,⟨(R Z567 u28 28),(R u101 Z1939 101),(R (R Z3099 u122 122) u123 123),Z3983⟩,⟨(R u82 (R u65 Z843 65) 82),Z2259,Z3500,Z4092⟩,⟨(R u57 Z1253 57),(R Z2432 u127 127),Z3733,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 (R u30 Z1503 30) 32),Z2486,Z3787⟩,⟨(R u7 Z341 7),Z1817,(R u56 Z2807 56),Z3926⟩,⟨(R u30 Z668 30),(R u56 Z2030 56),Z3317,Z4008⟩,⟨Z943,(R u125 (R u101 Z2310 101) 125),Z3579,Z4118⟩⟩,⟨⟨(R u65 Z68 65),Z1564,Z2594,Z3854⟩,⟨Z444,(R u37 Z1873 37),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3948⟩,⟨(R u71 Z749 71),(R Z2142 u58 58),Z3372,Z4044⟩,⟨(R Z1075 u69 69),Z2359,Z3635,Z4140⟩⟩,⟨⟨Z159,(R u37 (R u1 Z1672 1) 37),Z2683,Z3879⟩,⟨Z515,(R u37 Z1907 37),(R u57 Z3013 57),Z3968⟩,⟨Z795,(R (R Z2219 u105 105) u123 123),Z3432,Z4079⟩,⟨(R u32 Z1193 32),Z2379,Z3690,(R u32 Z1193 32)⟩⟩,⟨⟨(R u7 Z315 7),Z1750,Z2760,Z3905⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 (R u7 Z1962 7) 37),(R u125 (R u121 Z3149 121) 125),Z3988⟩,⟨(R u90 (R u82 Z901 82) 90),Z2263,Z3506,Z4098⟩,⟨(R Z1363 u28 28),Z2439,Z3756,(R Z1363 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 (R u30 Z1515 30) 32),(R u57 Z2497 57),Z3803⟩,⟨Z360,(R (R Z1839 u44 44) u52 52),(R u56 Z2813 56),Z3930⟩,⟨(R (R Z703 u74 74) u94 94),(R u57 Z2067 57),Z3322,Z4012⟩,⟨Z976,Z2330,Z3599,Z4122⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u63 Z1569 63),(R Z2618 u52 52),Z3861⟩,⟨Z458,(R u101 Z1889 101),(R u57 Z2922 57),Z3952⟩,⟨(R u32 Z768 32),(R (R (R Z2167 u74 74) u105 105) u122 122),Z3386,Z4051⟩,⟨(R u82 Z1114 82),Z2366,Z3651,Z4145⟩⟩,⟨⟨Z164,(R u101 (R u65 Z1698 65) 101),(R u37 Z2706 37),Z3883⟩,⟨Z532,(R u37 Z1911 37),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3972⟩,⟨(R Z809 u96 96),Z2250,Z3437,Z4084⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u63 Z2385 63),Z3710,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u71 Z320 71),Z1758,(R u56 Z2767 56),Z3912⟩,⟨(R Z594 u74 74),(R u101 (R u71 Z1988 71) 101),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3992⟩,⟨(R u90 (R u82 Z907 82) 90),Z2267,Z3512,Z4104⟩,⟨(R (R Z1393 u89 89) u123 123),(R (R Z2458 u44 44) u64 64),Z3760,(R (R Z1393 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1554 32),Z2547,Z3828⟩,⟨Z387,Z1852,(R u63 Z2824 63),Z3936⟩,⟨(R u7 Z714 7),Z2117,Z3327,Z4036⟩,⟨(R (R Z995 u28 28) u52 52),Z2341,Z3615,Z4128⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1602 u96 96) u127 127),(R Z2643 u113 113),Z3866⟩,⟨Z494,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u61 61),Z3957⟩,⟨(R u32 Z772 32),Z2188,Z3395,Z4055⟩,⟨(R u7 Z1146 7),Z2370,Z3656,Z4151⟩⟩,⟨⟨Z287,Z1726,(R Z2722 u61 61),Z3895⟩,⟨Z547,(R u101 Z1934 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3977⟩,⟨(R u1 Z827 1),Z2255,Z3449,Z4088⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u63 Z2394 63),Z3719,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u71 Z328 71),Z1765,Z2784,Z3918⟩,⟨Z626,Z2011,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z3997⟩,⟨Z917,Z2274,Z3534,Z4108⟩,⟨(R u92 (R u90 Z1434 90) 92),Z2469,Z3764,(R u92 (R u90 Z1434 90) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u30 Z1448 30),Z2483,Z3782⟩,⟨(R u7 Z338 7),Z1799,(R Z2802 u120 120),Z3923⟩,⟨(R Z651 u69 69),(R u56 Z2027 56),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4005⟩,⟨Z926,(R u37 Z2291 37),Z3575,Z4115⟩⟩,⟨⟨(R u1 Z44 1),(R u63 (R u32 Z1560 32) 63),(R (R (R Z2567 u18 18) u52 52) u58 58),Z3833⟩,⟨Z410,Z1868,(R u56 Z2875 56),Z3944⟩,⟨(R u71 Z736 71),(R (R Z2138 u44 44) u58 58),Z3339,Z4041⟩,⟨Z1041,Z2353,Z3620,Z4135⟩⟩,⟨⟨Z156,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2676,Z3876⟩,⟨Z509,(R u101 (R Z1904 u69 69) 101),(R u63 (R u57 Z3010 57) 63),Z3964⟩,⟨(R u32 Z778 32),Z2196,Z3425,Z4060⟩,⟨(R u32 Z1187 32),Z2375,Z3666,Z4160⟩⟩,⟨⟨(R u7 Z303 7),Z1734,(R u56 Z2755 56),Z3900⟩,⟨(R (R Z569 u28 28) u44 44),(R u101 Z1940 101),(R u125 (R u121 Z3136 121) 125),Z3985⟩,⟨(R u90 (R u82 Z892 82) 90),Z2260,Z3501,Z4093⟩,⟨(R Z1256 u26 26),(R Z2434 u127 127),Z3742,(R Z1256 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 (R u30 Z1504 30) 32),Z2487,Z3789⟩,⟨(R u7 Z342 7),Z1818,(R u63 (R u56 Z2808 56) 63),Z3927⟩,⟨(R (R Z699 u74 74) u94 94),(R u56 Z2031 56),Z3318,Z4009⟩,⟨Z961,(R u101 Z2311 101),Z3589,Z4119⟩⟩,⟨⟨(R u82 (R u65 Z71 65) 82),Z1565,Z2613,Z3858⟩,⟨Z447,(R u37 Z1879 37),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3949⟩,⟨Z758,(R (R Z2143 u44 44) u58 58),Z3382,Z4045⟩,⟨Z1076,Z2361,Z3644,Z4141⟩⟩,⟨⟨Z160,(R u37 (R u1 Z1677 1) 37),Z2687,Z3880⟩,⟨Z519,(R u37 Z1908 37),(R u57 Z3014 57),Z3969⟩,⟨Z797,(R (R Z2220 u105 105) u123 123),Z3433,Z4080⟩,⟨Z1194,Z2380,Z3691,Z1194⟩⟩,⟨⟨(R u7 Z316 7),Z1752,(R u56 Z2764 56),Z3906⟩,⟨(R u92 Z578 92),(R u37 (R u7 Z1971 7) 37),(R u125 (R u121 Z3150 121) 125),Z3989⟩,⟨(R u82 Z903 82),Z2264,Z3508,Z4099⟩,⟨(R Z1364 u28 28),Z2444,Z3757,(R Z1364 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 (R u30 Z1516 30) 32),(R u57 Z2499 57),Z3823⟩,⟨(R u71 Z362 71),(R (R Z1842 u44 44) u52 52),(R u63 (R u56 Z2815 56) 63),Z3933⟩,⟨(R (R Z704 u74 74) u94 94),(R u57 Z2070 57),Z3323,Z4014⟩,⟨(R (R Z991 u18 18) u28 28),Z2332,Z3602,Z4123⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u63 Z1571 63),(R Z2619 u52 52),Z3862⟩,⟨(R Z461 u26 26),(R u101 Z1890 101),(R u57 Z2926 57),Z3953⟩,⟨Z769,(R (R (R Z2168 u74 74) u105 105) u122 122),Z3388,Z4052⟩,⟨(R Z1126 u94 94),Z2367,Z3652,Z4147⟩⟩,⟨⟨Z188,Z1712,(R u37 Z2710 37),Z3884⟩,⟨Z535,(R u37 Z1913 37),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3973⟩,⟨Z811,Z2251,Z3439,Z4085⟩,⟨(R u32 Z1199 32),(R u63 Z2388 63),Z3712,(R u32 Z1199 32)⟩⟩,⟨⟨(R u71 Z321 71),Z1760,(R u56 Z2768 56),Z3913⟩,⟨Z599,(R u101 (R u71 Z1997 71) 101),(R u125 Z3186 125),Z3993⟩,⟨(R u90 (R u82 Z908 82) 90),Z2268,Z3515,Z4105⟩,⟨(R u92 (R u90 Z1422 90) 92),(R (R Z2460 u44 44) u64 64),Z3761,(R u92 (R u90 Z1422 90) 92)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1555 32),(R (R Z2562 u52 52) u58 58),Z3829⟩,⟨(R u1 Z389 1),Z1858,(R (R Z2856 u120 120) u127 127),Z3939⟩,⟨(R u7 Z722 7),Z2122,Z3328,Z4037⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z2342,Z3616,Z4129⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1603 u96 96) u127 127),(R (R Z2644 u113 113) u123 123),Z3868⟩,⟨Z496,(R u101 Z1896 101),(R u63 (R u57 Z3000 57) 63),Z3958⟩,⟨(R u32 Z774 32),(R Z2191 u44 44),Z3408,Z4056⟩,⟨(R u7 Z1148 7),Z2371,Z3658,Z4153⟩⟩,⟨⟨Z290,Z1727,(R u101 Z2729 101),Z3896⟩,⟨Z548,(R u101 Z1936 101),(R u92 Z3096 92),Z3978⟩,⟨(R u1 Z830 1),Z2256,Z3463,Z4089⟩,⟨(R u57 Z1248 57),(R u63 Z2398 63),Z3721,(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z330 71),Z1773,Z2788,Z3919⟩,⟨Z631,Z2022,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4000⟩,⟨Z919,Z2276,Z3557,Z4109⟩,⟨(R u92 (R u90 Z1435 90) 92),Z2471,Z3775,(R u92 (R u90 Z1435 90) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1473 u61 61),Z2484,Z3783⟩,⟨(R u7 Z339 7),Z1813,(R Z2803 u120 120),Z3924⟩,⟨Z652,(R u56 Z2028 56),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4006⟩,⟨Z940,(R Z2299 u61 61),Z3577,Z4116⟩⟩,⟨⟨(R u82 (R u65 Z64 65) 82),(R u63 (R u32 Z1562 32) 63),(R u82 Z2583 82),Z3835⟩,⟨(R u65 Z424 65),Z1869,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3946⟩,⟨(R u71 Z742 71),(R (R Z2140 u44 44) u58 58),Z3351,Z4042⟩,⟨(R Z1044 u5 5),Z2356,Z3632,Z4137⟩⟩,⟨⟨Z157,Z1659,Z2677,Z3877⟩,⟨Z512,Z1905,(R u63 (R u57 Z3011 57) 63),Z3966⟩,⟨Z780,(R (R Z2217 u105 105) u123 123),Z3427,Z4062⟩,⟨(R u56 Z1189 56),Z2376,Z3670,Z4165⟩⟩,⟨⟨(R u7 Z304 7),Z1735,(R u56 Z2757 56),Z3901⟩,⟨(R (R Z570 u28 28) u44 44),(R u101 Z1941 101),(R u125 (R u121 Z3137 121) 125),Z3986⟩,⟨(R u90 (R u82 Z895 82) 90),Z2261,Z3503,Z4094⟩,⟨Z1341,Z2435,Z3746,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u30 Z1509 30),(R u57 Z2490 57),Z3792⟩,⟨(R u7 Z343 7),Z1825,(R u56 Z2810 56),Z3928⟩,⟨(R (R Z701 u74 74) u94 94),Z2033,Z3319,Z4010⟩,⟨Z964,(R u101 Z2317 101),Z3591,Z4120⟩⟩,⟨⟨Z88,(R u63 Z1566 63),(R Z2615 u52 52),Z3859⟩,⟨Z453,(R u37 Z1880 37),(R u57 Z2920 57),Z3950⟩,⟨(R u32 Z761 32),(R (R Z2164 u105 105) u122 122),Z3384,Z4047⟩,⟨(R u30 Z1091 30),Z2362,Z3645,Z4142⟩⟩,⟨⟨Z161,(R u37 (R u1 Z1678 1) 37),(R Z2699 u120 120),Z3881⟩,⟨Z523,(R u37 Z1909 37),(R u57 Z3015 57),Z3970⟩,⟨Z799,(R Z2221 u123 123),Z3434,Z4082⟩,⟨(R u56 Z1195 56),Z2382,Z3696,(R u56 Z1195 56)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1753,(R u56 Z2765 56),Z3907⟩,⟨(R u92 Z582 92),(R u37 (R u7 Z1973 7) 37),Z3158,Z3990⟩,⟨(R u90 (R u82 Z904 82) 90),Z2265,Z3509,Z4100⟩,⟨(R Z1365 u28 28),Z2450,Z3758,(R Z1365 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u30 (R Z1525 u26 26) 30),(R u57 Z2506 57),Z3826⟩,⟨(R u71 Z367 71),(R (R Z1843 u44 44) u52 52),(R u63 Z2817 63),Z3934⟩,⟨(R u7 Z710 7),(R u57 Z2074 57),Z3324,Z4015⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z2335,Z3613,Z4126⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u63 Z1572 63),(R (R Z2641 u113 113) u123 123),Z3863⟩,⟨(R Z465 u26 26),(R u101 Z1891 101),(R u57 Z2927 57),Z3954⟩,⟨(R u32 Z770 32),(R (R Z2169 u74 74) u122 122),Z3390,Z4053⟩,⟨Z1129,Z2368,Z3653,Z4148⟩⟩,⟨⟨Z247,Z1723,(R u37 Z2712 37),Z3885⟩,⟨Z540,(R u101 Z1932 101),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3974⟩,⟨(R u1 Z823 1),Z2252,Z3443,Z4086⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2389,Z3716,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u71 Z322 71),Z1761,(R u56 Z2769 56),Z3914⟩,⟨(R Z620 u5 5),(R u101 (R u71 Z1999 71) 101),(R (R Z3210 u94 94) u122 122),Z3994⟩,⟨(R u90 (R u82 Z910 82) 90),Z2269,Z3519,Z4106⟩,⟨(R u92 (R u90 Z1423 90) 92),(R (R Z2461 u44 44) u64 64),Z3762,(R u92 (R u90 Z1423 90) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1556 32),(R (R (R Z2563 u18 18) u52 52) u58 58),Z3830⟩,⟨(R u1 Z398 1),Z1865,(R u56 Z2862 56),Z3940⟩,⟨(R u7 Z723 7),Z2124,Z3331,Z4038⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2345,Z3617,Z4132⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 (R u30 Z1608 30) 32),(R Z2645 u123 123),Z3873⟩,⟨Z497,(R u101 Z1898 101),(R u57 Z3001 57),Z3960⟩,⟨(R u32 Z775 32),(R Z2193 u44 44),Z3415,Z4057⟩,⟨(R u71 Z1174 71),Z2372,Z3661,Z4155⟩⟩,⟨⟨Z291,Z1728,(R u125 (R u101 Z2734 101) 125),Z3897⟩,⟨Z551,(R u101 Z1937 101),(R u92 Z3097 92),Z3980⟩,⟨(R Z833 u18 18),Z2257,Z3469,Z4090⟩,⟨(R u57 Z1250 57),(R u63 Z2401 63),Z3722,(R u57 Z1250 57)⟩⟩,⟨⟨(R u71 Z331 71),Z1787,Z2796,Z3920⟩,⟨Z632,(R u56 Z2023 56),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4001⟩,⟨Z921,(R u37 Z2278 37),Z3560,Z4111⟩,⟨(R u92 (R u90 Z1436 90) 92),Z2480,Z3776,(R u92 (R u90 Z1436 90) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u32 (R u30 Z1502 30) 32),Z2485,Z3784⟩,⟨(R u7 Z340 7),Z1814,Z2806,Z3925⟩,⟨(R u30 Z664 30),Z2029,(R (R (R Z3315 u96 96) u120 120) u127 127),Z4007⟩,⟨Z942,(R u101 Z2304 101),Z3578,Z4117⟩⟩,⟨⟨(R u82 (R u65 Z67 65) 82),(R u63 (R u32 Z1563 32) 63),(R (R Z2588 u113 113) u122 122),Z3837⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1870,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3947⟩,⟨(R u71 Z746 71),(R (R Z2141 u44 44) u58 58),Z3353,Z4043⟩,⟨(R Z1046 u5 5),Z2358,Z3633,Z4138⟩⟩,⟨⟨Z158,(R u37 (R u1 Z1666 1) 37),Z2681,Z3878⟩,⟨Z514,(R u37 Z1906 37),(R u63 (R u57 Z3012 57) 63),Z3967⟩,⟨Z788,(R Z2218 u105 105),Z3430,Z4063⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2377,Z3689,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u7 Z306 7),Z1749,Z2758,Z3902⟩,⟨(R (R Z571 u28 28) u44 44),Z1958,(R u125 (R u121 Z3138 121) 125),Z3987⟩,⟨(R u90 (R u82 Z899 82) 90),Z2262,Z3505,Z4097⟩,⟨(R Z1362 u28 28),Z2437,Z3754,(R Z1362 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 (R u30 Z1514 30) 32),(R u57 Z2493 57),Z3801⟩,⟨(R u7 Z344 7),Z1831,(R u63 (R u56 Z2811 56) 63),Z3929⟩,⟨(R Z702 u94 94),(R Z2060 u120 120),Z3321,Z4011⟩,⟨Z970,Z2329,Z3596,Z4121⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u63 Z1568 63),(R Z2616 u52 52),Z3860⟩,⟨Z455,(R u37 (R Z1888 u5 5) 37),(R u57 Z2921 57),Z3951⟩,⟨(R u32 Z764 32),(R (R (R Z2166 u74 74) u105 105) u122 122),Z3385,Z4048⟩,⟨(R Z1099 u18 18),Z2365,Z3647,Z4144⟩⟩,⟨⟨Z163,(R u101 (R u65 Z1692 65) 101),(R u37 Z2703 37),Z3882⟩,⟨Z531,(R u37 Z1910 37),Z3052,Z3971⟩,⟨(R Z805 u96 96),(R (R Z2222 u105 105) u123 123),Z3436,Z4083⟩,⟨(R u32 Z1196 32),Z2383,Z3708,(R u32 Z1196 32)⟩⟩,⟨⟨(R u71 Z319 71),Z1755,(R u56 Z2766 56),Z3908⟩,⟨(R u92 Z591 92),(R u37 (R u7 Z1974 7) 37),(R u30 Z3178 30),Z3991⟩,⟨(R u90 (R u82 Z905 82) 90),Z2266,Z3510,Z4103⟩,⟨(R Z1366 u28 28),(R (R Z2456 u44 44) u64 64),Z3759,(R Z1366 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1553,Z2541,Z3827⟩,⟨(R u71 Z369 71),(R (R Z1844 u44 44) u52 52),(R u63 Z2821 63),Z3935⟩,⟨(R u7 Z713 7),(R u57 Z2076 57),Z3325,Z4034⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z2340,Z3614,Z4127⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1601 u96 96) u127 127),(R (R Z2642 u113 113) u123 123),Z3864⟩,⟨Z493,(R u101 Z1892 101),(R u57 Z2928 57),Z3955⟩,⟨Z771,Z2170,Z3392,Z4054⟩,⟨(R u7 Z1139 7),Z2369,Z3654,Z4150⟩⟩,⟨⟨(R Z269 u5 5),Z1724,(R u37 Z2716 37),Z3886⟩,⟨Z546,(R u101 Z1933 101),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3975⟩,⟨(R u1 Z825 1),Z2253,Z3446,Z4087⟩,⟨(R u56 Z1201 56),(R u63 Z2392 63),Z3718,(R u56 Z1201 56)⟩⟩,⟨⟨(R u71 Z327 71),Z1763,Z2770,Z3916⟩,⟨(R Z621 u5 5),(R u101 (R u71 Z2000 71) 101),(R u63 Z3231 63),Z3996⟩,⟨(R u82 Z913 82),Z2270,Z3524,Z4107⟩,⟨(R u92 (R u90 Z1424 90) 92),Z2464,Z3763,(R u92 (R u90 Z1424 90) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 (R u32 Z1557 32) 63),(R (R (R Z2565 u18 18) u52 52) u58 58),Z3831⟩,⟨(R u1 Z401 1),Z1866,(R u56 Z2863 56),Z3941⟩,⟨Z728,Z2126,Z3333,Z4039⟩,⟨Z1023,Z2346,Z3618,Z4133⟩⟩,⟨⟨Z141,(R u32 (R u30 Z1609 30) 32),(R (R Z2646 u113 113) u123 123),Z3874⟩,⟨Z499,(R u101 Z1899 101),(R u57 Z3002 57),Z3961⟩,⟨Z776,(R Z2194 u44 44),Z3417,Z4058⟩,⟨Z1177,Z2373,Z3663,Z4156⟩⟩,⟨⟨Z293,Z1729,Z2753,Z3898⟩,⟨Z557,(R u101 Z1938 101),(R u92 Z3098 92),Z3982⟩,⟨(R u82 (R u65 Z840 65) 82),Z2258,Z3483,Z4091⟩,⟨(R u57 Z1251 57),Z2404,Z3724,(R u57 Z1251 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1788,Z2797,Z3921⟩,⟨Z635,(R u56 Z2025 56),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4003⟩,⟨Z922,(R u37 Z2285 37),Z3572,Z4112⟩,⟨(R (R u92 Z1445 92) u96 96),Z2481,Z3778,(R (R u92 Z1445 92) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467953 ok2467953)
