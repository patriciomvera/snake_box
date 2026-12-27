import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 117660629778496) (lf 2113570) (lf 2113570)) (lf 1433647) (lf 62128917192777) (lf 110620845065368920025317422)) (node (node (lf 9731940489) (lf 138553766936676) (lf 9731940489) (lf 9731940489)) (lf 1499191) (lf 6376087579) (lf 8255135803)) (node (lf 6375596055) (lf 106115691405495) (lf 123709958095008) (lf 3309863)) (node (lf 11745419427) (lf 8486466157489704943750) (lf 1080992019110461640) (lf 17046757502))) (node (node (node (lf 13221798021) (lf 16913031292) (lf 13221798021) (lf 13221798021)) (lf 12819226795) (lf 8265082710607389065360) (lf 9372022478413690945710)) (node (lf 945853788618670227) (lf 9076653869361651826838) (lf 123709890978005) (lf 69827243663423)) (node (lf 53330676293663) (lf 7084410014100092207262) (lf 8634112179769926238370) (lf 3227975)) (node (lf 15637733513) (lf 647245) (lf 1941613) (lf 17046896766))) (node (node (node (lf 110511187435657) (lf 15033172047) (lf 110511187435657) (lf 110511187435657)) (lf 11216124835161333678096) (lf 14295908548) (lf 1085498367919390896)) (node (lf 88520954929289) (lf 855787295844221082) (lf 69825498701911) (lf 3219847)) (node (lf 2617548835) (lf 869299194305118368) (lf 1062977070778040484) (lf 3244383)) (node (lf 102815948431523) (lf 1679437) (lf 68726792233005) (lf 102266795671606))) (node (node (node (lf 1302673) (lf 16107864176) (lf 1302673) (lf 1302673)) (lf 132504104607889) (lf 999917328870719638) (lf 135255098540210)) (node (lf 102265185853586) (lf 69823350956091) (lf 140202699612319) (lf 3211535)) (node (lf 6778298403) (lf 117111478853765) (lf 9076870068535266394310) (lf 1245319)) (node (lf 59926672416805) (lf 15906480269) (lf 130307497500845) (lf 109963645616186)))) (node (node (node (node (lf 1597573) (lf 131954281152576) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 101553901283135817486237712) (lf 140203907735787)) (node (node (lf 10805715081) (lf 139653412798566) (lf 10805715081) (lf 10805715081)) (lf 34088551858214) (lf 14967070931) (lf 8389607532)) (node (lf 12819112095) (lf 106115691372719) (lf 1859683) (lf 3178801)) (node (lf 15503581351) (lf 360328107062231048) (lf 8255283307) (lf 12886147136))) (node (node (node (lf 1368199) (lf 14228717640) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 6107619411) (lf 62129722499121)) (node (lf 152837887868951) (lf 12416639129) (lf 139103322218709) (lf 69827176546366)) (node (lf 53330676293649) (lf 35738356162593) (lf 55531981545509) (lf 3244363)) (node (lf 15637717129) (lf 876635) (lf 68726792478821) (lf 13087637548))) (node (node (node (lf 3020038157) (lf 15435874383) (lf 3020038157) (lf 3020038157)) (lf 12953460911) (lf 52232775720983) (lf 1007699)) (node (lf 101165808427158) (lf 106115557187757) (lf 52232909938719) (lf 3285391)) (node (lf 3422871587) (lf 1614019) (lf 1062977070777794724) (lf 3244397)) (node (lf 129204361715875) (lf 5436448781) (lf 132507057873069) (lf 12214460470))) (node (node (node (lf 1433735) (lf 125358687682646) (lf 1433735) (lf 1433735)) (lf 483379) (lf 9076798001593970114710) (lf 16577781975)) (node (lf 6241394715) (lf 69823350956079) (lf 9371950412022486253726) (lf 3326223)) (node (lf 15369281699) (lf 125908377182341) (lf 9076870068535266164902) (lf 12886007872)) (node (lf 130304812884139) (lf 647239) (lf 8855504637150434525356) (lf 117660227125306)))) (node (node (node (node (lf 1597587) (lf 1597519) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 132506252353741) (lf 140203907735727)) (node (lf 14027071633) (lf 100617327796375) (lf 1810525) (lf 139104127525053)) (node (lf 14966579355) (lf 140200686117023) (lf 7181492323) (lf 3326257)) (node (lf 8486322024707295297670) (lf 114912455614661) (lf 4501501009324950700074) (lf 1695896))) (node (node (node (lf 17717329929) (lf 126457259802696) (lf 17717329929) (lf 17717329929)) (lf 62125695688749) (lf 14295916691) (lf 62129655382064)) (node (lf 100615985504407) (lf 279255615845777434) (lf 1008927827197329612) (lf 140204243271902)) (node (lf 106113677861009) (lf 4362469408) (lf 55531914428452) (lf 3178833)) (node (lf 1044931881714614408) (lf 1794253) (lf 62129722662989) (lf 14228488236))) (node (node (node (lf 112159850864772) (lf 16912449615) (lf 112159850864772) (lf 112159850864772)) (lf 11879686289) (lf 423386749323591750) (lf 679987)) (node (lf 1269787) (lf 105565801365676) (lf 123710025195735) (lf 3178761)) (node (lf 11476983971) (lf 1613893) (lf 60480052543558) (lf 3244399)) (node (lf 1053937981860438178) (lf 14027432133) (lf 139104396091621) (lf 123157516910646))) (node (node (node (lf 927837191354318982) (lf 139652339056726) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550856883) (lf 6510288969) (lf 8523849851)) (node (lf 50579682574348) (lf 69823216705591) (lf 436900847076114464) (lf 3277079)) (node (lf 15369281669) (lf 1630279) (lf 15638257893) (lf 1695879)) (node (lf 103915460010125) (lf 1695943) (lf 1957999) (lf 131953878499386)))) (node (node (node (node (lf 11074084997) (lf 15033983072) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 123709085524113) (lf 9372026984762366017742)) (node (lf 12013723795) (lf 7010591510958326464662) (lf 68725987057741) (lf 139104060407996)) (node (lf 8191210140627843104918) (lf 140200551866543) (lf 15369789603) (lf 3178821)) (node (lf 11879637129) (lf 8560226109437932765320) (lf 16040943843) (lf 15302066276))) (node (node (node (lf 10268778629) (lf 1736783) (lf 10268778629) (lf 10268778629)) (lf 62125695672337) (lf 8043744303020015894674) (lf 132507057856721)) (node (lf 118209782145171) (lf 549471593488007194) (lf 1826911) (lf 1148553160883421374)) (node (lf 864779649745617040) (lf 106115691323553) (lf 130307766132933) (lf 3227987)) (node (lf 1400875) (lf 1794243) (lf 62129722466349) (lf 126455380754476))) (node (node (node (lf 647199) (lf 14363033686) (lf 647199) (lf 647199)) (lf 132503030833297) (lf 122609976631495) (lf 2023603)) (node (lf 102815008776339) (lf 1564735) (lf 123710025162911) (lf 3326217)) (node (lf 8338730055520019054755) (lf 117111747322053) (lf 495452590436827174) (lf 3252619)) (node (lf 1417261) (lf 15906480325) (lf 139104396091565) (lf 138550679928886))) (node (node (node (lf 3288604689) (lf 138553498501216) (lf 3288604689) (lf 3288604689)) (lf 12550824083) (lf 8255152219) (lf 8523833451)) (node (lf 6375612447) (lf 69823216672799) (lf 123710025212065) (lf 3195173)) (node (lf 56628540137507) (lf 1468229559387799623) (lf 132506789388489) (lf 15301927012)) (node (lf 8707655931444491223180) (lf 53331750395977) (lf 62129856897071) (lf 109964048269376))))) (node (node (node (node (node (lf 1106053) (lf 123158187999296) (lf 1106053) (lf 1106053)) (lf 3288719403) (lf 53331750363153) (lf 110621361578709332567638062)) (node (node (lf 10805715085) (lf 139653278580836) (lf 10805715085) (lf 10805715085)) (lf 34638307680279) (lf 14967087323) (lf 114248139091603012690067514)) (node (lf 6375858207) (lf 106115691405487) (lf 1013431976714698912) (lf 3326247)) (node (lf 12282290339) (lf 1646665) (lf 1925227) (lf 11543969836))) (node (node (node (lf 882795696314450053) (lf 17047249022) (lf 882795696314450053) (lf 882795696314450053)) (lf 16040452267) (lf 8855378520966094717072) (lf 1974385)) (node (lf 1237015) (lf 9076653868811560468630) (lf 139103322218715) (lf 69827243532351)) (node (lf 4362346513) (lf 9371810785588751483038) (lf 1876069) (lf 3342663)) (node (lf 12416589989) (lf 876621) (lf 62129722712165) (lf 100067101294636))) (node (node (node (lf 13490069641) (lf 15034081376) (lf 13490069641) (lf 13490069641)) (lf 11879702701) (lf 120960574963908) (lf 1085498367650955440)) (node (lf 101715094462601) (lf 855787295844155546) (lf 53332690001951) (lf 3227907)) (node (lf 2885984291) (lf 869299194305052832) (lf 8707908163813707907236) (lf 3277151)) (node (lf 129204227498147) (lf 5436448837) (lf 110016382146554406048989228) (lf 105565330604086))) (node (node (node (lf 1433745) (lf 16913170556) (lf 1433745) (lf 1433745)) (lf 8855301943827497320592) (lf 1108007568553951382) (lf 17114783975)) (node (lf 119857371898002) (lf 35738356211759) (lf 140202699579551) (lf 3244303)) (node (lf 6778363941) (lf 125907571875973) (lf 9076870068535266394278) (lf 11543830572)) (node (lf 216197523944275980) (lf 8707854109071898083468) (lf 139104127393965) (lf 12482895930)))) (node (node (node (node (lf 1204359) (lf 138551351017536) (lf 1204359) (lf 1204359)) (lf 3154468903) (lf 101553901350691461298487312) (lf 132507192090799)) (node (node (lf 11879456905) (lf 138554572243056) (lf 11879456905) (lf 11879456905)) (lf 34088551858198) (lf 14967070875) (lf 8389607516)) (node (lf 14966595743) (lf 106115691372703) (lf 6913040483) (lf 3211569)) (node (lf 15503646887) (lf 396356904081195016) (lf 7449960547) (lf 1597592))) (node (node (node (lf 1630343) (lf 117661166649416) (lf 1630343) (lf 1630343)) (lf 8781505959783715651750) (lf 185823505596499) (lf 62129789829200)) (node (lf 87421443301523) (lf 12953526425) (lf 139103322218701) (lf 69827176415294)) (node (lf 106113677910169) (lf 4362584112) (lf 59930162274341) (lf 3260747)) (node (lf 15637815433) (lf 1486246157188972620) (lf 59930565189677) (lf 109962706092076))) (node (node (node (lf 1207006484530069517) (lf 15436734566) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 16174686383) (lf 52232641470487) (lf 1007667)) (node (lf 101165338640520) (lf 139101174472891) (lf 69825364418591) (lf 3293443)) (node (lf 11208532131) (lf 1630403) (lf 1892455) (lf 3309933)) (node (lf 129205167055019) (lf 6241755205) (lf 139104127639781) (lf 13893025846))) (node (node (node (lf 1433759) (lf 126458199326806) (lf 1433759) (lf 1433759)) (lf 417827) (lf 53332287348809) (lf 16577781943)) (node (lf 761883) (lf 69823350956063) (lf 1843297) (lf 3162391)) (node (lf 125905692565667) (lf 7822338331541218279556) (lf 9076870067985174806694) (lf 1597575)) (node (lf 103915728511117) (lf 778319) (lf 9298240007368015970476) (lf 123157785346106)))) (node (node (node (node (lf 1597603) (lf 1695939) (lf 1597603) (lf 1597603)) (lf 7449468967) (lf 123709085556881) (lf 140203773485287)) (node (lf 14027202705) (lf 105015642742935) (lf 68725987057755) (lf 16980476124)) (node (lf 12819095703) (lf 105015911309487) (lf 6913024035) (lf 3244351)) (node (lf 11879637157) (lf 110514274869385) (lf 16040960235) (lf 1736856))) (node (node (node (lf 84122371432581) (lf 131954818023496) (lf 84122371432581) (lf 84122371432581)) (lf 62126769446959) (lf 14698602707) (lf 132507192107241)) (node (lf 118208171548823) (lf 549473243359494186) (lf 1135030266232520916) (lf 140204243271870)) (node (lf 123705863905425) (lf 106115691421881) (lf 486444291670442020) (lf 3211601)) (node (lf 1044936279761125512) (lf 1925325) (lf 62129722662957) (lf 117659287601196))) (node (node (node (lf 112161729937549) (lf 16913129596) (lf 112161729937549) (lf 112161729937549)) (lf 16174686381) (lf 423386749323591702) (lf 67076786634802)) (node (lf 3959676955) (lf 138551351550138) (lf 140202833862875) (lf 3211529)) (node (lf 12013854883) (lf 55530505183301) (lf 60480052543526) (lf 3285391)) (node (lf 1053944579064430763) (lf 14832771277) (lf 132507057823949) (lf 125356540198966))) (node (node (node (lf 1187857) (lf 125359358771296) (lf 1187857) (lf 1187857)) (lf 12282388643) (lf 1794139) (lf 8389615723)) (node (lf 2214846491) (lf 69823216705583) (lf 436900846807679008) (lf 3326231)) (node (lf 125905692565637) (lf 56630687899719) (lf 132506789404873) (lf 1736839)) (node (lf 130304812884109) (lf 1827023) (lf 62129856929895) (lf 138550948364346)))) (node (node (node (node (lf 13221568645) (lf 15302418532) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 132505178546321) (lf 8855513644349823500462)) (node (lf 14161207443) (lf 9076653869361651925158) (lf 6510321741) (lf 139104060407996)) (node (lf 1318945) (lf 140200551866527) (lf 15772475619) (lf 3227973)) (node (lf 15637815463) (lf 1044945627757707400) (lf 16040943787) (lf 15436284006))) (node (node (node (lf 110511187370117) (lf 1736911) (lf 110511187370117) (lf 110511187370117)) (lf 62126769446929) (lf 121510330785989) (lf 1085498367919587536)) (node (lf 118209782210711) (lf 105016045559979) (lf 53332690034775) (lf 3162371)) (node (lf 1008894837821472912) (lf 106115557105825) (lf 130307766132901) (lf 3277139)) (node (lf 58827831877675) (lf 1925315) (lf 68726792429645) (lf 131952938975276))) (node (node (node (lf 647215) (lf 15034122336) (lf 647215) (lf 647215)) (lf 12953460881) (lf 118211661586583) (lf 1859795)) (node (lf 120407194820755) (lf 35738356244535) (lf 140202833862815) (lf 3178765)) (node (lf 1351717) (lf 125907840344261) (lf 131407277777123) (lf 3187075)) (node (lf 26941055131685) (lf 13758931085) (lf 132507057627309) (lf 139650191573046))) (node (node (node (lf 5436088337) (lf 139653010145376) (lf 5436088337) (lf 5436088337)) (lf 837769598262853778) (lf 6241869851) (lf 8523833435)) (node (lf 4228112411) (lf 96111964126363120197550110) (lf 123709890896033) (lf 3227941)) (node (lf 56628540203047) (lf 127008023060679) (lf 16175145189) (lf 15436144742)) (node (lf 8707709976289488486540) (lf 62127843418185) (lf 69826572574767) (lf 12885549120))))) (node (node (node (node (node (lf 1204357) (lf 125357211287616) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 62127843385361) (lf 110621361574202983892762670)) (node (node (lf 11879456909) (lf 131956831289446) (lf 11879456909) (lf 11879456909)) (lf 30239992635415) (lf 14832853203) (lf 2072701)) (node (lf 10805829787) (lf 106115691405471) (lf 123709957996704) (lf 3244331)) (node (lf 15503515811) (lf 44535120453701) (lf 7449976939) (lf 12215058486))) (node (node (node (lf 1122439) (lf 13422420040) (lf 1122439) (lf 1122439)) (lf 12819226791) (lf 8855446076609906966672) (lf 62129856946225)) (node (lf 47832447049751) (lf 12953526455) (lf 139103053766869) (lf 69826438225983)) (node (lf 6509830161) (lf 9371806279240076607646) (lf 59930162520133) (lf 3162443)) (node (lf 11879620745) (lf 745551) (lf 68727060930667) (lf 102266124582956))) (node (node (node (lf 13490135177) (lf 15301640271) (lf 13490135177) (lf 13490135177)) (lf 106114751783085) (lf 14765695172) (lf 1085497268139327664)) (node (lf 828750302635278472) (lf 846779546229620890) (lf 69825498701855) (lf 3252619)) (node (lf 6644080675) (lf 869299194036617376) (lf 1044961022799544484) (lf 3318163)) (node (lf 129205167038635) (lf 6241787981) (lf 132507057873125) (lf 13087719478))) (node (node (node (lf 1695889) (lf 17047388286) (lf 1695889) (lf 1695889)) (lf 1466419) (lf 1108003719927611542) (lf 17114783959)) (node (lf 119859250970779) (lf 35738356211743) (lf 8265145767599913156766) (lf 3260687)) (node (lf 1315106069726666786) (lf 125908377247941) (lf 8781695141208057757862) (lf 12214919222)) (node (lf 486415151055323172) (lf 1695823) (lf 9298240007368016167116) (lf 13893058618)))) (node (node (node (node (lf 1335431) (lf 139650862661696) (lf 1335431) (lf 1335431)) (lf 4228243499) (lf 123709085556937) (lf 140203907735783)) (node (node (lf 14026940553) (lf 139654083887216) (lf 14026940553) (lf 14026940553)) (lf 30239925518358) (lf 14698569883) (lf 68727664902236)) (node (lf 10671579287) (lf 140200686117047) (lf 7181475939) (lf 3244337)) (node (lf 127005875298467) (lf 396360752573235208) (lf 8255299691) (lf 13423018056))) (node (node (node (lf 1122313) (lf 123158724870216) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 14430150867) (lf 62129789829168)) (node (lf 100615582834835) (lf 105565532897432) (lf 139103053717709) (lf 69826371108926)) (node (lf 123705863954585) (lf 4362584096) (lf 59380406698052) (lf 3293515)) (node (lf 828759099600830600) (lf 1695949) (lf 68726792478765) (lf 11543371820))) (node (node (node (lf 95117487743109) (lf 16107044943) (lf 95117487743109) (lf 95117487743109)) (lf 132504104607919) (lf 47834326425623) (lf 811091)) (node (lf 828750302635278472) (lf 139100906021037) (lf 105784551419033653416149022) (lf 3326211)) (node (lf 11476967587) (lf 1728707) (lf 61029808365639) (lf 3162479)) (node (lf 129205167022243) (lf 7315497029) (lf 130307900350637) (lf 14228570166))) (node (node (node (lf 1695903) (lf 131955757547606) (lf 1695903) (lf 1695903)) (lf 3959873587) (lf 6510288983) (lf 16577650871)) (node (lf 270349) (lf 34638576148527) (lf 436900847076180048) (lf 3211543)) (node (lf 11611185285) (lf 8412634141899923931268) (lf 132506789404901) (lf 13422878792)) (node (lf 130304812916909) (lf 909391) (lf 9298226494919463764140) (lf 125356808634426)))) (node (node (node (node (lf 873787397950718084) (lf 1736899) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 132505178579089) (lf 140203773485231)) (node (lf 7674638256168252833928) (lf 135802505322647) (lf 6510321755) (lf 16980476092)) (node (lf 14966579351) (lf 105015911309471) (lf 15504023779) (lf 3277119)) (node (lf 11208532105) (lf 1044949476249747652) (lf 15906726115) (lf 14362542166))) (node (node (node (lf 9731907717) (lf 138551887888456) (lf 9731907717) (lf 9731907717)) (lf 35737416605713) (lf 14430134419) (lf 132507192107217)) (node (lf 118209782161559) (lf 549473243359494170) (lf 1135030266232520908) (lf 140204243140798)) (node (lf 123708011454617) (lf 106115691421873) (lf 59380406452260) (lf 3244369)) (node (lf 1044936280432230536) (lf 1794255) (lf 68727060930637) (lf 123156845821996))) (node (node (node (lf 112161729912964) (lf 17046683727) (lf 112161729912964) (lf 112161729912964)) (lf 106114751766673) (lf 396364601467912214) (lf 2023651)) (node (lf 6107389979) (lf 138551150198956) (lf 123710025195679) (lf 3227913)) (node (lf 12013887651) (lf 178125984563269) (lf 56631426072614) (lf 3309935)) (node (lf 1053944578930204834) (lf 15906513101) (lf 132507057823917) (lf 126456051843126))) (node (node (node (lf 3288473609) (lf 126458870415456) (lf 3288473609) (lf 3288473609)) (lf 12282388627) (lf 6376104027) (lf 8389615707)) (node (lf 2214846487) (lf 69823216705567) (lf 436899747296051232) (lf 3277083)) (node (lf 1026915284114751620) (lf 1468220762757857351) (lf 16175145191) (lf 14362402902)) (node (lf 6936768500368374268044) (lf 1958095) (lf 69826572574827) (lf 139650460008506)))) (node (node (node (node (lf 11074117765) (lf 15436636262) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 132506252353681) (lf 9372026984762365821102)) (node (lf 12013756563) (lf 9076653869361651925142) (lf 8389402717) (lf 2089087)) (node (lf 4362346527) (lf 140200551833775) (lf 15504007331) (lf 3342661)) (node (lf 12416508041) (lf 1044949476249747592) (lf 15772442795) (lf 16107372656))) (node (node (node (lf 13490004101) (lf 14362001487) (lf 13490004101) (lf 13490004101)) (lf 11215908654132681342992) (lf 120960574963908) (lf 1085498367919587504)) (node (lf 7895918115861830975622) (lf 103916399648939) (lf 69825498701915) (lf 3187075)) (node (lf 1008911880453079184) (lf 7121298999747529801888) (lf 130307497435301) (lf 3342675)) (node (lf 10994736874783114616866) (lf 1925339) (lf 68726792429613) (lf 138550008840236))) (node (node (node (lf 1216014783430770704) (lf 15302557796) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 16174817457) (lf 122609976533143) (lf 1859763)) (node (lf 120409073901723) (lf 35738356244527) (lf 140202699612375) (lf 3195149)) (node (lf 3020202019) (lf 112713432342661) (lf 131407143526567) (lf 3219847)) (node (lf 59926403964965) (lf 15906611405) (lf 139104127590605) (lf 105565599039546))) (node (node (node (lf 5436219409) (lf 126459138850916) (lf 5436219409) (lf 5436219409)) (lf 417829) (lf 6376087635) (lf 8523833403)) (node (lf 6375596059) (lf 96114251527134608588390430) (lf 123709958095056) (lf 3211559)) (node (lf 1324087980348203042) (lf 7896134315035445444742) (lf 15638241481) (lf 16107233392)) (node (lf 8707709974640019669132) (lf 62128917192781) (lf 69826438324327) (lf 13893107776))))) (node (node (node (node (node (lf 1335429) (lf 126456722931776) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 62128917192721) (lf 132507192090855)) (node (node (lf 14026940557) (lf 138553901154406) (lf 14026940557) (lf 14026940557)) (lf 34638307581975) (lf 14832853147) (lf 68727664902236)) (node (lf 10805829783) (lf 140200686117051) (lf 123709823778976) (lf 3309867)) (node (lf 12282355879) (lf 396360752573235268) (lf 7315742819) (lf 12483493946))) (node (node (node (lf 1237127) (lf 13893173320) (lf 1237127) (lf 1237127)) (lf 16040452263) (lf 1728595) (lf 62129856716849)) (node (lf 152835740385303) (lf 106115288719513) (lf 123709890928845) (lf 69827176546398)) (node (lf 6510092321) (lf 1581121) (lf 59930162520101) (lf 3195211)) (node (lf 15637815461) (lf 876623) (lf 62129722712109) (lf 105564659515436))) (node (node (node (lf 7379382255801213173892) (lf 15302516836) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030849709) (lf 1761367) (lf 1007715)) (node (lf 87971199107208) (lf 855786745484361882) (lf 69825364451415) (lf 3260675)) (node (lf 2886000675) (lf 869298094524989600) (lf 1062975421309026468) (lf 3342687)) (node (lf 102816082649251) (lf 7315529805) (lf 139104396091627) (lf 109963377180726))) (node (node (node (lf 1302663) (lf 123159664394326) (lf 1302663) (lf 1302663)) (lf 450611) (lf 1108007568553853078) (lf 17114783927)) (node (lf 270363) (lf 69823350956087) (lf 9371954918371161129118) (lf 3293455)) (node (lf 11611185315) (lf 117111747289221) (lf 9076843046387410583718) (lf 12483354682)) (node (lf 130304007577771) (lf 663631) (lf 9298240007368016167084) (lf 14228602938)))) (node (node (node (node (lf 1335443) (lf 13423370312) (lf 1335443) (lf 1335443)) (lf 7449468971) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 11879587985) (lf 139654889193596) (lf 11879587985) (lf 11879587985)) (lf 101717107957927) (lf 999920078253867162) (lf 8389492828)) (node (lf 12819095707) (lf 140200686117039) (lf 6778806307) (lf 3309873)) (node (lf 127005875364007) (lf 396360752573218824) (lf 7449960491) (lf 1245263))) (node (node (node (lf 17716871177) (lf 125357748158536) (lf 17716871177) (lf 17716871177)) (lf 35737416622125) (lf 14698586323) (lf 62129789599792)) (node (lf 118207768879251) (lf 1531963) (lf 9298167940976811344076) (lf 140203773386943)) (node (lf 123708011454623) (lf 35738289045536) (lf 59380406698020) (lf 3342667)) (node (lf 1044936280432230564) (lf 1679555) (lf 68727060930661) (lf 13892943916))) (node (node (node (lf 112711552868493) (lf 16107823216) (lf 112711552868493) (lf 112711552868493)) (lf 12953460909) (lf 52232641372183) (lf 811059)) (node (lf 101165808427144) (lf 139101174472877) (lf 105785658228184424664121374) (lf 3350935)) (node (lf 12013838499) (lf 1859779) (lf 61029808136231) (lf 3211631)) (node (lf 837765199746654370) (lf 7315628109) (lf 139104127639725) (lf 117659958689846))) (node (node (node (lf 1695919) (lf 138552827412566) (lf 1695919) (lf 1695919)) (lf 3691405347) (lf 5973401673) (lf 1144050110474928310)) (node (lf 761889) (lf 34638576148511) (lf 436900847076180000) (lf 3227927)) (node (lf 15369347237) (lf 8412670172895966150788) (lf 128108608659657) (lf 1105999)) (node (lf 130304007577741) (lf 1712335) (lf 9298240007367613317292) (lf 126456320278586)))) (node (node (node (node (lf 9463472261) (lf 14362894422) (lf 9463472261) (lf 9463472261)) (lf 11879702699) (lf 132506252353737) (lf 140203773452463)) (node (lf 10403111059) (lf 135801968320663) (lf 8389369947) (lf 16980345020)) (node (lf 14966841503) (lf 140200551866551) (lf 15772459235) (lf 3350935)) (node (lf 15637733541) (lf 936859236700815496) (lf 15906726059) (lf 15033630816))) (node (node (node (lf 110510650499205) (lf 139651399532616) (lf 110510650499205) (lf 110510650499205)) (lf 62126769446957) (lf 14698569875) (lf 132507192107185)) (node (lf 100615985488019) (lf 549473243359428634) (lf 1135030266232471756) (lf 140203706269886)) (node (lf 123708011454609) (lf 106115691421857) (lf 130307497681093) (lf 3342673)) (node (lf 1044936280432214152) (lf 1925327) (lf 68727060930605) (lf 125355869110316))) (node (node (node (lf 647185) (lf 17047347326) (lf 647185) (lf 647185)) (lf 132504104607917) (lf 423386749323493398) (lf 2023635)) (node (lf 1270064576834289691) (lf 138551351550124) (lf 140202833862871) (lf 3293449)) (node (lf 15235113123) (lf 178127595208773) (lf 60480052314150) (lf 3342703)) (node (lf 1053944579064422562) (lf 14832738501) (lf 139104396091597) (lf 131953610063926))) (node (node (node (lf 5435957257) (lf 131956428636256) (lf 5435957257) (lf 5435957257)) (lf 12550824099) (lf 6241869907) (lf 8389615675)) (node (lf 4228128799) (lf 69823216672815) (lf 123710025212113) (lf 3178789)) (node (lf 1368103) (lf 1468229558850879559) (lf 15638257865) (lf 15033491552)) (node (lf 8707709976289488486564) (lf 1712209) (lf 69826572574823) (lf 13087801408)))) (node (node (node (node (lf 13221601413) (lf 16107724912) (lf 13221601413) (lf 13221601413)) (lf 11745452199) (lf 8855446076609906966728) (lf 9372026984762097385646)) (node (lf 14161240211) (lf 9076626847213796245654) (lf 8389369933) (lf 69827243663455)) (node (lf 6509830175) (lf 140200551833759) (lf 15772442787) (lf 3211591)) (node (lf 15637880999) (lf 1044949476249731208) (lf 1071986469458690218) (lf 16912679036))) (node (node (node (lf 10268844169) (lf 14362992726) (lf 10268844169) (lf 10268844169)) (lf 11216124826914795126800) (lf 14765695186) (lf 8892402629997261095088)) (node (lf 7896026205551422750854) (lf 855787295844221098) (lf 53332690034719) (lf 3195139)) (node (lf 1335331) (lf 869299194305118384) (lf 1062977070778040516) (lf 3211615)) (node (lf 102816082665643) (lf 1053962173398220994) (lf 59930162339885) (lf 139649520484396))) (node (node (node (lf 1187975) (lf 15436775526) (lf 1187975) (lf 1187975)) (lf 16174686353) (lf 1108007568553951430) (lf 1728691)) (node (lf 120409073868947) (lf 35738356244511) (lf 122610245099679) (lf 3162383)) (node (lf 55528357404707) (lf 125908377215173) (lf 131407143297191) (lf 3309947)) (node (lf 26941055082509) (lf 14832738445) (lf 139104127590573) (lf 13087752250))) (node (node (node (lf 2951695242168969035784) (lf 131956697071716) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 409636) (lf 8255168603) (lf 8255266875)) (node (lf 4228112407) (lf 96114251522628260181950494) (lf 1013431976714698912) (lf 3227943)) (node (lf 1324114368627269666) (lf 8486430125394151096454) (lf 16175145161) (lf 16912539772)) (node (lf 8707709976289488437388) (lf 53331750395921) (lf 69826438291503) (lf 14228652096))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x332543c03f01292a161fa83ef0c852a0e2de85b710fd2a06200863094ff062430b8562896f15e429f44b3896e0ec425949db807a276a53ec6710d1529ee28a8a5494f309741a24a778ece01c253ac0a30972118a539c5150a2e1882538c59b03a129be0b8854094db07040ac4a6b84be29a602181b494cf10a425d845094cb19c43554a6386aa298638c8a5f8eb61aec000471b8eb21c6a52ec2050c59296e02281b494b3028c22a46d58eb21b5252bc045073d2956331860d0ac1294e331851d0cc129461b9838693cb0d3434b8695090a2792527c5d70d2524f6152893c949b1194233843309cd292e127833e94930f7c0284a478cee291624e868a8e5f1cbc1d54a43885a1102520c5930c8528fe2d08698947b099c1464a3b8cae10f251cc29d033a0a8a51bc42d087d28d6252848e926b0a7c14e8225126928ce32d856a9463197c2204a2f82b606b2516c045073528ae2888513116928a62d08546944f0dcc2aa424584aa09140384a25889e0e32457c23d115e0172370c6e100b9288e1b98a218a16154250fc2d9068928761a8838a9437102402e87310eb61b7a50cc0af0141285e0c5829a942b049c1984a1387b6151a508c56d0a81283e20084f4941b02e414f47298e520eaa505c0b508c9282605a829c940f0b6414d4a05816a0aa414e4a038ae21502500c25d0c8927fe06081ac93fb15fc322472b83060a6a364c3ab0d921caa4fdc21f02a2075a4fcc3630a8927de323852e83fb0b340e281fc937b14542b889bc93eb274c0b881b30a8215141ec801b06d523ae09688ea93e702d414f49f18a2a19a41bd856f0acd27be2db88b293db15c40d749eb8a5e191c34449e9894a26fa4f3c27106020b024f2c3dd0b2e0efa4f1c48701c52786098825b05560d124efc6590cc60afc16081c50222186c35b42ff80ba0bfc38ac6e50ea61c524eec5af0d11276e0b881b293b3023c03849d786ca10f24eac51506be15bc2a249d382e20da42a249d18a2a184c2e585630d66167c2a0818503120c1c0b781ce939f18244e549cd8b8e181c31d49cb8b8e18ea4e4c6070a3615824e3c4d10866117a4e2c0b100e1270e09a85069383046c19649bf885e10f24dec1690a8126ee1258070937317144dbc5170a7d26d601d8361073526ce306818b0ac5117600f80c708ba0e5a4d8c261049a01c24d7c41b00e126b620e85048e4b023c10e80708d7b1af439283aa935717dc26086ac915b22b414446bf8eba1afa4d4c3810aee0df24d3c2c109161ae24d2c6710d11268e2c2858b0a592686088848b09cd267e1c58077070d267633e82b29337192c35549998c22092c3214979849e25e24cbc2f10515265609a8346932717f435349918c961a2a4c1c1bf1305263e11281b4931b0d7c29f498b8bee18aa4c4c37b08d1261e28c8540930b1c9c1d5498386260afa4c0c4db0d6925fe18c831b00e125f640285d1101125ee26b86650d6925e60b381ac8d9f1bcc1d586cf0e5d24fe181893e92ef13043554975862e0a724b9c18706260a624b8c65b087d25be206850692db0c3c188807092d706d40a581b692d30c0414e4967830e01c24b2c25302de06da4b1c1690365258628a853e92bf177c2a0495d8ba215024adc4910d25256612985d90c89255e1ec83d70d2525560c581b292a71834359495186f619a4232494f8ce216f4344494d8cee1a2a4a5c35f0a8925260c18273053d251e2858530928b0c3433386b2928700544a0c34906960e6a49fc30500e124f60c3893392660c2449dc659054124e60c18273053124de10d8935821201c2499c309053124c61248187036924be1248070925b06dc0da814b02e924ae217843e92530e741cd83d106dd249e09a80c6924b196c220492386f6159a490c921049e094c40449218f4e09743dd491f8bbe1a5248ec16f0afa06c248dc4d5091d205640a80149233105c1ce49178cb610f248ac773107601c2489c43101411f7e3ef876700292446402813510e5243e12e863c921b20bc2bd88329217097432146eb8eb61baa484c11101c5241e17886aa920b01741d586e10eba1c9a481c3bd096924061a8844091ff12a421f48fd85ce0caa47dc42d08c923e609384ee91ef14542b8856291eb10b423148f3885a117a478c5a10d1123be218843e91db056c0db48eb826601c245dc30d117523a6213865291cf04ac03848e584ba04ac1a248e3811a06c2470c7230dd3017436786e891bf127427748dd82b609fa46dc16304fd23660a8819091770aac188825d00e200fc45d48d784ce0a2246ac1ff03f605340eb40e9856a1a2c074832c91a710dc33046c58af6097c0db808d0c891b0e00086c50d8523460b188cf8a1614ba466c26904fd232e133827e9193028c14548c7861a0c5c16848c585b2230e093832c918301840318320917f12a434948bd855604c401f80c4917706d40db814b032122e620e825f0c8522de1e588b587561cbc366c0010d9e1b32459c6770d1122c602e823f115f1b7c3ad8708915b05ec0bc88ab80ba1b84360c6c10d7e0002454c575031606d2453c14d03a20eee1dd8014914b193c14448a382f617e42a948a188a61944145489f87fa126c27a489d892a12ec277489b913611b4238882a9137219c237882c913311b43ca489790b211b442d489586be10f2449c7cf08da1f42448c2370655) (ReplayFast.packedGroup 6 0x2ec273845e96b3026c3304b578cfa25da5aac67d168d2d4e4bb87ce96a3087430d4b4f88060fe459e4b4d8a2a18c431785a10be214fc2b08b4b86a22d261b88386968f17dc35443778d961c841bb4b458a161552594c00916512d0e16786969683043c08b848e967f0b3c2ec869a967b12f42628904946728cc2344b3b8f5e1eec2eb8b2b80122caa59cc0110ea52cde009801100121d7259ac67f05652cce2c7805d0eaa1802598c3fd12092cbe25c837108c12cb62c7870780021c1c0de4b2b8022004c3a24b29802600443ef48178026205a3a1c743099923861f488e106f12c9e11b8630964b15142a083d906d52c8e33186130ac12c860868097017d2c7e4398161163b21044554b1b883a141a58cc2330b4a241258bc177051a028c0cec0c7033a032258ac6130a36167a589c71711552c4640d80a3018d2c3e21784d3091d2b2e128824315952c3613881c102ce060c0ac8655053e0a6c058831300e200fc12881ac961702b441080c512e600fc0384b0986022c1e1648b05849e0aac19e4ac584f22b140084aff95fe210a581c8990f2d2c0643d846d10e12bfe236883e95fb1e34237879495f71e5c559c4710f1926a623084630cd20dfa4c2c5170cc126061388317058d250613c827707710106020841b01290f8e1ac840d094e0f8a48dc26b0d8523661388317057d22ee21780dd0942246a411c65905811b8e25e84c10e5e1b2437186cd0a1e194a410c279086202ac06c80a0903f1a3c3448497093e19cc394481d84ee0b1240dc267051515962b286550ad1206606f83b8902f00443b648158692110a409c01f00a1204652f86c30dee1ca42dd8164901f0c3c45d47f780da26023e2c57112811ea62388a0e802b1df400a478b8eee1f123bac77f0f511dce3b0878a8ebf1d943af475d8ed21d723b6c77310291d6e3ba875a8eb31dec3ac47538ef21d4a3a6c7810e991d163b187448e7b1db439e477187e226a21dfc771077d1c5e3b78716869700ac1a5476b805223621c0c3f107010df61f8837c86ff0fc41bf473b8ee21cea1bcc3e906f10dde1f4837686eb0fa41ba43bf8ed60efa009c013077d002600483be802300441df4015903e00523e2c81900291ea641080148f171e2c00a475f8f8a00523aec7f700291d6e40b80148eb3207400a4753903600523a6c82300291d163d480148e7b203c00a473b9026005238bc81100290ee61dc801486970d2c00a434d869a00521d7c3af00290d261a48014869f0d3c00a47118e2e1c42381c7170e051bce38b86f28db31c5c36c43ab8e8a0eaa02ec74500b900063a280008daf1d1436b46c78ea61b1a215c75908551bfe3ac86fe8df71d6437d46ef8eb21bba390c7590e411ce63ae89848dbb1d7436e46df8eb61b7a396c75b0e991a0e3af868288571ce421546e78e7a10aa371c73b08550eae39683aa80bb1b9c02e46df8dbe0172365c6e300b9000636580008d8f1b1c0004a8f88d62aca4c0c3071301259e154896693eb2a14547445d802e11724e8c00913e9250633189d08e4f0fb43934929928224a2472c2ab11c929ae2bf8a6a94ff198c53f45438ae2150a51ac42f146907f62e781fc93530d2c4d4498384e2260a4b9c27112e5265e136899692cb15ec4b24931854a24c2301c3ed0c0510261f384088c030fb4300460587da1812266c3eb0999133e1f584ce88170f9c2054a7387ea29ca57cc3170e291c961fa872486d70d241b54047804a011a211c3ef084510861f78420884b0fbc212441f87de107a05ec027017902fe01380be91b3087c46c461b87ea186a0c8c0290321139e1f984e688730d3421c436d86920db230cc3f50c3118761fa861c8c3f0fd430f4521869e1482274c3f309d113961f984e487030d2c1c0437d86960df2310c3f50c410dfe1a5837e94e3088c53849a187e6268227fc3f307de13fa57bc41900e12bd62fb8af38a16154a578c30d06892bbe334837b0ac128b61bd8a2c8dcb1b9402e4aed81521afe00086bf0dd91c5633386b885f71c5417d4aeb8caa151a574c035035913fe27f884295cf17c42a94ae589721ae249bc08f126d2b8e28c815895c3193c2974adf81720a7235dc00102ca1aec3ad86f695bb0964123807095b7070415f41c383860562393c3ab0c021c9c3ae874e95b300fc0674ad78972117a56ac66d01760a72569c4830d692b461ee83df03f52b3e013802501892b3605a8460959729dc0388271004e00a414c4a778fca29da564c045019d2b1e1388ac5838a0afa561c6090d652b061e983dd0c812afe2ea85489577164c2cb8abb0d652af60a986609577196415f4ab9860e1ada55bc4cb098e241255ac4b909d92ace276838508a12ac62ea816f0a912abe2f8863c955b018c030832493bf184c359498193be2602233c3f307de1412230c4610cae119a37cc1650dfa1d7437c47158e2a0172372c7530dc92aae0df82c29553121c1604aa78fd61fd426087e8953b176c3204a8f951e2a721b7c34906dd2a962b9860d0c852a8e30485c90c812a86155834691930b644644a9f815e118a2a1c16f0a2a150a4b3c29d053602c44b34a9d8c8619141ee8593077d2a6e16c8a998be21aa254bc11300e12a56242848308bd2a4e1eb83d307292a46185830900e12a3e1a4834b072924be12d892e951b199c35a4a8b863a0c7c0384a89816a)) (q (ReplayFast.packedGroup 6 0x1f9c5db848104fe149c3a8850d0a161f8c20084050fd612a421f8445085a1fa423782d3065618b435e82150c09149632386890a4a1c2a240c7f107ee1202385c64f04fe149c63544818a161fbc323864f04fe058c29387a50aea256434487f285a70fdc1a8848107060c9c291822d00fa1c2c1008233045e1fc43d2873508160f041e3836d0a5a001c010801f0a1632cc3f782d30aea256239ac7350e662edc298873782c21b02385c35109021fac3f18cb7023a1c2c39b8629065a14b416c80ff02060bac32684530fea25ec3f4473780fa102c39b8711197232ee13f864f0a611c2e1a8807d07f60f1c296853519760514360870a996f01f41a886df0dc21c243988cb708160f1c65d4cbf84fe32f60b086c2997714d465cc163047d32de314852d0a6a051436044818fc6049c50a832d040e32dc3d484f509de0fe4201810319761b8465c82ff0752099c46d8480996f2854093832d064e1f8c248849d092a126c3f98cb708021fc434b86930bb20b4265bc20709e60e3c0818075120a1b7c5df87090b4632da65dc4f509de0fe420184bd1973241436f8bbf0e1232de2d5823e996b15b44b04cb383fe07d42e481d69963181c28d8aee995f181c28d8562995b06541cc4cab85ce1f02654c5150baa05bc2a049af954a328c4d7407780ea01dc3184ca7861a199c1a0833f18ca1c9253dc56d14f531ae6358688994b135c3584ca38c1a198c35881170d6532861b986c3028a15521f1c3e30fcd2c6617182e50dd21b7c3848b190926126462c872f047e327e33985ad0d112c6636f87090d161a3c3398675163224142e0823e993b1ca40a086c29937046c1a24c998f4a16f43f64c9784762c662da8b188e7f0dcc22b44cf8e7e133a64acc690d15324e146855501460dc42324c9185ce235a647c567191b05dc46b4c8b8a2a14640c84c898b6a2412643c6c3103d32163388a449907195c2204c81892631fe33a868a98fb126463dc5b50d1d31e63458689079e31de249872898eb046c19e4c7386560cc45f982e302522412638c129066131be32b843e98db130c25d890498d7191c2964c69892210fa633cae104fd319608586b48d0f191c3434c638b521ca2630c091072d317e1af844498bb131c5b84c5b85d20bac4824c578b4a315a62cc2331632241462bc6730d1131562fd85f51209314e200898a98a305dc2ab4c4f8bf218ba626c3730719312e37780a6989317dc5104c478bee288a622c4910d15310e37286f1014d310626084c305fd30fe1a8852c987b14642a285410bba0daa61dc40109e530e65a386470aa130de25c84f2949b11842328a4d0cbe045c56a4c17982e14fa617c679185d30d60bb818b0f820b9c4cd828896ef168c5bb4c33885a10f2618c5f7168e1ab433c8b3c985f19ec4824c2d86a60e1a615c02d071930a621687e6984f028c2304c258a361982611c4410036032a610c4a5087d307e33d86a6983b0d842204b31880e2cc260dc64d0aa13066322863b043a29ca573cae70d65305e010836a982b049c2784c1386e61542608c5b30c59303e2528696981b1a542e3895d0d2d302e3248bca98131e941678c010fcd301e12d8346980b08a430d4c0386e61fa2600c6950d2e173c4aec7e5094a25725ffc5d10d292ff61eb854897f705ac0b983ba97f314542b34bf7814612e44d4495d895a2ca236ec57b12b9120636e87390902012c0784bf581c60b1a5f9c2e517e304841964bef8236033a5f6c21f17d92b6e13b8ada97db05440e849bb84be26ea5f5c26705ce0a2a4b4c27112d12fa61ba87210e512f9e44e872897cb197c21f4be3894e10442834be1813202fa57bc5010a0e136c57b4bdf8942134c2804bdd8c961aa24e2c2a715220a6c14e818f13892f6e21488b497b319b405a88fa97af07340ac4bd584e609d41a44a9d8e521324365426f84de1b0212cc259082a2a725e9c35f124a15125e8c665179f135c4794bcd862e199c5614bcb89821a9a5b0c45116c21a9a2c5c58b0ca52f2617782ed0d952f1e16c86b6978b03d408084ee81e70b7c079832c97870fdc28340f381e60ad25e0c2090e4d2efe286852c977b19342aa4bbb8c121ac25dcc729176f143c3614bb58ae62ece335851d031a158a5d8c2f10d511d2e2e183ab0e952ebe0a28652975b0f9c1f584ec97570f9c1f6862a975314542b78540974f21144824ba5886619824c4c66913112e8e28c854697430bbc1454b9f90a6004c00480110ee92e7625c86aa902f20ec40b4b9b8ba21a4a59ccb9516712e6659b85d710112e5e2ec85e317252e562e885dd1727213c00980090022005259cc87f108e175c009800916712e0e2ec8b82972305dc2a94b8f8f7617443db4b8d85b21aca5c5c2f905ee1b825c4c12509e92e1e13482b4970b0f9c1f6862e9707177c43f4b81869a0d3c3304b7f87ce0fac2794b7d8bbe1a6207cc0f701f21aaa5bdc3ed07d61a9a5b6c67d098a2db25bcc67d05e617ec3544b778b621ca25bac2e10d552dce1708b5496e317dc3534b6f8bea168c3164b6d85ea1aaa25bc35b096d2dae1ad856f0a7d2da606884b9091d2d9e2e58698902f002440b4b658c5a2d8e16c85f10d652cde3fe8b36817702ec2324b6186e217c42b046bd85d20bac365440988121af43984b5f8cfa0b844bb4b5d8b26186a5adc7cb00260024008875e8177) (ReplayFast.packedGroup 6 0x334659886270b210ca609483290566050c10188aa999f134c35a4ccd84e6063414f4cc9838e0562662c01b06dd3306139834a995706bc04581b29813025c0714a0d84ea283249dc51502e205a41a58566853324ec14c4ba586e613042a886470d4d23fe21688fe93b304144ec45698cd215dc1bd8568942719945d243e187c2284a600c013002200241df827b17012ee633985a90d112a9e0b18c6691cf099c46d4767892a12f4277452582ee06b225dc40109d907ae2868bb8838733143f981eb0922070c3ee8525097609fa292ccc50fe607ac248864f0a4a0e242974525998a1fcc24881c30fba12ee0b18b430f4907ae3c381c30fba1f943b38c090f8212ec3f7818b0cd60a84473803f152207ac46e852491cf1d9c3f281c30fba30243e084bb0fde062c33582a119561fac1558cc911ce1f8445481ad0fe2056c20087a904fe13b408d81eb15120c3455342a18556096c1248a9100e202c415048e783160aac3f287670aee011449881b504b6239c66044bb83861f743f38cc50fe612ec60087a4999702b406544bb8a9632ac3f58c090f821f9c3b387e302c6233c4a3827f079a16ac328826b14c61b0c1c1872906fe12ec5ec87e89813070c3ee8cc50fe6099c13f8163181130061678c00999311c423687e118d61fa2663c5af0d1d331665587eb093a1f8c347868b132219d42d485bd04fe330e0b0881099831f943b3825b049201c465bc0b1019132ae3f18cab0fe6318c0b086c3103e16ec2d4872918ff125c63f4c6384fe192c13589910d861a2424b849f18c532ce0b185bd04fe192c3444cab8f0e070c3ee89950f4a058c13f864f0a5e1f9c2d088be932b0aac167824f132930d62d08b1189221a6a547c495097a13b225dc4bb151d271633589c4935f18244a249539946198c4a989b1061e26ba53bc351088925562d789a48a63264413f450f8116033a0e1c50f0a62056c0b081c30fde15dc3c380450e161f0413386c312aa1fac093870b0f821f8c5f9832d06620b6417382e3045a1fd436581b10cc601cc11d8189162e29dc3f8810b0c1a1ae24aac53102c2056c0e187ef0a1e15dc3c380450e161f040b187a519562704588470b855225520e1c53102c61e940b0815b0a1e070c3f18c350fd61c2c65587868e171c2c1954cab808a1f943b382d919561f041548cb3035a090c56588eb185132ce15487e50ece061c47580ce995701143f287670fc6099c17282e705c61fd436186cb02460cc4116823b0fe2105c2bf81b1133223ac58b4c358a62058c3d2816102b6143c0e187e3024e0cb41988207045a1e1c0228c3508da1fa463587c104ce2fcc36186c70d961bc411d80a90fe20a342bf8177036131ae02282a9016a032a61ac045024e0cc4116832d040e1f8c61a8cab18d61f0415481ad02ee154c2bf87f10bee189c17f810309e531ae0938331065a081c6354cab8fc606dc15487c118d72fcc4554c35808a08b4093823b00fa1fc427a857f093a06c43f981770bb22abe557855298530aa4601c0b101992f9e15488a8976f033c08380ca939b0aa40c581b5019e032c08389ba8a63143c1c181c304fe09ac52f87190a6214bc4acc3cd06a9143e0e187e10a1e256423889cc92b32edc28781c304fe14c4297826b06a21b0c3f385a10fc625643f58127065a2f44248849d0d261fca5e8c20709ea13bc03e81030d952ede28781c3142a27363f5827f0a620d443f38959888a124425489910fe5143e3f081c30ece0584287854b06fe1f9c4ac87e306620cac08e81230f0e27343e08bd90fd20dcc2a88555042a05f437f86ca939b1b0c198832b023a048c17186ca92b31f9c0b081c312b21f8c23784710fd21fac3c38bd917a21f043fa82e70e1525663f3816100021b04387870112b201f403a838f071a0d441b987e9185211024acc1c30a521f9c0b087e30dc232e408e870b05d6040c17287f5187605f43f5855517a2300a39ac66508bd1c2e196811d024622ac294c209040a154a287c16102b61f8c3f7850f045a1b0c36087870a520cb408e81230dc208cc10287f111ae15d43e0818b055206ba294c7ef0a52198c3358cab0fe914a610382d90f0e08b40ad87e30a4a1f0417382e50fea1b2c11d89530fe114960c582a905420a6c0d680ad04e600e43ef450f8a1e1fcc0b181610fc61b0c198881f01de16a463f88108a1f28543f581c30fce12a41f1c44506a214b41c4c5a10d2507ae13282670f82062c33582a90535070e327850b0a1e070c0f587e104fe14a4360871f0da60e24017812300ea0cc21c4c38f071211bc1bc41eb8a161fbc2bb850b0fde193c1f187f103d61fac093832d066209fc16c822d02b61e1c02281b705521f0417387f50903198c4a941eb87c61fc420b81ea87c7070c28587ef0a1a193c28487e3176e09fc3a8815b0a4e1e1c3158631008a17c4104822d04762bbc365860503621fa42658c3483d714943f9850b0fde1f9424081eb139a2ca20f5c5250fe60c9c2eb84ab0c8a1a6c16881eb07c5120629287f3064e128c24085d90d25120625182d385a21a5a0e1c3f70a4a1fcc28587ef0a1a193c28487e3176e09fc0ad816309021f9c3c387a505a61f842bb8045073e0e741ac836106f61fa40e1843f09521fac09383fd08da2f9a0e1c5770fca1d9c32f8431085e250c594818503850b4e29287f30c9e))) (q (q (ReplayFast.packedGroup 6 0x36843d74db79b6e1e426d0c84f196623f23a0cdc51b9a1d046d048fd8af6211a3a0c83b1b92215c4d288fd0f9613ac0ec8c7f079e19c442783e51ba209fc48d87410e5216146e586a90d4e0bac2664dd1879e213c1f883e50f222f6441f8dcb1b9f36b43a54da19b8a36846e6cdc914fa215a47ec3e51b92215c33882e711fa1aac35489a514fa0cb42c28209079e11d407c80791209372e2c385850b52211c2bc856d104e304c4254dc9916e213c1f783f307ea190435b8da9845a36a26e3c1290dd1371645b884f07de0fd43fe825d0c81370e05a84689b8322fc41d4dbf87e20fcc33488f29b770b2c34a4db997b220ea6dbc3f110762f6457f4db18b4226926d5c791150b04d423348b7909e2a142ea8847076a2e3c6b385a11b6236ac425850b07ca233c34481610cea19cc29688b70d1d36c64278a85076a2e3c6b385a11b621a243388daf10ad36c61fa817707e61f2c6db88d69b5b1cbc0b086cc9b4b08d44824a858f5e213c1f783f5150a1ff412e8da50c86211c2ba8dac950b213c6d885a1076a0edc6dd8847167235c42bd8db9150936ee3d785a11b76215c66d86631b5936ee0b188cf109615d40c58a850f9608b447e4dad9b5a212a6d8c7af109e36c46dd4dbd85b21ae26ddc3b7075a17b4429857b0b42369454287fd1b7308b41f983f5065636de4d282d91b6b1adc42b4db386be0e526d8c84f1b56212c1da83b71b5a2ce26d7c66719b536b62d088d09b5715d42f74da985b20caa6d3c3f307ea1ada6d2c57b04ba2a126d1c66319b528ce3348a329b4312744214d9184da36426cfc2290c3d36766888d2b00e1366e200862a95af31245b8837115ad29d653a86aa9b33297c36846bf8d7e029a6b5c1851ad5365e0fd81f50b42056c2974d958bc6173c0094b5396a61f426c9c69507ba1a5a6c8c2f10511240e1d989029b1f12942568b5a9b1b0c1c15f4d8b87a211126c4c64307aa18f26c3c269057209fc0ee8688903b073440e4d858d8617043944d838b8e1a6a6c0c6090d6d35fe35582150d4d0c0e02e875483970c0c0e582be9afb0d1c1a0826112d935ee2e285409af319942724d778b2e0afa6bac5c716b52a5e2e38694811700941a383410436022c54b4a9f886a2a7a6b9cd110536056411083229ae3174c2e28b9e9adf0a9c14e4d6d8bc2151a6b5c2770a3a059c5364d698c2218f26b3c5db0b922e7a6b2c1c50b92181c2cf4d638cb614fa6b0c9250a7d357e4c68d5d86be2492697c4a50d2533e60b187be9617002c58549db801a276a3fbc2c90fed31963338c6497af147c5eb45ef87e20fd42b245e78bce0ecc2f746e387d61b8a62cc23b18b133461f38cd099b3336c66c4bd196fe2f424e6c57513992d3e1f58b4e98830fac6204c5587da3152598c3e7166131b61f58c6c953b0fac54e4ab787d62ada57bc46715ed2c2e1548b0a967b0fac59e4ad5854a2b525f4c3eb17d102de00580b6995315b46544c3d800e30f262ec67b18b92c3642a8904817719b405d49db85522c323fbc06b0fed24d6682893493a3276c4e8493b8ae224ea023c2a5008d319618f8c6495d309445744cf18cb234ba65ac57d19f132c62be8cf0994b19946524a0b8cda282a508c51514212f5e13b8bd696d714545b544b78ba612da587c4a1161d286621a8a1896772e3c59d4a0d8cda28325cbc57319612e562e88cb4971f173c5cb4b838b962e52595cb83171d2c8e28d8b2296531ebc59548138fca2ca23b8c3db102500ae0158770870300ac1c0437f80560dfa6adc32b06620b7409486ca9a8f215c0048d469ab3046c0644d57976e02fa6aac3690881354e2e786949aa30b6c1964d4f86e611ac20083869a9b0d7c2204d4b8cae341a6a4c0dd0589351e42b801300221d32668c62919a135161e884229a870b1c0868bf49a830dcc60dcc1b08a934fe32a85409a7b062c3358bf899a7096c6694d3b8bbe07fa672c30104e20a6a574c16d15d12b562bb866b03160dec672856704b6092456a4ce5831615dc672892297d3130425e8be893b715f44ed4ce58cba19540c5857719c934e62be853e936f0d7c2be89b69a6f0da42a386990a2e1294256800897f315c45fc4d3585960d02699c5cb0d2934c616c8b569a5f197c148846895ab197456a40479262061c1248047003206ba1bec02b06f9011e031804712612b565488ad500e134b66558047036534ae138818706260a6a694c4c118752e465c8829a9a4f197c22f4d2582c6348e2d988ce94970b3c5254d2184b600d40db4d1f8bee2e9268ec51d030a158a68dc403025213d268cc40309e5345e2858a269a2b0d4c45a4d13898225dc32484509a230a7c089829a9a1f19c43534d0d862e1aca2c8c5f303761642685c01b0359342635986b1022e1392683c441087e0f5c1b64d05804e00a414f4d03835e32ac1314d01835e00640da4cff84a200d467ec16d036d1cae139872a99f72ef422a4cf9807a0d8c1cc4cf782ba1b0a67ac5b713493396672829b036a010c5484cf385d217fc3544cf1807a33be0b881b699db200411b87b299d71ffc11b87b099d3201c11b87b899cf09cc13a875c99cb009401481b499c70c0419f4ce1861e337e30886b299bb16bc46740b784ea2a4405b807099b70fd41f986b099b301c44b68c650689335e2c98620816f02dc14e4cd5808a06da669c043036d) (ReplayFast.packedGroup 6 0x194429832d0236049c42184a909fd0ce6336827114090746390837481cb04a411d8330812f370442b406f82860ac2036c0170ffa23343a082db065608ec1198dde802f025c16c81d110ae0c3466d87cb0cca20fc40d88d7014602940bb830d0f960b64032885307ea0fcc55c87e519b619943c88da310962a1457f88430cae196432a83b500de01b41db801706720b3c46581d301ca056c0ac80a10e750ce63a0826d00ca214c1f28697092222b40ebc4071711005e155806510a6368c42583f507e62ae403783b7000e00e40eb80c5002e0cdc19c88470d2a340429d81ac83a3025c16c874100de01b434e81d1107e0fbc3f2832516aa212c0c58a33016a1e421f7c09703a20b6418087cb103620fc1f983f1184d07466d584470e82025c16c806510a6210c57f8b5712ee13044d587e50c8e192433c867b0d5a212c165830108a617ec3e580a5166213b424888d702ee17bc2b88577108e209c51f83e50a5e14b40b08d14812f1e446d3885703a20aac04b866d0cd620fc4258a850e8217dc4218db709822f2c32386490aa6114c0bb80a30531025e3e581d10e82025c3f28db508ce19f44cb8b5502ee1aac051884b1466375204bc65900ca214c1da806f00da0edc16582bf0582372c3a082ab00ca214c1da806d160a265408d884301c6025c1f7883f15fe130461d88271027011406543ef87e20fcc23041d180ca214c1f8806f076e0fcc1fa83ef0f96247451287e510260b2c42b879119422be416082c30cba197c13b856b08d207444258a09107d2be6032885305960ed40368af90e82019442982cb00de0edc678883f1b2e17bc2bb8dc5104e07442378b05132a046c69488429b2f019442982cb076a01bc03683b71096372c504c7410bee01944298b05132a046c4218a09135613045e5876705f20bdc2798679166133c61f883b500da0fcc234843501c532861da806d1812019442982cb07e201b41f982c10cbe117c5f04a258f220fbc3e58db50556206c0518b6f01921d040228827005a028c1f883f3023604d44218a0908c2100461d8a25107d2dbe15580ca923b0fbc3e58177123a119c3f2491d87de1e445b7876b0f9605dc46b891d1b7e20ea5b7c06510a60b2c1da806d05862be615f827901c5247641f806510a60fd41f98ab910ae1f2c17b82f90e820b2c19383e5076e1dac5f68de303b22c144ca88470236210c57f84c10ece13cc2038b31115e2dba233c26d1b6a0a221f7c7411b82215c1528467109617dc1f781770aa6191c5b887911b82215c6ea83f107e602d46788d6e87df1d046e08857054a119c42585f70e560fc403783b707de339414c829b03ae028c32f82750e76005c4238cb5104e1e446e1883f08de350200bc06510a61d042858d250f5e093c0b682cf1b2e005c0d6446787e20fd40c5829b0cba15aa032cca1108620ec48e88570e82119c3fe8685076a01941f983ad07ea12d424e8a470fca204c57c86570f96232c347815b0b4216dc22187af0ee2093c16481fe9bc70fc41fa85150ae215826d9c3f107de15f46d9491d9076247441f8dcd885a19c464a491d8ce21d046e6884b123a19c41f883f50a2a15c42b088b70f9637844788d3e9bc3056c4654dcd8e8217dc33883ef07e62f2c4218db909f932863c884671b992f1e15a832b01e61a2c23d8c58916f062c2f744678e82119c3f28677116e24764ee8846916f22dc42583f107ea15c428a85ef0ac205dc0c586630f96324442b48b7916e119c3f2867707e60fd4344868b178e247263dc37308a1247623387e504d219dc3a080f307ca0ad4195847b192d22de23387e50e822dcc42b4467916e215c48e82e705d60ba43e5885718f6212c4d288570e8216d42d284670ce21d041f28b7106621a2c23a8c9688cf215c1f2811b08ce210c0948905092629f248ec8b710ae19c43a08b47109631ec3e589a511ae16bc0bb891d108d31ee3a083f1031619ac5fc8955108d24762b885ee916f1d041fa83f315f21f2c63d82370f5e08cc11d822d04ce0f944658ddf05ca22dc37086cb0cc6199441f891d051a0504360491d90961f2c037828719421b043c88827027e05840228191123a211a6efc3e5065a206c46b80f5115705044554c7b86560cc417182e502461d0462b83e50dd231fc0778c7b0e5d377648d827e9bb7056c4664dd98b6a375e24f868e90270edc1da83ad10260fcc1fa83070d7128ce1f883f307ea28ca6dac3f307ea0b641788db49bab20fc2608a851085370e1f883f31b85374e2038dd1824a13ca6e6ca850ff9372e0e8800f01c537161f883f502ae05442b54dc187e60fd438a4dbd8c922dc26dcc49114f93686218834c9623028c22b4a0987e20fcc57f88f3107522de1f983f51b79213e056829e8e831d0445b884f07de0fd431d48fd8cda28223a0c74110a623f445b8dc091fb37143a0885311fa2c443e588431b420b343f28daf85b6230a6d0c74110a622dc34a4b1190a60fc45888db90f212c461db83b5075a210c6d788571b42204c6e582cd116e2c426e5c843107e130457f88f89b9301f44824da187ca0ca61348b6d119a0b8433e832b06520cb247ecdc5109e1ebc42183e5076a0edc1f983ad07ea23f43e5857b108e058c13f88cd0c962b8440985bf0b562be442b891b0e5212f435586bd18e308d463848fd9196058c47e47418e82)) (q (ReplayFast.packedGroup 6 0xb6414c81770aaa1934289845108aa130c35f4e4b82821552724c57f0afa223469288829c8f059c0d682431c8b09440384e43956e2dc26dbc1091b6e0c8a71ec187035938e616c86a518a20a6271ac27f0c96193c1358cf30aaa386e36086fd02f9271622886490c9a1aac4e285549a1f05c436e46cf990a21ba249c281092608fc3678c85110d1b3e15489730502390c70f80a70dde0aa471c82d91272276c71e8039018a046c5bf84f3066201f435e44939c8a38d470d8e1f134a29f43388d0f014e0f3c2498b7b0bfa1b3a6e4cddd02b606b40bb85530a261b0a11fcdc9109220c443581270662114c70f832d1a3230ec32882e90d7a017413f870f19ee08fa6e4ce4108a6115c324842907d21aac3538cf3024e0bac2fe833109e60ed46e44e419056049c68c8e409c8b38d472286ab05c21f8439f87e89c8b192433e84530fd1264e174807d185e264c4824e438016210c410811b00e201cc720c32d05d60ba471fc3b516fe30bc37487670d4e17f43974e3d902a124447c4e39855238e44e0c9c1018938e61548973004a00e401f8071062a24e439e8e390eb538ee3f382d9067138e61b98d129c6f0dcc1c54815869a2052652c9db194a0a6234fc6470d3e154a71ac7ef16eb19f45ba4e33990a202a718cc8510c5312e62586bc9c5f130c22b4e2d918a0a72715c8c305c21f9a714c2291b2d02ee40084c1031619ac71286490cfa114c05d87dc9c4f0eb407382b49c4b13040c5866b12ee1a9c16c85f1053619746cb4d19824a3462711c11d02461b2a710c2cd16f9387e1758bf086ef0fa41bb4e1d87ae386270dc86f16be1fca666c66b199938665ca85d106d600845084e179afe1c9c3534e15855202d45ec881306fd384e36a802e9c230e2c4cf802e984702d45ec8c230695329e32e818b1b4e329a707c4ad1bdd3836167891e9c170c3415389db13c937be00480131bdd382624884ee9c0f046c3d44e0587ee0e1a499c2a71bee063c4994e03816a03226d5c2a9031636ac5fc8c01053d3806154818b053137fe20d8aa48543062c1504dfd83160a840da4dfb807201146834df986d205cc2a34df7826204ac0384df589ba1ac26f9c15d0d8137c6049842092bf05bc4af4def80221dca6f6c0c9019e02cc01f80709bd70b8c119832a9bd3002400880130ea5379e0e28b149bcb00043aa4de38f6a173c4f84ddf807e04cc0674dd5909622a26e5c6171b2d37160a8859e9b8718ec6e0c0930c792a2e53d85d1172a0df41c88a8a9b7f34143fe87ae92c7060c4b14db780c604f26dac9851615298653083569b6721642358828806700cc0674dab80720aa40c58299053e359440780c49b4f15c44e84da38072032a5e0c5851781367626e86b49b2f15ac01585629b2b15d430685649b17184c28d856a965f028c5974d7d8b96151a6b2c65d0316159c6808c009a6f17c46864d298ae214544e98ca70cc133c625689f099b712443d44cc1862e09c41514ca7831630045fc4ca5830e01c2491cb0b0a8901b60368922994312b4613c4a51a8d300613a8cc09733362c2834b89813a03825abc0090022004c3ad49f180220024009878a803327c4014837b0ade14542198435069a205c1b18b6b07aa151400c839896170da41b283bf15ff0044009834895f3004400980090eb12b762568ad58bba1a4a565c5190cc12b161b285e10a912ae61b0834895231834652497584e225d2545c60d0ae618ea542c361088929de009873c949b09c43304a3f9012171c5cc4a338bae103c31d4a25885a3532504c7fd0d6a1acc2718a058c2201c24f2cca71289276e01380290531276613a876c939b14540b78544938b05dc4ddc2d9053126c604e848e935718342b14995895a2cda4bfc65b0876151a4b6c2790f15259e2168894802f005c6ce408b802e022a4a9c01715a924be00b892e927f005c6ca4937802e35f249ac01713b1247600b8d368543005c15048eb802e300205bc017016d22de00b8a4c915b005c4e64857802e254a429c0171389212e00b89ba8013005c0044011802e0042423c0171589210e00b8b0a848b005c122483f802e2b2a41dc01713b5004e00b8012904f005c548480f802e24da3fec01715151f9600b897e8f97005c4b647af802e259a3c8c01715b91d0600b89348e77005c4f246a3802e26c22f7c01711d514ee00b893e8a67005c4074071802e01c227fc27714a50d9e1b3844488cf29dc29943f5927627b21f9c5710a2a24ec4e88d2c87df023404981b487cb2cac3de85d511150f1628d8d64876b13bc1e284f2875b0b8419640bb8146025e138829e80db196c1bd88f30176120c4b84065859a1a6200bc741002e1ff4032885307e60fd441d83b505b201b43f28097075a12442548843024e0cc411b82330f5e0b341f785df0d6e211c42b82e705d61f2c1388db707ca0afc27a84ef0ece212c0dc86a30a1633421f7c06510a60ede1668694875b01b43f280170ffa01944298741075a0fbc34c43ad812e01b43f2883b075a36cc42343ad8e8201944298623076e0eb429185e907e30b3434b409780da1f9400b87fd00ca214c41d8827012e1a5c04b874100ca214c1f7c2cd0f5e08dc1988a15023613fa04bc06510a61d0424884a91086049c3d4406d876a0b6400b87fd00da0b8404b87ca876b20ec00b83b50ff90f962bb88b6876b) (q (ReplayFast.packedGroup 6 0x1f46ee86e50dbe1bd436d80d701e20f240ef804a98871f2416687a31a321b843658df31bb92d4e70f87cf09821f245a986ad0656192410486bf1886114a6e4c22d0655371e2d98401164d1c263ff8ab90e1126864d089a89b7b0fb41f586ac9b6f05b40d84d2782da059c3af4cf182de34fa666c4c108d612ea53aca7510352fde5fb86aa94370afc50d82c499731474393c2770cc10ffe59886010e4e1d5c1ff86e8993b11b42774c4b9be218f25f7c4a516152f7664287d895730b9c4614a2f86c615221e1c5f70785286e08780e291a709e44694a07840a08245ee8288925324a4010839a91db196469348b7894a33c23c0c7fb0dd21d5c2608491094a12b427684bb166e0fe42c18c2f0c022f2a3bbc1211b8d1c2601487cc8d9f007c1b646bf80f2394a05dc2e705c21f0201dcd0700421102014c0290552203443d8127007619ac0c58331045a0cb416c8e010e560a6c056874d04ca00e4517827e807700a440686cf10f6222435f803b0702011415487810196033c5db80ad027a02441ce83971c920d843df80bb0e991afe444883706fe2f64438812708e20cb41b98a150d7e028c22a84270ca2193421f827f0aaa12440a086c317a11b3e0148864892708dc19843c38aa6191c5b8429783061cac28c8d730576056205dc1831c8d00a601480bb0e120a5c0c5866b10060aa45f783ad065a281c3f54297831619ac3bb82a9007200fc14b80ad01621e2c0388c4b0e550a5e3358ccd053e09d43c540bb8052210415483c310f219c405d885b00760e0444d8045199221cc34485bd0b5e1ed443b8c630afe094c47640bb90061ddc15489a510b602ec0228e3f016a02b40588381052e332443b85af10e502ee43a8841105a0dfc05d8bd910cd0f0e014887510061ddc154849310b600ec1c083c31135124e43a88030eee2104154885b0076219c1c080bb105a0f0e0228cc910e638fc05680b1052e21dc5b98d250fd61ed41db82cd0bc6173c34b84a513e108fe6de845281770a041b989c51c6a131c05d802d07160e341e18a2b0aa215542fe8c9c817727141b980bb0146306c3528bef065902ee71c89c0805300a471988b7005200ec05d846d0d9d02ee71886cf098202ec0228493014608fa05dc6cf0982230c17482eb05522ae405180b1047e114c22b83830c920fa45e580cf023604f419884f3076a01cc3138a1a80530aa40148cb90e12200423680ba99731da4154880700760e0440084c108da27143fc87ff1c7e028c05680b108a60a5c3248b71101127161b989c4805322dc0144b5f831619ac2b8893b0e1522de38488b716bd312e28e8e28916f11b445b4b5f831619ac1548127107a0ca43f4832d140f09c450348b789820aa43358709031638943248453014636da384c18b0cd60aa405a88b7141a25246d1834a852f011414b4029989600a423684c116be212409384f3076a387c198832d00fa0ba473186bd0dbe30bc6ee8709179617d465c4b5f898211b41548e6e852f15fc42589b51ce100a65af8c4b005219b432b82a910d620f409383290fd20cc41168dc9008a2ae414b81b5035a15fc0ad886d119e33b42d083b69b93049c19683310a460aa444d8e410d4a372401c8d069b9308b46e48c6917a138b60228cc8989700a4336838116be312c0228e2d19930d7c2be839a989719b444d866d05023324424886b1062130468c8127047e387c625832c9993397c33686570cb219541548869107a35541948127142a1fa4196822d05b2276c72e803f1cda02b405882970eb601c40b48cc89cdb0aa449c8ca510421d6a72ec6571aaa19b41548ab9015a0a5c3ad816903592d7e014866d10b2397442f4897804a032a0e8c373105100a61548b5f1cda00ec44b802903a139a62bf8e689c7f011455cc2a9019507461c0804505520744424886b065213042368127038609c419684f305b20fdc395829d072e02b455c41d187060aa42858e3f08da20f4194812703860cb413882d905361ebc0bb80730aaa074435e4e3f8a160aa471f84c11cdd39c64b589429c7f0aa441e8e1f0652049c50a87e9065a14a413882d905361ebc0bb80730aa61a9471f489790b2130442f88971cdf27141f489929cdb2d7c154802906fe22dc7368e6f11860b840e14b5f855200a45af803b070238ac716c87d108a264c4344e2b808a0aa42be8963073a0e6c1b1894317aa02b406680910e8100ee154803a96bf0aa4014837f116e39b47378e2b16be1fb2715c2a91c5639bc716865f04ea09cc4618d5505c21f7a737c2a904e238b6260889b1c5939b6154886b107a226c50a8127045a0ca43f4832d1c8209c416c86a50f5e01cc01f8dc90d7938ae42c8e6d04e238aa736c4c11b6638b611f80a31c5900a6013802900ce01a44ed809706452c4628b859e938b2c444e24e6b884e1142734c41b073936de0648299012e36da45bc0b5116d347e3d987ab1a3e1eea4cac4a51329247e166891e9ccf03fc2294e65891a10e2731c3b5113a241201dc66d016a22dc72d80cb00760dfa730c35f0af20e5272fc12716fe264a01dc03b1801397641c89929cb719b405a80cb019202243a04e598af2357a72bc26b1cab0f345314993824e130423683311c3e0cb427983b5113a264a729c07d09e5394608d80c69c9f0fdc27a4e4d8cbe300450546bf86e60aa41408127065a) (ReplayFast.packedGroup 6 0x29f41e7847517813a162e085ad0e5d3a0e36f873108153a062e9853e9cff161473ec5110aa139ee0bb8af49cf31afc4584bf78cfa2fdc4cb4d0582b207046824d7b8a2e35ea73bc0bf018d39d62be8bd29ce704b46144e7186d21112737c5f70aa139b601083489be30aa40228339142e37c26bac5d71ae9399601c80ce927f0b343c348ad927e1a62381c66b031622b401f8016828f09b46c8899d0d52084c2c781470c021c0c3ab459d8b7614b2151c66b03160a8a0abc59d02ae148204fc09f1cc939a600480131701398e07a80f90c960a2a0a3c26d0cfa051c6c84e5d8ae23972610c22f18410a5e0b48296803310b400c4dfd8cd637f26c3c6771b0d36ae3358daa802f09c400b45918b4e16426dfc6671b7d28b62bb8a2c8097081c0254d7396fe398a1ffc3ed07fd0a5e13982969a0b09cc6b949db8552276a661cd05198537f61528dfc8e6f0ecc39b4d298cd634a2611c42d184528263338a089b5715c46d540179a0a005a2c8c67f0b21391e0068e469b7f0aa46df42a18cd60a826b2c6591ac92e662538b989b4f14546d34b01859a2c021e4c5150791397e0218e68994f19646534a4d8cce29324e6c571139922de25488b69beb19946fa4cc18cce33024bac66712e9277e33189de9b17198c6c543e58a460f926b3c5d91acd35c62e88d708d9f0f6c3674e5d8a2a257a729c03f0359392611d8e2582460cc25f5cbeb065a38944654e41848601c271fc66b053527ce33689f29c7317641db499386560cb411d8233132538d637f817c9c6717745944a778022002453b4e2989561e020a3c2b3028e05fa589c0091625389607a88aa86df255c1b74e1d8c8619142e386209be712ac3494df187022462608c2371821377e2d088ce865f048c1974da580fa01d603a838c865f08d419749198afe24624edc9db1bbe1eba50bc66b142d35f600f836a99f317543224ad19c9e190246acad107be2b0411188d49987344442581ac991f088c3104c718422154a621c5e3166d30e62f8863e9843327c6d2442b923610ac3294bdd8e360d525decb9b1c3a2e52580c5cf038a07da4d0c5170a811e062f1869888fb00a43c940d78cf612f435540299342035c40680290fb621ec23e888f093a21ec42a8b010f02220c13388db11961a3c5dc8b6198fe330a5a9cbf3193e369463947818f0221ea580c85517e6232c4a6868b0cea22ac171812700960cc23c0cb0108e210b46a6883688fb00a406b87db101a21ec42a8865024e2d4c17282e305b61fd423e887116021e04198447d85b61fd442a842d08fa11c441b8c1d1196056c37a844106b20d7c6a388830e6e33e223ec2db05c60b940938267066210fc465849109de012c5e8847d08fe2ebc361478191962274537804b0f021efa5a9c8c310f52bb645588ca94df05743608c710dc122ae195832d11ae01e410288aa9343035c4324993823a077a384c5f718711b9e0b381850361035e06b880300521f4417388cb19220cac1968141040a047403c8b1c8db7145c6be40f18a2e172c53740d781ae38cc06b80f11002130438480290f861fec23686e705e20be417b87dd0db61fe44c98427088210fc1af8491100a13b4277807b03bd264e01487c304ce11b413f804508a2114c1b880a31992031c402811b02c613bc3d3878189220fc237ac42f18411b9e06b80f1100211b401487c30982235c4bb86ad02ee19242f8845106e2153c40385650aee1fe436dc0d700521f0c078880108da130413387fb0e1209fc36d82f105f20bdc3ee86e71a321b843c086c102ba1a5c16687a68dcf0dcc22b8451050e2ef236dc4c111ae206c3568141014a084c3608d190dc10f262b8854481e31bd406b8709085a00a43e18441087e12942568b3701e2011460e835f01962edc40280af01c61b9c3ae82d905e21f740e68277058d03c6384842d087e12b406b84a5166e00a424887c3088e099c3b487f908e209fc078815b05e21f741e486db1a0e1d742e58517137a07345eb86dd0b3e060430f46f58052035c3e18709085a099c220843f094a12b459b86f5183a0d7c40286e705e21f7446e87371127236c3d346e7888e232c0ad816102c61e9c39b87dd0cfa224c37388070cd20dec28d8c8e8dcf099c28586530d5611f436686e6912715dc2bf880716aa202239bc5cf059a07140fe81f704a2014237ac02901ae1c24216843f094a12b459b84910f86111c13387690ff211c413f815b01e20bc43ee83c91a0e172c28b86db0a821d740cf8bd68db710b413c80af134228621e4c15b085a10fc25684a5166e11046aa801f100a07f40b187a681e3235c40d8141178a2bb206bc02901ae2ae45ee40d795721c2401480f101ae1f3c4498b5309820bac17480bb18860b343e387a3024e0f2206bc12701ae11c43e388c305d60ba405d82cd0f460f263e48331046a08dc36581df0fae37743e9815b1aba1b7206bc127085a035a078c0290e121f241e487cf11262d4c26082eb05d2049c4c980f106621f5432d84270cae1b6c35f837708a11b6e26083b50f92346461d8c2f0fae15d45b043c980521c2421680f108e21f1c46182eb05d202ec093842d088210fc1af8d8f0fa61f24198822d03be01cc11d82350ee21f5c3d185c7038a07ea0efc6e10d961cdc6ee40f1824e035e3e4832d06620ca417582e90ece31a4025c4f517a2))))) (q (q (q (ReplayFast.packedGroup 6 0x9dc6da4f0d82de39d25e3c2690cee1a242da8bc69e1711dc3294beb85ce2faa784c5af0a5934de3338d369e0f01142bb81b2940714545014b618d1e16f4345867316c1271e219845f138e13740144a2f8afa28ba690c1711a413c162ba8d65142d10d621a80af08c93c0e24e8e7e852b0cdc14a80c89e030d1c19f81310a753bfe09883469dfb0f4c2104efb8ca616762148bdb1a2a16724cec5a1159d02a6146828901fe02a222dc45b0f351c1e107899d0d52163c0a18706965b083c1788d91133a1aa40a08b2c9df3004c0c08615039208aa77bcdeb1bb231641728eee98b3315c63f8dd9120a31647124eb9893e22d257fceaf04fd0d661b0835915fd3a8e48482c2960739d42be8e2d13a605a41a54af7960612a421f8657088a0d6432f8ee7117e164c35985970d2e12a4222835f0dea3a8c1b08351087e10c432f897105b2168475c87790f6e2ce44488805061e0cdc57b4eb98a6a14b40ad81630a161d1475c87b8960722fc2548445087e0d6432f8ee706be0d442d085cf0f7e220c0b1853492df1774775440d8952255c4b7840d087a30cc5814ea389523a8c2e78eea9887310c3d34ef58dea3bae1df80130012004440a4ee78dea10fc32b898094b3197c2138a59053d34161398d0497ef0bc45fb4bb18cfa2ec275ac5e10b9a2cda753c60d1a19310e2e78c429af30bcc0e786b30d6e01ac6bc49bf86a226fa73fc5b70d1d368620d864288b71e4c0368e7f08b623fc57e445b8f2601b473f84a91b421d843c9806d1cfe12a42bb8d1308b6062c33582730a3a34743c986f5088a0d647738def0b36056273fc79f0ce2311473f446784fe193c2334e3f9c7e10fa73fc79f0ce2116c33587930a961e3c3448bc105c229f43c383cf04e231fc7528e7f0f313a966318bb91b5939fe28a8c5f0cc238fe2168afc978319c453286a9065626943128bc09b4310fc222843106c21dca689c51513aa22544e981691b412c0e27e810b1d6901b6036845b8f0a0a8e173878f17d501b6151845b0f2e1e4c34e866b0aee062c03685670aca1e54581865d0be213045e586ad0c920b647528452999f130422b42a388b61e5c3c7837106f61e5458184c106521e1c22b8d1301460b64173878504e20a8a60cce0f0d2d116e3cb878f15f60ca43c3878d024e32144618e1f06621d9c3cf804b09220fc43c1845b046a377435e406d8cd601b2602c2711c7d29ce3338ea685eb1a2434583cf1cfe1d2a07ec2f5056a03f4355447d9dd63014667445b870613ac3c78e8f02c61e64194878711860b64173878504e211f43cd8d3d1a520a8c22d837c88fb058c3cc847d1dea1e7223ec79f070613ac0ad869d0dba17442bd86550cb6197428c85170a92057423e825d183218f44ab842100c629ca23ec47109d61a743b0878f0f1211f41948db51c1e0da43c38819091e12e436188c31a321af277ac40118a617dc779c1e10c5d383e2528e0e9de3327c34784990e5139f62f98e7c9ddf31fc195832d023a3162643c5af0d1227dc0b08c869ddb09a446d4eeb89a61ac2774c9170a8d3b9e3cc8ee586a2056c65d4ee38cce0a6c53587fc9dc32c544ef814d05e70aec11081ce841f0bcc159820f0d5126ae33189aa9dbf17842e680109dbb0ec41de85ec9db7114c22880a506ed3b6635386ad040e30ba723c1831c8d33e62bd8cf89367199c2ba89b2973b10745ce850494ab15d452a4d579aae032a44bc027112d3b5e01280391029372e0c48dca99331a2c347867719313b5608380bc8a4313941de8520978f19dc5e34ed38202206a768c1331bee00a2181c3ed0606180a767c2e3045e0caa766c5d30c893a6e1668e9a971f0b341db8697094a2e3a536c65f0cb629b2765c4b90d7d26862e689a0941f12745074adf84ea2b7a764c1430d8516660b685989d8f15fc0b7835f157d39066558e41035d3b1605184b908ad3a065858e809b2b062c6ca4ec382d206ba760c1410d753afe0a7827a9d7b12444b34ebb8b7a234275cc18502b13ade18c82bf04461ae259dcb8f1676171c3dd4eb5891213a266fc0710fca337a4fec41b13f93ace407808903693ac633380710ffa185c3594a058cce1ff45024df38bae37ca74dc31704e23a6a757c26704d21f02756c9f10b8e21da59ccb831672171c43f4eab82120c821ccc04307313aa627086b49d4f0c5c14d4ea581460a8a751c4ab0bc61a4a750c9570bba258274fc7eb05b61f42704c6971c121ad2290c5210cc13a7616d87d89d371acc34b8ad31b261a542c989809cd3166c111861a93030efc0088e688b3301340fc409f8b3616644c0809f14993a6641e8904940b1ad435984db1409242624589089d2f199c3954e958b362fb26f8c5c10d1d35f65bd867110a1305e0c0815887b70f6c6be4acf982e150248dc6c30e07246c0ae827e8d3f1e4c6f8885d10723a5434f8beb0f991a7e154883913262184195832d0236048c08e8acf1162081410486a90d5a19f434f81c30e06217a74ac85d1072058c195832d1bba08bc7114e938afe190a748c00b00061dca6f8c2d905ce1f343c982e10fce09c442e883905d20bac7478e9110c237c413888390f2620a4154833903be285c42c812310be11bc19883731b493a4672481de9d1f1a74193847c9d1b19b43304e8b916e1a5a744c5fd1ae5382625c8e089d0f09e41a54bc1934a) (ReplayFast.packedGroup 6 0x221c38784a5095a2be4259887d03ca22144818d530f71240e46d81630b662b82259c1e5110a066c443870f10be12942568af90b9626dc41884010a2e1e6c24887a908e2046c09388070556033c016838f06a2335c36d419b8e1e12440cd894d0fdd066e0cd870f0922079444283d79cfe1ee20cdc6850e1e12440f2888509d638244038e1303360f7448184b3024e179473a87a91061066e704880707ae066c3cd82a90faa079444284af90923bda1ebc79b09d63824014880719c601143ea883103ca2214387849110921ea43458129024219d43398deb19121a3a0cdce091c261e6c2758029100e079444286850e1e12444248e17033615f4418840108e21ea43458d1b02421a3c62b86750b6a325c482862f042a0caa0cdc70f09d61dec69f81b70a9209441eb819b0fca2b4c2574e1783ca22143878491198e21f2709c1e51c2e2212704c1e5110a1a143cd8e091c26385e0ad816f1e2a21f2709c24f05920aac38784eb0ef607fc0fb83df096a06fc2438df713ce2c143b58e530a7538263878d9f89221684347461f877a286c32e859f1b3e187c161806b13c5354e1678d5299c700fc67182751b7d1c3e387885e9adb30fc4f4470f946e1c3c4354ccd88022a3c66684c1093613cc68c811f18aa3b643174ce988da049c50a80e5187608cc26181de8e1f0794442870f08da21f467488871092111437a83511ada201c0938cbb113e227465e81eb16ee14b26b6cd6d0a6a058c3dc82cf0d32173c2f18af89adb16842d98699059e1ee2674c1e5110a16bc3bbc49d0d1d1c3e38788870eee291c3f747778e1e221c3bb885f087e196c32f842f086233a43dc82c9143607040e2875915f22c2c0b98d6c99d312740f28a0f9cfe22123bbc70f110e217c0f28885100e1ddc1af883108e2049c5074777888a217a387c85f088a1c3c403885f03ca2214424835106be20c42008471071e1ddc71087ef11860b7c16e80e51c261b2a3bbc1e5110a201c418840109d621243dc8ce911222c9c249862f042a1e6c2d3877700521d5c34e86048e1f1c3c3f7885f16fa1ee429181e5110a2124134827f02b6057473a86cd0d86297c418871d0da2100423883890c6208c411c86cb005e047c1c7889f06ad2df61678b7c99c7199c154877b007200fc3ac87fd0e55335e0d4853e9807011415581b696670d1c1a082550a751c3e16586968a670aac7804521894a2cea0f2cb33110e07943ea8521100e097429986230f361c3c16582cf0fde3bb43dc470f85561dec780833f068e1fbc09887cb111219f43874b3383ca1f541338521100e0974299877b0f36236c15587b9148e1fbc1648f008e1f0bc40a341e583ca1e6a0f8c41b00c615fc3218cd713f90796290880703ca0c3444483010fde19f4134877b104e01cc16c862310920acc10780fd16661aa20f2c521100e1dec120888903ca1dec2908807054a09742998523008a15fc0db896b126237dc19e81f100821c3a0f8c1f1003a05d2387c77b1bee300c0384241854a0974578866719c237da0f2c533106211c42908807054a0a0412e86231092217c70a886b098234640f287ef048219c444382fb8596338a120c4c11a3225dc5e58d7f05f6047c07f84f3113a0ed46678e17070a268a0f2c5330a42201c311884904d2291c33e8b6d041e221c5e586e900ba292c3ab870f0f72180412081630b0a06ec0f24cef807233ba6cec1831d85174e13482b88a6721f442f8533106215e42e985d11abd174e299883106be13ac72c8441088a174c21784b48a6715ec290880704ba0e0c1bf84710a66221c2e88dbb0c7a1fbc2f88d9d0cfa217c3cd86a917960bc44358bd90fa936762bd84710a66221c2e88521100e097431e864511122e6c30483d315f234bc42f45338a42201c3bd8c85093a22243cd82ab0a65148619384eb1e2622243cd8f191b3a1f5433383270c46212450a812711860b6410385210fde291c16f88871c121ad416884b903b239e2290ca151186081c42f81271e3236743ea8271055e0b6433384eb1b7e3854154807300c221ac4ba872b1882028c27788df08a6124444384271736148435a4f1988da21ac6ce87d510be38543cd4d9d9b3a0c9c2758f138d3a3c4a6cec8891b3a217c5f982670c46212446182e305b61fbc5c787b914de09fa6cec85f17e621244438a151186367411a8b189b3b212444380e9024e3c9c236886b05c60b6413382810f723c646ce88dd0f7211c4418879b045a188c2758849116215fc022807303621dac0fc8771073e111420784b49e4f127463f804a9e4b15e44c649078cfa241a4ccc4171cc114ce12e853311ca27841a280710236393c4cc4f2389462be2790c6770ce21fbc18388889e3f19943594f1d868e0d04185892e9e370aa413981831ca636fa787c80719d208ec119884910be10b470a87d511862fcc0ef82db10fa1fbc6aa8f0d06fe3c3a6cec66505b2367278cc6650b92176c6ce8af8930f175473888ef0eb205ac4c340e98cee0b6c13680e895db09b40798aec9e2f1f2c30a822a9e2b16bc4f54f1380521e6a5d1c955110925be21e8ba30db610bc4b74d4991960574360832b066237ac07b86e083370da43bd816f04860944038879b10421d6428c81c104ee05640cd89a10a822c2c0f68d489e23222401486710952221a787c665085a10d44e384410eb2)) (q (ReplayFast.packedGroup 6 0x1acc5078a71059a1dfa3b2cb0f10460b04359865f087e129c161859b077d1d663b483d7004a009c49387608e0f22ac40d85ef81ea0cb227dc00d0006002c3ef819b07ae00940068003004e002c3b080c7023604d46a8875c895f019c00584ae87af00341eb8e90895f038c4f1892a87af009401380c7112e019c02f82ab02790866170867d04d2389a0cdc00d1d221d941548896806b00d46db414790be066c43a8219100e051c3cd813509522b843dc86f517322be434986970b960b2c6b487ee828f0f5c442879b033621d410c8807026a12bc4e1841d110e1dec155825d068a0b6479088270a761f2c3ea87ef028e2222257c219100e066c43a83d7110a221c3cd813509220aac12e83451e421a2a1ebc88707ae13ec2f787d504ce12bc13f46f9943e206a257c15b04ce066c43a879b0432201c09a877b05562c5c0d684af019200fc2db85af014601c4146820102821be40bf45ef910e0f5c27d8623033621d43cd8219100e04d41538af111122e8c43e885f110e066c43a8219100e1e6c153813515e222243388a7d095e12442db88bb0f7209cc5848b2d0fde09fc64a87070cae0b644ed43d78bde124444383d70bde124431188870432201c0cd8875129a29f43f787f7111117be443819b10ea1e6c10c8807026a17bc44486710eb21fbc134883110921f541788c9c9093066c43a879b0432201c09a82a7196d20c6443819b10ea0864403879b026a17bc67a88888eb3066c43a8219100e1e6c09a85ef1112221c182875919ea1ee23acc19b10ea1e6c10c8807026a2c1a2f7c4db0a0113ee10c88070ef624ba257c19b10ea1e6c10c8807026a1a2479083448827044c06442d385560b2c780834104b614ea10cc75908261fbc169888709f621f407487d5095e1ee40b7879b033621d43bd85ef04311d6620987ef05a6221c07487d5095e1e6c6718cd7111108661548e73036606dc10c8e448bdf104c3f782d3110e13ec43e88490af622145e382dd05be316227dc4fb1062217c169888708261fbc33b82690f36212407487d50d1238542d4886b119a05842938efa89f71e6c0cd887505a6221c20987ef0cee011407487d518d60e0448c89dd110912be257888905a6221c20987ef04d21e6c0cd88750ef603a43ea866710be13ec4428a0502662f8c5ef8af90c122e343ac44fb85a6221c20989ef0fdd12be20987ef05c213ea209c2d3110e17bc16c84130faa0c5c4d6441388260c9c16982d710be12bc4c388848bdf0c9c169841305ae260c2f787d510be261e0cd8875155621f40b7857b0baa2afc4c3897f1a7e1504250865d1b692aae16988871092283e5dc8c7f11962d840b08eb88bdf0c9c169841305ae221c3cd884904e220ec42f85ef18fe124424f88bb1d4a21f24c1c885095e1f5413882d3064e104c16b879b10760b4c443884910be17bc24888bb190e21f22f7c2d3110e1e6c0cd887514fa222433389da8827104c42f447d92120b02209c4130f72283c3ea847d11ce21f223ec4130f72260c23e879b033621d43bd88bb11de09dc15f85ef0581283e20987b9130611f43cd819b10ea1dec1388a0f11760afc16088ef0bdf071c48485ef0a01283e1698887196621f24c1c2d3110e066c43a8491094e128457c89830faa283c1698887179a29f44444983833621d425384a115f2099c46d887d095e22142bd88dd1af512be16984af110d11f60cd88750ef60b6427d8889062e1f943ea826708fa129c2508af90eb3236c43e8891110a097c304857b0b8a18f223ec19b10ea1e6c09982d916362244442441385a6221c3cd819b10ea1dec23e875905b2217c25389ad0fca04cc20985068eb3217c0cd8875094e2b6c1b38758917739c43acc8ef0eb113ee1698bc1110d11f63cd819b10ea217c23e888509f62aac5938983117612840998506964f1e6c0cd8875064e1dec16c81170f2237cc099850709422be455188891e222e72555c4fb10be066c43a847d110a0b4c443877b083a2c9c45dc19b10ea1dec4c188bb09162aac038498395f2211c0e28ea289f7217c3cd819b10ea11f444282d3110e0c9c3bd89831c1213ec280849109421a2c57c8d811e2113ee3cd819b10ea1dec2f784fb037e2f9415f4e098a0a13f42f7812d094206fc42389e30585260e0cd88750f36260c6f9c2d3110e1dec593c2d90fca26b65e08888930704cc4d6447d85a6221c3cd819b10ea21243bd8ef70faa376413889831dde17bc16c82c1158e210c57c890909421402169c85f05a611f43dc819b10ea12a403285cf0bc62c9a5e1c6c31c4511f642f819b10ea12a445f85a1178611f44424bc3833621d445f84a91be6171c593c92b15f111f60cd88750926046c5e18b2685a70c9c0cd88750fde11f40ec885f09520b4a34dc4a90d3535a6776887c88fb335c444819b10ea1ee44248e09110a35a42ef85cf0bc621f457c847d0cce1f5416d89929ad3066c6b488749c13066c43a87b90bb235a645f885e848f091c6b44cd785c219f41348c9d8e0e2332644c2290c412cb613382690faa1fbc18082c906792b860cd8875059e354c7148f230d2d2a2602280b5151224f46fb470f8cce0c3435a44b38cfa2cb20f2c2cf1612260c6fb419b90be12cc43e819b100e049c0f288850f3613ac014870f092221244c980e5142a081c78781df10d6130c64e419b8336) (ReplayFast.packedGroup 6 0xfc15581b5052622f25efc261067e0c245ae4bd5859614ca5e6c823068909861538341068e09844114bbd89222cfa5dac5cb0d252ece16c80a310352ec60588298971b17dc1b98c5113752cce2fb8bb092db09dc4b64a9b85522732516c2a9031628b2383c8410fa23a7c38348ab816201c22f7c5ef11551d8e0c6876315360a6a543c1af031201c22ccca8b14221662122cb33171a04ac1224a3184ee071c60b49f784b62a1a0fac00d03ea28c22f3c00f0382286a0fac00d0fe207d45d985e5111a16841de85951aee0b645188b391676179c0b188cf169a21b44fb8976969b10b42bb86609463222c6d8888c8bcb09dc13c801483eb20245a681f50bc9179e43b84a90d2d07d61de81f516762ce400283bd1436099446d41f594620da4010801f0bce093c0fa4a31800a0ef45188a1a8bcb2ecc2f24b4d969a165c5d9c697175312b42528b92969b165c2f2cb4d172617942178d54969b0f741b3400d8fe22d34006400380063c72169c00305a52a260018a8883cb000c0f24b3380062cca299c0030a65090600182409747000c78b4b9d80063b4253fc00314fd0d6600183589733000c7714b9780062fda5cac0031cd92e360018f009703000c7594b6b8006337a5b0c0031c8128160018a0496bf000c7154815800620524f2c00313c90a8600182a096bb000c6fb4b51800637b2493c003124d245600189149413000c5044875800621d2435c00310d5214e0018852925f000c4974937800624da49ac00312692c8e0018cd88ef7000c3bd4abb80062f524d4c00317f51dbe001876e9097000c425494380062e0240cc003103125060018940848b000c122434980060d221a7c003069d0ee600183b8914f000c4a1434d80060d321d7c003075d209e00189a89047000c413480f8006203a3fec0030ff91f9600187e48f97000c3e547af80061eba3c8c0030f211c9600187248d47000c351453b800614ea038c00300e1088e00188a6801b2024183800d1b1a0b0c32c8279164500364048307001a1adc35a8a8b0b010036404830710c2088c55d848b001a2e4a111c003060e208c16086b304ee088c53881e7068637dc3ce4b4d90121fc4165888b05921eec2d08b2d909a2c9e48d881e9647242435a4b1b816a2c5615380c8961f12a46194b09830a1582583c3731c212be643f886106a20d5c4f486db07822e4a262c6770d1225346c3847b1d0903e626280f909dd0eee0018773064e0ebc1dc83bb0d3a00a43b68aef89d6106e45b8eea873315fc20d839893770dcc2fb8d41014626ec3844ae18aea15bc0c5855a9557184418786b68a97152c644461f8a96187a0f8c54b03e12a962a58b509523152c64741578a96055a545c54b1cd1051e602814694ff344c0a34a7b9d4e051a52aca55028d294e6e581469407280c0a3406d80da051a516cf07028d287e7828146936726cc0a34a179dc2051a4d5c9ab028d28462a58b5c940b3ac40a349ef9b2a051a4f6cea1028d277e5f38146939327240a349db8a9638724eacd1d028d273650b8146938734f40a349bd9cba051a1e4c3c9028d1b9e3738146935b32e40a34989977a051a4c3cb5f028d260e70c814692c330940a342a18542051a47bc8f7028d254e653814692a3379c0a3493b9aca051a499cdff028d249e6ea8146923338040a349159266051a00cc019028d22ee4ef81469153362c0a348979a52051a444ca8b028d221e5488146910b27340a3487d945a051a43acdfd028d21ae6d5814690bf369c0a348579b2e051a1fac3f5028d13fe27f814687e70fcc0a3485392a6051a1e2c3c5028d21264c48146906335ac0a345698ad2051a403cbf9028d1fde49d81468fdf32a40a347df95de051a3eac961028d1f165cb81468f7332bc0a3479b9422051a240c481028d1dfe5ca81468e171c2c0a3477d9946051a3bdc857028d1de653d81468edf214c0a3476b96d6051a3b4cba9028d1d965da81468ec72ecc0a34761962a051a3accb23028d19be5a681468cd729fc0a345438a86051a334caa5028d198e52981468c4326f40a3461b93aa051a30cc9ed028d185e3e281468c2725440a3418f831e051a0c4c189028d157e2af8146830b06140a3418d831a051a1bdc37b028d183e30781468c1b185c0a346078c26051a2cdc607028d147628e81468317062c0a345818cc6051a2bbc669028d15d62ba81468ae315c40a345738aee051a2b7c66b028d15b62b781468ad715cc0a345678a961daa2b2c54b0c3506462a581908ac715ac0a345618aca051a2aec563028d156e2b381468a3715840a345158a96186227dc60d028d12be2ad814687af15740a343bf8a36051a1c0c515028d0dfe2a583808337152c31040698a961602033c54b06fd017e4548146804f15b40a340258a9619ba006c3d907ba1112005c25d0af61912001c759064e13ec0cd83d700d2019c02f80250ede0034001802700162fac3a689150ec2031c08d832d05b212bc3b283bf0b361acc32c8657058e10fc0e284a905ad166e02f8003077e0ecc028819b0eb2002c00682670ec2009401380c702360cc4116876f17d61d3413f815b0b36164c30481f90efa124c3b143bf87ae13ec0cd87590006002c006876f17d61d3402f806900ce24543b08025004e031c08d832d05b212bc3b28b0f077e129c222843f1616197c32b8779058e))) (q (q (ReplayFast.packedGroup 6 0x1ed25b2c79707461f443da8b6518a302d45f1c06f10820aa44ba87eb1b0e25344668c9f116611ec0ae8d8496cb2d941d187d10cce1e5c3da806f06fe32cc5af887296cb1e5c1d187d105520e8c3e887970f6a2f8c43b806f0b6e199c34486770fd609c418b8b651b7e27844014be380ce2f8c625cbd910b52f8e416806f10ce0dcc75d887317c6056c2bd8c4b0b421504362865d1b7d312e03786891166191c3f58c05980a15525f1c27f119a099432787eb17c61552602c17717f309c45394be382ee29ca535c18b054a09745358823143d25b62bd85c50a2e26146bd853f086205a45ca43a38f6a30145f18bf912da312c3cb885b0af6148c311806f18a2219c1bf8e2d105a0dcc465815b02ba246c3608a5f0ea21b4c38c8e1106a20d5c2a283a3093e142453e8551190f08543014c518af601bc2168c2500ce232c51b815b092235ec53e887b0cca110454a8b0a9897216c3da8c4b113610b451b849100de21044658c95193e1a3c0ae86751b09312e5fc896d0f2e30961af8e2d1427290c1bf496d97c61ed45fc806f12da21ec33888cb0d12056c2d0879a92db0e042bd806f10821de4465815b02ba1b3442d84c513a6186c3f58d7b0a8a25b41be8a1316152fe65fc87b497c721dc0378be30f693016133806f0f6a210414588cb02b6309443b8c050bde200a612c5b7164d301646b88e710e605dc12e857b035e2fee155879694b70aac52d4be38b6e210459349ab804e0e044d54bdf8ce21aa25d1c3810cc12a8e5ef8a5d82561a8a49ac65d0ac522de1bd843490f317443cd470789f61ac229ac5750ac101be43c885b0dea01ba233c57517c6287a1ecc7cb1d5201c2037c06f0f2d0c062e585710fa90bee15282cb05f60c044f38341049224d20d0c8b7087d01be233806f10f2068442d4295877e166c2cf41a18f6a200c52e8351034227c458583d907a221cc0b1829510ee097432289470ae9068652e880305561ed40d083bf0a6a1f44150818b0ade2a8c383896104ea2aec5ca8d0a95470aac32f8aa315b21dba2cbc56f0316225c21883f48a6b200c5a1887706a2099c14a88730b960cee46e8a02852b058c2d98534834329743da829503421f4214ac35110062e8c21d85970d2a2fec21d832106fe219c15585171c5a3554416889b15761984333829510f6278477e833b171a21da5fdc35110e62f9e0b189468b2f0aac2e585930b2e1a446fd8003176e2d744978309030e08aa5d1c6930b42172c463887283431ed460286930f6a30145fd81a08677278412e88e517ce19020d0c80314ba099c3da8c05184a0d4446d827f10e6056c0ae85170dba15043618877105a099c3da88411b761a543f58b3310f60684051828b051a2f2411c84050c5e17c42a78f1f1136267a0d0c9e107660aac06480cb16ba0cec0d086151df235e45d14c2585560b6414580a301920cdc34a4a5d8f6a200c52e8444982f172c4db4b1f82622b6252ec8b7163e29743e84b438aea2d0a602c5cb17f12fee45b89b717f3239c4394be78c1601c25a1c25d0b8e166c31e4b1f88822b76155865f0cae2a8c067803f10461eba551c6570cbe2d7409883090f5d297613388cb11b6056c36d8872939f2d74066446780de21e442d880308ce22dc5a148c78a1614b22fdc2f70bf6297446b47078ade09cc33044679aa6200a190cc6b00ce2f62076c6671a1901be42d887900de03b43118797064222dc34985d712563ab2190c32700521a74233887306421ed40b185c70c121a5438388c7095d1c1e3598667095f232c3e841cd8c1215fc022863d17ce212c32a86571042167c60e81cd114d119e43d85d10af62e6c56e88b7139e18244db8c4a8643188c5c782530bb20c9c60286931a5e22dc2568aa30c1218f42bf80670842018c030832108ce1e5a190cd0909ca199c19086b688cf3c7c5ec88c083c7142c10681df05ba14a419540ed90f20c9c03780ed0bb2078a076c0ed064e078e0f1858117d503b62d085d101da21ca0f1c87b005201b2076caa70f6901be42d887900de21dc07687eb03c626f43da82691c922244106827f05ba057458e41e384d221dc42088731326392410681e304fd03b603780ec87af16cc0f3c16308cd00d625785810cc2269c16082bf07ae183406e81e7006a01c2076c877064e03b42d08c170f6a1e5c014858116c903b643b83b70d261ed445b832711220b6445d8bfa80df21dc5fc806f023a083419887eb046e0edc3da406f864e01bc1db87b501da2fea037c8771c921fac13488cd180a1c1c037866705b20b743598b1d149b17c40a081450aa501be1068e4906560cb411980e700de2c72106c2df023a0cb20f1c2dd163d03b643b8903046e2244439833101da056c0ae80f71082048c3cb8e75041a078c16e8b1c841b08dc6a441e38fd620b416c869d10821f4417f82a9067217e44ba88671136028c6a040ed81ee210413f826b024603b436086e1041a078a46cc8d902ae29325fcc5a110ee30145fc87eb119a1c1c3338b650f6a177c2f188731bc6142c6b64b65846e2d944484bf990ee30142d0884117f21f446f588cb182e1ed411b815d17860cc260bc5cf059a3a2a602c32717f700a43cb4bf98cce3a6c68687b50be208dc3164bf789021df43f2884b12652fae27d857517cf1acc358863d1b86045c3f2821b0ffa0c825f1c25d1046) (ReplayFast.packedGroup 6 0x1eb42db88bf10a11a6e2d985af0f5a2144167869a87d318e43cb801f095e0fa41f38bab170a168411b87ad107220b442285af10a212a403287e3119a14ac47f838708de20f2416c16f140518e63cb801f070612bc42685750c72215427d88b9110e0df42b081890efa01c231cc63908de20f441c8d7d0f2e23fc00f463987d20f9c1c383510c7220e23e8cd7d16f636f45bf867d05b2046c1a182cb0fc51e5e23887968c730fac1f38d7d0fa218e400f47d187d60fa458784a9107a39ac21e479787d60f9c31cc4ed01de2dfa257c3a107d20f9c257850b0a2618e400f8797104a11c453083868f2f20e4257850b108a191c28483ed07ce0d7c3cb884d0c56168469c47979e4a16842e8868910a118e6257850b108a1f4442687970c7220e23cbc4af0f2e215432683eb00ce20942cc883d0cca2f3c41c48038da600ba3e8c4af0a16144c32783ed07ce1f443fd862f046e1aec13f47d18fa21e3a3f5c16504fd1f4615587d10f9204d43cb88550c4612bc28588450fd601ac26d83110d6e0d1450886b512f620f4401816902e2069438b80ab0199200e1f38aeb1a7e0d442be882508de29423f5c7eb125e0d123f5cbb301911f4609a879710aa0a9c578830d151a136c4974797895e191c5bd478b904a2bdc41c4771845a285231cc35f142626622ccc46f18f512be1f483ed0aa110ae5bf8bd1093231da1eccceb10c10e8e2e7895084a313d4277807d18d901b61fc849909e9012e6c986970b9e309a014c0290f1200a400f878f0f420e8c194878704a21e7c03681270ece230c50a8e1f0096081c248849b07e21e0c11a89050d9630bc2fe8511179610aa1d1c02904a21e7c3d08e8f003e226457d842d1a9a3a3c00f8899085a01b43c7879905460ca43c287871c3e230c50a82710cda0b64103866103be055c11a82bf059a1e0a128c01f005232143d04245872211020f9c2c9048903ce128824300e1030e5ae818713fe24f2037c50b1cfa2d142a88729042638d200fc06f003e21dc06187eb0cee0e8c0ec88410d1216bc2da85a50d1631fc39486fb0cee23340758c9d02c9007e06187eb1bb6007a043c9fd1bbe24ca00fc01f10062fec04383d901e6007c40183a30f2e093c49b8131007e07cc0db86390129021e07983a307b217242ed89f1010e21cc00f8803049e1f2c2408797055624dc65388e503d220b40388aab0c2213745e3822a87b3007c4018bfb0746007c40180f3095e0f64332824f0f2e1f2c1a28ca711ca2d74555861109ca19041d8842087b30f64257c01f10060e8c12780f30f2e0aac12089e1007e1f4416c8c8d03590f66079801f10061f2c3cb88e519c201c2043c0f3003e200c06183a3049e05bc2ea857b157e33e4123863d1a7e0f4430489f107b2021c04681f913f606c2079c0c3003e200c1d180f3095e21cc0b785d50f2e0aac65444af80de030c3f588410cee1a242dd85a9119a31fc6d640f390f621dc03780c30fd60e8c4598c7f1bb225542d0887302de280c5aa82f10fa20e8c439816f10b621043cb8a2b1cea0c84416886706e639ba061c01f10060e8c164824f0a661e5a00fc3270f2e00a4037801f10ee03cc15783a310823bdc3e8827105520c5c3338975107629cc6958aed031602c46df8d0d0f1620fc2cc401f81860e8c25785d50af605bc55f83270f2e00a412980f3003e003c3f7889b0ace06440fc80630ee1226e1548aec803f0e8c257816f0af62afc2ea879704a603cc420889b12ca0aa43e885ef05c60b9400f81c10f160da442d401f874607e400f87710f1601cc09f8b1c91370e8c01c803f0f1607043b881f881870e8c257816f0af6175469f8abf06a20c9c3cb802904a603cc0d789ab036200b401c80450186019c44d8465086a29b41a6489b905a219c44d8e368bdf099c46585ef051512be3cb8873095e0aa450787d09947379430144af864e1e5c01483a304a603cc2578ca7105a283c3e88271062e29cc47e8a9b178f05dc68b8866941f01bc4208a0e895f0c9c3cb802901e60e8c0ad816702da1e2c2578aed815a25d2079c06f0fd619dc3cb884101e60aa43e88e9f15d903ce651887700de1fac33b884104d22f1c07982dd18b1329e2bf8cd4994701bc3f586770f2e1a242d08ca3074632a44398269194d32a612989650af635ec01f8abf035e1dc44fd81f8994f1fac0378c7f0cee1a2c34483cf10822ee465f87289947376c3f5484f84ea213a64ec1430ba532262b78ce49897117c35b806709f52f8e2f8856297bb1a24323852d1bb22f7440f49f98afa27e25b2c52d0a12142c52a4937926e0cfc09887ca933f127c6f847b5807e06da1d1c7b500de2d9443d83a3129e21ca1d1c7b507461e5c5b2899f10f601bc3388c88933f148c3e8887b00522f8c4cf82a7122a03224cfc7d110f600a40338c4b105a1f44153806f1082219c44d89c5098e327c4d285c10e521c6c74286f30996029c1b98c1b0bfe267c55b4be3854e01bc3388841014602d44338be3129e21cc644882d11360dcc4e284c7183617f42ff89a50b821ca455b871b133f0d5c4cf4c898afa01bc34485a11abe216a5f1c0b517c631462b98875808a21d25f1c06f06fa253c4e1887296cb1e5c1d187d10f6a2d945f180ad18a2327443989c31912261a64eccb300dd323e15489ef124e3226022837c97c70e8c3e8879717c6)) (q (ReplayFast.packedGroup 6 0x128c2068816974f04bc26b801e83e3097c0f848f9897212a423888f8973b10343494b8b88de13044e24b85904604dc00140d581aa22d25bfc2df17e12dee18f84d50d692c3e0848b0e96ef15dc1bd8a948f231e443204b55825e04dc0384b538962360a593c41707392c7e0cd806308412c7625588168bb7176c2e488169633107400f4b0f844201c257dc46f06e6345c57bc177185606b242dc57f10b52bbe33284a90d692bae3338f1b055206dc01c803f0eda1ff413a87ae957f010c0d84ab19096190a246c56f09192aae1e785850e952a8e3388b469513128c20683a48f9304dc09787c8924735ec4914a7f885e128444a4a6f894e12846a347078b021c1a536c66513090e8e1af83a313d20042040c081035921d62bb842d10e9298638d872894a3011451540f7866203dc2db862d042a2662515ca3711de355a509c5f10a3500a60148dce80df00a403745ef805217ba3c5c0290f15078e01481e2942300a46664a0f80523bda506c029178527fe0148f26898b00a426249fd80522c9a4fdc02919d11676014859c93ef00a477849f180522dda4e5c0291df50bd601482f4935b00a476c4409805210224ccc02918b1264e0148eee92f700a474248b5805222d249bc0291d0524ce0148992922f00a462d41df8052077a482c02914dd23fe0148c20916300a445848bf80522d4a457c029185d07ae01481ea865300a419448878052388a43dc029115d21560148d5a90a300a468a484d8052318a422c029186121060148c78907b00a4639483980522c62412c02917b5207e0148bc88d7b00a435e481180522e2a3d6c02912091d2e014874a875700a41d546c980521b2239cc0290e711cbe014872e8dd300a437446e580521b92370c0290dc10176014805c8dbf00a436f472980521ca2365c0290d951e3e01488108e2f00a464b46e78052207a334c02914550bfe01482fe8bf3104427b43e987d209fa257c9c3031628341be448d831623da1f4c2690fcd0e9e1138640874b2cdc008801300120eea130c6e704c10a163278285144d0e86244866083db1234330405b8bf208c43174029805220e202cc12f00e1015e20b83948053210402c836103da015c41e846d005212bc28e871703da23bc2488bac80b3249401440578052196c22080290caa12bc1df837b10aa25c2014c3e9108a00a442880570f1e213202bc3a700ae016c02c83a1074a07b4334846d1d3211c43d6882490ab2a541ac47ad895e15ac3ef893309f621523c7c5af17550fa61f4882506be12bc0f683a7074a0e8402d805900ae19a42368e9910fa1e3a334c02910a207b424e8bad03db00a40f6884511fe0fa4257887b104a213420b87ad0cd222fa3d6c2530f5a00a4428884b09aa253c42a443d826a03220f6c88711fe21041af8579137210f40f684a7122e12da21ec483091210f2499c0291af923fe2578029110e22e4420856b082e13e400f84a103da27d42cd880f0d6e22fe6be88549173104425384f8910f213443dcbab07d22094257802910a20e9c1d283a100b6016402b85a10b5e2e9c43bc56d0702263243ac37b08bd024627e809109f121ce33284a91775219e1f684f90c6a10fc32b86b090b7105c322484187d2209241fc6f5087e139c1f647fb873a0e6c1e880088fc712a435847d187da1a5a3e4c0710d46183c3214797826a13da3c5c5af17b9083e33e820e81fb19f407e477b81ee398a385c3b11d01030e15580c288cf0aac23346e7854e2a8a31cc2ab163d141e09889f68a0b0a9c5444003854a000a281c063173913ae2bd8ab0827713ac09d413d89d604f225ac4eb096912c627584b0884313ac210442589d6109220fc4eb083d139e27584e689cb13ac272401f8a0a007a280c503003d13f6280801e89f313f400f44f78a0e007a099c133003d04de09b801e825b04b400f412f825e007a268c4d1003d128e251801e8943128400f4135826a007a20ec41d003d106620c801e882f105c00f44db89f2007a26cc4f7003d135e26c801e89ab136c00f44d389aa007a255c4d3003d12a626b801e8823104400f44a7894e007a206c4ab003d0fb6254801e87d70f745fe43e78b36272a1d1c5cb13190c062ee876a805300a4257838107d220943c783a310720d7c58184ad094a0c0400843a387d220942578029107215cc53f41ed802600440048716805307b400f840d0f920fac3fd80291b5e1f8a014c3e9104a07b400f83eb0ff61e3c25780290b0221141f383ed109a240c3d683a30c7211b441e883906f621f44e383588c73049c5bf43ed890224cc3f243e787da0f9c116862f109a120418d884a87d70fac3f1878f0a6621345c2822d17a914ce165825d0a650fae0f6801f108a12bc1f488250ae63bb43d6824f059e0fac236878f107a0114601857710fa22dc3738b9487d70fac426877b0fa221521f5c3eb07da0f9c2768c350c55103625783e9104a15cc20688750f1d103620687e3095e0fa44128573119a056c3c780450e1510360f68029095e0c5c1388a9b0f1d07b61f488250f1e01140f682ab026a033a0f6c7fb0c721a7c2548c6f07d220942548a8511de1c5c34e84af0ae627542548045081a22fc34b859315de10bc4d682d103da1b9a34dc57706f6156a31cc78b07d320e41f485a1175618e21f4c3e90ff618e43cb801f095e2eac34d8845105a) (q (ReplayFast.packedGroup 6 0x3a444687f10b021d544c683810446198418c843108f92636133898c93c71cdc193868503b20b5c133886113c630ac4468bdd01d216043f887551d6e088c4c6c8db10fd088e2b68a7f0c360e044c686610b4210c43478a1b09222a141114bdd8e6e2184659837f1c5a21fa4f1c861085a278c332888d196629f45ee887e93c7218421683270d0a076416b8a9f08c602cc659887f112a29fc6aa8491094e278c5c98015129a20743f84c55919a2dfc0ae86c311f2215261ac1d905a1302e099807096631ac435a87fd0fca08a475548f9846a08bc365473790c2232c39b8a090fe11cde59885230d761cdc0a08c91111903be077868a8e6f056c59887bb11f2222c1f28e21059a247439b8ba891f32cc429186bb0dce056c73a88330a461eec2d0882d00ce31fc0a28141144e154c4368aab0cca23e447946e78d1e1b9c24886c3027e10fc4778e7106992cc6133887f1662222c13f8bbd82c22fec6104b3194121fc43dd8b8f10c12a1e10288b093f314740c2869a9337028c51e48a189fa04b407047558cbe30742f2461f882e13da300c3b10822140408b84e88a9b0fb422243ff87da23ba141c2e71781037606e82c2847f32141bb826708da00941e582f705f20bc417384c110161fcc11f83ff059209fc3de815b11b6057436188810d9639d468c8834847f00941e582e710160a0c133846d05ee0be4260811b16ba13bc1da84f3092a09fc0ad854d11160934300823f0556329c41a8373144e0a1c66746019116056c2a7c24d055615d40c481ae8a9b1304203861f115e2f2a1ffc02507960b9c405828305b20aac1a04377804a38c2141cc85004a1e7a0fac7210e5101761248b5c804b11b426083cb05ce0bc4012828306ee01743ee81f507fe15320fac7dd059a1e9c13f88db02b6228202ec46d09820f2c16c82e705e2009414183770a9e0bdc17c805d0fe215d46f0899a80bb1304165853313f213b439d805d0eaa21840fa86991752160c3008bcb0c9222bc1fc8eda93f314cc165849110c207d434c454f8f121e1c3ce854f04fd0dde236802507960bdc17c84c106ed266e155825d11ca278454349778146032a450c809100a25f43cd454f8596153c12e834302c6046c3c18bbd09dd224e0b889f88e7730d42774679870215021bbcdd3098228441bb8edb14ce302c30fc5f518aa2cc424d84ec88a315c440242838ca20a0c229423f8982193411f84508a9f14cc5ff87988a9b20245ff8804847f191c2a68bca804b0a041e582f105ce0b64260846d04ce009411f828707850096260846d004a1e1c3ee87f1055609741a2811b038613bc3f684911735009634e8447004a0dfc260854f0c3e19e4165873b0a6621840fa8e2d0d3220cc5d48599084e261233cc7ff10122e6c4b689948c3f197413b82790c3e2024687875c8c3f0b2c39d853310c207d42f281711239153e34e80250cf2153c39d85330c3e21fa39dc2cb0f261e746dd86970b8e383a30fc2790cbe0b2c34e853310c207d42f28699183a2ea430f81c511b6347a33cc3ff1009153e16582bf02ae1cec33043ff8ffe2e3c44943cb898211b445089770d5a266c05286490cf619e414484510426153c1ff84ed18b21b7c76d88af0da20f2c62dc02f071d3166260846d12ee19ec3568679114202944cd828904261924228854f07fe374261ac07b09d930c609a8344985f130435f4c2b85ce17ba5c2c4911a360fb23a1c2a504ba2e1419f46c98d921d0a613c233189d0a36292828c97fb0a940c58c888097012c34a49eb97fa27ac0b08c218d12191c33986750a5a1a3c1e5885114c52ff66598bc78b5e16a42dd8bc710992fee2dd85a90b5e2f1e63f8028943b084c70d45978afa252a10ec56f0316225c24685710b2e254c6888431043a212c07987f71a05261e33986890b0f161c2c28c1281e328742bd85d1173632841f680f1137235ec4db8517130e10ec0ad8837112e198450a866d045a09fc438863d0c9e17c46094a1d911a2f1c3fa8271123e1efc11b889106620b6408d89cd142a28740b481710e9a210c3d04a1d87da1e8473a8837064221c4067844508de0dcc0168a1c978f09a45fd87bf137a05bc466820d1c921e845e383211cea0b7443888370dc21b040a28141144d2fee11b83310656233416e8bf182ba28325eec49111292f6e08d8330979f15fc20b839e979315d40c587b895d7058c65d4a9987da2192526c92b1a8d28163df85d910ca27661f68692930f09cc13a874c84071f9c101898710ca16043c989d905b20b6c3e6818b05522a6c48c872b04ea254c058876d10ba28145748eed0f61276619588cd045a056c2f787cd03160aa478d81ad007e00e44ec8dbe930f1f9c33e82e10d3e17bc3e68a99091921ae43580ad130d015e2bf805694130b6c2f74203949a1f9c106826914120cac196807901ce080c432867d0569080e3c988cd04d217bc3e68bc904060ac2504c793119a056c10682e105b60b7443287cd179201cc0918331045a01f41548aeb194e15ec4148a0910ba2bec42c4bc982b6077c370885d0d8205742bd87b104a62baa526c7e704d221845b988cd10ca08345e38e4914992f1e195832d0466039c4438ec90561293616c82db05ba1f3437086670d82293435940f781ee0caa50bc5cb0d2a285c3b44bc38a760afa5ddc4ab0e0d2eb63da80709757) (ReplayFast.packedGroup 6 0xaa4139818302d22b8c6ce82171096094c0588299062a35ec0e94003855203ec0618003034a030448a419789d2120c411841d09ed03ee07d893105522564058892f00e206d414989e081f706a400182a901f614142bf857d06fe09040dd8ccb032e0e5c0d38639104610941d783d314761caa0d3c1a90a0a0dfc1cb81350832208c4ff41978552332c2be857f0006065c0d38351172a2aec0a681e505660c3474b42b38552332c28281a90006056c159813116ba208c49e822b0be214541de8d43128e220c43487ed0cfa2f2a159c2a9159107961548bd083770aa40d4800301f614142bf857d0482065c42c886110ba06ec001815b03520aa44678cdd0b66218c3d881e502ce0b3c3f3876d1c1602b44328d31053106ee15481a9000603ec282857f0afa090409a80cd015a1db40b381ba84830dfc010816d03762a145e88639072e0f4c21241bb90c2217469287b081f7000c0d482a9139e03ec0dd82b302e201a44ac8241016a219442c8b8b17a10ace0018197034e06a4154876d029e059c0b489f300d221641208865171604d46188823083a0f7c28341bb815a180207dc9cf0352019c0018197034e0aa45ec8b1515ba1b8c07d83b90e9a0c3414c80b1061a0aa4546834509ca04d207dc1a900ce2f6458a8bfb000604fc0b3816900d2188c12087bf110606ec07d87f48377000c0b481970552352c67240fb83520c9c14082690a160dcc68b8551042605f437f87130ea2180c33f81bb0566174c07d82fc97f7000c0d4875b10e205a412080688dc72b7458a81a900ce2f644e7800302b62fec3ad813f02ce05a43d9806910d2253c43785330fd209a433e8c0508e2083c5b68947119e0d4c2d586e30d8634643654bfb85522fec5e84c23826a30c458c8822980b04d400181a7055230c456c882297f706a41548b8a95bb000c0b88add00752f4609a80ce939f000c4148b1517a21cf40b889ce97a3000c0b489ce962b02b44ac49cf8006273c32b803a939f000c0cb82a9109e273c39e872b0c72208a4e7c003032e0aa40d4806904c2273c14d8823066e00ca4e7c0030cbe00ea4acc2a9127a273a300c93d16ba2c52061c0030552065401f88230531000e15480c312b2000c06243df80aa0f7c3004bcd8c8e154a001c00301860aa401f81991799033602280cc92b3000c0c38bd08007030c00182a912b224bc19a8bb097a302c414989e100e1286e26083c28187017406149ff85520d14614892e92bf11bc3b7c37319f5186601f852488cf120c27242a18eaa20520d4c2a903160a840d481ad0c3200e401f876f0cbe09d41398dfb0ed906a615082a908ce00fc0d4893b0edd119e15484670e6f04c406744678ade1dbc411865d0cbe09d41398919172a02c405a807114a6246405a82a108ce31441548345026a110439b88651b6620a4508885892b30aa40d680c3122b00fc5e647378e6e18e43b747378e6e0df44e182a103160aa432f827504e6005401c81ad0076218239bc2a9016a24547014223888a3514030808d019e031c4778a37054e02fa0f3c8610446222c39b89d90446222c43081e70f6b1bd459c41e78b42088c44587b510c21cdc1f681e68f6b2184111888b0e6e1cfe37a8b3b13b11cde43089590f3a1ed44af87370fae285446182070afa15c4419832108e221b439f83731b4a22c24afca1513fe257c46149ff90c21e744ac87b50ae215f441984710e7e08bc3eb8905920a232a4afc8610f3a25643da85710afa20cc238873f11f208d4117828105520c844368b8b05fe33dc466473f97e604843eb832d064203fc081873f10d91ed646182d9142a08b44ac82231116286c4ff87bb0e6e0f944af87d71a7e197415487b50f5d27fe4ff883317f6286c2388a15045a230c0938861046a05743618c5511f22f4435e87f117e6124444687d711363c6c1548ed7036d2fee46182d9142a081c46588cd04fe1f5c3f882650c9e09ac19c8a9b1c36289c4364a1b942a25640ad816f02e205a446588cd1bba1eec00a87d70fe223e444d8e1f111927fe4ac886117a6056c465898d0fad256643f89ff11ce1f5c46d826b0c9e099477687f102c62854461820705b21b343ce8e1b0e3a0ce454d8aeb0a5e21b468b895893ff2184111888b0f7627fc5c787f093ff21fc4618a15040e08b439b87d710c20ca410688cd0f3a2234458815b05523c6c039807d1b7e197c13a80151846307401c886d106606b457d818a8447088c4ff887f143632cc325827f093a2e4e5fd868e93ff088c4ff864b148927fe13f815b0446218424e81271cea20cc238868b0662230c33b89ff0206237a50dca4504451d560b883691dd1088e111879c879b0f341e383868447286c3aa8223106621841938491094e12845c98c590fae0aa410e832110da0dcc53e868b129a22343238c050fe131662c18737119627f40ae85c117bb31fc45a4a1b90c21d541118833064e39c44778445087e24ac51b8815161621b423789e30fae099c50d8181162e2f5e0998bbd825a01c250dc16917ae03a43f849e38cae0aa410e818306e629623aac9eb10fd088e11187d70eaa21844c68cb310fd26360228c6b1c5a21ae1bf886a8eab21843dd847d1e1a21fa23ecbbd10990b5e218834c84471cdc43089e3044612a4446894f14fa3af443f422393c60c9c342873703b20b5c4308bdd1856)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc665405f8f6600ac04482a9010a2e541a4805f035a2ba407987fd1761017e10b88690f660224042805f10da062c285802b06a2090402682cd1e1221ba026c31704e20afc1608909009909060c587e9042e21a4001880103c608ec71281e280bf022400188010552094c02f8ca7010500ae120802b10da15d42bf82008057085c434802b0f6616cc468802b0f66085c43480890552062c121c26514e6090a149c8570be23042132c27104873bb43f4402b8112199c154802b0316213c0f7865d04e6294c3ad8ae90ffa01c4058891883df02241548667109e02146df8d1115d2391c3ad402b8486085c00188010c4609040348045005602241548397083236fc132827f02b62edc0f742438c46090410b80690006200410b886901ca0e0c044866703c61e2c3f48e9b10dd09061208243040202246df803f0552062c54d8b81019d090e32f844110b109060448243048236fa121c0450552090c0c583ef073d090e022837f0735090632f827504e61d6c60e8858842f085c4c68858842f0df44e182018112000c0418800838f32c40498cb48113000c044880081431084320408990e208643f488590552071c05688430196022405041c790e208643f488590552080405881c70eb600e4067811b0a060cc4038822d030e34ac0d68b951905071e10c87e910b2000c154883b0f66071c198832d045a33b411a822f05d6079c0ef88690af636720e3c11b0552033c0e3803f00e1071e0c18273055234ac0e386550cae05640b48dfa84030aa4100893905b2356419642019b461d6a0f2c865065238ec46140838552020c19080b512ea080a041c2010d3a03c40428667055209fc0ad81e5142a230c041822d05b2191c0d6817715cd079604282a9176e0792041c69d01e2008c1208dbf04fe056c10b87e9010a0aa450a8c55045a1ecc0d680530105090642c827f02b6085c3f48085055201cc03081e5041a31540f18a15024e230c52287b310d2081c4378e470bbe22c43ad8cdb0ea9085e04286670d3a0aa414082af04e225d418b8dbf016201cc0f28a1508e2049c4618a45045a081c43781b705fe040c61d84ef03ce124435986330d25080615482650c9e09a43f48a7302ee34dc2a941e5810a07940f781e6810b00e401f80850eb507be00182a9019e046c099833100e2014c67641e58552212c0f2875b007206b406781871815069e1b9846f19f6306c22a82131c3619440a0827e821f0c5403840f180460aa413a80ad034e36fc07880a10fea2334056827500060aa414088650642244c438815702ee050414c8e1b021e08041914157944e345c28986ba814309d405040f184ea069c6df80ad055203c43fa80a192e6055c03880a1062a195c14e40f184ea069c6df82a91dda2334441815d0d9a131444780f110c9069e05682a9007e032a068c0ad04ea0aa433381a70539008e01180030ff202b413a82a91052034441b866703a736fc14e803f034f0b644e040d184ea02b448980d100061fe4154869d034e1f84421850302ad069e33e82e1170d055e06c897300e1036e09980c48047008c4144053848638f2026ca8b0e29008e06d883702ae013441980530045055e01c803f0e7a02161398dbe80a7056c029873d02d2059c4178d230f55014e0b8816d034e20ba011c0db106e01341548053030e060c39e80231b7e020e038829118ca0312011c08506d2008c04180ce810b20cc034882f19fe240c3d5405381b620dc33382a9035a014c39e872b101e033a029c04d055206cc03481ad01b620dc1b48023010a36fc32e854707c207bc02940db80061fe4026883305521a742fb8829064220ac06d873d00722dcc3f080cf0a06055c00b865503a605c40b6882f1a4a1eaa0e9c1ad036608b4034862d06d228a20abc177030e286c5de40c38bee030a06dc0030ff220a4190882b0bee2dcc3f0883b0f56030e448823705d20bac31783310c5a0f1c03d85a7115e390a026c0030ff2188c061890d01b6013439e81e5106e074c07d8157106907961398f1b04be36fa0e9c0030ff232cc3d5825310763c6c3f08cd7106d013606d80030ff2188c061890d0af6013441b80fb02ae11f441a41578f5638e466b87e0809b0aa401c81a90f56094c0d6818703a607940bb850b0aa620a4065882b0be21eac333850b014602c4148829300e201340118351197614b44d181610b4207e40ab87150972114c1d084290f1e13944ec883483a700e415481d310560796190882883a711b40ddcbb71816033a0d4c8db04d6058c63385bf14c62baa06dc0c30c46243406d873d02da069e07d87aa81b7056c09f88cf1caa251a061c2a9018600fc12f81b712d606d40ad873d02ee05c4417850b119e168455740c38552030c06d80b1025a032206dc0c300061fe4154884b00e2061c0d781b51a02056c06d873d105e09cc0b38dbf0f5620dc34f894f128e20d41a8854c8187000c3fc80c3105e0aa43b880fb0f56065439e818302ce06ba0cac03919f903ee0b18aeb04fe395c46740c380061fe415480c30e7a1dc467740db81860aa401c803f0e7a09d405680db02b6065414c88291226043c0388313119a1f8206dc03901861cf441480ad04ea00fc154891301f628e4652865501b6248a07dc03f055203ec08781af030e01c207dc0ad04ea0aa442581991a22043c32b80a08187) (ReplayFast.packedGroup 6 0x1edc22283511e12191c4ee4515880218ac104838d00ee00bc36886df014a38ba1f1c1350447088c27b4025804a14543db419f8b4214e429b8a130c550096012850b07c5009637387bb004a1efc2918383146e0df42c08445033e1a4c4ab84010bd20ef42d0862b0be21ac4359811709c91cfe2968bbf0a161812012c5230dce1eec1c18a3706fa1ecc03d87a3004a311c0cf456385ce01ec2f787a2833f11144ec843f0cae196c37a807b12ae2ca41b685930036158c28d819f14551b9e3738623070628dc1be87b300f61e8c5cd87b70eaa1efc012873e8eab188c34985a1167627a41a88b648dcf01ec3d18a370f661ef437387b704ce1d0413f87550f7e05841c1837d12e211141a88a5506e63664708475582c219c44d28bb90a4e272a373c7bd146e0e0c1be86230dce009c21f84451256195c1b289c916511b9e2918a370f661d041b986e718fe261c1e6874a8e831d042378a370f651d063a087bf08e212441f68a7d0f791d063d8846f0f661e0c238838309521994479806709521cf4306860717ae13f425384a116511cf633287e28e2b1e3c610471380f61e8c0a0814511ae2d8c2a946e389662332331c81b014622f2327c6730cea1ca2300c62d0c0218aa15bc18b0ae60ada300c07d10f515361398aca8a430fb428ac69312560f7a281c9cd1cf60a6a191c3730f6501ee191807a88a72cec59483c3895a1a4a1cdc37307990b462bc835f112a26e4492842f0e162ca203dc07b0f05097e0bb8af303150796360871f0dfa0dd4087c5510aaa084c0be40d18af6195c2178d6312da2c2a03dc0d104e20aa403d87b7021e060c16881e507361efc5768dbf0e8a097c677439b80f61edc1cd87ab131a1ec21cdc2d1021e061c0c1817701a201ec3db809700560aa45c58bd7144e14243d8884313a61d120f2c10f02ee00ac22380d100f61edc04b837f0f760e6c3df85f707861ec42ab844f1c5a07921cdc10f030605dc015844701a201ec3db809706fe0aa41388aed1b7e25d43a280a3038e0792168c10f02ee034403d87b7012e00ac154857d0af61eac0f287bb08de028c4ba8b8d0f7d043e068807b0f6e025c01582a904e229cc3df810f0afa15ec3d587bb08de26ea087c07b0f6e0aa406882d10caa27441cd810f016202b4038874502d228c2087c973021e0a621cdc2a900f61edc06882d10caa27441388a73007e140c4b1874510861ec2168c2a9109e005c01f8cab12c605c43a24097855215bc2b8818b109e005c3fb8caa80f70aa406882710f4e025c3d5804500f6062c2b98a9b1b5206d203dc0970f560114291802b088e0aa43d3828106fe0b443df869f08a60e6c2bf87bb15ea17dc282815b02c206b41168331065618bc03d82e91c6a1af2282c27f1976395c633439b83663b941cd4453808a0aa4665802b088e0dfc0bb818315ea1d143dd857f13690b46015844706fe025c3d5804505520344138866715da0c5c6df872b0e8a00cc3d84097805611bc15480d104e20a0428a864f0ca209ac36185050ade062c1688097002e3444539815b014600fc49387bf18ce114c3dd84c713e11456015828104fe056c0b082d10a16141668b84cf943a304a168c2a901a209c43d3856f03162a6c00b82d9007e37240d640d18f621e9413487830056111c06887bd099e1edc4c687ab06fa270c168827e899f1e9433b8bc70d1103463c187a5119a034401582a90f6e263410e87ab05a33b040ab40d18f4e1e0c26787a516fe0ca43df82d10f56011406885050cbe09cc60e874485a31e0c01584cf0f4e0b444fd84c48a0b0aa43d387a51b7e01cc01f80cf02360cb426bc2dd03bd133e16887d0898b1a5c290869488b312e426083ed082e13e221cc57313f10f8628c859687bf172c719432380061e0a179c2690f06319c00184b30f45055634883bd0b0222ec30387610d62045c1798155001e198c0a888a908b2119c1f68438862b2e6c4ed84ad08410bfe32f8657086210b476a829c80b30bfc02c8344810305bc0408313859e34ea17fc13706890bf6086848e856f0a941858823125e29a2159c3bf0b3d0ac60f6848e810b15fc042403386c23184019429384a6329a132c5dd0b960042121c37d0ac509061ff83ed172a111210bc3ed088a0d444a34201831615bc0158447055236fc3fe865d0532294c45541ef86a238120f2c02b12be008a099c13315b1036e32f86570f5d033639c84ce810b011459340838562192c15b402b80560aa472d802b016a0aa46d18e4c80bf020c015866d016a0aa402f8e4d13e6061c0c580850e8201c4066811700ce2b32042c03f01b5017e02f802a810700ac33680b5055223f432f808308c6032426b81331949020e01582a911fa197c04180b51232142c14c81770aaa0dc45054083810600ac05a891906420aa447e865d1c9a224c42e4083810a00ac05a89190642020c0f24089823630ea042c02b055219b405a89490006017c3ae82751cb5017e05a82a91b4500ae0448667055200ac00782730306021453987e900be376c661405f842e21a402f802b030609cc0f782010f65017e0158273030607bc3d980890552199c688821710d2000c4008c8f0a3a0a4c436402b842e21a404482a900be00ac12142019a4a21b2015c18b040200ac120834906c22162120c0890552090202fc0890552017c120c2751b7e)) (q (ReplayFast.packedGroup 6 0x524087447988e2142c25f84ff09de13cc23c8477070a194c0a48b448b1b1d4435e86028a73346c201852188ea13ca27fc10305ca13cc1c2810e84230854638417d842205f2262c10f1c221b5c38044bb8efa160427d857517d624bc31e43df923627da121c4bb098a13fc29083df03b20b346f087dd04d2265428b87f907da11c424885470a820d4446582430a721004259838709da20341b884b90e69090e3fc880106fa08fc40682430a7315ec404424388e2090a290c4bb0d2513fe25d86930862131425d899512fe26a41ef44c589760d7c6a6865b1bc2151a25dc6910b9617744958b3687bf37841ef44519b8210821efc693132a145c24887f913b200942a085231196057422886dd101210043d486c300b60f0608f81250d95090e2008538831b14740c6856f0eca090a1c5c2690cfa0bc415a437782d20f8217cc5f706ea1c8c3908377131618b403e83fd0dd20be442243778b4e16e45f48c1f0e510c8e42c83770f990bce1e08b36851b06240d641cd880a18c202ec05d05a5072e2fb8b470c961c241458b2f0d59009601287b082ab062452d40e384da0bc433e82b516d2241a03dc48b02221392014c623124215fc31e4025839a1e9c012807b0f46099c3c1827f02b60aac0228bb7019624bc051828c804b1eac36f80e30f7e00943de802902aa1eec62281cd0f4e19dc393848082ab038c3df80290b0200943de807b0f46099c13f815b0bd212444a6868f0f4a16842d787b7070225fc330854709fe09e43b04029804a1ef43d587410052315c07187bf039a1e9c2f484910d16253434786750f4a16bc2da872f0e520c1c36c871b06ae072c57783231c2100a63d586df039a1e9c07187bf0f7601ec3d182670f561d0413f80250f7a00a425384a11652160c43986090f061ecc09a837305e60d44641815485e70e1c1c583f7005a007c76280c682ab1c4c3588a5f09721bdc2cc81650c9a1672014c491039a1e9c07187bf0f7601ec3d182670f561d0413f80250f7a2534345868f0f4a19cc33a83070f0600a417983c10f6612d4332842d09ba312a012c7ab0e82038c3df807b0f46099c13f8783004a124425283ed095a2ca42c1815500ce072c3dd860905e61ecc33288fb11923c7a179c15b039a1e9c0ab83730282299c49082ab0d7622d41fc8afa839701ec3d1826704fe073420087a909da049408f84b9039619943d98157028205ec0ef86ba83971ad435882d90be2235c317817b10f5055625284ad16520fb424887410b02055430384c50d62100455a40e38b1a1ef403d87a304ce07343d380e305e612941f684ad165208fc3d9842d0f06307413f84b3055618e402287a5176e01c406582cb039602bc13b874485e7038c62f87b70b1a1ef403d87a3039a1e9c51b87b3047e27643e885a105960bcc3d240e380f61e8c13387ab04fe038c36f858d0f7a01ec3d18267039a1e9c24883ed047e1ecc259842d0f4a1e0c6fd853305561eec70380ce8737049408f887a81c701ec3d1815b0f5616343de82670a4212cc3d280e307be129436f40e3839a1e9c1658bff0f7601ec3d1823f0f6610b43d587410d32247424884a5095a12ec59487830972209c05980af01c60e6a2c6c07b0f46099c2c687b7134a168413f8a7d02b61244774835f0bd1163603d87a304ce162633889a50b5216ec13f8a7d197a149c78587288a6f10b42bb8a74873720743a242d197ae14020e6c2d10f6e073423e87bc85a31e0c3d882d10eaa148c0e687bd00f61e8c2c487ab0e8214dc24884a70d1629f459486730cea1efc507868f0f761d2c43987b306fa0e6c3bc458986be11141688755039a1ef403d87a3094e2ca428b85891e4a1dc22c4c75505a2129c59481cd0f7a01ec3d185c50ee10b463d882d10f561b7c03d87a3039a1ef42488bf30d1e1a2c2c685890cea1eec38b85b5107916363118491039a1ef43aa85230d1e1a2c2c486750e960f0425a42d1839a1ef43d887550a460d7c16884910b1a1eec2bc89b916520f0463f8a450d1e19cc3a542d1839a1ef403d87a305a21dc650787ba85a30b443d84755839a1ef43aa87b10ee21e2e2d087768ee31d542c684730a4607343de87710f561d0436f84910d161a3c339812700da1d2a3b8c58d0f7601ec3d1857906be37842a447558f62128453f85e98dbe1eaa2c6c1cd0f7a01ec50787a28b1716342c54563914605ec17188a488870b9414541cd8f6201ec3d181cd0ac6110c4ec81cd024e1a4c24887a90f56129425689b71651110e0e6807b0f46110c3d584530f061edc01284a507bd110e0e6807b0f46110c1ef85638f6e114e4998e491bd60b940ef4443839a188c1d883bd094a10bc44a85e8839b01ec3d181cd0ac61efa0e6c7bb00f61e8c221869313b234bc2488453039a1eac3a08a150bde081c1728d1b116107363aa87a5064e07343c144438eaa1e9426287bb0b422cac59d86910dbe10bc3d58bf70a1630fc221476186d21d123aac07b14121e8a393c3070f491b9e28c87268dbf14dc3c1453986a20e1c1b985710eb114de29b807b0f461d0437387bb004a0e0c51b837d0f6639c44b8844511de10fc495835106ca1d1432b8b0b0a7208fc20087bf070e0dcc30388a9033e371229cc07b0f461ef43dd86df026a14e236fc07b09ee108c030808d1ced14e650787a68a6f1b9c3dd80250f7a) (ReplayFast.packedGroup 6 0x240c01240fd875a03ec08282cb0f0e0b3c01280fd0f420bb42ee85cb1bde12ac27c809108461c4c3c940fd8b420bb43ce8269041e03f477688cd0f32056c0ae87931cea1b043c686e104720732082c3ad020a0bb43ce8693176a173c3cc802507ae1e4a082c2e1020a1a4a244c20d09ad0416170878900ae1e84176879d020a12ac6f785e307aa009427b823717b504163c480570f4213f427c809107aa37bc5988657091e041409c445b8af62b3a176c2ed0ec1112e198822d0f2d0bb62eb85c71bde1bd43c941a9821e06a2170c4a305c10a8e7078792817302e418b844b0f0d02e64f5879f01720a8c1948789021e00942ec86670d6a1acc2f8860914420dcc3ca84dd05da37ba225c9eb0f3e0a8c19487890ffa01cc0f14449948e1e1a05cc0b913d61e7a05cc76101720a8a1d6c3ed0f250ca6333830d0e1e26bc1948def09122b4c21f87928653175c176c3c30f250a8e3338a7b0f0e0a8c3cf867711e212ea151c38305460df44f742e1881a37ba151c4fb1bea12ec2e385d71bdd096612c8024824712a438340d18ad61f7a02bc77f02461e7c06880570f261a7446182d905ce1e1413882a305c21e643c7874e85471a5c34a8d771c1d09f62e385d70749048e3388a4501a309f43cf80d1023b19c467982e91781034613e879f01a219c43458497134a1e4c08e832d05d626645e3879d134a0f3c2d080250ce21e643a58aab1d8e1cec41682a30d4e019c176411d84fa1e7c338868b092e26941e785a101a200943c9811d0246266437487ad0f3a1d1c2d485850f321a9c26682a39d8e20b44c3878c81a309f43cf80d10f0a0b9c145cecf065a047433d40d184321e1c138827d0f3e26942d08cf50f3a253c3cc86710d1612443c980d1087d09f63c983ed04fa1e645cd879d05160094710877e8517224424982e9141a1c0c443427d8f2609f43ce89d90b421764553802484fb240c01280fb059a1dfa07dc7d10f2502e62d085d911a2009202bc79308b60a2c3ce805701f60fb45cd87990172046c1d687871c7200943b888d081f71e4c44c842d00ae03ec707843e81f711c43c6805705161e7422d87930b8e26dc3cc80fb0652009471c87868173187c71f40578f3e0a2c3ce845b0f2609f43cc82a30f0a02e45218056817315ec1af836906ca1e3457e806708e219b447988fb09a202e46f7877302d235ea13ec45b134a11242c4827d128d1126295884c80af2bf41bf889900ad0a2e145845b0f3e2a8c17483b785d62662145c45b05162dcc3c3428b8516116c3c983b70f321e9c3c284bf0892112c34b86ad0d2912fe16684be8893116c1db87990a161e4c193877d046e1124012477d8e8216842fb862c876f247c012823708b617dc1db428b88b617dc338867d0f3e1e1c1458799123e009411b83b78efa18b2145c28b0f0a116c338879f0cfa1e1c32385f70f260c9c6088025059a112422583b70d2e1ab62ca8e0e88930fb43a087810b42173c6b683a48517116c32585f705ce072c14586ad08921e523d3c2e7168d1e9662b87ac87c310b421882d706fa1fdc1f0474f8f261d3c3d1c6971a66383a3a7c74f043224fc01242e185c21e823cbc49115a10b8609383311c3e0cb417482e10f0e0b34012823503bd1e3e09385d10af62e6c19884910f0708b472786448eff08643c3477d8f261dc444c8471085a35343c647718b421d864ec87928bab1754012475592821982176c4b911e61e52105c2ed11ae082c041474f83ce1d1611b8a148e830fb434c4651882e194239dc57b19e11cd62be816f18050c162c08ba281bb0c1406e473386ae0e1a398c77f17362fbc4c4472d882e1e5a393c7c90c8a140426986a28e2f1ee42cd857706fa1582389c42f112905ae0b580248dff004c004801106951bde28e834e8dbf05bc01246d98c8636241f7c42107de018c04686d792d6064235ec373100116462178eb512fd144628885908d43254c4e644c38986399a33dc32b046a327c3748c7f12f6375c397465197ae007a326cc8109333b3c45f84991be117a63268598895f35fc39d86e087e712bc0c583f28b5f095c012459d895a293a2c6c2c90049154624e8c148a730edc01241118fca1ad4359811115160b1a22bc2ab08ae2d741878249067d1486191886484370d041a38aad0226086c03844ff8e5e04fc36644c994e2073c10f855c897f3494012447f8d2a11e6167802488af0d041a38311125d112e1388793113210b4746442980061e82205c2c9059e1fca1d4ca6106ad0a16214865308fe31ea0afc50b045e0ea40af81e10a5a142c2378d17099e0dcc2a8840b08ae112c2c5828508a9112e328844b0d860a2c17286ca88af0dcc23784570d860294365440b86a611bc41286c3153a31ea1d4c947075208bc1b9846f119e0e3401785ab06a61b4c36a8385153a10a463d43a9821e08dc1a9840b0e621cb4399822f06e6142c2a888cf126e16ac1c28603099219ec17586aa870b16ac2df8738821f230c50a822f024e11c45f383531b8e142c08784791c3e2fcc08184f3070a2d142a883a9119e16ac39c874f190d0ea60af8e1a821f11c42858303021e0ea223ccbe7142a08bc11a86cb06a61eb42d588cf02be1b0a1d4c3850aa10c0e29084f4829312f460f410f88e214e41d4850b0b1a1bfc23c83030d4a1a8417384ef09e611dc1c28653168a))) (q (q (ReplayFast.packedGroup 6 0x10b45cb8d4d1bf625dc4cb400587ae1e7422b82cf004a2184002808b0fe22334776815b02ba21fc36686c11cea1c74369883315f211c4708837310da10b451b8a6d1751003e3ce87f101162184523888b001e223433e82f1079614dc436400f8fe223340ad8861000a0f5c22b82cf004a3bb443f83050ae2185c4f683c908763b9a002c79d000a026400a83d701160e143eb8659001e24bc0598115022621b411f86b5111900561c28ebe801f003c002809907ae0aac1c281ad02a609ea007c0050132028c1eb82ab0116108c1c287d70cbe197443087f1018200e400a8d07029e291c44586f5170615040d586f8800b0f5c155808b08460e143eb865f0cb22184002800f000e054c0a78199007e099423484651a0e019c1fa446990da08fc25f888c84cb0f5c155892f025603220ccc2ab035a24bc09580c4800b0e1413d83d710c222f404584230cbe19643f88005148e222c234819910da28dc1b8846508c62ea4683883f00ce185a0ccc7f10116108c41983850fae291c44583d70556196432e8861088e08fc1be888d0f961ad435985f1097e06ac0cc82650ab6288c43f44bf8cb21f2c35a865f164601ac233843e84cb197449781a503561384132854088d32dbc1eb442387ae11a421180990f3a0aac409446987ae11a425dc2ab0f3911a632e8861029e165c43f83850fae054c1eb879d008a25e4473802488470e1413d408b87ae022c1d64385870a0f5a1f9c03917a1022e1eb88610f3a04d41558ac917a20fcc445843d0c721fc404582d5049e0d143e5888d129a03ac1c543f3826a0fb411143d783ce20221d6c7d7070b000c3ce41c9803e13f41e984228303147c0c081c902b10dc6155806b02562d420dfc1bf0049017602e8bd486df06b40d7804500d10856109821511ad0ca60818ed283cb0ca423887c70f9a1e140f287d9184a1f4c1aeccb3093a2e4c42641e586521f3423687cf085a11c43e38a371b1e305c3e981e51202251a0f2c50b02c20792194c78508da1f3c3e684710f8e0c562bb88b706f601142b98439136a229a17fc66d00690bee01587c285f303ec3cf41dd83ba16e406a82b885db105c2bc8644856f0b2c3e8882884bf1bcc054425786ba0dba107c4a7173d07c6333803483db15bc01a41758a1617dc62488a302920dd417c87230e421c444f8862b0c5a101c11e416f82de009407e879282df00d43c2826d11b504ee2f182cf04ae235459f41059b221aa40bb8be281fb0b3c6a98c188173015c3c44035806a1e4a043cb7d004900d601a878901f60a94043810507e603f43ce825d0af62e6c1948047062a02e47078d2108762aec4c240fd81f600d43c48087020a1e3423882fb0f0e0a9409d87a10cfa17dc07e8b4718a610b416c85a10a9a2b7c3b9836902e2151c284865d172104ee07d8401128a1c3c70685f1097200943158c3b1a3213b402d85110b72047c24a87ac820b1e2417d8787054a03ec082835f0afa02e43ce8c171c1e259c3ca80d70f4225141868565154a0d14031806b0275035e260867d16e102e65cd89b91c1d021e01a878905f61e1c15280fb0f32021c3d0867d01ae1e340b788230e5607b405c8187016e1dcc1b081750f3a09741a282ff088102e641182a50e560a6c32f8275017107b6152818b10a627343ca865d0982215c2f886a682df035c3c680350f120a9412d804302de062c2b981b482df00d43c4808701ae1e340b7879d05f61e1c3d0867d01f61e6415281758bee2d1c35382d90982140c3ca865f15ad05be0f88a6a81af00d43c482fb0f0e021c3d0867d01f61e64152847102de1e7412e81ed00e6035c0c58b430aea383c49d8d01035e1d8c59f817481af03ec5b6867d0f12083c16c80d70d561aa42ff85fd169e1b2c3d686d506a6316a107c0fb16da292c1a2802502361d9c13488d1070a083c37041ed84ba0e0c1528823068a287c17f813b00ce2e2c083810b08d21e520b7c0870f4203ec01a878905f61e1c3cc847116da2de40b7802503da16c42d182b700e6097c0bb8af503150ade2008a8f0f59097e12782cf054a208c14c833d020e04ea0f6c401054a314c3008631031617c443d807300ee208c1c6850306e224d20b7c0fb080216cc629862b0c6217d411c8a11151e23843748c2d0e5d021e3cc80350f120a9407d894513ca17c41678025010e1e34194879d0b66366a043c0350f120a944f28799059e00940b189450be20c34043879d0b66097c467862d053615cc116893a817330743b94087854a0c3412e89af15e2383c17f843e806b015c3d082b70f0e0c5c13880870f3a02e43cc8903004a0b341608ac715b61e4c70780650f0237bc21789a7103207b446c80348173021c3ce82b70f0e03ec0938793066208b411b802502de38845808e0e810f015c3d082b70f0e0c5c3598609010e1e641518b9a810f015c3d083170d6617c435a8a7b0172142c3c6855302ee330408a884b16d615fc043815b157d0ade15b879285c3215411986ca856f015c3d080fb024e0cc419682d9040e0b7c4668c55004a0adc3ce85d90d6634bc1e186091bdd0ade01280fb024e015c3d0823b03be1ba43cc86bb137a144c0a085530be2189c2f986b9097213c424a849b0e5d073626884fc820b0adc35040fd8f2a1e341be8b8d138503ee1d68693020a0bb43ce80fb039a03f43cc41cd859e) (ReplayFast.packedGroup 6 0x16a458f863c827b220c03680a710ca099c13f815b000a15ec64082810556097467781b7035e00fc1ef84690baa12ec2b386ac814f029c40682ab093a03c6347894d0b6e00543fa40a780da32040728deb17e6315c63e8b0c80db2194053888f042e1d3c40687db0f4200ac23680f1106e29140938a1511861274339806d040e0942078c7db0f42029c447898d0ee1029e3d080a70fb603c43b3888281e3029c3ed8003101a085c15488c310ca0b6407887f504e22a6c0d48153009503c64618a15040e011410681df15922edc039813c814f1f6c21480f1101a069c0538004834f085c3ed87a105522854461822d01ff0b6450f40a7814e220c41b8217101a1f6c4fd81a681e3029c4418837042e1d3c406810f10ca03fc0788004834f00ac3d040ff8096054c07281e30fe903c64418837021e11c40b685ff0d261fd44328b8503c5029e3a7880d014e0f8443287db0e8e1e8415480f1052e1d340b883690db627a46508ad51a8d029e41b83e10fb6195433688710e9e20343d080f10fb61e84154821710ca069c50a88c3014603fc16c80a712721bbc3a688f902ce185a1f0c7db0542219210bc2170f410a864e1857103160e042b7889713a60f8210bc2a1042e1f6c001805f10ca0fb44c683ff106e39c4237874d13c610fa10ec2a9000615bc1c0818b0ae2087442f8763109e1fdc592421791060a843ed82170f421dfc3fa88cd02b62194154800307da0ffc3b0843f12e2061c02986570b923b5a3bfc21710ca0a840a983ed0c4e01941318a4c842f3bb43fa87a102c621943ed82a10552085c3b0856f1a550a863d0888f05421dc64f5888285431f6c3b8883705421fd404b805f05521d844b9877d8146069a3b8c2a10fea1f6c02f84470552223c02287611a5615bc4f5837f10ca332444142a18fb6223c4f5888305421d9e4c688648543223c3ed8003101a27ac441867700be111c41b837d08de270c34584910d1221942d0843f01e2278c150476380be111c022886b16bd1d865eb80cf019200fc455474f88521f6a3a3c6971a66328210ac3fb0c5d081610a862d040a081c46b45fb8bf621ec31841c1826e2c620cfc3511692067a006c58d038209dc5e1800d03cd11562d088b281bf269433886a914ca11d455540d9880211c41c7404f84f20afc16081bf01be0364038838501e6013c0d540f7846e03da066c0cd08a91cee2ea879a8c2710b43094591849e164239ac573008a10e445b88a68e5f1bdc28d4715801e216a080c66716f5033608080cc8e2715f41f58a2f0962250455441eb828a07ac35d45e182d206140d8442b993e246c21543df87be327c48d80c1108101662088ecc808f09742bd82a5008e0162221c5d51ac10ec60528442832f04d465b86a31862065c61140a187621784050471180561f3a36bc6d703691c3e2bd8d7a8e0717745ce46f984da2f145d046f384c62652356c05103f100967068024827704ec01240fd81fa0092355c73b0049164639a8024899316440124195832a00920ecc1d90991020604080248817102c012405380a60092149c29300490c4e18980248d432354012465983b2285a327c7910049176e2ed80248c4f1e0401246179bf20092025c04b004917fe71c80248bcf179c01243d983b20f62079c0f3004917f641680248bdb221401245438a8600922f5c831004917966a9802487e30fc40124247848e00922f1c95100490f161e280248bc3076476e45df83b232622ecce470049173e76f80248b9b22b401245c99a0a00922d4ccf90049165e5c780248b0b2d84012456593420092275c4eb0049153676380248a3f076474a45039c42009227bc91f00490196032802489af26f401244cd9a4e009225fcb01004912ee562802488d31fbc01244239ace00921facadb00490fce574802487c7292c01243cb83b22fb21d6c9a900490e16423802486bb2c14012433b967e0092182c83b00490b560ec8a70859f2b1c01241fd83fa0092166c96500490b260ec892c80ab076402a41c5838a0092132c1d90bd507a60f4802484c7173c01242558b9a0092129c1d90bd907060e08024849f093c01241ff83b2098a0e7c1d9039d07e60fc802483f707ec012404f809e00920fbc5e1004907ce2f1802483ab07640ea41e783ee00920d5c1ff004906660ec82d482e71724012416d8bb200920b3c5df0049054e1668024829f05b4012411182ce0092045c1730049003e1298024801b095401240058f3a001415781e70116222c088800d1012000c3eb8267001e09fc0ad8a030116222c0f3880900061f5c63f826704fe21fc473816117721c52088c88d03ce202400187d704ce19c400786890b12168419d887e801f003c445879d0117079c404805d0009003e0078b2d0f3a079c40482ab000a00560f98024801f1e740f3880905560014007888d060e00542de835d124230c200ac79d0b42079c404800f111a21fc4308c25002a20cc002830700061f5c13382ab04fe31fc0ad868b0ce6022c23880c1004a24843a582c918ea01b2060c5c11236193a045c005060e1e7415583f317a230c42f2803f125e06ac69f8110802b124424e83e2801f1e740f3880900061f5c133867110c231fc53e8491093e10fc33488e8800b0f5c1d683d70976022c3f88005148e222a002c861001e1e743f8808b000a223417883cb10da)) (q (ReplayFast.packedGroup 6 0x13642e8793012e012c19380df009e01341eb811d0f9a28243f3847d0bfe218a08ec00f0a160aa4015811d0eda00e40a781ad052605dc5138828809b21743c980df009e114c3e68623012e012c23e88631c92078c3f381530099047633382a9022209cc0c18f1b1a2203ca027c327009e0f5c08e809700960aa43338275015a074a027c09700960c9c02787cd11360f82027cde1009d069e0208862809f28243f3847d10c617bc0b6815305b2013a06fc79310ba025c02580df0f9a0c9c0d383d7012e012c100c5ef05b212020d3c0970096037c08ec4530f9903be00785750329037e2c082a9031608044278061007e0fcc2ec876c812f1a7c2a5832700ae069c1eb8523012e19c4344811d0b421a2c07782970406037c13882d905d622c435580730f5d0a5e04b86710d121a2c1e7811d0b5a08d40158ab714ca31fc14b40ef812e0cc433880ee834f025c3388689185604743e681a7076e0caa0d3c0970b6a1694338823b0c4a1a9c55b802a812f0c9c43185790fce069c02083d7090e015c34f80970a9730ac3e640978056030c04b452184de0a22243c5790fce218c2e184f710b9069e34f8a15045a218c2bc87e70d3a0c9c27b83d9008217442bd8b9b0c8a18f402b83d309620ef4243865b02d205c416a8941058e152c4c18097034e148232dc6dd10f21974548854b058d170e291869e856707141594579864e0abc1f044778e96170c33a87490d161b0c23b8bae885329fc1af84170af239844dc86ff0e16196c21444a98952012a3a6c6770fd90b4e54189fc84370c9c48880030556115c3a3869d11020b4c10d843c8e8f000c3e9845705560c9c64289110e7a21fc4d285b7087a2ecc1ae473d84ba116a39ac2ab1591115e22b804a8e4f291c3f646ad9336032a336c039007e097433680030fa608fc434842d1a0d19b602587cb0b3a0d141b68b5d1906338231fc0d90802020c1ab860f8b7218c22e4cb390d291146228863a8b57208c19a841d0c8916262528b9a89a71f54307859b16aa2c2c2508727083a01c426984fc8a1b2ce46b8888a893321bc11f87d8843f093410f863f0722158222ec9d90bba172c20d41058cae196c33e8104801b11743e3850d09321f84133827f0b12056c417800d1051143665988cb14fa2694414882f02b612442d085b712e224342a0400d8ce229f44d28c95092216842188e71001a205224cc2670dc51176001878c8853129c4eb43e98c0e1cf2176c5131c950756250892a8383183c31e41bb83aa08aa0d2c0030f99065e46681c28083010425186970082128c5cd819706760694165885d02c60fa20d2c6f50081065e02084a317361bd40cb41a393aa2c240d0c57706f901060e0804b008206845cd85d107da2a24214870f05da068c0d2824b037603ea0cbc1c1032e012a0d0c1c10096010422e83a50bae068222ec1c10096171c0d0c9d9032f1a7c3ff404181f604d40d08a9708f2171c4ec83b3032e126420b8ba7003e1a8c320860b00e2010422e805489332c6c24c87cc832f06840e0850d054e065a286c5c713b21f3454b84790b8e276420684998852239c42e445b826a2a82214c5c70766145c22d440d84ba216a1b1c50d0b5614ba1a6c22d193506860d0840d0bf204d407d434b87da2eaa0e0c1c1081a293a0e0c34d069627640e08816869b0d2c251869286970d8c0b6816306950686009800900220d340d0881686970d2c2d088cf06c7175c2e881c11bd212ac433885c8697175c0e087070956004c0048011069e0d2c52a42bb8c6a1a4a0e0c60906c61adc15d81c10f950aee2e3860906c61ac435b86950caa167c15d89d907c3080c3ff436389aa18242e38363109619021b1c5c709b21a4a124c2ab04920cf2162c7cd0c9a218a161c1f7102d0a2e14582e5066231fc4cf88fe852f245c2e089a484af0e541ce8257198909463518c3084632eec02541a7808a15fc3e2857706f6034c4e387fa827b14242858ae0825b0ca43bd8c3a82272c8416282c302262f8207ac5b1116903c61278479068d029e07a881a8097012c3d0406d89460732025c0a7111e04b4002804b034e04f4022886500da203415580f10922088a036ca0f00d904f60968005034e029c447806d019e0aac09e421786c621f20edc35f160610c422041a7814e223c025806d026a04f6507880c825b012c053888f034e01b44f588831bc204b4425813c834f029c447804b00da099c13f815b13d6220c432870f14de17e4526413d8af60164432870f14de2932053c04b027a0014053888300da239c502413d90ca029c025888300da099c09e8453101904f63e888db08f1029e05385cb0bba351c37a8864814f029c34940d38aee1cd2053ca990097029c447804b1106034c0028b9b00da099c13f886502b61c3c65040d38096220c036826710ca04f413f815b02ba39d436186c1106e10040d387f5010618c42dc85a70e521a040ee4083846208e40ed881f0dc2034c04141a7827a029c447805d0e8a203209ec86500da012c44180a7111e0a0409e880d09ee069a09ec4d702ce1b7c155824f08f2021c0d581e7123a159c0408a4880972194053888f00da099c46d813d101a012c0a981a79b5e1fd209ec0a7111e11e402540a793d601b41338883190209fc0ad80a7000a15ec4328bd3027a203424c870f0af611a400785d50976) (q (ReplayFast.packedGroup 6 0x98401a447f8eda112e09d8041181e1a5c25686950b8e07b45ab823f1b1e098470741ed8c26112c43a413b83da11fc2ff833b08f2179409d84a5181a09a46f782610dc6363a23fc1ed08fe14da2afc0410e62174401389ed0b36114229bc04103da2d0c398879900ba000c3f687d30cfa08fc178853710d111fe0b1847f0596065a23fcb43183201740018afe83db26240f6898908fe1e4c42e800311ce1f322a5c3791c2107b60b681ed10b914362ba8a0083db239c3e6800303d9140e2b58da089f72024020880a89ef0a5c29a44e984e612a447a44e78972028c42444e3919a1f72270c5a10b6e1b7c2a044d585220f52264c431075a132215fc29109aa2a2c15f42c180f60b0226ec07b07b11356148804a896f17cc31544af8d9e07f2255c6970de61a52232c46508970454225448d82b6058c2c280f303122eb2243c1110833053c3ae409588320252242c84b1d25120616283d488fb17c451182968217105c30f857f09f2042c04f884b14820d62192c69d0649112e34e84e683371a740cd44398d3a18721f4c69d09d1012e35c804a87c31ac402543d98d6a012a1eac6b300950ede35b804a87271354025436b8c0e012a1adc4e100950c7e30a804a86330c64025431b8636012a188c31100950c3e187804a863b0c740254317863e012a186c4dd00950c1e271804a85ef183402542eb860e012a16dc30d00950b16308804a85871824025429789f6012a14ac6af00950a4618b804a8517160402542738cca012a123c667009507762d381dc843b112c02040f981f212ba101c2670fd5080623789c483ff0bdc50341f187661a820edc46f1719074632b8a58808f000c023415f846a057a040c24f01010076136801c806f0aa43b04033806e00ca0e3c46d185d04ee1d9813a830709dc2f3416b801e16a20b2c5230a1905162ea86aa824715bc5e4411d8aee22da080c5c7052903b600c87fe81bf172c58840bf817e2f845ac40cb9aba076a036c27f0d1e056c03640c795ca012a04fc4ab0095026e0fb82551bdd025e37a809700ae012a04bc0970f0e07c45048784812f054c0458def04c614e2045c4ad0c4d017e1d9870a8073144c2a9401d85b60a2200dc1e7003a014200cc0390f9a006450487e68033006c01c87cd142a2fcc4658019009b33dc47c401980721f3400d88cb02b6230c16c8a150032049c0268523064e1aec28981790aa617c402f88630bfe059c281815307ae124438987a91051017e16c801b024e00e43e6804d012e012c193849d141e20e434783d700fa168427886ab15c900e63c9808b0fce006c02682a900be09d4139876d02e200e40658bb70522315407981ac80bf013400c801b012e012c3338dbf118a00ac223837f05520a6c395829d02ee028c056805e8117025c02586670032013413883170f26226c3d78339055200ac1bf8bf912ea1cac0bb80a300bf1db44af81c71051006e02680970096080c00d87cd0cce0c5c02f857b1586040435a884b0956016440b405f864e0f5c04588630032315c07b80970096006c3e68667009a376463f87291bba1bec2918165028205143c9855500be1d8c0e8401b8116218c1938019009a025c02582810136006c50783d680371b7c2bd85d5001e13ac38a824700b20dac003801b032206c204dc08b10c6232c2f7828b011f05741718a0c8117025c0258203009a0c9c020808b09ee0f5c3e683d91bd60cc45f888ca81170c5c333870301da2bbc35a809f1639013e5f9890480330c9c1f08327011e0f5c026804f0ada0e0404b804b0b0200642ea873b01161f540b588d31729006619380970096013400c808f07ae22240278381096e160404d88170e0e12ac1d082710589022e063808b02d61db42e7876b0bc6205a063c56d0ed21594161408f809a013c2b68381012e012c2c0889301be031c40b808f13aa1db421b87550405031e026804f0ada026c36f85648137013c026809700961964027804d0702224c2b680970096160430389d50eda12343e6866b10c60b14074879317ae1f9c022827912c2026c06340df809a013c2b6876b06b60f5452b8792811f025c0258581009a037c403804f0702224c2b6866b0c460c9c10189410cc20e8421b84850fee1db42a285eb07260e442f081ff011e1d1428040df812e012c303804f009a0e044498581064e157c0c2876d023a205c21b80de823b15b41c0876b06b60f54656854480330134027856d0702025c0258581064e0dec3ac889308721db400c80df8cc209e41f0406d8b4219e2027c327012e012c02680df02460f5c1c085810ae201b41be851b0be204741ec804f0c5a1c0c4ce411d864e025c025804d01be048c1eb811d0f9a135c0c1406d812e012c0268571070219ac06f879317ae04743e6832702460f5c0368183941e218a036c70300da0fa440b41238ef2048c1be411d809a037c10e879281bf20a423880970096160402683270ae2037c1eb84010cde08dc36f85ed033e280a06fc04d0702025c02589ab08d226cc0bb87cd142a08d44c488631072235a026c85d009a047419380df07ae025c025818304021f320e9c2d90bdd060e0c1802b0f25060e19380df07ae025c0258447030626cc0c589ef0cba0df45cc82a90f25060e42e804d023b06a419380df07ae013442e80411966218a06fc04d12062172027c0f710c5) (ReplayFast.packedGroup 6 0x1bd413e41a7864e240c05d815982a60562061c327003201041f683d70186240c0d381ed0175069e00c83ff07da0eec1b3844517ca090477386cf03fa02ea061c01907da30ac10c87d30fda09c40618153034e022c773405780320c9c02b804107da0f5c0dd83ff150a0eec13b81ed120630ac3e980c391220b6419380b90056030c54d41ed82a61bd42e641bb837602ee10c81c280af015c00c80bb044a088208ec42d183a07b443a811d0aee250437b83a0844b0c9c09382250662387c46182e9062a077c0d4823b0bfe0f5a112c1c7044a30ac3e742258056071e09383311c3e230c0e382e903bd088605d822110d208fc11282710fa5089670f823f0fa613042368127118628541da82d905d2071c4d68e8915350886223802b057502ee05d81bb84321fb205dc0bb005613045ba81c2817702ec46141a784c61d020acc08b0a72303c13183a482a3230c1958041046e0012099cb7703d9007e09a812304ba000c1558345003e002c2bd841d121e087c29d822908260c9200fc135055609741a281330826007a099c3710082220400187d9026a0aac12e83450e7a048c206813309b21074038821f0a7608a411282210fe618f4732826d0cfa15d428580670ca611844768427015e117c3ba865502b20664088413384a21a8c0918641045204cc038401f826a1a8c1a28041003e069c0a887d8803f048c00f864109060fa414a41a78d46048c09a8345083a01c4114863d00820884208857b1cca069c0288de103f1069e4738880834301043cf41658c7a048e12981bb017206846cf80410b42069c211862302ca22042bf841707ba2e7c022839f06a2231c020812311ce1f620ddcd9f00820f740d38b9f0b2606ec0d04309870614120d0c04107ba069c6cf8b9f0b26188c0b288810846094c2d081a104ba1e7c155873d05fb30c40cc81330a750686020880b034205dc17e87d911a2048a17ec2e70a420cac196832f045e1dec37041a191a215d429a81a10f710aee61587d2834f094c2d089a50942069a12bc19900aa14ec20e850684a7094c16280cd04ae120c32884a10f25095e12986370c66033420b89f484a7094c06684170c86105c2428393076e203c00f42538afe0332109c247063a0f52066c0cd0082188c6cf825702c90336066885d019a20a402080cd10c61684248821306a6094c297816302c2176c239868d0ce622d2129c5a109221a1a109c5a109221a1c296418f895209cc1f040cd89420f742d08491042605cc2118de90dfe0024009801114ee0a3c3ad868d0c8e192433986750a5a033414b818e842701042d0849104261a3c44040cd88de0dcc1a980cd0b31084e02083dd04a6164c2c185a10c46367c41a818f00ce142c147886f1a2e304c46781410426328a147c4a904e623ca130c24709a9095e2508862849b08a40cd86d7048b00fc10fc311061e01c20ddc57f082e242a0c7c57505160f841ea84d9022e2ac206ec231051603720b7c575031606ba0a8c13505b6208c185841d003e120c58d83e88277208c1848335083a066c321410d848e0b6c1ec40dd8dfe146a010c02100d60a5c14583e101ba120c34b40dd80d60a5c14583d506221a8c187807101ba043400486ff00221bdc2ba851a821b0104035828b052e0f5418882eb05b61a8c187807101ba00845a98c0f0d2a171c47540218aea008206ec5d7082a1902010c06b05160a5c1ea8337066611e418886a3061e01c4281855f05b60bac31e8d890c86171c04688eb059206dc01080cf13d21e4a035c13b0ad60374165847902a205bc519806b021a15ac2b78765031e002437f80110e5d063e1df81d90201043634980410b8e35d447580090022004c11f85770eb501ae0b780dd08f20b2c09d856b077a01ac35185030c8601c4086818f048a06242b040d192e203420c7c041031215a4191410d831e1d9418481ba80d70544020806b022a04340e08a350cae10cc19180b1043d01ae0308041049a10bc219806b10460c8a126c15102762d04126843f00d509161c889e880d705bc09d856b008201ac122424d89be2122122c3230ade146c32e824480d701ac0b7813b0ad601041bd83230ade093432e855d051e087c5ae80c8849b01041918d6f043d09166b787928383045417e416f82a20aec0b781c10bae166c0a88ef482df04ec0208a6b02de0dec191416f827607042eb8151173615ac0b7421f806a0c8a0e0c69302a30374165813b0ad601043488257095a12940f681c102a20f9c31d895d16ae17c433e84590d4d070612681c082a30fdc020813b04ae12940f684ad01ba124423c82cb02a2073c0808b5708b211b42764151843e04ec12b84a5095a15ac28e80130b3604040a88c830ab9087e12b84a501ba1a4423c82cb027615ac1ac843b0b3604041f3821f048a073c0a8856084af04ec12b80410ad615dc1bd8a95152612c212bc25714d604ea06ec0410276112c06e839d04c204ec06e837b07290e761bd856f0645037606e856f0aee0e562258257864601020b7c395198a0e72084c51d1579037612b840f089604ec0c480dd1cbe01c206ec25d0d2a05b41de83cb17fe037423f8109068e0aac3cc816f0f0d11fe472879284af1a54225813b17fe15ac2b0863504ad103e23f840f152e00442eb869488ff2a5c6c98012881f11fc54b80090276103c2eb850c84c3))))) (q (q (q (ReplayFast.packedGroup 6 0x74c12e814283a7013c169888082e7023c402824f028720143cc82ab12220d14085c639043d023e085804d011d042e3cc885d009e22040a181730e2a01146cf810b179d05ce0a1882f03a605cc139828b10d20dcc46582ed0d7505ce1ec83d5097212a42f8829710d217a46094143809e2204507887e816b02d427440bb809e220414b80ba8147091c138829102e60a6c05181770edd046e12e8575045102b614882ce80f719c415a404f84162014056801902861a1400b8799023607ac02787d3048e30d4138829104c20f6415483390e5601ec16a82c683d7303c2e4404f8286082c40280ad03d608bc027404d8bde232c172804c83d7082c402808f0285046e0a1820b100a1d14056c6850416201400b81eb0fa6091c05687ed04d2050c020887f046e1e64198811b1122233416c82dd05be05741ea82a90be22b24317862d105e0fec20285a703ba1a043d640ad8d0a082c402801700821e640f587d3048e09c4148826105521ebc54d83d902e60184545809f015a2fd20f5c20b100a050c020887f046e023e19885ef011e232a0a1c20b100a094400c81270d0a005c11187ed028621fc5958d2f0d2612b46f482c3001e18f4320857f08420cb4198807305ba0b7c458414384461fb4105880504a2049c34280170f3228243e98247005611b44668331047608cc4618b7f113a227c35d82d903d61eb40a183d90cfe334461b422390ba054c29c8d930445094610588050032276413181f303aa37a210dc5950b261f7a105c21b04161e64001805d0fa61fb411f886910ba097c128422384c6303c6f4420b8f32086c10585a10006017475787ed08ae11e4348885d0446188c3da422380061f4c155887f04fe057436086c30106294443f8a81105d086e105804104361a443cc82ab026a2b24111885c8437086c3cc426d85d60f52128c20b08f2098c1284259894604d40e6425183e609646f4420b8f3221746dd87ed04d2094434984910bca27642c183b300060aac3e9820b10fe008412e826d10d210b4137827f02b60dc43368639035a01c421083a684df15fc60e8045059109b61d9846d047e09fc161815b02ba190465383f7105e10841b980730d82200c1c6420b80061f4c134825f10d211b437c88cd03ae057436086c30dc2207c105821701ce227a12fc0030fa60aac1348447085a23340ad815d0d8237ec1b886ed125e1494054425190ba09441e18de884b3303c42e42518d26129442e42418d463bfa118c2950a0108a614b8643083a043a112ca830d11088609b8c0682e7091c148829c81d30c7414d40d18a3e0a6a03cc62317e60344195832d00f203a2068cc2b00320b640b98129066201f406882250452012c2f888cb093a1a2c27a86bb0c8e11c423681790ab208841ba42298cae09cc434846d18d213d2112c07d09721542068c07d052e0a2c02584b90d7e13c4238846d092220bc068886882e720e450a40e991ae2a1c19540bb81761f4c14180e905161fb41e283d504620c6c18c822481771e640b9821917821fb416c80ba82e715bc0b983e10462084c1c982259bd2096403841fb8f320a5c0dc81fb0fa6084c01b41fb85160a5c0dc818f03f621a20dccc8107bd05ce1df859b0b06188c1e281730fda167c4a68269116619dc0dc83cf057211ec3a541fb84ce3b3c1d8867b05b20f5200dc01b03f5088638f872304de097a108c43b06d22aec6da410f8516087c0e340758f3e142c108838300ce11c40878523002e0b641108d1706e605dc51085f1044a1f6417288cb197a1b2c50a840300e9089612382a905323b140254221802e21bc139802b0fb20b9400c88f30972049c10ec471066230ec35f88b0842f22d406a86810569083e250820e84033a743f941fd86aa2efa0f6c381051619e4132836b0a36063c1be41c7852e0f520ddc2db0689015e41a840108e206ec02b880b01ca049c50a88c309e608cc08181ec837720d43ec81bb10160394093856317e607b20ddc7d9106a1e7c0dd87f3119a07f4776815d0d9a297c36186c10e3a1b440e3863f024a00ba0fec2670402047c09280e70416077c36586bb0dde144c0bc81fc8403099c20084710606227c1008161197a22d44f884b6840311c42008303113e19a40e386bb0e3205e437581fd944e02a20f6c1df0dd21c740e341bb906a0aac0dd8d25002906ee3ec8267080206ec02d827f02ba1b34361871d0782071e431840108e21ea444f84910e6628dc1b9886e83770aac00a41a79102069c41a40d3842e034a0d3c79f0196218a0aac15516b9057e465815d116a1b0c24a81d70d95030e3cf8881002e202c00182ab0fb2099c46d827f096600543f9405780061e7a00bc01900ae22043cf82190fe630ac3ec802b0552111c00b80c30a160dfc08082010d4a304a080c2a9106a1414022815b02c6332c02983050eea2edc0198070802f1e7c61587d9055200ac10c87f3065a0cac08d8079002e142c2948101159220d2080c15f188e080426588b0802f15bc195822d064e0aa40c58017007e277c49983d681870b6417387d9017709c454d405780ae030c05d882f04321fb419380b911860b6417387d3055209c40158b8b139902ee0618019064e069c1eb80bb064e00640ac8127038e06ec34a8693095a12941d281ed105606a4216857702020af44b041ed88e2043c2cd821c8377) (ReplayFast.packedGroup 6 0x26541c440a583160a2c32e851d069e03a468883f300e10006134846d1196058465e80010ea21c04079820501aa05fc51e8289014a207c30081250e7e227c53140f38b4616c429389f1104a1a0432940d588020814318862b02fe14543028a3d089a162a05ac153016a022c37a8b36818f1e2403a80ed009e007440082fb04e610b413381010a16228c649817901e61f744668a37088232f44ca83510e0a160c29681bd0b6227c406a80c681e7013c076842d00ea03cc0a78c1d087e1104257899481e7054c2168a3708821bd44ca83510306251c3ae815b104203cc25f41018f12200421683150ff211c408087dd119a05843668a5f08821c8c36883510a95040605a8995146d014e0748053029e339a077c2a90316213c2438a2c818f1a042e940b584c602d203ac18f003a013c0e0879f01da040400280c70fb20aa401580ef00ea20d4282815b052501d6285807518260cb419582090252048445840ef8056111c1548247052e06340c580ef109e1dd2063c005001e1e7c063850b000a1e7c13388cb0bde056c0b082e300ea1b0c36388350ea21bc4022857f036205dc51e80a90aaa154c226858b0c05031e14b828b024e099c0638835062a21bc23683310762230c16c82e303be3b2c02540c7824e28542f7820705b20b94063821c82031e7c22987d90056111c0dd80e503c60dfc0f981010fe506ee07282a90316051c3f981bb119907ce2008c2708d6049c49981f301ca310427941f384d203940dd827e83d700ac0f241c7820622c20ddcb7f197a0b820c7c04f13d6202a0bdc695181e28fa09bc28b038d00d6123803481ff1a4c4ca82c307aa0f8418b8466816b0dac159401d809e02d400e80ff0596070c776847881ff05ec05a801d026e0d0407f83b709b61a5a09bc01d043e04dc0bd8347016a03ec00e81370a1e05ee05a801d055603ea0b7c92f07260f6209ec8a30f5902d6027801d038204f40b7817b0f3e04d41a2825d125e00141c98d25016905ee0b7813d003a07041278345026a1e7a0b7c01d0382087c0a1c63905f104f60e0801d05561e7a09cc06715fa04be147879281ff0d0419f812f0e49036e659804e81a30a2c1b583d48177129c2fc40b585160f6200ec04f01da007405a804103a502d607d89d903e6098c07f81ea803b0074058c1c10f3d0076076804f003a02c4481800519661f64015814304c23bb40e140b181b60074076804f03821f64154802b016a02ec002800f0162050c41a837d027a04e40ad816102de133c51340bb8552091c4998e4909121fcc6958036803b013c47380ed01b6013c0688453000a02c400e828f031e019c14b401d906a114c0028267050221bc1be847d11960584366875701761fcc100801d02ee13dc285817b1826180c0dd8b348177082c18c831b00e2107405d420b87aa0edc32b8393087e136405d40d181a2013a0f5c41b013e07ac51a41fb852e15d432140b1801e105c058885a81b7036c3c440e9848e03a206dc0ed03f6091c154803700c60c743d780db1bf62f9406784db07b107ee02787c311ce070440580ed13b203fc621809f146a1e240f5c3ed07fe2282074c18701d1074e4818004838327ac02740d181a2232c65e8c7f17721ca20ddc58f0c05050e02082c3058a11f45eb8835041e187a09cc261032d03fe0a987d081a3127c2dd868e8177193c058c2530846027c27c40a1848e098414880d1058d024625484e9085a22e403d8def0942070427e8091027101ee161818e80f30c7c109404f809e220403d8c8500f201ec02788810f322174155874701620b4c0cc825d05d627844728071058a02ec1db865704e609bc05084e48163013c440807b0f321d1c2c6872680f3013c440807b093a2014093879900f200ac3bb846d0d1613d419888c30c9201f4314842b040e130c4584079900a01ec02788810fa61934402807b009e22043e980b100f221fa05dc319090102c60278a0f1101023e093849d08e21ea4640868b09ea192c33983f904fe0f7c23b868e810b0f1c204407b817601ec42e879905520114635808f010a2f3c1bf83610ade062c4938c0101620a7a047c0ff011e013c4408671044903fe05d81eb00f502ee03d8143105e01ec047804f11021e6401582a914fa127c24b89a5017603fc64f817392361ca207fc623001e2aac3a58bdf0b0e03fa05dc07b011e20bc3cc802b08de08643f68271055221fc0b98b8d0add01ee3cc804f11021f4c04780bb00f6074c12e82ab05fa1d1a03dc7990fa6013c440808f0176099c3a3858d0fda0bc44a680eb00f50436732836d088902ee6158804811f023c05d8805017b0a9405e81bb125e0e4c08640bd85b60a940018247025e2d540c3893d053609d408684a9017902ee05d808f0f3200ac1548045088e217466581fb041621fc0428bcf06fe0d8414b87650ea5082e02780f71101051e148814683f702ec04781eb8f320aa40228ccb03d6014c01b41eb8222053c3a940bb811e02ec0a1c80500061e6205dc82f011e091c02788810f3200ac154846f10ba050c0b980bb03f6028c3f685df01d6361a05dc08f048e013c440879900562174417846f028605cc3118c7f055202ec1b980a30e9a0bd20b9c04f110220bc3cc802b05520a0443f8dd913260b644e6877d0539050e02788810cbe09c43a68c94811f1f4c0b9808f100a)) (q (ReplayFast.packedGroup 6 0x740ac8000803302c4000804f003a030c00c824f0556006c002803315ea05dc1b7815b099a251c21889008067007c00081e5055600ec3e38a110f9e10b401940198186007c000804f003a08fc00c850b005e070c2ff80050bee228c0ba840118a618bc2d0839b19b6019200cc0c3009e00bc00c81c2805f0004133801d0dc50066058804f0002007c010806f0556001411f801d003220ac2388401025a2a3c03b85a10b4627c4017806480df0aac216806f0065030e00f8001190a030a037c01f0002013c08e806f038502c60588792817732143cf40b1800202e400e80fd016100be05d86d50922075c0174077803e1004000823f003a18ac2fd85f500ed033e0008017101501de03b80bb803e1004238804f071a03641bc835303e9007e00f80bb0382218a05dc0bb003a007c127847908b61e4a063c2ab049e0d7416c853b0c32235a052c24f014902ee00f80ec816b09ac45a401f803e02ec02780b50002005c40583ed13b200744958c428177007c02780b50002007406184790fa102d64aa8000803f07040028001002e13ec0d081350556007c05d872d02190186030806b800a007443180ed00361e4a014ca9508ca117a00dc5af055611e40b6801a8027007400080290556000c3ec87c700d60f8c022857f002500a6000801d10161fe43e182fb02da01142bf82a9098200a44ef81b50be205dc5e686a680370cec29981f107c603c40988b0f0035028609a8734803b013c481801c81271f7c10d869b044e10e2037c37b05e2241c4cb810509cd007606d806f003a0be2037c0db003a000400b84fb000a1cf412e82ab0082066461881430a7501866428000803b0004027816311b60d8c633864b04d616fc030801d11690186238850480770aac00c401d8d8212f424a80f8802b09cc18683d880230b6c123824f0b1a25a41388bfd13ce0cf408382bf09163022000c1c10001002610f834080030024008806f0076013c00e879f012605840ad879f00061f6413382ab049e0c9c00a87f30142029441a84710d821c7c37680611116000420080a906f22bda030c2ab0aea1234030810e814b15cc60140a18f3e0aac0b0815b00061f64133824f0142015c41a80050d821bb40528177015b055c05440a5855601a412781ad007e087c1a28b5d058a08ac0f4864108420f445608444814301140d681770d59024e037803b0012000c046c8cb0fb100ee0088009007603f2037c8630f2600ee0048011055603c41f18131043d00ce01d8dfb06e2033c497828d16b900460278011051600240b180331966240c445829704da065a019c011001200840e9804e803301142b98ac9176e24bc0aa40118022013c019804f00220062034c069067e29741a040118012007402780110006239c04987d88023013c692804f003a0024008800511ce000c155825d0f9a167403785a11a5e2d6c16186410842023439b406f91a2013a034c3110482087a008c04f00223494002405384e6096c497821f00a500460278009008a0aac001825d0afe329c36b815b058a377c31e4009803a013c004801100de1fe405080a50f120a2c20085b30c5617c40b188cb0a5e1f0c17d8509031601a2052cd25009d02860088789000a0074008806f009e0024049880b014204dc1458575052e0f8408b884b03f63624210803f13be239c3e140a1803a0044027800901da05ec61a816311961f0c12382a9064209c414884dd0141024e2de877680eb30d434b406f809e00240b1830880a70c1c1ec4013931e1b5a008c009003a013c4818013002200ce659879e8033239c0374013800a0074027800902a20b640d481368023058c65981a911ce1f64154818b119a051c3f94009803a013c03a8033001200140b681270032165c34981c309220cb41988daf041a081c458807d09ea11b40f58096801300cc03a801d009e014c0048097003100260938331065a08ec00481530912070a004c127066208ec119832d0032022c049800905be23340b086f500260044589400981160b640e183f500121a6451b85a10e22319c2368161113e22743668c41116a1c7461d81fc801312946c780110012091c1388942812700640458127065a0b64198823b046608b404981c305be077a049c3bd015a12fc1c284cc80df00d43c24069888e215a029c03308a6013a019c075003a00cc3c4800502da014c3e182fb048e111c07f80ec80a700140b68921050203b42cb8d2f0d2612b44ca82c300521904210806111820f541db827309c900ce076862300ea00740278789018e111c052837f01261f0c12382a9016a1f7413480690ff201145db8ccb00a601c42ec80330eb901a63e182a9009e142c2368623070610041428d4f06e6289c626835300d205dc016806f0366213c09f8418816b091c0a9827105220b0415f40938a1611b407682671146024c3ee88cd02c232f438680f30a5a02d453183fd093618c40eb823c816b142c1428c130be62142049c46d0a16228c140844706fe188c34282af02a6022c05a87f9008a024c2d085a30b620194248899503ae071463681131ca213ba049c50b119e14b40ad8351072e27a42128093097e2cda05ac2670a1611b41428d4f1826289c1a985f302f20eac41286830ca50296223878901da0a2c05a87dd00021f0c154818b01de213c3fc8401014a215c2f8836b0c56) (ReplayFast.packedGroup 6 0x83c0a383b881bb006401f817507ae02740d481bb04c602ae45987dd01561f0204ec28b035206ec0868241042617ac0b888d30691026604f84a109f901b67438b4c807f0a2c00b81a9055606ec0868241049e05c40db81af085e00fc0c481850cc2087c0388b5d0772027404c835b02310066128801880530b5c10d401b84aa006a00bc2510052005c07d806d0f0a0a2c06e81a70f1a1e7420088cb00f7056c03d40dd835206ec08681c1041a07cc3b94017802e1e7a03dc1bb03520a02014c27101f609f40dd806d04e206a40c581bd02fe02c400287850f1a08fc20080290f2901960fe87c2805315dc0cf40178d0a09f400b401d80ca001200dc1a900be0a5c00d80dd00f60df200bc0290032007400b82ad03160a2c0d481bb021a34b407a818505ae0d24064837d09d2026433040c983760a2c0d4801b0506146a00bc01d0052006400b40b58b6e27f200bc18b0376046c00b401d8052006405a82ad03160a2c0d481bb021a34b40b88185085e0074250809f13620ee205ac28b035206ec0868171085e0074250809f12820f642478311171100a60148784815737ac046cbf301ca320463e87a480db22641218ab28053099c24e81bb00d9006600c80290fb230ac405402980323214014826b011a07540558cf507ad02ae0d4857500be09545ad81df0e2e166c067814b03261d7c0b288ee811b09ac01487c3035203dc09183d6805337840dd8db103e1006613880190fb200a4055815b011902ae3ec81bb03aa062c09a8267035207c407a80cf0286164c1558b17034603240d78775015624ba014c23f10de15dc099883508e200a46f080b4826704cc51b40b5855602d2014c88b080210b451b8441169600a2141c1bb035206b407a859301ae0992137c2410505006600c826f0fae32141448cf504810a263eb8cf5050509be1338c8511ba09ba142c9a50b6e0012137c671035209bc06781d514fa31fc64a8143093e0b5c2c184fe850706a40dd81d502e303d40b18142816b09740d48575021a03d40d781b70a9e061401f8b5d069201c405580c8803300640b8815b134a17042d680b482e336c40b8427184e21e7a140c1ad033e03d2138c27104fb056c465878484e309c4642827d19ea1e7213ec1a9024715d40b881f7024624aa138c26b0f3d02d613f8c7f016909be6d880a484d736c41124019990a0062000cc8b00010846108800084d31324000426389c200020d3c55f0001034e06980008027004c0d3408f8026023a02fc05f0001097e22e800084b7162400042558852000204dc09b0001037e06f800080db01b4000400b801600020cfc19f0001094e387800084a30a8400040cb81960002122c4430001016602c8000848728940004047808e0002120c6df000108f660b8000846f16440004233875a00020b3c167000108be26b8000804b0094000422b80261cca114c543000105160a28000844b17f400042238c2e000210ec4bb0001021e04380008437353400042198f460002109c5ed000102060408000841f1b9c000420d86ee0002105c313000108265d18000840b21dc000420380260ea2100cd33000107f6121800083f729fc00041f7924600020fac0130d7507ce1d1800083e319e400041ed912600020f4ccef0001078e612800083bf26e400041d38026080a0e2c3eb0001070e5ff800083830c0400041bd90f200020ddc571000106d647b8000835b280c00041a9870200020d0c7d50001065e3108000831f27b4000418d900e00020c5c61b0001060e62f800082ff0f24000417588d200020b8c79b000105b64b7800082d705ac00041699a4200020b1c56500010586275800082b315340004157959e00020aace710001054e664800082a32c94000414f8db600020a3cd550001050e5858000827f0f940004137923a0002098c94b000104b66588000825330f4000412196ce000208ec01312f9045e5cd80008227004c3a5410f930a0002086c9d30001041e16680008203004c48640ff8b8a000207ec255000103e62e5800081eb151400040f382d20002078c171000103be009835681b707dc00040d98bba000206bc3650001035629e8000819f0da400040c38a7e0002058c541000102962a3800080ef1524000406f8a320002035c517000101a62ea800080cb15ec00040618ba20002027c35f000100ce2be8000805f1b14000402785160a5c034826d0331007e00085710dbe093c15581b7048a0d1200ec09f094210bc158401780020e0400b401b80020a2c1c0802700be0a5c4e480dc8033000401385d50b5e134c31e40178a8a0d940f640138a460006009801f0002321400b40138162004c07681a50026007c000804f047e006400d806b15ea17dc0ba81790292314c2d180f48037004c000801f047e2164058801b105211c400f801301da02c400c886300422184000823f10b2006c4148401009e04b4547807713e21c841bc83870a56232a00dc0ed003a0114052837b0ae624a200cc013003e013c24e8cc700c1004e058801f0002007400c8281005e0194019868500361f7417d82a91716035c40489210025019601780b100320a0400f8001003a15bc019801b0fba0bec33e818b01de111c23684c10ff20df435385f10a6a284440440338002007c64280ce805f006400180b0803300643e181c11016006c01787dc8037))) (q (q (ReplayFast.packedGroup 6 0x6400482ab006217dc0098327003e20a43e68401005218bc04381ff09220e6c3d440318012004c002801d00c2045c12e864507a60fba00fc0090556004c00f85f7008600c43e381e5007b10040a4803c80630024133823f04fe00a40ae882b0d82072c36988110062101c11c8049024a01fa021c00902ce11e4045824f0482082c09b81e700a2159c040401f8012004c002801d00c2007a01ecc530c5e016c2dc85a704722cf43d6811f187500a600485f70051007e12e859d07de002a00cc03b0f261e1400480190bee004c599801f0f1a00a646584011de6314a00fc0090bee004c1938479010e022c12782410922129400f84010f5218bc0ff839a803f29dc25f87e080330014014801d04b60b2c00f8aff0032050a01dce31007600240098c8500ad00ee05d8005003a002412e82ab002632143ec84991196056c51b863906e206bc0e2807107de089c321401982b6094a009c03b000600ec01e801300ba011415580330f9a1f9c466815b180606cc49781770256006201ec00903c600ee3c98013047a383c0c140298386001200fc0610b3a030c697801e802700a400980a080531e4c010c00904860dfc1068153007a00a2009c02110c600240f180128043004c0dc823680271e7c3c98009041a013c019849d00420dfc01d82a5002639fc002825d073204b43b98275190a091c07480b68077013c24e878504ce09fc347815b0b4201da010c2430f25007e32a80178cba01ac4c04013854a0834019824f048204b40d7813119a60d3c0c38655016d002600480ed002e000c009401b84ea08cc0524013801203b4009801f004200941458009035206ec00d818f16aa012c02f8311043e24bc021803b02ae03e447584a3013e1a5c1998169077210dc4d88208808707b402a80430129017e14583d901a2027c475404b85960bac0b783428043002401080ec807703cc09440218026007c00481a90376063c010813500ba0aac56481570f9a03e409a80090696205c3f381cd05e20df408280e28043004c07d801f804200244318013001203b408d8005016a0024076801b16aa007c3c940218012218c00480ed002600840dd800900761e4c142803f8556097402c873d186207a412b403b849e09040dd800903521e4c155819502a10086004803b0f2500664cd80c48027002407680090f9a0064009826700420a2c0048005007e00243c982ab00362d7414581a901a6011406280bf062204541ec402786520bbc0538c3a80370a2c17b80aa80270024431801319020f7c2c68a470fcd004e00c801b037206ec14580090352009c414837d002605d428d85a1000a17c46cd401b8036001405a801b000a0a2c00482250b42036c07e8817061a009c4148401116618ac3f385f105d6012a013c009046e1e4a00dc1bb0516002414b825d04da18f422a87e680330024076801b004200243e6832310c2099c2bb8027003200fe03d8828804f00243e6826711ba06b2009c0090482093c0098228803700247184019835215cc049401780121e4a009c3db0355002612880090026006a00ac7e114121f1a009c0150032002401381a707ae005c1be828b002606a40dd810d031a146c0c2836b05ae082401f81430342036402f88ea807f00641458009035206ec0868017004e0df40c6818505ae082400a8013094a250403a4017802e00240d48019051600fc01381a7085a051c5a6801500260f5c02f8c3500da12b447580f906d6167c0d481bb032e0762036cc330242050a02fc27704f21d143ae403f885a129418680e511de00fc51a40278196005a00cc009003200541ff81a90376075401381ad032e2e54061403f88c602cc070402781b203e41d240198026002400a8017019606ec0d3818f07ae009c1d280190401009e60780198e8a019200ac009002e006400a81350132097a00ac019002a002414580210026005c0d480cb0376043402e837d031e156c02a851b083e089c283836b043e01c4475835b07b1005600c8017085a051c004828b0042004c06581bb00ba063c20f80550a0e087c00a80d111d5006600480190037075412f40198032002401080170196001401380d901f200fc00d823f10561fa41c580e701d61ea201fc5770dea23aa013c05f0359006e3e781e514221f1a00cc00900ba005a009c22f00130944004802700261f64036880a802700640098009007e006c002809d01ee1f0a04ec01b0516005c465809d02b62f5c14180ab831206d204ec1a90376043400b80cb00360a2c465815b0506032407a81b513aa0df41a480af0339002600c8013004e002401f405f82b62bfa004c017026a0aac0cc82210011006e2ba801a804f00fc00c8026802700fc00c801300be1f64405802700db28243f9402780da009a02fc09d01ba017c1eb85b70155017e145801703520a5c2ba805f0a3615741be842d169a04240ec827b153e110418681f711d603542cf409d80da3c0c1eb4027851606a40dd810d004e0a0c1b580f305ae19844a0827902860ebc13280c280db0a2c14b8575004f06a428d8017019604344ea806d06f9004e01f8019013a1f6401382670516222c009807b88e2100403d827e813b00fc00c8027013903763c58204804f005c1558026813b3c0c002403f81ba006404e87f30fb2282401f880a813b006404e40dd81ba09ba072c42f11a6) (ReplayFast.packedGroup 6 0x1a40b08241043a058c00f80cf01622cdc3ae865d08e612745238a450d1e1f7433988190226286435e83cc8023033c4928222801700040768011001631fc64f8019093e05ca00cc68b01821a3a005c2f90022009c00c879f024e124c000800b07ae00740308117095a383c161823d08a100660138011024e127407b808f0f1a090c44c8a4519020cc427a87770ce608d40424011805e00443cf816713b10046004802f0016004463f8c571bb21ca46ee802900ce1e3414780190f2900a60fd809b005900460008009005e002c1eb825500221e34048879506e600a2017c027005e025c3cf402d8482013c016402f804e1274047878d009e1a3c2d08241005b00cc03b402982c207bc0b5402780021e2200dc001101201840bd81171a5e01944ca824704220b0c03c814f04c2037c0a681ce802700040348003022e34bc1238995042201ac134801b021d002e00080b8800f0024311801d00d205ac0b08241001e056406b82530c7a1084031819a80070004311806502f5000600080070006004c005402582862492009c10b0556188c09a801313c20d1449783930391002e09a801d055600140058a78800f000417c8001000602f400480070026000400180671bb2315c3c9828f0f1a1e143ca88cb00330dcc1768bdc800f00140018001000e004c16d8046800f0024002825d0002000c00e8059000e004c0088067007604bc3c280091196056c0ae87930f2a0dcc36082530da637bc70884a1137d004609c800880170974009821f083a002c32180cd0461003600481db0051000e00080270022003400c8013000600942378835056e00b2012c0090556000c2fb81350026009402e802d06e631746a08e6f0e1239f42ab851305b20a1c0be83450dfa08b410a8738805b00243e38b330fc1009600485f7106a1f641b98d410e120a1c2ab400d8002009c008801919ea003200cc03f001b002409a802500320104009802d08de0032016c009000619c42fb801316e2131c62b8dd90e521c6c36a86fb01de00b458387c68033001400485af00d20062008c00105f2004467a8034802300d401380050002007412e802f05f219c44d285a10c7a17c435384c70f0a26942e08c9f0022232a01ac00105f2002401380070bee19c45b884c718ae376439486fb005a1e140048013088e2bf41528b8d0f1900b600481d302f200e2013c0090002009c311802d026a00d43888b330fd20114142805d10dd0116120858d018d00d601a82ab008a33d409a81a500122ccc0e587e710c60b6469a4045801233d4009806717b2012402287d88093096412f404580120aac2168147026a099c0e5827f05b2056c5a881d5146e110421e824902860fb4057819900d628c43ba4035801204d401280350083000c3ec82411666102c06387f2806b002409a80031b9a00d43e6858d16661f9a014c0090ce217dc5ef8b7118fe315c6ec8028806b00241ae82d9154500b63ca8027000200b467a82f8805b1e4c0128dcd0f3d009e0008005004e00d4016403f800a00d6020801d007d00b60138001000a010401a886f003a09740164035800a0004020879f1b9a1e4a017c013008e1d0c004813b01fe16aa016c6710d16269464f83cf0b4218f42f886a70d5211d4014c1030d91009e0048001000a01a42d78007003304d400e824100060aac31e80190689001e00480050b5e00040098067000e2bf400e814504821e4c02c88f304a613446f740078002001401d80090b5e01a400e816102d6090431e805906a20fdc20e838f005a041c0d882a50ace089c0c881f9000e014200cc253049900460ae88b48003009c0018027003200d400480270002188c00c801300060a9402b8f0300221122013c019005200040248009004a0174025840100b611c475782ab04fe057436186c114be1c6401387c10a2200bc16c821f042e01cc44f8043823e1b2a017c009080211c401780430f9d009e004802508e2100402e82ab00aa014c01385110106011202ac2d90cc6087a029c009080211c401787e900870dcc021822a8097002475780130f8e1f842888aff02ba1b0c3608083009618c42dc81dd0d0222d2025c6c307fa101c40f8216808b002402d8044809300a4000801315661e4c3c28009004a004c3c6840100b6232c0ae82190d861b041658787004e144404180458c1e057a021c40108e20f3444f834d0c6100be139805307b20d1425c80888053000400c8029002600bc018c00908e2100402b849d18fa315c6408a4503ae13d4323811f0f5a14a4627402f802620d478180130482093c523849d0fc21a3c175858d0b4200c41ae40298002004c55980130012015c24e878d18fa291462b8c8103ae1ea43c28647023e04f2000c02f00060004014802f800200643ce8061022e007412e863d05860a8a000c0010006000400c80050012004c155801d04ba00bc36c82c516b900be00480130556007412e83450db20b0c1264001800206e43cf40018f3a00043c9806900260a9400e824102d600bc10e84208003004c00c87930f3a16bc034801d048205ac10e863d01621084162800111c500f600485f7007900c60f381bf16b900a6155803080330064001802900320024152803b17160bfc3ca403b80261e32014ce31003202ec0048013054e019c5ec8c85106a2e2c437401f80de044405840198076)) (q (ReplayFast.packedGroup 5 0xfdc25c82d0800b002c00481e300ce001400380030ac6232c0068835185617bc14782e510de0dcc17686c11c921b82006c005141e001e000800b00060f5c0ea801d000e056c07980f105ae10fc22084910286232c29887d9006e092c3058164800b0014005800100060fb41ff81550eba03cc0b681d517ca050c0c08121006e0192002c0010016002400181d510160044007800718ae376463f87290dde1bec6ee80050f860bec01b82a908de0dcc0c3800d03a2091c21f801384221102002c00904ce00140e981790159001e00083d7003a001a007c0010016000c40580f301e21d7447784911bc21f0c6738037055229f4074400780060754129802503ed00164fe85ad0b822f740ae88ca8007000c0028127092600240058001000600140938331045a001c0f1824100ce003c23684710056008c4158015185609cc1f884bf138e12b453b400f801600240f1812702ce003c011895b0f51003e0048127066208ec196820704ce232c5f981f50dca05e417686f1007228f405485f3089e35ca003c00b0012000c00c81e300ad0016001800b001200040088471000e00f400787c305f60014154815b0146138a007c009000211c400c880b0802016c0fe88cb02ba1b0c00784910f52075c021400f8002002400c880b080228dc34c88010b420dcc28a8630800f000400c880b002211c4120800503fa12aa002c00b00120004008801910160bec1b98d4f14ce39f41a8820313d2053c179400380020f5c001800500c2045c12d8491095a0024005812703c60074228800708da11c453b82c3157207aa003c783066100160058009000a000c00c81e3106a11c450a804d0fb200ac1548b8b014631543f940038002002c004800507ae0064008880b022e078c00e801b023a000c2568451005617c45d2400580020f5c0038127001e045c248800509ea0fdc0b5400f8012002c00083d702b2019c00c813f106a00740a28161048211c405880d7002e003c4e3886e800f000400c880b000e004a00cc0090032007c23880210022008c2b1808c803f006400f849d024e1ddc50a862909e9008e005800900461f1a00fc00b00121a1400881e30061006600c847100220024005800108e211b434281e30056019c41581e5085a28dc615844104e6035c4e384b480230004005800903c61fe2002c00500d20044004800b000a0564033806908da11c4080882b048a007c0a284350691006600c8027148a2854325827f03c21dda013c019093a049c461833109ea01f410381c711bd003e004837300d20074007816104820d4405883870a120fdc61c8c12803300140dc800b000200240f187f9003a) (q (ReplayFast.packedGroup 2 0x78c0028023001a003c3ec802b006e0aa42378373030e076c0e882470025003e0058009000612440f1802300ce315c6dc89910d1631fc6ec828f04fe191c1018711144e11bc1b9814109890036004800b03c6008c00181d511de055451b8445087e2f9440a871106a2050c21380f308de0dcc1c385990302) (ReplayFast.packedGroup 0 0xc00080ec8007000c0ea825f00160024003800303aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h3 h10 h14 h26 h28 h30 h33 h52 h58 h59 h60 h64 h84 h108 h122 h125 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z4071,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,Z1129,Z2028,Z2829⟩,⟨⟨(R u71 Z361 71),Z4156,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1341,(R u37 Z2291 37),(R u57 Z3124 57)⟩,⟨(R u7 Z723 7),Z1580,(R (R Z2484 u108 108) u128 128),Z3505⟩,⟨(R u84 Z944 84),Z1817,(R Z2694 u124 124),Z3938⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1169 71),Z2059,Z2858⟩,⟨(R Z436 u74 74),Z1392,Z2356,Z3226⟩,⟨Z768,Z1600,Z2537,Z3645⟩,⟨(R u84 Z1006 84),(R u37 Z1873 37),Z2753,(R Z3959 u12 12)⟩⟩,⟨⟨⟨Z185,Z4118,Z185,Z185⟩,(R Z1207 u20 20),(R (R (R Z2167 u74 74) u108 108) u122 122),(R Z2909 u128 128)⟩,⟨Z577,(R Z1496 u125 125),Z2388,Z3320⟩,⟨(R u1 Z814 1),(R Z1655 u128 128),(R Z2589 u122 122),Z3753⟩,⟨Z1054,Z1905,Z2773,Z4034⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4136 u42 42),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1228,(R Z2218 u108 108),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R (R Z646 u69 69) u78 78),Z1557,Z2424,Z3384⟩,⟨(R u26 Z873 26),Z1753,Z2641,(R Z3896 u12 12)⟩,⟨Z1089,(R u101 Z1941 101),Z2798,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4075,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1139 7),Z2034,Z2834⟩,⟨⟨(R u71 Z365 71),Z4161,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2313 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z739 71),Z1584,Z2488,Z3545⟩,⟨(R u84 Z950 84),(R (R Z1841 u52 52) u164 164),(R u37 Z2708 37),(R Z3945 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4105 u42 42),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1175 71),(R u57 Z2076 57),Z2875⟩,⟨(R (R (R Z515 u3 3) u9 9) u12 12),(R u84 Z1428 84),Z2367,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z778,Z1614,Z2551,Z3665⟩,⟨(R u84 Z1012 84),(R u37 Z1885 37),Z2758,Z4004⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4122,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u84 Z1213 84),Z2177,(R u57 Z2924 57)⟩,⟨(R (R Z595 u74 74) u108 108),Z1528,Z2395,Z3324⟩,⟨(R u1 Z825 1),(R u101 (R u65 Z1692 65) 101),(R Z2593 u122 122),Z3813⟩,⟨Z1062,(R u37 Z1909 37),Z2783,Z4039⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4141,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 (R u26 Z1242 26) 57),Z2222,(R u121 Z3039 121)⟩,⟨(R u14 Z656 14),Z1562,Z2434,Z3390⟩,⟨(R u84 Z894 84),Z1758,Z2645,Z3910⟩,⟨Z1111,(R u37 (R u7 Z1971 7) 37),Z2802,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1146 7),Z2051,Z2841⟩,⟨(R u71 Z369 71),Z1381,Z2329,Z3204⟩,⟨(R u71 Z746 71),Z1589,(R u57 Z2499 57),Z3551⟩,⟨Z969,Z1845,(R Z2722 u181 181),(R Z3950 u12 12)⟩⟩,⟨⟨⟨(R (R (R (R Z165 u2 2) u3 3) u12 12) u20 20),Z4109,(R (R (R (R Z165 u2 2) u3 3) u12 12) u20 20),(R (R (R (R Z165 u2 2) u3 3) u12 12) u20 20)⟩,Z1186,(R u121 Z2100 121),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z525,(R (R Z1468 u30 30) u157 157),(R Z2377 u78 78),(R (R Z3258 u125 125) u128 128)⟩,⟨Z801,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3689⟩,⟨(R u84 Z1019 84),(R u101 Z1891 101),Z2765,(R Z4008 u42 42)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4128,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u84 Z1220 84),(R (R Z2191 u59 59) u171 171),(R u57 Z2928 57)⟩,⟨Z599,(R (R Z1547 u78 78) u90 90),Z2409,Z3351⟩,⟨(R u65 Z849 65),Z1712,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3821⟩,⟨(R Z1072 u69 69),(R u101 Z1932 101),Z2790,Z4043⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4146,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1274 121),(R u60 Z2240 60),(R u57 Z3106 57)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1566,(R (R Z2459 u64 64) u176 176),Z3427⟩,⟨(R u84 Z906 84),Z1765,(R u84 Z2677 84),Z3920⟩,⟨Z1119,(R u101 (R u71 Z1997 71) 101),Z2806,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4090,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1161 71),Z2055,Z2853⟩,⟨(R u65 Z427 65),Z1388,Z2343,(R (R Z3209 u122 122) u125 125)⟩,⟨Z754,Z1594,(R u121 Z2523 121),Z3632⟩,⟨(R u84 Z1002 84),Z1867,(R u101 Z2738 101),(R Z3954 u12 12)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4114 u42 42),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1198,Z2112,Z2897⟩,⟨Z535,(R (R Z1472 u30 30) u157 157),Z2382,(R Z3263 u125 125)⟩,⟨(R Z805 u78 78),Z1640,Z2579,Z3701⟩,⟨Z1023,(R u101 Z1898 101),Z2769,Z4012⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4132 u42 42),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1224,Z2207,(R u121 Z2938 121)⟩,⟨Z637,Z1553,Z2415,Z3359⟩,⟨Z859,Z1749,(R (R Z2620 u59 59) u179 179),Z3854⟩,⟨Z1076,(R u101 Z1937 101),Z2794,Z4048⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4151,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1280 121),(R u37 Z2284 37),(R u57 Z3116 57)⟩,⟨(R u7 Z714 7),Z1572,Z2465,Z3489⟩,⟨Z932,(R (R Z1791 u3 3) u33 33),Z2685,Z3928⟩,⟨Z1125,Z2022,Z2813,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4072,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1132 7),Z2029,Z2830⟩,⟨⟨(R u71 Z362 71),Z4157,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1353,(R u101 Z2304 101),Z3129⟩,⟨(R u7 Z725 7),Z1581,(R Z2485 u128 128),Z3506⟩,⟨(R u84 Z945 84),Z1818,Z2700,(R Z3941 u12 12)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4102,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u71 Z1171 71),Z2060,Z2859⟩,⟨Z493,Z1393,Z2358,Z3227⟩,⟨(R u14 Z772 14),Z1603,Z2541,Z3651⟩,⟨(R u84 Z1007 84),(R u37 Z1876 37),Z2754,Z4000⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4119,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1209 84),(R (R Z2168 u74 74) u122 122),(R Z2910 u128 128)⟩,⟨Z580,(R Z1497 u125 125),Z2389,Z3321⟩,⟨(R u1 Z817 1),(R Z1656 u128 128),Z2590,Z3754⟩,⟨Z1056,(R u37 Z1906 37),Z2776,Z4035⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4138 u42 42),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1232,(R Z2219 u108 108),(R u121 Z3036 121)⟩,⟨(R (R Z647 u69 69) u78 78),Z1558,Z2427,Z3385⟩,⟨(R u26 Z882 26),Z1754,Z2642,Z3902⟩,⟨(R (R Z1097 u30 30) u150 150),Z1957,Z2799,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4077,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1141 7),Z2035,Z2836⟩,⟨⟨(R u71 Z366 71),Z4163,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2317 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z740 71),Z1585,(R u57 Z2490 57),Z3546⟩,⟨(R u84 Z952 84),(R (R Z1842 u52 52) u164 164),(R u37 Z2712 37),(R Z3947 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4106,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1177,(R (R (R Z2086 u9 9) u33 33) u42 42),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z520,(R u84 Z1437 84),Z2369,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z790,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2560,Z3666⟩,⟨(R u84 Z1015 84),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2760,Z4005⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4123,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u84 Z1215 84),Z2183,(R u57 Z2925 57)⟩,⟨(R (R Z596 u74 74) u108 108),Z1530,Z2401,Z3325⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1698 65) 101),Z2594,Z3816⟩,⟨Z1064,(R u37 Z1910 37),Z2784,Z4040⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4142,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2228,(R u121 Z3040 121)⟩,⟨(R u14 (R u10 Z659 10) 14),Z1563,Z2435,Z3422⟩,⟨Z897,Z1760,Z2646,Z3914⟩,⟨Z1116,(R u37 (R u7 Z1973 7) 37),Z2803,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4084,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1148 7),Z2052,Z2843⟩,⟨(R u71 Z370 71),Z1384,Z2332,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u71 Z748 71),Z1590,(R u57 Z2503 57),Z3609⟩,⟨(R u84 Z997 84),Z1848,(R u101 Z2729 101),(R (R Z3951 u12 12) u42 42)⟩⟩,⟨⟨⟨Z178,Z4110,Z178,Z178⟩,Z1191,(R u121 Z2102 121),Z2886⟩,⟨Z526,(R (R Z1469 u30 30) u157 157),(R Z2378 u78 78),(R (R Z3259 u125 125) u128 128)⟩,⟨Z802,Z1633,(R (R Z2566 u58 58) u178 178),Z3690⟩,⟨(R u84 Z1020 84),(R u101 Z1892 101),Z2766,Z4009⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),Z4129,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u84 Z1221 84),(R (R Z2193 u59 59) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u14 Z602 14),(R (R Z1549 u78 78) u90 90),Z2411,Z3352⟩,⟨(R u65 Z851 65),Z1724,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3823⟩,⟨(R Z1073 u69 69),(R u101 Z1933 101),Z2791,Z4044⟩⟩,⟨⟨⟨Z334,Z4147,Z334,Z334⟩,(R u121 Z1276 121),Z2276,(R u57 Z3110 57)⟩,⟨(R u7 Z707 7),Z1568,(R (R Z2460 u64 64) u176 176),Z3430⟩,⟨Z909,Z1773,Z2679,(R Z3922 u42 42)⟩,⟨Z1122,(R u101 (R u71 Z1999 71) 101),Z2807,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4092,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1163 71),Z2056,Z2855⟩,⟨(R u65 Z428 65),Z1389,(R u14 Z2344 14),(R (R Z3210 u122 122) u128 128)⟩,⟨Z758,Z1595,(R u121 Z2525 121),Z3635⟩,⟨(R u84 Z1003 84),(R Z1868 u108 108),(R u101 Z2742 101),(R Z3955 u12 12)⟩⟩,⟨⟨⟨Z182,(R Z4115 u42 42),Z182,Z182⟩,Z1202,Z2148,(R Z2906 u128 128)⟩,⟨Z538,Z1475,Z2383,Z3317⟩,⟨(R Z806 u78 78),Z1646,Z2580,Z3703⟩,⟨Z1032,(R u101 Z1899 101),Z2770,Z4013⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4133 u42 42),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1225 84),Z2211,(R u121 Z2942 121)⟩,⟨Z638,Z1554,Z2418,Z3372⟩,⟨Z864,Z1750,Z2621,Z3866⟩,⟨Z1077,(R u101 Z1938 101),Z2795,Z4049⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4152,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1282 u90 90),(R u37 Z2285 37),(R u57 Z3117 57)⟩,⟨(R u7 Z719 7),Z1574,Z2476,Z3491⟩,⟨Z935,Z1799,(R u84 Z2686 84),Z3930⟩,⟨Z1126,Z2023,Z2815,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4073,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1135 7),Z2030,Z2832⟩,⟨⟨(R u71 Z363 71),Z4158,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1355,(R u101 Z2307 101),Z3158⟩,⟨(R u71 Z733 71),Z1582,(R (R Z2486 u108 108) u128 128),Z3521⟩,⟨(R u84 Z947 84),Z1819,(R u37 Z2703 37),(R Z3943 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4103,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1172 71),Z2061,Z2863⟩,⟨Z512,(R u84 Z1425 84),Z2361,Z3231⟩,⟨(R u14 Z773 14),Z1605,Z2547,Z3661⟩,⟨(R u84 Z1008 84),(R u37 Z1879 37),Z2755,Z4001⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4120,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1210,(R (R (R Z2169 u74 74) u108 108) u122 122),(R Z2911 u128 128)⟩,⟨(R Z593 u74 74),(R Z1498 u125 125),Z2392,Z3322⟩,⟨(R u1 Z821 1),(R Z1657 u128 128),(R Z2591 u122 122),Z3756⟩,⟨Z1058,(R u37 Z1907 37),Z2780,Z4037⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4139 u42 42),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1235,(R Z2220 u108 108),(R u121 Z3037 121)⟩,⟨(R (R Z649 u69 69) u78 78),Z1559,Z2430,Z3386⟩,⟨(R (R Z887 u2 2) u20 20),Z1755,Z2643,Z3906⟩,⟨(R (R Z1098 u30 30) u150 150),Z1958,Z2800,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4078,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1143 7),Z2048,Z2837⟩,⟨⟨(R u71 Z367 71),Z4164,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2320 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z742 71),Z1586,(R u57 Z2493 57),Z3547⟩,⟨Z958,(R (R Z1843 u52 52) u164 164),(R u37 Z2714 37),(R Z3948 u12 12)⟩⟩,⟨⟨⟨Z141,Z4107,Z141,Z141⟩,Z1182,(R u121 Z2093 121),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z522,(R (R Z1443 u90 90) u124 124),Z2372,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z791,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3668⟩,⟨(R u84 Z1017 84),(R u101 Z1889 101),Z2762,Z4006⟩⟩,⟨⟨⟨Z285,Z4124,Z285,Z285⟩,Z1217,Z2185,(R u57 Z2926 57)⟩,⟨(R Z597 u108 108),Z1535,Z2404,Z3327⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1703 65) 101),Z2606,Z3818⟩,⟨Z1067,(R u37 Z1911 37),Z2786,(R Z4041 u42 42)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4143,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1248 57),(R u60 Z2229 60),(R u121 Z3041 121)⟩,⟨(R u14 (R u10 Z663 10) 14),Z1564,(R (R Z2456 u64 64) u176 176),Z3424⟩,⟨(R u84 Z902 84),Z1761,Z2674,Z3916⟩,⟨Z1117,(R u37 (R u7 Z1974 7) 37),Z2804,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4086 u42 42),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1149 7),Z2053,Z2847⟩,⟨Z386,Z1386,(R u14 Z2333 14),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u71 Z749 71),Z1591,(R u121 Z2516 121),Z3610⟩,⟨(R u84 Z999 84),(R Z1865 u108 108),(R u101 Z2732 101),(R Z3952 u12 12)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4112,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1196,(R u121 Z2106 121),Z2888⟩,⟨Z529,(R (R Z1470 u30 30) u157 157),(R Z2379 u78 78),(R (R Z3260 u125 125) u128 128)⟩,⟨Z803,Z1634,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3691⟩,⟨(R u84 Z1021 84),(R u101 Z1895 101),Z2767,Z4010⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4130,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1222,(R (R Z2194 u59 59) u171 171),(R u121 Z2936 121)⟩,⟨(R u14 Z609 14),(R (R Z1551 u78 78) u90 90),Z2412,Z3353⟩,⟨(R u65 Z854 65),(R (R (R Z1734 u2 2) u33 33) u42 42),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3824⟩,⟨(R Z1074 u69 69),(R u101 Z1934 101),Z2792,Z4045⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4148,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1277 121),(R u37 Z2278 37),(R u57 Z3111 57)⟩,⟨(R u7 Z710 7),Z1569,(R (R Z2461 u64 64) u176 176),Z3446⟩,⟨(R Z915 u90 90),(R (R Z1787 u3 3) u33 33),(R u84 Z2680 84),Z3924⟩,⟨Z1123,(R u101 (R u71 Z2000 71) 101),Z2808,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1165 71),Z2057,Z2856⟩,⟨(R u65 Z430 65),Z1390,(R u14 Z2345 14),Z3211⟩,⟨(R u14 Z761 14),Z1597,(R u121 Z2529 121),Z3641⟩,⟨(R u84 Z1004 84),(R Z1869 u108 108),(R u101 Z2745 101),(R Z3956 u12 12)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4116,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1203 u20 20),(R (R Z2164 u108 108) u122 122),(R Z2907 u128 128)⟩,⟨Z541,Z1478,Z2385,Z3318⟩,⟨(R Z808 u78 78),Z1653,Z2586,Z3706⟩,⟨(R Z1046 u5 5),(R u101 Z1901 101),Z2771,Z4015⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4134 u42 42),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u84 Z1226 84),Z2214,(R u121 Z2943 121)⟩,⟨Z641,Z1555,Z2420,Z3373⟩,⟨(R u26 Z869 26),Z1751,Z2633,Z3868⟩,⟨Z1083,(R u101 Z1939 101),Z2796,Z4050⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4153,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u26 (R u10 Z1296 10) 26),(R u37 Z2287 37),(R u57 Z3118 57)⟩,⟨(R u7 Z720 7),Z1578,(R (R Z2482 u108 108) u128 128),Z3500⟩,⟨(R (R Z938 u3 3) u20 20),Z1813,(R u84 Z2689 84),Z3932⟩,⟨Z1127,Z2025,Z2817,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4074,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1137 7),Z2031,Z2833⟩,⟨⟨(R u71 Z364 71),Z4160,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1358,(R u101 Z2311 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z736 71),Z1583,(R (R Z2487 u108 108) u128 128),Z3524⟩,⟨(R u84 Z948 84),(R (R Z1839 u52 52) u164 164),(R u37 Z2706 37),(R Z3944 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4104,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1174 71),Z2064,Z2869⟩,⟨(R (R (R Z514 u3 3) u9 9) u12 12),Z1426,Z2366,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z774 14),Z1606,Z2548,Z3663⟩,⟨(R u84 Z1009 84),(R u37 Z1880 37),Z2757,Z4002⟩⟩,⟨⟨⟨Z189,Z4121,Z189,Z189⟩,Z1212,Z2170,(R u57 Z2923 57)⟩,⟨(R (R Z594 u74 74) u108 108),(R Z1499 u125 125),Z2394,Z3323⟩,⟨(R u1 Z823 1),(R Z1658 u128 128),(R Z2592 u122 122),Z3757⟩,⟨Z1060,(R u37 Z1908 37),Z2781,Z4038⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4140,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 (R u26 Z1239 26) 57),(R Z2221 u108 108),(R u121 Z3038 121)⟩,⟨(R u14 (R u10 Z653 10) 14),Z1560,Z2432,Z3388⟩,⟨(R u84 Z891 84),Z1756,Z2644,Z3908⟩,⟨Z1106,(R u37 (R u7 Z1962 7) 37),Z2801,(R Z4056 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4080,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1145 7),Z2049,Z2839⟩,⟨⟨(R u71 Z368 71),Z4167,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1369,(R Z2325 u125 125),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z745 71),Z1588,(R u57 Z2497 57),Z3550⟩,⟨Z961,(R (R Z1844 u52 52) u164 164),(R u37 Z2716 37),(R Z3949 u12 12)⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u12 12) u20 20),Z4108,(R (R (R (R Z162 u2 2) u3 3) u12 12) u20 20),(R (R (R (R Z162 u2 2) u3 3) u12 12) u20 20)⟩,Z1184,(R u121 Z2096 121),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z523,Z1447,Z2376,Z3257⟩,⟨Z794,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3670⟩,⟨(R u84 Z1018 84),(R u101 Z1890 101),Z2764,Z4007⟩⟩,⟨⟨⟨Z289,Z4125,Z289,Z289⟩,(R u84 Z1219 84),Z2188,(R u57 Z2927 57)⟩,⟨(R (R Z598 u74 74) u108 108),Z1541,Z2406,Z3328⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1704 65) 101),Z2613,Z3820⟩,⟨(R Z1070 u69 69),(R u37 Z1913 37),Z2788,Z4042⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4145,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1250 57),(R u60 Z2231 60),(R Z3050 u124 124)⟩,⟨(R u14 (R u10 Z665 10) 14),Z1565,(R (R Z2458 u64 64) u176 176),Z3425⟩,⟨(R u84 Z903 84),Z1763,Z2676,Z3919⟩,⟨Z1118,(R u101 (R u71 Z1988 71) 101),Z2805,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4088,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1158 71),Z2054,Z2850⟩,⟨(R u65 Z424 65),Z1387,(R u14 Z2339 14),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u71 Z751 71),Z1592,(R u121 Z2519 121),Z3613⟩,⟨(R u84 Z1000 84),(R Z1866 u108 108),(R u101 Z2736 101),(R Z3953 u12 12)⟩⟩,⟨⟨⟨Z180,Z4113,Z180,Z180⟩,Z1197,(R u121 Z2109 121),Z2889⟩,⟨Z531,(R (R Z1471 u30 30) u157 157),(R Z2381 u78 78),(R (R Z3261 u125 125) u128 128)⟩,⟨Z804,Z1635,Z2573,Z3696⟩,⟨(R u84 Z1022 84),(R u101 Z1896 101),Z2768,Z4011⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4131,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1223,(R (R Z2195 u59 59) u171 171),(R u121 Z2937 121)⟩,⟨(R (R Z625 u5 5) u9 9),(R (R Z1552 u78 78) u90 90),Z2414,Z3357⟩,⟨(R u65 Z856 65),(R (R (R Z1737 u2 2) u33 33) u42 42),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3825⟩,⟨(R Z1075 u69 69),(R u101 Z1936 101),Z2793,Z4046⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4149,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1279 121),(R u37 Z2281 37),(R u57 Z3112 57)⟩,⟨(R u7 Z713 7),Z1571,Z2463,Z3488⟩,⟨Z917,(R (R Z1788 u3 3) u33 33),(R u84 Z2683 84),Z3926⟩,⟨Z1124,Z2011,Z2811,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4096,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1167 71),Z2058,Z2857⟩,⟨(R u65 Z431 65),Z1391,(R u14 Z2349 14),Z3225⟩,⟨(R u14 Z762 14),Z1598,(R u121 Z2532 121),Z3644⟩,⟨(R u84 Z1005 84),(R Z1870 u108 108),(R Z2748 u125 125),(R Z3958 u12 12)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4117,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1205 u20 20),(R (R (R Z2166 u74 74) u108 108) u122 122),Z2908⟩,⟨Z545,(R Z1495 u125 125),Z2386,Z3319⟩,⟨Z811,(R Z1654 u128 128),(R Z2588 u122 122),Z3752⟩,⟨Z1051,(R u101 (R Z1904 u69 69) 101),Z2772,Z4016⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4135 u42 42),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1227 84),(R Z2217 u108 108),(R u121 Z2944 121)⟩,⟨Z644,Z1556,Z2421,Z3382⟩,⟨Z871,Z1752,Z2639,Z3871⟩,⟨Z1088,(R u101 Z1940 101),Z2797,Z4052⟩⟩,⟨⟨⟨(R Z360 u136 136),Z4154,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u37 Z2290 37),(R u57 Z3123 57)⟩,⟨(R u7 Z722 7),Z1579,(R Z2483 u108 108),Z3501⟩,⟨(R (R Z940 u3 3) u20 20),Z1814,(R u84 Z2692 84),Z3936⟩,⟨Z1128,Z2026,Z2824,(R Z4070 u42 42)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
