import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2296008 : Store4 := (node (node (node (node (node (lf 548899) (lf 62128917192781) (lf 3375413) (lf 548899)) (node (lf 14966579355) (lf 53332690034775) (lf 3539321) (lf 14966579355)) (node (lf 62126769446959) (lf 68727060930667) (lf 11274838056) (lf 62126769446959)) (node (lf 140200551866543) (lf 8389615707) (lf 1736771) (lf 140200551866543))) (node (node (lf 110512261243017) (lf 14497259716) (lf 3547567) (lf 110512261243017)) (node (lf 1008911880453079192) (lf 1585320401457348688) (lf 1245319) (lf 1008911880453079192)) (node (lf 132503030800529) (lf 62129856929895) (lf 1695916) (lf 132503030800529)) (node (lf 1613893) (lf 2089087) (lf 1736911) (lf 1613893))) (node (node (lf 5435957257) (lf 119311441666201) (lf 3375457) (lf 5435957257)) (node (lf 127005875314855) (lf 15705358498) (lf 14362001415) (lf 127005875314855)) (node (lf 16711491737) (lf 1657386792662171728) (lf 15033876576) (lf 16711491737)) (node (lf 1477220814650114056) (lf 3195139) (lf 15436775526) (lf 1477220814650114056))) (node (node (lf 1270064576834289691) (lf 1810525) (lf 3244397) (lf 1270064576834289691)) (node (lf 8707709976289488437388) (lf 136904835915945) (lf 1245251) (lf 8707709976289488437388)) (node (lf 1564735) (lf 8523817079) (lf 138550948364346) (lf 1564735)) (node (lf 7315497029) (lf 3260687) (lf 136354877866086) (lf 7315497029)))) (node (node (node (lf 1105927) (lf 101553901283135817486237712) (lf 3506485) (lf 1105927)) (node (lf 4362346527) (lf 53332690001951) (lf 3391869) (lf 4362346527)) (node (lf 62126769446929) (lf 68727060930637) (lf 14228455464) (lf 62126769446929)) (node (lf 7084410014100092207262) (lf 8523833403) (lf 16107044931) (lf 7084410014100092207262))) (node (node (lf 112711552868493) (lf 12618104422856248672278) (lf 3490121) (lf 112711552868493)) (node (lf 11476983971) (lf 1585320401323032608) (lf 1490951) (lf 11476983971)) (node (lf 12819292327) (lf 69826438324327) (lf 15436447846) (lf 12819292327)) (node (lf 13691846853) (lf 14093884496544902529086) (lf 15034081376) (lf 13691846853))) (node (node (lf 11879587985) (lf 123709622493337) (lf 3514795) (lf 11879587985)) (node (lf 1333091880732508196) (lf 195720318058532) (lf 16107044871) (lf 1333091880732508196)) (node (lf 67624193450011) (lf 132507192074449) (lf 16912924796) (lf 67624193450011)) (node (lf 8560262142083443769540) (lf 3326211) (lf 17047388286) (lf 8560262142083443769540))) (node (node (lf 270363) (lf 68725987057741) (lf 3441009) (lf 270363)) (node (lf 7449485359) (lf 136904835670185) (lf 1736856) (lf 7449485359)) (node (lf 69823350956079) (lf 8523800663) (lf 12885549120) (lf 69823350956079)) (node (lf 15906480325) (lf 3277079) (lf 138554572243056) (lf 15906480325)))) (node (node (node (lf 581639) (lf 132505178546321) (lf 3277119) (lf 581639)) (node (lf 6509830161) (lf 140202833862871) (lf 3506557) (lf 6509830161)) (node (lf 132503030849709) (lf 132507057873069) (lf 131952670539816) (lf 132503030849709)) (node (lf 175926223028272) (lf 1711436586065690716) (lf 13422420040) (lf 175926223028272))) (node (node (lf 1302673) (lf 122060287959190) (lf 3342667) (lf 1302673)) (node (lf 2751766563) (lf 8302034753247350751392) (lf 12885426183) (lf 2751766563)) (node (lf 12953510041) (lf 140203907735783) (lf 17047060606) (lf 12953510041)) (node (lf 98530627489893313900199942) (lf 140203773386943) (lf 16643981391) (lf 98530627489893313900199942))) (node (node (lf 1237015) (lf 136904298930377) (lf 3424613) (lf 1237015)) (node (lf 15637749897) (lf 1612353544697462822) (lf 16912539772) (lf 15637749897)) (node (lf 104466222637226) (lf 1085498367650955440) (lf 12482895930) (lf 104466222637226)) (node (lf 1695949) (lf 3514795) (lf 138552827412566) (lf 1695949))) (node (node (lf 4228128799) (lf 123709890978005) (lf 3359091) (lf 4228128799)) (node (lf 7449600047) (lf 7449976939) (lf 16107372656) (lf 7449600047)) (node (lf 11732417495893935505438) (lf 25233924214) (lf 123158187999296) (lf 11732417495893935505438)) (node (lf 647239) (lf 3522845) (lf 139654889193596) (lf 647239)))) (node (node (node (lf 1630343) (lf 1522266157846519874) (lf 3440961) (lf 1630343)) (node (lf 123708011454623) (lf 8265145767599913156766) (lf 3441023) (lf 123708011454623)) (node (lf 106114751766673) (lf 132507057627309) (lf 1491116) (lf 106114751766673)) (node (lf 869299194305052832) (lf 16980345020) (lf 136352864600136) (lf 869299194305052832))) (node (node (lf 1695903) (lf 119311441764505) (lf 3490135) (lf 1695903)) (node (lf 1368103) (lf 1013430876934635680) (lf 1105999) (lf 1368103)) (node (lf 16711606425) (lf 8855513644349823500462) (lf 1491023) (lf 16711606425)) (node (lf 1646665) (lf 140203706269886) (lf 17046683727) (lf 1646665))) (node (node (lf 118209782210711) (lf 104576584825608357357961242) (lf 3424615) (lf 118209782210711)) (node (lf 102815948431523) (lf 136905372803303) (lf 1409176) (lf 102815948431523)) (node (lf 139101174472891) (lf 1007699) (lf 123157785346106) (lf 139101174472891)) (node (lf 128657491869900) (lf 3326221) (lf 136354475212896) (lf 128657491869900))) (node (node (lf 6375596055) (lf 139103322218709) (lf 3424633) (lf 6375596055)) (node (lf 16040583343) (lf 1941739) (lf 11544100904) (lf 16040583343)) (node (lf 140200686117047) (lf 16712016089) (lf 138551351017536) (lf 140200686117047)) (node (lf 1695943) (lf 3522857) (lf 1695943) (lf 1695943))))) (node (node (node (node (lf 141841429446662) (lf 62128917192777) (lf 3391797) (lf 141841429446662)) (node (lf 14966579351) (lf 69825498701915) (lf 3187075) (lf 14966579351)) (node (lf 35737416572945) (lf 8389501035) (lf 109962437656616) (lf 35737416572945)) (node (lf 140200551866527) (lf 8389615675) (lf 14362001475) (lf 140200551866527))) (node (node (lf 1155085) (lf 14765695172) (lf 3178821) (lf 1155085)) (node (lf 1008911880453030032) (lf 1585320401457348640) (lf 11274616839) (lf 1008911880453030032)) (node (lf 483379) (lf 69826572574827) (lf 1736876) (lf 483379)) (node (lf 5167980613) (lf 69827243532351) (lf 14362001487) (lf 5167980613))) (node (node (lf 3288604689) (lf 136903762043033) (lf 3408225) (lf 3288604689)) (node (lf 6715398561535624495238) (lf 23891640388) (lf 15033171975) (lf 6715398561535624495238)) (node (lf 105565331456152) (lf 1657386792662171696) (lf 15436529766) (lf 105565331456152)) (node (lf 119310502125765) (lf 3227907) (lf 16107864176) (lf 119310502125765))) (node (node (lf 12483543195) (lf 68725987057755) (lf 3211631) (lf 12483543195)) (node (lf 3288719403) (lf 136905372803273) (lf 13423018056) (lf 3288719403)) (node (lf 35738356244527) (lf 8121147495) (lf 139650460008506) (lf 35738356244527)) (node (lf 7315628109) (lf 3326223) (lf 138553901154406) (lf 7315628109)))) (node (node (node (lf 73735) (lf 132506252353741) (lf 3522869) (lf 73735)) (node (lf 6509830175) (lf 69825498701855) (lf 3416479) (lf 6509830175)) (node (lf 11215908654132681310224) (lf 8389501005) (lf 117659019165736) (lf 11215908654132681310224)) (node (lf 1581121) (lf 2072701) (lf 16643981379) (lf 1581121))) (node (node (lf 139271) (lf 12618104422856248573974) (lf 3162443) (lf 139271)) (node (lf 1368227) (lf 123710025212121) (lf 1491079) (lf 1368227)) (node (lf 12819292311) (lf 69826438291503) (lf 16107536496) (lf 12819292311)) (node (lf 14228750533) (lf 14093884496544902398014) (lf 15435874383) (lf 14228750533))) (node (node (lf 14027071633) (lf 136903762026697) (lf 3539297) (lf 14027071633)) (node (lf 1333088032240467976) (lf 1892455) (lf 16643981319) (lf 1333088032240467976)) (node (lf 11584834533905444192282) (lf 1085498367919587536) (lf 17047142526) (lf 11584834533905444192282)) (node (lf 7969930299079227113608) (lf 3350935) (lf 123159664394326) (lf 7969930299079227113608))) (node (node (lf 1279072873855795212) (lf 6510321741) (lf 3457393) (lf 1279072873855795212)) (node (lf 7449468971) (lf 1117024664621465768) (lf 14362542166) (lf 7449468971)) (node (lf 69823350956063) (lf 7986798679) (lf 13893107776) (lf 69823350956063)) (node (lf 15906611405) (lf 3195163) (lf 139654083887216) (lf 15906611405)))) (node (node (node (lf 1122439) (lf 132506252353681) (lf 3350935) (lf 1122439)) (node (lf 6510092321) (lf 140202833862815) (lf 3539325) (lf 6510092321)) (node (lf 106114751783081) (lf 139104127639725) (lf 136350717116456) (lf 106114751783081)) (node (lf 175926223028256) (lf 208915598770268) (lf 13893173320) (lf 175926223028256))) (node (node (lf 1433745) (lf 118761685827734) (lf 3178833) (lf 1433745)) (node (lf 303139) (lf 1013431976714764448) (lf 12886007872) (lf 303139)) (node (lf 16711688375) (lf 140203907735727) (lf 12483739706) (lf 16711688375)) (node (lf 963883583378350214) (lf 17114710238) (lf 16644694136) (lf 963883583378350214))) (node (node (lf 152834129715206) (lf 123709622395033) (lf 3457381) (lf 152834129715206)) (node (lf 1400875) (lf 131407277777095) (lf 17046683655) (lf 1400875)) (node (lf 104466222637210) (lf 1085497268139327664) (lf 13893058618) (lf 104466222637210)) (node (lf 1794255) (lf 3547567) (lf 139652339056726) (lf 1794255))) (node (node (lf 6375612447) (lf 139103322218715) (lf 3252619) (lf 6375612447)) (node (lf 12819243183) (lf 7449960491) (lf 16644243576) (lf 12819243183)) (node (lf 11732696719070832476190) (lf 25233924214) (lf 126456722931776) (lf 11732696719070832476190)) (node (lf 778319) (lf 3309863) (lf 778319) (lf 778319)))) (node (node (node (lf 40134926016521) (lf 120960776315076) (lf 3473729) (lf 40134926016521)) (node (lf 123705863905425) (lf 9371954918371161129118) (lf 3506559) (lf 123705863905425)) (node (lf 132504104607917) (lf 139104127393965) (lf 12886310976) (lf 132504104607917)) (node (lf 565315) (lf 139104060407996) (lf 138551887888456) (lf 565315))) (node (node (lf 1695919) (lf 136904298930391) (lf 3539287) (lf 1695919)) (node (lf 56627600613411) (lf 1925351) (lf 1695879) (lf 56627600613411)) (node (lf 12953395353) (lf 1974385) (lf 1695926) (lf 12953395353)) (node (lf 44535120453701) (lf 140203706269886) (lf 17047347326) (lf 44535120453701))) (node (node (lf 819742003801809030) (lf 14967087323) (lf 3506535) (lf 819742003801809030)) (node (lf 129205167038635) (lf 132506789404873) (lf 1491096) (lf 129205167038635)) (node (lf 139100906021037) (lf 1007667) (lf 126456320278586) (lf 139100906021037)) (node (lf 6241787981) (lf 3162383) (lf 138553498501216) (lf 6241787981))) (node (node (lf 6375858207) (lf 139103322218701) (lf 3449251) (lf 6375858207)) (node (lf 1450033) (lf 15906726059) (lf 12215189544) (lf 1450033)) (node (lf 105015911309487) (lf 16712007896) (lf 139650862661696) (lf 105015911309487)) (node (lf 1827023) (lf 3309867) (lf 1827023) (lf 1827023))))) (node (node (node (node (lf 1335431) (lf 53331750363153) (lf 3424565) (lf 1335431)) (node (lf 14966841503) (lf 53332690034719) (lf 3219847) (lf 14966841503)) (node (lf 62126769446953) (lf 8389533805) (lf 11274936360) (lf 62126769446953)) (node (lf 140200551833775) (lf 8523833451) (lf 15033172035) (lf 140200551833775))) (node (node (lf 5167521805) (lf 1761367) (lf 3211591) (lf 5167521805)) (node (lf 2617548835) (lf 12986944728738600452128) (lf 11275395112) (lf 2617548835)) (node (lf 417827) (lf 69826572574823) (lf 14362706006) (lf 417827)) (node (lf 1459208065542299714) (lf 69826975227967) (lf 14362992726) (lf 1459208065542299714))) (node (node (lf 5436219409) (lf 123709622493385) (lf 3440993) (lf 5436219409)) (node (lf 8486285992611741450374) (lf 23891640356) (lf 15033491552) (lf 8486285992611741450374)) (node (lf 136352328122520) (lf 1657386792661942320) (lf 16107618416) (lf 136352328122520)) (node (lf 110514274869385) (lf 3252619) (lf 16644735096) (lf 110514274869385))) (node (node (lf 14631026843) (lf 6510321755) (lf 3285391) (lf 14631026843)) (node (lf 3288719399) (lf 136905372803241) (lf 1245263) (lf 3288719399)) (node (lf 35738356244511) (lf 8121147479) (lf 12885450816) (lf 35738356244511)) (node (lf 15906513101) (lf 3211543) (lf 139653412798566) (lf 15906513101)))) (node (node (node (lf 188423) (lf 132505178579089) (lf 3359035) (lf 188423)) (node (lf 53330676293663) (lf 52232909938719) (lf 3441021) (lf 53330676293663)) (node (lf 11216124826914795094032) (lf 13429788193594314408012) (lf 123156577386536) (lf 11216124826914795094032)) (node (lf 35738356162593) (lf 208915598884972) (lf 16912449603) (lf 35738356162593))) (node (node (lf 9961593105864873607174) (lf 122060287959238) (lf 3195211) (lf 9961593105864873607174)) (node (lf 1400995) (lf 123710025212113) (lf 12482723847) (lf 1400995)) (node (lf 104465886920854) (lf 110620845065368920025317422) (lf 16644407416) (lf 104465886920854)) (node (lf 1630279) (lf 14093884496544365527102) (lf 15436734566) (lf 1630279))) (node (node (lf 14027202705) (lf 119311307448473) (lf 3375461) (lf 14027202705)) (node (lf 1333091880732508168) (lf 1612353545167495238) (lf 16644104312) (lf 1333091880732508168)) (node (lf 11585104751532957909034) (lf 1085498367919587504) (lf 105565599039546) (lf 11585104751532957909034)) (node (lf 8560262142083443753096) (lf 3416479) (lf 126458199326806) (lf 8560262142083443753096))) (node (node (lf 2214846491) (lf 8389402717) (lf 3482023) (lf 2214846491)) (node (lf 4228243495) (lf 1117020816129196200) (lf 15033630816) (lf 4228243495)) (node (lf 69823216705583) (lf 2039929) (lf 14228652096) (lf 69823216705583)) (node (lf 1695823) (lf 3277083) (lf 138555109113976) (lf 1695823)))) (node (node (node (lf 1237127) (lf 8265082710607389065360) (lf 3375425) (lf 1237127)) (node (lf 53330676293649) (lf 140202699612375) (lf 3359103) (lf 53330676293649)) (node (lf 132503030849705) (lf 139104396091597) (lf 138549740404776) (lf 132503030849705)) (node (lf 1441187619047604256) (lf 16980476124) (lf 14228717640) (lf 1441187619047604256))) (node (node (lf 1302663) (lf 123709622509781) (lf 3227987) (lf 1302663)) (node (lf 335909) (lf 1013431976714698912) (lf 1105987) (lf 335909)) (node (lf 12282306713) (lf 140203773485231) (lf 12886392896) (lf 12282306713)) (node (lf 1035941177416278150) (lf 17114710206) (lf 16912449615) (lf 1035941177416278150))) (node (node (lf 100615985504407) (lf 136904298930329) (lf 3539301) (lf 100615985504407)) (node (lf 1342130966160039970) (lf 15503777959) (lf 17046757502) (lf 1342130966160039970)) (node (lf 104466155389082) (lf 1007735) (lf 14228602938) (lf 104466155389082)) (node (lf 1925327) (lf 3293449) (lf 126458870415456) (lf 1925327))) (node (node (lf 4228112411) (lf 139103053766869) (lf 3375481) (lf 4228112411)) (node (lf 11745452199) (lf 13355992209000642732074) (lf 16912679036) (lf 11745452199)) (node (lf 106115691405495) (lf 25233924214) (lf 131954281152576) (lf 106115691405495)) (node (lf 909391) (lf 3375401) (lf 909391) (lf 909391)))) (node (node (node (lf 1188972292932182022) (lf 120960776315076) (lf 3506497) (lf 1188972292932182022)) (node (lf 123708011454617) (lf 9371950412022486253726) (lf 3539327) (lf 123708011454617)) (node (lf 132503030833297) (lf 1080994218401956012) (lf 1409091) (lf 132503030833297)) (node (lf 581699) (lf 139104060407996) (lf 139651399532616) (lf 581699))) (node (node (lf 927837191354318982) (lf 123709622509721) (lf 3359067) (lf 927837191354318982)) (node (lf 56628003282983) (lf 1892515) (lf 1736711) (lf 56628003282983)) (node (lf 16711688361) (lf 62129856716849) (lf 1736886) (lf 16711688361)) (node (lf 40136939708425) (lf 3162371) (lf 14363033686) (lf 40136939708425))) (node (node (lf 963857191877664902) (lf 14967070875) (lf 3539303) (lf 963857191877664902)) (node (lf 1053937981860438178) (lf 132506789404841) (lf 12483493946) (lf 1053937981860438178)) (node (lf 139101174472877) (lf 679987) (lf 131953878499386) (lf 139101174472877)) (node (lf 5436448781) (lf 3211535) (lf 139653010145376) (lf 5436448781))) (node (node (lf 12819112095) (lf 139103053717709) (lf 3473785) (lf 12819112095)) (node (lf 35737416622121) (lf 1941613) (lf 102265856147496) (lf 35737416622121)) (node (lf 105015911309471) (lf 8523849851) (lf 13422362691) (lf 105015911309471)) (node (lf 1958095) (lf 3178801) (lf 1958095) (lf 1958095))))) (node (node (node (node (lf 1327238) (lf 62128917192721) (lf 3473717) (lf 1327238)) (node (lf 1318945) (lf 69825498701911) (lf 3375485) (lf 1318945)) (node (lf 62125695639569) (lf 7584194637) (lf 13892911144) (lf 62125695639569)) (node (lf 140200551833759) (lf 8523833435) (lf 15435874371) (lf 140200551833759))) (node (node (lf 147339658526733) (lf 12618104422856248672326) (lf 3342663) (lf 147339658526733)) (node (lf 2885984291) (lf 1585320401457250336) (lf 1409031) (lf 2885984291)) (node (lf 20669939748) (lf 69826572574767) (lf 15033794656) (lf 20669939748)) (node (lf 117111747322053) (lf 14093884496544902529118) (lf 15033172047) (lf 117111747322053))) (node (node (lf 11879456905) (lf 136904298930389) (lf 3490145) (lf 11879456905)) (node (lf 1384489) (lf 23891312676) (lf 15435874311) (lf 1384489)) (node (lf 1531963) (lf 1657386792527724592) (lf 16644489336) (lf 1531963)) (node (lf 128107132035271) (lf 3293443) (lf 16913170556) (lf 128107132035271))) (node (node (lf 119859250970779) (lf 8389369947) (lf 3408241) (lf 119859250970779)) (node (lf 4228259887) (lf 132506789159081) (lf 1695896) (lf 4228259887)) (node (lf 69823350956091) (lf 8523800679) (lf 109964048269376) (lf 69823350956091)) (node (lf 14832738501) (lf 3227927) (lf 136355548954736) (lf 14832738501)))) (node (node (node (lf 319495) (lf 132506252353737) (lf 3244351) (lf 319495)) (node (lf 4362346513) (lf 140202833862875) (lf 3473789) (lf 4362346513)) (node (lf 106114751783085) (lf 139104396091627) (lf 126455112319016) (lf 106114751783085)) (node (lf 1441187619047604256) (lf 208915598884956) (lf 17046683715) (lf 1441187619047604256))) (node (node (lf 1187975) (lf 999917878962077846) (lf 3244363) (lf 1187975)) (node (lf 1351717) (lf 1013431976714764496) (lf 12483354682) (lf 1351717)) (node (lf 12953510057) (lf 140203907735787) (lf 16912842876) (lf 12953510057)) (node (lf 56630687899719) (lf 14093884494345342271550) (lf 16107823216) (lf 56630687899719))) (node (node (lf 7674638256168252833928) (lf 136903762026649) (lf 3391845) (lf 7674638256168252833928)) (node (lf 1333091880732491784) (lf 1612353545167495206) (lf 16912449543) (lf 1333091880732491784)) (node (lf 11585104751532957909018) (lf 1085498367919390896) (lf 12482797626) (lf 11585104751532957909018)) (node (lf 12175328519692063703106) (lf 3449251) (lf 136353804124246) (lf 12175328519692063703106))) (node (node (lf 2214846487) (lf 8389369933) (lf 3539313) (lf 2214846487)) (node (lf 7449468967) (lf 1925227) (lf 15436284006) (lf 7449468967)) (node (lf 69823216705567) (lf 25233924214) (lf 117660629778496) (lf 69823216705567)) (node (lf 663631) (lf 3490077) (lf 139654620758136) (lf 663631)))) (node (node (node (lf 1368199) (lf 6107619411) (lf 3408193) (lf 1368199)) (node (lf 123705863954585) (lf 140202699579551) (lf 3383707) (lf 123705863954585)) (node (lf 132503030833321) (lf 139104396091565) (lf 139649252048936) (lf 132503030833321)) (node (lf 175926222913568) (lf 16980476092) (lf 123158724870216) (lf 175926222913568))) (node (node (lf 1433735) (lf 136903762043093) (lf 3359063) (lf 1433735)) (node (lf 95119098552483) (lf 1013431976446263456) (lf 1695751) (lf 95119098552483)) (node (lf 16711606441) (lf 140203773452463) (lf 1491011) (lf 16711606441)) (node (lf 1035945575865442438) (lf 17114579134) (lf 16913129596) (lf 1035945575865442438))) (node (node (lf 118209782161559) (lf 136903761928345) (lf 3359079) (lf 118209782161559)) (node (lf 102816082665643) (lf 1071984270166769830) (lf 11275534376) (lf 102816082665643)) (node (lf 106115557187757) (lf 974899) (lf 117660227125306) (lf 106115557187757)) (node (lf 1925339) (lf 3178765) (lf 131956428636256) (lf 1925339))) (node (node (lf 4228112407) (lf 123709890928845) (lf 3408249) (lf 4228112407)) (node (lf 12819226791) (lf 16040960235) (lf 17046896766) (lf 12819226791)) (node (lf 140200686117051) (lf 3080313) (lf 136352327729216) (lf 140200686117051)) (node (lf 1712335) (lf 3424553) (lf 1712335) (lf 1712335)))) (node (node (node (lf 110511187435657) (lf 14765719765) (lf 3522881) (lf 110511187435657)) (node (lf 123708011454609) (lf 1843297) (lf 1245191) (lf 123708011454609)) (node (lf 106114751733905) (lf 1957999) (lf 1409103) (lf 106114751733905)) (node (lf 680003) (lf 139104060407996) (lf 1736783) (lf 680003))) (node (node (lf 2214731785) (lf 136903762043081) (lf 3318163) (lf 2214731785)) (node (lf 10846892702916925472774) (lf 1925283) (lf 1736839) (lf 10846892702916925472774)) (node (lf 16711688345) (lf 62129722499121) (lf 14362787926) (lf 16711688345)) (node (lf 1477224663142154308) (lf 3187075) (lf 15034122336) (lf 1477224663142154308))) (node (node (lf 972865490711134344) (lf 122060556427418) (lf 3359083) (lf 972865490711134344)) (node (lf 8707709976289488486564) (lf 136904835915977) (lf 12886147136) (lf 8707709976289488486564)) (node (lf 105565801365676) (lf 1666398940255895602) (lf 136351925076026) (lf 105565801365676)) (node (lf 6241755205) (lf 3244303) (lf 131956831289446) (lf 6241755205))) (node (node (lf 14966595743) (lf 1826911) (lf 3506553) (lf 14966595743)) (node (lf 62125695688745) (lf 7584194667) (lf 105564391079976) (lf 62125695688745)) (node (lf 140200551866551) (lf 8389615723) (lf 1695811) (lf 140200551866551)) (node (lf 1712209) (lf 3326257) (lf 1712209) (lf 1712209))))))
set_option maxRecDepth 524288 in
private def p2296008 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x102c33346e58d5a049a371c317063616bc0ec46e1820a146a32bc3470cae081c1ee46df8246053a36ec4810c12064236dc103032d1b660f781f3054d0f3e08283ce8daf03f40b181908dab067c196416f87120a2c0b74657868e0d0c10086568da70e240b6832707511b4628381d88d73059c35c46cf82ce1afc21381928d9b0c941b383a685ff0bfc162416f82de0eaa365c2bd0c7d1b2631e81268d8f058418f83b48d8b15ac0ec46c3872a1b0617e86bb816a0b12219c6bb04650efe0b4816b078d082610483bf08651afe1c4816709a11af629d81d88d77016414d822c8d730e2426246b783420b1a333c6ad0c15195e19183ee89a30da432b44c586ce0c941d444bf82ba0e7a25dc28305161882250c5210cce14aa24bc23b06f508fe16f823f06f5121627783fb857a112206ac2010c41000e00183fb01a9108615e842089070b641bd44738b0a169c26183c488db04941e1446b898a001a22fc4d1000d11262508006887f12ac003443d897e001a21cc4a5000d10d625c80068843006400341b783f206da0d9c1f9036506d60fc81b4882712ec00341b183e206740d843ff88260ffa1ecc41307b1000e21f800287ab10fc1ea421988e608621f3c47307cd0fbe24283ee878312141e0402d890600b21fcc42107f110a6224843887bf112421443db88da11aa17ac49705e9096624b825885eb117c17a4259887a096210cc435043100b61ed802c878f0f7c0164003878e000a0e7c1f5039d02fe00780be80a700340294219833e0862104c1ef041106960cd81a4803b002c00e41b1802206c235ac17f077519de0fd8676842b07dc10a405d802a017202dc01500b5031600b80c4867307f419c40c3802e030a14dc1fb05350a760fd829c853307ec14c42b183f607dc15843e187c200b2315c5bb081b05e41dd43c18782000a158c2b10b510fc624b840c809301241f84463851e0eda216c23d0c550d7e08e811100790cb624b835e839f073c196842d090a118a359c25b076d1ac600a80170259115e24b8457059910162a984048d5f0cbc1da439186fa0e4421546ad816a135a1c8c5fb07211aae15081bb044d1aa60fd81f7056d1a9e2fd838e88cb0c9416743e188ca0f8216dc2db06620d42319c4970c651a961978311069d1a8e06d81508d430c142fe41c983fa07e416b41ad835a0722050c37d014107260d081c88d3f005c00c82d6823f0a441164113823e044a34ec185030e00f22fec5fd07251a6e10183468d3312341c7469786fa0d84257c5fd071d1016257803c81431014050838e8d2b085c14082268d270df41d543bd89060ef400142e984ae0ba401081cc8d230c541ca43f58c320fd2347c3830d1b09b41c744318862073a345c2f706a1191e171825106f5191605a80ce88f30c1433c837687fb191423c411988a60b12087c119021e00f2085c10b07fa00b2229c64708a50f761ee802c8d1306bc166467d8cfa0dd2343c2df06f51a16104802d0866120c1ed461381260f3a227c36f089e0b1223dc613019d0fde23d83f6879f0f3c1bb46138c260fda217c42f039d1a0e08281968bef0ddc2fb860a8d030d8c1ba467f86ee19f62fb8126886f09d41114411892e10da0a9c17502a505ce016817307c21194208467b860a17fa33cc5fb071919de03f8049007919d6197830f069519ce14783b28ce3021c0c94115822a00f2337c2bd000d19b60bc864c8cd70c3c3334669842200f2333c31503b110ae1b08370877f0efc21581ce875f0424103834681470df41c640a188f61232018c0a10062028a0dfc2f1058501060e08041037d0eb61d78355075919961c4814c8cc70d5c1ad83aa8cc30b1c32fc60f024d036606c81508cbb0ca41d3417b86b60e3a06bc0d702f5196e130822287df10b40e7417b82f605421e8c3d107dd060e0c081830079196614883b68caf0a1c1d5465585c60dea320c3170c81194e0ae83988357079c0d5439f862e0e7a328c36506e5193e0f481e70729193619883b4879f11e41e78419032d192e20f81968c930e0c1c7464788da123a2fcc17907690fc6079807d00790f4e1e983f0889f17e42274113822600f2245c48b089d191615483cf0889190e18b83968c570a44118441f8c56107a320c15d072d0fae24283ea8c7f133400343cd858e0f34227463d8806105a31dc257049a1712259c20f057111462598006810311ec22840658102019231cc1e70351188601681cf07ba1214216449584f2087a244c621032d111e224844688870a8c244848b0885119e30f8466884f109c24a445988f6116231bc497092918d623d84788c67115c16746318c3211d2238c2fd072d109e24b841488170f4c205435f88e20d7a1f1c427079700b41e583e2879b0f3423b83708c5f09b4151462d881618ae1ba83d3090118a604981928c4f048c312c0b5024d188e301848c8c43105c30fc48b0911187604986168c37113430cc49708ad185e1ba8615832611e4309c47b08310f16001802d078212141ee43c380060f141e14611824e0b14307c4070c1b11b4229460b8246049a304c3d3083d00ce01880330311181e00181cf078611cc217460584f20e52301c3cf080918061c1838c8793000c1e583c88bff0e342fec3710bf712242fcc48b08ed17de23b84038916100a2fac02d021a0ff61ed848307f917ce13282810545) (q (ReplayFast.packedGroup 6 0x168423a847f01621adc31b844707821694369816f07ba0a1c1038091054d037636e856b0cf209242d0403b8dba15ac2db803b03aa05d40ac815101ba1b742b585b702ea056420946dd8b6e1b740ea81d303a205841dd85bb02ce1d543b881d503a607440b386a70ea91b762d785b308a6041436e83768ee3104c290476f860a114a3b5c123029d0eee0fd81fd07751da613383c3085d1c960fd81fd0ec91a9e0ad852088a7114c2d7c4e7027214ea229c5af0b6e1a9c22986050b411a9e2d985af0ed21a9c290441381b2104a353c5b703aa074c0e8874d0b520dbc23a83f10c6e1204304840b0e8216ec392875502b61a9a392c57f096e07b4091816f0c16059c1c4819101c6064a353c453072d16be3b485b30d4e1d341b8848108ee1824205861f0b5e16ec051826703c615fc25b81ed0ed6049c23687248ed7078c2bf84b703da0c0c397c0b30c0d1a9e39783550d4d1cbe1b884770c3e1dac1c745af88a616bc0fb81fb03fa0d3c1dc80fb0e5d1db624086090c511a5e13686968d4f1a9c1bb47698ad616bc0fb845303fa0d3c08d85208e9b0d843af440d83f607f420646a986c6113a33cc09d0d51114e29086790b5e074c371874d05fa114a065c0b50195114e229875e8ec7059c0c946798a0e19e42d981370a7519e62d7852103a61b8c3a685070ed214ec17e86b50ec619e42d646b583a607540fd81d103fa0e0c1be87550d6a16ea3b5c37d0ebd1da6283876b06e60d8c3b4476b88ee187c2d7852103a61b8c3a682fd0ed6028c2dd476b88ee187c0e981d503f607440fe838d07061d943aa47698b5a1d9e060853a8ecb1ad429d476385ba072206ec0ad01b91d8613685a88c1f02d435d860f0c15197e05a865f0d7519e633c86808ebf07f40fd8759876616ea383c7070bca10ac2f047078d020c942f7445388a61aea17ac32505e912ee3838396875709d413e86bc820f065c0c98127020611b41df40ff820e03fc25d40f1875603c41d3405b846e016c39487588ebb0afc21f42fb85f605423adc30b04d20e4a1e1c0b107851d6624181b48e9b0c6418886ee888b09d41ca41ef850e111206ac1ef01a90a0610b82808e871b643a1474b83361d32191c3690e950a360fa832283e707cc14644bb83e612ea0d2c19b03491bf600c86fc89431284371c3130dc51d5e29081d88eab154c0ec46ff8b6607620dbc019036d06d600c81b48abf1bfc2af46f386260e5a1e2c6f3024d0cfe05881030789035619f80d488af06bc22b47538d9617820d9c01903651d461928458840b081404a82a88e9f0814153474d8346181a3a5c28709a20d64113463982fe0ed2233c3b50766021414c44658c72088219ec36702d20cac1d442f5860a119a0c6c36708c9035606a833d05e9038e04a818d029a029c07183c48e9308d424a474781020b12221c26d08851d161be868c88b306bc1b4828708b119ae2d9866a8e8307f40fd83b28967091425946f186fe1bc239ec67f06ae113a132c26505060a8a395c20305411ade02b82390465099e133872a8d57049c1ad812502f60f0c1c6826704de1c9232dc2fd0c0903a607484dc8bf3099414182a085030a043554423865e17e21dec6b7043506961de8423034917ee1828561885617ec05140e981d21534098853281d315843a084ad0a9e1cf424084770816122c09382c7024a06841e1855509ba1cf423f844708ee187c2408609095a154407485590126064c32d874381ce0aa4151804500f60f1a2b0c7410dfe157c30985590e7a120423b840b0916187c09382c70342155426e80e984920874130827902f61582072c0e901ca0b3a3a0c0b509fa137409a85328e7f02cc1e042c9816a0b22334c2db0e7619a239ec6ff06ee157a39dc331076602141da4739822e0d3239bc237043d114e22980a28e6b06bc115471f84c21c7a399c41104551cc616c80c281ef0c1416140c38662193416b82bd01ee030a02dc23700b51cbe0b081908e5b098c395c381071d1c5608187148e53092c32a472789160c1435d4725860610ba391c0b501911c860b4816b0c411c7e0d082228e3b06bc1b582d0864f0c041bf838c86470c9c19186208887110c1c7471b85c20b5a38cc3e700a512661b384988e2f0da419286888caf0684161422d84060a9a02dc23300b608b2041c31b0739016e041805a89330c941664445883211142348499032a0eb4268808d012a0c9c19183870c42195c06a81e305411c4e1c287128e2b02540cb4713870e1882388c275043d1c3e1c383a681ab081c06a46ff8dfe1372226c45708991c3610183448e1709d41cc470984961a1a383c1eb07311c1604981968e0709841cc4459859a116c22c84290932089c1ac86228e0302d4163433981f20ce237fc1390a65193e13c83988c7318e410f41a98c9e06a223dc47b032d117e0468192884b08dc11641b1884a06c2090c0d908bd045609081148dfb0dec16c82e303690f8e16782cd017a0f8c0d840a5814a0b3a146c42f051a0f1a244c48907251bee19a83b488cf028c23383428c470da414383a686830e342338340829f0c1405a838d0c46049a03cc2fd0bfd01be0378079054501b60b2819300da053a37cc32f07651bde07e816903211bd607886208de702c41e046f186060e32377c5b703b11bb605a85f68dd704140c846e98b420762373c3770902) (ReplayFast.packedGroup 6 0x684110853c8297047c29340d389b6034c127853c81a713ec0fe814b03661cc415d854501a60d5c05a8127080e14f430682c505fa063e1ca8445068d052e34381fc81a7034c2a440d581aa13cc09a80d509e602840a58057031e07b42f682e90a2507b628983570cbe0bf427984cd0b8a08e4222821f04fa001c0e3c2bf0dfd01361a5804d0699063e21685d882970354365835481ab04dc06a411f8626076206ac0a101aa052c0f6823b05220d5c24b81390cb2135c26f811f02c21bf40da81c709e20adc08286ad010e049c31e818e83db08ec148849707660b4c08f414b854a028406a813902960b7c0f6414b82721ab40a542df85b2191c0d9812882970d5c09384070c1a0b1432d84e881ab052c1b482a50272135c27686ad01aa13c427482370501035608280d4854b04e4275836b09dd052e1b480a102960b6416f82a48297052c1bd81390745052e1b4814b05be0b6405082a582720a921d2c3570cc10a961ab84d709da13c435684e3024e041410182a48297052c1b4c13909bd038e04680e2803f007c01e414b829602821afc1050e1907b626b835f09e9052e09c814b09e20cc432681290e761a7c0c281b3007a07b408e84d8829704e427684d706f60d5c082814b09c6080c15286e48297092c27440a18142053c2a583670a85035604980d48143028409b80e5826a13ca050c14b0bde13cc28983690b9e039411e83a50bda02d40508261043e17121d2c5c50bde0da43a485ce81cb052c2f785130bb203942f680b504da0282072c14b0bde0da42e783670bc2144c2798357016a049c203860d01ca08e42e240e5858e06842e2821b04ea09f4072423f8ae60af4228414b847e04e426b84f709ea0da4275814b09d108fe11f813909ee0da4275874909d10d7e06984f0847f04e427b835f06d213ac11f8483074708dc274423f86be13dc1b484eb047e138c26f84ed09ae0d5c27881050d5a049c203860307b6106438683a50dd50d7e27b836709dd042e08585d486ab0d541b183650b990d562e7836b0bc1088e18f86388387087c0e18222868f09f40ec434182fe04b2190c1a703b10c76182873c86130ddc393847686030d5c17042f58a1e0af421c42e986ae02d40938603091a044a170c0b50cfd0a5e0ed83b7076a0a5c199803c856b04ac11942b184fa1b120fec1fd0a85052e1aa8357016a049c0a58736854b101c30183db08320d14363819082b309e40ac41298c9a0cc409482d685031ca423241fd86d614fa0fdc0b509f107e613082a483ef1d0c0c9411386aa1a3201cc039022507b601c8668822b00e408a410f8072043a0ecc03903b1012601c804883b700e434e41838072060a0eac03906bd00f601c803c83a70bf432f41d18d62001a0e4c15b0a5906a613a827d0dfd05660d4821a829f0af421f40a186ae0284093414b8c06098434c410b857a11aa072c2bb0dfd03561ab86c9032d034e1aa8357029d01b615181db054d00ee2f6852d073e179a01cc03900da16cc3af8367007501b63a68039807216bc036406782b60e7201cc45300ce15ac23f84470902182423a80390b6e15fc25b81fb03fa1684085816101ca154c0a5826104f216a40498197020214840ad83b90b7605ac0a882a90546099406983a301a9054e0ad8396829703942a980390b6e052c353839c829703942a98453007216dc19d81d503a20c740ad839881cb042c0b0806701ca15aa085c5a109021824033856b007216dc0c980870126139c2d4824904f20ac2072c167077616ea040c0a70295019e29d812f00cd00e601c80810b7501b61b885b28073114c0ac8039007701b42d6403983f607f43ac8453060a00ec01c84b703da0df40518367064a0bd424383410c3218dc02280e50d9a131403d810a810300ec2b5840d0a7501b603381f903fa1d9c38d40678072141a01dc4530392154c1c1803b0b5a14ec0a984790b6500ee0e485530706114c182838d091a18d401d86810b6500ee22981c90aa60e0c182838d0926182403381fb03fa01b42d483b900760584338406d89ce114c0e4855307060c141c6848f07b60ebc246808105860684249848707e2048c304806d0922111c20880390a0e15fc25b81f903da07dc0fd82e90b26080c0d185a1068e0d04212824f02020c842d2821d0c420dac130828080cf07242a985bb02ce019a0e4c7250a7616ec22980390a0e0c142b081370b6505662fd85b282a700e428380c105c20722033c53b0b76114c182837d08a600e428381f903fa028c2438637098a16b4060871b0ac216ca01dc1f703f60adc12a84e6807314ec22980390ad6041401d86b50b5e16cc0e981d503ee07ec0e881530eaa019c1b8848108ee182430f8197071e021c13082b50ec1054e01d86b50ed6114a01cc03b0d6a00e42d785b303f607f40ac81530aa60c041b0862a8603048c22985af0b6600ec1b885ff090211dc18483010816187c09380b1007615fc25b81ed04ce181a0acc52108a616bc2d9803b0afe12dc0f681570aa6048c0ac830906021d341b8848108ee102c30f8769024d05662d785b300761d342ff40dd861209bc1c9406783f607f41b080dc8073074c01c806702b21dbc01d41598b5e16cc01d81fb03fa158406ec7650b7500ee29d84e70e8216ec01d855301ba16a42d785b306c2114c2bf84b703f207b4091836f0cfa))) (q (ReplayFast.packedGroup 6 0x69c12d8007057e1b42028c045054d007e00f805700a21a0423f84470902102c23a86370822073c0a88287001a08ac11481f106b2085c31183290482024c054c06d085d007e34084770c3e12042058609003e024c0c9819702061d142da858d099e09041df401f80761a0424086090816035c083847508220b2c0e78287001a02a40b0801e820f149431484a70a3e1474143809302d61b6c20340d78596041c0ad80d7015205840be8233036a004c338805e832b040c1e340a982b602a2029c2db0ec500ee09a803a804b024c14381af004a127424d86090852111c0c9838d04560f140df402581260a1c0d7819504561a54113832306b205ac0b4862300a60ca41f283e907d60fbc1f0806104d60094036806b07a6112a0cac093050e10ec20886090882064c1c68265078a01b40b486210e260ca4311415982d20114389865d0c41038e0918167071211d424083f10c12038c3b140f582c2187201dc0f5007615dc127856c807703d401d85d9049e16fa01dc0f5007605642f7824f0b9105660cf8243049e06540ac85c6833f17142f6823902b2173a01dc0f5007604e42f7403b81ea00ec289824f0a1100ee07a81bb0c76024c01d8243049e06542e085950ea2170c291831702a6067a01dc0930c7617142cc82390b9e0a1c01d819f8d9e157a01dc38b0a5a056c01d41958b9e093c2de40f581ea06542bd85710d2e15e20cac0f5037606542ee85d50b4e1614261850d0bb60df41b98475090218dc304840b067a0eea0cac0f503760dcc240847f0c12102c223819509a6163c28b85f1012609b4309824103ed06561cf8205049a0dcc23a8411047205440e7819503ea067c2d5419586e611d42088287001a1204304838d08fe111c34b8287032a166a102c6970b8d06fe38c83be833f11642c84151833a067c2c18287044d03d60dd80f50ad212c42bd85710ae60dcc23a847f082218dc22381510ade0a1c2b6824d0ace06bc22c83c50456089c195835909a201dc1f083e900a5054611c856c81eb0f0407a805700a206ec0a884d30b1e16e428b85e50ba60dcc30985c908ea120408180fd049a1044205859d048206bc1e382890455054607a805700a206ec0a8850f0a161424143824d0856140c23a81af0e65054607a8057037d03d61e081bb02a2134c2c785b90a2e17941b9847509021044304840b0126090432581930b92040c07e8239049a0f1c2e9859d051201dc39a40a9815203d20a8c1510376081428785050a02128c285850901260a1c215824d090211fc2818609088e0f1422c838d032617cc03683290de908160a881bf837e073a0f7c06d086106fe1bb847508220a1c006801f02d611fc22380930c261b6408183bf080e0f9c0ce80530455007e14384750c6e104431a833f09a20c8c1d68385070e07c40df8093003d073e1bb84810816182426085a30b06024c309819304820eba006c00d002208aa0cac3c5080d007e0f8847f088e1204304819500da007c07e81af039d007e0ca806d054e040c10440138026007a0dfc10503dd05461bb84810c1208e40df820502a2056c29141518152058431440a9825a02a40a842058c52059c2aa41bf847210f207ac12d02a203d406241bb826a0b8410285690aca12c42bd84ff0ae20dcc23a848108ee11fc20886370816122c22382410ada08e4126856f0ace0a1c1e284070116099403682a7085e0e1431184d100ee08ac0dd81be880f0dcc240840b048211d431b83c301e20f1a1e2c0910e9d0f0e1b98481081611d4208835b06b20f1411483e500a508161708205078317742d38585098614341b984810c12102c37b83bb84820e943258193075f040c1df43a58112023c1e3424187860e8a00dc10300361912102c205049a09040dc82e10b920dcc23f8447090218241c685090dee16f42cf84bd050e024c32583cf00da0a9c0818684871b05ac22f433f8c6e10440ce83230b050816170833f06e6120423b847f0c12187c223838d09a616e428b859d0be2024c317826d0c26064c03d820501fa1a3c0b9438d86e612042058609071a0e7e34b8514871b1a5c049858d099e16d41ab433f871a0b841b984810c12102c1d2839f09a6163c2dc85170ac6182c31486d7067d0e7e1b984810c120e7a1d2c15b0a620dcc240840b0c12041c27c43a388da049a19fc61302ca0cfa1cfc0930ec603a21c6c2e1071a145c04985c9079e0ba4298839f0bd50e361b98481081618241c6839905d309d41744107894e147428f809303f6041a1c6c59f0b0212f4284809306af02d408343018b3e160425e855502460e240b387630c16038e071819085c304e43654159850e024c0ac42db8c7a182a0e0c1670c52109c35f403b8352107422382a3045a098401d41a98a5a17b40c9819702c2041435181a9007505661be844281430284020c363008213bc2a1813501420d8c020835705c2143a0a7c24902b1010616d814e803b0704020801c85b70fec09a838d07f60b6c1808508871b0fec050836505b604d4285435581b21122180c4210d6d0ba613e82bb03b10b7e13082a285b70c0405042a584220b6a050c2a509e60284169c1310a8d046608c838c854b02840fec13f01ab04cc26d40a1814203542a341ed85ba1ce2069c52d06320c4437f40a1814203540a084da8143035405084db01a613ec12180b5074a) (q (ReplayFast.packedGroup 6 0x99c03085fe80cb02b4032815483a3056c0e8422982b6054c1cc82750dc508960bf853c8443195c21b42178dc61284187852a841300f40ed8337076907460bf81d0840b048c29941e385f207620f0c26102f502a61cc80a9076d07461da83990d6612ec1cb82f703b10486090852e810f083408e808680cb097403240d981b2074421f41c9839214f20eec1350a210726274859f097a16040e481350a1107260368024838f04d428a41c18a0205f60cd870082d30afc31f414f838e18fa072c159073102a613f82de8087010c2fa408786320d4a030c30b0e4100960128061016a01ce048851280c300942a380e502d200940a7806101420e840c584f3000e01cc13c824902fa179c10784b3055e021c13f80a882d3059c2af802501420e840c584f3000e01cc0be85e7039205a20bec025029e144c03080a10742062c2798007049216c4265858b020a017c31f82bd090211bc22e845506760e842f0870705d612641a2817d058d053e039802500c202841d0818b09e6053c0034073804a151c03980e5804a0392039c0250a2617b41be85b10996162c02f8493093a028c1c7826703c6028437886ab0c06106437b80d70e42188434980730325035e08181dc8123070c27940618b8a0096048802501ae04e40c580a10742001c03084950a91024604881410049063609c85428123009409c84fb004a035c1d0818b0272018410f84a90a6e14e41be809081af009405dc1390a79018612a80a1000d014e172837a804b037c03080d709ea136c1fd80c70d5a070427680a109d21394270849f074213bc10282750126017c029845508ba11bc35d82c703c202ec278872909c606d4012843309d502ee192818d06be02ec0d24205843e13a20e0c49509d1035e03084e9043e0df427284e1093e02461308091071d01862748247046e092c27684eb09c6035c27a81c101421394270849f09ba009427782e900c20e6206bc4e9048e13b424f84e109ca035a008c011001e0b42009c0130395069e1b381a681b7056c06d41ff81420dc2066c00b001e128c08280cc83ef005402c803c83df04240eec08f032d073e27a81c5826a15220e1c1350a8d06fe18b815280771824205819103260424080803a837704dc2a241ad827215120cac4d702d704e427d416987320e5c139866a820f0c6c36240df8032135a06dc31301b6037a030c15b09b1006609b84da800f001c00c854a80a3182420581970482065201dc0890059006602880070a6a041c0a080070032152434b85468033041c0a080070a8e00640498617035a00ea00cc007003100b61ee83c70e7e0e8a00cc0930a8e14e429b84a906e6185c325848108fe00640b5816907a6111c1328703055201141f0802d07da0f5c030806b03ba009a0d6c15b0a3106a611785bc833f02dc21f4107800e150400381070a690546143872a820f001c27d8107000e067a083c00702a2041c10f875d0755007e049801e833f12a429b8539033d069e1928632833f035c2a4417d83fe06b20b8c76d085505be238844e82b309d41a34151800e14d400384fb000e041c1278547095214dc29c806d80da0dda083c0070a79014600385408087010c028403b82ce14ca003c1350272001c28b857b007617ba078c0f1024d00ee2ee85b90b1e134c04983730c960f3c01d848108fe03f42f586090816111c298819304821d0c1e3826104da05942f88563062e019a078c2c7058a04940834007826a001a071c63106dd02c61ad86108153064c20a84170c6e100c3318126800f04e400385d9085615c428684c30b0a169c036407784ea0ac2006c0770451001e0068007047d024602f8492801b00340038752801b003400382f48033120420580188077040c04a864a8033038c305400d800e10ac049803b08ea120423f84110c12102c2238091044a0a1c00681510db20062048c48108161824049819302c2024405485a30982160c00c40a980ae04b416a82328123102c30484c70b0e16ac00c4007800e15c42ec850d098616142d3806f8d0201b6240805f8c12102c00cc2410dee0e940c983af032d001e00384ff0aee15b400c86810902102c2a684750c6e05bc091838908fe111c25885650ad20b2c01d805f0ade0a1c3118329024e101c0588091079209940f74019828e001c27f85770ada12c42b28569059600ec02f856f050e1a0423f84470902102c23a863708220904207801901e2134431181710652022c13280a880330a1c1ac8385070e0f0c114842f04d601ba003c00700320b2c01d855f02ce171431484150c6e1afc02f85ce8033001c28984cb0b1616c400c805700d9006600385c50a26132c2c585b100760064036c06d0bda035e049874509261824205835680db001c2e285130076024c0368417083a122c22385cf01ae1712083c1e10349035e04982870546098410e81a10e0101b61c581c90351017e02b805e80330b2c02f4007800e01b402b86810902182400c406d800e0b2c01d868109021824036805f0033024c3b18551095a153c00c855680bf08cc0da8231043e088412d81c5053601fc02f406d8902102c304847507e20c0200fc6150d01001e00f85090946140428282cb007600642858057000d006604982870ca2192c23a848108fe18dc3048447071a064c153806d0be60562003c233003206d40e182310442) (ReplayFast.packedGroup 6 0xb2e07185f480a3038c02842c181c61c4a02fc0e300bd0af607183a48577038c3a542b981c61aaa15bc0e307c50ace07183be855f038c31042ad81c60fba155c0e308610aa607183ca854f038c1ee42a581c610ba14fc0e3078d05ce07181728537082c1264299852a13aa14bc2a504a10a4e108824c8523091c0ec428f84160844128404b84a6012c128428d842a1be213bc1fb04ed09ee107835284f30e6425d827784920762139c1e1073109c61b5837480630a7c0184255853e0a62003c2b7000d094e159800684a30abc003424d8572001a04dc09b000d027e04f8006812f025c00340998132001a124c273000d091e1388006813b02740034235846a001a11ec23d000d091612980068427084c003420f841e001a11dc2ad000d08ae149800684470a3c00342158522001a105c20b000d084613b800683f709ec00341f58556001a0f8c249000d078613c8006837b095400341918476001a0bac247000d052e1228006825302841b8847709161b0a071c0e302ea10d2085c251000d038e27280e30b6204e429c40e38142038c0f881f50599033e0f4822b06f5030e09480c2810311dc30f848108160842003c007021500ce1ba845708e9001e2a080070bb204e42764007806600d42cb814b0a1a06442eb85bf06da0d8c0a880b50d0211d424084770c320fe424586bb05fa150400380cf01f60d3418f82cd035e02042e54007829614340198597016a1a0423a8619090211dc24582c70a82102c305855906c606f427682cd0446001a019c4ed03f617640a5850d0b7e00cc126836306e211dc30f8481081602d41e681a1043a078409340078262001a108c0b50d5507ee0c885d70e5216fa0c8c14b0a1a0464019418981da1c8a0a5c18909d9047e197818e816f02a41d940a582e2047a019c0330a4d01be17d8158806716fc2ed803300de0564329857080df05542b840338b7e0a9c2ed80330bb2143403785d701420dc424086090816149c23b848b0dd6058431281230ab2056c35181590d82019a037c5d900de0bf418b81fb0e7901be2ec850d00de0a6c1ca406f898616142d3806f0a4e17741ca844502b20cbc2a08467052e04741a78211006a020635b84ec806716fc2ed8081051a149c18b81170066019c0ac80db016e11aa019c117062e062c1548395088a056413e86a5065e0d341738035042a119c27683b50d6e00ca040c5bf054e176c14685d901420dc424086090296020415880a50ab1020604080a582a6149a040c5d701420dc4240860903de102c23a86190ab2048c30582a9010205840b183b508e60c7c05240818902182415881ef08ea0fc40c88193020201a404084728563059404481928297176417e80a106e211dc2458527063608840a542a98316028400384ec831304d42a04183815205c4026c3b507660d340268085030603cc0ed8188854f0a9c27640e582ba055407242a782721502104c0d90a5500160028208851b00141464297800a0a5a01cc005007104560028114821f00140874049800a01220edc00503b5060e002818283ab00140ea42a5800a19da01ec0050079090e1b080248007090c00142098412000a14dc2e900050a36337800284d70a9400141ed83da000a12ec66d000504a609480028187030c00141e98e12000a0dbc64d000506d639d8002831b120c0014175857a000a060c0c1000505c616e800282a30b2c17640c58596031208fc2d7000502a6198800280db0b2c16040438576000a01bc2cb036d00d616581b4802f0b64001401583d207ac10d4009861e0e52002c01500121bb40028017095500be2058626802f129409a8448802b001425584cd02721122004c4ab006e00d40178405002a005c1a084d5000a04b40ba8451004a12d425c8009008604d403684a4808700142244003831a150c27781710086000c12e404382a213ba001c0430baa000c294815b04d607242f284bb0c8602a408f815284d7000c294815b0086193c2ea4171826a143a001c0030ab502a60eb81708007000c2f280430baa14a413580a906260c6c15440a9808602a42ea426b808617542948317015318142e04003804a059c1c481230142161c263837108ea12041f886370816000c3054043815213bc2a181310ae6010c2ef80a109de0dc4240860905361c120aac15d0de5054609c85e08117080c2fc8151050e09ac15383c501160a340aa834484cb04143824043808606362b984ef0262150a021c043015317840c684ee8087062c14f80a100860e8400384ee8087179427781ff08fe111c24082b1067616ac2c384c70e0a024c314816101ce02a42ad816500a20edc13f804281530ac4382862902c2024c0ff847f088e12042058587098e099428782410e8614a413685e302b602a2158c0a1083d0aa60b881d884bb09742f142a381260f3a14dc573020a143c132c1350a8509762e080b501420dc424084770816122c30f81270e021c7c0bd40eb849615da053c71d0c360b12001c0eb0cca0ea417980a70005046618280b50161041e083851a816302c408c424b86d214d2121c3310c71041e18981068467028422686ba845f09b41c941718ce60ce4231416d82ba13620a6c171004903ae0b6814d01d60ea2115c237036505561d383ad01ce1c4a089c26d095d02b6089837280c30d841b884770c3e1204304837d01ae)))) (q (q (ReplayFast.packedGroup 6 0x6ec2f380a383ba15d2046c12f0a89021e29a813509fd01f610886ee80f3187c06e407189b6001602c84f302660012037c0e5007d001602c84f3000a01c426f806f09ee01e427880cf09d101e626f84e900b213cc03784f7000a01c426b803103d2138c10181050126099420d841d07b6111c1af869b063e0bf41d9839504fe07e2014c06f09bd001600284df064601e2002c06f09ee01e403884d700b213cc002817f0c720edc18f832f09d21ca40ac84e3072a0bf418a823303b206bc14c400580e2135c0c5807909ba183c17e8397072a057c03784f7000a00a41da4079807e0164279813309be01bc27b84f100e2135c082803103a21374313860308321c12038c059026e13ca02cc05909be01c4356816d014605ba038c059025e137a02cc05909ba00fc03784f702fe056c1aa405989d201bc27b80310146024c1b8864b0c2e12040b080e702ca102c01f805909e20c5c08f83b480b3127c27081090059013e06c803e806300c40ae804f073100c602782b309be044c278803109e6028424f84e104ee0e641b984810c12102c01f815b09ba07bc01d804b8562058a018c0d509be01bc27b803f0062013c1ca83130636076411183b70766094c02580f900f9013e0f084e8806305d4274401f84ee0e52002c317011a076c08e817909be058401884f3000a138c00f826a80630c5c0bc839500620b8c00b803509d205642228085046e0ad2018c04d00530cbc0ac84e8800b00c401484f5000a00fc18b80a306de11d430c83b7076a0c7c1978157035e13ac14a81d900e213a2018c02909ea059c03c84df014603d2014c16701460dbc23b861f005205fc018402982ce028c1b784770c3e00fc01480318d1e1372014c167014600140dc836f08ea18641b68639076e0c7c199832f059e055c05c81af025a13ac02c81f7052a07540ec820d010e00a40a8812f01a200c402741678226053627a814b8146127c27082f682270c64046c2ed09d101e60bc842300f2076435984bf007d01e60ae84ba807307640fd8690800b000c26e811309ea0e0c051825d036a001403c84df036e05840da83830152127c270803909ae17fc1b8861706160c0c2408477007e182430f809f0dae0e3c109808d04c60ab2089c00309ba0c6401c86e681c708541dc40a386c61212037c06f09ba059c0a680a280df038c27a80a3004a07241d0842b09021824314816103260e64037839681c700941be80a30486044a051c4e1093e052c27a8025085611dc30f80e30145052e24280250392090c1b7847508ee186431b848b040213c435c84dd007e069c0d8814b03061c5c271420183920c6417641b183c2082404182fd0626076416181a10435064e27b8025012610ac24086090326059c26e81a782b600fa06fc3050912041406f415786c60b3205ec20f065102561928203040e080420886190c6e02540ab81a7075a0e9c05e8359070a0b0416682ad001a06c20abc3250406081c143828b056d046e08d815703310036144800c8653026c003410f821e00fa193c223048e012c0ed83b68647190401f4319862e00fa186c31b007d05560aa803e85df194c01f42d182ae00fa079c31101e50ace1ca82a7862600fa013c02707b20aaa141c2fd02a7054c01f4255810e00fa0aec15d007d088617e8220830713a411a84ea817f140429b813509c10256141870e811b023404a82a6803b02fc00e83d507e5021619780850df100e60da80a902e2060c01c834c81ef03dc1b84085876a021412a403f807e146207bc0f708ed068e24084770816122c078403f807e04c426c40dd81ba099c1208327054901c613e8394807f0b4428d83190142147425380b506e21204304840b07f2189c0d186e10c8a1c8c34181270dd601c401f846d01da0acc0b941a385a20c6405083710902102c23b848b016a129c07882d1063202841b88481081611dc24580b50a3a129c2918701058a049c0d081a305fa11b423080810a5e0c341ca843705de0c8a168c32909b102fe16682d101de02fa194c13509f1038e07182fa82c7058c016432384fa1d5a067c017019e030a18cc4d90a5a04e428c421b84ea086a10bc4f3026a144a034c4810c1211d41f8876300d20e240b386de841307841ce41dd89e207742e181f10b860c642f481dd0e22085c17641dd81420dcc2408609063217a4295862902c207742ae815b0411077624085450816189c0ee84f08137026c04b803c863302842c484c905ef0dc423b861f01420dc4240840b057202cc17b430184c21d0a17bc0e3034901f603e803c8577052c107824c83bf0e2c17b41a581420dc42ff847706fe0e04245861f05860e4c0ef82bb03490bde05085f10b1e134c17b80e306e20bee24084770816187c15c40e386160c0c050837108ee187c13380e285ef17c405880b505eb145c27b81350a950bce11a821e81ef122c07b41cd85ce083c0e642ed83c20e52174c55505d20bae27481350a790ba6376850881e70cbc37c822b013d02de11180b6818b03cc37d40ab81560312064c0c907ea1c72172c16508bd027e0ea834e8133026404f803c85c30c6418886e884f70b9c13d42df842a0eda16ec10b032206ca16dc211048e1af216cc22303b10b5e0d0843681c7038c397408181c60202045c0e301150186071806085ab038c303403b81c600ea016c0e30059) (q (ReplayFast.packedGroup 6 0x1e00385790062001c2bc8037017207c410f403783c202e2003c23f09be02e40f8856501d612c40298575000e02d410e81a1058e122c179847704e215ba003c56d048e08440f886c501a600dc29a80f3009a04ac04d810b047603d400340f3820603ca072c03109e900f612682530426042c01e40bd8232023a03fc1ad0bcd00f601e802181f20452002c005004202f403f81cc80af015c0ac405383fe014c23b409781920392031c1e103e209cc17681a7054e0c340ec80a704be094c04b8062800f001c12641578bee137203ec24700f9054e070812a826f0284316801480d308e42e8405d807201742bc403980d2133c2c684f50a92071c01c802480d3011c012836106e2047c03480e8823f069c02a81530e16055a067c00900b9001e05e8007069e096c09b80ce817b05b4123811f017a0bf413080090722171a079c0f30255047e0b980b9023e05d612d816f0a7900de01b804c817b000c05e82470b8905ce17c81eb052105be070812c82db07ac0f1416987fa0dca0b3c575001215e2052c0a90149056611a803704610556040842a82a303240954147863e050e0b0812a822b03540954033863e00cc054407f841e0aec173825100fe029c08a868b064104de1d0829c809b0ecc026412d876e0132095c3b50099046e1dc804c821708ac0264103866a013207cc181009903ce0c2804c81c705dc02640e182f2013206ac3330099034e197804c815302a402640cf87620132064c17f009901860308024812b0d9c04a403386d600ca062c2ef017102f600180d28177000c0dd40b9808e15b2056c4cb00061322053c2230099023e279800309e1020e2c580030b11015613e8082808f0bac284818b00920154051836d008e04140e48581097a051c05083710c961204047808907f200ec0c4817280ab012417580550a11017e24084930159009e13386f10eb6009a02ac581097a028405a8371090211fc17d86090816111c2e380150482002418c81a70c26024c3148301073501262e280bb09d100e61b0837100be120201bc215009900d6123811a8027000c05b804d018a0324009828d047a085437f820b000e094404d81eb06660d3c02480e2802700d400180b7009a151c10b80c7018a033c37f820b0b9e032400485ed0aee132c2c580130b32054405380b9006e0c7c31c8017069500de0d7823305fa0d4c12a80f503b601540964013806e031400180cf0dfe082c06480b7009a091401c8333013602f414d822b03ce004a01cc003016e01342a38217018a033c37f820b0c72157c30782fd069e171407082110071033e00181688193000c27940c58006171406281f109e50316123821e818717dc074403580061d4a004c009049200d201cc20b052e0a6a004c0c300720024026830f05da07242b640c382aa00e200fc2050cfd0026004801f062a0b64061401f8012007a061c3b70012000c18c818f044a011a004c32f00120eca023c2e90b89002618782ed065e0a34001822b018619d41a780c5022a00f4023800903ea010c01b81510356072a061c30f04760e5205bc0250aed02ae289809f8006056a042c0b7009901e60ae815504f101b6098853c80cb145402ec12f0a91016e097853c809b0bd42a5804d0bde04e427b4053880601e2026c0a106e211dc24584810816077c2f880b5002a00be14182c4802b189c074400581a209ea001c00506da000c27b802501aa092a002c00306da04fc12580250272152a001c0050006093c14040058a7a04e4001c4e909b604dc067836d0006157c0fe824b000a00bc00a84d7093e138c27084f50cce0e0c09180a10802180c30c8419091a0b9436b87150c92180414f82a904d2098c15582f10d120864196400389b605fc00186af00ca0eda002c005002a14f402d808502b200d618c8394805f1ca432a825709d1005e17e860f0abd005608581fd002a014c00b805d018e050c095818706da05fc2af81db042600bc01a860f05fa03cc04f83b1064e0a3c0ec40358c4e100430c860f05fa00d405084e3013e0c7c1d88689035100be0fe8015018e014c0a1801700ba0db40bf855f06f20644275804d005e1172026c4e30142183c34482fd063e013200bc015018e005c0c682dd018501760fe8053002a0edc1da833304560b7c063814300ba02ac096406580ca01b2029c139037a032435783b5076e0ccc115809b007a084c02940c9827206f407c80c90df203cc11d821f0a7903e611183b30666026c12982470a790326064820b03b103260de8139002a014c04d804901f206041a7820503a5014e12682db0a7900560298141037a14241bd80150d5e0ed41db81030666088c04d82930da100560648103002a0ecc00383330135005611183b10da2084400a824d00920d3a081c34904160ecc11186d081930afc21c405389d2135c0ba8052814f06bc05a80a10e3a0324053845d08b6040c07e830b0606102c214812706ba11b40f982268217042c32a4163827a13ea042c1d70109057e09f84da82b7023428840df8126037a0abc2a703b1046e10881d8807f046c01f409f813e00fa08fc2e1007d020e041803e81e703cc01f411d837e00fa08bc1ed007d044e114803e80cf019c01f4111833e00fa06dc0db007d03d60ea803e81cb1a8c01f40e1822200fa06ec0e1007d0366188803e81a3045c01f408d811a) (ReplayFast.packedGroup 6 0x14004813f0006003408c8006800b00140988008800b00040028003006e10aa002c00902620012004c009011e000c08c8009001a04cc00f4009800600041b080e50856120423b840b0916187c05a87010042049c13386f10336049424f82d4800b000c09b82d104e61522001c00100120014001802309fd000e0028003000a002400080130bf61452009c15d03c21c2c009839a80230094075400d803617b2002c009000a004400e800106fa050400680b6803b000401c8030802300140a080730012004400e4005801200040028023807217ec012401f80361522002c00501c90076000805d003705741394005800a0024008c5fb000100361b0867a8013002400684a30a0200d4055400d8036027c0008011016e0034004401b826a004401480008023027c0398009025e003629b84a9006900260ad8009000200e40b380cf0a29000e0018512800b0074075400382c604cc10b400180060034000803d000900360018005001a02f2001c0050022000c0a5813b0a02128c01a40118006004426b813d09e50016001801b0046001400f813701c60b44090401f8036008c00f400580360014011c06f0005006e00d85c6803f01940014005800600142f6401b800605741cb830d054e03140ba86e8801b000c098800d0a8d005602d8508802304ec09f8512801b04fc001c003018e0004006801f0046023418c80150126006c02383630d02044c23a8481072a03a430c860904c2185c32580110562039c165804502d1008e00f800d000600040198071012602840ff864b0c2e120408486090816008c0d380e9026a12a429b804a804707fc23b848b008e015401181d904ea00aa011c1ff09020f4c20584750142024c30b864b0212040407d82a7073a098401f80e90246059430580af01ba008c03581490daa009c016403f812e044406d4033809a01c2015c2210739007e00180c7010e137a006c003039e00cc0018001001a006c0a5801b003e0c2c181809300be18240cb862901ce031c050837108ee187c396802b026a14da015c2ab006a0ffc015810c804f04d4254401f86ee11dc30f822e803702ec048400d8002003413680410d4100360008003006609b402680df09e5000e00184ff0002006c006801f02b60c640238445072a09f404986d101a602840a18616803f000c27f801b001a000404984a30a0202841b886170c9613ec24081090c12102c02584fd034e009a00dc003003d004e1868012802f11dc24582d70591000e00680b9007e01c40018017022604da00bc2a30001000e00680b90002006c00b8445072a09f403f8003029d005e0898016803702d4049810504ca11ec20b841908361074005840309160fdc3a383db088e0b1c31282ff01e21c8c183819b024a11b416a801b06be08b40778285053d00fe00680eb017214d402782fd007e03ac1ce8077012e04da027c0b50142113c075403f834e04da013c0c9009d003600685150946140405082f7001a007e26b816b0a25003601980b9004e13d42c684cf0002028405a801f06e211d4240847708fe1044304840b0916111c31282c706ba11b40d080930e0a18a407e874300a2098400680690439007e2a4801f09e9009e0198001004e00f60508371090211dc205861f0c4a09b40bd4027823202b4041800104da02d405883030616009c24384930c12102c38a86290e0a189412080fd06b60d7414f82a500ea01ec12c4027816a02c41858303012609b439682b90812180c1e884190e2a18a438280fd055e01d4013806a806700ec2bc4007800e151a00fc1390bd9001e00185448003001c03c8000800f001c000812f000e000409d84da803b04f4039401982be151a003c0010032001c07281310a91006627d813109ad001e00380010032127c26d803309e2007404c80d502a50076000849f01c202d401984f1007e055a00cc00700020064184809d016a01b40f8801d0236094c0b7854501a60b6a00ec09d0216043c0cc82d10262007a00cc0e301c21bb42994007800e07f4000400780020b4c279400582661522000c0b90002018c03840018032053400380a1038a02e40f88019000e031c029808d000a000402b80bf09520bda000c0d1018e06cc0008015007a02940f280d90182021435e400186e211d423f861907be004417b819d0002066c00e857c80a703dc35081a104c20872002c1f1000900660038053003213ca029c007009b05040e1403d815205c41a8403b81d612c42b2803581420bda019c305063a02cc0d24031818e021a00ac0a9022d001e00384d7000e005428984ff0946140401885150012056c0508371090200ec0b080b905da0a9c186812d014e1b42018c007002a144c05c84a30a0213ec02b850b06ca0bda00ac0070329004e15386d0800f001c07280bd06da0512003c013000e005405c80a10062028c00480b50a92015c2e880350012034c06a80330136166c03e82ba806b0544061403186e212041fc80cd00620784094403186e212041fc840b020a163401d82410e46192c07682bc8027004c00380b9002a041405a8035027200c42f64035820a02d42a4803185da0bf43a3841908d21bac0a38342804309bc18585fc802b00c405c8119014602841b88481081600540f8803702a2008404d80d3006a00f201bc4a90a6e0202009c01300fd00c6009811900fd))) (q (ReplayFast.packedGroup 3 0xae42a4811d0a8a0bfc006853f0472002c1de83250d5202541308345060e03fc150400d80020d84001837108fa0f6c23f844708ea18dc05a808b0345002e05a823900160ef2003c0070011002e02183aa8013136c02c814c800b000401c85788007000c0248001000612f42c0800502aa02d42e3842b026e11dc245802e800b00140018014800f04ec27d40058172000e00080050022001c001800500020d8401d83710ac200842408477060618241fc848b0c3e1bdc06b826702fa0024005800f019500260008361055e01840448616800f000c0028001007215e40f08001026e10ac03382fd002e041a002c0090262) (q (ReplayFast.packedGroup 2 0xc00c80108007000c0028565000e00042158477091604bc0e04007800614dc0024003800200e434b8002800b0024002806d0171001600480070962001408f8137010d001601a8004800f001c0988008800f14d4004800300020d8400380b5026e0dc423a848108ee11fc23e840b0916187c22383db0952) (ReplayFast.packedGroup 0 0x140038003000204cc0084007800a000c2798003000204c400840058002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296008 : (runProg 5 (evenMask 217) (s2296008,get4 s2296008 0) p2296008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h22 h26 h27 h28 h30 h44 h50 h52 h58 h64 h66 h73 h92 h113 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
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
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296008 := ⟨⟨⟨⟨⟨(R u1 Z17 1),Z2025,Z3563,(R u1 Z17 1)⟩,⟨(R u71 Z746 71),Z2383,Z3864,(R u71 Z746 71)⟩,⟨Z1191,Z2755,Z3985,Z1191⟩,⟨Z1594,(R u57 Z3111 57),(R Z4085 u42 42),Z1594⟩⟩,⟨⟨Z187,(R (R (R Z2167 u74 74) u105 105) u122 122),Z3620,Z187⟩,⟨(R Z807 u78 78),(R (R Z2456 u44 44) u64 64),(R Z3896 u12 12),(R Z807 u78 78)⟩,⟨Z1227,Z2807,(R Z4007 u22 22),Z1227⟩,⟨Z1712,Z3211,(R Z4115 u42 42),Z1712⟩⟩,⟨⟨(R u7 Z341 7),Z2258,Z3758,(R u7 Z341 7)⟩,⟨Z952,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3923,Z952⟩,⟨(R u92 Z1440 92),(R (R Z2880 u52 52) u64 64),(R Z4043 u27 27),(R u92 Z1440 92)⟩,⟨(R (R Z1842 u44 44) u52 52),Z3319,(R Z4135 u42 42),(R (R Z1842 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z625 u5 5) u9 9),Z2329,Z3813,(R (R Z625 u5 5) u9 9)⟩,⟨Z1128,Z2682,(R Z3946 u12 12),Z1128⟩,⟨Z1553,(R u57 Z3000 57),Z4063,Z1553⟩,⟨(R u37 Z1911 37),Z3386,Z4159,(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨Z88,Z2034,Z3569,Z88⟩,⟨(R u14 Z761 14),Z2389,Z3874,(R u14 Z761 14)⟩,⟨Z1202,Z2767,(R Z3990 u42 42),Z1202⟩,⟨Z1600,(R u57 Z3118 57),Z4095,Z1600⟩⟩,⟨⟨Z289,(R Z2193 u44 44),Z3658,Z289⟩,⟨(R u65 Z849 65),(R (R Z2461 u44 44) u64 64),(R Z3905 u27 27),(R u65 Z849 65)⟩,⟨(R u92 Z1372 92),Z2817,(R Z4012 u22 22),(R u92 Z1372 92)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z3233 u64 64),Z4119,(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R u71 Z368 71),Z2262,Z3763,(R u71 Z368 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3931,(R (R Z992 u28 28) u52 52)⟩,⟨Z1463,Z2891,(R Z4048 u27 27),Z1463⟩,⟨Z1865,Z3327,(R Z4139 u42 42),Z1865⟩⟩,⟨⟨(R u14 (R u10 Z653 10) 14),Z2343,Z3828,(R u14 (R u10 Z653 10) 14)⟩,⟨(R u7 Z1139 7),Z2693,(R (R Z3951 u12 12) u42 42),(R u7 Z1139 7)⟩,⟨Z1562,(R u57 Z3011 57),Z4068,Z1562⟩,⟨(R u101 Z1937 101),Z3427,Z4163,(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2056,Z3610,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u14 Z773 14),Z2414,Z3878,(R u14 Z773 14)⟩,⟨Z1212,Z2783,Z3995,Z1212⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z3183 u30 30) u58 58),Z4103,(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z2219 u105 105) u123 123),Z3670,(R u71 Z320 71)⟩,⟨(R u26 Z866 26),Z2483,Z3909,(R u26 Z866 26)⟩,⟨(R u92 Z1426 92),Z2837,(R Z4016 u22 22),(R u92 Z1426 92)⟩,⟨Z1787,Z3257,Z4126,Z1787⟩⟩,⟨⟨Z493,Z2266,Z3778,Z493⟩,⟨(R u92 Z1016 92),(R (R Z2618 u49 49) u52 52),Z3936,(R u92 Z1016 92)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z2910 u128 128),Z4054,(R (R Z1495 u89 89) u125 125)⟩,⟨(R u101 Z1889 101),Z3337,Z4145,(R u101 Z1889 101)⟩⟩,⟨⟨(R u7 Z713 7),Z2356,Z3833,(R u7 Z713 7)⟩,⟨(R u7 Z1149 7),(R u37 Z2703 37),(R Z3956 u12 12),(R u7 Z1149 7)⟩,⟨(R Z1574 u27 27),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z4072,(R Z1574 u27 27)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z3458,Z4167,(R u37 (R u7 Z1971 7) 37)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2086 u9 9) u42 42),Z3616,(R u71 (R u65 Z127 65) 71)⟩,⟨Z794,Z2430,Z3883,Z794⟩,⟨Z1222,Z2795,(R (R Z4000 u22 22) u27 27),Z1222⟩,⟨(R Z1656 u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4111,(R Z1656 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z2253,Z3722,(R u71 Z331 71)⟩,⟨Z917,(R Z2487 u128 128),Z3919,Z917⟩,⟨(R u92 Z1430 92),Z2855,(R Z4039 u27 27),(R u92 Z1430 92)⟩,⟨Z1818,(R (R Z3262 u123 123) u128 128),Z4130,Z1818⟩⟩,⟨⟨Z538,Z2299,Z3787,Z538⟩,⟨Z1054,Z2678,(R (R Z3941 u12 12) u22 22),Z1054⟩,⟨Z1530,(R u57 Z2924 57),Z4058,Z1530⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3380,Z4150,(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩,⟨⟨(R u7 Z723 7),Z2367,Z3860,(R u7 Z723 7)⟩,⟨(R u71 Z1175 71),(R u113 (R u101 Z2732 101) 113),(R Z3980 u22 22),(R u71 Z1175 71)⟩,⟨Z1586,(R u92 Z3098 92),Z4077,Z1586⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3515,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z2028,Z3564,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,⟨(R u71 Z749 71),Z2385,Z3866,(R u71 Z749 71)⟩,⟨Z1199,(R u50 Z2758 50),Z3987,Z1199⟩,⟨Z1595,(R u57 Z3112 57),Z4087,Z1595⟩⟩,⟨⟨Z247,(R (R (R Z2168 u74 74) u105 105) u122 122),Z3632,Z247⟩,⟨(R Z810 u78 78),(R (R Z2458 u44 44) u64 64),Z3899,(R Z810 u78 78)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2808,(R (R Z4008 u22 22) u42 42),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u50 Z1724 50),Z3227,Z4116,(R u50 Z1724 50)⟩⟩,⟨⟨(R u7 Z342 7),Z2259,Z3759,(R u7 Z342 7)⟩,⟨Z964,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3925,Z964⟩,⟨(R u92 (R Z1441 u90 90) 92),(R (R Z2881 u52 52) u64 64),(R Z4045 u27 27),(R u92 (R Z1441 u90 90) 92)⟩,⟨Z1846,Z3321,(R Z4136 u42 42),Z1846⟩⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u78 78),Z2332,Z3820,(R (R (R Z646 u69 69) u73 73) u78 78)⟩,⟨(R u7 Z1132 7),Z2690,(R Z3948 u12 12),(R u7 Z1132 7)⟩,⟨Z1555,(R u57 Z3001 57),Z4064,Z1555⟩,⟨(R u37 Z1913 37),Z3390,Z4160,(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2051,Z3570,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u14 Z762 14),Z2392,Z3875,(R u14 Z762 14)⟩,⟨(R Z1203 u22 22),(R u50 Z2770 50),Z3991,(R Z1203 u22 22)⟩,⟨Z1606,Z3158,Z4097,Z1606⟩⟩,⟨⟨(R u7 Z303 7),(R Z2195 u44 44),Z3661,(R u7 Z303 7)⟩,⟨(R u113 (R u65 Z853 65) 113),Z2462,(R Z3906 u27 27),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u92 Z1373 92),Z2824,(R Z4013 u22 22),(R u92 Z1373 92)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z3234 u64 64),Z4122,(R (R (R Z1763 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R u71 Z369 71),Z2263,Z3764,(R u71 Z369 71)⟩,⟨(R (R Z994 u28 28) u52 52),Z2594,Z3933,(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1468 u30 30),(R Z2906 u128 128),(R Z4049 u27 27),(R Z1468 u30 30)⟩,⟨Z1866,Z3328,Z4140,Z1866⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R u14 Z2344 14),Z3829,(R (R u14 Z676 14) u30 30)⟩,⟨(R u7 Z1145 7),(R Z2695 u114 114),(R Z3952 u12 12),(R u7 Z1145 7)⟩,⟨Z1563,(R u57 Z3013 57),Z4069,Z1563⟩,⟨(R u101 Z1939 101),Z3443,Z4164,(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2057,Z3613,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u14 Z774 14),Z2418,Z3879,(R u14 Z774 14)⟩,⟨Z1213,Z2788,Z3996,Z1213⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4104,(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z2220 u105 105) u123 123),Z3689,(R u71 Z321 71)⟩,⟨(R u50 (R u26 Z873 26) 50),(R Z2484 u128 128),Z3910,(R u50 (R u26 Z873 26) 50)⟩,⟨(R u92 Z1427 92),Z2841,(R Z4034 u27 27),(R u92 Z1427 92)⟩,⟨(R Z1813 u97 97),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4127,(R Z1813 u97 97)⟩⟩,⟨⟨(R (R (R Z514 u9 9) u12 12) u27 27),Z2267,Z3780,(R (R (R Z514 u9 9) u12 12) u27 27)⟩,⟨Z1023,Z2626,Z3937,Z1023⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z2911 u128 128),Z4055,(R (R Z1496 u89 89) u125 125)⟩,⟨(R u101 Z1895 101),Z3339,Z4146,(R u101 Z1895 101)⟩⟩,⟨⟨(R u7 Z714 7),Z2358,Z3854,(R u7 Z714 7)⟩,⟨(R u71 Z1163 71),(R u37 Z2716 37),(R Z3957 u12 12),(R u71 Z1163 71)⟩,⟨(R Z1579 u27 27),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4074,(R Z1579 u27 27)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3505,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z2164 u105 105) u122 122),Z3617,Z160⟩,⟨Z802,Z2432,Z3885,Z802⟩,⟨Z1223,Z2799,(R Z4002 u22 22),Z1223⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z3208 u125 125) u128 128),Z4112,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u71 Z332 71),Z2255,Z3724,(R u71 Z332 71)⟩,⟨Z921,(R u121 (R u113 Z2525 113) 121),Z3920,Z921⟩,⟨(R u92 Z1437 92),Z2859,(R Z4040 u27 27),(R u92 Z1437 92)⟩,⟨Z1819,(R (R Z3263 u123 123) u125 125),Z4131,Z1819⟩⟩,⟨⟨(R Z540 u73 73),(R u101 Z2304 101),Z3791,(R Z540 u73 73)⟩,⟨Z1058,Z2679,(R (R Z3943 u12 12) u27 27),Z1058⟩,⟨Z1535,(R u57 Z2925 57),Z4060,Z1535⟩,⟨(R u37 Z1907 37),Z3382,Z4151,(R u37 Z1907 37)⟩⟩,⟨⟨(R u7 Z725 7),Z2369,Z3861,(R u7 Z725 7)⟩,⟨Z1182,(R u101 Z2736 101),(R Z3982 u27 27),Z1182⟩,⟨Z1590,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4078,Z1590⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3524,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2029,Z3566,(R u65 Z26 65)⟩,⟨(R u71 Z751 71),Z2386,Z3868,(R u71 Z751 71)⟩,⟨Z1200,(R u50 Z2764 50),Z3988,Z1200⟩,⟨Z1597,(R u57 Z3116 57),Z4089,Z1597⟩⟩,⟨⟨(R u14 Z262 14),Z2170,Z3644,(R u14 Z262 14)⟩,⟨(R u1 Z814 1),(R Z2459 u64 64),Z3900,(R u1 Z814 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2811,(R Z4009 u22 22),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z1734 u2 2) u42 42),Z3229,Z4117,(R (R Z1734 u2 2) u42 42)⟩⟩,⟨⟨(R u7 Z344 7),Z2260,Z3760,(R u7 Z344 7)⟩,⟨Z966,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3926,Z966⟩,⟨(R u92 (R Z1446 u90 90) 92),(R (R Z2884 u52 52) u64 64),(R Z4046 u27 27),(R u92 (R Z1446 u90 90) 92)⟩,⟨Z1848,Z3322,(R Z4137 u42 42),Z1848⟩⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u78 78),(R u14 Z2333 14),Z3823,(R (R (R Z647 u69 69) u73 73) u78 78)⟩,⟨(R u7 Z1135 7),Z2691,(R Z3949 u12 12),(R u7 Z1135 7)⟩,⟨Z1556,(R u57 Z3002 57),Z4065,Z1556⟩,⟨(R u101 Z1934 101),Z3424,Z4161,(R u101 Z1934 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2053,Z3589,(R u7 (R u1 Z99 1) 7)⟩,⟨Z768,Z2395,Z3876,Z768⟩,⟨(R Z1205 u22 22),(R Z2777 u22 22),Z3992,(R Z1205 u22 22)⟩,⟨Z1614,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4099,Z1614⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z2217 u105 105) u123 123),Z3663,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u113 (R u65 Z856 65) 113),Z2463,Z3907,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1393 u89 89) u123 123),Z2829,(R Z4014 u22 22),(R (R Z1393 u89 89) u123 123)⟩,⟨Z1765,(R Z3235 u64 64),Z4123,Z1765⟩⟩,⟨⟨(R u71 Z370 71),Z2264,Z3775,(R u71 Z370 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z2615 u49 49) u52 52),Z3934,(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1469 u30 30),(R Z2907 u128 128),Z4050,(R Z1469 u30 30)⟩,⟨Z1870,Z3331,Z4142,Z1870⟩⟩,⟨⟨(R u7 Z707 7),(R u14 Z2345 14),Z3830,(R u7 Z707 7)⟩,⟨(R u7 Z1146 7),(R Z2697 u114 114),(R Z3953 u12 12),(R u7 Z1146 7)⟩,⟨Z1568,Z3052,(R Z4070 u42 42),Z1568⟩,⟨Z1958,Z3446,Z4165,Z1958⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2059,Z3614,(R u71 (R u65 Z125 65) 71)⟩,⟨Z778,Z2420,Z3880,Z778⟩,⟨Z1215,Z2793,Z3997,Z1215⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4105 u42 42),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z2250,Z3701,(R u71 Z327 71)⟩,⟨(R u50 (R u26 Z879 26) 50),(R Z2485 u128 128),Z3913,(R u50 (R u26 Z879 26) 50)⟩,⟨(R u92 Z1428 92),Z2847,(R Z4035 u27 27),(R u92 Z1428 92)⟩,⟨(R Z1814 u97 97),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4128,(R Z1814 u97 97)⟩⟩,⟨⟨Z525,Z2268,Z3783,Z525⟩,⟨(R (R Z1046 u5 5) u22 22),(R u113 Z2636 113),Z3938,(R (R Z1046 u5 5) u22 22)⟩,⟨(R (R Z1499 u89 89) u125 125),(R u57 Z2919 57),(R Z4056 u42 42),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u101 Z1896 101),Z3357,Z4148,(R u101 Z1896 101)⟩⟩,⟨⟨(R u7 Z719 7),Z2361,Z3858,(R u7 Z719 7)⟩,⟨(R u71 Z1167 71),(R Z2722 u49 49),(R Z3958 u12 12),(R u71 Z1167 71)⟩,⟨Z1580,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z4075,Z1580⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3508,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),(R (R Z2165 u74 74) u105 105),Z3618,(R (R Z162 u2 2) u12 12)⟩,⟨Z803,Z2434,Z3886,Z803⟩,⟨Z1224,(R Z2802 u114 114),(R Z4003 u22 22),Z1224⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z3209 u122 122) u125 125),Z4113,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2256,Z3733,(R u71 (R Z333 u69 69) 71)⟩,⟨Z924,(R u121 (R u113 Z2529 113) 121),(R Z3921 u42 42),Z924⟩,⟨(R u92 Z1438 92),Z2869,(R (R Z4041 u27 27) u42 42),(R u92 Z1438 92)⟩,⟨Z1822,Z3317,(R Z4132 u42 42),Z1822⟩⟩,⟨⟨(R Z541 u73 73),(R u101 Z2317 101),Z3792,(R Z541 u73 73)⟩,⟨(R Z1072 u69 69),Z2680,(R Z3944 u12 12),(R Z1072 u69 69)⟩,⟨Z1541,(R u57 Z2928 57),Z4061,Z1541⟩,⟨(R u37 Z1909 37),Z3384,Z4152,(R u37 Z1909 37)⟩⟩,⟨⟨(R u71 Z739 71),Z2372,Z3862,(R u71 Z739 71)⟩,⟨Z1187,Z2753,Z3983,Z1187⟩,⟨Z1591,(R u57 Z3106 57),Z4079,Z1591⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3545,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z2031,Z3568,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨Z758,Z2388,Z3873,Z758⟩,⟨Z1201,(R u50 Z2765 50),Z3989,Z1201⟩,⟨Z1598,(R u57 Z3117 57),Z4093,Z1598⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u22 22),(R Z2191 u44 44),Z3651,(R (R (R Z270 u2 2) u5 5) u22 22)⟩,⟨(R u1 Z817 1),(R (R Z2460 u44 44) u64 64),(R Z3901 u22 22),(R u1 Z817 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2815,(R Z4010 u22 22),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z1749,(R Z3232 u64 64),Z4118,Z1749⟩⟩,⟨⟨(R u71 Z366 71),Z2261,Z3762,(R u71 Z366 71)⟩,⟨Z970,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3929,Z970⟩,⟨Z1447,(R (R Z2885 u52 52) u64 64),(R Z4047 u27 27),Z1447⟩,⟨Z1850,Z3325,(R Z4138 u42 42),Z1850⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R u14 Z2339 14),Z3827,(R (R Z651 u69 69) u73 73)⟩,⟨(R u7 Z1137 7),Z2692,(R Z3950 u12 12),(R u7 Z1137 7)⟩,⟨Z1557,(R u57 Z3010 57),Z4067,Z1557⟩,⟨(R u101 Z1936 101),Z3425,Z4162,(R u101 Z1936 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2054,Z3609,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u14 Z772 14),Z2411,Z3877,(R u14 Z772 14)⟩,⟨Z1210,Z2781,Z3994,Z1210⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4101,(R (R Z1627 u28 28) u30 30)⟩⟩,⟨⟨(R u71 Z319 71),(R Z2218 u105 105),Z3665,(R u71 Z319 71)⟩,⟨Z864,(R Z2482 u128 128),Z3908,Z864⟩,⟨(R u92 Z1425 92),Z2834,(R Z4015 u22 22),(R u92 Z1425 92)⟩,⟨Z1773,(R Z3236 u64 64),Z4125,Z1773⟩⟩,⟨⟨Z386,Z2265,Z3776,Z386⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z2616 u49 49) u52 52),Z3935,(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1470 u30 30),(R Z2909 u128 128),Z4051,(R Z1470 u30 30)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3333,Z4144,(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u7 Z710 7),(R u14 Z2349 14),Z3832,(R u7 Z710 7)⟩,⟨(R u7 Z1148 7),Z2700,(R Z3955 u12 12),(R u7 Z1148 7)⟩,⟨Z1569,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z4071,Z1569⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3456,Z4166,(R u37 (R u7 Z1962 7) 37)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2076 57),Z3615,(R u71 (R u65 Z126 65) 71)⟩,⟨Z791,Z2427,Z3881,Z791⟩,⟨Z1221,Z2794,Z3998,Z1221⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4107,(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z2252,Z3716,(R u71 Z328 71)⟩,⟨Z891,(R Z2486 u128 128),Z3918,Z891⟩,⟨(R u92 Z1429 92),Z2850,(R Z4036 u27 27),(R u92 Z1429 92)⟩,⟨(R Z1817 u97 97),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4129,(R Z1817 u97 97)⟩⟩,⟨⟨Z529,Z2269,Z3784,Z529⟩,⟨Z1051,(R Z2645 u123 123),(R Z3940 u12 12),Z1051⟩,⟨Z1528,(R u57 Z2922 57),Z4057,Z1528⟩,⟨(R u101 Z1901 101),Z3372,Z4149,(R u101 Z1901 101)⟩⟩,⟨⟨(R u7 Z722 7),Z2366,Z3859,(R u7 Z722 7)⟩,⟨(R u71 Z1172 71),(R u101 Z2729 101),(R Z3959 u12 12),(R u71 Z1172 71)⟩,⟨Z1583,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4076,Z1583⟩,⟨(R u101 (R u71 Z1988 71) 101),Z3510,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩⟩,⟨⟨⟨Z185,(R (R (R Z2166 u74 74) u105 105) u122 122),Z3619,Z185⟩,⟨Z804,Z2435,(R Z3895 u12 12),Z804⟩,⟨Z1225,Z2806,(R Z4006 u22 22),Z1225⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z3210 u122 122) u128 128),(R Z4114 u42 42),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u7 Z339 7),Z2257,Z3756,(R u7 Z339 7)⟩,⟨(R Z938 u27 27),(R u121 (R u113 Z2532 113) 121),(R Z3922 u42 42),(R Z938 u27 27)⟩,⟨(R u92 Z1439 92),Z2875,(R Z4042 u27 27),(R u92 Z1439 92)⟩,⟨(R (R Z1839 u44 44) u52 52),Z3318,(R Z4133 u42 42),(R (R Z1839 u44 44) u52 52)⟩⟩,⟨⟨(R Z594 u74 74),(R (R Z2325 u105 105) u125 125),Z3801,(R Z594 u74 74)⟩,⟨Z1124,Z2681,(R Z3945 u12 12),Z1124⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4062,(R (R Z1547 u78 78) u90 90)⟩,⟨(R u37 Z1910 37),Z3385,Z4158,(R u37 Z1910 37)⟩⟩,⟨⟨(R u71 Z740 71),Z2382,Z3863,(R u71 Z740 71)⟩,⟨Z1189,(R u50 Z2754 50),Z3984,Z1189⟩,⟨Z1592,(R u57 Z3110 57),Z4082,Z1592⟩,⟨Z2011,Z3551,Z2011,Z2011⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2296008 ok2296008)
