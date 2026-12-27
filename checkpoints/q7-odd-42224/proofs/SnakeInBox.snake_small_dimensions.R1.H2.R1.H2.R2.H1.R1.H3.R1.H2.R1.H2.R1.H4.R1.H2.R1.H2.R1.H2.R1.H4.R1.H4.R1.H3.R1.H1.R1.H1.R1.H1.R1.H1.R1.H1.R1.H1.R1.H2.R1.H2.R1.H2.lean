import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3359031) (lf 286739) (lf 286739)) (lf 8265006124671624773776) (lf 35738356211743) (lf 15772442787)) (node (node (lf 9731940489) (lf 3424615) (lf 9731940489) (lf 9731940489)) (lf 127004935774371) (lf 7047159817) (lf 68726792429645)) (node (lf 30238650343447) (lf 7449485359) (lf 121510599237843) (lf 1728691)) (node (lf 10537361557) (lf 1387137825643986964) (lf 105180088500219139439820828) (lf 3514795))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (lf 29139809902627) (lf 105015911309487) (lf 1062975421309026468)) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (lf 10920688686960707141640) (lf 7315529805) (lf 15906480301)) (node (lf 18143619768329) (lf 8781505959783715651750) (lf 1108007568621060246) (lf 1007675)) (node (lf 86441664369572614550798358) (lf 105015642841239) (lf 121510330736797) (lf 3227927))) (node (node (node (lf 92919001325701) (lf 3227987) (lf 92919001325701) (lf 92919001325701)) (lf 99517145063587) (lf 141300197744817) (lf 9076870068535266394278)) (node (node (lf 29138736029701) (lf 3506559) (lf 29138736029701) (lf 29138736029701)) (lf 1400875) (lf 1712209) (lf 15906709713)) (node (lf 720660063086346376) (lf 106114751766697) (lf 6241869907) (lf 17249050875)) (node (lf 53328528793625) (lf 12819325099) (lf 53332555735073) (lf 3522845))) (node (node (node (lf 918828892453707908) (lf 3318163) (lf 918828892453707908) (lf 918828892453707908)) (lf 8412526040113757855906) (lf 125908377182341) (lf 7315742763)) (node (node (lf 99516339658901) (lf 2064508) (lf 99516339658901) (lf 99516339658901)) (lf 26941055131685) (lf 14295916691) (lf 1007715)) (node (lf 120409073885339) (lf 3691405331) (lf 53332555817045) (lf 17248821441)) (node (lf 88521357631641) (lf 12953428125) (lf 9445746397716005191840) (lf 3522857)))) (node (node (node (node (lf 1335443) (lf 3506487) (lf 1335443) (lf 1335443)) (lf 2886000675) (lf 34638576148527) (lf 59930162274341)) (node (node (lf 11879587985) (lf 3539307) (lf 11879587985) (lf 11879587985)) (lf 100617059360931) (lf 12101532535097922191368) (lf 13429720636300764741676)) (node (lf 100615582834835) (lf 7449468967) (lf 119311307415701) (lf 974903)) (node (lf 8117288054694580748428) (lf 12148056213) (lf 139103322218715) (lf 3195149))) (node (node (node (lf 1122313) (lf 3375433) (lf 1122313) (lf 1122313)) (lf 29140078370853) (lf 860289795624386718) (lf 61029808365607)) (node (node (lf 12013756563) (lf 3375485) (lf 12013756563) (lf 12013756563)) (lf 10920940892388331929608) (lf 5167947789) (lf 1957999)) (node (lf 10330573015638421454868) (lf 35737416622121) (lf 1777753) (lf 16980599003)) (node (lf 14966595743) (lf 135801968320663) (lf 9298167940976811278492) (lf 3408153))) (node (node (node (lf 92369178402948) (lf 3391829) (lf 92369178402948) (lf 92369178402948)) (lf 125906229436579) (lf 1613893) (lf 7047274597)) (node (node (lf 46731190509573) (lf 1376296) (lf 46731190509573) (lf 46731190509573)) (lf 58827831894059) (lf 1513262256791060496) (lf 17248886961)) (node (lf 972865490711134344) (lf 11879686289) (lf 104576584825608357357961242) (lf 1153060609606910172)) (node (lf 53328528777241) (lf 12953542829) (lf 12986944727638820388896) (lf 3277089))) (node (node (node (lf 1302673) (lf 3440993) (lf 1302673) (lf 1302673)) (lf 30239321546787) (lf 21878325319) (lf 16040960235)) (node (lf 117110136316053) (lf 59926672416805) (lf 1744981) (lf 811059)) (node (lf 981886983952629915) (lf 12148170915) (lf 51133398294557) (lf 3227907)) (node (lf 123708011454623) (lf 16980025517) (lf 1859683) (lf 3391789)))) (node (node (node (node (lf 4630618117) (lf 3440955) (lf 4630618117) (lf 4630618117)) (lf 11476967587) (lf 4228341791) (lf 13134568224772871192612)) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (lf 819750800968704162) (lf 181426532859980) (lf 15906726061)) (node (lf 12282175639) (lf 12819243183) (lf 972894631594852500) (lf 2023607)) (node (lf 4228128799) (lf 34638307581975) (lf 139103053766813) (lf 3260687))) (node (node (node (lf 1677795333) (lf 3195211) (lf 1677795333) (lf 1677795333)) (lf 55528894308389) (lf 175926223028272) (lf 108203214755541699262988326)) (node (node (lf 29138736029715) (lf 3473789) (lf 29138736029715) (lf 29138736029715)) (lf 97318121824393) (lf 14027432133) (lf 16040943847)) (node (lf 88520954929301) (lf 35737416572945) (lf 6510288921) (lf 1135045110511911098)) (node (lf 12819095703) (lf 1107986125593821334) (lf 6510338079) (lf 3162395))) (node (node (node (lf 42334217707533) (lf 3539285) (lf 42334217707533) (lf 42334217707533)) (lf 99517145063557) (lf 6778691653) (lf 15638257893)) (node (node (lf 83418980732527781374738436) (lf 1490998) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 129205167038635) (lf 15101206673) (lf 1071986469257216176)) (node (lf 32437673631771) (lf 12953460881) (lf 14832853147) (lf 1720442135784570942)) (node (lf 35736342700049) (lf 12550840477) (lf 123709890961617) (lf 3227943))) (node (node (node (lf 1187857) (lf 3375461) (lf 1187857) (lf 1187857)) (lf 56628540153895) (lf 7047094343) (lf 16846282987)) (node (lf 117110136283269) (lf 11068532857727317475340) (lf 46734814781461) (lf 2023651)) (node (lf 51129237069845) (lf 12282388627) (lf 53332555767837) (lf 3293443)) (node (lf 106113677893777) (lf 1135012671697354924) (lf 7181492323) (lf 3359023)))) (node (node (node (node (lf 10000343173) (lf 3408193) (lf 10000343173) (lf 10000343173)) (lf 12013854883) (lf 106115691405487) (lf 130307497435301)) (node (node (lf 5570207763) (lf 3359091) (lf 5570207763) (lf 5570207763)) (lf 26940786663461) (lf 15705260236) (lf 15906676941)) (node (lf 819742003801809042) (lf 16040452267) (lf 14564253847) (lf 8389615707)) (node (lf 6375596059) (lf 11437512780695877238806) (lf 139103322218701) (lf 3490065))) (node (node (node (lf 2751602697) (lf 3342667) (lf 2751602697) (lf 2751602697)) (lf 55528357404677) (lf 175926222913568) (lf 128108608413863)) (node (node (lf 46732801122323) (lf 3383707) (lf 46732801122323) (lf 46732801122323)) (lf 8560081976655523119240) (lf 15906480325) (lf 16040960233)) (node (lf 119307817394327) (lf 11879702701) (lf 123709622493337) (lf 208915598884956)) (node (lf 1318945) (lf 11585104751532957909034) (lf 15101321375) (lf 3326235))) (node (node (node (lf 9887797121270329483268) (lf 3342685) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 125906229502117) (lf 55530505150469) (lf 128108541542568)) (node (node (lf 99516339626131) (lf 1736788) (lf 99516339626131) (lf 99516339626131)) (lf 837765199746654370) (lf 5704933395) (lf 1007735)) (node (lf 102815008792731) (lf 3557187619) (lf 14698569883) (lf 14093861976347205419070)) (node (lf 87045020344130017658339344) (lf 16980074653) (lf 123709890896033) (lf 3408169))) (node (node (node (lf 3288604689) (lf 3506533) (lf 3288604689) (lf 3288604689)) (lf 10847144907794660253730) (lf 5436383241) (lf 1941613)) (node (lf 7822230220957683957892) (lf 1433647) (lf 12544200349672429731860) (lf 2056403)) (node (lf 10477894764999764770828) (lf 1387137825643986964) (lf 68725718556749) (lf 3424517)) (node (lf 123708011454617) (lf 35738356244535) (lf 15772459235) (lf 3424565))))) (node (node (node (node (node (lf 141839281831940) (lf 3408183) (lf 141839281831940) (lf 141839281831940)) (lf 1335331) (lf 4362592311) (lf 1876069)) (node (node (lf 10805715081) (lf 3457383) (lf 10805715081) (lf 10805715081)) (lf 100617059377319) (lf 12101532535098593296452) (lf 68726792429613)) (node (lf 1252017190694215698) (lf 3154468903) (lf 119311307530437) (lf 1126035161941164210)) (node (lf 10805813397) (lf 169328347742228) (lf 105181121531399715726917660) (lf 3522821))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (lf 55528088969251) (lf 864796144299327662) (lf 1062977070777794724)) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (lf 10920940892388331929636) (lf 5436448781) (lf 139104127590605)) (node (lf 48930482233367) (lf 1450033) (lf 1108004269683425430) (lf 8255266875)) (node (lf 10805829787) (lf 100617327796375) (lf 139103053717661) (lf 3277079))) (node (node (node (lf 92919001391241) (lf 3277139) (lf 92919001391241) (lf 92919001391241)) (lf 125905424130211) (lf 141300197744801) (lf 9076843046387410583718)) (node (node (lf 46730922074117) (lf 3539327) (lf 46730922074117) (lf 46730922074117)) (lf 32438747504683) (lf 6510223437) (lf 15906709681)) (node (lf 7969714099905612644488) (lf 97318390276241) (lf 6241869851) (lf 16980599021)) (node (lf 53330676293663) (lf 16845889723) (lf 12986944728738600517712) (lf 3359007))) (node (node (node (lf 253969) (lf 3342687) (lf 253969) (lf 253969)) (lf 8412526040113556504708) (lf 116561924366468) (lf 7449960547)) (node (lf 117108525703317) (lf 59926672416811) (lf 1794259) (lf 1007699)) (node (lf 102815008776339) (lf 3959840803) (lf 68725987057755) (lf 141304157438144)) (node (lf 106113677910173) (lf 16980123821) (lf 9445746397716005126304) (lf 3195179)))) (node (node (node (node (lf 10872832132) (lf 3522871) (lf 10872832132) (lf 10872832132)) (lf 6644097059) (lf 34638576148511) (lf 13134568226422340206660)) (node (node (lf 14027071633) (lf 3309933) (lf 14027071633) (lf 14027071633)) (lf 127005338427555) (lf 12101532535098593296392) (lf 13429788191944845393964)) (node (lf 10268893331) (lf 7449600047) (lf 121510330671253) (lf 7986798647)) (node (lf 1302559) (lf 99517749035156) (lf 123709890977949) (lf 3162383))) (node (node (node (lf 22541129293829) (lf 3408201) (lf 22541129293829) (lf 22541129293829)) (lf 24741763391493) (lf 1581121) (lf 61029808136231)) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 10920940892388331913224) (lf 7315628109) (lf 7449960551)) (node (lf 10330573011789929414664) (lf 35737416605737) (lf 6510288981) (lf 16980598971)) (node (lf 10671579287) (lf 855784546461073558) (lf 9298154428528259072156) (lf 3424537))) (node (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (lf 99517413531813) (lf 5704884293) (lf 57731273498665)) (node (node (lf 46732801187861) (lf 1409068) (lf 46732801187861) (lf 46732801187861)) (lf 10994736874783114616866) (lf 15101206733) (lf 15638077617)) (node (lf 972865490711117960) (lf 106114751733905) (lf 14967087323) (lf 8255299679)) (node (lf 35736342732817) (lf 12953542813) (lf 123710025212113) (lf 3359011))) (node (node (node (lf 1433745) (lf 3490145) (lf 1433745) (lf 1433745)) (lf 56627600613411) (lf 1884359) (lf 15906726115)) (node (lf 99516339626117) (lf 59926672416781) (lf 48933972369477) (lf 679987)) (node (lf 1286173) (lf 12148170899) (lf 68725718605853) (lf 3252619)) (node (lf 88521223381137) (lf 16980025501) (lf 6913040483) (lf 3440941)))) (node (node (node (node (lf 2483200005) (lf 3522875) (lf 2483200005) (lf 2483200005)) (lf 12013838499) (lf 4228309039) (lf 13134568226422339960868)) (node (node (lf 1543675923) (lf 3309935) (lf 1543675923) (lf 1543675923)) (lf 1035923583082487970) (lf 1794253) (lf 139104127639781)) (node (lf 100615985488019) (lf 16040468655) (lf 990909030104334484) (lf 2056315)) (node (lf 6375612447) (lf 11437260579116744491030) (lf 123709890928845) (lf 3293455))) (node (node (node (lf 2751537157) (lf 3244363) (lf 2751537157) (lf 2751537157)) (lf 55528088969221) (lf 175926223028256) (lf 108203214782563297027211302)) (node (node (lf 46730922074131) (lf 3506557) (lf 46730922074131) (lf 46730922074131)) (lf 128104447402121) (lf 14832771277) (lf 16040943791)) (node (lf 84122774184073) (lf 11215841098488869093392) (lf 15101272277) (lf 2072701)) (node (lf 14966579351) (lf 1107989974220062870) (lf 1576312652513886238) (lf 3195163))) (node (node (node (lf 24740957888517) (lf 3359067) (lf 24740957888517) (lf 24740957888517)) (lf 125906229469349) (lf 5704818693) (lf 128108608659625)) (node (node (lf 86321931657363) (lf 138550679928886) (lf 86321931657363) (lf 86321931657363)) (lf 102816082649251) (lf 123159329734800) (lf 1153052362329948336)) (node (lf 32437539397651) (lf 1466419) (lf 14967070931) (lf 1720442135784439870)) (node (lf 53328528744465) (lf 16980074677) (lf 141302345474265) (lf 3309863))) (node (node (node (lf 2214731789) (lf 3391845) (lf 2214731789) (lf 2214731789)) (lf 30239724199971) (lf 5436399625) (lf 16040943787)) (node (lf 6641530511650192507012) (lf 11068532859376786243596) (lf 51133264076821) (lf 2023635)) (node (lf 51129237069837) (lf 12550824099) (lf 68725987057741) (lf 3326211)) (node (lf 123708011454621) (lf 1135012671697289372) (lf 6913024035) (lf 3309873)))) (node (node (node (node (lf 11074084997) (lf 3440961) (lf 11074084997) (lf 11074084997)) (lf 8338730055520019054755) (lf 106115691405471) (lf 1062977070778040516)) (node (node (lf 1812127763) (lf 3391859) (lf 1812127763) (lf 1812127763)) (lf 57727112241189) (lf 1679437) (lf 15906676909)) (node (lf 1253401) (lf 12819226791) (lf 14966907031) (lf 8389615675)) (node (lf 4228112407) (lf 11437512784544503480342) (lf 123709890863261) (lf 3178773))) (node (node (node (lf 2751668233) (lf 3440973) (lf 2751668233) (lf 2751668233)) (lf 55528894275589) (lf 12953575601) (lf 127008828350631)) (node (node (lf 15944596496389) (lf 3408255) (lf 15944596496389) (lf 15944596496389)) (lf 1044928033423917192) (lf 13758931085) (lf 17248936173)) (node (lf 119307280507017) (lf 106114751783081) (lf 123159866671256) (lf 1711436586065690716)) (node (lf 18144022470681) (lf 11585104751532957909018) (lf 14967070879) (lf 3375389))) (node (node (node (lf 95117487743109) (lf 3211615) (lf 95117487743109) (lf 95117487743109)) (lf 125905692565637) (lf 55531042021381) (lf 1925227)) (node (node (lf 117108525670547) (lf 1835104) (lf 117108525670547) (lf 117108525670547)) (lf 1053937981860438178) (lf 1522266157712302098) (lf 974947)) (node (lf 120407194837147) (lf 3557187603) (lf 16846119067) (lf 17249050849)) (node (lf 87046200935750735069642768) (lf 12953493677) (lf 141302345474209) (lf 3424553))) (node (node (node (lf 5436088337) (lf 3539301) (lf 5436088337) (lf 5436088337)) (lf 10847144912193109418018) (lf 5973254153) (lf 68726792478821)) (node (lf 7822230220957885309060) (lf 3288719403) (lf 12544182333624451366932) (lf 2056371)) (node (lf 10478164982626875818004) (lf 169328347856932) (lf 51132995575837) (lf 3449251)) (node (lf 123708011454609) (lf 35738356244527) (lf 15369789603) (lf 3473717))))) (node (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (lf 2617548835) (lf 4362592303) (lf 59930162520101)) (node (node (lf 11879456905) (lf 3359083) (lf 11879456905) (lf 11879456905)) (lf 127005338443943) (lf 12101460473105837752328) (lf 59930162339885)) (node (lf 1252030385236402194) (lf 7449468971) (lf 121510330785941) (lf 2023543)) (node (lf 14832378013) (lf 12148170917) (lf 105181121517887267174711324) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3227975) (lf 13221798021) (lf 13221798021)) (lf 29140078338083) (lf 864796144299327646) (lf 1892455)) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (lf 89464347790445215167578120) (lf 6241755205) (lf 130307497500845)) (node (lf 10330320810210796666888) (lf 26941189365801) (lf 1108007568620961942) (lf 8255135803)) (node (lf 10805829783) (lf 105015642742935) (lf 139103053652125) (lf 3326231))) (node (node (node (lf 83572548509828) (lf 3342675) (lf 83572548509828) (lf 83572548509828)) (lf 99517413499043) (lf 12953460897) (lf 9076870067985174806694)) (node (node (lf 46732801155093) (lf 1245208) (lf 46732801155093) (lf 46732801155093)) (lf 32438613270563) (lf 53331750395921) (lf 17248919729)) (node (lf 972865490711134356) (lf 11879686313) (lf 6376087579) (lf 16980599005)) (node (lf 18143888220177) (lf 9224227823600260169882) (lf 12986944728738600517664) (lf 3522847))) (node (node (node (lf 385055) (lf 3375457) (lf 385055) (lf 385055)) (lf 8412526040113757855876) (lf 125358017388676) (lf 7449960491)) (node (lf 99516071190661) (lf 59926403964965) (lf 1728659) (lf 1007667)) (node (lf 120407194820755) (lf 12282405043) (lf 53332555816989) (lf 3162371)) (node (lf 106113677910169) (lf 16980123805) (lf 9445746397715736690848) (lf 3309867)))) (node (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (lf 87650737709102135901454371) (lf 4228341815) (lf 13134568226422340206628)) (node (node (lf 14027202705) (lf 3211631) (lf 14027202705) (lf 14027202705)) (lf 127005875298467) (lf 12101532535098593280008) (lf 15906726117)) (node (lf 100615985504407) (lf 91277957943850287122169894) (lf 990910679573217476) (lf 2023655)) (node (lf 2214846491) (lf 1499191) (lf 139103053766869) (lf 3211535))) (node (node (node (lf 1140924421) (lf 3424585) (lf 1140924421) (lf 1140924421)) (lf 55528357437477) (lf 35738356162593) (lf 108203214782563847118798918)) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (lf 92919941079177) (lf 7315496973) (lf 7449927727)) (node (lf 10330573015638421454856) (lf 26941055115281) (lf 53332287332377) (lf 16846250171)) (node (lf 12819095707) (lf 1107989974220161190) (lf 1826911) (lf 3490073))) (node (node (node (lf 24740152582149) (lf 3473749) (lf 24740152582149) (lf 24740152582149)) (lf 95119098552453) (lf 6778626117) (lf 7047274537)) (node (node (lf 46732801122309) (lf 100067638165556) (lf 46732801122309) (lf 46732801122309)) (lf 96218878664867) (lf 123709085556881) (lf 1153052362330144976)) (node (lf 1269787) (lf 12953460905) (lf 14832853203) (lf 7986733119)) (node (lf 53328528777233) (lf 16980123835) (lf 123710025212065) (lf 3178789))) (node (node (node (lf 1433759) (lf 3514795) (lf 1433759) (lf 1433759)) (lf 30239724216359) (lf 7047012421) (lf 16846266603)) (node (lf 117108525670533) (lf 11068262641749675245580) (lf 51132995625029) (lf 13651140118577370775602)) (node (lf 51129505521691) (lf 12550856883) (lf 53332555767885) (lf 3260675)) (node (lf 106113677893785) (lf 16979959965) (lf 7181475939) (lf 3457325)))) (node (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (lf 15235063971) (lf 4228309023) (lf 130307766132901)) (node (node (lf 1812111379) (lf 3342703) (lf 1812111379) (lf 1812111379)) (lf 1035927981531652258) (lf 1925325) (lf 130307900350637)) (node (lf 12282159251) (lf 11745452199) (lf 990910679573102740) (lf 1024123)) (node (lf 2080595991) (lf 11437512784544503578662) (lf 139103322218709) (lf 3326223))) (node (node (node (lf 22541666230281) (lf 3260747) (lf 22541666230281) (lf 22541666230281)) (lf 29140078338053) (lf 1441187619047604256) (lf 131407277777095)) (node (node (lf 29139004465171) (lf 3539325) (lf 29139004465171) (lf 29139004465171)) (lf 792726454291169416) (lf 15906513101) (lf 16040911023)) (node (lf 119307280507029) (lf 11215908654132681342992) (lf 14564368537) (lf 1711436586065690716)) (node (lf 14966841503) (lf 9076653868811560468630) (lf 15101321435) (lf 3244315))) (node (node (node (lf 42333143932933) (lf 3178845) (lf 42333143932933) (lf 42333143932933)) (lf 125905424130181) (lf 6778560517) (lf 15638257833)) (node (node (lf 99516071190675) (lf 1523770) (lf 99516071190675) (lf 99516071190675)) (lf 129205167055019) (lf 1728595) (lf 1153052362061512880)) (node (lf 50031738724379) (lf 3691421747) (lf 16846151899) (lf 1720442135247568958)) (node (lf 53330676293657) (lf 12550774941) (lf 123709890961569) (lf 3326247))) (node (node (node (lf 3288473613) (lf 3424613) (lf 3288473613) (lf 3288473613)) (lf 56628540137507) (lf 5973270537) (lf 16846250155)) (node (lf 7822122132367603810436) (lf 11611234469) (lf 51132995510293) (lf 2023603)) (node (lf 51129505521685) (lf 12550824083) (lf 53332555702301) (lf 3350935)) (node (lf 106113677861009) (lf 1135009372759752860) (lf 13060772241828668530722) (lf 3375413)))) (node (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (lf 1351717) (lf 106115691372719) (lf 1062977070778040484)) (node (node (lf 5570224147) (lf 3424627) (lf 5570224147) (lf 5570224147)) (lf 57727649128487) (lf 5436448837) (lf 16980484301)) (node (lf 18143619768341) (lf 16040452263) (lf 1108007568621060294) (lf 1007723)) (node (lf 6375596055) (lf 93696104730988573316399126) (lf 139103322218653) (lf 3195157))) (node (node (node (lf 84122371432581) (lf 3457357) (lf 84122371432581) (lf 84122371432581)) (lf 88255274378863047984037892) (lf 12953575585) (lf 131407143297191)) (node (node (lf 29139004497941) (lf 3441023) (lf 29139004497941) (lf 29139004497941)) (lf 1044931881915957384) (lf 15906611405) (lf 16040960209)) (node (lf 119307280490633) (lf 11879702697) (lf 1794139) (lf 208915598770268)) (node (lf 35736342749213) (lf 11585104749883086422042) (lf 123160269373598) (lf 3391773))) (node (node (node (lf 918820095555379332) (lf 3244383) (lf 918820095555379332) (lf 918820095555379332)) (lf 125906229436549) (lf 125908377247941) (lf 7449976939)) (node (node (lf 117110136283283) (lf 1867876) (lf 117110136283283) (lf 117110136283283)) (lf 1053944579064430763) (lf 1745107) (lf 974931)) (node (lf 102814874558611) (lf 3959873587) (lf 9224371956933029675162) (lf 17249050817)) (node (lf 87046201075363972919820304) (lf 12953493661) (lf 9445746397716005191888) (lf 3457321))) (node (node (node (lf 5436219409) (lf 3359079) (lf 5436219409) (lf 5436219409)) (lf 96218610196643) (lf 7046995977) (lf 59930565189677)) (node (lf 1237015) (lf 3288719399) (lf 12544200348022960848916) (lf 1859795)) (node (lf 10478164980977407000588) (lf 169328347856916) (lf 68725718556701) (lf 3457285)) (node (lf 7084274890716363292816) (lf 35738356244511) (lf 15772475619) (lf 3506485))))) (node (node (node (node (node (lf 1335429) (lf 3473719) (lf 1335429) (lf 1335429)) (lf 2885984291) (lf 4362592287) (lf 59930430971941)) (node (node (lf 14026940553) (lf 3457387) (lf 14026940553) (lf 14026940553)) (lf 127005875314855) (lf 12101532530699875680264) (lf 68726792233005)) (node (lf 87421443301523) (lf 4228243495) (lf 121510599237829) (lf 974951)) (node (lf 14832345237) (lf 12148170901) (lf 123709890978005) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894275619) (lf 864796144299262110) (lf 61029942616103)) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (lf 10920940888539839889416) (lf 7315497029) (lf 9298226494919463764140)) (node (lf 84628054144109948558278664) (lf 35737416622125) (lf 1108007568218308758) (lf 16980599019)) (node (lf 12819112095) (lf 135802505322663) (lf 8265136760400524181660) (lf 3375385))) (node (node (node (lf 92368641532036) (lf 3375445) (lf 92368641532036) (lf 92368641532036)) (lf 125905692565667) (lf 1153027620231053472) (lf 1908841)) (node (node (lf 29139004465157) (lf 1277980) (lf 29139004465157) (lf 29139004465157)) (lf 58827831877675) (lf 6510223377) (lf 15906513073)) (node (lf 972861642219094152) (lf 12953460909) (lf 6107586587) (lf 17249050845)) (node (lf 35736342732825) (lf 12953542837) (lf 12986944728738332016672) (lf 3178785))) (node (node (node (lf 148437157003280) (lf 3408225) (lf 148437157003280) (lf 148437157003280)) (lf 1368103) (lf 1630279) (lf 109412288176133265261609002)) (node (lf 117108257235077) (lf 59926403964941) (lf 14698569875) (lf 811091)) (node (lf 120409073901723) (lf 12550840499) (lf 68725718605909) (lf 3195139)) (node (lf 123705863954585) (lf 12148121757) (lf 9445746396616225063072) (lf 3375405)))) (node (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (lf 11208532131) (lf 4228341807) (lf 13134550210374361710628)) (node (node (lf 7674638256168252833928) (lf 3244399) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 127005875364007) (lf 876635) (lf 16980484331)) (node (lf 10671562903) (lf 11879702695) (lf 990910679573217428) (lf 16577781943)) (node (lf 2214846487) (lf 34638307680295) (lf 121510733455517) (lf 3244303))) (node (node (node (lf 22541666164741) (lf 3490121) (lf 22541666164741) (lf 22541666164741)) (lf 29139809902597) (lf 1441187619047604256) (lf 108203214782563847118798886)) (node (node (lf 15944596496403) (lf 3441021) (lf 15944596496403) (lf 15944596496403)) (lf 128104447402149) (lf 100344827939109294114897932) (lf 1648378493627318318)) (node (lf 10330573015638421438472) (lf 35737416605713) (lf 5973385241) (lf 16846119099)) (node (lf 14966579355) (lf 1107989974220161174) (lf 6510338139) (lf 3522841))) (node (node (node (lf 24740957921293) (lf 3490133) (lf 24740957921293) (lf 24740957921293)) (lf 125905692598437) (lf 5167947781) (lf 7047258153)) (node (node (lf 83417800140907063963435012) (lf 1474612) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 102815948431523) (lf 14027432081) (lf 1153052362330144944)) (node (lf 17044376608787) (lf 11879653521) (lf 16846135515) (lf 1720442135784570974)) (node (lf 53330676293661) (lf 12550840493) (lf 123710025113761) (lf 3211559))) (node (node (node (lf 11678236816) (lf 3195235) (lf 11678236816) (lf 11678236816)) (lf 56628003282983) (lf 4765294601) (lf 15906726059)) (node (lf 117110136348821) (lf 11068532859376786292772) (lf 51132995624981) (lf 2056439)) (node (lf 15944730714125) (lf 12282388643) (lf 68725987057749) (lf 3285391)) (node (lf 123705863938201) (lf 864793395117523100) (lf 6778806307) (lf 3522861)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3375425) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11476983971) (lf 106115691405495) (lf 128108474179749)) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (lf 1384489) (lf 1925339) (lf 16980484325)) (node (lf 12282224791) (lf 12819226795) (lf 14967054535) (lf 8389615723)) (node (lf 4228112411) (lf 11437512784544503578646) (lf 123709890928797) (lf 3408145))) (node (node (node (lf 1677860873) (lf 3293515) (lf 1677860873) (lf 1677860873)) (lf 55528894341157) (lf 1441187619047604256) (lf 131407277777063)) (node (node (lf 46731190509587) (lf 3359103) (lf 46731190509587) (lf 46731190509587)) (lf 1044931881915957412) (lf 14832738501) (lf 131407344877742)) (node (lf 88520954929289) (lf 97318524526761) (lf 15101272217) (lf 208915598884972)) (node (lf 8191210140627843104918) (lf 34638576050203) (lf 123710025195679) (lf 3277083))) (node (node (node (lf 42334217805837) (lf 3277149) (lf 42334217805837) (lf 42334217805837)) (lf 99517413499013) (lf 46734412128261) (lf 15638241449)) (node (node (lf 117108257235091) (lf 1572928) (lf 117108257235091) (lf 117108257235091)) (lf 129205167022243) (lf 6107603027) (lf 1153051262549885104)) (node (lf 10404368998033204142098) (lf 3959857203) (lf 14967070875) (lf 1720439936224313406)) (node (lf 53330676293649) (lf 16980074669) (lf 141302345474257) (lf 3375401))) (node (node (node (lf 2214731785) (lf 3457381) (lf 2214731785) (lf 2214731785)) (lf 56628540203047) (lf 7047094341) (lf 9224444023324234498218)) (node (lf 7822230220957885309074) (lf 8707655931444491223180) (lf 12544200349672429731908) (lf 2056419)) (node (lf 51129237020685) (lf 1482805) (lf 68725987057693) (lf 3391749)) (node (lf 123705863905425) (lf 1564735) (lf 15504023779) (lf 3391797)))) (node (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (lf 24741763391523) (lf 106115691372703) (lf 1044961022799544484)) (node (node (lf 10134659219) (lf 3539315) (lf 10134659219) (lf 10134659219)) (lf 57727112241161) (lf 6241787981) (lf 16980484269)) (node (lf 13745439023113) (lf 16040583343) (lf 999917878626533526) (lf 1007707)) (node (lf 6375858207) (lf 105015642841255) (lf 139103053717709) (lf 3211543))) (node (node (node (lf 92918464454789) (lf 3178833) (lf 92918464454789) (lf 92918464454789)) (lf 95119098552483) (lf 17248559295) (lf 9076870068535266394310)) (node (node (lf 46731190542357) (lf 3473791) (lf 46731190542357) (lf 46731190542357)) (lf 1044931881915941000) (lf 15906480269) (lf 16040960177)) (node (lf 119307817394313) (lf 12953460911) (lf 6376104027) (lf 141304224768221)) (node (lf 35736342749209) (lf 94905178124557991190806554) (lf 1843297) (lf 3490077))) (node (node (node (lf 918828891648401540) (lf 3277151) (lf 918828891648401540) (lf 918828891648401540)) (lf 6641602578041397330052) (lf 125907840311429) (lf 7315742819)) (node (node (lf 86321931657349) (lf 1884262) (lf 86321931657349) (lf 86321931657349)) (lf 1417261) (lf 14698586323) (lf 974899)) (node (lf 120407060603027) (lf 3691405347) (lf 1810525) (lf 141304224555201)) (node (lf 87046201075363972919787536) (lf 16980123829) (lf 8302034753247350751392) (lf 3506473))) (node (node (node (lf 82209907429036952849055752) (lf 3408231) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 100616656707747) (lf 7047094281) (lf 68726792478765)) (node (lf 30238247673875) (lf 4228259887) (lf 12544200349672429617172) (lf 1859763)) (node (lf 10478164982626875768844) (lf 1387137825643986964) (lf 68725718491165) (lf 3482023)) (node (lf 8264866511433774596240) (lf 4362592315) (lf 15504007331) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23a551c6e309ed2a8600d8140953f1b7c36e8a82953b1fe41be49d181fa14823fcc7f913a21ce254dc0fd0b5a148254cc5f70bf21ada54bc67305b52a5612a861c95270b3c10d4a9186ae0e02547c8af0e692a3638a87528ecb22943b28002951703fc0954a898e2a1cd2543c6ef0d3a1d22542c5230a4a138c2de4a8386fa2a0649784f894ff13742894a7d8e3615dc39c48399072124253dc37d14f31fdc0924a7784ce0ed253ac12d141a10e2539c12f0fee0df2538c355073129be2c6855c92e30ec41d7831b12e129b627280aa94d70e2c380851094d31b94374873b14cf21dc3064a658be217cc4774a638ade13e2530c6e309f1297e1aa837a94bb040407f88f894b7099c1d84a3b88a228ea4b6c6eb09f11f764b687dc94b31cec512c84f09f126060e485c892eb1cd443bc98110ed1ebe2988a248f5b25d43d647ab91461eaa3c2c7850f5d1e363c6806694af239c415437986f229563fb812e947f086c1fb8a3e94a71be42f384b10a19294640d880513fd1dfe3bf87dc949f042c0554a4d850e0eb2525c8fd05551f6e45187da9493194430e4a47817e2892522c43711fb23f43ed4a43822a0ec2419c833092129060e38432947f0b041dc4a3d90e61f6251dc5eb0c1528e637c86ef146f04442914a358a5a07540944a33819628c62b88a2c945f183c37384fa945b14ac22884fe944b07245124a2b849e1872514c44909fd289e2978a25807604ba511c111075d2886329861c943f031427d4a1d869a1b5a50dc1370569286613f83ac942f11743104a1584560aaa41ac8570edf12443b78834942709b42048394942321b43d64a0f8dee17e44788748941b23f43d5477b8ff21fec3bd877f115e21dc505c73b0dc21832504c357124527962fb865313c9281e4f78255140528161b283b094070aec30e861f09720074231492983ce24a2500c111076127fe3858271072927f64d4873693f7194c15b49f98c1a1b8439b494586aa25124fbc2710c9a0a9a4a3c1d5128e1cda4f8c58d13e10996062838284c30984003826493eb07d41a584468f3706a4044806e81a3000c0688765114a1e6a4f9c45d0a1927c626f851293df0954230861e93db1ac42fe863e93d716d4271851c93d3043403749e7880610c24f2c2430c39278e47f88a893c30cf403749df8d1a17e430d49dd81ce14424edc351067e01ba4ecc35706f5275e453876693ab1c5439b49d386ae0e0448a873693a3228c45749cf835e155c2de4757818a14bc1be86eb09f51d563ab86d90ea9273639083b893971b7c372875293931b8437289c78c1e271647b837a9387233c11888dc930f242421a47818f020e0437286eb0e7213f4427c8af1097228c42547818ff21ff43bd8781115e213c4c349c18e1210341cb49bf8dca1ce24dec34d057d26ee18d82bc93731c441d749b78bf618724dac83109211efe3c087be82b305640db49b381c626c62d1841b89ba143a20cc41908350cde19b806e935f0d541c049ad8dfa143a4d5c7270e5212624d4c753134f22dc45449a5857a083c15f49a3882e0eba4d0c28300dd267e49784fa933b24bc1c0499b8bee186a3dec8ad0f79266621c899792be0e0a4cac6970c39264e2af874893230d1434f86d683fb17742f381a903f9263e25c84b70e91263638a86830e6d262e2be89898e361ce24c3c4fd130b1b8c39c49838de218724b5c2f312d61cda4c0c897116125fe13f836f076125f61bf897b91ee183a20dc41b00dd25e643b8897109925be141896f083a25de37a83b292eb21b44594973862225c60d3806e92df10741d5496d8efe1fea3e0c7850f8125ae45887ed912e1fb24b4c33b00dd21ce456887292cf137c28749658afa1cea4b1c79f0f67229c3d947e9915a1fa24aec0dd12b92586217837912bf239c40c47e3914e1f8a4aec4e1015521d6451887492b70d3436749598c521d424abc6270ea1240e1fc890292ab22dc43249538dfe187a4a8c8ff0fad253e2068752929b019c248878d1003229c41847878f0e2002281c6fd0a06187a3c3c787102e10ca4a5c5970a1d25262ca850e928f242421c494588062406480843090d721b443548ab8b8a22ac456886692871374291480b8f0a202a4a0c571039e171245bc8b9116d220644088a3117924fe3958702927b17dc329864092770dac0d5c369001502960d580a5023124e645e88059146201249bc37d0fff1e143ff493589ba1472499c12b0fef1fdc45687a8926319e439b48998dda1ce444c88b9115124be48987fc925b035c270850e925715f439c492983ee01ba493c78709aa209e44c86ec8f2b209c3bac0670eea1e52492c5770b89248e114837a924308dc1bd491f842e0a5248ec1e903f601ba48dc69b04b2187248cc23106f5245e1ab873b06fa245647588ae92271e04427491186ae0df2487c029011d242e0ea890a921b2424219490b88661ce4484c819120f22b4455490589ce1c0a43ec8b910f9240e385832b04e210bc480c395102e23fe45c880091fb228c40d48fb82fe05ec029815302a223e600180670ece229c3c6476b80061da63b5876891ef1fec47ac89710ed23ce1aa837c903f1e1440f4849915a2122478c5890b321262477c00309221da4450883291db16543a448eb8ef61fe2474c71b0e6d239e45687f691cb195414382bc91c709c431786e90729) (q (ReplayFast.packedGroup 6 0x284e1ae8a1296eb0d740808b74972b099c1d64b93906617bc3b54b91971e25340df840708652e3e194840508612e363f1878c97171c3c2ff828d0c812e26198894c970f04140964b85881a1d4219ac0670fe60cd2344c689111712444454b838f66055a5c0c3bd0772065c0ab4b7f8662074421c4835906a16025bec1950775088e2f7822296f300dc0974a1596f21dac0178a1496f7055c1dd4b79843e09a415149b5872a26d41cb4b7783a21df2596c12d165a0aa25bac40b072d2dce2d6875296e307542194b6f889218825b6c6970e912dae19682aa94b70a9c07e8a5a96d300d40e2812e96cf1a7424c4b65882a104c3c64b6390da20ca111c2230c1929de1fb8a7696c307440974b5f839e10ca5aec2a3001e0aa25adc3010ea115862b085c490af127c24e84fe8b071dbc42b858296b31d9c3e7454989ae05542b48b4f0a912d5e5a785b296ab06fc1fe843287f70ca41fd843096a7216c2d94b51837e06740944b4f89ae14fc27c4b4d89ae15842d7854893af275c0824b398e42067459c4b4b8322064c3a94b49959207725a3c7210b622ce2025c2230bde13c4413402782fe13fc0258449004d2d16354864096871c844134b4186ae2bea59fc7d104f52cf638388de9677135c2b084f8967310443a94b378bfe237a59ac14d0b5a1572599c95f06f52cc61ff8a6e965f0ffc52048798c1e21ec43c87ff12260dfc3758a1e965b099c07e83b4965709943fb8a2696530314593c91111ce2064592c3ff08652c8e1ff891103aa2c864af8432963f08a44cc4b1d880a101c3be4b1b8bd6192c3064b1990f6183a58bc1d508711a4e351869309312c56116860c96270d9415582a9043a099c1c583b1015a2c4607e812a961f212427f4b0d819a23ba585c4510c1d15b62b0856d10712c2626384c316052c1e2f58630960b06b40da855c960716bc2d8894c960300d40e9812e8be70b142f9820c95ff0cb402782f281d7136427c40d981d603640054afd94de2064473892295f703141be4af98cca2bde0338af591261aba579c6650007000c578c7e505952a5e0ab8963020529be1958430949f1034384835d138226d41ca47718192014c229803304561dc24dac26d136922e601d88b8913b102444e49d3858623e24dac26914b9240e22984fe917304ac3d388ff138122b6134821f054d1e563ca8468914f187c30e84b908c5229616289cc91472834097478b809e131c3c548a1845a0aaa44fc709072922761ae826d05860e5436c83b891371be4287489786da0b3c11f827f04361bc41d883ad021a1084037804306860ad2448c355108a0df4444c8e71005221e397855c910b147c290870d08d5220e2fc87028f9b0dd43e6486f81ae293a436c35906b61daa430c5af10721dbc3cb87730bde209a0b1c37509c2041c0b180aa90a71c04289484586aa0e5a421c35507291f361b9800a847b1d943b587cd10661a0411e48418d22126241ec71b13a520ee1ae8902902b1ca45374773902a1dca3eac8150fa91ee640a87b88f4b20543d2449190c21242033c86100cd000e43080028edb22443b644db9142136a3e8c8a10fa11e8645087a0904b228441245f5914e17d2410c8a713691d9e45387668f3b229c3ce4789914e1e223c1c8a50f051ec645287b0834320840d040179042005a3f0c8210fc11fbe41087ee8fe3228c3f8477991461de2416c8a310591f2e45687ca8ee322b43b8480f915a203a3c5c86d0f1520be436882e8f87225c3e14793912e1e4a3bbc8970eed20de44b88828ccf22e4333454991721522186c8b90619083645c820c8f1f22e43c746ed913e1bb23f8c89d0dd91f2e44d86ec8ccf221433347c59112199a3e1c8870ccd17d643785f48a93214c2a444db9082136a3ccc84509b51e5e42184da895f20ec2574793907a12ba248c83709210c363f8830c841b1f2c10641a18f8a06823c7c7c3034101fe3cb807e8f171e6403f40678f26019a3c1c78b00cd1df63c78066802f1e0c00b47798ef2005a3bbc77d002d1dc63bb801680071dc4001476d8eda000a3b9c773000525163848944948f14ac5234a538b26294a537c4df14dd27061ae89c0923f0c5448f431986322a5a577ca610e712bb63d187918f22019a4ebc00313ae1e7a54ec57d15392bae1ad8359045e1daa400c5b30922200442d47678ece000a574c03f05692b9e13882a6902720844094ae587761fd4406c8b9101925ce044897295c717ec10d4ae18dd2183256fc115075d209e45c882686930d2419c806e95bb041c56dc4e701551da6066842582ae000c3b487b4884710940368422906312443578831114e223256cc5210dfa190256bc711022e0eba56ac96d06f92b4e48a8382944b289439c4ad18222147a567c4b3097a1b4a566c69b0c45086610c8702959713c427b4ac99592019a0ecc06703b22b263c588a50f8d2b1e386893c958b1a6c1278622958701ac0348428953b032c54e4525821e16e428fc51f0de61492560c7150e712afe01481428f2322443c84abd86aa27fa55dc16b0b551f763ee82a289e31b9c278860e957304442904ab7803a187a4d0c3af075a04344d04ab582220512559c10902812ac614183ac8ff31c543fc40f9804203e2557c0fd02812ab62a6854b0a392aae20f841d00dd2aa6534877b06f52a9e1aa892292d30d2c4b44aa58086) (ReplayFast.packedGroup 6 0x118466285f90b42163c24c4ccf8a22143c224855f1856182a666c5110a1e12dc2324ccb856e006c15e4cc9868600fc663c24d057d28661b78a18998b27bc07686fd0a25330e14383b0996f32dc5124c8f8a5a0d5c062856f191d30ce1438641075a0ec40d88c3299831c1c20286ad0ea132fe12a82be997b12e436b4c03839e15c46014cbb817e15f45124cb9922622bc5304cb78dd6323e6478380996b22ec48387349967143c658c0dd001532be457898c995b1ffc5484cab8e122d943c685b10ea5300e60185c4995319e436b411386e22aac089806e994f1eb40934ca586ba10341ce411382260eba651c1d7085a0ee410382fb11f132861e983df11aa0ffc46b4c9f83aa320a64ec0c1006204ba164c83305921df24a4c533129119162fe86b10c89278e1ae89ff13c61ce264dc41f0b7932661b683ae992f0dbc14683b0992b011c0a44c93828a00640a44c918c7211aa647c7fd11d6244c4578aee90f314bc3278878991b0adc04282ba99171c542bb88aa94870dc4521497784aa090c00543ab92ee0eaa644c4dd0a6616545ed4ae586ae1c6c572837a990f1a8c24c4c858d3a1a3c24c4c83807614c40974c81862e0c6c10d4a6194c21cd263fc5650b5e17125c9c5ed17250ece1a5833b155601bc08683b298fb044438885351285299e533898c989315ac62449e98e1e27a263dc14b034a051a63cc287057a052c0a381a5069d31de2ca8c758a1e1434056844912f60e0a17fc2ff0b92171403e819f0ef931ce18082fd0c5d31c605a837c98df089c3b54ba78ca2266a0f8c651174d078e0f881e298db0d3415b45a58d6217f432045918b221692590c1070281078e0f1806e945717dc34d8a2a8b4b169424c4121934e1d4208fc11f02422c841be4c6b868a1b3a634c22518791c5e38b867f0e6d319e0dc8446930b15bc2968a809217241c424856f130a242a632c06b0089318e136826911f1310e1be8c430e7131861a3869b0c36187436b825b18bf12c423149558ea625542e24c5d8ea224e41cd4c5b81de252a62cc4d50a45315e5e7839898ab0a6445a873898a709c420187090e2a0d544218299100622d446188e70e6e1ce43a88a8d1232248c25586ab18a314fc344429986aa207c3ff880b053210c2627c9070fb1313640c89070ade1ce2625c56318931c6439c4c478e721cdc255856310650a661ca829906f529e653c8382988b02f40e38a5594aa0e0a621c0ad0abe143a620c38306f630fe060886c987b1e343be876710da02c41be4ae195c20dea540c0c5150222d445787ff10962b52540c0c5137e1ce457d86e3150121e62288878979308c430989c9179130ee202840712992bae1c18aeb06f922ae4558738987322dc5464c37886628340964c358032008415d492583922492619c31f084d30c633d89d4985f124c24a85ff0e621c0a601cc0310cd30b6074825917e930ae43b873c985315dc5604c2793aa100c4864c258892182a611c36f0e1e0a341da4c218bd62f2a304c6ed104e1ffc42388a9070213f4304873a983f17ec30f861d0d46118a602cc0516e12a1628f8523150a1c040da8ad6980f301c30d4c1d8a32190a60dc4dd0a1930662fe8702982f039c2888c15803a051a609c58d0a1d30463738610965703145954c0f8dae1b3418986b6981b02f43d74b1b84622c6a605c6eb0dba26d2604c98f180f00942314c0592be0df248cc3551231300e42484f898030e0c497c7f70f5d03ee4978a2c81ef03dc00280fa97ff0314448497992f213da43cc0c510f12ff641387f497f70adc15d808500892fe625b862297ef091c12d800a97eb0e2c5358bed86d60da45f64bf381fa2fc62d688849497292c21c4bef8e02143a4cac65713292fb6230800a97d71fc4457440188022fa60e1843297cf0e641ca876d03361e8c0814be5925e0df2451c4510c9e28b44bc8612801f03044cc8439001e228a16dc31505b5278611d837e85b7085c16d434f869e27825f1c35508060e5a3abc8e710921d5a4d1c3650759267e1b689a290f308c443c86e90dce1e264cf837e80b305ec0bf819700b21e243c64879846221e25f0c1a502312f7e29c870117bb165c071850e97b714342878bd9804611925ebc5930996179a5eac02f017604ba4f4caab075a0ebc14789e8974719f45d14bd38e2204444a142d785ae086a5e8c36f06e2002a5e7c35f06c21d9a5e6c92304521fec3bf89f697972c543418bc991ea22c439b4bbf922a0dea59dc52b09fe2cec278c44b1299012e295856f0e7222bc43a884b115211443278a2d177e2ea427b86810cf61bac36e84d909e220e402582330ee52eae05f857d1756262a5e3c03b0c9a1c2c13889f7115a0e64154822b178b0cb452e4bc3922a262258ac68316292f0618e8290977f11443278bbd8c161b9c27b4bbb8776026c5dcc3b9077619840ab87b910712ede05f81c7144d2ea626b856717521ce25dacbab0e692ece1b2838a976305440dd817a921714b4531440b8ade242a204c40b08121df25d7c4e706d61c0a5a6c15516992eb635486cc975722bc42584fe975322bc42584f6928f0cac4a34ba78bee246a5d2c4d909f52e465bf8b90974717b458a4b9d831e06742e243fd87fa2e74219488d911a1aba5d0c2fd06692e7e184830105452e760c683ba9737063c0954b99860220c25cbc5ed0c15))) (q (q (ReplayFast.packedGroup 6 0x23645c38d8311c10d1e1a388ca97e315c45cac3e5118d258e04d815712c604125c8c6510bc2179c2dc85b50996126434686b113b61b3a5c3cd850e0e237c2fb86df15f623ac45789d50cf21b743fe89130a5e287c224861b126f194446f45818e121c1c36e86df1afa237c2c088d9018a2bec3fa87fd11d622dc5088913103622bc5c78b7f13aa2b0433c84ab0ace2e44618867f0cba23744658651126e14a450f84490076289c311812b037e096c123877d00161e840488104926f237438488d10e0a24dc12d824700160dc408a83af07ee1d542728bf0926f1c1c46f8a4911b916065c388db1afa1b6436f85810abe165c42cc739118e22d405e89368b032e1c46d853309ba35f442c88eb115e160456048598dbe21641be4581970e236c29984dd1afa2754255803b0b022166056850e8b031b7c1be88eb10361ff4508870911a21c142c08b270866049446a83f701fa32622c0c8eb10362dfc5c787fb0efe1fd445b880d170e236c29984e90e1223441bb870711be1c140df81c70eea231c42c88950b0214f4247853f0a8636244e186af0eaa0fdc1ff842d11aa2e541504d8989ba1b6436f87050bee306c287846108ba036c005849906de0a3438183ad0e5a0fdc1dd88d49afb35f44704d8787b223526bfc8510ffe2bea0c1c9491912008c4c78a53030603ca6becd7d170e10ac14b87090e0e046c1bb870511b6237c4688d7f1b06236468889490a1a361c1b88115148622144a183af051e18ec2dc893f084d361e011800b01e60dbc2ff828d0e061c9c394872b09320c5c22e83ed04c1360e36e86df15f61ff44898d83089214bc50f4d839b06361643c88dc9b071c1c6c0cba711bd35fe38388df170e236c36e86df0a5214cc46c887911ba2bec3fe8913143e11245d34d7d9afa23842af859511b203142978a9e9afb236c5c3c531170d35ee2878d7980462f425c3cb87045208c410e870711be232c46e8d778d3629223a6c6d911561ce43a6890c9aeb075436c86df164e0ffc59280b1102e2074406886b077617142a2876d0b621edc0ab4b8783aa2e1c6b9c6df166610e21bcc6df005e03041bc47f78fee0dfa2e3c8d9118e168c470449f8b8a127c2e34b878662075438486df06f61ff44758a1110362dc42038b1d0f42320c01d80b1170d35c605880c10ee5356e29a8d5a9adf127c4a64d3d9a7a0e0a6b6c4e1001535ae27b884f0e69085e10b82909ad3094c4ca4d6784520e0a6b2c7110759288e3888a229ac709c41c94d4186ba350249ac5351269358638889349abf024c1cc4d5d865e25326adc0e917e9227e1aa8403113d356632b825318d924264f3890913a9355e11889c51635240613389009aab337c679806e9aa710c4484898c8737257c479439387361b7c1c94d518ff623ac47a88af13f1353e3878d4d851a0eb26a5c8bb0ea135263fb81289a8f22bc37488750c192a6e47f88b7168a2a6c3a94d4581721d9a59fc0c511892a4e59f8b1c86870a04549433786860cda50bc2470d4a285a4ccc0bd038e26626a1c43112be24626a0c40d113d34fe4738907137e0df269ec0c710d934ee06b84e10a6a042c28788850a9616f403481a9008e050a600c0bd180112d636a84b50d9d34e611a886c995f23ac6574d378ade13fa69ac35719a934ce3a9830b0e9d34c60e98035025934be03388929a5b1a0c695c451177934a6424890714c1349634182371a492a263418a889a4f1a3430e4d258e362a4448a873a9a471e443d1810498732dc461c88169a431ffc6204c3f91ce241c1c1837b187e339218bccdf075a086c18b8426959308bc110876a83b72b240ed4be3939627fa549c3730bfe08fc54948a18c9e22825a2c70917c521061338b448d431a844204d0b836a16f2443c2d10d221ac433b416182c2221a63cc0430281252626e894885af180416b4c2b8e22342a60fc65518f12f361aa8bcc91c7192461547258e16238a2a4c7250a9128ae3288a2a8f17001c60f41cd839a1e2a1dfc363077d2ea638c8ba8969b1c945a645f386c617ca67ec34319f933e637a8cf89477192451d4ca58e12329251bc711146d29262fb8a4885af0dcc16b486f89ca21ba5eec53917b9290e3888a4299d31c446744ba78d2e2e9a0b1c0d702c50efe38d82c5077d347e37786f1062e0c7c33b4a298dde1bc45b686970abe28a430d4d1d842e0a4a689c0e504a20e2a4f1cd1302891e1e3c3884287f31c6c1fc89e29a37245439e4d198b0e164c24c4d1788aa08ec3074d15828a051c689c083008d2f763798bdc9a23137446c4d0f8bd619243064bd38a5214c429588c517a62362686c0db118d342e01f846b19d2002a684c8c31a0f204c4e64ae986962ba2682c80d1399340e0628d0188a213ea67fc41706da0eb267ec24d15d133ee66582b7047e002a5cac36d172933e638083a30a4d33de12a84610c4533d65558ad700dd33ce1b6828308420eb2678c7010a3933be1a5803f057d2c1e3248b0699db11942894ceb835a109a674c4e5022a149a673c6490bd62c2a263c4c703ae1722672cc31188d254e00c801d12a60e2a671c4c709193386226845511dd337e1d881b1075933764e7852699b71c543a74cd9803a0ad266bc54307752ef639d88af109621d45de4cd5846e0e02615c56f185628ea669c4e119a21c041c54cd1848209440054cc593de) (ReplayFast.packedGroup 6 0x237c38286970bee2e9c3288c5f0c3a190c012828d08c6002c6ba84931a1633a239fc183118a044438388df11920ddc36f8705150a317c46e89c3138a1cfa62fc183118a044438388df0dbe1c1434b85f7174e194430e821d004a0dec5e888eb075e0ec440d83f7051a18f4218800b064634ec62f86d0923b193c307844908a223646888c1b0a2224742e380ad11aa073c5934d738e0e237c36f86970bee194430e821d06f623ac40d8d7b118e073c6b98b250656127e24f88d49b0b14d446c8d7f8c9e2c2a39fc6db0e0a193c307844908a223646888c1b0a221cfc2c6859f01ce12645e88c189af70f641f688d51662232a4e3c4510c9e271a6bbc11108d62a126bacbd115be002a4b1c19512c5335e1438ccb17a131de32985f713de2e82619c8f70c212f6653e861e97432f443814b9189ca1c0a5c3c53314fa306a599c59509ba14cc2e04b238b2a137429987031af6306a580c4c10da529f622e849894f717ec38146a588ba1a943114a079aa20dea4fdc09f01e524be0cd812c90ab306c224848c8f6f083c14847af8a5e340a3b2c0fd128519d637e86790c390dfe33a821a86f325dc4fd4341844e08f2131c24d0572007400c851483071c24468870711be0de4464828702361b7436f8a4304c623740c1852f06fd060e38488d10e0e237c1bc88c9050e060c08d83411486098c46e86df11b2344429987af0eca235c42a88b50ffe33543db47658682236468885330f5e1c24468870711be0de446482870306238408d8a4304c623742df86d90dbe0df43fa88eb0eca203440d88af11aa2cbc56089d518620ffc2558cd710691ebe05680bd1296231a3b2c70911a20db4470870711be0a1c38287f511d622dc4578ac113aa157c33c850d1362161446e8465131a12c432a88cb06860d1400586d1022a1aa429083b50b5a0fdc3aa43418306238446d876511aa1ebc46b870911a21c1c46f837911920a1c521811b10aa22d43ff834111961b7c490826311b90d061438a430682195467d48558e12234438388df050e290c470826311ba26343dbc655069a33ec46547af86f21b6436f81d516460ffc59280c10162205c40c880d11ce241c1dc83bb06f62b044ea82070cc20b942a1823c8ecb1c24468870711be0de4464828711b61b7c382836d19fe0eb446b8d5507ee2dc440c88e706f6087432a8c8c8b0b17dc22e87030e5a1cbc24c41838dba060c1bc88c90e0e237c38488d10a5e046c1438a4304c6237468188510ffe1b7c57d42638ca61eba0c1c70911a21c1c46f837911920a1c08d83770db61c1446c8d1104c614cc2ca850d1362290c005836f0bfe1c0c39387290e56126422e88dd03061d7c61983170c8e087463b449f87ae232a131c7050e0e1c243998d1111a2237c1bc88c902360ddc46d892f0b0a235424f88d7050e290c32a834d0f5e0adc67d8ccb04c60dbc2ff8c1c893f14c436c86df03aa0ffc24f8b228b0b1c24468870711be0de4464828714861b7c382836d0e5633fc6aa83ad0e06235c1fb85f70bfe075446e800b19fa232c11b8b330865127e59280c1017a02c440b8819103a2034473886b07720eec4ec82071aea1d943b6854310aa1edc2c281570b62127a497c8db0e0a1c1c38488d91a22234446f837911920a1c49988d50e12234438388df06f2232414388d9125e290c688811b06ee2c8c46b8655069a1ebc6658ccd07ca03ca4d8c50d0046143a499c36d0e561c0c2fb85fd0bfe221c286850f0046002c23281150926148468583b4925f02b405e89b1118d24761b6872b0e0617dc2fe87f7110f16342cf84988fef1434287898f17b11ebe2fb8977140e2fea2c0c087011a0af21bfcd7f1a050de61bf855f0f5e0de41bb89c310b10dfe1bc88dd170e16042748d110c9e1ebc1bb89c30db61b7c2e085290a66236c1bf80ad0a2611244e3437f8c9e00ec36d86df06fe1ff43fd8a110efe23d4580812b025e0aac1538b15031e2e822aac5550e051ebe1bc88dd06ee270c5c384e91a22160446b86df11c21fdc2e38595017a1ebc46d47f78c9e1b7c1f185c1119614cc1f2892311b6231c3fe80bd12651ebe3fb87ae8b831b6c36f850d0b82143a42cc6df0ff31fe41bd48258bfa1cb444345c1815a11244be43798e0e237c42c88d5125e0de42af8bc30dbe28241bd88cb043a35da1bccb8709d2344438488d10e0e237c2c088d702360ddc36f870500760de446d85331836143c23080ad0ec22e440dc81f303f629ec07980fd06e22474555828f07690de638388df0ca224bc42c88d50e0e237c2fb858111ae29f4298892f0076216446a870711be17dc5c3829706ee1b6436f88cb04520dec3fe88eb105e22bc4c487170e6e15cc2b18c470cf220e4412861b0c3a11a4224846104be121410185c114e60de4058877294fb1b7c34d861d043a0dec47588af14fa360e1f088c694af295c1bd492f970e13a436f88e11b0616542e388db017a24bc1be4d838e0e237c2c088d7170e1d745d38b6d1afb11744d5493394221eba42cc70711be17dc5c384e91a221c24468858111ae1b6436f8705082e0db4381872b0e5a1cbc47084991266157c2d08858926711742fb86df0a1a144c2948533015a236c01d8d7d118e03b406d800b142e308c46580fd045224cc1bd4d7d8dbe07245394c1d983a0ec252dca5b025532661f188ca970f)) (q (ReplayFast.packedGroup 6 0x2c325f4c40717d134f669e837a974f2e9c25b8986950b27644888431045e2a1264bc5bd0a4d2b2e3878c96945b11444398849159628b26cbc1c30b89261e5d3869708c6009452445c18e1e17041b28987050e281409ac109026a326e668838a930f170464d88c71b22236c46b81cf11920d943878571022228141d7828f051a0fdc6c9838b1b2a109c1e983cf11c2232c38a87390656261a6cac069034e050400d80469b270354072800a993717043878365027203840888a05075e050414780e107a20e2c213801b1935364629a88d89a9b21dc3094c9b80d2011a2e0cc03050e1c3c2e048fd90622e3c47e8b9e8e9f34cc418874e94db257c4ec4139827229b2491c431102e206445b88e71396248a60cc2290c9e2f2c34186e9140d300e2948535119e236c46b88c911b22a7e54f88c7039e032c2b88b2711aa2df447083d71777232c58fc32b163d2df60658715153a1bac5124a9f953e23841f683d91196235453bc22914ed2a7e2b787150e7222d4459881f10d62e3c2638097045208bc4658a9f167b0f5446a496d953a032c4b640978e2a15bc39c88b50ffe22a445b837b0706025c1ac80cd0ece1dac3c68b1d0b622a3254fc7150ade1ce445a87ff103e22a4406835707fe2c944ec891108622a1605c879a94ef27644af8b3088431c3c1478421076929b60f5897093bb139408a80ab139e33a23c4cb7d17751cfe1c5825119991b7e3938c188db717fc53b415d82ba02aa31ec1110a6a305c00544cf8196300a1d9c1110a6a324c5e842c98046187a01ec0df007a07ac0a142a5850e0eaa0c1c46113b902160428b3c82db0a1c1d94085854a23840c188c502da1b7436c86df0e0a1c2446881111b122a7c46a80850a5214d429b88d911b615bc4c48a25115222bc056880d1096050439f88dd05920fdc55583bb007a05345e883b1051a29b400542c98bee1c1454f83af0ca22a12042c70502da060c462870911a2044454f82c91b2205246498aab010a021c5e883b1051a002c2728a370c7a18e436a42a5830623140b686dd0dbe0f8c26788cb11ba08dc15285290a6a23642288c9b0f110a9611b870502da060c462870911a2362446a8111153e1b6c36f8d910292324c0a283f7155600a40218bd1015a23241d8838104ce1fd43fd864f101a1dfc47a860d139a0b8c1524a9f83ea2aac6a68d90899f1c140b68183118a1c244688a9f09d20b2434b8ba70ca229240128bd108c627a426783510dad326e0658b94953f17dc08888d91a222ccc29a87291b22148454f8c9a85930b2459e4d4d83ea079409c806f051e0eaa3afcbd11a9a002a221c46104b61882164c183118a05b436e86df0e0a1c2446881111b122354221853703f21d7c6c881450292324c47083f7155602b45e8807100860ec4464828d0016035c06988d9118e262c2be88a9116a22bc40687ff1096273454884fd040e08bc22582c888871c140b68183118a1c2446881110dba1b6446d84430a5214d446c8d9311c215bc5608a25115e032c42588c70e7e07b446e85f70ca22a1421f83ae950b2a145e84d938eba05b2550c1ed118d2a1636e84f709f211240568aa10c3d110e382816d0306231438488d102222a146c8841f0886324c5e883b10c760a3400584e50a4215542de4d91875e0eac5e8828f1926363e0fa81e500dd36362888d8b803a33326c4c111133d31ae32a8c6a8d431a844654d858d321a3424c4d7f828a052c087804300dd35f60f581411af7037c6b9c0d300150b2636c86df07760ee40a9815502a21dac1644d3b869e2392651c3b107560c4c5e84c5f8d9a023604686ce966723646888b330a6a1c0c28880e717a12e862b788d91a2214d44e24b3391b234442308ba094ef0a343214973910629f242cc03d02951e6e0e18ca282db05b438488d08e7f1b74228852b09ed05b60c1870502da231438388df050e170608883b117a21954020828707560ec466b8c3512e60502189c0411926051c4b98021056905b60c183770dbe2314464873f0a6e0c4c470816d11ba270c42c837b0abe1fec47a8b3311b2137432785c082db235c464873f0626238438388df18be05b22efc43114ee0a820b6c8590dbe0dec47588af13aa12ac33c881b0fea22dc406855f0e0e237c0c188c5022214dc32885f706ee1b6430e899b004a2f440b688d908c62a742b384cb118e07bc2ef85ad0f3610c43aa8d0b8cba2e623cdc3f707fe308c46a83d504bd05b62af870711be060c46286d90dbe1c1426e850f0b0a038c46a88c707fe2c940b683ba86270ddc36f831311ba270c1bd87fb11ea1e6c46c8b338db635fa3cdc64f16650c4e0c188c50a6e1c1c46f87050bee2a7c3ad8697174e1944524802508c6166426586d70bce177436683130f352a7e2ca8b230e9b35f460d473f91ae23240c188c511b61cfc4708a9f0a5214d446c856f0e992a7e0c188c506ee2a7c4e188590ade236468889c4953f342c46c856f0a561d3642c8ac1153e1d3445a80b90386075c40f8ac9171e1df2685c70711be060c46284dd138a216462fc21d045229244e3c69b119527162af85770a1e247607188c68e7f236c46b88c9030623141bb86db0dbe1cfc6b988dd13860dec3fd88f51b0a1ccc46d870711be1b6c382891c8e7f235c4648183118a0ddc36d86df0e7e14d446c89c511ba270c4e349c58e0e) (ReplayFast.packedGroup 6 0x100c62649d186a61c044e88396911723244458db3080623645e088ce8fc30a643f0488b919236cc20183ed119e232c1aa8afc8d17222c3454a9f8dea33c20aec0d302b9128e29a84a311b528b619881cb086d128e46b84a31191243606588f289472a7c04b84a311b2234447088c70ae2100c0e78771921a2b02251ca9f118e128c6d981cf11b215c4201852902362d7c40b8819103620743ed886b1282172426385b108ee11fe1f488ca88ef212446c857106561dc423b88dd0c9e08b4516447791b21a5c6da864308ee11fc52484f7043a136463182a09b6b1a5c5ae88df14920874124825d00160a8c0488c6295472a8c3a844a39b66100c29488d9119e231c0e784a29b67025c4684a9f8a6a2a7a6d8ca7d0a2536be00f84649a7b0cac6a94a9f953e236a62ac8b5103e29ba54fc8c9153e235a0aec37502b92a7e04b8d3d153e313662688d882bb042c0ae4a9f953e235a5e0c8e10e2a15bc62a4a9f91b214a454f88ce8c87193446f463f8c8618fc1078bc09b5b01ec0ed4dab86ce24fa5aec87d11fe100c13889ff17c6358c392835f06c2067435681030f3e1e8c5ae8766989b0f441f583e711aa23844658721189a29ba6d0c26d10612f8e47f88b717c534f620188d096bb1e441988b5c99bb0974124800a9937139466e80aa82bb13940ae4c03999a00942884b1f846e0e0a24fc3650782051c18943c1808203a41c5824104a6127a189c0e90716344c120800a854b094c32b838b01ca229a0f5c27f143217ec18b83c10435051e06a8109028d04d60718147028a07ac0208bd112e1025e09a809718060a1c387811114860a944bf831300152ae6073800a94db27643fa88eb101a206c1fd496b8e2a0cac4c6868312d6354c45a8407080a207c21c807303b524ce2be85610fc322d4560463b86ae36822e0c257048a127e6b68ccc812f236c46b8c9b026a237c04b81c386ca04445428acb1b25025e64d88df0e1e232409a88cf012e13a40e188c7039e1704470849f11aa1c841ff8b25102e22dc3a98d110b5a2ae22e0cc29116a158640f87ff1a79127e1b684e90e1e34440888943127e18ec49941c389d2233c46f870f026a05ac24f88d507fe29b4470811109ba14842d68a8d1176241c0e1449f91be04d44d988e101c60db4387811107aa232c2e088b503872e8456040979192233c46c81c311c215bc56088b51166207c3ff886b171e2fa429584c7012e1e343be8221045e21b46a2837c8387236446488cf1936237c24f88c70fc202b406f80d317a2002c6a783f7157e232c1ea88d50e420d5c59389110ac2070c0eb87f511d6230c406881b0ea20ee45c78af8957f08a44cb8a6e893f236446781cf01962c7c593849e94ef0f5c46a47e19192233c55f88d514ee0fb446547558d521d522e0c7e1103e170269ecda518e334f41ad8c709b4b2e3c6cc84331b3610e26cec5771a7d36462f5864b162935de10182ca99371894601c1350e2235da55fc13506da2a163888111028e020e0a2808312e129b646c89dd9366231a434c46b1285170619582291b3a177c0dc8abe8ac30d5c40f87ff10262a1421944cf8b5e1582251c0cb0ae210cc56a8818866f29b459241e1847e0cdc15a4135826a236a09cc433086201e419381da826b04e41b28c03026a04e460185c103c111c66c9838a83c311ac1b2871112fe364c0f08c9a8273235c09c8d9083d7010c0f5814083c30dc44ee413982221c442e0846b180614a409c84710e020db429385ad119e231c46a83ff03c111c62e08c03027211c409e80ad02221c442358529075e0ec41fb826704fe233c46f88c7039e15c40f085ad0a4e33a426a800b09f200844238851109621f445b881f0f8221a421a817f0b92131c19184a31b520afc32384ce8e9713543718b730a4d11c62e08c0302720444388846b0a5211c4380837106de0db429385ad1b4a15c446344718b82300c09c81110e2211ac29483af076227741fb826704fe233c46f800b118e01040e78571019605044b8807103c216b429384d509f2211c428884b10fa22dc3e0886902fe17242518da90dc21d2c26784710c6536a63a88cc11b4f1aac58144cf8dc21d2c31741e18ae2073c4aa86e3099d04e6088813901a6037c5e88711076209fc005413982221c44235813906a61c041b8836f06da149c2d688df00162354020872107fe05046be87530372078446188bb00de207c4098873050610d41dc8323057a0ad432b8647043a093446e88cb0bd60b8c3064da580162354020872107fe05040dc89548273044438883b10272277413f81411b4701040054c039806235a4bcc5eb08a225e43074c0391b623246c88da318060d942e0852911be238438a856f0e22044450283af06360fdc5608293115222bc459820f116e212c4358cc1151a1d44263838b0b621aac0568b3a9b47300c2e083eb118e15c41f588c7039e237c1b285290e2204441e98a05075e235418d83f70e42109c1498d9504060fa405688cb065610d440b8819103a22dc3de886b1982131c47d4d4b8be21aac3e58d4a96fb15f45be4da197fa276256ac8e710922b52491c32b1245347618a8d1c9b3f10c4219833103b50fee3908357164a0fec1fe81db07fe01e42184d9d865610e26cacd9507152e365c682ca9b370cc458e4d99837a072c3be4d3d959234f2586c35906b6)))) (q (q (ReplayFast.packedGroup 6 0x11ac67e8639199101fe467801509ba025c031853511a2100c1aa88e1138a1c541aa87f51152310a031c01508ee01fc0c580e909ba26cc287858d0356075c54d83130dea0da454f8521001604dc1288063056a11ac31c82be83af06a42de41cf8716094c39f41ab81d2052c0a280410782042c0d5418b919e01fc6d98403002a046c4d988c7039e2d7c3c38817103223fc4738b4501fa137452f88f3040a02b405a80c70a1e1d9c2c6879f0206062c1fc407f8a6a005600a88d8803f273c1e24015803e11dc04b876311ae14ac00a4063829631ec0448200802b046c14b806311c215bc56088b310d61c7438a88a9116e22d440f88d108061d4403f82df002a073c21b407f8ade2b0445488b70e2a100c3a886a9151a22cc43588b5103e233c03f81cf086a1724191807d0982130c6d486d5012b195446f407f8ade2b0445488b708062a342d788b310d61c7438a88af1096203446588c7098e0f4446a835d139a0eec16182c70129018e08d852b06ee234420180630b2210041ea807e819f04ec4574095967632ac04a8b82802b15bc56088b310d61c74457884b08061c5445488b70ea222d440f88ff13ce075c18080cf0f1a1bac5e78a63002a13da200c1cf178104ee43a884b182213da03fc8e10e2a15bc39c88d5080222a2031c8e10ade018a00fc8d911ae007c6d98477012e04ec1f588c707a60fa421188d5119614ac3908571039e100c4aa85ad1536334422b88ff00fd115e66887bb102e10d4191832f064e2fcc49d800b0716080c05688fa80ff15c43908403039e25542d885af06ba046c40688b7077627343a8815305820b0c16282c70d521bf41338ca502061e7c3d188210ece1e4402b8457019200b419784c5161e01fa37ec5ad0dfa10d440e886b1612172237ec323056a0adc190804300de19546dd413b919e36cc08d852b08061bf409d45918b22231a09dc40300c615c446588c707b22354200813a80c7018c46540cf872a033c1cb44018e420d5420188ff101a22dc5a283bb168e1d4c04d8545152d04ee3fa881711e6100405c813a89470d5449384a28e3b16c46cb4437886e172418087f280c70d54201827300c6205c200813a80c70d54139840311fe22dc5a2889f0e3a206440e8ad510d60334031471d88621004197832715da040a031cb9d098e018a139c0b91b69018e031810304e62bb20ebc1d7086e01f42e4456d819a278200fc8d9003e235a238c2c71611007e6d98403003e14a423b811b119e0fac463857116be205c40c881d11fe22dc424886b1282131c2d8847111ba114427b86eb0dc60e542b6839688e3094c32b89950f161bfc23840cf819e13e4371856d9b861d443d183090f21033e04981030f3e1e8c3ce8791019e0c2400a8aa2803f007c46b406581722e92031c7730eda1d9c3d1810300ca018c5ce8cab0e3a15b200fcdb30806007c1bb86fd827e16460e78c4c827f0fb4463401f91b236cc23b88cb003e235a09dc7f5102e23cc52f8431019a0894197832711f1007e20185290236007c46e823708a2297c3fa87fd11d623fc489881b168a227c2008431065e0bf43c887a30206370c05c84fa803f100c08d86970cae007c46f85f71492279454a800b043a024452f87f511d623fc40d8b45113e10042188103065e0bf4576401f8cae1a5c312846b0b2223cc52f80ad0196033405c821d118e0f6446a86fd04ce0aec09f813b003d1bf6390840306aa227c4a287871006203c3cd45918c4a11ac32b86970806046c3fa88eb192223fc40d813d027e04ec0208b45113e2d7c200843104ee231c197877d003e1e8462a401f93061874311878b0dfa1bfc2fc8527193616444e7800b003e0622648c4030fea23ac47f881b168a227c200843104ce09dc191832f0efa0ae43d0825518ab090c081809100152fce0208d13057e0ad46488a9e95371394085888493a31e84081447791b611dc46b483b97e61d4a1fcc5bd1109048638a840307f21ce435781208fc3189423544a388062a6a23fc6af10622254262877488ef232423f84770fc2128c04b883a938b23fc45b839717e62a3241dc4dd11a2238446784030dbe231c4e2840307ce2b0462a88ca8dbf073c6e0447f919211dc25187e1012e26cc26e88d1119e231c20180e90a1e221c23f88df0e1a17f436f8dab11aa1c845af881711fe22dc5b989d088ff231c0e788d108fe20ec6e4c3d311a9371e2c68a7c93bb128434547e1812e11dc25189dd1192137446884031b8e1f840e780ad0735371e48e87e18806143c2af87e111c127764648dc7012e2344201837713ba073c219881911ce270c52f49dd88ee128c4ee4dc7894611dc26e8183012e26cc46883550806231c0e78433102e206447f88e7168a0df407e80ad1a292b6640188bb108a210c3a880fd04ce1aa456c4dc58fea23ca6e1c4d9020503ae05c80ea9b8310cc40c8dbf920e30a26dec361020536ee235810f0a3d36e63908d4112721d4a482c375120936de201829911862a326dac4d9150533c64838ac088ef11dc46b488b84e2350223bc47711911fce03e833380ce1fcc199447791b214ac4458db3080623642b881cf0ee223846268b5f023611fc40e886b11b225042d881cf0ae2172440d87db1032205c2018c4d0ee223842638476989b23644678bc181960e6e1cd84329117231c464888b1b66) (q (ReplayFast.packedGroup 6 0x8dc56947b182ae1ec43e349e5837e27925dbc35515f528365db8a0d165d2dde55e8889123115a6228832b11421a142178039031e076c4a680cb0ad213f257bc9190fea23fc44f826d0806350c3a987510662067457b4b1390a2212c3ff88af15f609944ea898d18620d641ad823b0479177e01d852f018a099459587fd0ff623ac2168a110efe206c2ef4b0d8e2a1fe439c86e9115e21d43074afd957e2bf438b8b0c905320dc01d8817105222a45bf8b55171e12345608c311add004629780108cc7071c05f87ad1255064e0c981da893b06fc5bb43298f561f6c589423388061c5439b8c27121222a445781bf03a20ca447f88b710ea1dd43c6849d0ea2225422d82330d5e198c3084011838e15f40088bb69623297c4af8c90917f22a445a88b7103e3244546483786ba1c5447f880d116e284c1dd8751151a151441848018772082413c472584ce0a82154c03b055113be47984ef0e71177e58885de8247100c38a80590b7e20045c7843316fe06fc3ba886302462f8c45489d50e7215e44a6865d0ea2230c45f880b106e19343924be38b662f8a091c56709ae1ce445488ff1ac6048c08e8a2490031c5440b881911fe22dc5f189071ac61d4439c81010d5615e42b38800995f1b9c3174cab902e32465c784330326367a5aec81710361f6c5ae47ad8f5a04a263dc1c70ee1317636a86d70d1e1ada58cc053047200c400b8b1886230d941d683b119be027c66883d307d6109c07a831118ab006415a4c4d856e30d652189a094331c4450c8d74985730d45fd4c1384a62a5a5f9c16901550b9622885eb101e21cc17283b897d312642cc874882670a1c32a870f186a2f441d88cdf026634ea5f2c53704ad2f3e494814b028a010c083806e952f1d6c54b42e594760b943074bc1931a1a0c457887514752e9e021814a974b237c323864911ba1d6c34b8b9d141e2a5423184950996303a5cec75b0cae1a5c507861a96c735cc46342578e22044451b8ca312fe139400582831252324a122c257048a002a5adc05911be14dc0e14aed83962bb2587c7211b912bb61978434854b094c1c58d930bf60a9256bc64d11912b4629b8ad095471cdc45788751476237254bc697141e2652050c0a10789268666888c883ef268402181f702952a3e23d84fc949b1c3c5264a638e2a203c48389cd05c61cda51ac301066527960e8878c908323fc45b8d4110821d424dbc81711fe20343c489c0921709244db405991b610ac27482ff00b2233a23cc09b1a45016602c89e5121623841f58479118d279602c83ff11aa27861e988e080b310ac27482ff00b2233a03ec0d9118d016602c807d121525161ea88c680fb087438a807c921710ac4a2407d881614b40ea856f0e2a0ffc2018405080e23541b389e107161724056890b144a20643d484d9162e28d403e8d2280b310ac274805893c315bc678886692f70bf41808c5c92b31c5436a86d70d5219e465a8750805f030c01748ab8d361b5a250c4e5022a148202cc01505fe1284467897b12b20fdc20183ff080e1014462852d03aa238438a856f158222ac46888d5116a22cc2d6871106ca2b5c40f886b19e60ebc1d68a1900de10e408a828700e230ac1918cd100b20afc32b88dc92f7005417f84a1119e25ec46288c913c202fc470890b0f522eda4f0c3ff118e273e1e888d480b315bc38a84cf0b9201644a6867b019f1144067873480b31a0402c8a8e93671c441da497b802a12844acc8c511c21c5420544a191b62564250894489530d941c58251048233446ba811509ca290c055831b19d512861f588c7194211e62b88478893b2f3c4da4479817e07542968b5f1032206c40e88490f5621ac27f812f08f2172209dcb5b0665016624e84a10275004605f87a90f561ef4424881b02fe13fc21c8433171e2dfc00884a9065601624acc2ff119d255e52180f4928b00544624307860e18ba4a0c6a90da10bfe17f88d6924f1c5c6ae490190da136c41348f9844e08ec11e886d016230123f9c23104521a223cdc9070e2e1e6a3b8c57d0ee11e7638a87f511d622dc40d88af0ea210cc5c78b7f13aa2b040df878d095619742b38820805f00bc0974001800204123cdc8e71a7e0df42b38b628f172e9c5b6476389ae13640ab473f95f634e4132471d8eea218c2d942ff91b20bfc00a88db118a261447042ff802a231446d88d903aa2ca446a82ff0ae21bf61ec88c68b231bac68142ff802a231446d88d90a5a03140ea8ad510321ea44338be916e210e451a840305fe1e84082827386b609ca27bc7a5020913162d889ca894b1c7c2d7875288ef1294255861288af19743a844378d06346a211c6f90e5e1cb46d8406581722f94032440192f6297a1fcc03918c50f063418c26802b005446d41398dfe0e2a009c71506aa2a742018d4b06261fd440b88a914be23cc09c89d51582004c05c85670af208f453282050dda202c44f431386aa100c47f88b7104e256444f42018fea22a447984f31581075e20188ff116e255c44f4139880610cc09c818f169624e45a241ab86d603541c5418b84a2010415f82bb0646240200ac01511ad025e657892080ff137c60940638ee61e6200ac01508ee018c04b807e830b094c5fa409781d214d426e85110a1e06ac25b81850b52152c54d83130dea0d9c1b48a9f0a420fcc005810f0402) (ReplayFast.packedGroup 6 0x31243a88681186223f2105c0e710b1048638a8403010a246414c87f5116a230c47f8c3115ee2112041c3550e2a1fd44548a5f1886275410e867480970ddc025842b0106231446c88d101d21c2400a8539024201fc4704121918a0ddc02588d90856020c4688709002a14e420180e9024223240c2842b002a14e407488c919a6143c2af871511ba070c0a587390372176c2ec88a9116a22dc40f8751086a1aa419189590da6191c32a88df0cf217ac6674121918a0ddc02588d901d210ac04188d10e12005429c8403024223745fa8c2d19ba232c270892d14de157c40b8819120e26fc4e24121810610ac46283770096236407488d10e12005429c84031a7a232c10588df02421c0427082450715048638a87090806143c4a5855f0b0e164c4638739093222a445a865b104a203440f88d5171e28b41ae812107fa34ba105c7150e12100c3258b5d171e279c21983310372051407e8d631006201448388bd18621cdc39c8a8d16961a0429f894c83870104666408386ee012c04188c511b2232429a849e81070ddc0258083118a236447081c301d210ac38380150a7201fe2ca807f11361d6c0edcc850e91020e1bb804b0106231446c81c391be14d40e1414789562ee2041c715052e0d941bb804b08561c1c462801511b203a429c838b043a020c37985110a1e1124012855f028e076c46e41478c9617ac30788770e71020e1b280e9071614e410588cb04b2237466e81090106051a12cc64b1841082e1b280e9071614e412c41db99ba04244f1814681c3039412e838a809710ac07087050db21c1c38488cf118a237c4688111038614dc1b28cc3159628141d788db1192364c14781db11ba012c47083d31aa9076e689838b084e0f0c5c841bd8f22019c3d187d31b8609e410587f081930d744e682c50586205c40d88ff10021f3c3e9876700ce0324029823908b600b43bc418b81561bcc4b840e1919e35cc07088d1031623840ed805907a623541f488cb07d6231c58785bf054a1dc440b8aed086610c40de83270eea019c43188950fa61ef4461880b102620023dec75116b61d4a3b8c35d11fe203445b8d41139a1d44184866510021abc1b3c7d511290a961ae8b31102e206447f880d116e1ef44e08d41113a27341dd87510ea60674134866502a605543578831111e22542bd80570ed61dd406481cb02fd076e02c83d311aa0d741f488cb07d6231c58781db1192304c46e85eb05ca19242288819100622ec2198431138233045a58d990f42370c413887114760ba430741db86ba2944598418b86ce235407088d106ba1c5446288cf00b216fc6b984e91126237c3b888371192280432a818b12760a9446e86831aa62634613832f064e298c45481db103220341fe483780b21dc446387150b7e22fc39c8579106e24ae1f388ca906f2cc438b8837102d1dc61ae87150ee224ac0de81cb115222d447f880d116e207c6a089cd0ea2279c17e8af891270d9c46a80e111a20d7446288cf00b216fc6b988931352232450089d1178224ec46e86570315274627489e093530d7413889ff1a0623fc65548938e2a23143b8892b1352224c0dc88a906d224ec46488ff1b26010455789c086cf038446888cf1ae60d9a449c7150ee224ac0de88a9116a23fc40f89ff1ac636941b089d086cf0d9c3128c910e2a01642df8771125606f40e588a9116a22dc40f87510ea6279c180879100ce217c4498b5b8d5e123c2d9436786ce237c64889a98e2a23142748771125606f40e588a9116a23fc45b881f1982279c6cc87a1135223244f08332935327fc6de8d6281c32314467805908560d9407089a90222288c3888a050636353c21349e1978235ba070c8cf13c2231446780e1135318945ad40e19ae6233c462871506ca016429b8a8501c211ac4638ad1125616b44d44d95880623446c4c3ff11aa0db41fb8d75944623126b9c8cf07ee0ffc46a88c5080623441b38a229adf0a9446e470f8e1e0a1c1da4d5d91e6234223cc19508f12eee4678bbb1191330e3878cc285930b244534d559a26109a6a7c46b0a49352e0ed8d45831e2d2c372839690030d7439088011a812e4638685f71722337256cc8b711fe06640ca89cb072d280650088ca832710cc21880790325249e3848ad88b830c9c493425984b2170258cc0bb163107ae12181ea92db15f44b64d43819a351269fc7091b6d25e6324897896471c445914d038e12340a69dc36d1aa934e63888d8895b31c3456c44a3810a128a172c64905c9182604286089633115458c4313810a0c4a0f5c36f03d5344e0d88d9496671c44599431786de0c5a3a5c6dd0e950a6604282988c77021431d4c1d8e2230723c3c0850f0d340e2068db899e31c446ba475f8e1e1d7a63bc70f18ed18f626e863c91230214448406586b601920b6c70f02d92ffe0428bfe99d70dbc6a74c7983ea31e250bc5fb142d211604288449087021442145258a6e1492250c711094110861b684208db71c3c36d44bb897636ba10bc315042d334637384fc999302e41ad837c996b045c037417d8af6015c0be4b51838e02fc0944b4f96a22d3c4a64c9187a2231a500c8c70e6b0f9c46744ed8af21a0439a41d78e22280208fc52f06aa100c0628715150223cc5ff87f50ffa047c47f88b70626075c417889f0ea213b4315848897c700dc53947c7931a))) (q (q (ReplayFast.packedGroup 6 0xe41358b1d0ed6136454780ea807b021440c88031176279c219884300f20bf46a540138096233c02d860311b2021421588c5002a16fc01e821d02b21b9c099840302ba004c46f81bd0cf229220aec0850e2a1ba454e8229117e275439c84ab0cbe159c34441338096233c042803d0856231400a813311a1056601e87150096233c02d88d9010a10ac46280150b7e0564468840306aa057446486570a6e060400987cb11be22ec5b9892683030d5438a808509aa27143fa88a909dd0576042871506aa2a742018299117e230c37689d50e721d4426b84ab0cba1fca0acc03d0096233c042842b118a0054099c159119204cc312846b17c9056638a804b119e016c30188d9010a10ac46280150b7e24cc11488c71196056445f89d50e7212ac2b386890cba1d44461881f10260fec59e415987fe2cf201ec04b119e2364042842b118a00542df803d0e2a0214201835514be2a743fa88eb11fe22dc40d88430ea61d441848192807b00f43e7804b119e021421588c5002a2344099862504ad00f602588cf010a236421588c5002a16fc4648933007a23442018b111a7d00f60c088df11b2012c46788c91266021421588c5002a16fc53688d5118e1f3c38a803d07ee22fc4ea87390956159c57e8400807b0444210815d03de308c005803d00de16e40ac41818096233c042842b118a005446c88c91266231c2df8a6d11aa1f3c3128ad718a611ac468871102222b4451c85ad0302248c200418191b2012c46788c91266021421588c5002a16fc53688d506da231c0f7871507ee101c20283b507aa099c68e88cb078a0cac0c082a302861f643ef802911ce241c4178a4b07061ce46d684f509e612320acc10d02b1016e02588cf010a10ac462801504021d6c1a088df00b6232432a88dd05f208dc465869f132231ac26884cb0d621ad40378499125216242db85370bc10be6462804b119e0214215801511b20d0402d88c90266234420182010eb6237c32a86fd0fea23fc45b884304ce1f3c17c85e90dc21c342d286410d521ad409f87591252132c2d684990b12178217cc7cf0096233c46280850856005446c82010dfa1fd447f834100b6232409988d1168a03f4201884304ce1fec47a87fd122622dc1aa88dd08a21d6c46f86550c2219e438685a506ce209c17c8713118e032c4c984fc86cf135437188850b5a16d42dc875909320d3c35484b485f3012c46782010ef2361a100c8d90682016c46488dd0096233c042842b118a0054470813311a204dc0de86070c0a08020dec35508061c5404289d51212309c45488af00f223fc45b8843168a351417e81bc8403236446e834111c2231402588cf010a10ac00a805b119204cc468813708a21f3c113823b046e1c5446f870d09461fd443888a9040233243058c310fa504ce29b8132826f1c54042840306aa297c3fc87f511d6159c2bc88ff116e206c45788430ea2279c61882fd106104ce46f871102660a1c17c8c1f026e328a17cc8df026614dc55a413f8eb61ac435a892911e2179a02dc04b119e2314042842b002a236446e823108ea238437e88eb10361fec47a877f0ffa244c3fa880d11fe16fc32784511392184c2b686e90dce17b42f7805b11a2100c4218b4504da15a446583d711aa0eec1dc809b032a10d202dc8dd0096233c46280850856005446c864f08ea238411884510ada17bc2f686e70dd21bf43fd88f50c2619e44e488eb10361dfc3fe8913105e1fd445b880d0eb60d0446f838d0e2218b408882f911960f5c46a83ff0776016c233813f0bda1b9c22882310c9e184c065815502a613f44ee8477090e00cc5c9405b8eb628dc51c8ad10a4a19d4272834904ce0a34147874900160a9c494806f0b96016c48742f988a2193c19588a1054600a401c869d085e06e40a180ad09fa157c2f385e109a216b42dc806f0eb20be4357836704f51a762028a928ceb1d6c51c89eb0c8a2fa2316c537118911d602588cf11ba08c446c80850856231400a85bf1266231c536896b0ce910061ea88ca868323741a088e10faa234402588cf118a021446c86250bd61a743de842b002a11ac5d28451080208dc29288cb069e11d43fa88f3019604fa23ac8d90d3e012c46780850856231400a84030eb623fc43e88b710862d1407e851f0b5a20dc31687590dc61c8436c88f310021ff4489847509f520de28f85b50eb61aa436984cb0b961264393874890031a7c04288f30ffa20bc400862b0eb21c8453b48018c5a121c3548b008adb183c47b86fc8683237434e829711b21f54468804b119e021421588c5002a16fc009853709b2135c26a835508061c5446e85eb138a19242288aa317821fd4200867b0ada0d023eac8dd0d3a1f3c462804b119e1894042842b002a095e23582568fa72ea411e47cf918a012c46787bd810a10ac29b80148d3b012c46788d9119208c432585eb0d3a238437e87fb11ea2c2a3bcc7210c751bf64ec83830db3235406586fc8d3b012c4678231010a236421588c5002a16fc38a89331796231c5368675967a232a2edc6f90e5a1cbc53e850c893f257c52f443587f20aac1fec32b06622e321fcc03307f10f0e31d84d518e90a9632582310bd62ddc46982a50b2a235463a872109aa18ea152c8d30b2a1cac4768c7504b31a7434784df093109161188715010a158445a88c313aa) (ReplayFast.packedGroup 6 0x2342068c5f91a4d00f6470804b119e016c462808508560054009853909d216fc46e819311aa0ffc0de88d1007a23fc45b89c1151a03f42d68d11110900f61ab83ff044e08ec38a80850fea205c45489110866275439c860502ea00f406880990f9506f610081328327012c467805b11ba08dc4658013010a10ac46280150326237c4128d19118a004c0998343027e012c46780850856005429c841a8327012c46288cf010a10ac00a801300b6087409988dd046e232c1a281bd11a2064c47085bf0bd607dc26a823f000e0b3c12282570abe346456082d71152099c47f884284af012c46788c5010a10ac00a80130a721432122c4bb08ca12e417b423f8096233c042842b118a00542df88e10266064c009805b043a237411b88cb068a06f446885eb03ee13543248539027e23742878511199e161c2c984bb0cf2126416882f683ef0d5438a8085062622643e587f5102e00f44798175086506f629c8897027e095c1418cf3056a1bcc0e141938096233c02d88dd046e232c1a2821d118a02142158015002614e41fb840311a2225c1b6813f03ee1bcc66681c3182e0ea415a413f81ae2ae2099c8e10096233c02d821d118a004c46489c30452232c34d8a490266237a071c1bd125a002a02dc0e3027e012c46788c500260214215801500b6165429c892d037a002c1218a9681c704fc02588cf032623441aa8403118a004c042842b002a016c2ca8539125a01fc09a80e301ce297c37c872b0e86002c3fa850d11aa0fbc11f880d09760d144e682c105ed04fe215804b0026233c04288c5002a016c2ca813f039707bc39581ca827f2324025819311a2100c009805b0e66231446780850856005429c88dd0eb601fc09a80e3054a1c9c394872b0e86237c24c83ef09962f5c09f892906721b4a0c9c2010325072e2ca8539125a06f4122800a83272314009804b119e0214215801500b6165429c892d039606f40058193048b01fc0f780e307de1c9c3948a170931064e46280130096233c042842b002a016c2ca85390326072a0f7c75b16d906f623081bc8397012c4648013119e021421588c5002a016c2ca87330a7223743278d8903962354390835713b20f0c3fa87fb0bda01fc09a880d11ea038c1f786f90e4e1ca41dd88c705be143424c81550892126c34586128397016c009804b119e021421588c5002a14e439581358b2a1d6c3fb825911d9016e02588cf0026021421588c5002a16fc02d8d950396231c09a88d114be239c01e4135919e021400a85970a72038c4d68bdf03de2f7409a81f7029604241d280410086002c69d8317047e0fc20e5cd9511c21c5402588cf010a0914468835514be1fe43fa88eb0ad615fc47f88b7103622bc4218b45151a1d4421989d50612067432e81ca84af24a45e78da30295072e0e5894c848b016c100c04b119e2314042842b002a004c29c8c7d0e2204442358287194506f6073851480b7238402588cf118a02142158015002614e427488c900b606f410088c701c634444a542018e2a02142b088b51186275439c8c490ea212ac32e883318e223ac40d8a6f0d1106f602d804b1192238438a88cf010a10ac46280150b7e306446581bd118e29b459e41bd8c9e004c462804b119e0914312813398a611ac63e88d080b7231402588cf010a10ac00a80130a720ffc20188d511a2016c099855f03270db426e8c7d18361c440c0c58508d505762fb86511492186c36d8159804a002a099c01300b6100c468804b1192233c47088c5010a10ac00a853909d22b0445a87ff0ac20e0c46380ad0b2e26b444d8b3280b70ffc46a804b1192238438a88cf002613a446e8c19119604cc4a2864f080a101c2b0856b0afe22d46188b8900b504ce3278ac1161a1fe445a845506b20d6c3ff856101a20e0a02dcc49129a00e40e58a4a8027012c46780850856231400a88d900b6004c47086970eb6283c099821d152e188452488c90892237c114822f11960f5c1f688d5118e0ffc3908357019624443fa87fd0ffe23fc40688b712262af41dd88d102aa054c0ac86ed09fa15ec532415989aa0562099c01311c2016c02588cf010a10ac46280150eb61a5c50781330cae2e7454a8463092a132c3668181181d04ce02588cf118a0214215801511b2004c47086fd0fea23fc02d875b0d2e2324099815d11a22af446f8651130e132c36681818a6e04fa0aec1330096233c46280850856005446c801311c21bf43fa88b70eb6016c34b815d0dc206042af87490df205620c0c6e70dc21fec3bf87fd12261fd445b875b11b202140ac86f90f162db446f846b0c86167456888c70b5a032c3ac84fd09f218a423d82a682bb04cc02588cf118a0214215801511b2004c47086fd0fea22dc3ad805b0d2e05742af87490df21c4c0ac415d8266012c46788c5010a10ac00a88d90026238437e87f5116e1d6c02d853702ba28dc0ac846b0e261e2a0aec04b119e2314042842b002a236400988e10dfa1fec3bf87fd12261d6c02d84d50df21de43c58b6d11aa190c2ce83d7118e232c065832b09fa13e423d82aa82b314dc08887110eb61a5c51b852108d616b432889870eb2132c5d641338096233c46280850856005446c801311c21bf43fd877f0ffa244c3ad805b07fe23541eb872b07b2232c3c58b6d118e0cac46f86430abe032c15582a30066)) (q (ReplayFast.packedGroup 6 0x14c40ea88e111ba1c541c6819311aa0ffc36f8b71186e205c40c881b101a22dc48387ab19ca27545608c9f0f421a042b1809300b71e2426281048097237447080130b7e01fc46a83ff00960a5c02d88d9026e233c09088d10e12344429981bd023d048600988e111ba01fc46a804b052e04dc46785bf00b6236408d842b024104de1ff8715010a051c1ab8259164a2d5421881d106660c0417d8d090ea104861b2871109ba14cc2548c5b01e203741f98a19001609fc66f842718ca078202dc29711c20ffc38a80130a5e11445d58ba900b62344384811d037e0744090890913ce1a0433d8817129a22dc660877082431c241ff871502421dc4454898d09da30c4199876f05fa217c2d98d02823b0d741ff8715184e10cc34089b680b7114414b88e107fe1c54009805b119e02140a3825916521d5c5aa843103a222ec09d405b852e0d9408e870700b504761b288e1002614bc2288bab118e0a5c1ff811b023a2d54219843103a20c8c09088df050e195420d88e519963192090c7150bd619245e0833319822204639411d9032241c4c6892a80b7237c66182870caa106c08a833d13420ada025c07f11aa0ffc2df88dd11c2004c464804b023a2344384835d00b6236426e8533138a047e62d8817165e231a02dc7090c9e0ffc2978451024608cc5d486810cf620a2025c8dd0c9e004c1ff8715119e270c0a3835710f2012c18b89d900b62d545c78431140e1fd431d867b101a17bc1fe83b8823b01fc46a83ff11ba23840098d3d119600ec1b2811d11b20f0c21988191036241c3d58ac10abe1c4426e8533183626c4287817508ca02b42498495024a1cc407e8703128617fc235411d80fe23541ff88dd11c2004c69e88cb141a0ea203fc5bf11c2237438a801303ce0a5c03f88d108061c2409088cf06aa047c46c8d110a6627143fa881714be23cc21984310476089c08e81bf03a225ec61e411f8e12100c2978451023e2ffc06281370eae01945d481010476089c45d876716262a3442d8b568243234447088dd07f6004c1e081c7192101fe0f3829711ba238400981cf119e1c4403f823f118e080446f825711b214cc12c8121119509664c682371aa622d41938259103e06fc21942578026238414b823f118e03141ea87c7119508060098297047e231c2f58649002a100203fc8dd03ce073c467836d11c2004c1fb82d7119601fc46f82870e1e0d0c07e81150016251400982d7119610142038297038e02f410085290a5e236412b801313320c8c41286551a32098a03fc01311c223740f381cf119e0b5c4658711052e16fc312846b07e2236468885330a4603f44a282d7080a101c0e380bd04ae02f40e3807f14f10fc646e801305ae232c2978b7d128908fe11f81ca802b08dc00a4201838e02f409487a911ce08041c142d7880a101c4c68237116a096440f87ff0872310424e41cf86da0a5c470801302360fc421088d91a2214cc0e783cf01e20374465800b13421a0c4c6827f05ae30ac4578d190c8e195446f8875183617ac6124421802631ec648441b852e330c1438655022a32d44d08c8c87e30db447083f7143226e407e833111b2344429980f1039d0cc638a80130a5e198c64841e791ba2384464819311a2079c07188ce83cf232446e88e10326234420181e68327004c46488dd11c2064c69e88cb0662233c4e181cb12890cc646488dd11c2064c0f3cd3d07f5064e1b687110026232401d88dd0c9e0fdc2028193119e270c1d681e704ce0cc41538b1d0fb2239c16841938026232401d88dd0c9e23841f883fb045a064a1fdc3cf11950fc6009803b085a0fc44c68c4f11410fc646583c3838e0ea61f388c687371e0c41f84c88627176c18943678cba311a1adc0bd0f5a30a21acc6990c35051e18b814686831cbc38143398e5e29f218bc1c7017a2c9a0a3c35707fe021438a88171032203445b88e7120e0eec546891113aa26240cc85450162051a189c4dd13d6220c5c343098e12210217cc81f0ffe2dfc58e82d198822b240588aea83ef071c05e8c4514e604bc11781f6859f100c24f8b70859b071c05e839a81b7036c28742a58a62075401d87fd11d6284440d8c9f025a2dfc151c0b11a4509664c6832f116a34843be4257840220643d48439024a00dc1994201844e08ec11b8200848b20cc61d886d0ed600dc0588a72847f089c11d8237038e02f421988190403239c483837d13aa30c4624835b0479039e4ea8d47140d01fe32485eb002a10142038715006200dc1998b1d1332310403f80e71aa107de3d5886d103636920f3ca4b055612743ec88e71881072e0e380bd132e10ca0dec8b711fe1c8441d89c083270cac5254175936232ca099c5971296036e4d880db0015048626e85971296306c4d880db001611945e883d5185d039e340805a81c7314c090407f810a31044368bfc80b71bac50387f90cf6150441a404b8c9e11343408bc8807b1a0c4a340158d06299a009c42b0096233c4628085002a004c02d803d00fe16540e5407f8a7201fc09f80e70eb6165410e88cf11ba270c09a823711921be439387291196143424c834514a609141668928807b238402d821d118a012c4678085085600540098539026600f432b80d11a32038c2fd861d0cf2275445488ff02ea0adc36286c7069e079c2f341758096233c133827f113e) (ReplayFast.packedGroup 6 0x2a344ea87170d0e1dbc42f85b316ea273a02dc715081610cc21881bf03a20c9c3c8877510be05dc2d989fc805f14f45d4849908921a64311401180022344384840311c21c54464802f119e0a646298d3f06aa22d446180110ea2205c21889d5158212ac29f8d0a805f00f400088d1119200bc465805b11b234440098403079e23541ae8011102e01fe5b88a4111b6231c2998c5a80b71c24201801311c2048c46f81f1119e0d543ce8afa805f004c464803b00022344384840311c21c541958a6f102e206440d88b7120e1f6c546875100220d7c1b089bf13aa1c5c255853f106628543b58ad7045620c413682a080230004468840311c21c5438488b70ea21aa447f803d13fe0e5446f82670bee1c3432886408003238401e80130022000402d88cf005e232c12780e311b2344403f88c7023a23540a3835716e2236c2998133129609fc1b785fb015a086c1be82c11a0a1fd208ec01311c200f4008800100b6233c01788cb01c6236403f894481c7093c04282970e2a195c56684490eae206445d843308621d440df81d1146900be470805b119e004c01e87110002004432b802f11b2344403f88c7198a2f4408e88d50276038c29888da823b004c32b8085028e0d5c5aa8b71086610c446d81d1064e298c29985970f2222ec099885f151a090c2d980d10a7a2e1a071c03d11c20044000805b119e00bc46c80130cae01fc4638cc517a234440428711026e04ec46d81d516e230e440c881b0b5a16bc48387ab13aa2b0438b8c9d0956157c419886d02c2301453e80ad14fd01fe470805b119e004c01e871100020c5c36f88d511b60db409d402f8026021429781211502159c2bc802f103222ec2198431151a06fc0e883270e39016e470803d0e22000400880130856094c1b2838b03d603644638c7b11b2003e0788cb0800300441c6803d11c2004c1fb83ff11aa0db4388805b11b2344409d88db03aa14c403f88cf023e231c200853103aa1014203811d025a22d44ea8ac10e2e038c25585630f4a17040078a7500020912096c1d5103e1e1458b812f025a0cbc151411d880a101c0188037163a1dd407188b50ffe31a462040e393aa2b04049c56302ed01fe129807f1431016e1fb83ff11aa0db4009852f0126231c1e888cf080214bc54085790ace031401787a900b600dc5b0405b880a101c02d8b1c81271c54009866301fa26e202dc94d0e7e245438b402f818a1d5c229879a802300f447087150026232400888d507fe00bc38884dd00b6232c04988c707ce233c042814706ae2dc45928b8f11b6279424e869b0a6604cc3f182d10406091c3fa8a49101a22dc46f89cd0ea21aac165409391c20ffc009803b1482206440d8147120e1eac4678013038e137401e88e10dbe2b0446d855f0a66143c056812501fa250c0f8846a80b700bc470801111aa23241c680e300262cc40a388cf118e03bc40d87ab1032241c40b88b7101a13741ff803b0e2a1c5c4ea8ac10956157c28785290a66236c0ea8c9f188e158c61b80930f42016a071c01311c2004446a88c91662051c467881b0f562064483802f0e220ffc01d81c701c614a426e803d11c2004c4ea8ac10cf2157c2878175015a09240928a4901fa21a2017c8e1002223541ff801311920e3446c8a0d118e00bc46583e7119e021408e402f8e2a0ffc2058a0d1662205c40c881b101a22dc48387ab13aa2b0438b84ab0ace20e4410885b005e06fc4f285b30586272c1dc402f8a5e00ec61b802f12c60efa08ec79d168100be2978a27005e02cc3b940118026232401e88e10e2a0db4008811d0302233c04287110276236c5b88817103222dc47389070ea20b441b389d483030fec009803d06da1c4409d88db0a623244071c013038e2384537881b0fb61eac40c89070fd20cac01d8bd5186e04bc04980e282ef1a1c33f8838823b004400988c911c2236463d88c70842233c0628abf080100461b68013119200ec1c6803d11c20fdc2038405002205dc46782f9116a2b042af8711023a0ebc46d80fd03aa14c41528a7505a2366a0bbc03d080a101c1fb836d002600ec1c683cf11960cac0bb88db03aa14c458b8a75103620743d587db10d6327c05680930e2213746918b2d098e190c2af858514fd05de01e836d0e2204ee26e811d1a3204de3968882823b14cc26e8c1b03020c4a071c9d515821c5c624868702ee20e43b9821f05420824176401191b2004c297836d119200ec00888cf03ee231c38885df04521002008c01311b2238446480111921012e2b384d7144900f6470801311ba012c46d81d5007a234420187090dbe016407188cf1922235408e85af1871038e384840303aa1c541aa8433059e309c61c8c05102e08ec340867b0162218201ec03d052e012c46d88e111ba004c21580e311aa0ffc388812111b204dc36f88cf118e03bc25441218e2a102c00940e3807a0a5c009804b11b6075447088dd0e2a038c36f88c707a2233c0428259086630e440c85af120e30fc6728c3111f22752071c36d007a004c02588db0a62075446e88e108560fdc07188cf010a0bfc16b84dd1196251408fc71119160d6c2d680fd0a4e1c3c23540e386da26e450c80fd04a20cc446c807f81e20e2a01ec04b11b6238446e87150026232401e88cb00fe234420186df118e038c39a407f8026232401d804b11b6))))) (q (q (q (ReplayFast.packedGroup 6 0x22aa091c365024508061298657057d06760ce884483fb08c41554191832224ba0fbc6990dad02861ba80a083df0dc456f41eb9a9223ca0f3c0bd11e5078653e835883ab21b41be80b10111074634181cf846e343a0e5c23b18dd071e135820c837f05fc256873a83270b0c18640e38e36038a0c0c5fb16dd05861ab8a82828f263c351899a8277135c27c4135843e04ce13585f2825b126424d894c824704544dc41219726183a08fc3631149047613e821a820b301c30e40e386ae2ff448840c9846a0e0a044c76b10da08941bd4083897a16aa03ac82116a61d3a02dc365144501661ca839704ee09d452e403d8dd2184200fc2c70d561f0a009c07502fd004661480bd15a500060098011119e0214000842b003e23541ff872106ae00f446d81d50a622dc440b881b101a22dc3d583bb139a2d1c3a88753193a199418285af00b2016c465800307da081c0e588c680b70b7c16283ef02d6109202cc0b1013604a201ec00100b200f42ca85330e9a07ba02cc011119e007c46a808500b6237200fc001007a004c00888cf07b2231c0e380bd00b2020c04488db0a62007c5b881cb103608743d5812901fa195c34b89951306188c52486ff0bf61184235800b1286142464d401f8112020c02c800107ae1cac01e84dd07ee100c468871106da31dc49f888308d617ec32b8697003e045467b800a803f0db438883b50a4e0b6c00f408981060004395803d0b2a07ba041c0590022233c009800107b2231c05e81c707ae232c395803d11ba08dc1c187fd0ff623ac50887bf11ea206c04188db0a620b3c5b88999025223441fb8405065e03f41b6870f08f2237c0bc82eb1a1d020e299813480b30044467801300020f6446380bd038e0f5c5dd403d802600444678085000210ac46c82ff0a5e031401e88c900b223541ff872106ae2d043fa87fd0ff623ac406891311ea206c1dd83b90106232c1f688c7038e0544539842f006e0bec199408391aa16fc46788d9018a14bc39982df058e0fbc0b5808311ba2e7454b8449004a287c27f846309ae126c2c14083818a14bc11b84510f5e13fc37384d70c221a142c14059807a23240008011119e021421582ff11b21d6c009872b07ae0f6446588c700b223745ce8c09152d01660e380c50a5e021411b8451188a0e0c3ab80370ffa1fec3d488bb122623d43d784ff0b2228bc37186e709ae15ec32486110cfa30ec4b0832717322d3c3ac403d8022233c00988d9018a14bc0428001007621e401e88d507fe1c841ab8b4114e61fd43fe87fb038e06fc0e888ff101a28443bf88c707720eec09583ed0136232c16382c3058a27946918bc70f6617d43b18826807b0f5c1ec88cb118e08a462240118026020c46d853103aa000421583d319420fa41f588d51196231c3908011007a13745af8817103623fc45b87ab00b2232406488d10e1235044e087530ea2099c07e85ad0d522b1c23585270de235a202ccb5f102e203445b807f10361eac47f881d0e4214c40ea803b0656320c5ea81cd14ea02bc527805880ff1c840a885b113960eea02ccd23020a0b0c3cf83b906c61d9a01ec00107d6231c1e988d50106004c08d842b11b201640448a0d1191004600083eb118e0fa446583d311aa3284009808311b614c40ea842b11ba01fc5af8011102e206c40e88c90f5620b44358c7f01922344384803c81931c4425480ad01e20374094800b01fa25fa01ec721116e1d443a988ff0a621dc46a089c10c92330431586ab04ea03fc01e407f80020fac46383e911960f4c46a8ca100fd022638287070e12237c4688287062212a2008c03b0021020e00083eb118e0f4c46a8ca10026020c52088170112236468885950a6625240ba874d070e17ec591870311a21c140de4089810600041f588c707a623540098a0d18262322041c00107d6231c1f488cb07a623546508013023610ac5208817116e01fc2ca84dd0a66322428684b109721d6c5eb81fd0bba02242d687550da501fe0098a4110361eac40c8849102e22dc40688dd038e1c8446c852f08a202fc5068b51025e13ec01b86eb0dba13641dc83bb05ca2ce406482c308f1016e1ab872107fe004c0008317118e0fb44658237066e27640df81d10fea1fec475880d116e23d440d83b90ea210c416382c305c6019c6878af4807b2c246708482805f08c44ec40118656291445040018026238438a803d00022344201870900220a5c01788cb00b6233c1aa82cd01c6231c46c8d1100fe236c0ea8b71187216bc60282cf184e1e1c40b80b10182081445b8457047901fe1aa87090a66252c4e280ad1b89016e00088d10806238438a8709007a00bc465807f11b2344402d8817116e1d445468819120e180c4ea8ac10cba12ac628407f91c2004c63d83a8805f004400088d10e12100c00988e1007a00bc46c8d1100fe233c1aa8657010614cc46d81d5187216bc60282cf184e02c406082250ee605da041c3550e12100c4e2808280ff0004468840311c21c2401e8013002200bc46c8d1100b6205c45b8a8d0b5a206448382530236275456086790abe195c30e8a490c46260c06886f708d629f429380a50ab9016e03f8012805f1c24201801311c214bc01788cf06aa2a0457d856711d6206c02d402f8cae004c2018c7b118e1c54205870904a60344017805b102e206447f88b7120e) (q (ReplayFast.packedGroup 6 0xec52d462d9446107c24e462b8b72178a312c4cb0bcd095612a88c88b3f0014004825e84ab0f7c4d583e307ca126c2aa8065043a1ca4393872b0e260954121800b0122235446c88cb119e231c1ab80cb07021fd43fd880d025a0fdc2068cf111a104b61dd83b9023e05440aa82c3058e04b4477804f08a60cca2cec6a905d90196312872b11aa167c1ab80010aaa1ca437d86f711b21a4c46b88c90c42112431583f7081e103446883e307ca232c463822901960e043fe8a111aea032c297803b16d201942ce442f875e0424217462b93561bdc39486930c42112424d859f0aaa189446488d90e562354389800111ae0d5c1f283e3118e232c065822907021fd43fd880d07760ee408f815502a60b1c477862980a600cc3bb46258dee26522cfc8cf0b230f7c2d5455b83ae0fec24e45558e521c9c37b8a7d0aaa321c31045558e4e1ca453e86f90ab626ac2cf85130aaa0924658455b8e521c9c37c80210932167c28940f382d603ca2aac8cf0002235c393872914fa1bdc5b3861b0cae156c08d83e50e4e1ca453e84e90df21bdc1bb86970c42155428983e30042164412f455b918a1d1429a874c8aab26ac2cf88d88aa7154c2aa45598ab2156c38141818afa21242b684ff0cf20602303c1e900dd180e12981aa8bbb13745ed41a98bba179c0d481fb0bff01bc4ed83f30da90166385805884af1c8412b42778e4209da1dfc64d077d078624981e081c7021407145fd8e122b621a5c1f506950bb638482ec866f1c2419b45f78cae2b122dfc75d0b5514ee2df853a83ff16fc0ff45a98b7e16a22d3c5bf0b4d134e2df84d28b7b16fc2de45e58bca236a2f1c5e311b517862f088da8bbb177446d45e78bce236a0fdc1fb11b507a60f488da8b6b16d446d458b8b16236a2c4c58911b5161e2c388da8bab175446d41f983f2236a299c53311b514de29b88da8baf175c46d45d98bb2236a2e8c5d111b5133626688da89a3134446d45cf8b9e236a2e6c5cd11b5172e2e588da8b7316e446d45b78b6e236a265c4cb11b5164e2c988da8b37166c46d45998b32236a2cbc59711b517d63b088da8ba7174c46d45398a72236a2cac59511b517a63ad88da83e707cc46d45df897a2fe22e0c35306ae1c0c39788d48b57000446b45a5898615cc2e441cb83961a22184c40d06111676097812b031e348a2c8c009000e03ca25acd8f0506286c4b743cf896a0f3a2c2c71119fd160e521841d052515b648388490afa2982120c24105020254636456986d209041c542e586ba0b922b3c1f5174d0c3e18787b685ab0b540374561819615f454145458bf6002a29fc10d05fd14960aa817a8a2b15f4696450389c2337428144fb8a120e2a27ac697080103861b280e089e71c9c1ea83ef0ced13be0ac8cd889db02543ae834d0d1e0fbc367430d823e0c32264c0430291131e3a3844684f335044e0827901fe2d62262c7e118f912d6188804315550dce555844685a703a41ac411d86e60b4c08e434b86962a92256c4dd09570fac38144a9861e0a42251cbd10222324a24fc5b11696171224ec711146e044429b8c9681931c54064448d8afa032c24683810ffa23ac65c448d8dca1bac52c4487878e23521dac62507690c9e19388de86230c4446f4147828e237a241cac711bd0c2618488de88f327b446f44778c4a31720aec15d11bd11d63c588de88d718fc46f4457930e237a21ccacb11bd05b60b688de886b24f446f443399ae237a218cc6b11bd10be3af88de885b1b6c46f442799d6237a1bcc37911bd108660e88de8837209446f43438686237a205c64511bd07c60f888de880f28ac46f44059336237a201c5a511bd100652488de87ff27a446f43fd9716237a145c28b11bd0a3e14788de850b0a1446f43fb8c72237a140c28111bd0a3614688de87e71ad446f43f18c6e237a1f7c6b111bd0a1e14388de87db18d446f43eb8e1a237a1f4c65311bd0f9e312865887b3189448f42938c4a0a4a14ac62505290f5e32088de87ab17f446f43d38bee237a1e8c6250d6d0f3e47288de87871a3436643c1869a195c36b413b8ace04ea1dfc03b15cd0ed618f86b6875315f456a437d80ee122a1b3c56f1311072e0e5883280971c64025435f8196267451942a5854a0dea1adc041197d0d6626e85350a1d081e1ab83bc83ab021448040c9840e075406080c886730dac4ae43378e42253a094c101037604a2199c02d0eed0cc60e2817e865f15c44c04245845a091206ac0d5156501fe208807e81271ce40498736865721cc4838a0a864f17dc5104317810a0d5c5a1431384aa33ba188c65519ae293209cc46104ba04e4310430d8e420eec4e6815102a6274a17fcc931929081617f82048603364417fc68312e90bee33c810485f30e641ca819b020504c6098809f17c106f620681bc85db1c845c242eb81fa3162172c71b104d0b6e1aa809685af030c48142a98c9a0aa2152c8eb05490966114825885a3072464542cf8e5a0ce2166cbeb0e750a964578c28854721244838aee85331cb4381427d84520d5413887dd06f509de20883bb03321d4a067c683019d098e1ab892084b300ec52a4257881e0ee41828750848b07242bb86830e361cec45a87c10fde2bfc47d823f85860c94177423d8926125c35342338df2143210fc3551539081e38b8c46840b193c58a42038cae) (ReplayFast.packedGroup 6 0x87410a855f098e221c2e381b90cb602f41c0897d01b21ff4226840f08221efc292894c885b35941b88bd112ee2ba21dac1fb0eba111a126c5bf04990ec647088cf07ee2aac20b807111aa16fc1f288c707c6232c06c88dd049b195c34b85810dad036605e83570bd608dc3248381163219443fa40678012233c46485ab062206340d180d9049a0fdc55584170762019c0fd85f509a214cc2f340679196019c2bb8d8280cf232c67e807100cd0ec620b88cb155633f403883f70abe019e46a83570e2a02144c488a9101a22dc13b83b904ae1d44332806714861f946bb800a849b036446588cf118a0eac07e8711075a1c045e8824d056a00a400c801d042a144429483b11b0602f421043b18ba6175422341d5936227ec28740d981b2075446e434f8bea195c26886d50dae19a41da41d5948625dc32b82b681b3233c2748085118a17ac341871119fe23541ab871b01b221c443d8875101a209c3ff88af1a6a1cec05e80c1016215040ea87990f6a35c41628b8081b3073c4674009986a0d94464831103460ad4004838b050e036400c8956801316ac4648311031a068c388800700120ad401483df056e0d944628cff13460ec4022841d01fa021c1ed843f07ba231c1a78ae305ba0e2c1bf84dd01e90d3e46588e10e2a191c1b288dd069e23646888bb3015a0dfc1da86d30d4e12f425c850d0a521084299437f8c020dfc38144218392329c614434f8a5e1452188c8c9069a16aa143c00f176508565e88853004231520c6c8c9050e02540c68345148633ea0c6c8c9012a1c44143818d06ca337c1a78c4c831b232c4648095050e068c46288cf010a063400088d70b0a0d3446a8433057a0adc665831106ae00a402283f700e2087426e8a43087a25dc005853111ba085421683fd0842119c3548441070202b460144418e421fd43fe880d116e20bc4e6875905860b1c5818b09089a121221ec533012a1c44143834d0bea290c2198ccb062210f400583b10d1210b42c0851b0bc906364678085012a1c4414388c511b204b400088d70b0a0d3446a8433057a0adc665831106ae14bc1d88029043a01141fb80fd070201c43fa87fd0e42203445b8a1107760ee4093818d05860b1c3ba88950d5e1d420d1c8c9014616aa0c5c0690346062a1d1c15502a225321b9c4d1011d0cee0208cc6856313442f3416d8e2a32da051c2b1043a05b43f084c502221c4469c896f067625fc46a8d8f029205042948537015a008446c8d931af62f440058a19119e231c34480a319d20fdc20f808506ae15c4038849d0b5a0e04390853d0fea1ff440688b712260eec3ac84ff02a21aac35684f086770ac4156804315560eaa158c33b08820ac40a081490dbe09fc1d1816d069a111c15f8aab082e191c32b80ad0dca364c6be88d5118e237446785370bd611441ab8a3112fa212c11b88af119630a41f188e085631b7c19d83a300860ac41b944418dbe0a0c1d1810d074a27d4037433b867612d21d1c4410dbe0a0c1d18d8f0222132434446df8746075a220c52902da1f8429b86df07ee2aac20b84410086235415a827f074a0e9c6be8c79118e02b437287210ae21d7447086e30dd32894370c8bb0e951b7e51183a38dbe0d3415a82bf096a0e8c1cf84470282195c37046e5827e2362371c57d05451b861b7836d06ca1ad446788d511ba04fc46c8d7b118e1d744708a33109e0d9a36fc04117a10f3e5e883fe82db05b41e746dd8cf21012313c2670c8e1aa4313869387d61a4a36dc55b0bc51b661968b488acf159c20c46c5867e025414282b68b8b170c0ec85c486770cec6c746b78502002a2e1c5c30b8918761e9861c8b8701ec2e146b58bea07e422340e78d06039a358c22d1b2228f41df46a38bea256a2c2c2870b0912fe04786d7097e0182241c1fb03d201bc1f9828509051a7e05d8b688d3b1dec48c469b900626d2073c23701cd1a4e1e983d68d17021453840dd800a037467646898e222aac5588cf4867b0da41c542bb84a6001c020835b01c20aec19e82948ceb16543a4466380560aaa32fc8ff111519762af85e28cb31874367831d153119560238b208ca707a42dc85e48ca32034186464582a60554477434986921b4a321c1e903f601ba320c4cd16d918fe1e9825307d2280a31dc27100760efc15488ad04560c945e2463980d6134a31bc6d50dae19a41e8463584e20d741df89510729106e38d891684230f4c1f780d113be1a3439686770836167c10881588a7f01a429f462d81d2300c0a58d8b14d517fe2ab85bc8ab717d40fd81e90bfd15560688bd8815f054c057817a8a2f0d94388870287870fbc1e141af822a33a405581af0b79133603285aa84ab222c468412d967e2362032c55507be019410e87290e4e1cac38983e507c6126424d88d511b2232c46788c706ae032c1c087f50ff6203412a88d1081a0eec0a9812c84ab15541ef88cf0e5623541ab8065043a0f9446388d901960e043fe891314220f8c393872904aa0a5c24c859f0e8a1d0434b86f90df61bdc31684cd118a289c52381b9099605742f185170bcd133606583ff00d207d4266852b0ae213fc224855b0c35133626685370bcd18b639486f90df618d43f0862c8c6b15541ef88cf0e5623541ab8065043a0f9446388d901960e043fd877f0ffa284412a86ef0df62314065864d0a5e))) (q (q (ReplayFast.packedGroup 6 0x27041dd81950ee90ec6206873d115222d440687ef00a60bca1d6c00111ae233c1aa82a5118e0dec29e838f079623521c7c8eb115e1fd440688ff06aa1c54206898911d227042b9878886230c2424b849304e20f4c00088d70c8e23843ae86410d2e221c08243098c8e09c413383ab04e20a6c1d688d9062215bc38a83d30002235c38486470e7222a41f58627116e0c243a888d5071e0f1c3fc88ce86230eb400088d70c8e09c447084cd0eba19040a38310875b09c41d6800111ae191c6c283b1093217d41dac4cb0dae276c2ad8405096e18aa1d8c3d3092a04121d6c64704e2099c1d5cd85080a29f41d3c3eb0805091e12388ca874b2f0c4ec424f849e232a1cfc4d30b0201ac043837d934a0a521a7c07b06f90cbe1ae840d13990c662668474862b1c84206888b12721d62189c709082a2d946318c5686230f942d3430b86460aaa183c3c9119506ce03481e503660bfa173c3cd11a90b6638a852b0ade08b406742d186320b6418a83d6837b13740de42cd817a2c7a15ac67d0d0a2082159c4d909ae23ba157c30b060d06360c688d0837b14cc0de42ad8e420eec08f8644811b0234269419786ae123c1638723040e0ee40cb8424854714c44624299850a0ad20e5c71103950a1e00488d0850708dc309427f8e420c22128c35d081a1c841dd8b35066d09362bb898083ff1374299850e834304042fe85b10341078e1e989370c3d07660528884839f0d846af41cb86de29ea0d2c5331835068e2d7871f099e34cc2e1849f03b1062e1ea829882f306cc2de412390a21ffc5db40f78b1a1ca426f87f680fb027426d405380a6013c033c35d0619009e01383bb0a86151c1664027902220343f888a90a821cea00fc6ab058e341c3e2400991920c442d58009050600540138643003e092c15682af04a217d42238aab07ba134425f401f8b562324004801504fe06340d188c500ce23541ef88e106ca1a240388715050e236438383db07ba232c46380bf0afa262c45488b51162203445b87c1176214bc65d8bab00961bac373844b04ae1dd44a68177003d009e00a85ab004e00fe1ef88e0804f019c46a8721002a0d9446485ab0d1201c40c68707001209fc13381a3118a009c10e824b04a6268446588dd0122048c4c685eb0d060fdc45488af116e17cc43a8b47151a1d4430885af0d5a1aac3be894d08b21daa013c3650d120a1c46c856f158222a445b8027001628641fb8a8d0b5a1f8467440278ade2b04459886b115e212c45488b710fa2034296872100e200fc67780270c8e02b403e8a25124a0cbc37586e710ae095c6d3862e80cf00541e385aa804f22bc42588b50f8214b41ee88c7017e072401340159192068c0c683110b56002403388d9118a005432b80f702f2286434486ff13dd05e632b8313143103de4628067002a1f8432b88d904fe107c1d3839f074a2aac1a783130a62002c27080f711c2149c2d685ff05a2343405540f78b7e13343208883110d0056467826711ba005447085bf07ca0f8c1e688c71196235405e82370e422a443fa85f301ed03ee02983ac81ef02f411b8a910ff623d43fe87bf0fea20341ab85eb0c92073c58c81ff0cfa129c32283bd07760b9c1fb8c6702f100562f588d90506099c3f080fb01ee005406c40fb8bea190c22383a7074a022a07bc5310fc2021405e85770392322c6148d110b5a1c4445488b51166149c43e878510d603f4583812708e61722045c5331285019e03388e1118a233c0628715011617d4296856f01f6019c470808b0bea15bc462852d0e2a233c06284e905062894560816d09aa22d4457821d0e2228643e0884b01ee231c1e588d507c2232c1268cef196a1f8429d852281ef15bc29680c509d205ac0e482d101ee16b4013803f0fc233e4344408b80ce238446288cf018a13a4141808b0a5a15bc0c584470372078c56082a302da231c07b88b5115e219c10e8a190f82212c197802709820acc31b418b8ade1c5407dc3f7074e0e943f08a2505461b82045c715018a190c2238aab082e0d3c26888d511ba0d5c2f5852f0c92114404581ff0afa03666c188ca81172374228864906ae072c6548bbc80cf13a44678283118a0f9407b83e31196022c06c8066811703142df83cd11aa0f8c465824d07ca231c274828301b211dc223808b00de069407d88dd0d2e19644bb8371031503ee2b8823701f62a42126c3570c8e195c10ac8dd0bd611440ff40d98b7e0f3446a83e5118e0fdc555807101b2237432b86410d2e11dc62f84b315320412033c75d076a181c22340099192063418885ab0012233c03388d9034604b41d58d65118a085420b88d506ae2aac12688dd0bd6192422881ff19310856467841711aa0d5c55588e10a5e0ec446e85eb0c9211444be821d042a0ada1d8c657069e0adc10e8c8e802b192400a43ad80ae19121d5c00900ce233c0d1812d11b223242d58311031a23141a9836d17a22354665852f0cae085632388dd0bd611440ff88cb07c623840e5857d1b0507fe11b897c83971c6c32388dd0bd634942288609177a25f426b84d90cf61a040e54067801223242d58311031a068c462806711c20ec41d583ad0d120dc41b78bd1022e13bc10a84c70b4607fc2ca43ad918a0ec446788e100e213a4462842d11ba17ac324871119fe0eb446a835317a233f457480251196) (ReplayFast.packedGroup 6 0x1a3c39383df119e150c46c80cb0cb608c41e688d50e420d5c54887f50ffa1fec406891311ea095437385eb0bde13cc16083b9077a103c208815508a213f42bd81730c8a2534015877684ab0c5c275860e8187030c17341d58fea203419740c38bd20054347872707be233c0ea88c506ae150c46c80cb0e9232642af82550186237212ac3570196021432d85f907360e043fa87fd0ff61efc489877f1762152427f84f908921b9c4ef8d810cae232401a819309e1075600a868f0e4e150c46c88cf0196075446e8c990bf20954548839b843a08a44ca88c884ab1c9c2f4868f0e92157c3fa87fd11fe244c27f84f9089213544ef8d810cae1f8429b8a3704aa23220eac0150d1e1c9c2a18c99119e0d5c46c80cb018708dc2cb40158bd2321424c859907ca190464c83cd07be231c46e88d5119e08dc1ab801503f21894294853911b2032c2cb40158bd2166432088dd07be233c1e688d506ae326411b83e5118e126c46280bd07021fd43fe87fb101a284448988f50b86075446c852f018615241568821081a103c20888d10f1a2da400a41d5879a23542f483e5118e0f7c2cc8c99150e132c24d85430df20e6c294862503aa11144a186d70da61f841f6439b919e231405e8357073607145f1439b8bd2190446e88cf046e0d5c05e83810ff623d42e187fd105e1fd4406872107461034207841111a20e6c00a803b0a6621522e1c5ed0cfa18321d1c3b907760b0c1d145bf858e0ab2168c3e505a223ca00dc6ff00362ada22fc6ff0c36117c08245b1810a1c2446645a7821234522d1c9db0d6912fe38d8811115e0ee41dd873b058605540a884be8b3f33741c5459788a20e044be87fd0dce244c680409f8ade027a2c6c0cb163d161624887e48b0308a43fc40db918e35b406d4149915222d447f87ff0291151e2c483d489eb176436a42b9863a0ae217ac597118d0b4605e88c6842317e434b8711126e13d41f784f304220ff416882f4805f00bc46a45438eba19d22a0c533094114964e3840083230394020814a816700ec05981908a3718e43684515845a1a0c195450d8bc616e44ed44fb8b6a178a277c3ef0d4510d61f98285086907de26581f689b714cc2c385dc899f10345bb44c982ae1ecc3c644c786aa2342091c0c50afa048c27f44bf8eea05da25cc4fb0c3d12d63418451018a08dc01e87af0dd61b9c6198cd4807b08dc3418851109a1ffc47a803d19a9098e1148c00819f098c46a409f8a56033a023c005008e027a22dc06903620bfa0d9c1f913b61b2c0d985e486fb02f46ce42bd86fa0af204cc0990f2d034632b80d0816f136405b84f88187116c0618a2e867712e425e850c85bf0cec46542d185be0b421a4c3491195110e22188ca894f0b7c2cf43438686232a0f8c1f1119510c621888ca847b0b7c11e42038406232a24ec5f71195123e35288ca880f101c465447798c2232a23acbf71195018616f806088e71a54465444185be1a9a12fc2df04bd017e16f805e85bb0b7c16e42f785ee232a130c2df04c10fd616f83f4887b1a44465425b84b6232a17ac2f511950d161a288ca8497092c46543e187c2232a01ac03516d5064e43e8b9f064a09bc1578192832309c401d83bf0c760aa4456822b1ac60cb4192876b03221df2059c0b3151510ce669862c844f1c6c2be84ff10a2212c3ff88af044e2a42159c0bd112108ee05c8768844f089c3028964844f212c4578847044e08ec042871b06ae2594413867b0d020aca216c06d03ca35fa201c53509ba24b44d8800a833f089c11d8002833b067c0ce43e3982a34520e7c4d71b861e9441c414986aa073c110837a813f052404f814a87b70f6c46541cf86aa0dec479822f039e2f9a1eac5b50bc10f2632b810486231bbc37a86f10959077e3c887c903bd0c2629b81f9054b1374316429b9b0219046e38318810717942f386530b6a276c1e580830dad005e00b81f38c9e23720cac3550549005e188830904e20a6c0ca801711aa1c5400088d70c8e07cc1e488d9078e233c1aa837b11d622bc4b2829e87930f4c2c384df0792118430f80210a250f263978090875b17d42ad86d70bc616dc4ed429f8796231a0f9c8d50c8e19e4397849307a6101430e8105004a02463e684ac802f0c4438a83090a7a09c41e9829f053a0a6c323826906ba103404888a9116a23fc40687ff0fde27044ec80fd119e246c46583bb029a026c1e482f30cf205dc202861d0ee6112466e801706d6139c05680aa81230654188830904e2191c133809111fe270438a8001075a235a048c19506221c54184849304e20f4c00088d7053a0a6c32382670f4e1f9c3fa89d9119e246c46583ad1382200c402880f117a02441e482f30cf2242c30e8cdd09ce04142c38174833307cc463409186221c541ae840d04e20f4c323891b11960eec4e682c7032a0c2429e84930e120a7414d826904da02441e482f2812314a438a83d30c8e19e40bb86870c3a1ee44188cdd0eb202440cc81570ee61dd4082869f0a7223121e4c40d0002235c02983b0875b17d424983d301fa0fac27185b507ae14841f985330c86041433c86bd0cba1cea0cac311061214f413883d30002235c14f829d0536191c13683ad1236232c1e388d5032a0ec61ee88c6832b10341ae87150e1215dc1d881770cfe1a1c4188751118623044058813039a)) (q (ReplayFast.packedGroup 6 0x11245d540d59b0a156427382c0810f0d9438883d301c20ffc45381f506a20e2466e80d50212021c1d7843f0dae36142ac8ada8337261403b4083802e000446b82fb119e020c46383cb07c20dcc46a408385f6233c010801711b2000446b864d0c8e032c1d6890d11aa1fd43fe87fb11d60f3418388ff12261dfc45788e104521a2c4218c290e2a15f40cd84130bea259433c867f0d0e020c0e782a106460cb4367894d07de14f424c41cf807612040e784f8810717d432384cb03ee156c1918083054214a423e84fe844f0f4c113810485f719341e9802111b2000446b864707be0f741e388e1118e235438a857d078622d4614873b044e0bea1e1c017101635021dbc4490db90eb66a0888912190e562c5859b09310dce6a0888914110b3633c89c70e7624546b3428b859a233a123c01101b107be2398442804307cc1db80010c8e0a5c46b864d07a6008430e8405089211840f788cf06e60a2c35483ef14fa137c1d685c1072a2f4410a88d50786091c1d0800a8787233c10e8297094e0574233808513b21fe43fa87fd11d62e8440688b7105e22bc46282a304ae336c38b803b161212121cac1f30c8e19340108405052e000446b81ef05160fbc53e853d06e6233c30e821d07a60edc4688195076a0e5452f84ad071e0b3c46a43b5832a03621d6c64d06210a2e1b983eb080a1174230861d07a60f5c107828b09ba002c12f8bd1022a0d1c25686d1059e134c03483a10b7a128428483e117e50e8608a84dd0ab2154c055850909410dce20284610c3a0f4c2fa830f0d9e0d1c12f83eb041e0f5a187c5f5080a0fcc1f7864314fa161c1d684d100de0b4e2db85330bc107be0f986470c9a008430e800111ae0a5c1248cdd001e07bc10bc2170b0e07fa10bc5f5080a187453e83ab07de1b3c4ed830f0b7215020f7c1f30c8e1934010840508ba07bc10b83b514f9085e0f9864d0c8e008430e840508c224ec66e83d3042e1c442ac81150671085e32381f30c9a0f4c010861d0492003c20284611ada24ec66e829705a507be0f9864d0c8e008430e8249001e10142308d6d127633741e9800111ae0a5c0f7821705a70c44381855908d6153c19c85190a1d085e21f8cf083df187466e840508ba0f4c53e83ab07de085c145843f03dd0a2e187851b0f6d085e377871101df085c33b402183e619341e983b70e2a191c33c89c71b0a0a2c03b86bb0042187c1ca83730972137c1f584ad0aa6153c16988c5054600ec077437389be0f4c4678229068222d43ff8aa711a21c4410a83c311a9008626f867907a60a5c10e861906e6233c4ea88b50ffe2a9c468871107fa1704010437389be0f4c12e82491276003c289854f06221c0a145c64d06220a2a0fdc1fb06e50a2e0f98d8509be271c33c864d07a6000446b83b70c8e0f2438185530e5e153c46a83a107ca0b4c462803b02ea0a8c25c80ef8a1e221405680ef01fa231c2bb81c9194e1cf20bac6db0a661af40ba85e107ae0a2c32143e5938e1c54467822907870d5c5df83408743235433c821d0c32144c05683a107850f260f9864d07a60edc323829706a61bec1e483950c3e084c0108baf19b9008626f88cf04be0084289855f0ff10e561a981f308c22f4449d87cd11a2233c2d888d5002e1034553888907290f2610e82290c3e2fb446743c3907a233a1dbc0010c8e235c32688e10eba00546c08697053611741dac3ef011a0f0a1d0c249001d0e6e074853917e90d06498840085cf042c68a42cb89ce1c442ac82c1822a02aa12ac61f071611240568d36844f17d434c83b4842b0db41a042118b1e231a0ecc5b900dd07562da81d90ab9071e2c989f282fb06c41d080a7023103e61dc83bb059605542c240cf83aa276203bc5f50b5500f601e87f500ee032c46385ab07c20f2c06740778fea0054470891111aa01dc46284b500020c1c46b407789c616d429b88850222357201ec451002a238447f8077118a03e42af858b0a9a152c46380cb007a16ac18388d5044e14a444280fd02222704468403d81961a0c11b858d007a1fec27e88f5182103e62d58077118a07e4061c53707a901de228801511c212d400088790a5e235c00488d10246036200ac5e9002a1ca42c486410b5632641ef80770186231446e88cf11b208dc07c88d516821fd43fe87fb101a22dc48988f510f21ebc67384d504a206320b9c3f30d9d04c636b86d307ce0fca061c537018503e61e685aa818717a400a85ab03f2151a03bc5e9002a162432084930a661772032c2c5058e23ba00ac0150b55013e09881fe802b17a400a8647190a01941a686d7099612644d584ed0a86192402788dc80cb0054464864d03e6005432385e90c8201940a3859508ad00561f28015118d00ae20883a2802b0054347872707be233c2a188d90196030c015800911922344276835519320854027c68f092a17e41e4402b8a5205ac347872707be233c2a188d9052e00ac46e8c990bf2013c22486211b02129c07c852f08f62f3446288d103f22ad2027c5e90d1e1c9c1ef88cf0a862364065802b193208a41e688d515221fec3bf87fd12261efc3fa880d06ae1d242af88dd0cb613f437384d709b218a4027830d02e6103c208817d1299013e114832d009e05fc03b82aa82e7054440688cf06ae08a414b830d081a103c1db88d10efa08440e3876a8057) (ReplayFast.packedGroup 6 0x66e1e388d50cf20054470871b017e1cec457884b116a1f04454880d081a080c0cd4233802a031425e866909321aec2a6854f08821ae41b282a50b560f44119831d1ac90f2632b83b787360d6c3018545114d092e129844104950a561a685f5002a111c1ed84410cae094c6ac833f0636001c14a43b3802a07e41d883b30a722aea0e8c8e111ba233c544887703a10ece1d88abb06df03a4219433f8daa0afc268804486670a5c004420b8bea07e400a8aab09a217942a584a3150a061c55d85050a7207e4555841f082e082c0b483b3146e075c43787e1051a002a18cc4bd002a0f6c1d88abb092e153c2a8823d01c2018415283330b46043418c43338bea07e4555843b0466134404786150bca04f45d9431983f206dc2d142a587a6145a130c1f9097a00541308d85157614e41524261802a238403b83c711aa1c6c06281f9119219e42af823d0e7622a447f85370bca1b0435e86c709a2111c17f81a701fa01bc18d8ca504e21a4a119caab083a10ec26883d10da9086636a82190a96153411985d909a217442238419063610a40d88520846708642a686d5024218e414842198daa023410c829106360ec40b585d9088d08660468b3706d212b40edcabb076107361b481210a0a0e2a0b9c49902ca2b720a6c33f02e5048659b8218811b02341db40f780720cb40e6408d8eba023418c8015010a23741e68c99172a235411b83570242191c0f988c9031a0d34276888701ee076c11984930e521d2433c814d070202b44f88465003a009415f414d8a7a103439087f50ff6203445b87ed065e0eec029811f058e0b0c0a6815302a20bcc67088150b5a1d645cc847f0aea1e4a119c4ed110e0f3446a840d069a0d5c3908c99046e2e5404280150eba321424c83af0d9e126c25886a90a2602b41c087f50ff6203445b832f0776014c08f8759058e0b0c0a981550c8a2c0c670833281ef13b4443875d011a03dc6428499075e1d24258823282430c641e688d506ae1c843ae808d11ba326411b8b9506ee13a400a812111a2063414b826304c223141e483810fea203414d86e506de2cdc1468a3f084d0f2618c875d011a237409088d1172a326400a818d04c6231414b82b5815a0a6a0edc6f909be14040ed429b89d2344429a811107c61442090c3cd11aa0d5c64c8237172a0054490802d881a1c843fa87fd0ff6203447a832f0776047c2e182c302a605440aa8ce10c261a141718121056a00b40e64147881a203445b8257065e047c17682c70ece2232046c015099a0a6c34b8937028e0fbc046435f846e0d7a1dbc3df119d0c661ef8318875f025450e4319919e23643ae831911ba326400a8b95146621443ff858c856b1e344a682b5172d0ea63ae864086b324741ac43a184621a721cac58712cd0dce2af85148677137419d85dc82f305e429143678a5e00ec5cd8a2682d705ac2d4436382d60fd207ac16b01e901860b5806080bb05ac02e416982d605a20c4c189118d0cc62cd88c68657162c46340df81be231a076c0ed118d061e0c388c681a7034c46343238b42231a0adc15b118d057e0af88c6816714bc05941b38d9206ca0d0c1c10341009e38c8026803f1c8c00f41bd8e1206f218ac64d0c750c161b883a085970dc4165423b819608ea0cfc237033d064e0028192810710fc04142fb8bea1b6a17bc70706290b5e3858634834f069c22d42bb8cae0aea06ec4e101b90b3606583a8842f1cbc482413981e204e2101c52f05ad07be1a28202837f17e40f7419381ae169a0a4c085029104ce1828af2822f15fc0df40fb8e22045c2dc852080570d5c0428015118a02f40e481f50fea1ff43fd880d02661efc3bf88f501f6190446e864b0bd62e8c6ab8685006a064c33c88fb0e921594389802b129903ee2af888702f605fc32d80fa82eb232403b8449059205d4078846103e607fc46e801511c201dc2af858709320fbc36786790d4208b43098877151105d603b82c908ca0f4c10b800f0a16242c6c283eb0b6a05d210bc0770592119449d838b19ba186410b42c9899632f2162c2bf0716007449d42c186ba1034457881107b60f74544832f118e15fc2df429d94d20cac34d4259846e10dc52f41e1892a0782113c3d905ed08361a2809505bd07d605e8d6683db095c26483ba839f3574467419b86ba014c198830c831f08b42f782c506c6088c106829d05dd04264ed83510ca9023604686cc81ab137c29c85870a1d031600083db11ad008601081f2810f157c5444083955610ec26886d68043000446b864d0042191c04188e1099a1d740a384568107191c010864d0002235c04188d1010e233c46c80c5118a035446383cb07c2235450488eb115e0d9c11385f503da1a346c283950185035638a857d01960b34065857d0802101410e84490f01031632380210c9a000446b808311a2021c46783d311b214bc062819b08ee08a413287fd122603542be848d076e13fa06ac6470042193400088d70106234438a8087119e236429780c507a6066c23b8259007608a413287fd142204ac0c78913027623ac45787fb0efe1fd440681b9130a1c4446383cb11aa0d5c11389630cf21a346c28ae5077a1cec1ca84fb081e0b1c2bc86bd129a0f5c1968724810f0f4c1ee83c7118e235404388c501aa0e2416440d591b214bc1b2871107a62ecc66e80d5080a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f447085770e2a1ce445488b70002235c01588c9012e09046c9809f11b2334c0e1409f8056000446b88c900fa238402b88dd0aee1c5439c88a9116e025c38488af10961a0c295809f08a235ac05b82390dd6051c2434097869a237434185eb012e23640748cd3078e235419b85ad0a6a2a6c66785111342191c162409791c6237203ec00111ae0f7c0154057805600b600083b111ad00ae015871511ba1a0c4678097046e015c03e802d118a0a2c3fa87fb11d623fc3bf87ed11ea22bc57f873b0ad615fc0f9803b04462e8c14182a71142338441983250fa2253413d81bb082a0674080814f0f1d00b600088d7119e025c015805701ce17d403e87150e6623740fc810d11a20d5401688d90a7207cc059410d8e22043420b836281671c5446e8683046e021455383a101661fd43fd855f0ad615fc3f588bd11fe23d42f08aff174616b44108b65108636843ac40e791ba1a0c11b857701ce07cc53440e791ba30a445a87ff154e234407388d903ea231414b82b519a9039e2bb88dd0d0608dc06588a280fb0a5c38a88dd0d06000446b8d91060201f443d85770afa23543ff88d903ea2a9c46288d103f214e40c640578056237446782db050d00b634180cb12ca245466a402b81ce2384467809711ba08dc00088d711b21d7404683cd11aa00b40158057098a234203ec8dd046e2c6c03e8cad10f501f605a80c706ae1c8446e8237163621c443d880d026a1fbc0b7876b15fe0b0c18684110ef9015e26788dc805b233c470800111ae039c1e688d506ae1c8446e808d0bd6236400a8097050e103401688c5017a0b440e488910fea1ff440683170f7e0cbc02983bb058e05fc0aa857500fa20ca016c287081a000446b88cf06ae1c8446e808d0bd6005404b8237010a192401689af015a031c02b86850cfa0ab440888750fe2183c26a84490a6a144202bc72111ba17ac00f8d0f10e221d440683bb055a05c4226805681cf238446e8015119e025c00088d70466023204bc8cf04c2025c46e864f01cd0a5616c88dc84c3000446b8b9511c1025e467826111c20a1c1aa809711b909860008b9511ad0966076800a838714d460181c3085a052c4b482991b1d092e1ae840900b108ce11b857106be1bac119405780ae130c257416f85e205bc1de423d93760af206fc0df16c508ce295897884330a0400741e3817e15f429784511769076e2e586d283a3164c31241cd91ba07cc2288cd10c1d066e18d806e831b14fc20b85a2821b168c1b1810d133d05a62ac816882fb0b2c0b480aa824307e42fa800d0146044425181d70a7e0bfc0908a230636276c268820b01061b4c24a83d1126d04860fc85f5001a14fc4ed85a30416020c56783e707e2075a08cc083088d03d600686cf0bae1b42033c40d00ce11641d140b391d621d4570403d86c6018420c84d10695003600a88e1001a361446e86a10cf2157c2d58007119e08dc12c81d11552193c0c6400d80ee16ac01e800711ba0034467403d802a238433c855f138e36142c3832b11b200f400388ce807b032c68d802791e6359c143400d8b0e00f446c4007801a009c1d880070a9615342c3831904c22342003c00d004e2324003855f002a02ca013c3db097a00541a683b1004e2aec1d9868d0465009e00a8497047a092c1e4400d800e1c1c25e86790abe005400688d90b0e02cc15287151b0a231446e849900121a842f586490cb623441e3873b11aa22a4457840d06ba23fc4068875072e047c013860b01fe3382059c8e10e2a361446e83010d4100360038707033619e42af801500da00344e380f5023223846c288c511921c54195803b017e34a452c873b100621fc3d487d90dce136445780b302560d9c5b488d11a461c446398328823317d41a6865704a608044a9833e81eb003434680070c8e193400385f5033612f44648009069a13d414a400d800e003432488dc801b01b433c855f002a238446e87151a55001e25e8015001a001c24b81da800f001c49b8015097a11041ed406d8a5e231201ac8c51192235405f88b8800f17d4006819b097a005403686d5068e001c11e81da800f066c2fa806d0daa00d400683d301ea078c4538023000e2ecc1c584a90dea0f5a07ac4bd03361a342fa806d0daa276c006825d049203d40058385071205ca07ac4bd002a03d41958d8481eb0f4c55d80f50a9e0fac5d7406d8bea003425e80150d8e172c2ec85d107620f6c2238abb047a153c2a683d300da0e14255406d87a6078c453801d0046052c1c5817d110900d600685f5033612f400a834d07622aec24b83db049611041db82bf03c6007419f400d867a19b4006836b0cd612b2006c3eb07960cf4335866d0d1a066c25e800d07ae17d429984dd0242002c0788d8d180626f42548218801b01b41e5833d0cde19ac21e866d0d1a17d40cd86790abe005432386c30d8202541fd853306121374256865311a2046444283690e121734005800d01e214446c684bb011e01bc19083f711c2231446488dd06e608b414e87d9006901b61e5833d0cda11e420586c3012a01b414887b7039901b6036831b0d6a046404543cb867a19ac336836509590cf625e8232854b005447042338b0e126207ac0f50016092419e419b8b5608cc46884bd0cd212642c388d90656152c00a80c508821afc35c855f03362314130824b076d) (ReplayFast.packedGroup 6 0x41d88365001e2ecc1e3825d19ba33c408a8339083e05a200fc4df0429001e47085ab0002233c00388c501d2007c04b839b01aa092401740978002233c00380c5118a007c07488d1078e0ec42bb80530e7a19e4200813919ba018e29a82e680a715dc46a840d06ba1c2438a88a91162203445b8053065e0eec1768257066e1294163815310622c2404b8687089e1e4a00fc00101d20f4c1f489ef0c0615a4005400791c216ac00388cf07620a5c1ed83c711aa007c0318533072a00041e9802f126e09242aa401f91a2008418880010aee072420687090e2a046c1e982a312aa16bc00f893704fd007e01d857703921e9c3dd87d710ca22a400f40638002003c12483d30bea24dc2aa84010c3e161c26f850902ea1b1c0d4402f8bea000449b83ab1b0a0534148401f97aa02bc45685a50e7a19fc477401383e20002008c0010bea24dc4e38347061e1b3a003c00102360f4c46788c907d227bc129893b071608645fd40018002236400385ab0166018c00385ab003e0f6c467800900221314462401191ba08c401780110025018e2d5801f00c601f44624063803e237400385ab07b6233c0048231005e004c00880b2803f000446c88d1000e16ac64c8063119e0d5446e80bb0bd616c401780010026238438a8c29115222bc40688b710ea192468b80cf11aa103412b832f05da0cdc1dd86ab02a6067c00f8860819f039c2d540bb91a2001c2d58063119e16c4059835511ba00bc0008013000e1c5461488a9116a23fc40688b70ffe24640f388c51192033c46a840d04ae0cbc17683370776199468885ad02a602ec29a8885018e03f409982090739033e0038343000e08346b685ab027e070a03ec0a30a6a04440c984390c7901d60198488805f01d42d5402b8e220d945558cf50512268a009c00100262362000c0070002235c18380070002235c06c8007018a235401589c3119e000446b88dd019600bc3fe87fb122623d464c88e10afa0732015c007018a233c00088d7050e326447080d911ba032c486857d0fea106c406867b0d0200aa031c00111ae001c1ed402b86ae1c84003840d075a0cbc18180e2802716ac00380d9002607e429c80070bea0d1c0e8807d11ba018c0038013016614e41ed88cf03f2234448c87f5101a23fc1aa85f50e2a02144e181f3003e00ac2af8aa90cf60c1c46a840d019e350450980e3841203e2015c8dd12321fd445b880d11fe0d5438a8085000e17842d6830711aa10340678d4114261d64104866501f1007e340801e8027001c015801300eb001c06c401391ba018c11881f301c61c542158007118a02f401d83830fea1ff43fd88eb101a22dc3df877f11ea22bc0fe82a705fa0c1c46a80130afe15ac03a85eb1a1e09ac68b867b0c8a1244578820680eb0d5c46e8231010a01d2009cbb1066a071400940758e2a23744fc8c31189209dc340807481cf001c18340e3800e02ca06ec39907260d8418940bb9522054c0cf40b39932238204fcd0d04b1021e5f78d791835018e03188c880fb1ad4555820b0561018e2d5806300fa1f842fa853903f207440038345088e0c1c05184dd09b61a8424c8087013e24d44428d1f021e10a204fc007036a172c214831f0691021e0e885dc80c7001c152828707b6018c03ec0950bea001c299807d09b61a8424c83ef0861018e46788c509d2237432485eb06aa1c5400380d9060e019c05e88d50fea1fec071840d11fe203447a82b310860eec68b80ff04ea0554031407d8bea164c26581a880cf079c06c4057955a05e428e402b87b6233a00fc57f089a353439d40078056019c2d580b311b2007c00388c903e62374116807d00ae027c38a86830a6613741f580870abe161c2c98373040a1cec5348499100617b445488b5115e20343f7887515fe184c224844d08aa144400783690316235452782ad11a20fdc14689a2810f14cc2fa833b0bba189426581e90c86276c09840078bea0d3404a8241001e021c05d80070ba20eba05dc00f19a6144c16482c501ba0562043ccd30a22300c162401f80fa02cc46c80670b56027c38a88dd003e23241f386b1060223442af85f50a6613740d285dd01f6276c164401f80ae237403e85eb013e192458c802b016623642d5868300ce0a5c14383c711aa0d7420682c1003e21d43058449089a0ab440681a51152021a059c09f00fa1c5446e868303c6015a04fc0670b5600ac462809f0612236204fc02b013e0ec403e88c90042237411686830afa2a24457887508a2184a04fc02b00ce07e404f88d90a720dba04fc06700560ec403e81f911ba1a0c2be8a89115e21d451d82411b2614dc0a281910216002a04cc2b105fd019e03388c50002235c015807d00ae026424388dd131a22d43f78683045a2bfc45788750f8222a445b880d0aee07240c7807f015e091405d8767047e1e3204cc8dd00fa015c4c688b50f8222a445b880d00ce23142bb81c90002235c01582870e12027c1e388d5081a02bc2528053023e05fc05d80970eda17ac04c82e4813f237403e805700ce231438a868303c5025e38488d506ba051a03ec00111ae00fc0154067805601f44708067050e234414b829511b203a414d406780ae01f447088dd0aee1c5439c88af10ea22d43f788a9101a1a0c00088d70056025c116802115fe184c53485c3090e019c46e409780ae)) (q (ReplayFast.packedGroup 6 0xd3c527402180a616ac00985f503fa08fc010807d0932132c0fb89db0a6e194a03ec1fd04020fbc1d3872d01dd01ee32185370121008646788d106aa16ac00388d900420a7c26b806d0ac1014e467807d11aa124c00388d90b56004c10085f503fa01ec040857d0196014c20d4081802616ac0fc832b018501ee468840d1192001c46c8013118a04b45a08bff0fea1ff407e810101fe23fc508882f07d616d427185271a8201b423383f9002e289c017848b00f6293a03ec493119e234438a800711b216ac10081fd053e243447588af12ca014e33c81048043233c2d588d111920d5438a800711b223140968bb7060e0a7c3fa87fd11d615f447f8a11122622bc4b2867f0d0e01b441082030ac22da45b28c0a803f16ac00f8095002617d41a681f7093208fc277401f802616ac04a85f5069a07dc0038201003e0034082401f87d616ac03e88d5092e233c0098053012a17d41a681f704460a5c1248081007a1ad410580210852034c00f817281032344206800711b2004c462806d09f62edc5ff84c10fea1ff407e88ff101a20bc2da84e30a4e0cbc08f8467058609e42298031090901f61f588e1119e0254468800711b2080410b8231004205bc462806d0892048c14f4075812e080404a816f000e0d340c8801d03c5014e04a8007040217d40ba403d8bea0d340fb86b5041600f2017c45300e9004e06b85ab005e001c46c88e10ade234400983b115820f1c029402f805e232446888cf06aa001c46c88e10ade160446888e1000e236438a821f01b1010646788e1000e23644c288c4805f001c46c88e10ade080404a807d078e025c01783b102de2354020867908921c6c462873b0a5a02fc457884b1a6d01f64708715119e025400388d90ade2344100821f158222a41f5827f03dd0106003821504320a141408d8f00160394105804112d2043c0a0402f812e0812010c34d0041009639784e3160a079408785bb02ce06da010c09504161adc0c6401f8152029c0c481410102017a003c5ab011a001a008cbd1085d001e2d5802f00fa035c0838711071a001c47082870b562314008801f004a08a401082010bea00340fe823f09be00ec2e0837b0ff61dfc1538267050500961c68287052e16ac1bb820103fa09740ac81f2803f0e3414387110402009433c89d5116a1ffc50488d5003e08fa012c38d050e14c401d838d050e08a4010829706ee1c4410081fd03e6039c2538449004a002c0ae828d08ce08cc24484dd0b82295a008c007118a16ac47081a9002106be2af854f06460e9424c872d11a906a62d58253043a091a0acc0e707fa129c0ac417186e213740b881ae81db04340768a7e82e3002c1088d0d060a29fa083c02f01af02342d5402f8b562384017800706ee234408381f90bea05c4008819501ae05c429c81fd040213740c1825f0426083c25682330a9e030a06bc539069a08c435a80d70ace0d8a0cac2f506b105c60fe820103e6086c0b2c00d0185041e00383550e2a041c10e813997421fe2083c37704a609ac45a87ff154e23241a681f5040207f40b881e1043605bc15b82bf0d8a0a040218d8f0016017c03780d7020e058c0b281450a0e0d8c0c4402f805e2382048c5f503fa06a42f084d103b100be003802f043a23444628091032a06f409c800d034906f62fa81fd043a297c3fd877f037a07f42fa814d0c86080407386a3075e0fbc268818f00de161c16941bd91920974010803b06161b3a048c21d11a2297c47588af03fa1fd410089d50cf2039c04881bd03df0a7c46a4091821a23ac457820118960e3c46a81ef012100be017800711a2231412881e711d622bc61481e70ff61dfc10081fd03e600342fa827b11920084114803b054e099c188828387ae14cc35e81a884f717d40f9800d040207f410d82230a660f52128c8d1040207f410d821109be0a7c46a81fd0e2a080413588a9101a22dc13f86ef04a100be00388e104a6004410e83b511a1001e2d58007005e233a000c545000109d61d4800084d70d040004261873600020f0c1e10001071e0e38000837f06fc00041cb8396000200dc01b00010976187800084b7117c000425584aa000212cc3c100010346068800084a71494000424f8b3e0002124c435000107de0fb8000848b12e4000424384b600020c2c185000109061278000847f3614000423988ea000211bc48f000108ce1d58000846325dc000422d85760002111c4830001086e2aa80008433180c00042158c7e0002106c503000106060c0800084170d6c00040e181c20002104c5df00010816193800084030f4c00041fd926e00020fac407000107ce200800082bb057400041f1884600020f7c2cf0001078e1008000839b07bc00041c392e600020ddc49d000104de09b8000820b0414000419f8bb600020ceccdd0001064e48580008323229c0004183830600020c7ca7d000106361bc800083173564000417f9ab600020bcca29000105d623b800082e327bc000416f8c3e00020b4c2430001053e12e8000828f0924000413f88ba000209cc619000104c630b8000821b118400040e78c360002071c621000103563118000819f17ec00040c58bf2000205dc9c7000102ce32b8000815f1a5c000409784a60002017c001126e0d941ed871107a613a4688802f04920a341fe821b06fe0f1c1f982dc805f) (ReplayFast.packedGroup 6 0x15bc56088b50ffe14ac00b88af109603ac459886b115222dc43e880d0e2a1c1c4688aa7119202cc1a68053019605b40258a251a6e087411a82250dce112c15b88ef04ce1aac319846d0c5d014e001835502361c1c24f842b03460a7c46a840d023e0eec11d8425046a0e0201cc0130a5623842b78715119e2b04457884b12da036200bca811189004e46c800300261f8463e803900260e3446288cf002e0a1a01cc8d9002600e426280028073004c1c688cf00d600e44628263050d00e600180390026238456b838d050e08a426e871100a6157c1918211035e1fe400383530e05014e26e88c5071a0a1c38a8531007601d4056805300e6072a03ac00304520e0c52a87fb11d6074c0e0877f115e0a9c049826f0ee901ce0018229118a00ec298870714fe07c422488d506ae28241d287f50ffa23ac2b18573101a22dc41788af04ae09dc67187171299014e04f805280e30db409b406b8026233c1c688e1118a0a1c06c837d0f523032029c0030e2213743f080ed14fe002c09f8bd102e2045467480070aae02aa01cc3330027000c00988cf004a23444648355172a0f3464c88d5045210344458803100e239c407877f1ace27dc06380390619009600180b30eba02bc13a834d0dae12cc1cf4017972a098c64c401380060094009811b00a6238446788d1002e2322029c013004a238446788d1119203641aa82290271004e012805311c2231400988ce80a7000c46288cf11a2232401d8bcd01b1009646c800300d6014c059834d11c2234461488a9116e00941b188d50176090411b82ed073e2502012cd110a6a0094118816306ea042c437892d110a15442de4025800614d41a680b30fc2034415f82b700860f6420c802500ae082437a86ef02d615441e240258a6a100c60d80cf023a063c012806e80d7000c02980b3069a2384468829f11aa0d642af8323042226241cf823f11521b4445b859c80a7233c02988e1118a004e05e801280a7233c14b84c701b2238446881ef118a1034035838f00a6008a035c0030e0e12944d38c4a80a702c4060840d0e2a0e3c0648089115222d43da880d03422dea01ac271075900be001858319e100b618e83d0804700240e7401f80060d74138870b0e3615dc560840d115222d447f880d116e04d45a687ef194a01fc1dd825702a6040c3cf87a30f4a1d9c3c8817704562bfa00bc271029230a2009cc29116a1ffc6ae401180061c2c13888a9116a23fc3c28d3101b9001e06284988007004c2c885ab002e001c0018711002603840088365079e08040fe84d101060034016823e800f004c00183db0762005c00482970e2207f403b8007029e06740248a43051e190c08984d106a2023c0fb8060800f004c001800704022ecc0c8802302dd005e47085ab0026000c1b283db0762001c46c852b0ade00241c68201185207f445488b5115e203445b8785109602dc12a8147029e067467884e5022a0fdc20b841f11aa01fc08f8017118a364c0be40178a5602fc0e4803b0406275c09340138b5602342d588cf11c2007c009802f006a000c55581f903fa01dc1a884d10dae003400b40358026233c470801f00a600be2158003001208a400388d9071a2314096852f00762cac13287f50ffa1fec4068a1112261dfc3f68367025604ec07e81fd0e2a0154010803505420fdc20b802f11aa1a1c1ab878880ab15f4246827309ee05da01ac0030012001c01082a104ce26cc0178bd10cf2096a017c2ef05e60c0c0398b4880430c9436c40138b56000c00488cf11c2007c00388d90ade14ac11480850042231438a8ac1002605b445488b307ee105c55580cb0172203445b886b094a2354038849f06ae07b2009c0030e22004400388d90a5615bc004822902da02b40658aa1000607f408880131445007e2d5802f003e00d2029c00303f21c4400881110a6e324a00fc01f000501063d881dc806b231400388d90a5e233c4708b7d01b100be2d588e1119e000c18388d50e360d5c00388d90a5615bc0428ac1115222bc40688b71096095c5a380eb005e0fdc5558751094a2734038866503da032c59d402f8082000c38880110486094a016c55305f50086003898511b1007e0fc81fd0bea02ec1a38118802f028c088853700f601ac17f401380360502001c013002a16ac0018017003e008400981f9000e08042fa81fd047e07cc0828193029e06740fb8d930211008624980070b56007c00981f9040217d40fe81650209007e2d580210926001c46c88c50a5e007c46a8017119223444708715002608040fe81050cf200b42be80bf0ada00d439d83eb0b6a138c40187a9105603f445a8527144e0f0c233802e805b00b400140218026001c10085f503fa08fc08280e7029a132c0fb84b70c86143200fc5ab078e000a00bc00300ea16aa001c8e1119e007c029802111aa232403e88d1081a0d5438a800711b202042be80cb121a0eb420d87f50ff623ac1368269002e20343bf832f077619840a98155012203e4001844b00aa00cc1178776812308a425f868705c6198c0324081847e07f40098007040202041988104810316ac00985f503fa08fc0a6807a80fb234420683550e2a1c2400388d9118a04b45a08bff0fea1ff408080ff11fe2034508882f1226284c6a083bb002e14bc513813b005e11a43ca882316d22e0a017c52f005e))) (q (q (ReplayFast.packedGroup 6 0x1c00088c5076215dc38a8531071a0a1c01d87e10e22004c5d980ad0022236429d800a802700041c68287052e001c0a3814f005e0672008c00309ba00043888531071a0a1c01d800707620d943f080ad001e033c0158069084203f429385530b79002e51282eb084100060008005807e001a000c005052e0044003800b03f20f1c000814f0712067408486b5158614dc02340018022002c29b8007001600441308005052e004c07281ab000206446c98387078e06cc35a8c81034e10a2009c003000e0e2c49d86ff03f21f8429b8a9f029616d400e823f01c5002e002800711a2231400983c7002d00160058011000e17d44648097016603440c5834d03c6005419f80050032006c1274015805a000a008c01500120044468801302360a5c00383c711aa008400f88d88043001c27480e91a2214d40bf818300c60672008c003001215dc00a801311a22314138853100420efc154831504560ba4008873c804336fc3ec4017800609c446a888b081a200c40382d7101e1dfc19782e10551005600a800b8006001c4648219012e02cc11680010322002c074818506d2091200ac0090026232446888c50006072415185770e2a1c1c00387e1012e0f1c059818b04ce235420689550b5a005465280fd0a3e14ec10685270de21bd412240158006072438387150aee10344aa835d10062024402880f10d622f4197825708e20932009c3db000d00261d88007800e0024009800d814600e2004c0030026233c003800911a20d540fc811b010a10ac00a88e10e2a003401288c915ae09c413e8aa7179a0cb419287f50ffa23ac014803311fe1efc45780dd157a14dc07e841502861df40ef8775015a1e8408b82f9013602740bd88270ad617c441c400d8012005447088d1006e2324006830711a90036001871506aa222c206880311ce203c4798c7113b20cbc1dd80c7016a2174110813302a205542d982f68013000c0ca81f90bea036400488c901660d3435a820b03ee08f4231804300be003406f8187027a05a42f082b7036a066a006c003069a1ad411e804303ee0a7c0fc8017046200840c4800d065603d412c84990d66174421481b1028900860d6815f00de08fc18f86a2802f035415b800d047e0c6c0c4815b0851002600188d1154e1fd447f829f11162352003c013054a000c4628017001200ec467864d071a008405e800711b201b416687a906ce04ac0118229004e01543fe89130275008e001803b017a0b343d4803102560d9c43f857d04e60e34042830711aa348c0b086ad04de32ba003c003119e008446280bd002617d4004803b0fc200d40dc80070452009c52a87fd0a52284409287110ec9001e001801303d2276c3f087110a6613746b0808b038e16d408a8499000e008a01ac021002617d4399800300261f84388853309ba358404581d101f616d408a89db0932001c011807106c5008e2da823f09ba1c440df823917a203cc07181c303fe19c40ed402180062314004803b119e1934009842b00462364096806d01b208a452a82650ffa1fec508877f06ce0084155402380060bd40cc85f50fc21c4429984dd034a07fc6b080870bce074407d809f0b6a134403789db0512126411f837f0d6604c4367401780260a9400188c5002e232401d88d1119e2f34183806711aa197c3fa40178006233c4688355118a021400987e1007a005c0dc819903ce02f43fa87fd11fe21f45088023006a010446c806d024615840978c9d03d600c4373847d08de01641c88630808314cc027851e806b16d42e7823f04b1008e00685d904b1005e001803d0e2a1ccc46788d106aa231400b81e7017a1fd43fe88eb11fe284448988af00462364036812312ca04ec09480310892114c22581bb00b219fc209894c8047004c059802306c6004c29980350832134412c800d0bcd00d600180130a660d340fb87e1006a00342c380f504b212642e5872d0ce62a7c28f80a5078900d626e853303fe179c0cf85e1136203cc26881d50b72028416a849880470d340598241017606ec0e686a309a200d200bc297007a1c5446788d106aa231404280130856036401188d9025a01b45db87f50ffa1fec47f880d12261fb409d829f11aa10344e0801716ea0eec08f80ff02ae010421287b9009a01e411a817705e5008e0598022807b004c2fa40398bea07e429b81110242026201bc003068e02ec2fa80b3039a0364051824105be07dc26882b700ba089a01ac003021a034402282b907a100c60e28b78804b0054059803c804714cc26e82f51362178406d85b5019e05a410d40178006233c1438355118a008c0f58a730fea03fc01b803111fe092c02c876b072208942f940138006004c29588cf002e1c1c3ae827519322e545f883cd019623541ab872100720094051800915ae08a454887f50ffa203443e8b4d026a244c05b84ff09f2112c22986e700ca1dac10380f707720544157877c804b000c1e688d5172a23440128035119100e600188cf11aa0d5c065852b09d21f8429d88c504c62bec0b088c90ffa1354059891302f2015a00bc003002614ac470856f0e2a233c383842b00722b0445488b5115e22c4459880d116e1ffc425886b093e03ac00b811b00a634e400488d504520d5c09a82571522032c0668d430346065c2e287730f1a23bc5848177089601443c940538006) (ReplayFast.packedGroup 2 0x112c4548065026a23bc355867f0ccd003e000800700262ecc1c68287052e002c1ed84dd0a66003c07880fb038e00ac02489db00c207ea005c0050006002c004857700021f845e98003000e00041b280090e2a028c3f0805b0e2204440eb801318fa0fdc20e8bb311b20a4c05681810dd1002e003803f0006)) (q (ReplayFast.packedGroup 1 0x32001c009118a000c297800f11b1000e0038001078e23541c68287118a00241ed8013176602b400788d900061c5465d8bab1316012c37384d908a6) (ReplayFast.packedGroup 0 0xb56001400180010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h43 h56 h58 h60 h63 h64 h92 h94 h100 h107 h120 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R u1 Z15 1),(R u1 Z15 1)⟩,Z808,Z1559,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z361 71),Z3787,(R u71 Z361 71),(R u71 Z361 71)⟩,Z947,(R u36 Z1838 36),Z2770⟩,⟨Z499,(R u7 Z1139 7),Z2144,(R u121 Z2944 121)⟩,⟨(R u94 Z684 94),(R (R Z1313 u30 30) u58 58),Z2351,Z3337⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,Z866,Z1590,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z418 65),Z3854,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z991 u28 28),(R u37 Z1908 37),(R u120 Z2795 120)⟩,⟨Z551,Z1177,(R u107 Z2219 107),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z728,Z1379,Z2373,Z3425⟩⟩,⟨⟨⟨Z181,Z3701,Z181,Z181⟩,Z892,Z1641,Z2642⟩,⟨⟨Z454,Z3885,Z454,Z454⟩,Z1023,Z2011,(R u120 Z2897 120)⟩,⟨(R Z593 u92 92),Z1219,(R u37 Z2281 37),(R u94 Z3188 94)⟩,⟨Z765,(R u94 Z1475 94),Z2450,Z3458⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3756,(R Z298 u69 69),(R Z298 u69 69)⟩,Z912,Z1758,(R u37 Z2710 37)⟩,⟨⟨Z478,(R (R Z4165 u60 60) u124 124),Z478,Z478⟩,Z1077,(R u121 Z2100 121),(R u57 Z2923 57)⟩,⟨Z635,(R u57 Z1251 57),Z2330,(R u120 Z3310 120)⟩,⟨Z785,(R u94 Z1540 94),Z2484,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3578,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z823 1),Z1564,Z2560⟩,⟨⟨(R u71 Z368 71),Z3809,(R u71 Z368 71),(R u71 Z368 71)⟩,Z954,(R u36 Z1842 36),(R Z2776 u56 56)⟩,⟨Z522,(R u7 Z1148 7),Z2158,(R u63 (R u57 Z3012 57) 63)⟩,⟨Z700,(R u94 Z1331 94),Z2358,Z3373⟩⟩,⟨⟨⟨Z141,Z3652,Z141,Z141⟩,Z875,(R Z1605 u127 127),Z2607⟩,⟨⟨(R u65 Z430 65),Z3873,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z995 u28 28),(R u37 Z1912 37),Z2806⟩,⟨(R Z569 u28 28),Z1187,Z2223,(R u121 Z3137 121)⟩,⟨(R u71 Z740 71),Z1387,Z2379,Z3433⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3708,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,Z899,Z1712,(R u36 Z2650 36)⟩,⟨⟨Z458,(R (R Z3996 u60 60) u124 124),Z458,Z458⟩,Z1038,(R (R Z2035 u39 39) u56 56),(R u120 Z2903 120)⟩,⟨(R Z597 u92 92),(R u120 Z1224 120),Z2299,(R Z3205 u122 122)⟩,⟨Z771,(R u94 Z1528 94),(R Z2461 u64 64),Z3472⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3760,(R u71 Z320 71),(R u71 Z320 71)⟩,Z919,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R u101 Z2729 101)⟩,⟨Z482,Z1089,Z2117,(R u57 Z2927 57)⟩,⟨(R Z649 u69 69),(R u121 Z1270 121),Z2336,Z3321⟩,⟨Z794,(R u94 Z1544 94),Z2488,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3593,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z843 65),(R u63 Z1569 63),(R Z2566 u58 58)⟩,⟨⟨Z387,Z3823,Z387,Z387⟩,(R Z964 u67 67),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2783 120)⟩,⟨(R u107 Z529 107),(R u71 Z1163 71),(R Z2167 u122 122),(R u121 (R u107 Z3041 107) 121)⟩,⟨(R u7 Z713 7),Z1358,Z2365,Z3386⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3663,(R u36 Z156 36),(R u36 Z156 36)⟩,Z879,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2618⟩,⟨⟨Z443,Z3877,Z443,Z443⟩,Z1002,(R u101 Z1932 101),(R u120 Z2833 120)⟩,⟨Z573,Z1199,(R u36 Z2241 36),(R Z3155 u127 127)⟩,⟨(R u71 Z748 71),(R Z1391 u92 92),(R u63 Z2392 63),Z3441⟩⟩,⟨⟨⟨Z263,Z3715,Z263,Z263⟩,Z904,(R u36 Z1726 36),(R u120 Z2674 120)⟩,⟨⟨Z462,(R (R Z4047 u60 60) u124 124),Z462,Z462⟩,Z1058,(R u120 Z2057 120),(R u120 Z2908 120)⟩,⟨Z602,(R u120 Z1228 120),(R u101 Z2311 101),(R (R u63 Z3233 63) u64 64)⟩,⟨Z775,(R u94 Z1532 94),Z2472,Z3501⟩⟩,⟨⟨⟨Z334,Z3775,Z334,Z334⟩,Z926,(R u36 Z1824 36),(R u101 Z2740 101)⟩,⟨Z486,(R Z1101 u30 30),Z2126,(R u121 Z2936 121)⟩,⟨Z659,(R u121 Z1277 121),Z2342,Z3325⟩,⟨Z798,(R u94 Z1548 94),(R u57 Z2499 57),Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3615,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z851 65),Z1581,Z2586⟩,⟨⟨(R u1 Z396 1),Z3833,(R u1 Z396 1),(R u1 Z396 1)⟩,Z971,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2791 120)⟩,⟨(R Z540 u67 67),(R u71 Z1171 71),(R u107 Z2205 107),(R u57 Z3111 57)⟩,⟨(R u7 Z720 7),(R Z1365 u28 28),Z2369,Z3397⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3670,(R u36 Z160 36),(R u36 Z160 36)⟩,Z883,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2630⟩,⟨⟨Z450,Z3881,Z450,Z450⟩,Z1019,(R u101 Z1937 101),(R u120 Z2886 120)⟩,⟨Z579,(R u120 Z1212 120),Z2262,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z758,(R Z1469 u30 30),(R u107 Z2415 107),Z3449⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3749,(R Z270 u5 5),(R Z270 u5 5)⟩,Z908,Z1731,(R (R Z2697 u100 100) u124 124)⟩,⟨⟨Z472,(R (R Z4137 u60 60) u124 124),Z472,Z472⟩,(R Z1070 u69 69),(R u57 Z2074 57),(R u57 Z2919 57)⟩,⟨Z628,(R u57 Z1244 57),(R u101 Z2320 101),(R u63 Z3237 63)⟩,⟨Z779,(R u94 Z1536 94),Z2476,Z3509⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3782,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z940 u3 3),(R u36 Z1831 36),Z2753⟩,⟨Z491,Z1129,(R Z2140 u58 58),(R u121 Z2940 121)⟩,⟨(R Z673 u30 30),(R (R Z1309 u28 28) u30 30),Z2346,Z3332⟩,⟨Z803,Z1554,(R u121 Z2519 121),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3574,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z811,(R u63 Z1560 63),Z2541⟩,⟨⟨(R u71 Z365 71),Z3789,(R u71 Z365 71),(R u71 Z365 71)⟩,Z948,(R u36 Z1839 36),Z2771⟩,⟨(R (R Z515 u3 3) u43 43),(R u7 Z1141 7),Z2145,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u94 Z690 94),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2353,Z3338⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,Z868,(R Z1601 u127 127),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z422 65),Z3861,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z992 u28 28),(R u37 Z1909 37),Z2796⟩,⟨Z553,Z1182,(R u107 Z2220 107),(R u57 Z3123 57)⟩,⟨(R u71 Z733 71),Z1381,Z2374,Z3427⟩⟩,⟨⟨⟨Z184,Z3703,Z184,Z184⟩,Z894,Z1642,Z2644⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,Z1025,(R u36 Z2022 36),(R u120 Z2898 120)⟩,⟨Z594,Z1220,(R u37 Z2285 37),(R u94 Z3193 94)⟩,⟨Z768,(R u94 Z1477 94),(R Z2456 u64 64),Z3460⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3757,(R u7 Z304 7),(R u7 Z304 7)⟩,Z915,(R (R Z1760 u97 97) u100 100),(R u37 Z2712 37)⟩,⟨Z479,Z1080,(R u121 (R u107 Z2102 107) 121),(R u57 Z2924 57)⟩,⟨Z637,(R u57 Z1253 57),Z2332,(R (R Z3313 u124 124) u127 127)⟩,⟨Z787,(R u94 Z1541 94),Z2485,Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3579,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u1 Z827 1),Z1565,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z369 71),Z3816,(R u71 Z369 71),(R u71 Z369 71)⟩,Z956,(R u36 Z1843 36),(R Z2777 u56 56)⟩,⟨(R u107 Z523 107),(R u7 Z1149 7),Z2161,(R u57 Z3014 57)⟩,⟨Z705,(R (R Z1338 u92 92) u122 122),Z2359,Z3382⟩⟩,⟨⟨⟨Z153,Z3653,Z153,Z153⟩,Z876,Z1606,Z2613⟩,⟨⟨Z436,Z3874,Z436,Z436⟩,(R Z996 u28 28),(R u37 Z1913 37),(R u63 Z2817 63)⟩,⟨(R Z570 u28 28),Z1193,(R u36 Z2234 36),(R u121 Z3138 121)⟩,⟨(R u71 Z742 71),(R Z1388 u92 92),Z2380,Z3434⟩⟩,⟨⟨⟨Z247,Z3710,Z247,Z247⟩,Z901,(R u36 Z1723 36),Z2651⟩,⟨⟨Z459,(R (R Z4014 u60 60) u124 124),Z459,Z459⟩,(R Z1046 u5 5),(R u120 Z2051 120),(R u120 Z2904 120)⟩,⟨(R Z598 u92 92),Z1225,(R u101 Z2304 101),(R u63 Z3225 63)⟩,⟨Z772,(R u94 Z1529 94),Z2463,Z3477⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3762,(R u71 Z321 71),(R u71 Z321 71)⟩,Z921,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u101 Z2732 101)⟩,⟨Z483,Z1092,Z2119,(R u57 Z2928 57)⟩,⟨Z652,(R u121 Z1271 121),Z2339,Z3322⟩,⟨Z795,(R u94 Z1545 94),(R u57 Z2490 57),Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3596,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z845 65),(R u63 Z1571 63),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z389 1),Z3824,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z966 u67 67),(R u101 Z1891 101),Z2784⟩,⟨Z531,(R u71 Z1165 71),(R Z2168 u122 122),Z3105⟩,⟨(R u7 Z714 7),(R Z1362 u28 28),Z2366,Z3388⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3665,(R u36 Z157 36),(R u36 Z157 36)⟩,Z880,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2620⟩,⟨⟨Z444,Z3878,Z444,Z444⟩,Z1006,(R u101 Z1933 101),(R u120 Z2836 120)⟩,⟨Z574,(R Z1205 u56 56),(R u107 Z2250 107),Z3158⟩,⟨(R u71 Z749 71),(R Z1392 u92 92),(R (R Z2404 u39 39) u43 43),Z3443⟩⟩,⟨⟨⟨Z264,Z3733,Z264,Z264⟩,Z905,(R u36 Z1727 36),Z2677⟩,⟨⟨Z467,Z4048,Z467,Z467⟩,Z1060,(R (R Z2059 u100 100) u103 103),(R u120 Z2909 120)⟩,⟨Z605,Z1235,(R u101 Z2313 101),(R (R u63 Z3234 63) u64 64)⟩,⟨Z776,(R u94 Z1533 94),Z2473,Z3505⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3776,(R u7 Z336 7),(R u7 Z336 7)⟩,Z928,(R u36 Z1825 36),(R u101 Z2742 101)⟩,⟨Z487,(R Z1102 u30 30),Z2130,(R u121 Z2937 121)⟩,⟨Z661,(R u121 Z1279 121),Z2343,Z3327⟩,⟨Z800,(R u94 Z1550 94),(R u57 Z2503 57),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3616,(R u65 Z64 65),(R u65 Z64 65)⟩,Z859,Z1582,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z398 1),Z3835,(R u1 Z398 1),(R u1 Z398 1)⟩,Z974,Z1905,(R u120 Z2792 120)⟩,⟨Z546,(R u71 Z1172 71),(R u107 Z2214 107),(R u57 Z3112 57)⟩,⟨(R u7 Z722 7),(R Z1366 u28 28),Z2370,Z3412⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3674,(R u36 Z161 36),(R u36 Z161 36)⟩,Z884,(R u94 Z1634 94),Z2636⟩,⟨⟨Z451,Z3882,Z451,Z451⟩,(R Z1020 u92 92),(R u101 Z1938 101),(R u120 Z2887 120)⟩,⟨Z581,Z1213,(R (R Z2275 u100 100) u124 124),(R (R Z3183 u30 30) u58 58)⟩,⟨Z759,(R Z1470 u30 30),(R u107 Z2421 107),Z3451⟩⟩,⟨⟨⟨Z285,Z3752,Z285,Z285⟩,Z909,Z1732,Z2700⟩,⟨⟨Z473,(R (R Z4150 u60 60) u124 124),Z473,Z473⟩,(R Z1072 u69 69),(R (R Z2086 u33 33) u43 43),(R u57 Z2920 57)⟩,⟨Z629,(R u57 Z1245 57),(R u101 Z2322 101),(R u120 Z3304 120)⟩,⟨Z780,(R u94 Z1537 94),Z2477,Z3510⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3783,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z943 u3 3),(R u36 Z1833 36),Z2758⟩,⟨Z492,(R u7 Z1132 7),(R Z2141 u58 58),(R u121 Z2941 121)⟩,⟨(R Z675 u30 30),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2347,Z3333⟩,⟨Z804,Z1555,(R u121 Z2523 121),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z814 1),(R u63 Z1562 63),Z2548⟩,⟨⟨(R u71 Z366 71),Z3801,(R u71 Z366 71),(R u71 Z366 71)⟩,Z950,(R u36 Z1840 36),Z2772⟩,⟨(R (R Z519 u3 3) u43 43),(R u7 Z1145 7),Z2150,Z2999⟩,⟨(R u94 Z694 94),(R u94 Z1319 94),Z2354,Z3339⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R u65 Z71 65),(R u65 Z71 65)⟩,Z869,(R Z1602 u127 127),Z2594⟩,⟨⟨(R u65 Z424 65),Z3866,(R u65 Z424 65),(R u65 Z424 65)⟩,Z993,(R u37 Z1910 37),Z2798⟩,⟨(R Z567 u28 28),Z1183,(R u107 Z2221 107),(R u57 Z3124 57)⟩,⟨(R u71 Z736 71),Z1384,Z2375,Z3430⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3706,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z895,(R u94 Z1646 94),Z2646⟩,⟨⟨Z456,(R (R Z3957 u60 60) u124 124),Z456,Z456⟩,Z1028,Z2026,(R u120 Z2900 120)⟩,⟨(R Z595 u92 92),(R u120 Z1221 120),(R u37 Z2291 37),(R u94 Z3194 94)⟩,⟨Z769,Z1499,(R Z2458 u64 64),Z3467⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3758,(R u7 Z314 7),(R u7 Z314 7)⟩,Z916,(R (R Z1761 u97 97) u100 100),(R u37 Z2716 37)⟩,⟨Z480,Z1083,(R u121 (R u107 Z2106 107) 121),(R u57 Z2925 57)⟩,⟨Z638,(R u121 Z1265 121),Z2333,Z3317⟩,⟨Z790,(R u94 Z1542 94),Z2486,Z3524⟩⟩⟩,⟨⟨⟨⟨Z35,Z3589,Z35,Z35⟩,Z833,(R u63 Z1566 63),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z370 71),Z3820,(R u71 Z370 71),(R u71 Z370 71)⟩,Z958,(R u36 Z1844 36),(R u120 Z2780 120)⟩,⟨Z525,Z1151,(R Z2164 u122 122),(R u121 (R u107 Z3039 107) 121)⟩,⟨(R u7 Z707 7),Z1341,Z2361,Z3384⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3654,(R u36 Z154 36),(R u36 Z154 36)⟩,Z877,Z1614,Z2615⟩,⟨⟨Z440,Z3875,Z440,Z440⟩,Z999,(R u37 Z1915 37),(R u63 Z2824 63)⟩,⟨(R Z571 u28 28),Z1194,Z2236,(R u121 Z3149 121)⟩,⟨(R u71 Z745 71),(R Z1389 u92 92),Z2382,Z3437⟩⟩,⟨⟨⟨Z259,Z3712,Z259,Z259⟩,Z902,(R u36 Z1724 36),(R u36 Z2657 36)⟩,⟨⟨Z460,Z4017,Z460,Z460⟩,Z1050,Z2052,(R u120 Z2906 120)⟩,⟨Z599,(R u120 Z1226 120),(R u101 Z2307 101),(R u63 Z3230 63)⟩,⟨Z773,(R u94 Z1530 94),Z2465,Z3488⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3763,(R u71 Z330 71),(R u71 Z330 71)⟩,Z922,(R u36 Z1821 36),(R u101 Z2734 101)⟩,⟨Z484,(R Z1097 u30 30),Z2122,(R (R u57 Z2929 57) u58 58)⟩,⟨Z656,(R u121 Z1274 121),Z2340,Z3323⟩,⟨Z796,(R u94 Z1546 94),(R u57 Z2493 57),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z847 65),(R u63 Z1572 63),Z2580⟩,⟨⟨(R u1 Z392 1),Z3825,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z969 u67 67),(R u101 Z1892 101),Z2786⟩,⟨(R u107 Z535 107),(R u71 Z1167 71),(R Z2169 u122 122),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u7 Z716 7),(R Z1363 u28 28),Z2367,Z3390⟩⟩,⟨⟨⟨Z158,Z3666,Z158,Z158⟩,Z881,(R (R Z1630 u30 30) u64 64),Z2626⟩,⟨⟨Z446,Z3879,Z446,Z446⟩,(R Z1017 u92 92),(R u101 Z1934 101),(R u120 Z2839 120)⟩,⟨Z576,(R Z1206 u56 56),(R u107 Z2253 107),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u71 Z751 71),Z1393,(R u107 Z2409 107),Z3445⟩⟩,⟨⟨⟨Z265,Z3742,Z265,Z265⟩,Z906,(R u36 Z1728 36),(R u120 Z2680 120)⟩,⟨⟨Z469,(R (R Z4062 u60 60) u124 124),Z469,Z469⟩,Z1064,Z2064,(R u120 Z2910 120)⟩,⟨Z609,(R u57 Z1239 57),(R u101 Z2316 101),(R (R u63 Z3235 63) u64 64)⟩,⟨Z777,(R u94 Z1534 94),Z2474,Z3506⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3778,(R u7 Z337 7),(R u7 Z337 7)⟩,Z932,(R u36 Z1827 36),(R u101 Z2746 101)⟩,⟨Z488,(R u94 Z1107 94),Z2135,(R u121 Z2938 121)⟩,⟨Z665,(R u121 Z1280 121),Z2344,Z3328⟩,⟨Z801,(R u94 Z1551 94),(R Z2511 u33 33),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,Z864,Z1584,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z402 1),Z3837,(R u1 Z402 1),(R u1 Z402 1)⟩,Z977,(R u37 Z1906 37),(R u120 Z2793 120)⟩,⟨Z547,(R u71 Z1174 71),(R u107 Z2217 107),(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u7 Z723 7),Z1367,Z2371,Z3413⟩⟩,⟨⟨⟨Z178,Z3675,Z178,Z178⟩,Z887,(R u94 Z1635 94),Z2639⟩,⟨⟨Z452,Z3883,Z452,Z452⟩,(R Z1021 u92 92),(R u101 Z1939 101),(R u120 Z2888 120)⟩,⟨Z587,(R u120 Z1215 120),Z2276,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z761,(R Z1472 u30 30),(R (R Z2432 u103 103) u127 127),Z3452⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3753,(R Z295 u69 69),(R Z295 u69 69)⟩,Z910,Z1755,(R u37 Z2703 37)⟩,⟨⟨Z476,(R (R Z4155 u60 60) u124 124),Z476,Z476⟩,(R Z1073 u69 69),(R u121 (R u107 Z2093 107) 121),(R u57 Z2921 57)⟩,⟨Z631,(R u57 Z1248 57),Z2325,(R u120 Z3305 120)⟩,⟨Z782,(R u94 Z1538 94),Z2482,Z3512⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3784,(R u7 Z344 7),(R u7 Z344 7)⟩,Z944,(R u36 Z1834 36),Z2760⟩,⟨Z493,(R u7 Z1135 7),(R Z2142 u58 58),(R u121 Z2942 121)⟩,⟨(R Z677 u30 30),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2348,Z3334⟩,⟨Z805,Z1556,(R u121 Z2525 121),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3577,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z817 1),(R u63 Z1563 63),Z2554⟩,⟨⟨(R u71 Z367 71),Z3806,(R u71 Z367 71),(R u71 Z367 71)⟩,Z952,(R u36 Z1841 36),Z2773⟩,⟨Z520,(R u7 Z1146 7),Z2154,(R u63 (R u57 Z3010 57) 63)⟩,⟨(R u94 Z697 94),(R u94 Z1320 94),Z2356,Z3341⟩⟩,⟨⟨⟨Z87,Z3651,Z87,Z87⟩,Z873,(R Z1603 u127 127),Z2601⟩,⟨⟨(R u65 Z427 65),Z3868,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z994 u28 28),(R u37 Z1911 37),Z2804⟩,⟨Z568,Z1184,(R u107 Z2222 107),(R u121 Z3136 121)⟩,⟨(R u71 Z739 71),Z1385,Z2377,Z3432⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3707,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,Z897,(R Z1657 u92 92),Z2647⟩,⟨⟨Z457,(R (R Z3977 u60 60) u124 124),Z457,Z457⟩,Z1032,(R u36 Z2029 36),(R u120 Z2901 120)⟩,⟨(R Z596 u92 92),(R u120 Z1223 120),(R u37 Z2294 37),(R u94 Z3200 94)⟩,⟨Z770,(R u94 Z1527 94),(R Z2460 u64 64),Z3469⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3759,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z917,Z1765,Z2722⟩,⟨Z481,Z1086,(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨Z641,(R u121 Z1268 121),Z2335,Z3319⟩,⟨Z791,(R u94 Z1543 94),Z2487,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z840 65),(R u63 Z1568 63),(R Z2565 u58 58)⟩,⟨⟨Z386,Z3821,Z386,Z386⟩,Z961,(R u37 Z1885 37),(R u120 Z2781 120)⟩,⟨(R u107 Z526 107),(R u71 Z1161 71),(R Z2166 u122 122),(R u121 Z3040 121)⟩,⟨(R u7 Z710 7),Z1352,Z2362,Z3385⟩⟩,⟨⟨⟨Z155,Z3658,Z155,Z155⟩,Z878,(R (R Z1627 u28 28) u30 30),Z2616⟩,⟨⟨Z441,Z3876,Z441,Z441⟩,Z1000,Z1931,(R (R Z2829 u39 39) u56 56)⟩,⟨(R Z572 u28 28),Z1196,(R u36 Z2238 36),(R u121 Z3150 121)⟩,⟨(R u71 Z746 71),(R Z1390 u92 92),(R u63 Z2385 63),Z3439⟩⟩,⟨⟨⟨Z261,Z3713,Z261,Z261⟩,Z903,(R u36 Z1725 36),(R u36 Z2663 36)⟩,⟨⟨Z461,(R (R Z4031 u60 60) u124 124),Z461,Z461⟩,Z1054,(R u120 Z2053 120),(R u120 Z2907 120)⟩,⟨Z600,(R u120 Z1227 120),(R u101 Z2310 101),(R (R u63 Z3232 63) u64 64)⟩,⟨Z774,(R u94 Z1531 94),Z2470,Z3500⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3767,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z924,(R u36 Z1822 36),(R u101 Z2736 101)⟩,⟨Z485,(R Z1098 u30 30),Z2124,(R u121 Z2935 121)⟩,⟨Z657,(R u121 Z1276 121),Z2341,Z3324⟩,⟨Z797,(R u94 Z1547 94),(R u57 Z2497 57),Z3534⟩⟩⟩,⟨⟨⟨⟨Z61,Z3614,Z61,Z61⟩,(R u65 Z849 65),Z1580,Z2583⟩,⟨⟨(R u1 Z395 1),Z3830,(R u1 Z395 1),(R u1 Z395 1)⟩,Z970,(R u101 Z1901 101),(R u120 Z2790 120)⟩,⟨(R u107 Z538 107),(R u71 Z1169 71),(R u107 Z2201 107),(R u57 Z3110 57)⟩,⟨(R u7 Z719 7),(R Z1364 u28 28),Z2368,Z3393⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3668,(R u36 Z159 36),(R u36 Z159 36)⟩,Z882,(R (R Z1631 u28 28) u64 64),Z2627⟩,⟨⟨Z447,Z3880,Z447,Z447⟩,(R Z1018 u92 92),(R u101 Z1936 101),(R (R Z2858 u103 103) u127 127)⟩,⟨Z577,Z1209,(R u107 Z2256 107),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z754,Z1461,Z2412,Z3446⟩⟩,⟨⟨⟨Z267,Z3746,Z267,Z267⟩,Z907,Z1730,(R u120 Z2686 120)⟩,⟨⟨Z470,(R (R Z4076 u60 60) u124 124),Z470,Z470⟩,Z1067,(R u57 Z2070 57),(R u120 Z2911 120)⟩,⟨(R Z621 u5 5),(R u57 Z1242 57),(R u101 Z2317 101),(R (R u63 Z3236 63) u64 64)⟩,⟨Z778,(R u94 Z1535 94),Z2475,Z3508⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3780,(R u7 Z339 7),(R u7 Z339 7)⟩,Z935,(R u36 Z1830 36),Z2748⟩,⟨Z489,Z1125,(R Z2138 u58 58),(R u121 Z2939 121)⟩,⟨Z670,Z1288,Z2345,Z3330⟩,⟨Z802,Z1553,(R u121 Z2516 121),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,Z865,Z1585,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z415 65),Z3841,(R u65 Z415 65),(R u65 Z415 65)⟩,Z980,(R u37 Z1907 37),(R u120 Z2794 120)⟩,⟨Z548,(R u71 Z1175 71),(R u107 Z2218 107),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u7 Z725 7),Z1378,Z2372,Z3424⟩⟩,⟨⟨⟨Z179,Z3689,Z179,Z179⟩,Z891,(R u94 Z1636 94),Z2641⟩,⟨⟨Z453,Z3884,Z453,Z453⟩,(R Z1022 u92 92),(R u101 Z1941 101),(R u120 Z2889 120)⟩,⟨Z590,(R u120 Z1217 120),(R u37 Z2278 37),Z3187⟩,⟨Z764,Z1473,Z2435,Z3456⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3754,(R Z296 u69 69),(R Z296 u69 69)⟩,Z911,Z1757,(R u37 Z2706 37)⟩,⟨⟨Z477,(R (R Z4159 u60 60) u124 124),Z477,Z477⟩,Z1076,(R u121 Z2096 121),(R u57 Z2922 57)⟩,⟨Z632,(R u57 Z1250 57),Z2329,Z3306⟩,⟨Z783,(R u94 Z1539 94),Z2483,Z3514⟩⟩,⟨⟨⟨Z360,Z3786,Z360,Z360⟩,Z945,(R u36 Z1837 36),Z2762⟩,⟨Z496,(R u7 Z1137 7),(R Z2143 u58 58),(R u121 Z2943 121)⟩,⟨(R Z678 u30 30),(R (R Z1312 u28 28) u58 58),Z2349,Z3335⟩,⟨Z806,(R u63 Z1557 63),(R u121 Z2529 121),Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
