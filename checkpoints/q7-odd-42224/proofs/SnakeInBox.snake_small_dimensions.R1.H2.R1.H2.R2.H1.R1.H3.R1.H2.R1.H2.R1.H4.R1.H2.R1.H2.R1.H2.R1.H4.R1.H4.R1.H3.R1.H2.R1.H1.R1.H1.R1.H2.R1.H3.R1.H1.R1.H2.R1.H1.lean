import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2470910 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9445881521099197104318) (lf 155653) (lf 155653)) (lf 3422871587) (lf 141300197744825) (lf 130307497681093)) (node (node (lf 2214731789) (lf 3244351) (lf 2214731789) (lf 2214731789)) (lf 22542605918217) (lf 1712209) (lf 7449960491)) (node (node (lf 118209782161559) (lf 105563585773596) (lf 118209782161559) (lf 118209782161559)) (lf 16040452267) (lf 729175) (lf 140203907735727)) (node (node (lf 8117414157133615890572) (lf 126459138850916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 531458844581478422) (lf 12913153249393756520478) (lf 2072821))) (node (node (node (lf 4630814725) (lf 1157563658807279808) (lf 4630814725) (lf 4630814725)) (lf 55528357404707) (lf 15369609413) (lf 4353927054535982366758)) (node (node (lf 14026940553) (lf 3342667) (lf 14026940553) (lf 14026940553)) (lf 128105521225897) (lf 131955422757008) (lf 68727060930661)) (node (node (lf 396334361072549896) (lf 131952670539816) (lf 396334361072549896) (lf 396334361072549896)) (lf 62125695672337) (lf 6376087635) (lf 508966138500743216)) (node (lf 10671579287) (lf 106115288719529) (lf 1843297) (lf 16577781975))) (node (node (node (lf 1677860873) (lf 3178765) (lf 1677860873) (lf 1677860873)) (lf 95119098552453) (lf 396360752371892232) (lf 7047274597)) (node (node (lf 12013756563) (lf 3277151) (lf 12013756563) (lf 12013756563)) (lf 128654538793122) (lf 14161584277) (lf 130307900350637)) (node (node (lf 7969714099905612644488) (lf 123157516910646) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132503030833321) (lf 68725987057741) (lf 9445818464107210014896)) (node (lf 53328528777233) (lf 35738356211759) (lf 123709622460577) (lf 68727732019293))) (node (node (node (lf 95118293082253) (lf 3244315) (lf 95118293082253) (lf 95118293082253)) (lf 10847144907794660253730) (lf 5436448781) (lf 7584161833)) (node (node (lf 702645114753925252) (lf 92369177608216) (lf 702645114753925252) (lf 702645114753925252)) (lf 8707709976289488486540) (lf 4353827965996922093590) (lf 1957999)) (node (node (lf 144131132739452940) (lf 125357211287616) (lf 144131132739452940) (lf 144131132739452940)) (lf 12282388627) (lf 123709890863261) (lf 2056437)) (node (lf 106113677893785) (lf 140200551833759) (lf 15369789603) (lf 69827243663423)))) (node (node (node (node (lf 1204357) (lf 141304359002337) (lf 1204357) (lf 1204357)) (lf 11476967587) (lf 141300197695649) (lf 9003074085041039229124)) (node (node (lf 3288473609) (lf 3178821) (lf 3288473609) (lf 3288473609)) (lf 468396903785332744) (lf 53331750395921) (lf 15906726059)) (node (node (lf 819742003801809042) (lf 126454307012636) (lf 819742003801809042) (lf 819742003801809042)) (lf 1450033) (lf 6510288921) (lf 1144046262788374702)) (node (node (lf 6375612447) (lf 131956831289446) (lf 6375612447) (lf 6375612447)) (lf 105015642841255) (lf 140202833862875) (lf 974951))) (node (node (node (lf 13221568645) (lf 3227907) (lf 13221568645) (lf 13221568645)) (lf 55528357437477) (lf 6912925767) (lf 128108608413863)) (node (node (lf 7674638256168252833928) (lf 3342673) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8560118005452542083208) (lf 1522266157846519826) (lf 68727060930605)) (node (node (lf 101715094462613) (lf 1409068) (lf 101715094462613) (lf 101715094462613)) (lf 62126769446929) (lf 14832853203) (lf 132507192074449)) (node (lf 14966579351) (lf 105565532897448) (lf 53332555735073) (lf 8523849851))) (node (node (node (lf 84122371432581) (lf 3211535) (lf 84122371432581) (lf 84122371432581)) (lf 774711505958748292) (lf 468422745127419912) (lf 62129454243881)) (node (node (lf 1946329107) (lf 3178861) (lf 1946329107) (lf 1946329107)) (lf 216197523944275980) (lf 14832672917) (lf 132507057823917)) (node (node (lf 7969822190145161560200) (lf 138550679928886) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106114751733905) (lf 12839366271999406604316) (lf 9445818463007429755056)) (node (lf 53330676293657) (lf 69823350956063) (lf 9445746397716005126304) (lf 68727664902236))) (node (node (node (lf 112711552966797) (lf 3326245) (lf 112711552966797) (lf 112711552966797)) (lf 127004935774371) (lf 7315496973) (lf 132506789404841)) (node (node (lf 30238650343447) (lf 105563317338136) (lf 30238650343447) (lf 30238650343447)) (lf 4228259887) (lf 119311441649815) (lf 62129856897071)) (node (node (lf 103914654638235) (lf 139650862661696) (lf 103914654638235) (lf 103914654638235)) (lf 409636) (lf 16980353181) (lf 2056439)) (node (lf 123708011454621) (lf 1581121) (lf 1876069) (lf 572024230804963390)))) (node (node (node (node (lf 1089541) (lf 141304358772929) (lf 1089541) (lf 1089541)) (lf 15235080355) (lf 9445602264933595545760) (lf 9003074083391570215076)) (node (node (lf 5436219409) (lf 3211591) (lf 5436219409) (lf 5436219409)) (lf 92919941079177) (lf 62128917192721) (lf 9224444023324234498218)) (node (node (lf 1253401) (lf 94569274638376) (lf 1253401) (lf 1253401)) (lf 35737416622121) (lf 123709622509721) (lf 62129856946257)) (node (node (lf 4228112407) (lf 139654083887216) (lf 4228112407) (lf 4228112407)) (lf 135802505322663) (lf 140202833862815) (lf 8523800663))) (node (node (node (lf 11074183301) (lf 3293443) (lf 11074183301) (lf 11074183301)) (lf 3020201989) (lf 15436792007) (lf 9076870068535266394278)) (node (node (lf 5570207763) (lf 3293523) (lf 5570207763) (lf 5570207763)) (lf 1342130966160039970) (lf 14698602707) (lf 59930162339885)) (node (node (lf 119307817394327) (lf 125355869110316) (lf 119307817394327) (lf 119307817394327)) (lf 97318524526761) (lf 14967070875) (lf 141303419347177)) (node (lf 35736342749213) (lf 106115557073053) (lf 436899747296051232) (lf 8523833435))) (node (node (node (lf 83572548509828) (lf 3326223) (lf 83572548509828) (lf 83572548509828)) (lf 30239321546787) (lf 181426532859980) (lf 7584161893)) (node (node (lf 10182728842672787832836) (lf 3211631) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 486415151055273996) (lf 1098997070428668052) (lf 139104127590605)) (node (node (lf 120407060603027) (lf 1835104) (lf 120407060603027) (lf 120407060603027)) (lf 8855234388183685070992) (lf 123709890977949) (lf 1007715)) (node (lf 87046201075363972919820304) (lf 11732696719620923834398) (lf 6913040483) (lf 141304224522429))) (node (node (node (lf 253969) (lf 3326247) (lf 253969) (lf 253969)) (lf 100617059360931) (lf 15906513101) (lf 131957033582760)) (node (node (lf 47832447049751) (lf 126454038577176) (lf 47832447049751) (lf 47832447049751)) (lf 7449468967) (lf 9076798002144061571222) (lf 13503521126143666995246)) (node (node (lf 103914654638221) (lf 131955757547606) (lf 103914654638221) (lf 103914654638221)) (lf 1499191) (lf 53332690034775) (lf 2056419)) (node (lf 123708011454609) (lf 35738289045536) (lf 59930162520101) (lf 141304358887647)))) (node (node (node (node (lf 1409392645) (lf 141303419248833) (lf 1409392645) (lf 1409392645)) (lf 24741763391523) (lf 1613893) (lf 61029808136231)) (node (node (lf 11879456909) (lf 3195211) (lf 11879456909) (lf 11879456909)) (lf 128104447402121) (lf 132505178579089) (lf 62129722712109)) (node (node (lf 18143619768329) (lf 117659019165736) (lf 18143619768329) (lf 18143619768329)) (lf 26941055115281) (lf 6376104027) (lf 508967238281003088)) (node (lf 10805829787) (lf 9076653869361651925142) (lf 1008928926708973726) (lf 7986667575))) (node (node (node (lf 22541666164741) (lf 3211529) (lf 22541666164741) (lf 22541666164741)) (lf 88255274378863047984037892) (lf 7047012361) (lf 9076870067985174806694)) (node (node (lf 10134659219) (lf 3277149) (lf 10134659219) (lf 10134659219)) (lf 129204361715875) (lf 14564352197) (lf 132507057873125)) (node (node (lf 119307280490633) (lf 139649520484396) (lf 119307280490633) (lf 119307280490633)) (lf 132503030849705) (lf 1810525) (lf 141303419314353)) (node (lf 53330676293663) (lf 105565801250972) (lf 123709890961617) (lf 17114816747))) (node (node (node (lf 42334217805837) (lf 3211543) (lf 42334217805837) (lf 42334217805837)) (lf 56628540153895) (lf 15705260236) (lf 7047258153)) (node (node (lf 86321931657349) (lf 3342703) (lf 86321931657349) (lf 86321931657349)) (lf 103915460010125) (lf 47834326425623) (lf 9298240007368016167116)) (node (node (lf 119857237680274) (lf 2064508) (lf 119857237680274) (lf 119857237680274)) (lf 417811) (lf 15101305037) (lf 811059)) (node (lf 106113677910169) (lf 140200686117047) (lf 6913024035) (lf 9445872513899808129212))) (node (node (node (lf 1433745) (lf 3244337) (lf 1433745) (lf 1433745)) (lf 1035923583082487970) (lf 15906611405) (lf 7315742819)) (node (node (lf 100615582834835) (lf 92369446043676) (lf 100615582834835) (lf 100615582834835)) (lf 12819243183) (lf 1777753) (lf 140203907735787)) (node (node (lf 8117288054694580748428) (lf 126458870415456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 279253416822489110) (lf 53332690001951) (lf 1859763)) (node (lf 1335331) (lf 106115691421873) (lf 486445941139456036) (lf 140203773386943))))) (node (node (node (node (node (lf 286725) (lf 9445881518900173848766) (lf 286725) (lf 286725)) (lf 3422904355) (lf 141300197744817) (lf 134706081112293)) (node (node (lf 3288473613) (lf 3277119) (lf 3288473613) (lf 3288473613)) (lf 26940786647049) (lf 6510223437) (lf 4501501009324950700074)) (node (node (lf 100615985488019) (lf 117658213859356) (lf 100615985488019) (lf 100615985488019)) (lf 12819226791) (lf 5973401625) (lf 140203773485287)) (node (node (lf 1302559) (lf 131956697071716) (lf 1302559) (lf 1302559)) (lf 105015777091763) (lf 12913288357932669026334) (lf 2007269))) (node (node (node (lf 9463472261) (lf 3162371) (lf 9463472261) (lf 9463472261)) (lf 6778298403) (lf 15369543813) (lf 4353927053985891008550)) (node (node (lf 11879587985) (lf 3178833) (lf 11879587985) (lf 11879587985)) (lf 6789194545579406164104) (lf 1728595) (lf 62129722662989)) (node (node (lf 396334361072533512) (lf 138549740404776) (lf 396334361072533512) (lf 396334361072533512)) (lf 35737416572945) (lf 8255168603) (lf 132507192107241)) (node (lf 12819095707) (lf 106115288719513) (lf 53332690051153) (lf 16577781943))) (node (node (node (lf 2751602697) (lf 3195149) (lf 2751602697) (lf 2751602697)) (lf 125905692598437) (lf 468418346409820168) (lf 57731273498665)) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1417261) (lf 14832836805) (lf 139104127639725)) (node (node (lf 7969822190145161576596) (lf 125356540198966) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106114751766673) (lf 53332555702301) (lf 8892402629997261095088)) (node (lf 53330676293661) (lf 35738356211743) (lf 9445746397716005191888) (lf 68727664902236))) (node (node (node (lf 112710479126669) (lf 3178785) (lf 112710479126669) (lf 112710479126669)) (lf 10847144912193109418018) (lf 6241755205) (lf 860201)) (node (node (lf 1237015) (lf 94568200896536) (lf 1237015) (lf 1237015)) (lf 8707709976289488437388) (lf 4353854988144777674774) (lf 62129856929895)) (node (node (lf 414348759850500116) (lf 126456722931776) (lf 414348759850500116) (lf 414348759850500116)) (lf 100067571941522) (lf 139103322218653) (lf 2007267)) (node (lf 123705863938201) (lf 864796144030826654) (lf 15772475619) (lf 69826438225983)))) (node (node (node (node (lf 1335429) (lf 141304359002305) (lf 1335429) (lf 1335429)) (lf 12013838499) (lf 141300197630113) (lf 9003074085041039229092)) (node (node (lf 5435957257) (lf 3195205) (lf 5435957257) (lf 5435957257)) (lf 468400752277372936) (lf 7584096337) (lf 16846282987)) (node (node (lf 963857191877664914) (lf 131951865233436) (lf 963857191877664914) (lf 963857191877664914)) (lf 26941189365801) (lf 729113) (lf 1144046262788341934)) (node (node (lf 2080595991) (lf 138553901154406) (lf 2080595991) (lf 2080595991)) (lf 105015642841239) (lf 123710025195679) (lf 974935))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (lf 2751766533) (lf 179227241136199) (lf 127008828350631)) (node (node (lf 1204243) (lf 3195219) (lf 1204243) (lf 1204243)) (lf 8560118009301034123400) (lf 1761491) (lf 62129722466349)) (node (node (lf 119307280507029) (lf 105564659515436) (lf 119307280507029) (lf 119307280507029)) (lf 91880723694654925561987088) (lf 16846135515) (lf 132507192074417)) (node (lf 14966841503) (lf 105565532897432) (lf 436900847076180048) (lf 8389615723))) (node (node (node (lf 92918464454789) (lf 3244303) (lf 92918464454789) (lf 92918464454789)) (lf 1026913085091496068) (lf 745549) (lf 860263)) (node (node (lf 1946361877) (lf 3195245) (lf 1946361877) (lf 1946361877)) (lf 486415151055323172) (lf 1098999269854691524) (lf 139104396091597)) (node (node (lf 1270064574955216914) (lf 139650191573046) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 132504104607913) (lf 12839492372788972978204) (lf 1007735)) (node (lf 53330676293649) (lf 69823216672815) (lf 9445746397715736690848) (lf 8389492828))) (node (node (node (lf 918820095555379332) (lf 3211559) (lf 918820095555379332) (lf 918820095555379332)) (lf 100617059377319) (lf 3984911095072614285324) (lf 132506789388457)) (node (node (lf 47830836387863) (lf 117657945423896) (lf 47830836387863) (lf 47830836387863)) (lf 7449485359) (lf 122609976533143) (lf 69826572574767)) (node (node (lf 103914386186389) (lf 123159664394326) (lf 103914386186389) (lf 103914386186389)) (lf 409620) (lf 139103053652125) (lf 2023651)) (node (lf 106113677861009) (lf 35738356162593) (lf 59930430972003) (lf 572024230268092478)))) (node (node (node (node (lf 1409359877) (lf 141304224686305) (lf 1409359877) (lf 1409359877)) (lf 12013887651) (lf 9445602264933595480224) (lf 9003074085041038983332)) (node (node (lf 2951695242168969035784) (lf 3227975) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 97318121824393) (lf 12396716473473078755344) (lf 1941613)) (node (node (lf 18143619768341) (lf 100066832859176) (lf 18143619768341) (lf 18143619768341)) (lf 62125695688745) (lf 15101272217) (lf 62129856946225)) (node (node (lf 6375596055) (lf 139654889193596) (lf 6375596055) (lf 6375596055)) (lf 135801968320663) (lf 140202699612375) (lf 8523800631))) (node (node (node (lf 13221666949) (lf 3326211) (lf 13221666949) (lf 13221666949)) (lf 6778363941) (lf 5436399685) (lf 8781695141208057757862)) (node (node (lf 3422740499) (lf 3178845) (lf 3422740499) (lf 3422740499)) (lf 96218878664867) (lf 14430134419) (lf 68726792233005)) (node (node (lf 119307280507017) (lf 126455380754476) (lf 119307280507017) (lf 119307280507017)) (lf 106114751783085) (lf 14698569883) (lf 132507057856721)) (node (lf 53328528793629) (lf 139101174472877) (lf 123710025212113) (lf 17114833147))) (node (node (node (lf 92368641532036) (lf 3178773) (lf 92368641532036) (lf 92368641532036)) (lf 56627600613411) (lf 1794253) (lf 7584161893)) (node (node (lf 86321931657363) (lf 3244399) (lf 86321931657363) (lf 86321931657363)) (lf 103915728511141) (lf 1098999269451923604) (lf 139104127590573)) (node (node (lf 120407194820755) (lf 1867876) (lf 120407194820755) (lf 120407194820755)) (lf 1466419) (lf 16980353243) (lf 1007699)) (node (lf 88521357631641) (lf 11732696719070564040734) (lf 7181475939) (lf 9445872513900345131228))) (node (node (node (lf 385041) (lf 3195179) (lf 385041) (lf 385041)) (lf 127005875298467) (lf 14832738501) (lf 131957033566376)) (node (node (lf 10256632915856673923090) (lf 131951596797976) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 7449600047) (lf 9076770979996205891734) (lf 13503584177088541573166)) (node (node (lf 121506840682637) (lf 138552827412566) (lf 121506840682637) (lf 121506840682637)) (lf 34638307680279) (lf 69825498701915) (lf 2056403)) (node (lf 7084274890716363292816) (lf 35738289045536) (lf 55531981545509) (lf 141304358756543)))) (node (node (node (node (lf 2483134469) (lf 1157564759124345056) (lf 2483134469) (lf 2483134469)) (lf 2751766563) (lf 6778626117) (lf 4353927054535982596166)) (node (node (lf 14026940557) (lf 3244363) (lf 14026940557) (lf 14026940557)) (lf 128104984289445) (lf 132506252353681) (lf 68726792478821)) (node (node (lf 18143619751945) (lf 123156577386536) (lf 18143619751945) (lf 18143619751945)) (lf 62125695672361) (lf 6241869907) (lf 508967238281003056)) (node (lf 10805829783) (lf 9076626847213796245654) (lf 1144037465621479582) (lf 17114783975))) (node (node (node (lf 1677795333) (lf 3227913) (lf 1677795333) (lf 1677795333)) (lf 95119098552483) (lf 5973352517) (lf 1908841)) (node (node (lf 10403094675) (lf 3342685) (lf 10403094675) (lf 10403094675)) (lf 95669055742114) (lf 14564352149) (lf 139104396091627)) (node (node (lf 119309428007061) (lf 1490998) (lf 119309428007061) (lf 119309428007061)) (lf 132504104607919) (lf 68725987057755) (lf 132506789224625)) (node (lf 35736342732825) (lf 138551351550108) (lf 123709890961569) (lf 17114816731))) (node (node (node (lf 9887797112474236461060) (lf 3227927) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56628540137507) (lf 1679437) (lf 7047258153)) (node (node (lf 10537345173) (lf 3252619) (lf 10537345173) (lf 10537345173)) (lf 6936768500368374268044) (lf 52232641372183) (lf 8855504637150434525356)) (node (node (lf 119857371898002) (lf 2080894) (lf 119857371898002) (lf 119857371898002)) (lf 3691405347) (lf 16980386013) (lf 679987)) (node (lf 123705863954585) (lf 140200686117039) (lf 13060772241828668530722) (lf 9335178535360133824700))) (node (node (node (lf 1433759) (lf 3309873) (lf 1433759) (lf 1433759)) (lf 1035927981531652258) (lf 14832738445) (lf 7315742763)) (node (node (lf 118207768879251) (lf 94568469331996) (lf 118207768879251) (lf 118207768879251)) (lf 16040468655) (lf 6510288983) (lf 132507192090799)) (node (node (lf 8117414157133615939732) (lf 131956428636256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 531458844581576742) (lf 69825498701855) (lf 1728691)) (node (lf 2617548835) (lf 106115691421857) (lf 468429893160960036) (lf 9445881521099734106334))))) (node (node (node (node (node (lf 286739) (lf 9408965512754617893054) (lf 286739) (lf 286739)) (lf 3615787041520735256611) (lf 141300197744801) (lf 130307766132933)) (node (node (lf 5435957261) (lf 3326271) (lf 5435957261) (lf 5435957261)) (lf 216195324652584968) (lf 7583965261) (lf 16040960235)) (node (node (lf 118209782145171) (lf 123155772080156) (lf 118209782145171) (lf 118209782145171)) (lf 16040452263) (lf 794713) (lf 140203773452463)) (node (node (lf 2214846487) (lf 138553766936676) (lf 2214846487) (lf 2214846487)) (lf 101717107957911) (lf 12913288357382577635358) (lf 2023543))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (lf 3020234789) (lf 125358017388676) (lf 131407277777095)) (node (node (lf 14027071633) (lf 3211601) (lf 14027071633) (lf 14027071633)) (lf 8560118009301034123428) (lf 6107619411) (lf 62129722662957)) (node (node (lf 88520954929301) (lf 139649252048936) (lf 88520954929301) (lf 88520954929301)) (lf 62126769446953) (lf 6376087579) (lf 132507192107217)) (node (lf 14966579355) (lf 101717107875993) (lf 53332690051105) (lf 16577650871))) (node (node (node (lf 2751668233) (lf 3244301) (lf 2751668233) (lf 2751668233)) (lf 125905424130181) (lf 468422744456331272) (lf 7584161895)) (node (node (lf 1220629) (lf 3342687) (lf 1220629) (lf 1220629)) (lf 26941055082509) (lf 14832836757) (lf 139104396091621)) (node (node (lf 7969822186296669536392) (lf 126456051843126) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 132504104607917) (lf 68725987057693) (lf 9445818464107209818288)) (node (lf 35736342700049) (lf 69823350956087) (lf 8302034753247350751392) (lf 8389607532))) (node (node (node (lf 95118293049477) (lf 3178789) (lf 95118293049477) (lf 95118293049477)) (lf 96218610196643) (lf 7315497029) (lf 132506789404901)) (node (node (lf 30238247673875) (lf 100065759117336) (lf 30238247673875) (lf 30238247673875)) (lf 1433647) (lf 122610110881991) (lf 69826572574827)) (node (node (lf 414348759850500108) (lf 131954281152576) (lf 414348759850500108) (lf 414348759850500108)) (lf 3422855189) (lf 16980353229) (lf 2007251)) (node (lf 106113677893777) (lf 1144019871287591070) (lf 15504007331) (lf 572024230805094494)))) (node (node (node (node (lf 1335443) (lf 141304358904033) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 7121298999747529801888) (lf 8707908163813707907236)) (node (node (lf 3288604689) (lf 3227973) (lf 3288604689) (lf 3288604689)) (lf 468400752277356552) (lf 6510223377) (lf 16040943787)) (node (node (lf 963870386419859607) (lf 138548935098396) (lf 963870386419859607) (lf 963870386419859607)) (lf 35737416622125) (lf 15101272279) (lf 1144045712696983726)) (node (node (lf 4228112411) (lf 139653412798566) (lf 4228112411) (lf 4228112411)) (lf 100617327796375) (lf 140202833862871) (lf 974903))) (node (node (node (lf 11074117765) (lf 3260675) (lf 11074117765) (lf 11074117765)) (lf 6778331173) (lf 1753287) (lf 131407143297191)) (node (node (lf 1543675923) (lf 3227987) (lf 1543675923) (lf 1543675923)) (lf 8560118009301034107016) (lf 1794259) (lf 68726792429645)) (node (node (lf 88520954929289) (lf 117659287601196) (lf 88520954929289) (lf 88520954929289)) (lf 91882494582086001678942224) (lf 14967070931) (lf 141303419363505)) (node (lf 8191210140627843104918) (lf 101717040758936) (lf 436900847076180000) (lf 8389615707))) (node (node (node (lf 92919001325701) (lf 3260687) (lf 92919001325701) (lf 92919001325701)) (lf 1026915284114751620) (lf 876621) (lf 7047274537)) (node (node (lf 1677893637) (lf 3244397) (lf 1677893637) (lf 1677893637)) (lf 486415151055323148) (lf 990910679371776148) (lf 139104396091565)) (node (node (lf 87421711769747) (lf 1572928) (lf 87421711769747) (lf 87421711769747)) (lf 132503030800529) (lf 15101305051) (lf 974947)) (node (lf 87045020344130017658339344) (lf 69823216672799) (lf 9445746396616225063072) (lf 141304224768237))) (node (node (node (lf 918828891648401540) (lf 3227943) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005338443943) (lf 14027432133) (lf 131957033582820)) (node (node (lf 47832447000599) (lf 123155503644696) (lf 47832447000599) (lf 47832447000599)) (lf 4228243499) (lf 9076798002144061571270) (lf 69826438324327)) (node (node (lf 88521223348365) (lf 125358687682646) (lf 88521223348365) (lf 88521223348365)) (lf 3355738132) (lf 9298167940976811278492) (lf 2023635)) (node (lf 123705863905425) (lf 4362584112) (lf 57731139264549) (lf 572022031244836926)))) (node (node (node (node (lf 2483101701) (lf 141304224686273) (lf 2483101701) (lf 2483101701)) (lf 8338730055520019054755) (lf 9445602264933327044768) (lf 1892455)) (node (node (lf 9731940489) (lf 3342663) (lf 9731940489) (lf 9731940489)) (lf 128104984289447) (lf 132506252353741) (lf 62129722712165)) (node (node (lf 13745439023113) (lf 1376296) (lf 13745439023113) (lf 13745439023113)) (lf 62126769446959) (lf 123159866687640) (lf 62129722695729)) (node (lf 6375858207) (lf 7010591510958326464662) (lf 140202699612319) (lf 7986798679))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (lf 55528357404677) (lf 4765294601) (lf 9076843046387410583718)) (node (node (lf 5570224147) (lf 3195229) (lf 5570224147) (lf 5570224147)) (lf 129204361732267) (lf 14698569875) (lf 110016382146554406048989228)) (node (node (lf 119309428007063) (lf 131952938975276) (lf 119309428007063) (lf 119309428007063)) (lf 132503030849709) (lf 16846119067) (lf 132507057660081)) (node (lf 35736342749209) (lf 139101174472861) (lf 141302345490653) (lf 16980599019))) (node (node (node (lf 1155085) (lf 3227925) (lf 1155085) (lf 1155085)) (lf 30239724216359) (lf 1925325) (lf 62129454227497)) (node (node (lf 10268876947) (lf 3285391) (lf 10268876947) (lf 10268876947)) (lf 97318390243469) (lf 1098999269854576788) (lf 130307497500845)) (node (node (lf 86871888846994) (lf 1884262) (lf 86871888846994) (lf 86871888846994)) (lf 450611) (lf 14832853149) (lf 1007667)) (node (lf 106113677910173) (lf 106115691372719) (lf 6778806307) (lf 9445872513900345131196))) (node (node (node (lf 148437157003280) (lf 3178801) (lf 148437157003280) (lf 148437157003280)) (lf 127005875364007) (lf 15906480325) (lf 1925227)) (node (node (lf 10256777031044749778962) (lf 138548666662936) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11879702699) (lf 9076798002144061472918) (lf 13503584176538450182190)) (node (node (lf 121508719730837) (lf 139652339056726) (lf 121508719730837) (lf 121508719730837)) (lf 30239992635415) (lf 53332690034719) (lf 2056371)) (node (lf 8265006124671624773776) (lf 4362469408) (lf 59930162274341) (lf 140204578824383)))) (node (node (node (node (lf 2483200005) (lf 1157564759124213952) (lf 2483200005) (lf 2483200005)) (lf 55528088969251) (lf 6778560517) (lf 4353927054535982596134)) (node (node (lf 10805715081) (lf 3260747) (lf 10805715081) (lf 10805715081)) (lf 101716168319113) (lf 131956429430988) (lf 59930565189677)) (node (node (lf 396334361072549908) (lf 125355600674856) (lf 396334361072549908) (lf 396334361072549908)) (lf 35737416605713) (lf 8255152219) (lf 508967238280806448)) (node (lf 12819112095) (lf 9076653869361651826838) (lf 1144037465621446814) (lf 17114783959))) (node (node (node (lf 2751537157) (lf 3293449) (lf 2751537157) (lf 2751537157)) (lf 125905424130211) (lf 5436383241) (lf 62129454243941)) (node (node (lf 10403111059) (lf 3211615) (lf 10403111059) (lf 10403111059)) (lf 1053937981860438178) (lf 14832787653) (lf 132507057873069)) (node (node (lf 119309428072601) (lf 105565330604086) (lf 119309428072601) (lf 119309428072601)) (lf 106114751766697) (lf 53332555816989) (lf 141303419117745)) (node (lf 53328528777241) (lf 138551150084252) (lf 141302345474257) (lf 1144052860663447770))) (node (node (node (lf 9887797121270329483268) (lf 3277079) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628540203047) (lf 6241787981) (lf 925801)) (node (node (lf 10268876933) (lf 3187075) (lf 10268876933) (lf 10268876933)) (lf 8707709976289488486564) (lf 4353854988144777773126) (lf 9298240007368015970476)) (node (node (lf 1286173) (lf 117660629778496) (lf 1286173) (lf 1286173)) (lf 3691405331) (lf 15101304989) (lf 549504032302579762)) (node (lf 123708011454623) (lf 140200686117023) (lf 15504023779) (lf 9445872510601273245884))) (node (node (node (lf 11678236816) (lf 3326257) (lf 11678236816) (lf 11678236816)) (lf 1384489) (lf 15906480269) (lf 7449960547)) (node (node (lf 100615985504407) (lf 100066027552796) (lf 100615985504407) (lf 100615985504407)) (lf 11745452199) (lf 6510288983) (lf 140203907735783)) (node (node (lf 8117414157133615939724) (lf 138553498501216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 531458844581576726) (lf 69825364451415) (lf 9224480056518695862450)) (node (lf 6644080675) (lf 141300197744829) (lf 486445941139210276) (lf 9445881521099734106302))))) (node (node (node (node (node (lf 141839281831940) (lf 141304359002353) (lf 141839281831940) (lf 141839281831940)) (lf 11208532131) (lf 141300197728433) (lf 130307497435301)) (node (node (lf 2214731785) (lf 3350935) (lf 2214731785) (lf 2214731785)) (lf 468400752277372964) (lf 62128917192781) (lf 16846266603)) (node (node (lf 118209782210711) (lf 125354795368476) (lf 118209782210711) (lf 118209782210711)) (lf 16040583343) (lf 6510288921) (lf 1080995317913796782)) (node (node (lf 4228128799) (lf 139653278580836) (lf 4228128799) (lf 4228128799)) (lf 105015777091735) (lf 123710025195735) (lf 1040503))) (node (node (node (lf 11074084997) (lf 3195139) (lf 11074084997) (lf 11074084997)) (lf 24741763391493) (lf 1630279) (lf 131407277777063)) (node (node (lf 14027202705) (lf 3244369) (lf 14027202705) (lf 14027202705)) (lf 8560081976655523119240) (lf 5839151123) (lf 68727060930637)) (node (node (lf 84122774184073) (lf 100067101294636) (lf 84122774184073) (lf 84122774184073)) (lf 62125695639569) (lf 14967087323) (lf 141303419363561)) (node (lf 12819095703) (lf 106115288604825) (lf 53332689952801) (lf 2056315))) (node (node (node (lf 9740061028098951421956) (lf 3162383) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 125905692565637) (lf 468422745127436296) (lf 7584161895)) (node (node (lf 1677893651) (lf 3309923) (lf 1677893651) (lf 1677893651)) (lf 59926672416805) (lf 14564237461) (lf 132507057823949)) (node (node (lf 7969822190145161576584) (lf 131953610063926) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 132503030833297) (lf 68725718491165) (lf 9445818464106941382832)) (node (lf 53328528744465) (lf 69823350956079) (lf 9445746397716005191840) (lf 8389607516))) (node (node (node (lf 112710479093893) (lf 3227941) (lf 112710479093893) (lf 112710479093893)) (lf 100616656707747) (lf 7315628109) (lf 128108608659625)) (node (node (lf 47830433718291) (lf 1245208) (lf 47830433718291) (lf 47830433718291)) (lf 3288719399) (lf 122610110881943) (lf 69826572574823)) (node (node (lf 414348759850450956) (lf 138551351017536) (lf 414348759850450956) (lf 414348759850450956)) (lf 3355738132) (lf 14832738461) (lf 2007219)) (node (lf 123705863938193) (lf 1144019320927797406) (lf 15772442787) (lf 572024230805094462)))) (node (node (node (node (lf 10872832132) (lf 141304358904001) (lf 10872832132) (lf 10872832132)) (lf 12013854883) (lf 9445602264933595545776) (lf 9003056068993060733092)) (node (node (lf 5436088337) (lf 3342661) (lf 5436088337) (lf 5436088337)) (lf 97318121824421) (lf 7583965201) (lf 16846250155)) (node (node (lf 963870386419851410) (lf 139648446742556) (lf 963870386419851410) (lf 963870386419851410)) (lf 62125695688749) (lf 14564384921) (lf 1974385)) (node (node (lf 6375596059) (lf 138554572243056) (lf 6375596059) (lf 6375596059)) (lf 105015642742935) (lf 123710025162911) (lf 8523800679))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (lf 55528088969221) (lf 1884359) (lf 9076870068535266394310)) (node (node (lf 3422724115) (lf 3277139) (lf 3422724115) (lf 3422724115)) (lf 1342130966160048171) (lf 1728659) (lf 68726792429613)) (node (node (lf 101715631349911) (lf 123156845821996) (lf 101715631349911) (lf 101715631349911)) (lf 91882494649641645491191824) (lf 16846151899) (lf 132507191877809)) (node (lf 1318945) (lf 105565532782744) (lf 436900846807679008) (lf 8523833451))) (node (node (node (lf 92919001391241) (lf 3293455) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 876635) (lf 7047274537)) (node (node (lf 1946329093) (lf 3309933) (lf 1946329093) (lf 1946329093)) (lf 486413501586505740) (lf 1098999269854691476) (lf 132507057627309)) (node (node (lf 120407194837147) (lf 1753174) (lf 120407194837147) (lf 120407194837147)) (lf 132504104607889) (lf 139103322218715) (lf 974899)) (node (lf 87046200935750735069642768) (lf 11732417495893667069982) (lf 1859683) (lf 141304224653501))) (node (node (node (lf 918828892453707908) (lf 3309863) (lf 918828892453707908) (lf 918828892453707908)) (lf 127005875314855) (lf 14832771277) (lf 128108541542568)) (node (node (lf 47832446984211) (lf 125354526933016) (lf 47832446984211) (lf 47832446984211)) (lf 4228243495) (lf 8191327264458147414166) (lf 69826438291503)) (node (node (lf 103914654638229) (lf 126458199326806) (lf 103914654638229) (lf 103914654638229)) (lf 294932) (lf 1826911) (lf 2023603)) (node (lf 123708011454617) (lf 4362584096) (lf 59930162520133) (lf 141304358985951)))) (node (node (node (node (lf 4630585349) (lf 141304224555201) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 9445602263833815416992) (lf 61029808365639)) (node (node (lf 10805715085) (lf 3162443) (lf 10805715085) (lf 10805715085)) (lf 101716168335497) (lf 123709085556881) (lf 68727060930667)) (node (node (lf 48929945346069) (lf 105564391079976) (lf 48929945346069) (lf 48929945346069)) (lf 35737416605737) (lf 1794139) (lf 62129722499121)) (node (lf 3468267126628559306774) (lf 9076653869361651925158) (lf 140202699579551) (lf 7986798647))) (node (node (node (lf 1122313) (lf 3178761) (lf 1122313) (lf 1122313)) (lf 6778298373) (lf 5436399625) (lf 9076870068535266164902)) (node (node (lf 5570256915) (lf 3244381) (lf 5570256915) (lf 5570256915)) (lf 129204227498147) (lf 14832836819) (lf 110016824868412175078228012)) (node (node (lf 101715094446217) (lf 138550008840236) (lf 101715094446217) (lf 101715094446217)) (lf 106114751783081) (lf 9224371956933029675162) (lf 141303419314385)) (node (lf 53328528793625) (lf 139100905906333) (lf 123710025179297) (lf 16980599003))) (node (node (node (lf 24740957888517) (lf 3326229) (lf 24740957888517) (lf 24740957888517)) (lf 56628003282983) (lf 1925339) (lf 860261)) (node (node (lf 10537312403) (lf 3309935) (lf 10537312403) (lf 10537312403)) (lf 130304007577741) (lf 1761367) (lf 139104127393965)) (node (node (lf 119857371906203) (lf 1966192) (lf 119857371906203) (lf 119857371906203)) (lf 417827) (lf 139103053766813) (lf 811091)) (node (lf 123705863954589) (lf 106115691372703) (lf 7181492323) (lf 9445872513900345000124))) (node (node (node (lf 1302673) (lf 3211569) (lf 1302673) (lf 1302673)) (lf 819750800968704162) (lf 13758931085) (lf 7449976939)) (node (node (lf 10256777044239291965458) (lf 139648178307096) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11879702695) (lf 9076798001593970114710) (lf 132507192090855)) (node (node (lf 6936696433977169445004) (lf 125359358771296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 34638307581975) (lf 69825498701911) (lf 1859795)) (node (lf 8265006124671624741008) (lf 106115691421881) (lf 486445941139456068) (lf 140204578693311)))) (node (node (node (node (lf 4630683653) (lf 1157564758318907584) (lf 4630683653) (lf 4630683653)) (lf 3020202019) (lf 1459221259950268420) (lf 4353900032388126785574)) (node (node (lf 11879456905) (lf 3293515) (lf 11879456905) (lf 11879456905)) (lf 128104447385737) (lf 123159329734800) (lf 68726792478765)) (node (node (lf 396330512580509704) (lf 126455112319016) (lf 396330512580509704) (lf 396330512580509704)) (lf 62126769446957) (lf 6241869851) (lf 508967238012370992)) (node (lf 14966595743) (lf 9076653868811560468630) (lf 1144036915530088606) (lf 17114783927))) (node (node (node (lf 22541666230281) (lf 3326217) (lf 22541666230281) (lf 22541666230281)) (lf 125905692565667) (lf 468422745127436356) (lf 7047274597)) (node (node (lf 12013723795) (lf 3244383) (lf 12013723795) (lf 12013723795)) (lf 128654538801323) (lf 14832787605) (lf 139104127639781)) (node (node (lf 6789122479188201341064) (lf 117659958689846) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 97318390276241) (lf 68725718605853) (lf 9445818464107210014928)) (node (lf 35736342732817) (lf 1564735) (lf 141302345441489) (lf 2072701))) (node (node (node (lf 86321394720901) (lf 3326231) (lf 86321394720901) (lf 86321394720901)) (lf 10846928735012546469922) (lf 7315529805) (lf 7584161833)) (node (node (lf 10537312389) (lf 3219847) (lf 10537312389) (lf 10537312389)) (lf 8707655931444491223180) (lf 4353854988144777773078) (lf 9298226494919463764140)) (node (node (lf 51129505521685) (lf 123158187999296) (lf 51129505521685) (lf 51129505521685)) (lf 12282388643) (lf 139103322218701) (lf 2023669)) (node (lf 88521223381137) (lf 140200551833775) (lf 15772459235) (lf 2089087))) (node (node (node (lf 1187857) (lf 3211583) (lf 1187857) (lf 1187857)) (lf 26940786663461) (lf 8707854109071898083468) (lf 8255299691)) (node (node (lf 118208171548823) (lf 1277980) (lf 118208171548823) (lf 118208171548823)) (lf 12819226795) (lf 53332287348761) (lf 132507192058031)) (node (node (lf 8117414155484147122316) (lf 139653010145376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 531454995955236886) (lf 69825364418591) (lf 16980549861)) (node (lf 2886000675) (lf 106115691389089) (lf 130307766132963) (lf 9445881521099733975230))))))
set_option maxRecDepth 524288 in
private def p2470910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ea5bac6630c96247a5b9ca590b22184a513c2251641200e1a48a2687c30f7c1f0807c9003013c054461390061da4400460d8c261d8c3064b718d5e1aa44c14b6f89161c825b6c26d0e0a18c25b5ca7706d12da635487ca96cf1d3c1b54b658f521f1a5b1c5dd16952d861a5841496bf29dc1b54b5d81c615bc27842bd8d1a0af25adc75f0ec609b437f863095271d7c3b18a9296b312942b884dc96af1ea43f44b5580c2077c0c04b5391ba208c0034b518eae1372446c8db11192d3e11685f8969b038c270483b91b620ea5a5c79b0dfa18ba5a4c79b0bca1df25a3c7690ebe2d1636587d294630e845184b4389e613d4258859a968311ec0354b3f8f0215a459ec4d3099a12ac28a4b3b8a8a1f1a450c8a108a12ce6116865505192cde127839e966b1a4c3ed4b3386aa0dfa598c569099d2cbe2a98536965b12342234a2d87360e641818a2c96570efc1cf4b298ef6134226ac0cb02451336266876509a92c9e10b82a2964b1da41cb4b238bae17644dc4b1b806e2c6a590c35506d12c7e07480e513892c7611689bc9637093c1454b19845a261a508c26714212c5e076879906f92c56214861e93570d0c199807c86570cac4d5807495cf141c5734b13863e0fd2424c84900e90d9e116836696230c7c57c4b0f88522c362e8861a96170c5c1fa4b0984662872583c9b309a52c161168b0381960db2580c7730ec22c0209dc7730ec2132c09d84d29603173423684ca95ff06940ad4afd81f6030a568c6d715a12bee137839695f3070c1fa4af7862e0a3257ac6650c152bce24585b095e304141cd494b8f1a252a44dc89b08a12bbe0dd83ee95db01dc03c83e495d704042794acd817a2b32574c10107312b9e0de8ae5808a048a571c78913192b86062821706d92b7e333860a95bb0c242064adb835e0fd256cc7b312b52b5e09682a295ab099c1cb4ad38842184244ec8b9105f1144417889c95a301a41714acf85fa08341604acd8342056a565c0450a16047a3e4c7c915931d442fc4a9f8bba199c54f49ef83b627ba563c6610916111a562c1010735275e3cb89d69587199c1524ac18bf22afe3a887c494bf297c3ea847314c12af62a98ab0957707ac1a483a708292ae603a83d31107213446a8882956f1a843e24ab5814601f2429c00701a2208c46e8852956710842654ab1895a134a557c783048a108c3074aad81fe13c2555c77f0f66177438186bf0c621a44305826904da090c15d4aa98dee178c3174aa78b0e12c42764aa581fa01f2551c35506f92a861aa89dc953f08f43054a9d878a1fa254dc33900f92a663d487c2952f03144e14a958d72177c3044a9384de18d2548c0dd09a12a3e3b887fc94831ecc5204a8d869e0cec03e489781460bec03e4825904a225c2284a8b8dce15dc3f54a898ba217e2543c8df104d2a16248872095071ea43e24a5f8fb21f5c35d86cb14bd2a0633b867d0bed29fe222808b087d1fb62e8878f0c391fae3f6874b0fd529f63a787550fd128f619e8a6a8fbb07bc51e47d98fb21d843ee4a7b8dda1f9253cc355122529de3aa87c694eb1b9c38c4a738ee21f6a538c89908a129be3cf839894db16343ce87fe94d708ec1514a6981120fd2533c0db10bf15a43c084ab099d20d642f8451106a2282532c5770fd119ee16482d10cf60ac2531c777099d29863da8a5f8f6e116252ec78114b715a41da87d694b30f6c1ee807c94af0aac10382ac94ab09ac03e4a538682090c1564a518bba1822527c6d30c152936362860a94970d043668748949311d423987d2948f09bc1544a4580260dba521c7b30fa5290637e87fc947f1ea435787c4947b205c20b4a3b84ce0d7c1cd4a3984ce0a8a51bc3d90f3e1ff251ac78d14670d541bd4a3184d628ae51583d50edf1dbc1ce4a2f84ce0d7c1ca42f985f228b60ce807c94570f541ca4a29866e09ac1554a27866e01f2512c2ad0556081c1264a23895a133a510c79d09e1287e3bf86d30fa921ce46f8872943b174431f85fa943703540074a19895e030a50bc80912bd285637486e3142701d4228884911be2262508c3970736069c0854a0f8aba133a506c5690fad282e2ad84ce941312ac2794a07895e1df2502c5dd0cce18c2501c1a1017a0422500c5770b5927fe0dd83f493fb15bc3f249fb895613c24fcc5690fb527de0d1853693eb096430e49f3895613b24f8c0d5095e133a4f7c1ed00f927b61a581d9082927ae01b812093d31e5c30e875906fd279e05082a693cb2254428c075106a21424f1c5450b59278610b836893bf08941b449dd84660da24edc20d04f527660ee81f100f9275e12c837a934b1e5c4d249d58d92182a4e9c22d06d1274617182e104120b024e7c1c907dd27360e183ee939717444e4c2290bf1271e335834d055a02843a449c5800e01d441388df109120ae0038829905620a24e1c35506d527062a989bf8aca11624dec35506d926ee11985f89373001c228882911b6226a4dbc55b0fa526d609f89b3818a0daa4d8c6930f8926be24d834d0e8d20ce0038835106526b603a832d1357211c46e88749353079c0eb807c934f19a413782aa934b096430e875906f5268e12e86e90c39268607885790786267e26f875b06f9267624385430b61266e29e85710b592666282850112d5265e4cb89810c8a260a4cbc6510c7e26224cac31f07d9) (ReplayFast.packedGroup 6 0x15dc4274cd7877e184a66ac5d31391334e215844699a306140c985ac999f1bd438f4ccd85d62262665c5d30bed33263ab861e998f1be43dc87fa998b109c27b4cc386ee0a2a660c311078e0fb265fc7a30bca09cc3184cbd85e6284a65dc21b104d32e643d832e919f1ad422888ce996f0c8c65ac1c507e932ce0fe875c996322742a44a6f87b229ba657c045088d32b635387c299570454144421d8baa0872654c3d914d9329e258877c994b071c0208122982f0dec60b837c994707144184ca18bc21842234c2cb059211a402d4039807208bc1464c9f837a047264ec8d10de9326e065836a99331dfc36287d2992732546494c9788b21b2c4b24c958da21162649cc27130531be3668c6e992324d43628930925730744954c8f83920fd2646c31b064a24aa645c3cd07962122644c22d17a5087610e85f8990f064408e4c85845a0dba641c3bf166d32060e48c7f864a0fd263ec1c10b6131063908c410922212263dc32507d931e61438015051531de08d828c98eb01141444c739016205c4bf4a17942e25a2638c8d70de931be369898298db0c4c022848b05160bc438f4c6b98d625a4403896498d7202c40a899098d31b4c633c77f0fb52a1e54380f698cb061c0c487e883a3218c0e84c418e421c6c2438c4094e729cc3084c638d46226a630c6e70f1e1f9262fc6950ba617e2200c39b08020e7a62ec7b50d7e1f6a62dc3bf0dc21ff262cc1b70239315e0ad817898ab105c20883d71355314e12780e3073d2e861128ba098a308941b74c4f878e0f244184c4d81c6047a625c6850e0d312605c810a988f10642fd4c45876a0602621c2fb0e0d310637288ae987f109c21f4a658f2229925f1c78f17c530f62e8861e987712043904c398766307261bc3b3186b1b343ec4c338ae615ec5094c31807e30be0e38122985b0114330828c985700e41444c29926a309e3658458984b1b5c36184589847121c5094c218ade109c2774c1f862e0fb260ec7d70fb21ed43db86d708b12b1e0228ac6983701142838ac6982f095460b4c199182160260bc251163d305618d87208433094410c828893cb27942154c13863e1c82608c6930bf1303e114828c981b25dc32c891a9817068405e810e93f71e144fd8b9c98131d843b984ce826f0a9c09b82a4980f0c5434b8a12980b093c1bf80e3052f050414b814298071c0c2f1869094c71d8c5314c01867a0e9c2064bff928214244724bfd91ee14244bf4bfb8a1623da5fcc5010a1623aa476c5050a1623b2597c4ef09e21e842174afd8f06177c3be4aab81aa2bf2538c35706b220aa46fc47908ea134a025c04b015123762b98577114220bc42788330baa1d7246dc7830c2123563e587c50a7e151c3d5889a91971d843b984d0918f052409f850f021d18de3b3877b09a518ce319876b0c6d230e5a9882b10ca226c3568238916b199c55548b18a0a2bca443c7b7165d2216443888490fb221c43e4871910e21c2434c88710d1215e4438856907f221c41f44a9918612a2228c8c308a101d64618074800f230c003483d918620f2416c8d51059227e46d889e90db236c436486791b6219a42dc8db10b5215646d88549127236c449484b91be212a457c8df14e1209e46f8826915b237c46548ab91be22d2445c8df1115210e46f8842908f237442345db918e176a254c8b10951227e45684a8909f22bc254484b915612a2228c89f08a101d64278074908f211c03a4831909601d2003c831000d20b64168006976f13ec5db4b83874a2e0a555c79b155526863cc89a09397190c4e54a3d874e28f2580c5591601268e3cb89a293db0e9c4f64b6d8f362db2597c4ad165d2a2631f8a8894a719ac5294a29874228a25adc66916b52af63c08abc93b70bf44ed42bd86020af25fbc3d9101e10525fac6e717e7174430e4bf18c9625525f7c74b0f8d2fb6408858d0b8d21364268074950f001c543885897d70d641ab822b1055220e44183ce97d303b41bf4be78ed61d7c3084827904e001a5f2c04b05452f8e37387e6947b013c51e4be184b20a225efc6590cbe260a5eec2b705b90be605182f897b7178410a4bd98ee218c25ebc7590bf12f5608283989047001c11c882311ba21925e9c5f90eb20db25e8c347066a01f25e7c2b7042920a6003882910c12f362b787e891331144378889911be234223dc04f1002052423d802b00dd2f2e3d2810707312f263ba87fe8a5714ac29387fe978f1dd41cb4bc587b20e725e1c22d130508461088bc1841e1df25dfc3ad082d2eb65d6837c977b15fc2be8a12977715bc2d54bb9901e1bf43a0486390c601d25dbc5ab086613725dac0e315952ece2ee87a10c71073603a81cd10c7211c46e886297631b24121860c89eb2c5c4a744ef89de1db427a4baf849e0dea5d6c0e302852eae4128888975300dc0a04ba787a2220e4418074909b23544264ba586ee13825d1c6fd151e2d2a4a5c78712952e861168930973f0d544eb4b9d8f161e3449f4b9b92a2256c5ccc577129d2e5e3678744972b14e45af4b93874e105a5c8c35513a52e3e10b8b20971b1a843e54b8b81f613c25c4c693170f14e43e54b858a722d925c1c399072e03f452a45298a52149c2764ae38f0e2b8a5c0c3d707aa01f25bfc3bf13ad2df6119822512392dee1aa893a94f30dbc1b5822514f12de61128b779642)) (q (ReplayFast.packedGroup 6 0xeec1b583690192032c06785f3104e224441c8443008e06fc53444438892110c280842a8877201c3cd8a4087771d644e940198eb200642f68368803310ec4ac875906d61e0406588e710fa00641b485f1018a234c2e985d10916123c4a8855b0a26133c26684ab129e14041dd83ed0e36313c17986f488771d443e285eb0bde116a00cc95709021d6432b801909f21404282843b129e2544255845b12b21e042ad89b3099d116e3ac83690be2360a00cc5d112aa1d443ac8369045a08cc2f985f1122a24a400c866912a2229c3e289588777120420c801912a2195c1f4815d0bd20c24048846105ca0c54188830d12ae245449488a50926116c22f84250bee002c01a802f0ba237244aa83bb0cd2229e4098a4a914b229c452887d0bf6088c11b8a71199522a6064836a90fb1d642ea836b0192033c4154461883200644a886571ba606c4230887d0e2e0fbc2fb8d83077e06440ca83c90e9a1d5c4ac84df12b6253c40487b314d921f60488493115221f443b8dd586d21d642fd4877845a3752230c4190032374c0d880910cae17a422d848508be118422e84250022059c2fb85fd1bae03240fe882710ed374e04884190cae211c42488751146374c249845f1bad3766111882a9baf17f46b98dd584660cb26e9c7170bee17f43ac81fd046e332e1b580c9104d006632b81c315f20fbc1748ccb116216c42d68483091a06546ea88491ba62ae4227835513ba0062665c65715f2070c1f782e907d2057429c85450a7a150c4ac87811996122c24689571ba60f244ad87b3100e37463eb87d30d9a0ee2665c2e90b5e11240ca80891426211c66585d310ea1a546e84dd58b6216b4241848d0ae6374e50988471996174c43a8dd18d3a17ec116832c9b9f19946e6c5dd1b971dfc3044dc985c60b6c35e82c09b8707946e14dc78dee178c3184dc5878a24ea689c7811a25370e0ea807c94bf1dfc52f4d158112022c3904bc98f02345244bc3d90f3e10442078bc9112d370600b841e96c719945b14d839b061f126dfc58d101a1fea6dec6fd0f361fec0d587fc9b77022c04385ae9b73332426e4db78e8a184c24d859100f92dce1aa8c9a8e570d3c546872b16e536d61a087409b6707ec1b44c0787820f0c428884710ea301c29d85411ace22841968db18f561a7c3e24c07908e21d43e387cb0f561eb46038a130d660cb26d7c1af082936b61aa8b169b571bb45094da98652301e3538c069b4f10a42714583917a160a6d2c1c70241368e12a8251138936861b58d7f0f8d367e3cb80ed0a0610a41bf875b09c1330e66181209b3b0f143c98a3284ff0d5413f83ec9b37036c2664d998bba178413d4d978a7636563d687c69b271f1c3e284671b2314ec44d427f86f609fc1b44d8f877e06bc2064d8d87da0fd468283c11b17072c5094d898646361e0e583f49b0b15e42b88a129b071d442fb4d8181960dba6bfc0c50a72133a6bec36f06d235ee0668a709af3042c1cf4d77909220c44138a71018e0daa5ebcbd706d12f260cd819f179135d634d889a9ae708b42fe4d7186b2209a6b7c2171adb03141b74d6b8afa1e4437387e49ad30f1c1e48a129aa319246a84d658d2e35926b3c315180e284c6b2c7ab0f89358e37586e514252fae1b78beb06d5358601280310551357e2458d4c9abb122c3238a749ab71a241604d59860e0f926abc24f0c4135562418a129a1f343c4944d538c8e3546374871e9a9f02b40794d4d8c8e10a42234d4b90b603ca5fac63d17e92c3e3c886e7161d35262bb857915712f265e483989a8f0d7c3d18273073d2a3e3cd86fd101a2a3c31c4d45891616ba6a1c4f309da06a405c81089a832f8c3a8861a98830fcc3f58a650372072c37586e50f62284c6208c2308ce16aa69fc56f0b5d2d0e27784f316861dec0d58bca9a7b10a43104841908e210402d4d358f5e34d23f6c2ab055a093c137824312aa1fb44a94c638d2a318a69dc41d14e134e625584ca9a6f1b9c5f187eb0f5e30ca69ac7b1142534ce3ab861a9a63178c3be4d2f81ba134401481449a5b154c2674d2b8f621f92611c491184534a607684ff162e349e3ad84de9a4b1d2439f82fb0e192b9e0658ae69a4710a430d4d218916198438f4d1f8f6e154c3eb4c1d983a24a2689cd110d761b2c4e08d1308b134761a484169a370c6c6164d19833e167a68bc429129d34566888c1d0d862702689c7b70fad34463ea87d90f6a270252fc6c50faa297c3b886089a1f08fc123800e9a1b1afc64a4d0b8bba18d2684c77b099d341e56c8c98949b134c30387da82cb19ac5264019908622bc292816502c6006402e4d058786340e0dc83ee9a030dfc1bd882d0322217407a4cff846e0db267ec79319f92a6e1a68a9a99fb0d541e2837c99f71c4421f4b5d823a2d742d64cf98336042267bc5130ef61d9c2ae80db099d33d6019842499e7156424a85cc841f083c13b4cf18a9a16242e34cef919611cc6044ced8eaa1f9a675c3a317020e5c1cc82751549335634e8cd499d3129425389b8972f1e940808a0889330d7c1b0800e86b70d6c1ae8826868f0d1c24c8b9699cf1e74289858d13e533963b1877709a1338e2bb85aa99c30d141d8841299bf1e442bb87e499bb1abc4e44cdb860a09da50ac32513fd19f633e875c890f1c8438d8491090e285266cc6c70d721162427c7e50eba) (ReplayFast.packedGroup 6 0x1dcc62f8677129e1f4c66f8c6a879f0d543ac875519d625643ee89510f02150c29e8539000e25341198237125229c461c88811136202c40a895b12ae1b9434a87e70fca1a0c1768195079d058e67589590fba254409687810a720174003894d019606f4284814b0cae326c3ac835512760e841b78123042e08cc01b8929067a30e4151880b102a093c137895b12ae2554373861c8297032c5b3412d80ba001c4a6812d0e9e1e3449d83a11052326c473412d8fba254409688e7019606f42848c9b06de04740b185ad06ae0d6411b8cd10a4a052a096c05d000e25345e2893b025a255413787a3073a15c40278b8108c2278437a4571800e253402e8bc5127604b44aa826f0f460e743ee8951074e14144d382a312ae085c24588b106d216ac0d784611b2a0f645cd439d874e0d2419b8b8100fa03f41ce412d800e253402e87dd12a20e9c5e2893b0cae33ac4ac85e90c2a04b42b8892907660cf45e4880b102a256c4ab86e70cda1fb22b8c6150fba25445e2893b04662a2450e836906de119434e875b06ae0d64067882b113610bc2b8894f1ba704043d2850f141104b630a83a70a0a00dc027842f1702374c4ab881513da01f4518834b025a10526e9c48b1a9a16ac4a7856f0202143c2774bc580ba001c4a683a70cae33ac4ac87dd12a217a41aa836906d6085c1198223046e0324494882707660cf45e4880b102a256c4ab8bc50c2a1744373861d049e19b41524bc591222f1401b8505091616ac223857708552f16151824f1466322c0e088b090531e143c4878b0f0e25544a7895b04de04045e2414b9052052a6cac1010a1e051a6c1c5451aeb032c5af4a418f3629023eec7dd12b233ae68b8223046e33ac1b580c910562354356869b113635b629f8d9499d71d5453b8a7119d5345e1b783690192033c3aa835714ee20ac675c7c50a7e151c6ba4ce784661abc665c369136f1d543e247dd8cae1f744db88e68fbb001c4a6881700ba1f74494823306d20dbc3ac80c50bf21a4c28987810ab630243e947dd874e0ecc19e87dc936f001c4a6881701960dbc11985ed92520ecc5e4405d80ba239c06589b680bb245411686590bda256462383bb00ba25422f6c22d0cb2001c4a683bb0bda205c405881512a2256c4ab850509160da41b785f918be033c3518a7111362ede29e85730b5517b61dd8781045a1964003894d0bda25441b4836f0bf217ec3a7875b06ae0d6406280cf0d26106420d882b1a220ecc4948cd5113614f42b8894f0956143c26845718ae22eda2f6c3bb045a196428985ed0ee63046608887c990b1e8c6754c478a8a2daa5cbc6a115052cae1dd85f89497031462384cc948f1a944944a418e0a0f6c3fe49b7990a2452453c3a5148d229606e800e90c3022455c445b874a269a00cc14903360512003c0190cae001c22d85050a162544473805d86d20dbc06285fb083201722f6c7810ab635b4267445b88b6001c32b801906d20dbc2fd85f906ae0d6406280cb019e106420d882b11ce1a4c3aa805d12a2070c1f7851f0a72151429e84cd12b2226c28787810cee317c4a784d312ae337c3b9895b100e1f4a28fc2e90b6216b404881951061116e003865700322be44a8836906de17ec06280cb0832239c02ec513099a14e42ad8a7712b1001e32b8019045a088c11b845b0c2a10bc0038af912a21e241fa83ed036206ec0df88e70a26017449d8b97129e10a430d861f05e6097c041c86d106101761aa805d06d60324415405d87ea0fb40d881bf078220c2003c2370446195c00c800709f21404282850b129e25444738b9719ce24ec4ad83c50bd9001e3c482370446195c00c805d018a032406580071056209c473887b10de020c04880890892111c20c85f50852253c255850f09a21e0446a89588107006432b87890bd608dc111822d109221dc0d885ed079206541e1895b1a8a097c4a8861f19ce345a02ec5eb046e088c119822d06d60d541ac8a71000e209c422886110f221bc12f861d114a106c041884910ee01740d886e302c2059c28f889a810701c40df808302c2059c28f814a914b17dc389887701220224224487d8f0226da2f6c78907de06c40df85eb106220ac53888a88bd70bac173861c88b708b448a82370446085c4aa85eb061217b406480cb06ca001c416882b104e239c437885d10fa0fbc0d881c3037e2544424845b062a0b9c4ab8a330cd224ec13783a5054921f64aa891505d2098443e879b0f4637144ad487d85d20efc47386570612085c37a893b0f1a0f141e1837f12b620c407a83290122022426b850112ae112421686690bea2e8c46a880712b11bd613783a5073a0e5c15180f90be70d7c2f7c04d001d17b61b5835306aa29c449d826f0f4617b447381bb0a1604741f780e3165517b61aa893b0f4609bc1a98461074a0efc1cd82a307de03f402781b1037e01f417288308bd708b448a85eb12b217b41f683f506d60efc0dd846111cd17b61168233046e088c064882b07ea23540af869b1b2a230a2f5c65715f225441168915046e088c00c83f5037606fc47383ed077e144c3c0855b08c20dac06280c9181213344158419189e17dc4ad869310121f4a230c35306aa24ec13787a3074a0e5a22dc7850f161e343c3894f1276256c288826f074a04042c6844387361dec51040198eb217442ea80190cae))) (q (q (ReplayFast.packedGroup 6 0x115c2a98ef09dfb133c77dc03309313be663789370d92263a77bc74b156d3bd64b686d312593bce2d6845d0b5d3bc6706890c9ddf07245894e4d8852393265ac32919693bb60e58eeb86520fd263ec49118f93ba6245871e9dcf07846004ee5818e03344194ee387420e52770c42909b936a629d8da89dbf07ec4e24e658d4e399276ec6a71db7151c3e547ed8fda20aa76cc1770046014a76bc3a303c2103276ac1bd0b593a26744836e84c7020c1314ed38ea63182768c3b70fb53b3e257800e9d9b1754102420d841a09da741c8270dd63a0a765c1bd09a93b2607184e29d8f1d4430e4ec584ae0a2a574c7a515d13b0e0488a129b0f313c18e8d869d8300f41464ebf877e273a75ec1cb10a13aee26c861e9d7308941434d8f8aee29946c785ac9d6f08b45604eb587c62012759c7a513e53ac6056837e9d5f0c745094ead915e0c34755c31d10913aa61198a889d4f0d74072837e969f19645a74ea597be24821c0c22d13010de61c0874f06f104a63d182731a8e04a41cb4ea38eb21d341bd4ea18d422a6213fc78d04fd2f0e5e189209d3f1e045064e9d98f625a274dc55d0b892b4e11f86d515a53a6648d832512f53a5e3d48a649d2b1c3c5ef865312393a4e36086d508b13a463ea84790fad3a3e3a587c4965b010c596409782f605fc04b806c9d1b12bc06b8e0d09a53a2e1fa83ef06de0da41918c4f1d13033c5384e87864e0c4c6194e858e221bac2d885ab038e30ca6f7c7b10ae61f9438885aa843b197c0228c2d051237bc2fe821d062610744138e8390d6098a740c46d099939fe3ba8df29cfb108c31b4e7b8e8e11c43a04e798d262a0a73bc23306dd39d63f482f30fc939ce03a88d6972b03145ca4e718d72182a737c6bb08b139b62c68b8b89662e2a735c22d118539a6426885d01ed33763218cdc9ccf1ab4732c5410f95398e3d487dd15061f1c3568e618a76284a6bdc36f06d235ec70f4e5f8456086c415483f907e2252607c3a30731218e2c685110b8d073e43181ce8cb7196c6074e5d86aa1e5c12c837e9cb71b3c35e84589cb32b64718c7810aa61f4a717c3a7009e04fa70cc0411c31382e3b18e0a941712ac5054e2d8f721eec22c4c418aee31026b3c3291acd36de4068db69c33141c596499f8f2238623ccc799133d34a63cc8d28949b1dfc5264c6d8cc231b2699c7951a6538963bf8e309c171ddc716472b8e721caa6b5c7b11ad538163c18e049aa30e847174b0f8626354231ec63d161d2e8e3cd8ba294e71dfc5394bdd8d822f725f2c33f17c9282e3c08a0a9be7203c6f94dcf8f3e382a6dfc79d1b7d2bae3d28aea95eb177457a41658efe0592555c4b3155530a66128c2895e31e945784c918f4a3892639c6c51b9d31763bf8c5c942f31cc50b4c6f98de3242601c7b9180530de40a8c3697bb08fc5ee4e578ed21dac17f83070d21006600c810e9cab02740294e538026214a728c6c30fa9393e07684ff193d39362458647087d392e245843e99770dac1b480cf1975392612c8d9e9c8f01dc027810f028d39162a68e438ab21162720c41d046e17ea71fc46d094138f632384291a6734cc2704e3b8ed61d7c3054e3984de1e8c6854e378da60b8a5f2c24117c938d61fe87d29c67037c59f4e318846184453985df1381342e3338d0a9c5f28a413583371c5e009c1524e2f80f201445144ddb97022f2c03e42a99bb601441544e2d8996133c01980b9001d38ae1da856b0fb138a632386e7187130f62f282690c6119063208c3c942300345084e27884a134a712c4b3020a13da711c48d039616c2710c48d0b5d2c5632085d11629387e3ee8d929c3b12342244e1b883610744dc4e198aee29943a984dc834f0e6c0d383969c2f1ea43f24e158e821d1c23880a5093d384e01482a29c231a941198dee9c1f0d840854e05955e108c70285df1c1b159c2aa845888e7134426784730849382e13583df072d38261528027055528461af8a109c0f09041564ad586be2b52702caaf01be380e3bb84d29c0312bc05c84d2999333242704dff843e20aa0d0c6a9150502f605e81a09bfb1e3c1e386ef0fcd37ee12282ac9bf31ea45f1471d8dc21c726fbc95d063e24b26fac961063e24c26f9c3db0e021ff26f8c57b0fd137be2e8863d0bf12fd63c78bf49bdb0d845c0807d02060e626f5c1c9179106860d0810a9bd3033401d8122941714345054de78b121eec3ff4de586be09cc1cd4de380a6051a6f0c143004a051a6efc35f001d3776004800d0495376e152809f0551375e3d48b3a95e30d845784d95848a329e11e800e8edf194c38f43958ede0e5261cc4290f2215dc30d87510fc92a763c38a9c956b066455a4bc9808a141c0914bc58f761e7465344b5896a02ec29b484f924e20b61128912905308b41ac87ed818e0db23eec7ab0d361f1237ac6af0d0708cc5eb45718d5e1496119865117ad1186538836882c714f42b985ac825b14e42d8405d891616aa003c05d000e25340b188e7074e04b43c6882912750f3e3b984d2825b33ac4ac87dd12a204b43c085430a7a14e4003894d079e0dac1b480c9019e08cc111882d105624a444d8c390ba6202c40a895b12ae1b943d7884e879f195c0b188e719d625643ee8951025a1e042a1853d0a72001c3aa8759079e0dbc2fc85fb018a033c349841914e21334269889b0a1e) (ReplayFast.packedGroup 6 0xd841af800f0846037c78187c697df2c14445c5090cbe1e0c2f4878b0f122eec06280cd111612ac78d488b82221d2c28a804509162b1c224842b08322244266888b1e312eee6368f11158d2c166f98bbb160a2fba7aac80f0dfa28da796c74f06d12c16131874f0f02296c7968905160a25da796c2630f02296c5738f47120d2eee6f982630e9e2eec7968c9b12193cb63c6878b0f12098c3c28f2d10163d4c4bc896b12820f6451b87ff0e06164c22c4f2d9e5a098a7a9c7830aca3d3e3688a429e5b202c3c1878d0f123d3c2b285531ea624240de8f2c9ea72b9c22c88fd1ea31c0c51b4f4f8e9e290c369836b13be032c47d4bbb8f061e343c587890f0a057452d897d1292262c4b983d90bba12ac3be820f06c20d7c4c7800f0916108c06f84d30a723bc438188050a122eea52dc80b14b53c6e02286630f161e243a5848b18da2b1c224842b083222444458f11018a03342698f19883e14e423287c29e2330c45e481b713c93c0e29c8b3c9d331d3478d4df38f0e256a58cc5e10ef9083e6f9880f0bba1bf4332877d0c6228dc1074acb88421b5430642d38dfa36fa131c2d316321e2c13189190b1a1e344898789123e14345658921101a1bf46df86130f721eec1f0845909363a62565c26305a62c643c589190a1a044457b892309561d2c55b8f2b1239098e28582d31632098c3c5895d0b1a1e14255850d13e6288421380e315953a662ac85c2959701143318acb018a032c480855d1e32111257bc8091e05098e1698b1904c62bdc74c8f110b1a1e14255850d13e610bc37e8f4b9b7e1d847974f2b8f063cba788c78b0f121d3c7658bfc9d331e2c3a789710956143479783690f062f0a57bc2630f1a1e2c3c482d3163204443c28e991e222bdc4c58973131e2614255850d0dfa08b46df8d810ec21ee47788f0495ef04443d98f030f1625c4331804510fa1b3457b892c9e071e047814f119d323b2c2c68f111292262c4c784ab0a1a177433286fd1442184c1c786309e231dfc781c7b30b1a12ac286855b1416288478787d70b8e02e40b780e09d9710b44b78b6312e13a66404880d131d098e3c687890e9e0c9432f8c7b07ea0dac65b8369030e046c10d828b05de098a719c0b901c1323637e866516c61cfc2138481088d0b4e1698914990335ec6ec8e1e85a71d3c1698c8113a62582640c2d30e9e32044e9897699031d3c28481c916ce033402283f506460c441f783691e9604825f7c74f13a626125cac0e302410b4e16989511632253428487830f161e240e48b95131625bc5f784ab0a7232025cac50903921e0c3c6878b0f0a177478184ab191a14e45f78b95008a1df476587b91de1323625581c90a121e0c640c78b0f121d3c331804507ea0dac1918311018a134c1f78121083206444f28444972b17a44a4835f06c20fd4585800f064a24dc21182471df2236a52fcb9509a10b4e58c81110f660b4c48b891b03921e24476891f190224746468a5f124132360e48de91a8a07243a783f506d60fbc1b48eed062a031c0ca8223138932063c5891909561e344898789123e1e043a787850bba1df41af8361001e108c6398921116214e458342d38e9e0b4c640878907030e041b44c8185a62c643d9878912c625e464081c91312201c64c85691e5913561db8c6885a71e0458c82d309aa25dc4af8c0d045a01146c08905191a201c7958af7125d323674c8c2d12f5135658c82d3022223b43c587810f661e1c3c284d512c225740228c8d18d6259437e87fb0b26325c52185691d96240264bc9650d76325a646c22d0f1a1e046168367191a032c0638901043a15a45efc3b7166913560e484d514bf3cf421d44d5839204443a68bdf1bd603140658c7f13062f0c4858f110bf50b4e08888ed0f1a1e2c3c087b30f0a1774169895f128225ac02284ab0efa0d7c1b0800f08461354719890485a725342ee878b0f021ecc3c28f0309561df47a788070cca1b1437e8c9914be182c3a0856905a60ee27a7c1110f1a32044a38deb06be0d8406280cb001e242c2118b3e9e9b1f6c3498b6e9e0707242168b6318fe25c25fec9d312d92c663c389250f0e2ff43c589750e9e12ac2868f0313263cbc1b4878316313c0e3c3878b12ea14342558ae312961e143c0855b14163c3c0628ad909321df478185dd16312ff63c3896902221d3c4bf8bfd039201140908de907ea0da465b83ef06223d2e10d81911aed3d261f087ff0ffa165c380807c912f225c51b4f478e9e274a7a2cad914193d0e0c881209e8335dc79fc1951a893cf61df83ee9e771774121860e9e730ba46bb4f23842e3c8a79bc24f1e6b0efc1ca4f3382a214da13bc20704ed2bde1128af69e63156c67a4f2f8e961d3c6d04f2d9212032c5e44f2b8f660edc5064b7d96fa2e844884f298eee12f43084f27918a1612792c5b10a321612791c6930c153c863b882430c161a4c7474f1f8a3e0fba4eac2430bba275278ec74b1675281e24c8a069e3708b435085f89e3310642664f179b2a2b0a78ac7dd0446230a012c241054e00a401284cc9e27199c7854f1188322cfa787c4cb0066133a786c8030806041c1ca4cf58996133c5248cf49e1717746ca8aaf05513c2605080a705553c1e59a85f68a5f14bc3be4f058e9e133c062836c86cf1d3c1b34f038e9e0db2780c6550bf113560dd84d49dff)) (q (ReplayFast.packedGroup 6 0x323c29d83ef077e1ffc2b785af0e2e315a3fac78500c637cc482826f09560d343a588cb12f62adc4bb86670bba342c59e86310eea1fd479784e9073d232e031827d0f0e1d2c3a781c911960dac1fa80cd018e0fbc1b487c50f8e0b1c29d8bc318af3c544c148cb80c609bc25587850cce17746858b3d0c621dd43dc87bb0fea2d9c636839f018a13a44654905869a1e2c6f980630e962e74137872b8e5625b455b89710cd21bf4482472b8f0a10b4685434d8f1a1e2c3c48df300c61e14395896312ba24f44b3826f0f66315c4b286690dfa371c1a64c578e561e14031878912c61e3449e878b12ba12ac6f989670f661e0459e896112be14243a7865106d6031406680cb018e24042b4836909a6088c20c8833091622540a54b3d8cce17745578c0c8e571e246f987870e9e1cac59e898b0f02201c62b8d07148626043668b3e98af1e243a7856917bf326c4844b3f93ba24ca59ecdf30f1a2cf44a089491d7e10ea59ec0631be62c0c25586690dfa1e141378dc70c6218cc3b18771069a25f40e48b67018a032c52583ef099e0efc2728804869b201c7a487fb069a164c73d8458960719a437e8b9d04de241621686328e571e243c3872b120a25e44c481c916792416255878d1be6018c088874d0e9e1e14581894112fa25ec3d987810cba0dac06280cb120a0da42b48b3f0832315c4bb82330bee2f7c4974c578cce17747028c0d89321df2581c78d0f0e07245818947167b0fd45e183ee96070724284874f16060dac1fa80c5019a032c1f78369181a1e0459e4c0d85d207244c789850652088c7a04b3d8a12072459e85390ad216c4245890a967b37cc3d98ba30f0e04443a68b3d08322f0c4c1890b046617dc5ef893497870ba40e485090f160ca46a28195109a23042c2851915e52e8e32e865713052c0e031826f1be604443c286670bba1e0c557863109321c0c5b38bc5018a032c6368a4b16792c0629c88b0951f118c21f4a4b93823bc2395c78b0f1237cc03181110e9a1d3c3c28b9d12d625bc4b9897104de07243d98781085a342c32e88b112da0dac1fa8539018a032c6fb8b3d12060edc20c8f068b6f31b430744bb89661df2131cf3d073d08763c3878b12ea12ac3c28ae30bba1e0c4a5806304de199c55784990efa2b644c986310d160414790800f1b2a085418082be80c7018c48a420f967a224c20c814b885610fa031c2630f0a083c5e180630296204425d87890f1a08741ec8b9d128a16342a68e430f721c0c3fd421d90221e146f3821d14da1ee472144bb84c6083c0a5881109760f641ed8b9d0b1a276428685c68977098c107814b00c62f0c40887851bce08742c68a6d0c261ee425d8458843b1e343c5878910221e146f38b9d12de25b424b822d08b20d9c06280c7085a087456389710ec21dcc37e8ba3151e237c39582751b6d12ee3b9858d1022143458084bb0e0a276224bc7b91ea1052e031820f0f0e1d3c4c3822d02961574581890e82971e1c3c589750a1a052a10ec6a10439052e32c822d0e9e0db43a68a4a821314346368d3880c7052c03187bb0f72083c22c85590296018c3dd87b90ee61d843a78c6d160d018e131820f029604443c2806302121564606406384c6083c0a581110f0a018c1ec8b9d021312ac08440638f161e24408878514da379c3ff87fd12de30342c8870508421e0c24b85b716ce031406584d300c6240a24bc9d9092d2f2662684f6897710bc27641098a1a1634510881114da0f641ee83db0212276405f8bed19e22bf47214063895e12ec03e806318ad125e2ac85cd092e01f20a5c20f17921e1c0a5890f0f0e1e2c4ba850d0ec21dcc5078c11818a2d9a5e4c20f1786297e3c3878b12ea2b8c2ee894b0f0a1e0c255850d0efa0d841af800f0846297c7874bc3841e098c3c28bc3179220443c4878b0f1a30444a4898b12e60f642c68a6d1bce184c3dc870508b22764580c50d160130460888af70f1625b411686590f6620443a68c109793098c1078bc30f0e264c4c3878b045a25d42ad8781095614347824bc382222f245e14c8d81820552606c8110f161e243c28b9d12de0f6451b8de70e0611625f7c77f0abe3d3a5e4c78b17921d843b987b30f721eec4b9845918da14342ac84ca979320443c6878b17922524654897297932bdc4088785173a3d4c43e83d90d7e379c22c4bc38f161e1c3c2894b15c625d44c985dd15b21dfc2ad84ab0a1a1df477e8d389777089468d488b9116262a107c20f160b3d1c4a9420f8f1225546f9820f0f6625644a885090f7617a43b9876104c62c143318957101e33640228c8c960b142478d488b92f2360c4844381956e25da107c20f160a37cc3c6878904c60e044bc894112ee30347aa8e9912f50e0610787890e9e0e041078df30f1a222c49d82630e9e3d545e18368958f1e2c5ce8f5512e1222e5828509041e1e2c3c487850e1e197c74c896d095619cc0228f1b158e2eec3b184270856033406386351122093c413821b0511083e5828df304c6083c4a8878d0f12360c48488fd1eaa222c485420f92a21e0c5828df30f1a1e2c3c4826302221e145f7820f128a25bc4c483d9101e28dc3ff86f90b262f240628c6d167a159c22c4c6d884211625e4c74f06da2f2411281af19c224ca107c7830f1a1e2c3c4826302221d2c3c285dd1d9612ac107877d128e) (q (ReplayFast.packedGroup 6 0x241a1c3c78d0f0a018c0128625041e204408888cb0b1a0e1c3a7862b1209232e408878511962e72312c78b004a083c031878702221d2c3c2894b15c625d4137890b12f2261c28684ab0c4a264c55b89910cd2371c6a889d912fa33cc2c3845892fb19a46a889d9074209bc59781071006269c70480510142172a4bcc3a104de2bc4789490b92960e84571826f0f1625d457883e90b421d2c40c8a171e1a26444c98f17156e261a483cdcf1bb61c1c4ec834917ed232e13783d907420e1c1ca83970b22383a315c50d03d215745f6438784de0f641d08bc70ffd0096012820f15c6139c2c687850a1a10bc4f94025804a252c08883ab041e018c3a587850f1a2e742c68af70a1a27ec4a483870c56250c55b8947043b1bf410e462b8cce1774785800d06990e1e3c68b9d0b1a1e1428689f313f612ac3a582690c5a18a4315834d12862adc7a58946869b12ac3c18aaf001e02fc05c877d178a33bc3dc8458843b19a446540258f1608744bc820f00c61d2c4be87650f0600944ae896712c216342868a21069a2adc37e8964804b25f43c187650ec21d8c10e897900c609bc107874f0f0a26a42c6850d144227cc082810712161bf45d18a0b004a3bdc1c340258dfa083c031874f06d6032c4838e8f004a2dc44984a0b841e018c3a7898506d6032c4868369004a08cc49b490b8f0a018c10e826f12f225f43b187831352083c2c687610e9e18c46df88050c760efc5058a0f13060e1e37a836b126a032c1c3890a941f25e410e897d0ec2018c13787630f0626a41078dbf0f0a163440283bf14161d2c55b897d0ec2083c10e806304de25e43b18783135216343c28805077e1d3c1b580cb120e0fb41c38df494171e14031820f0e9e263c1b580cb121a26541c3893693531e2c3a5878512e625b44c486fd156e25c24c4c42d0c7125f610e897912f90d363c5895d04de1d2c3c28a0513122584334834c92fb018c137820f12fa14342558f2f135104262558109167926a6107874f06d612ac28680c50196283c48649898a1a18c465f85e31c8a382a4bec78b0e961cac4b948cb97b236fa084c7bb021108764bc878713261e1c3c5897500c609bc10781110f0a14342558bfb1196199c2ee8a5f0f060874318868b165e161c084ce430211232e3c58975095609bc3a5874f130e195c55b86f513223cbc49c866906820da47478a93042e17d421388ca92f318944bc83bf0f16083c40487b300c604443a78af70ab61e044ae8b030fae25c41b580cb120626541db892c92f31e2c10788090f661e1421d8a6d0ffa379c4b886e10e0611645f7896d0ca221f4497c6930dae37dc38d488b8e06178c31c46258f0e1e2c4ba820f1822282a1c3c58d0a1a27cc255826f165e04140838025100a0f7c1f0838713520cfc5f28e9b001e028453540258aba1c14312807d13520cfc74d80250142003c11d82a68703202c3d9889684c7038c610420f9be6018c3a5874f04c60e043c4878d128a0f641d0820f130224bc4c5888b156e2624407834b081e0ec459f492f8f121d3c3d98781125d083e1c0878900c6098c3c68945074237cc088897d1116083c4c4834b17ee19ac6a88dc2841f0e043c48df304c625e4284897d1316139c3c184d702221d2c3a7865d09160dac06287c71aca14e41078d9292fb1e0c3a787b3125f296c5ef48ed8d7e1842273c7890f1625ba1c0c2631be6018c088878507021e34476894104de0e845788f1309ce24bc4be48ed8f1a0e041318df311da24bc49d497b8cce17744bbc7830e961d3c1b48f230f8924be031874b0e9e1e1413783d907420e541cb810710060dac1b487c7018a085c29c82a30c6e00a424c48ed8f1a098c6f9874f11da25243d9878114b6241664d88fc91db1e140318df304c60e043c687f50a12135c30a874f04de0f641d0839515aa2bc41cb81070eea200c7aa8ba309ce003c4c2898f0022122c1b580c706d2085c11182a3106600dc44a8cd289cf0e8413783d9072a0e5c3ba87670956202c24b87ff0b26139c4df8cf4916b09bc70484988feb12ac33385dd0f062abc476894910161ecc52d88b51ea61df422c85930fea221a476c26f07b20e8424c83968feb1ffc0d18c8c8703098c6f9806302221d2c3c2878b173a09bc1ec83a1072e0e543b387750ef60d8459e8ac7021625b40d487ff10162adc4b9426384c625321a6cab712c9098e1a687bf0f1a1e2c3c48df300c61d2c3c28263128a25e4445896f0a12072425587f5131210bc5b380c5019a031c64089810f0619ac7028381001e099c1af85e1047a0854307877d178a1a3c63643818f0612ac3a5878506c232442c987c70a72134c63687b915f9098e1a6878d1be6018c3a58785120a0e0413189411b0623f45b380c5019a031c64089430f061bf433484ab0bba2d8c4ea8e0516da18c4134800f11da383474684cf18da13943dd8f3291db1ae415d8c0284c737cc1c086fd00c619a4482834d02221d2c3a7878504de18c431988ed0ec61de42ee842704c625dc32b86f5125e0d041b487c5042e17d4465c2a7006e1112131c4ab0f0a072479784e904c50e061a6878d02220e045ff8941128e07243fac8b107ea150429d8d671e7e0fba1c0c34d0f7e20846f9806304fa04443a5874f0f0a23b43fa87610f060dac06680c706d21f143e388cb070225ea465cb710392) (ReplayFast.packedGroup 6 0x1dec1af8382887724a403e8be5001d0e0e080850f1a5e003a053c2f9014e218c1b380630f0a245c48d883f0876248437e880709d604043d9850f09561e0447b8a49084a116469785e307061df221dc06305f220fc08087b30f0a143c255878114ce13c447c87f303862c0467a40a786ce218c080806305f21e2c3c480250e9a18a421d89171242246c41f891d0ca214142458e411dda029c20c850f11ed20fe17c84978f0a125a3fbc6a51375029e21f8449085620fc023406380c61e343a78367014e25243fb8b9d0a1e27ba053c367014e0be43c283d90746218c0808c0f12ee14aa44bc93707622432431c78b129d14ae080850f1bc2126224bc50f0a55018e3c6874f10c6018c24b87f705f21ecc053880b04fa1e343a78369109e0ecc50f449785f2029c40587b314821d3c3c283d902020e8c59f8bc51369018e05380250e9e018c1d989df11c50e061d1838080c7218c17c80a710161ecc3c680250f0a23941ec849700c611643c08e9090c70be4053880b0f661e2c012874f173a23ac1d188970766277c49640a790c6029c287836692d731fc63d8eed119635940dc8cbc9273106453f490793ca10fa431c0a70f16009447585130f161d3c5fe878b12ba218c4b9896b05f21e243a58ecb18fe1f140dc81cb0d2e1a9c63d87c7120e232a431c78b0e9e2ff417c878b12ba25ac3d987890bd21dfc7658f2d064a089457c892d1dea240c2b48ed0814f0be43c6878b06ce029c431895d140e24f2431c0a706ce1e343a788630fee0be449c8a078b1a04044a5c4ab1441218e3c6836710c624e44a5894913df12ac79549a98efa201467b870302aa1164722853692971e1417c852b12731e2c3a78bfd0f162e7417c87850bba10b47968217044a24b449c87b90f76252a49cc7830bba24e44a584ad0c5630324a5cc6d08b21b5446d49398f06177444586c104e6236c2118a07001d218e053836705f21e143d98809127216343fd87030e0a27bc431854f0abe116249cc0a705f220243d9878b0e9a21f43498939169e25b249cc0a705f21ecc404887d0f162fbc4d486d30d7e11644b88df715b633c247bc7b309561e0426880dd01aa003c24c8b48814f029c58247f793a6250a25dc0a10e85029e1b382f90f1a1e2c3c280a712ba14ac49e40a789760d9c3c6878505f214ac3c184ab014e3cbc4a440a78f1a1e1417c852b12821e0c3d98a6711fa1fbc4a386fd100e1b1405347ef864a2be2295c4ab0c561e0c2ee810109e212643be87b90fde1fdc2958d47143518ae3c18a9089770be43c587891d961e143c582f912d61e0c3878325097625cc4108f2f18f61dcc62d8d208977197c192878b12d61e0c17c87b315f23cb448182250ad224b41db8f4c86cf009447342f98f161e1c0128785129623dc4ba810106ce06bc4bb8969097624941d2826f0c5218ac578839b05f226441af800f009a2c4c1518241127112ee3c3894b004a23dc3c5897502020d9c25d897787462cfc13a8a2a89771e1c4b48367035e12ec4bb8c7f132112ee3c38367035e12ec4c8878718fe25a21b3c787004a23dc3c589750a1e252c3c3802511ee1e2c4ba836702020e8c608814286cf1e1c3c58975004a23dc4a5878506ce26443158b39124918ae08083a504de19a43158bd896731e1c59c8bde92ef1e1c01288f70f1625d44a581010f0a2fec49283a504de19a44bb4bfb8f0e2f7e7a3898696731e1c1b38991004a23dc3c58975129604043c2866512fe12ec492497f874a09bc4bbc62b167112ee3c386650bba1e2c4ba894b0e9e1e144bb86c50efe12ec57a823f12fd25de3c38977132512ee2ee86c518e61dfc56c8af5006a003c24c84ba86cf1e1c3c58975004a23dc287836697b32bc46ef839a86cf0d9c1df8787004a23dc3c58975129604043c28bd9124a0e941378de116712f663c38e9c967312641cd43678f0e009447b878b12ea252c0808629124a143c1b3497f93be24e2314c3a504de0e521b3c78712d20c9431489870f0e009447b878b12ea252c0808367018a050401b8b388c53252c3c3802511ee1e2c4ba878517b225fc7968217044a24e42ee81010956374c3c184f10b0e2f7c314839f09322a462118a9097bf1e0c565860b0d8211625ecc65f0f0e25a4192802511ee1e2c4ba894b02021e243a7850509160dac63f80c50372072c0a08c7b1a4200dc17989e5088d2f1e137839c80c71eec031452b8f061344267852b18d92f1620a87ff013e2f0e2cb807c96e309bc1ce82aa96cf108c12388da967f07ac0ec807c960712042244afd8ff61394317462d8cd236d2275c7bb0b261fea053c66518e61cfc3a08a49014e127a14bc0db052e127c2b38e80852f01dc02781df0c5a13ac14b462d867e0a9c3168eb4949f1dfc1218a4e95c7143c5334ac78286052407f804f00f929b61e0831507d929ae109869094bf2a6c4d34a1784de25e403e8779141f1c144c44a0b8ad2366a4ecc0a70e8126a62168b6292fb09cc31a497987c22e0a0fac07903e9242e57e8c6c920f0bcc730404980920522482c1df0291232e1928d208c5701341d2826f072a0e6c45a8d6105f204fa312c04d1bc2051417c803105450a161f68c8305090e1e33b8ccc841f1edc63640638b261ffa012c78500c6083c01287890f1a1894408838709ce25142c683d907421ffc30987750f72))))) (q (q (q (ReplayFast.packedGroup 6 0x6040328053027e019c09d48f187e63bcc18884291131238e3af876902750f8e1f187d69177137c43ec461013e217442d8d8710f922a618e83f490fb11843f583ef0dde072c426483f864a197c62045ef87da0fbc18b81c311f501564a6895100aa21f41d2826f0f4613e42f7842d1a1620fc4878975130e0b4c0e1865713220fd41f7899d1a8a3bb418a8309077e36143148c5f02662c9a41fc7a304de17bc2168d0b107e222e003895290fb057402a883f12b5218e3c083b71e8920fe27c83a504de1e8c08885ef085a342c4a7857712a6195c3fb87550ea21d4c1b583691c82137c11180ad10a51fde2bb826f0f4629943f283bf0dc20e5c3bc89888bdf0e9413787a302022bc4314839b06ce0efc1a983ef06d606bc06285ef027d1fce27384eb0fe639d441847f5838238823f9c4e70eaa1d4c1b58cbb09be21646a7405580aa25323c2c09f10b22174455884d1cea1ea43d8854a8edf1d6c253836b06d208ac10d88528e9b22ec46c854b089e1bc202ac05512a11d2e2b583f507de1cae1918c4e8ad706c40df883089d7397c1c044e786b222a2230c3c91a05027e6a780f301660daa02ac37100aa027c27c8461124a243c4c981c313c6151457c83ef032a388c1888ab888c3118425cc9231bae23e2230c615198211846eb81c318fe3a2c585898f042e08b44c287831df22bd2230c90d0a1e1ea45b28a831206337c29d85410cee25ac44c409f813e01541dc82c312b61e0447f81c307ea245400383251d16254c6378957042e2bd21c0ce8906d1027e02a89150f0223fc0e18c7f000e255c4a98c730972027a17cc31715f10b463c085530aca12dc05384588277110c3eb405580aa18544ad850f12b21ea45b28a830a7615045cd8e170cee04ec48a413d8f522d94541857719be14ec2a08677027725ac14b405580aa0edc48a810992b624a418b82250702198c760405592b6245406d87810ad201540848a0d0fb6118440f82c313be1b141c087590cc639044a941098f461dd43db810905f22b340bd40558ad21e0406d813d0302015403387db08c21a4c18b822505a1019e2b480db03021ed43db8067027631b423b842488c315a43c08a0d0fb6207c349870f0d9a1b14637866317422caa221c7db07c71b3440f4381843a24a21b3c7a31bc9019e3db87b508b215ac0338180869b06e42d642f98f4604241cd8399027e09d41f2807703463b62169c3a504de1e8c33486350ef20e6c0d3813314bd0a5e73a88990fc904260988108843b089418b8cc107da0fd41e481cb08c220c2107c13d0213077c51640a78f6a34c204fcc730d8a131c2618af5149a317410740638bca25f2012c7890f1a018c4a2802511e2139c2178dd280c71e34012878505f2018c04f80a7173a2394489858d0a2239b410e894702120e9c40881ef17da172c23784a100f20d24563841702ea156c06e83bd001e09a451e421d8a22163437e8669101a0b4c10e89af0c261dcc1818aad00f90426053878d0212250c17c8b9d004a239404f851109560e043d988090f023cc2084c78d014e0be401288e500c6244c04f85dd0cce2db45ce87850a2239b42c684ab0f0627ec1a680ff047a183c1f184211c5a26a2053c09f05f21e14053826f052e16340848101074a144422141098f0a0be404f80a7052e09bc10e802511e6009408488ef06ce3bdc47a4367813e0a5c57b82f882131e14053809f052e0be41378a050e061e0c0844297814e027c17c878b004a1e14475836712e20a5c1ec88110c522aec07e8a1686cf09bc37e8669101a26244d7877912f10a5e3c580a704de1e142168d0b12da0a5c77b8972852f0be404f88090f661e2c3c280a704de0094475842d1a16197444585130f02156c43e8cf50eee12b44c484590dc224ba053c09f00c60be43c5802511c22464080858d0a22252a04fc06305f21e340128785014e2e744728913052e0e9c1b3809f128e203c37e834b0cd22ee473d8e150e8e13ac22c8415093e02843dc85e30d7a0f6c1568a2515fa00c4563409f8f1a029c1b38943013e0e0677b8948852f1e34053829706ce250a14bc78d014e027c4a0878505f22e7401288e500c6244c4a4874b0e9e195c55b86f5128e249c28784ab0dfa19a41a08f2f06d23c743e287630ec22d6c10b88fd0d262d2c31882970e850d9e3c680a7013e018c489897b1291029e1c0826f014e1e141b38101074a1fca1c0c0a7013e018c491891b00c60094470874d0e961d3c2828381123a195c6e9842706d239043e28e1f0bea20ec24bc44514fe011a1c0c06305f2009424b88e0814f1e2c031891904de027c4b982f90e961caa04fc78d013e1e1417c8b9d004a239403189130702251c32e87b30f7e1d34053893d101629041d38b3f0ede0f7440184170766249c3fa87f712851fd63c6806312261e1417c87f517391dbe55d8bc30ffd029e04f878d0f0a0be45ce806312260e044a380a712810e063d986fd0cd2201c6de8a9b1cf613ac7378740814f00943c688e5173a1d3c28784ab0f02299c47e81c306d635fc458409f85f21ecc031878b0f0a0d9c053880b07b23d5451b83a30702290437083b3167e10541848bc706a2027c48c891b124204046078d47072a04fc3bc876706c2003c31380330062183c245876f1239029e1b3878510c6040405383a504de1fce578839b0ece) (ReplayFast.packedGroup 6 0x23ee4b78b09125905960b28129074a0154217876f129e254c13e83a511f61dec1b0835f0c56003a47dc5771332074c0718399077e267c4e688f682cb04a41d28055085e1dbc0b2896d130215dc27e87858c9610a4033416580aa0f8c02a81290f0a059440f80db0ad2282c2678c09095a1f4c35f8c6c82cb036c2b48e05099e298c2578ca702c921f6494887d0e551e1602a8129074a10bc3b7863b0cd61e144aa8e2912ad1e164b8896f1bee1b9c77440679d92019a3b7c101168504a64a8812912990f8e3c080db076e15a448f8c0907c517be0c884de850b36ec1454129850a23ec06d80dd01aa12640078129139a23fa094c3bf02522552142c9150bde0a12221c32309d620c2142c371022223fc4a5828512b211845b285411736253c27e876f1b121e1426f42859296015422187810ad2277c2678b9b129e0d4c3b684fd0509252e02a894b0a0a1e9408084ab1412109c660846112be14e4267878312b2254c73186631659257e5b28958929701545334285850a277c0718d268bf70eec2fd48fb91f62542275c4e709d525162e88cdc928325cc481cdd7120524de3d28101028a050c04e8a2c91f723ec4a6492f8aee137a48fc7810ad20edc60487da9237040449b48fb91f6245406280db123e23fa47dc8fb00aa24bc080891a925f2564497894e9237185449b48fb80aa246c08089150c9a2504088815d11f6110a48dc9150c2a0154326891b088624dc4a0c8ff02c6253a49bc7a5085e2822221c7810ad224a46048442926715145af4163838615dc27e83f508c20fbc2d78ef31336058a497c7a90aee13f45b285410a7637f470b84610dda284c0e583f5124f02442d7491f83860fbc1b7836b06b22be41918e5f189d23ee18b822511f6277a48dc317044a2c2c48d828c850b0c5c1128b0b050a246e0d78ba8922312042d8490d8efe183a480c75906d123c646886f280ab01544ad48e3894e02b427048bb83f6187a19fc23b05460cc419f807c90bb2ef463041f5833a07d41f2483f84d60a8a02ac05512a120d61f783ed011a0c340e744b9904e21ac12f406789ba1d4c3ab87e91e6e187a02ac94d00ce015427c850f1732027e1b88111097225544ac846115062d9470b809f08ce14ec376883480cf015403380e3020213e439541d383a625bc48481c309ce0fd426f846107de1fd46a2875b078e313c03a836b06d221ec0678dff0659074e0e984df09c61d4c25288f70fd21f946fe81c307921bb41fa85af1de63b0a0e9c90303861fd423083ef078e074a395cb9b0973255410ecda7129d058e1e380911a6a29ec509406780ce143c5cd406780aa255402a84f900ce143c47f89cd08c2070c0b183c70b5e3bcc4a78bf1091a36ac61c41d39de6240c69a885102c61f9437688a080cf015403383a509f2143c3c080db0ad2077c0e983611432053425c41d3874a036c0ef821d027e074c25cc20f129e0efc214899e843b0e9401b804d001e28ec3b684d30832253c5f884290889077e02781df027d083e52a83948213120c2d5406780aa13e40888067021225a448b895f12c6259c6eb850f107e2572084c95100ce01541b8810909f2083c4928993121e070c2a28af909ce13ac78f420f897213e45ba850f02221cac10782c30aee3304230821d1bae2d9454185410a7622ec484421d8aee238c486413d9a96313a084c06700aa13e41b881110212249448f892308c21ea428789190aee337c21486ed09c6364c42d809e821313e40ae805506e204442878109131a25d4326876f085213742708b2d0af2027c42e884d0622095c1f682f30c41042602a80670a1e2dd4088837109f201540ae8109043a25bc09e898a843b0b0c0ae8111043a2a0c5b28cc108c2150429d8b9b11771ea470b8c610dda233c509822d06461fce6dd828c843b20fc4b94109821224cc18b82251d820872084c46119821fcc5b2853b0a820424496883f8aee23c23f9c973126e15dc3b788ba821336c46c58b0a80cf015427c83710222019c4b4891712be258c32681091202143c4ae8577085230e43fa84e309ba1bbc3a984a714ca0644426885d01e50426033895f12d2245c27c805512c61934287895d0aee036c3c08569085230e42718b5909ba2cb437686ef09461d4c2698a65083206446aa843e80cf2544033810101c6015427c81090fe624944c68975121e139c57c8323062213ac21488310af2138a3f9c0670202038c02a84f90fe6247c48c85771b4d1fce1b8805500ce040408487f2841f13e40888b75041d042648a8109076e019c098812b0f0215a441f817b0f6e2b32033c06712a11d2e27384eb19821d2a47ec087039d019e4ad805506e2143c03387670eea24543f9883f8ad20424221c3b708862832033c50f00aa13e4033883f123e23e448c81c30aee2dd43fa8c3908c20fbc4cd8ef30dda32f241fc0670a1e01541b887f38e5613e42bb883f0792044447e8af906461fca47ec4f90aee044448488f188521dbc26e483f8aee29944cf87eb0f5e1ec441f88f1038623de21489088e57240c2f7c1c309ce2be41f784eb0e55083e2f783c9041e23dc18b822513be2be447dc36f051a0d5c1ac8e5291ef15dc47d88e38fea1fca107c90305f224b2033c50f00aa13e41b8811100ce042448f8919122210a42bb887d09c5019e2b4878101b60edc5aa88e3041e)) (q (ReplayFast.packedGroup 6 0x33de3e5854111352f663718bd899eb35b41f683ef0362359a679ce0311b50bfe17f82ba99e31a846784a2d945a138a678c65115811b6e22984570db533be3f287eb05d234d2676cdb11b250cfe133833e944319ac5104ce1839214242d681950b621f2c3e3845f0f56284a00cc0190289283e1368a0e99bb02f40bc4bef862e2fba498c7dd1b6224c265ec4ad0aaa32f2669c19b0215333651b800e998328744a94cbd8f7614da105c20704160e5a65dc193154532a63c584290c96187a653c1871e85328e73986f2991b02c43ae4c5798ae08c46be4c8787820c341f64c838d8e1d22640c4ad08b126d636089b497ab0d845ea4be598da2f92637c23d0549317e44d87ad1b25315e5388c5698b711746584c5786d6031c5f94c53843e2c82620c6af1d5130a611b8dd8984b3a4c3084935984a30a435d8934986b270c4a34c219a1a324c35d8982982720c45e389ac949329243688dcc9823191430e4c0396f60daa5ffc3af07311a364e1894886031a3418087068873061c643405b8c4610e430e401b859a0b2c00d805a97fb1acc3e54bfb8d5a1f2a157c2af1d9922a66278a4111512e5601b8b9497eb08c41b74bf3928220aa2fdc22d0bf528061bd837d04ba096c58f44ff89fe28025f8c5771a512fbe18f8920870f2a0c5b284670a320e1a5f6c53b11471acc34f88a08927211c451849297cb1b1c3044bdf8cee2f662eb861a978f35f472f80c717d52f161278bf497732ee42674bc381be06025dec02f09992ee67878ba981ae003a5cec4a509bd1bae28c84a509b9189618a8a4086f303b4375862506f12e6e2ef8e70973300bc212847505bd2db62118b6c96e30c8c53d4b6d81ba13325aac6e70c8e186a5a7c5dd0cca2bd43048063169700d40074b49895a31b426680dd001e2b1422c498d807a26325a1c6cb1cdd2cf60178178809303740244b39984a1f6a599c04d08e52cc64b9810111e923ee3d1826f073d1bae3c98ced162d09560c28c650eaa0df20c7c6eb04aa23ea0c5c18f031629f41be4a4f8cce293a526c3ef07da023452649fb861a27ea586c7a316192c063c18b0092ff1e8c4bf46438f2e190a4bcc79f12f1296e3d98a5a958b1e0c5624b2788de11c43ec4b158dca3a1246cc79511b12c361d08b70960b1e0467a409f8f1e027a4c5c78f13152c063d18b3c870712ac1c1497f8cce25fa482c7951c79190e321890495fb1e8c5e34afb804a2cca51bc361146d24362ee890c95ef1e5458a47658eca3ca24eac66513a9296e3c08a5a95b7199c79d4ad383d638ba562c5e115a52a8e0128aa2943f1e9450f48ed8efe23b2031c7a300c511de2f48ef8805f11dc017420d85fa0832527c5dd149d2ab61ac836a9523041c03e4a81865229ee0df83f494cf0d6c1be4a5f98a6048252ac7a5158928960da8a24949b06240e74a41836a328a51ec045051528de081814d018528ce0278148945b1f8c6994a2b8f462bea512c1c5109128863648748943f12cc08284f0942f0114331828c922324443a24a0d88821124325842a940f0bbc30e4a058dc21d0a4fdcdb11d5d27be6dd8120937729c444f875c936b177c30549af8dae1f6a4d4c089002a35da4cdc7b10ae61fa24cccd051d5a363202ac05512b526466828db11d5e36324c0c01d154602b44c0498d8086368a4c0c3ed07de2604519444388860fd24c5c6e71a81015602a895093030b9c0468ede91db177c476497d8f0212b4696497b8cae2a02486c6671219015602a894c82c7251c714893e80ab015408883c506aa0dac6ce8cfd139a2c84056816292ef195c341496f8ca61a942458c1292d718fc586496983f609824b1c23514390d362bd834c92bf087c11888529297090c71d494194e2087c1b4492781aa229246cc4fb0c9e10a46dc48998aee13ec02e448998461bc444c88d90912214248fc55318d9246e5c284ce813f1b9c04f4909876e30d2482c25917e523ee676837a91ef0bc41bd405580aa24ea453c1b91d7921f61b5801f083d00be01784248fef18d4317820719b51cae04689268c4b1b84127863287c71d743f0861c83a711cc01a84d082cb08cc6ea4163803a07ec429405580aa256a09ec3bb06d20dbc720812986ae0d64429409f8c3a1d4463040679da6137a02ac951129a04a402a8067027a05943d183a503a6038c4cc83e3129d019e03381630c4a027c27e8940813f25042bb809e8c4b058c4cc806702c60154312875f0eda036c2678539013e15dc5b289728c4b058c094805503a6038c39541d381b60e940a2814303be013424c8a2c82c7015448d4067929a058c0e9806687c715dc26f87530fed07d63338d95114d074e02a8129027a05964a784fd0aee015409483a5027a09bc3fb87550ea60dac26f80c501c607d40a1416380aa04a4033813d02c60e943d1813d04de1d8c3b38989034e35641cb416384de1e8c1d280db0ad20f8c531877b1312069c1cb830700fa013c482413d84de1e8c1d2810115e218a451d8625001d019e3c088fb02ca04a43d289990f4a09f41b8811100ce25bc48485770fea070c0e984e708c204f41f74067874a21f42bb816311ee192c03348fb82ca1db402a83e290fb1e944a743e381b62cc20fac1f5072905960b283e30edf001c47f43e382520e940b28055085e1dbc02a8a0b08320f8c1b88111133223ec2bb887d12a9) (ReplayFast.packedGroup 6 0x233a75ac08d10f229041974ad7845a345a32ac6a10caa3ada567cb3f04d62b5c51849a79d6a269a04dc09b01420b7c56782a693030d540128b2106d626041be4ef9959e0b7a519c1eb14650bde17b8276936f26dc4ef4ef785e61bca77ac3a703c21052779c5e1001d3b7e2ee877c9db303f46ac4eb99d723b4e0ec8a8c9da31ddc3084ecd8d8a2bd2765c6fd0ff53b26334863295ab10343e88414896f0e9c3bd876d096e12fc56a8149009e2e045c14ad58eda1dec59f81eb07aa2e0a1cec3a704ce2b541ce83d51702295c59f8095014220025a2c81516893b0e2f287a306be1df2760c0c515793afe2178dd29d7b032c57245258d4a1492626c26f0f4622d44d3839b006e313275ccead081e0f5459f4eb59b0e013c5c04eaf970210526fac3d91be92fde1d18bf69d5b0e8c2088417069e2e0274ec77f0d7e290a74dc31b1d71100e1d3840310063a6607e83949cdb1b9c32284291aaf355c7364e51874a28aa47ec3f5044a23f24c0ce5113013a46152826d00f93a3e1a488009d1b1e8c1cf4e8b89561e843be4e899b0623ca46acb211386235411880c917e53a164ef89209d03126408083a31bc139fe134863298cb15ec63285ac993f032c64f4e738fba2ab46738a770f8e1f2c1b48cff0f5a39ae1118e6a9ce30c6c38d4e6d8852192c373890501c63cd44c54ced8cd21e8c137863498871ea46764a0f8e020f6c30946158c2a310a180c6150601255650789549a9f353c4aa4adf95be25526c3cd8712a9312e30a8c4a949329244aa445b88b62552554caa912a90de61bc895491f723ec4aa4b4f969e255261ecc3d12a928ae51589549c7338e44aa4a4f949e2552486c90d12a90b4e169895485a30b444aa41f583ea25523fbc7f712a90d9e1b38954814f029c4aa4afd95fa255245ac8b512a918b6316895493ab27544aa46298c522552528ca5112a92c06580895495b72b6c4aa406380c62552586cb0d12a925fe4bf8954931326244aa4e699e2e2552731cf1312a9342e68589549a4b18546924dcd9b9a25526a3cd4712a9371e6e3895495eb2bd44aa4c7398e625525b1cb6312a932166428954997f32fc4aa4b5b96b625525bac61516e92ece5d9895495272a4c4aa4a9f953e2552561cac312a909d613a895484db09b44aa426984d22552139c27312a91bfe37f89548c4f189c4aa47058e0a2552381c70312a91bde37b89548bcb17944aa426f84de25523cdc79b12a91e863d089548cd319a44aa46678cce2552337c6150cdd1e8e3d1895493b718544ed42798c2a09e2383c6150e0d09ee30a827a8c7318e44aa46338c662552318c63112a918d631a89548c5f18bc4aa49978c2a265a37ec6fd12a91c2e30a870a8bc7178c4aa45dd8bba2552218c61508611c3630a870c8cdb1854336442f8c2a10ba4d3c9a712a9199633289548ce318543384e61869619ac3a44e538826104419e83ac9ca306141f74be1808a2f824f7c1c713dd33fe0668cfe98b303a462c4e4f815a137a722c0bb15fd390e47e83f49b6b35b46b28db49c7b142c4d44e2f844a36026dacedd1b6924be27e892e96370e8c2068309135603f409f8b1b0729132626184c90291388604384469c2b0ecc7284e0d876e27e2705c48b176e22642bb85430b5e1fd40d98d6319de1c7a702c5450f9532766ef8d6515061f2c2a088af19392bce18a83eb15e6351429d8195142528e611e8a3882632cfc0988a309c070ecc6344dff9852226a6fdc261146937de35489b706d50b6616c802d049937d61d0834b101e2fdc3cf8abb167e39fc4bc4df3809a37ea637c26718dd379e255850f099d26ee01289ba99db315c6764bf5819a2fd24fcc78113f137961b5835706de072408e812307de0fd40c88089002a3ce26f1c8071485377e3d6853b0f85063e1e5818e9bb71a4c54c4dd9940613ba612c41708220f5c40144c1895a13046124db78cb236da5e1c0651785373e62e84231b7f2af422c4c4581b6311262dc6a91aca1f143e587210f5a16a462d44fb89f636f624685aa9b733a4c6504c258f061ddc6124bed8f8e2fb43e248fd87da0a1c146818705de23f26dbc6af04522b026dac4eb1135218628580cb037626a4577836b07ea10e41aa82e910c2048a4d4c1bb01962bbc1b583f507920f1c1ab836f1352048a6bdc7a91c3e30a46bd4a6994d2048a6d5cc291af9189662783ef0c4a0fb26d2c6c90779194e35086530bed36760e3803f0b62024414649e593ca09647344d618cc61e2c12c842911b232a45ac86210af21d642ec85d71d460dfc17980ef1ac1366e10d835706d1332e1128cca955b031c5564ccb8d52332a6c5c51b0eb92b7e2ee8ade954f009425884ed154e164c02a4aff8a622bfa6c3c669116a28aa6bfc4b301f613ca6b3c54516d135865968a131092120c413803d088d35666f08de29aab07ac20b40f586fe0dec0c880f499eb29b476e8a7b078633d253dcd651ada3b745098d6714f533e609280b919f1353e10389889a971d641b54d418ee61edc3da896991be11623c8c28112d1019e3c88066969b1dec2518b4d073534ce37482570c4134c60218d2f864e0a2a696c56f1b4d34a60208da49a4f032c72744e589ca10b2683c64f14792ac620c8ab09a071eac34d87c2870f1ea43c38b570fce0fb45418713070d2f7e3e287c708ce2f7c4674cfd9b62))) (q (q (ReplayFast.packedGroup 6 0x1fac53e80f101de1d4c3d887af0dc20dec26e824f05e2109c30c8633091218ec2d58085108e01d469a883710de118c224898d008e000c13040858aee1e3427e8a650f621fac3d7879901e229f41bd82f10ea6137430c84890b5616bc12786e1084e18cc31d8e971b76070422484631139020604080850b5d3ca6245805d1ac6118c22442858aee3c841424f23903207bc20a4f218aee1caa78fc3c513013c2e1d0834b1e1620642074f0b90323c2a043c11d010e047a60cc82f183134ee560869b06d2375469d8c5e8c5b1b243164c2b845603344de422f845e30aa697c03f1a5d3c7602a881e9c371ab434d86a11ada139c6ff4a378f8a1d543a887ab0f5a0dac2fb80c91c3519e633c86771a45170640c85c091e319a41378dc683bf22bc47840d381f2034c0ef8a3700f93c6e010801f06dd3bae3c0855b0fa5355e3738d5692ff30a45208eeb106107d64bf80f903e93c663fe849b07c1348e3258d22998f1be466385911e0136466c883ec9e2f079c03e4f158c1211b439f4f138b1239ca788c5010aee1e12786c0ef09c13c2e5c081f112813c1e32886a504520c6c14685fd087a1c821f2c6ff0dfa0f92782c45308ae1b62781c78716ad3c065e887449dfb07740f8807c9dc31a843e187511e013b6664a8c989b0308cc6c0489d913a152a18cc49b0b950c2e12c80450c9e341c10c822706160c6458f4ecb80f2127a2e0c49b0b823aba760ca9b0e8d32360128c290be20d643ae80b106d5176e012889b17d629c422889b90bb6323275cc4670cee233a75bc54f0abe1162756c0771db13a3e298859a976320640f881dd176116de3c18b9b0b6d39ce3cd8eca9cdb03146014df1812a0a8a66bc80d06122f441f6859119ad36461fa81870d521c6c62d82f314f535ee20c8ec09adf10a42458d4d09c2138c01d84a70af22712699c6e10c5d021e04381d09a63081c13c4d29892a173267bc009001a0922660ce3904de2bc421640e182ba038264ac7b50f6e31b43b8877f198232543084cc18f6a27043da87b718da1dcc3bf8d6f09a52bce1df8be28a5f2bcc75643758eb20dd430f452d8a5a14ba299c5330a6a1df2657c53502b5327e374830f0e3d313632c85fa988b07bc0a14c25892a15642e14a59893629625f2c5c7014a170a5f0c55b0b861b143928b050eda1fea5e5c58d0ff52f0e2ad87d6976301f454686ff0e8d2ea63348c4c94031e5c50047858f1e1e125aac78f1cd909560c3825496571e5439e464f8c9e2f820c7c793031d2c8e2298be483171e4c0c54acf874e2b3a4d3c3a7134d2bce1d18eb895a31e547704a3383c23112324c6491a6519863308d308a0f141c6944a0f8f1e2d524d4c3a7146525460f58e8e92830e84612490f901e283a40dc66b1761015640a80548b43168440d481d8b4220722b6c5a10ad914562d08514903f168440f48218b42208224fc5a1093d12762d0849c8b3716842cd45998b4216622cec5a10b39172e2e589508b8b17144a845c98b9225422e3c5c712a1170e2e189508b9b17344a841ed83da25420f8c1f112a1075e0eb895083b7076c4a841dd83ba25422c3c58712a115462a889508a9f153c4a8454d8a9a25422ddc5bb12a107be0f789508a1b14344a845118a2225422dec5bd12a116e62dc89508b8317044a8449b893625422dfc5bf12a116ce2d989508b1f163c4a845918b2225422c5c58b12a116262c489508b1b16344a845b58b6a254224ac49512a115662ac89508ac315844a8455f8abe2542406c80d12a115762ae895083c7078c4a841e783ce25422b1c56312a1206640c89508a27144c4a8455b8ab62542409c81312a120264048950902320444a841e983d2254240bc81712a122a632c822d11510156403881300a922a63e98693165521ee3c1824315bd212e331884a8473270c1b4801d0471212e2858cae8e7b140477046238a3e15046c844db8a1207241fa89cf09b61f2c3e385b10a3e39cc3d6845f0e2e315c46744db839214240128de5019a2ab41fa89cf05d2150429d873918be20bc22889b91646315c6be88c110f6235c0fd832d0de601c4044872b0c46048426d85848e731424776854103920fd457989ce8e5b1f7467b43f3890615042d8405580aa2532170caad0a12009464f80cb037a0dac091836f13861d541ab801502762a1c2bb8a651b7607de73a8882827710e46f8405592a235ec28480550276243c0658de4827725446bd850900aa26a447f4055909625644ad89511af6072445482e10ad21e044a8802500aa35ec0e48929076e307409d881f0ee21dd43b487b50f6e1f3422c81f706120d0439c8bd10e5a0fcc1d7862f077e37145e5842c85c315a43c08951004a01546bd894112520edc60e813b103e1dc43da87b70f9a116403481f706821ce439e891517ca11fc4a98419045a33020fbc069076e15a456882e113a2082403c807b03ee2f0c5d4818092830724454c461139e0fd41748941115136a63f185ac9283072428483f5063a379406689411aed35ee012805511cd212e01280551096239a4fdcb650a76150423089fa90972544284894d0392009455683f5139e0ba46f280cd1b52256c3d48b65078a0f246218a831af614ec2a08c13119e1cac04486790aee048454380f706ae2164425875c9b5325444a6895b03920fd44e78b65079236a45414dff9bfe) (ReplayFast.packedGroup 6 0x12dc33582d9074a0ff457484070262029c07c80fd026604ac1518a3904d60e4c28987830bfe1324308860315aa1dc42ef85a10e0e2012301c5270b3117fe53e800e8be7038c3c48b31085232a43ab84e0896f19ac16c83a507fa2ba420380a70f9e180c2ff838d01fa04cc09582a304d60e4c62585130b4212dc3b987b90f7625a225bc77d100a12b42cc438d94de33ca16cc3a505b212dc1518acf071a17cc09f4629931e264c5aa89728be70d7c1b088a48b7f3c8c33644b785b20d7c1d2880303b203f41c5c927027d0b661b085f283eb191c01284290a02355a053c3a504de2bf405382a31586013c6428b810ece1dec314812702662cca053cafd074a029c027829f116a3212053c95500f2085c57e89a704de1e8c1d282d91ca229541df83d9071608ec2f28d4f0dc21c24342868b014e0094586863b03ea307c4a984b7172e256a25bc5bf1325029e72887a30f02029c25b8e350fb516fe3f38a4715910e2e13783a505b2295472883d90f460e6c07c895503d601e457e89a71696003c018802d009605241c5870908aa16fa1c5c1eb074a052457e89a704de1e8c4c4838b0b7f1274289438b8eee1d8c23784d285b30d7c1b0895503d60e9416c838b15c204fa16cc36106be2d2c4aa81eb03ea2bf44d383a50c522aec20682d9100216fc0a48ae18062003a2dfc12b0b7e1274237863692ab2bf44d387a3074a32145c087790ece1dec1b0835f0c522d2c07e810100fa25545f88bc316960d4c570814918ce33ce2d0851298cf2b5431b4c1f95fa269c4ab4bf18c522bf41d284151787049409884d088db0e941518acf009e3aba0a0c4cd08da38fc212807701421e0c0a4814113e2379c1d1810e938b362458589df183e0894628828d050e06e41ab835900260bbc4e24bb78f8e195c2a087c50d3634ec6468d92973b10a44b84a7d8f0609142118cf293df3b3c5dc498d88ca117c21f498386de36c411889b8924307b40ed807c8bf7260c4908ea50bf51fce68b82230fe5226616183b890eb1e045e147f5863a0c3441847f39c3628da3ccc2e713591d362cf85c88cef114c24a85c90356167a27dc7810fad13763e28465083d1296289855b13e10f2e1e283868383397c41840038f1a13f42bb8003078a0f341e58355038204442528e171bae0dfc2a0853b06d20dac541801d0cee228442b80d10162393a252c05712b10dfe6de81cd0b5908661d382188383070447343738cee1f120e0ca970f1a13f42bb837f1c2e1b846eb84d701da2bec26f84e3038210a412784a3084e145429c837286ff1e3427e805700060f2c1e6857709ae23d40768d2713de2bec26f84e300ea093c2518753084e21bc46b8cdf0dc2186428a837f06e603144de8791023d0dfe29c8ef1113219d43784373899e298c3af8638865f224c44d4285886616aa10cc34b0819070600183cb079a0f142bb84fd0f1a2a642d68dbd0b5619dc0e6848301da2e745094109866e2cfa04fc5391bb5015e02b891500060f144a68003077e027c3cc810911ce255c3348b8f0509042627e878d04321e6400183cb079a0f141df857702123c846de84910a7216bc39081c1129a0dcc19788e686e7015c48a432f8d2623fc1da8ee712521a944a98c9518cd086602b8799013e000c1e283bf0c76086410b891511ce253414282cf8cba255a142c3a7102a0d2c4f68abb1d210866001878d09fa15dc1b9836880af198c02b42058bba182a02bc78d09fa1e643df800307960f341e2857700ae0424142832709220ddc38f85ab0e42137c33b8467094a20bc45c8218821315dc70581cd1a89015e27e8577013e000c1e583cd040a0b3c02b807511ae089c66f8d3508ce0422113c6770de1081627e85770f1a1e6404f87bf00060f2c10282851b760ddc12884df0ea6129c66f822711a21bc43fa84fb1c3a11343a680211065089e1158826843316ac2d781c10a9508162bb837307960f341e28c8b108e21d410c84df09ba03bc1bb820518f20a2c413843703fa16ac2d7875d039a150c69a42199062129c72f420585060cbc1138219104d015e3c684fd0aee000c1b98799013e0f2c1e683c5059e322c02b837f05120a1c077857700ea235c01e88270fe613743a9875719be081434086f08fe715dc26c84370b5616bc0e68bb70a8634d4457867d19dd015e00183cb079a13f42bb878d059e01d446b8799013e1efc1bb84df0ea6129c2528cdf0de211343408056859f15dc27e8f210fe5015e00183cb079a0f142bb84fd131a0a347908c8b108e368c4558875065e29f402b82ce94fb0734532c54b0b591e6600183cd0aee13f43c680ed06e6137c4f7837f094e1e646158da28f3315dc076878d09fa138c213800306e60dfc127809f09be1d4c66f86e10c6618ec1e583cd13de01d446b886f094a1d5c13081fb0f323514794811b13791e6631d86f10cee17e41f1891d0cd2260a1f1c6670cca248204fc0030aee13f43c6809f01da0dcc26f84e306fe1d4c30c8cde813f000c2bb84fd0f1a027c12c864d09120f8c1b9c75b06e6137a1f1c3e306fd12262bb8757091213721f1cebb07c512263a8861719bd027e00183c5077e15dc27e848900ce19141bb809e891315dc27e891511ce25344ab83a70696205477a841511fe06bc00385ad12a614e476c4085902a3b62001cbf10aee13f43c6879914ca)) (q (ReplayFast.packedGroup 6 0x15a42f984d3099a12ac2578515146607840bd802300da01dc0ad402383c205ec36d8023159a04fc1d183a716f62df41b44a9b8916305448a45f38ad200bc212818102fe00242f94a7d9d2a10fa539c7810ad21f646a08a5c8d4b035c06f800f129a296c51d89290d4a29cc4fc8e9f0d2620544ab865d09161e0438c86e11cda0d7c4ad8d5d0bca09cc3d18639085a3a2c539cc9512a51a9606285690466195c5e986930d4a1f6440a895694df195c11985fc947728ec4a64a47891e1c8251dc81703d217fc3b987b50f6e11642b487d90f022c9c46f847d0b92035c57f817c947312ac28a42638c8a1b9c3c68be30eaa262c1be82630fd5265e0db83cd132d28be0de88b0821f12bc255810e8f9f209c3e74a298f063b445834a1b8f522a0c34d86ad06d22d9464685f11b16226a4d4c9210b8919fe255850d099d19f633f867c91ef0f0447b49a7934609741e08ea2855f0d5457d8a35032221244188873104e30a4157499781d2062c2bd8196932700240ad49878956143c5974979834a3a3a4bac71905d60caa3c8cd030f861ab4450408381061e424b4c75d0a361f1a4aac8091ea524b65018b2e924f1d9c68446018d2618143008d330e31243e2b78b2a9207015476c46538ca61d4455b48ad9546038c569489f8f561eb444d485d80260074144435d86ba3ac2336c71b0cda1c6241fc78d0c9a27d2400c8ad10911f3e6458c168e6f198c63a4399992a0e62398c50b1d791196232845f089119b6048832a8c530d7c58c461f8f02134c6e786011819180e2b483b51466036c76b80991b9e01b22ffc81710e917ce0ea815a8b7f28ac5e283968b0735b42758d65113515b6407890f1dfa1722264ccb71aed12de3bf88090ac6290a259c5d10c3a17ac17783ec88f711b437944718a1a34e2236c2f305d60fb2201c61b0806187a203c8270c36187c435840385e2097a1e7caad09720d5c6d9410995ee0424691439d85d201141918ca715710e663bf8ede8727140c21486eb09c22b4445780eb0b050e3e2a987b7095a2c121c6c51318890e2e0f185130aba171a198c0b501da227a17ac8191dfa105216cc50d14110b061218df1053f0ecc71b429b9e1e38cc26742938ab61722120c58b0b9100d601a8e12847714cc29b41a78b12153c2e441538d4a17da09cc4750fb5034e0d78d44809b253c1d287a5020228ec02688a5129e0354026c3a50f4a040451d804d001e0d845788bd504d609bc21780d2809b04041d2804d0a1e0512069c3a5020212cc06980c31922068c298815682670b0c126412982520da2084c2f10971029e6548af70bb2208a02fc331107d012e3738995063e0f1c1e4871f07ea1c6c22f808f0d3234d442e402d809a381a015c3a506be099c11e8bdb18de0bd454d8341034e1d7c5cd82be804f00b402f81270056009c11e829f073a1db4099875f03a5009e015802d00be03e4013800e8063126c2e6402d84760a6c5148b3f0056029c1d28ebf02722d2c1498245006200b4120810902a6038c07e880300fa0aac025824f071e0e4c55d82c11bea1274229845508de166438388050ec20f3a160c13112ea25b44968a3f1c2225cc40a8970853700ac1d2820714ae200c14cc3d71d310a4e09c800e8523167c2e2423b82720a4411d800f014e00ac11e82930cd908ee14880a7085e374c4a78139074a0a64289815301b6003c0f7802b0536029c1d2823b047a19b479188191702126c23d85cc8533029c1d28f10852300ac1d2803102a6029c01582450cda0a44149cdf512b50a46053842f1ba60e9410ccf11129d054e0f78513029104e607c80d502130e945188b3f027d017e01583a50522013c5c083948057042401583a500be11b420a826717020e3c4938ad280bf00ac0848941074a200c1fc80fd145e017c1ca410982122b3a098c5010852192c095c789199100ae015812b04d604c459f8267074a04e46f08a1a827300ac095826b0262099c07c88a482632cfc1d289a9154a050a095c0a705b20e9452a84030546013c4bc8b8117060e5456781270ebe044401580370256256c3b6891a82570fa409589751326140440b8d5f18d504ae3af876d02562cc456a84ce825714040958f11103218a2095cf11102d00ae2898131074a00ac401840301fa099c02fc293071500ae09580a700be04c41d2840d17020f6402785a105460ab4133838f0cda04fc50d80330056012c24e847108de29ca095c05f02620e941a582191702013c15182ad04ce0e3c39b813f100200ac50d405f85b20e941fe8ae9080e029c09884f9022204ac09c80f901fa04cc15182ad049e09ac13385bf0cda01f45fb88150e6e2004007805f0be6054c57b8f11130d054e4818974827304ac09c83a507fa28bc493851307fa0e941ca82d907321db43af8a2f14622ba420380a7026213e409f8ad3006e0134007815315aa2054269899708321124222848b1739054e1d280d3077a054c2698425173211541604153874a034c03e81531682115477c413987fa0b641d283990eda1d7c5178a310256101c3e7838d1e461cc4156804d009e04e403e88df084a134c0078153874a034c06181530ad904ae1fe840705b20e9409582a518de0ab46f9826b009e04cc09c807d17061db471d87cf199a36941c6412b85b20e941fe8131096e04ac1cc839517ce0a64263813e8257) (q (ReplayFast.packedGroup 6 0x35143f5818719dd124e29d8def1bbd12362a08cac87c3122c4578a13112210ac53f84470112005c1f0820288c339d46de8848886733041378e6287e309643cb89f513d2176458f43e7885238643ca8d9f01da096c12e8d6e87c31a845b74345868a24a21d9c3e10ffd0d3637c8f1906990d6e2b28b44869b1af466342fd860e0c0c31842cd916225c215ec8a103f220ca143c2bd05760bf43184285876624a2110c9290f021f5c70a89c080470b0c01142039756107a100c041088e023c090415392c6287421485010cae29fc57b84290cae1e242e8861b05e2088400d8153085214042e887890cae186c2fb843f12f61ac467482cd092503c641580f1106106365308eea82c314344f940b79232374c47040938a1a23aa00dc01b01262732058c04d1ba62462049c201061a006c0e187890cae14145858b09083a106c4b785d1012602dc2308d05032a06342d784330c82186c0588a890d3a22bc4688ef681630884162825f0972058443580af016202ce33e88ae81271e2432b85050ba2077c04980b2816f174432b87890a0a2c2420e8201061a0c74418886d1092006c0e18b0b050a080c42888c50836284c34e8a8904420b1412f882b0c060f142c285af0866186c33e80b1016e0582142c5d10cae1e242828201063a0c3442888c50036070c5858b090c822bdc30e8433069a16bc3f1858484032be400d40b38866186a00dc7890cae006c18685d108fa0fb200dcb090836174432b87890a0a006c30d861d086610d414280b310d602042d881df0402152c45c882f0d3a2a24110825f01020fd46828eaa84031abc56089910442097a059c7890cae141458485d10036186c219861d0166107420d828706b621bc1f3875d040235c20efc1df0b610f9e12984a9016239da1adc5050f12195c2e88b09083602cc00d861b08660a1c21a82850c3a1074101875d04a622bc34e8ea8850f22ac0ff88af0f561ebc2a585b10b5606e44538f26850b0c5c32d42538a42146c2d5420384020d6c12f41ff8a4614742d540438ae634aa00dcb09083a106c32b87890a0a25bc00d822919aa0c5c143865b0c32094c021843d07ce16bc0dc8081108221cc33d401b92de1e242828b090836107400d844f069a06e40e580811946210443985730f621fa41f582330ba219ec164820303fe1d74320851b05090d36584896f07de024e28287890cae0d3422785d107e221b40498ca30fc61f841e285ad0b5e146c219875d0c82080420140938f12195c28285d10aea024c2d685af0a3a146c219875d040219021f8c8d3189e1bca1a6ce23091a077e28c85ae812706541e185af0866100a040c1b90396212200dc96f0a0a2c2420d81df069a1a744b785050f12195c2e88b090836077c1a686810dda02cc20e8a890442020442188ab0a96388c00d809303720fc42d640939c46209c37688511062231443685850b5a16ac1f5843308060d6c53380b50cf90206282886b117a187c2c2884901020c740e5848d1b76024a30fc7890a0a06e46828403086616bc1f8c19507dd0d36457882f07e2234445c831d0de6152c1a68a1283bf0b0c2f486af147e377c49881de81672c2420d85d10cae1e24282842915ee186c5ac82f101662514357899115121cb4110886d080502ce3c486570a0a2bdc2e884290c360bc45ac8b09083625bc30f8cd50165187e457882f1142234445c88a70de6152c6d4899e81671e2432b850515ee1744214861b05e22d64584841d083602cc18e860303f62a2434e882f1142361445c88a714c9180e3c485050852186c1788b590bf626844cc8849104e0d6c253867c8bf71e24214861b05e2100c25c886f094e01d4166c4e103261cf2059c7890cae141457b85d10852186c1788b591612107420d896f07e21a743408a89059a08842fd84b9094e19f405984e08bf726841fa81cb10810fc6457882f1142234445c88a70de6152c1f88e231ad11356491891911c22b8c47c447d85e6281a23ac2ef04bd102e2018497107a21ba1f3c5d10c82186c1788c330de6328c4688575115d0ee664a856309a90e2e67e87c517e61d541188368857f075c78b424d93b2127a0a2c1431caa051209fc023077102661908a84812f036c3c085690716078c28984a515fe2cf4505402380460ed44a640958a1a217a02bc4d314721332011c94d14b628ec3c085690d4a29cc40a802313f21dcc3b48c950f6e302426984f9083200bc0c0817f146607546e181e50812102c4bc8acd0a2a32bc27b8009001a109c2178051049a01b402b85fa80db09b41514057891629f2011ca7314b615a43e6813f004631746e7809708ea31b430384ad02a2003c04a8ae3146601b403c82bf01322dec6058ad312520da44ef884f1232015c49240998f02180c1af862907222f6a04ac7810ad229cc09f80231b9e025c62e847518da0544007897d029e12b430386050f9a2054494851508fa06040368079013202541f385f38f4a18a21f3c69314b60f9c20683ad054e09a44ab848b0c8e29d44ad447d8ad23174539813f08ea31b44be85151b9e12b4303860514b625e43e6881503ca10242058051055a17cc30f847d16f6109c742848b11ce212c48a45f38d261e943d08b7b1d0a192c54d447d8c3e280c27b44758ad231746df413f8f0215a423a847d11be13345198a38804729cc40a86db0f02) (ReplayFast.packedGroup 6 0x162438e4a5786223b12529c1b71425293e6978b1e855f00942848c65149e266c2b9804305e611846de8075104e220c46b82af04b61bc2527c89b14e200942848c65115e237423041f7933615cc0fb4a479d961d0a0e0c23f038128ee28684710b9a10645814a3986960e845d4438b871636c45f988a31b25053e0a781ac946712546414a25869619ac1d08d5105e91cb63c0872c80830ba45728123087201044d649e5955a36ac3f9487789963c3c2128453092a309468c85cc8fe7387c733889e8d4b013449f409b8682090c4d086c913a2026c24f461b8fbe3964352845889671ecc3668eea88f70ad403e42ab8c360aaa046c22d044608dc2e8863f004a0d64538882710f2234c435847b07da0fbc2f5808d10ed11ee77b84750c3902be012863f0fba17446208b21143a0dbc1b48f1b06ae02bc53887f3104e234c429847b0a16348c25986db0c3a289421a83cf07de04846538cb713c9288637c87b90ffa0b0c1df898112750ade2f382b70d2124a63358b9a88e73b3c23943cd92f6182a1a6c3cd12510b0e1a68928805b00b4494428785860a1a160c2c1125104fe161813e80bf017c494429f853e24a21dcc3b9125118b6316892894173c0449449af935e24a2503cb671251280e66b892893f73834494409b813624a24fccc55125127d61618cf690f721ec49449f395b624a2260c4c1125127a6729892893b32c6c49442ff85860bfa19fc33f1251275659c892888df11bc49449d1944224a24dac9b51251206e40d89289213242449449ab969224a24d2ca4f1251218e431892893432b2c494499f93aa24a24c1ce5b125125ee749892892f32f74494496f958a24a24b6cdc9125125ae1618ba092c73004494494b935624a2498cc37125124965e88928923f294c494406180c224a215ac2b512510ace159892885af0b5c49442d585aa24a219ac33512510cce199892880df0b0c03742b7856e24a236ec2c30db91b0e36189288d831b0449446df85861b7a032c06512510ede1db8928867b0cf44944249858609221a8c2c306a10aee16182ba91f3274449442df85be24a2034c06912511b5636a89288daf1b5c49442dd85ba24a2171c2e312510ef616183bc8d7b1af449446cf8d9e24a2366c6cd12511b4e3698928848f091c4944341868224a21a1c34312510ec61d8892891ef03a44eb88f70786328a46fc79d179520fe41f88f2917b2c5c4b848a38d662fcc44f485d86ae260a41fc0cb18691f8628885c688df179c5e742b986aa0da46cb836b043e031c77288a3071509962e585c708de128210ac5e704ca0ae410a41d9874e01ec0ec8ac68d6f143c25589f11e1e003a327c2f105e628d22f7c1951975137642b80d085b70b6c49443f1927a013448b43318dce03a2189c82511921ada185c423001d02ce07681170b62077c45f88bd0a820cc405941d186aa0c2c10d8368828f051c05c814881d30744074811104b21e3441f85d906170d541b489c30456237a0e8c2590c9a1e3469e41c19b7224a207ac50501e9045e79285ae81eb20fc2ec875904b219343c680e90222270c1ae885d104e21646b080f481d3239c1f881d10a12190c12c864d13d220fc4d285cf0bb2341c022864f0616085c08b81c108ee03a470e841911b503a617480e90bde37ac18943f184b2193407689e883a3239c3f081d10c8617a412c864d0f1a3a9c4f4883f134a1d442ec850b04b2341c17480e904b2193418583f10bde0c4c1f58ae487e30114046809115ca112442e8833111e1372189c0751971074612c864d11f227a441f89a51a5e03a43a885d90bae142c0228d070c9e17bc091831303a20fc40108449090a1c5c509853f0f851f863f081c18c9a239c12c8d2f0f1a3a9c4f48d070c9e03a418981c08fc3190c2f488e704fa0dc43c1864f085e085c4ac855b192a1f844b886710956143433f8d431c7630842c38dd9110d24461d684148c87190c4a948f9864a09644d38d2f18f20fc22f7c1150226217466182e9163d045e47382590c9a0d545c88b9f1cba0dac07480e5022a044c08b8cc3051220fc2f78a270f8e0ba472f85d70f8a119c41888cd1a5e1ad2477c85d06ba214a46fc35d1a0121be23e888290bf3b3c1b0877c909f380c494484b9702103a421c321148d1c7618f8b13132a06bc1df85c90c26120438e483d8ab61ecc4098c9911de20f434986cb0d9a1aec49484590b123aa4739483d90261ecc77547af87ea0c243d748358cca1b1c78a4347868e24a23f4c3c70f5227ec5f688a707e90f1e3d48dfd078e0e1a3f0c81319311f465418df90d4e1a5c1e383c914f631845b2851919611f3663489288f6312ac21647af8a721f4448846c98d9224a23cbc96d127e2e4448c473d8f02156c713472d8ab61f6a175c72105d61c6236dc78912d51a963c085651bc50f36335894a832f111c6e0843e831715ec1e68cd1031609540cb468198e6247c76c467d90322ec43a485c90b162a3232dcdc70dee1e842168632847f08fc4944243848624a2320c7471cf6187e24f8f0900f2028430dca5704f5186613a807c8c071aa438d45ef8f123b1a2bac65d16dd14ee2bc85ee8a470fb418e8db1106a21446b688a31db62282047c08f1c41148621485010f1a1d443a98ba5195114762a08bfc89531a8c34a865f0f0e122c02284490bea285c3898e87064e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa459f81eb04ea32143bc877b0c7218d431586ff0ce500a606e83a30092052464280290ece2ca20f9c587125a14da0cec7830ab22aca0c6c14f06d505c629c855d1aea23fa0b5c5d91175053e06280cb15c619fa092c5870fc104262c589f6813b10a457b8657021217ec0738200812f204c04b854f1db21edc04a8a5d15e1025604b88130a9e3b6404a88e70a260e3a04ac09d12b6053c04b881308a6063436681250a9e3b6404a894302d32dec4ee409586aa0f145778dad06d623fc0628095129d053e04b881308a6063436681250a9e3b645a441259026025c2a78ed908a6063434986cd024a25dc4b04125812e204c229818d0d9a1a4c2a78ed90336049404b88130a9e3b640b4816b033a144c0a781f302e1067628984ad08a602f40ce858b110d07ce40980970a9e05a42168453031a1b341df83ef07da06bc18b89150cd209bc319872504820f920a7c097095a1edc3c08ec30f4605a40b5842d1026114c0c686cd0a2621d42a78ed90ef20d846768899001e0ebc06f84d3005e07cc0a783890c6a1c8c31c41f399a633720a7c39504ea01f415f858b029d04960b5809d0a26204c04b854f1db205a421687b708a606343668693095a1e0403b819b033a2bb40b8877919da04920cec5131892042c004873c83373aa44a941718f4623ec5ff416b9026025c2a78ed9071d05a60b5850d012e153c2c387b7096214dc3d288130b8e170c27682bf02d210bc37f82750fb21f5c39987630c6105ae3c080970a9e1edc4098dd0824b24544548952812f204c0b58b430ab605c41848125035e025c473819b12120fd4011419b835e0c243ec88ff11320d041fa8731122d025e092817102d62d0c409855b0fb229ec04b892111320cd2092c09d02d62d0c4098eeb0f4e1dc42ad818d168e12540ce81250b9a1724289850d0ade13942cf86770352066c6768bfe8337256c4a68a9d127505c6409809d12b62d0c2ad8eeb0f4e063424a8a7b024a1e1c3a286e102e227f42e441718dfe0afc578410d833633e433f810c82df30f473f87a10859049640981250ab63b62092c09d12b6204c217864b0ba6116475b86cb092a2d1c3ec819d1a4a19bc3c08eeb0ee604940b78909004605c438682bf0e8a19dc18482a1052a0fb41cb8dc482e3027440989090d961f6424a807b0b3e0a4c0b8847f083205944a9416f902610bc0b5809d0ba6116475b8b470d961f643c08eeb0ee6049424a8d250cde22641a087450e1a01e403d81f2824b143433f8a091a5205bc092829a83e71e040b5809d102621dc28981f30e99174e40984550d7606322ddc8130ac624222b6c49508b105ae0b586bb0f6a2b3a2afc82d06d112ce0f78b928767174c34e85f886070c246d741a792d62dda0cec7670eea1f4a0b5c81308b2157c5a18e2b11fe204c76c888a81470ed457089c2813b1c3c5b387eb0d261b3404e85891926028c341409d8ab60274409856d14b20672051c70f0cae324a04ec7b314e61b2c04e8b670f66204c22c858917c102765b3809d0b12309c3f5409d8f66204c04e849b02d6144c051419d8f661ffc309875f0e4a290a0b5c79f0765028e41e88130f6602742dc8c99093612547398b67033a1b8446f87fb0c261db453984b30d261cd439981a710ea068c03e830311320eac0b5873d1c121e5c48e8e490145067604e849516ce116440987b30b72326424d8e7310ea29cc2598887095a1a4c39287350e66184c0d1807d060622641d5816b0e7a382448e86430147272c4a1409d96ce1ecc409819d0ffe184c3b68701013a01f405185bb03322d1c0d3c53708b1028e4098292813b204c14987b3033a204c3ff86130e021e7c3af8e730b760afc49080a3013a326452188ff107a1b3439183ab055638bc48e419d96ce204c30d819d00f2204c5b386cb0d9a11640d382bf0f66226443a419d96ce1ecc40988750ab629cc28985c90d9606740f98169110e11625b3c6bb0fd71ecc539437f86a6277a19bc3a7066e103207ac18b01ea0dfc3f18b9e86ff0dfc73a86ef0ea211f43f54b49927a2a844b0491d92262a8448e4b45885233225a0c0f902892cf65468f2296732a844894185830a0df2593cf1312b52c6e0018918963314944ab4b0d8b9e17446764b0b99ce256212ac0250bde09546a241e383c623fa0a3c04f028e391a584ce2912312c167148972960711f40ca866c960314e42a284cd01b7036c47f4afd93de23fa1d8c3b111fd048e0e38d1502451f3664a87cc84a3086c12889bd19562bea39ccce11aca1ce2578c88b11fd1ec671c87b116012b8e2ae88fe954b24840a48143009e2a92570c0cb11fd2b6e1db8c950ad21f32138c27105662f6a0c4c18903991216242871e95a713f472648f78f1a23da087c3b911fd014e0298077021d07a60f488fe94c30a142ff88170ab6298436b87d88e37193c38d82e705d228d2300c419187e1802568c21305fd2b3e40b8eea95972ab45fa838a8f831f045db4a69948229a2564ca830f521f9c78185191d712b160da8c129587270c12c88ee9537122c2828448951f3bb45094a85800a034253fc31f1b2129f63758cb108ba2a3a0e7c1cf0a47315c418430d861a1fd462b852294f7156c4814a7390123baa532c6c915e91bc626b842c80eb1ea43c383c716ca0f246b480750a32235c37887e494b701d4638471d8d26) (ReplayFast.packedGroup 6 0xfba00ac17110c22ab402d87830bd2197400a858b078e0dac0c68369019a085c21e897b104607ec0fe8915129e32a456f417190c223fc556805b0bd2145c0b881f905da19742c583c706d60da40668823087b0c7c62d8b12878f35943aa8a770f8a0c2e3538cb085db016c43088ff02e2178428b878312ae01d45af836b06de1d5410b87c50d26119c30585490cd622dc5e3891482e312b428b8171004a016c3c1815d17721434176895700ea2d7c1b5836f0eaa085c3e2833508ce32c433c894e85db057425685170f06359418586a719622d9453b82ed12b50c2e256878315061f144ad875505db162465e8b0702a20c2a0b2c58912b5016e1e3895300b60fa4292895702ca02544ac4165878e254c2848e77019a072455683ef0466222c1768ca7032a16bc32b843d02c9113e3d281070b1e13c21e3c95300b6113c1e38958889f254c02d89591116254c02d844d12b623fc2dd8957174611741b4875906ae0d6465a8e4110561892226c8ff07d225643c08569076e3c7460e43c782221ecc010411b814e0f1c08d83c9135900864738455089a113c22f844d0d9a255c3498651155a2f5c1f783f5062a25fc0ca80210a123512010c0210edd117e0e481bb004223fa22ac8e7089a1b344ab869312b611543288bd708bb2ab4614862500e601c44bf445591ce1134227c6d312a511364fd88ff089a29cc71e895a889b032c2848de488831e042b289ae86cb20244ad430d819e03244dc42cb8f06115459142c98cca177c37b863085632124439867b0592210422682b085930b2c16486ab10810bb61b4835714e2209c42287f507ea0fb40e5808105da11a2161c5d91821099e1bd82e70101089e7328d651b2e3414547421d93b60b7a0e7c31711f9052e3498204825304a41b74131868219a4016411b8f521e1c56487c6822b1ea43e287c708ce04541e48c4f108e023462b88b311920fd40a581bb0a9104563d487870f8e0fbc5648aef036a073a053c3c7196e2f1c5208c4f07dd012e322804a813b20344ad4075819623fc06380cd12ae0094088814f0aba2fe421680a7038a046c0898075022a08741b28227105607f4133809d02621eb44b44131905607ec0fe8dff0f5604c44dd409d978e117c04e42678222053c5fc8bc7019623fc2ae87c50f961eb43d58cb108ba0272113c11117f2016c11387c50f96227c231845d0c961122113c8cd116e052c113889f0a921f1a113c64b08c9052e225814a843b016c1b48d7d0eaa29dc45b88cd0f8a119c2a4814b889e1ad208aca6516c6085c4ad8d7d189e0e1a03ac0a7038a255c0a7842d022a2d8c4ad8075150504560da8115061a0fb208ac0cb0222053c5fc8113036a0714012864b039e0bbc5a2894e814f00940888957029e2fe421683f507de0ba40538121011202341e4819512b608745b140af858e0da2053c3ef02220fa44ab814f17f20fd41748309019623fc0628191022a023403f8cb7063a024436480a70832108c02880af029619ac121891f054e182c1d5826b04ce1ddc666807c829724642148440815f267c48a40a79036245204ec6c9018e03344498d7d105629c410b81fb15ea029c5068419145102362918c1280b72794285808d06d6016c570408d8fba339c3aa875906ae0d5453b8ab70f8a255c34986ad011a0dbc0658cb10a2e146404e895b015e20343cd86fd14061d1424a8e2d08b20b0c5bd409d804a0dbc06687c5156e0f1c78187e50792132401283c706de03345568dab1aee234c520822707ea0224090809d150d02363aa87c514ee0d5c3ee8ce7155a08b411b83651b56230c28b8519011a256c1e38f0314d2313a046c7550f8a1a4c55b895706aa1f7467387df101a02343cd86fd1442280c2b6874480b700943ee8ce7155a05741b48cff00b61d443d68e6b0f9632c423186570bed016e3ee87c70f8a1ab42f88d8b196100863ef880910c500563d68025156e254c55687c50d261aa42c58015019a00842c6805b08da0bbc43d8c110eb21764411836880431eb401287c7002a033428d8cb507da0fbc18a81b5148235dc6be8a71196500563d68ab70a16162c3e286a9155a0dac1b7835710460054010814b07da1c5438b8448829700943d68ab712a61f14354836b0eb21a4c2c6805b08da0bbc608887a80b716346cb87ad156e254c285858b0f8a1aa434987c70a32146c65a844b00b6270c21c8ab90fa221ea02dcaad004a32d406685c30eb20d5c1aa83cf16a6222420f8d77106606d40c88ca7112a0fd426f87150e261c5c02d814a8b8700943ae836903fa208a2c6c9150b170c9432f8c7b18fe2f1c52082ef1479155e2c6895a89cb0d2c40c84b2898f1dd459240238196008c47f429190120a42125c24b05b6356c171424d849a1cfa258c4ad0a2615342674181830223fa23fcb8107f2126c3a44453849e3a321f2c55312050bd63608a068213041425585330a5a030c2638a1e820720643c18a51084608142ee86ff0dee3bf463684ad0a9a19f424d872f00fa162c2e385130a1a131c21681090f4612645a781030a66030a084c7f7075a1da408482f4875f0bdc5238276841b08343484389984233644c7433593622bd215fc0fb02890a864b9800312910a6e2ab88fe852b365c75c8a8280eb0e1c359869f00e90a4e3d48cde8483155447f42019a1a3baa014c7a3004e)) (q (ReplayFast.packedGroup 6 0x16420d846a84eb09d415d46ff902a1a0437f89528d03025c64a86810d8a19940e286f704991bfe0038815076a344a37ec3a703c2105a37cc3a10696361a378c06911f11af64b2809712cd05f6255850d0aae2cba09cc06102f900ce017817f006610943c081388d3b01840c046838a26036c57184ce8cfb1994126467b803e004c17a4679856e189c237467781b6379a281c4290a061112339c6930d52090c305466f8a9a288a32fc0d701be003a321c241144518ce06d8ae30999178e1018a130076007c61745518a7228bc2b444f392fa166a0d4c4f30352166a21cc5e30b12165431c85570859021e58f8aa30872021a0ebc5c717ca075c03e41e783ce15442e446258d7a282a30ec52300f905760ae8898877b05741de406f82ba01ba035c15d00d5055e0ae815682ab05740aa415982ba05620bbc17711fd05f60be88fe82f305e447f417f82fe23fa0bdc17b11fd0ede1db88fe83af075c47f41e783ce23fa2b1c56311fd15862b088fe8aa3154447f41d583aa23fa030c06111fd05ce0b988fe80cb019447f40d981b223fa06fc0df11fd05b60b688fe82eb05d447f41e583ca23fa0f0c1e111fd15a62b488fe876b0ed447f40d781ae23fa034c06911fd159e2b388fe829b053447f415182a223fa30dc7df103d16863ef85a08c271f7c40e45fb8fbe1ef22cdc7df0b3516763ef859c8ba71f7c38545c38fbe1c322ddc7df0e11167e3ef859e8b2f20144ad45958ff6256a2c9c7ff12b516463fe895a8b1f184c4ad458d8b22256a2c5c81112b51626381895a8adb16544ad43dd87ba256a1edc3db12b50f7e1ef895a8abb164c4ad45558b2e256a2a4c70512b50f661ec895a8a471c044ad44e98df2256a26dc6fd12b513263fc895a896f1fc44ad44a9901e256a252c80712b51256405895a89131e6c4ad447f8f76256a236c7b912b511a63ce895a88c31e7c4ad445f8f5e025a22ecc6508c1115628584a887271e541c9418b8f26062a226c787143508e61aa8238839f00540e7443d8a021e12148c2910b9904261b0810888671e1c3f242e1802a0b821e6c01512990f1e3b68b4c80b7002402d43b987fa11fa1cec02714490e2632f8e7086eb01c421942c1867a0b021b9c78b0cf10d6e3c78488869b1e54691432d8a123162191c4af13550bde3c48c108403325410042f58cba2a6a176c3a515490b162ee8834853308fc1e64221850a0882147c78b125d09c61a2895683fb1ea43f341d18e9e0dd20e4c50b15c907163bf8a4883771e041ad41b5847e09c2015c66b005506361a089d082e3009c6a841678bbe0bd20a5c5e90711046e364834c822b325442740f787460a62053c7810949026e3d188f0812b1dfc766408d850a225a03ac28f05ed01c602686f11c71016e06a8b4080970da43e582170295010601281d0802b01d400a895700b60fa404a80711206072429c856907ea23fc0658167058a0dba00ac05b00820054025865f064a285463f88ff00ea0ee4628822518ed005600a805b132a026a025c04100b61e0c05381bb11fe023403a80f7029e245402d8c95129e04544ad8dc500961ec208ac0410aba016c4048955096e3a7438e845881ef016c01280a700ea32540468bf5036a32d41b5875906ae2dec48a8d770f620bcc1778c10814f005402d8b13013701c44ac408d80b601c403ac01512b101c60888c95004101062858de50a16273c1df8c8f062a07247778cb50e1e005402d83e9019623fc2268adb104222c432e848b1a8a077c2b781950c26212437088ab0e32119c2a54015802a273c6cb8c8f05d2010465a8738808300542858aad1b2e3794066838b018a360c47f87bf00b61e0c2f4811107d2255c36480410c7601d43268071042e208c3068b9b0c1607e42118c6d0ee21ddc0078b750aaa288c0a8809b0a2a14dc2c9881c80e3010403a864d002a142c55681c91b2e3794066838b191e273c174805b0bd235f4590836910f2220428f875506ae0cb43e2882700e2022475c885907a6048414980f680eb010431d805b002a142c55681c91b2e3794066838b12ae1b240628d8311fe323c4e787830222267c53285dd14a2085c123823f169635f41b48ecf0a3e188c1a985390cea27bc0468c6c8083016c00a850b155a07246cb8de5019a0e2c4ab86c9018a360c47f8c8f139e1e0c08880411afa0da428f862306a614e433a8075133e299433285dd048e08fc5918a511d9e003c4f78459011b14540a887a10186042427487f680eb00942858aad002a07246f280cd00820da41ab882710d6016c2f48d970716273c6478d7d0a3e1d543e28eb90eb22c84174861d04be029c1ce404192ae00542858aad1b2e3794066838b00b61e0c10b8a6500821d442ec85d71056364a020c015004a142c55681c91b2e3794066838b00b61e0c4ab821714ca323c4e785e900820c8c048872b104616c40fd861d1d721f8c3e287ab09b5010600a80250a162ab46cb8de5019a0e2c02d878312ae085c5328c8f139e0ba42f4808d02360f0c6538283079e136c30e87ab06e50056012805b0f0617a400a895700ea0dac1b789c30eaa1d6410b83350c9601041fa83ed038a06d423e811515710106012805b0f06005403a836b0eaa255c1b78217066a192c3e28759058e17ac02081c515890106285805b0f06005403a836b0eaa1f141b782c70082) (ReplayFast.packedGroup 6 0x18409c8e450301201e1d388e6896b11fc2a684ad0cde12d40aa8536828f0e9c0a347858f0a25623fdc0e302f91e160bc858b12a6203c35788070ff6244c1ec823319e2255c3c2858f1512136a3c2c58d151a2f5c31d863f0f09201e403880e902322f44a3480f901e24521a3c49b068d203e0bc87c904e205e42c5880d07b2202e4058952901b09e44a94347868e189422c4279845a2dda07bc0fd01ee09e41af8c0e9017001c404c1e90762104a403cdb712a520161ee8a8d03d91ffe244846d0b12164221cc5591a5107b60f7858b07ba1c2424d81ed0aae10e23f8c58b03de0e8c1ec83bd08210d46244870906a11ef62c681ac821b14342ab817d021a171a3ddc345177d1c1e236870687bf0e8c3bc417992a625340bc8ad906ca025c77589570d260f7c3dd831f0f7a27fc47347bd812e255c2ad8513063e194458981af187617323ddcad90042153e56c854e87bf025c4ab8ad906ca21d429283b682f3253400a88e702f21ef44a987bb1292001c1d2851301b62b8c176892707bd1eee28989530ca6255c67587ba8ca7194c55b8b8d08321d5429c89b309991ef64ac89530fe21ef218cc4db0cd21d1a0f6c1ed06310f7e23083de8ffb1fe44ab47fb9542254a3fcc6a10ca233c41118a3687bf09ac1ef478b804a0d5458b878b01da0efc127858f1a5a3b223f8c9c30fe22c840648c291ada1f7444d47f59ada0c323f8c54717f505e64458178835711b427481aa8fd713a42c685b30c491f7e3b981aa82f305e43ef8917002a23823f0c42d04191f7e4a68953027b1964116801502791f2632a895282f3078c3e4809d15c6036c28986330b8e34a4017842502f2002457f47c98f921f464ab852512a51f2648a89530f7a1f2432c8111045a1f443dd89568fa30c9472147c992ce2b641b283b710e91ef64a985130c6610643dd865312ad1eee289863301b62b8c0f1809d1a52171c01784250b1a05944c98178898f1b840d541dd9cf61ce2085c3d90b160e84013846103ba3bf41358a31072e131c1b087030aae042a297c3bd0a5d057e18b83f518a2057c5b547b988c2162c0f483d9074210541a588030b1a164c2c786158eea11b430a8a2a8f670d2c33487858b161e1214ac7a905260a543e347af88220f744a547ad867a0e84206438f83d20ec4571851301b60e3a3cfc04705e9153e1b2855b0a26029c77586c30dae116425681650a6e171c0ed8154824b153c0f781248f3b1edc718479b82ca1c0a3ccca8d1aa910e621c85cc8f2f13242e4409f8b92027c3a247958ace01a40c047938c8a1b9c301478b8f1a2fa23c2c4db0e8e39ec24d87388ef327e40ea81e51296212a3b7c1e500f91d8e0f88d1c8ebf0d2438443df87be0e5a13fc27f146a1e641f6474f89fa338a3a6c3d908c216423a1c4bd08461264485473f8bbe08fc503885f1a1d1cf642486ab0d3222ba39cc4890e121b3638086cc8e6b14141fa8d450e5626b202cc48300b11cce2ab85928e5f136c2c84723802a257238ec04505e90836244858908da083431c47178bba122410286dd0b1211b431781ab08591c5606f8a4b03010d3e1a784a908291b7e4ef892286a31b342c884150a920d42366c4db09521642343c3d90b16105206cc06501b206022dec8f512e62cc44c3459f8a1e25ca23ccae30a1a07a45de818085a70b4c4ac438f88f218ca169c953000e167c34389570b7a08cc02a801511ce1e042b480db1bce10b436688a90fa61a4c5a18ea9071e2ddc16989148d9b005447387731812134c20c8b77143a0b4c62689148b7b015436685bd0f023442343c78107d21c3c292861b000e15a41db8c1c8b3f0054473809712ae254c29280070a26156c3c0859f0ee61a0a2dec007076d167e3c080db076e25f44ea4527802a239a270c7b50d861cb2253c9cd07da025c18f895688f300bc0c04049804e012221cc2290b961d14293859f099101260f78ead00922cf221ac09712b11076513894885130e8c07b8b3c846b08a43a085bd0e8508a604b854d013e1c3c0a5898513061a4c4bb409f813e054e0a9870f171215340a54153812e027423c86930a9a054c3318b8908b2260c4c286870d0a08a40d589730f1614044e5848908721654127856f051227242fe843516a106ae2ab84690b29054e2a68983012e1a4c29c81530f9626120a9c09708f21b7c33a86870d0a08d40a9809d083a06ac24489170b220f6459c441d8a72192c34982330f9108d604e8693012e1c3c49181ab085e17443c4871312e6140457b8429069a2a240fd82f10de608d4469886d1056097c2538f0c82a7025c23c86df0d0a1a1c33a809d0d261c3c5c48923035610bc2e887890e2625cc2808af702a610a41a68a8903f6107420d82f10de633a446984e110da20ac077825e8e27155c23481608e1b03a4472470b924603a44a442ab860e170c155804f0e130f741ed807c835719a424485950b2216cc0d58ec08a5702743808b2708b1055e04e815682eb19a413782a482af11842ca4049903214bc0f783d917020f5c24d85cb0a4e167c740893702ea12fc28981ef10320f645c083d7093601240ab85cb0b3e14ac5758a55155610bc139800e8e0b2e041ea83f90936170c3a3470388c20f642c9470188fe1ac623684588bcb1e0415d8e6f0fa9150e005836288d717945e042bb8f02347a02cc6b10a86))) (q (q (ReplayFast.packedGroup 6 0x286254816907ba1c241fd83f9118e02843a2406d8a1e074c59981d90292200c0368b3e83bb07543b7413389b612a40ea81e5151a077200fc133003d0d3e32b8952826704cc00386ff0fa10d2656c849502eb0ed40ba431589520ef40b442bb8eea11fc574859885371c240ea8410834f103c20b81e50e1104ce4a98133034d09fe5d38a671091069e62089588267001c4a98133034d07ae6c088e6834f0fa411988e70337008c1b7416984fe103c76984108267001c4a9813302d225144ac41698c7e05a437a892282d3009c0b4413392a63844099895304fa2b640038495085e17440d3874d028e1b841a68dd312e1051e56c8495057504ce4a9800712ae2b6424a8aa102660aec4894133811a001c4ab8ad9092a009c1d3834b0f0206ec0cd86930f3a1f4c22c84e90e8a127c050807703d62aec0a3829b0265051e06a80dd098a12fc00781470bce11a4535877c8267001c56c81bb06960e9c01384950bca0c541ee870907b60fec02788c700120034099827b05450c5656c849513da2aec30e859085ff0cec20a42bb84ce1d3214dc76b118e1a4400682fe84ff0f743cc870884cf148c0f8c3a307b2118459f834f01ee01f20bac56909f5051e01381eb028d00ce2348ad9092a0d24401870902e9006e0f083a7092a0ed4208875f0df9001e4a980070a4a023400d89530066001c0f8896712ae006c019800715b212940ae82ba83e31abc70241758aaa164a00dc033000e02344a98b111616255c04689530066001c2528ad9094e0efc00d845680672534293800712a62c6401987810ad2036c4a98ad9000e12943e986930d961aec6df841914dd02b600a88e4806b321c4c84033800e007e5858952800f254c056801f000e255c2528ad90f020a6a00fc953000e2534056801f12a619440198ad9004100ce4a983b715b21efc3c085690882036c33b87db0d261b0c6df84190bee173c2e8848902ea0e9413789890066109401785490e2a2ad401a41758f020edc56c85690fb61b0c349844112a6036c22c84ad157a10642fb81f1006610940a88542815b253400a8959129a007c0468953062a195c05688e681a306544d640ad815a1f042828e230d5a1a6c4ab87c714ee1d441b48e41042e17d406887f3068209f441d849712760e94026842902e903466cb8d0504fe0f0450940ad91ce38143e58abf0bee1064580850f0fba00943e2875506d61d4c56082370a82377c282827d1136228442a888504ce034405686a509be16942bc83f507de0ba41e942678f1a377c22888d7105e230444d886d10aa22bc56089c304460d546c68d05157e08dc068898104ce0d741748ef70e6a09841a6858484cf0fac1334315929a023400f895311ce1944350827d171a33c43e286530a8208dc44f84f90a1e20ec2ba848b1dda0c5438c8047193a12cc6a686a48967122c350872106520c543508ddf1cca1f7460388af01020fba0e6c9750e4106161aa871b039a061c0c2401f803e245215dc7810faa0aec64b43bb8cb235cc6bd8c88803f25341dd8317011a2be400f445789121cba00fc9530776007c56c87810ad23c1c4ab84a511510eee00f894d12a6001c56c80210f02254c1db856908821f6c34986c301b608b432c85fd083236fa14dc3b70faa1f5c14d8934872b14147254347808a297c39b401f879a24544a6801f068d0df63bb84ab13110d1e47a808d12a6009411686590776141472089d306de3754094875b14e2031420c81c315f22734188851f088614e429d859f0999007e04689530cb208b4560869b0d5a274c1b78dd51b2e0d6453b801f1142151426e41f18b9e1744244877c82f30e5c70783948177268c509408d811a05e44a980bb000e0ed205dc08d02f2162c56c8874811b05e42c58785011a027e1ec83a102161a1c1a588030b1a163c30a8702811b254c04f8949154202340bc87850b160cf4405408d92a605e43c2809f0176222c2c587090ec62524550808c8177027c4a4895302f21e141d388f501762dcc0f8429d88d21cca0f8c58b1542075e19e8808817705e41df809f0f0a0d541d388f50f1a2c5c4b987fb06f9027e4a981790f0a02ec4ab809f03ae05e42c5834b1015079e217871317f1075e357880e8177027c3c2817912a61fe405d4139861204e205dc6510b1602ec184833d0273200c2c6858f0dc2180a05dc5711011027e40f834702f21c240f8878507ba200c2c58953017615c44ab849b013e17240f384e90ac2116205dc34702f21c240f8878507ba200c1ed83d90b160ec403084570176126c0d585c9045223e205dc1790b161e141ec83dd0e120f6c1a3845708d20ec43b1806103e2200c4a989570ca21a840eb829d090216e438c813903021b8405d8caf0b290a7603085c90152158414e82e305b61a2436c41d783ae172c29c84810f861c643d384c688af0ec440184b303e20efc22b849b15c6172222bc0610762200c4a989570d42239c27a87c30a7204e40c080bb02b6115c78288f8868f05e438487850b16201c3b1881d077a0d1a27ac75509ea24ea264c1f110410d1e40e84c902ca05e44a983470ff920862898146868f0f74384858b068d207e6758952903b05e4384858b0f0a201c3b1895307621abc2b88957101f3aa43d9480782f20f643c28807101e204e5bd8c9a901f254c0bc83f707b21c240f8816915c6) (ReplayFast.packedGroup 6 0x13dc01b8065020e0cfc007415b8ba2390204dc009005e092c1a78957122a056c04d82708497001c541817782261f044a9415b800e044c284805907620e843bc85a10df228e45c08405018a1a72036c11300b2001c2b9899b0b5a0efc0d787ac805f256413f893a801b254c00381130f52016454c8d030d5a0aba004c39b11ce00bc02c83b10226001c0b481e10746009c06d85a1068a10341ea8b8107ae01840c081770482056c004800d049500be473802f11ce01b4003878f00b20ec408981e101b6203449d800304fe0d544918973074e258c28783bf175901b61cd806d11ce01641d88113000e05a40f083a3004e036c2d08345081a0f545c083d700c206040bb8241159a056c1b38ddd12d901b6036839b91ce00be3c0856900b20ec40f080db030200bc55e838189a61dcc4ea432f8226122c2828953088e0bd4215841b065d01b6473880d1276036c0f080590226001c001838109aa25cc1d381490a1e12ac2d08ac716b601b21c0c0070f52044c5db8952869f001c750895284e3159c1208458827b1b84505413180b2001c4a985d10dce268c33641138226254c098888b027904c64a6888b026209c2078ce8d029a1862077c0ef01e109c64a98113069e2b5c1c083b311ce2b8c02c827103d20ec40898957073620640628809030201845c043b392a6044c1a7827d15ae01641c0827103d20ec41d6893b16f6105c2068b1d10320efc06288f308f220421c6c35706190e063e48112869f0e344738953022608b402c834f142e0c241cd80c501962b8c1d881e903020e04030898f17022064404439b92a608b41b689530cb208b43ac8059142e1cdc0e48e4105ce29c475a438d92a6044c116800711ce01641a7888b15c60ec40f4836f018a06040bd8479070200bc03080bd12e618dc5c0863d08a61cda1a7c113111607a4178838112b10bc64a980c5163a24ea093c0d501f20e32089c127069e254c1788112869f049c4a982f1069d0e3e5418006870301641db84e10ab606043ca802f1b7d0d3e02c832d94c2256218cc767124e3bec69c42f1972e001a14dc953000e1e1c32886a10f5201642e886e71bf22c0c630427987421e8c3d6826f14220f541eb8b810876018406b8180826301641c74127922a049c09880071e3e24ea098c127053609e409141278632013426b83a500b2144c14d89570682048c4a9842d161a253417886690f46116c13781311526018c45a839b024e11ca178c3a5009a04440038953087a33ac57b834d05e21f8c5264279800e254c13c893c86330a6c15dc3cd11cd0a6e4ab8123053620641d38059000e0d040f78415077e009428987a90f8e14e45e685c68537048c4ab88e700b20aec14d893a8577001c3c3881900b22dcc57181d703d20efc5ab8dad0ade171c286894e85373c2c44583b084ff001c4a9827986aa1132130c6e103f908ce29481a9835213b20f5c56f086504664248831104e21b41308ea680b3254c2928058806300c46ac405980b204640f5895280b3254c0038a3f00b2001c16986bd023208cc4ab8097103214bc04b841d124508ce4ab820f89ca025c1de41cd85c223d2099c2e111cd016608c800712a608cc3c3834f0a0a0164273836906de0e041d9875506ae033c44d88270ae614f422e4119800e046451f8952824710d44ab41218f0e0d541288c2b0f9d046608c895702261bfc4ac411992a6255c119811315121a4c4ac83b5102a15a43ec4113800e0b4c4a640b3915e322a046c0d7001d020e234847f0aba164a00fc1b7038e16a40e640078232001c0918d830119001e08c89530246007c003808d010602cc1168cf10782255a059c3c112ae02cc1ec8509076224543d68cf1035e07540f2821700fa083c5ca805e81670f04059895681070234091811912a6007c00380830caa001c0998953011a048c08c8007003e020c059c3e9004a1424350865112762dec38d8cff17ae088c05985ef036e3512059c66d0226071c2488d1501660482089cb1f04fd020e088808304fa08b41d68113035e07540f2840900fa255c1ec84610a12148c3a68775068d044e13883d907620aec20940838a12255c2548083035e07540f283ff00fa148c2c7856f0b5e1204089813387422452089c1e503aa01f4291834509521d14367862507fe163c088893b075a1164099855d08621e2c4a74083868a12a41d88413077e0f64384891512762dec03f8061154633fc50083190cae12040898082834f0ec40d383430536252a099c66902650466091801f000e02344a9832d04f208b4623811911cd0f061d884a9068a069a08cc3b1045a19640f081190d423b842fc85390eb20db4062818100c215d43848adc82330ec408c82bb8952255a13cc8e712a60cb400383a304f1099e0f8826700f61d3415d858e865b222c196435d8a461d02196c01f000e02341ae832d0952239c48a81e10762258c06d87090f2a1274030895086bb239c00383a712290cb61d88119034e0cf44704119834e07843d740e58e121042041c50906aa33fc4de832d01ca047c57d8aa30a0e0bbc04140e5844603b40728c29104e22fc448811708560464223422183f2003a096c5ef1a89048e1108958822714240628113025a060208ec11d01ca2c7c41581230922077c6314221803e001c0e9c49515b208820b4c3b107bd05261d8833d0df9)) (q (ReplayFast.packedGroup 6 0x137422b841107f20cf42298375076209040a8817b03aa0794028807d04da0a9a2b9c1790a3615c610b8b76800b366400245618e8600122a4c6730009150e34080048a7b3bcc002402f805e178a042c085000914ee39f8004821f043c0024295805e0a52299c67d00090cd619a800485970b2c002419d833a0012100c2010009059e0b3800487cb0f94002452f8be60012081c1030009052e0a580048a5339f400242c985920012038c0710009012e02580048a4f398400245258c02001228fc9290009146e53280048a2f1ec40024507946600121cec39d000906d60da8004848f091c00242438486001227dc6d3000913e64d28004832f00bc0cb411b8236001227ac87b000913965038004858b0b1400244e193420012189c02f06250a6614c8004847f08fc0024115822a001226fc7cd000913764f9800489b3267c00244c792060012160c2c1000913063148004805700ac002429f853e00121ccc3990009080e01782028967325400244a78c5a00121f1c3e3000912460178eb888f316dc0024477805e176a102c205000911ce6f9800488bb2a540024239805e08e204ac0950009116e5d9800488af199c002445595be0012229c5dd000911466e68004889b2a7c002443b898200120e2c1c5000910d6017887c8863342c002442b8cca00120e0c1c10009109648680048847372c002442195ea001220fcb4f000910764bd8004883700bc5ef418d831a001220bcca1000910464da80048813206c002440596da0012191c3230009100e476800487ff18ac00243fb8eca00121fccc6d00090fae23b800487bf25e400243db92de00121eace3b00090f4e7128004879b365400243bb9a1e00121d9cc7300090ebe62e8004873700bc467438f9a1a00121c1cbe700090e0646d800486eb2abc002436d923e00121b3c6b900090d3e3608004867f1afc002432f8c1e0012178c605000908f611e8004848b091400242e7805e1ad2169c02f083d0afe3638004855f1b54002429b8da2001213fc421000909e6303800484ef108c00242718c120012137c60b0009092e30880048477183400242378bc20012117c5df000908b63648004844719ac00241f78d8a00120e6c77f000906964e3800482f31e0c0024177834a166a0adcead129504c623785bb0c7103e600287a30bba1e0c33282cb0d9210b45038b4f09322aa406a80f9143214cc22c40f18b1611fc3cd4057800a1e0c02b40bd800a1e0c33f83b103d205ec0c080bd00ca01845c08d47001e0d84078411f800a0e841ba411d8a1e0afa08cc005091217743c186650d92136c53282cb075e18c2089c0050bba199c55787830d0603643b68ecf085a09a468540d9800a143c1d380db03c207640a18ac7100603ec1368e68813700140f785130f06036c1d88ae302f603644f88aff02821712036c0050f0611fc0b2854d095a08ea01cc0050bba1e0c01c4067800a12242ee866505962aa4295405b800a206433286c9068a040c3a04059800a177433282cb0912136c25487390e0218c4317859500f209dc216855d0b6d00e630784210e2d00be2f48004801b009c1d1850f0202016c1b383828013375c4ac40079bae0732002c88b000a044c02c800700121efc1db85690f020b4c49580550c3500260068005071e0022006c0050012001c0bb8b648013001c1698966800b0024006800712a6044c00280590ad224c45d18957045a1154036400d8012001c02c803902260014017878712a614242b4893117461e041d883e9001a174437386db013615dc545806719be136429d847d0f4e2cd4336409b800e044c4a787a5013602d63498d5c81371e044a980070fb624543ba87a707422bcc2df400d800a1e0402c83b10ad2307401c800902221e8c04d84d7122a0cf41d0826f04f21014006409b800a016401c809b0d861b5c349802f000e044c2b489311746122c38c872100da1b941848217122a11641d0826f0a2e0a8c01b832e81371e042b483b10fb624543ba87b50f6e0cf41d08a2b08b20f54378403992a600e432c800500b20ec42b4878101360eec1788d7308320e0204dc00500b215a449880090072001c4a9811308aa255a01cc005005e00e405a80070f0e254c00481130ca20fa4036809b044608dc0e381b712761c6c0988118816b001c3c389530012044c28480050f0215a402c83b10d261a8c34a87db162a2dec3d3843319fe2ab446e403992a600240898005005e19441f480590072007c04dc00712a600240898005005e19441f4806d1276265c0988953046e088c0038787022614243288059132e1c6c08e81190cda031c24888270b5e21ac3f18dfa80db2f5c4a94039800a1e042b480070f0e254c00481130a1200bc3df805907621a4c23386950fb622743d385730a36010c73a871103be071c0db8b7b106233fc3ae85d50be21fb2017c05912ae15a4498400d881a07540bc400592b2001c3d48009022614243c38953005e0dc41f480050cb208b44148cf100da1f0c6818c651b3a003435681f7142600e4173822e80db254c32c822d02ee2f5a002c02f013624544a98007022600243d483e906e2092c3e186ad0d26340c02c85d10f0e18fc14d8957068a14241d883a100da363c3c8889b115e253c438845d09561e942b7815b001a29c40558005018e1d741b68403016a085c213811f05c6) (q (ReplayFast.packedGroup 6 0x21d4775829b067e00544a683b508b205940368593110e068c0fc40218a0a04ec4728355010e23844ef84b303a60084474408791ca12240bc815111e6122c32e8b21042e021a09dc505027605f40c5802314f1062e244817900460dbc10b848b0cba021a011c015004505f64ab8151894a150a09dc4f90232255c00a8551035500e601c8958821f2784043c45708a6021a056c48908a6263c25484db08560b14380824d0b2a18bc0a5855d0859025625484db094e016201dc1510076043c4738095012e239c0568223105a244c68d8946815b239c2ad84b302f2115c2128455067e0fe409d817d015a008c601417d885a05f41bc83c5031505f62598723014617fa09dc4ad0a1a07ca01dc03b02a2043c259817908a604ec47288e1000623ac1bf8e8a827705440878223127500ee0a8810f0076085c0c78095842e2e3c056819a8077115c282815102f2114c04a842504de255c01d88e500061974245817d11d500ee0a8842502f2115c229826f0d26106404a89570a0a1e1c08780150046197424582f506d63294175803b0eaa0d5c09d8d76844700540c5c023138505f63d08524821f13ec259810f02fa085c0c5818f964223920c5c4f9096600840c58913127a2b9c2b48114831726f40d580cb0ad105f627d84b302fa043e473810f159e25346e28aee82fb114c27d817904961064137863b012a13e4282817d11ca244c38e894682fb12cc27c84190042000c0d585390ad205f40c588e111e6122c0c78c7d120d06ae08a894c82fb14e426184bd0ad2032c0de82cd0f422d72086c663008a111201cc7bf0ae200e2033c22312ad012e22982cb013a019c29581ab085900e6025806502fa02b449e810d0072244c02c8ccb128d0436056893d02f2146c0868947044e36d4489417d8096019412382b9075605f44a68015144e23820bec48908a605e422b837505520cbc134827f1d9e003c15d842d02fa1c0405f877c8577115c244845300ce048431742b9848e012c03280391642089448a40398b16115c3d98038848f019402582bb02f2146c086883f044e270c0658db511c1089e2c5848908a6115c0bd847f095a01b42a681650b2614dc1ee81f981820552086c58b0912114c0bc8ae3034e04341d6842d08ae0dd426e863504d2003a025c04b127501d66cb8aca80972e3c03a817903f20d5415c8a271b62365c47488e11332115c2a0804a83f305e428d8957129a05be536822680eb0d544f0806508a601d45908a27057208c46cb88e10716115c1ba80ab001e05bc26d812080eb05e428d835512ae01d46c185451b6a012c22b88e080eb05e428d89571b2e3594732882510ca270c1aa8369003a080c03a82fc82ff114c0bc84cd099e0fe417884ab0fc101d6229827d08ae0dd426e822104710196032807512923c7c4b3407582a2019412381f9127a05fc15e821700ea036c06a83cd02be244a03ac17909620814289845302f210ac165845908ba196c37b8277040e01d4007823513e10af60bf81f9127a1ea40bc82b5066a255a15ac65d14fd05fe2b881f9127a114c0bf827704aa2a0c3a5869309ea244a12ac51308a605e406d868315c612c43bd87731d9e0c8c0bd841d0cf1091e03287a902a205e4123893d0fd2375c3e38d97070e14e42a083c90cee24fc14a82931dda358a123c06503f30f2c4a641518576019603289588243115c229817908aa0cbc342827f0db9031e14088ee80cb031c032815103f2251c0d08947013636d4090891283f3031c0a8894700ca16840d089470a0a375c01284930f520524489848d1aca366c6c984770cf62faa0a8c0c700ca0d540a889e103f2081654186a912ad07e628983550f52114c0bc809b02fe09dc4e180c5019e03242588b651ada36841fc85471d9e19d415e4151818e01945c78150835314e433b415180061ea40bc8dd701b604840a88a830f8e1aa429c8de712e105466eb81e101b6000c3d4802508a60ec43ca815102f618ec0d48971123211642468505031e19d4249825507c106a631d81790956143c3d081a909a2109c20c839512ad05ee0bc832f08220fe20a8c0db02f209046f3894e8243114c0bc845712ae1524541405b82f2136402d40c782f22a0c5bd869313c21082043c4550a4a0cba032c9590ae201940bc8a830d261aa41028b7907c501964ac857300ca085c0438a83107e1a9c34b836906de35b41c6408780ca08fc1238243042e15cc73c80870c76255c007893b122a239c61680ab064e0482043c3b100ca090c1d6823f0ae6114c0bc827108322d2c06b840f15c607a433f817b030210b40a8814d00c20b543fb83f900fa395c20640658ae61ea42298575056a0194063863b136207e41f48179049610644ab893b122a239c0c78c2b0a161c740228449091e021a063c1790f5226c410240878242031c04342b596ca151c41f858311c22dcc489417f9cf20e02032c5730aea0eb41d8817f00ca106413b82f1001e035c2078ae303d205ec0c08151029a01841fc894b00fa0ad416e440f92ae0bf6473871d122901963d4845302f20e0434987c30a72019425782d781ae134a032c3b103aa07a432f800f00ca06020eac65f00ad05fe1d8845302f21044102832f07f209dc007824102a2035c0bd817f0c8607a40ea81e505ae14542d0807d0f420bf420745759cf213d226ec0d702f2) (ReplayFast.packedGroup 6 0x44c1d383bd0ec6039202cc025007201644ac8095091200840bc845309b610ac165862f0c621c04216850f09563a2c235828706c603545c584d10aba11e422c82790d210166012803900ca252402c835509121b7c4c7865d02f21414245810e80cb009401c848916f6016403280bf93be2452032c9571ace115c010845301b210b4317857102410166244802108a6136c21580590c5e0e9c216831501b100964ac8039004205e422980250a260194025895716f62ddc1b58217018a12c40bd817f02622b8a025c42b00950196010851302f2114c22b837504861364270817b04aa12b423f81650a9a12d429b8077033212842e2402580720094032809592ae2534043c16f127501960bc84d902310096010809500ca009404d89151b6a255a038c1650a9a171a012c071004a025416780210222365c5bd8b7706d608ac10d89571aca3994101893b1b6a031c17a407180ca0254167891300e2255a039c4530c6a336c3174071891600840888b211386365c6b28e65003a22bc101883911a20bd402380730112333a032c489004205e422983a708ae0dd4121833d02f60ab415284ad08fe013c13682690efa1c2403e8b3f001e030405f856d035900e6032803912b2081402d8179010e01c407cc42b08a60b2c02d87a3004205e408084ab09e20ffc24c852d08f2116412482730591021e02d802102f2143c038ca83085a1a4c05e405b80e2008201cc959004201940bc84530f5200e4289805b12ae01c454186930d4e1a5c2728499170a033426786831b4203146b6835706b20dbc48a822b1371016e01085130f4605e421580f9045a146c08084ab089e08fc27889250d6e16d42d98748807300e4032861300b6255c4a68a830d4e1a5c7768d971ad20e1a02dc02101f208b4043403992b2019401c813b1cf21ea43c381790042003401387a3085a016c66580bd12e22a0c2bb869f0d66365c14b40bd884227d420f405b88a6246414986e103420f8c31740399cf201940108179001a03e4216845309ca0e8c24c8039024e053201cc5a11bae05a2010c0210072016c4738015129a02f400a894d092a0f643ff84b31dd61e6c06bc29b08b102f6010803900b6239c25985170f460f6437f849503a616442c986e10ade02f434989570712245205ec509096605e408487d30a723b52056c1790952136c11682c50a65016e4738015129a016c01c8021023e02b407880d7124602f45dd814a817b047c49180bd1776263a06bc021023e00e407883d90b161ffc22c80d7122a332c15f895681af008401c80f107b2162c3ff83f902f2047c3d1845304e2092c10b89f508b20da42ac835308e20dbc06284d30ee61c0c3a6858d0c4e35e2056c1790042047c02d803900ea248c1128d1b0159016e00a894d007200841ec811f01ae03c402d858b0ffe10740bc83f903821e8c22984e50496085c081892308b2003c39b855906c2380459b410387f205e40e084e51d9e255c48a8459001e15646da82d681af05e4010811f0072245406b82af069e040c056845915ce1c74256847f1dfe106476181d4820700e46c18103190200843d1817908a63b0c3be836108b2003c12080de820711fc22c40d782f2047c48a87a308a6139406b80ad0e3a10641258ae7047e003c32f8ecf06c2134c3be846d1de1035e22984e50a120f643d181791b060ec424c80cd0efa11b423f83f90496070410b800f08b20d1c06b81af0f2903362568ecf07b609cc11f846f08b100e6010803911ce033408141779c5e2452066c0150966145c4a681770d261bfc1b88aad059e24541128d9b06de255c0668e9b1d060e220bbc4b3159e0b84084c4b302f215a41da87da820712cc27d801502062b3c4a64103802a12cc28b84fb02f2040c08484c7022a186c3e9410995ce15a2081c9170dfe04542a88956817b05e4229842b02060424210403991ce00e401080bd12b2005409d894c80771e8c0bc845304e200ec216413b9cf21ea40d0895702f2047c229842b02060cd4084c271197e27d45a540bd92b2005401c8021129a39e408f8109017a04c66da8914817b114c0bc850b09ca126402d811f15c602f406b800f047e245412581310832109c086410980b6255a01cc8e7002a253401c8c4312b100e601c895880c70d842558109020a32440bb80c2807305e4010811f1b0600e4349822d055e0d3c54c853912ae037c09d8515085a116451184ad01ae132c00782f100c504ee06f80210f46114c09d8109083904ee1af813a81bf09dc06f805682770d3c11681b504e616ec48a8c1b084e116a01ccd83004205e422984e500721454216813b02fa12bc06b891a82fb12640a6c3bb02631e8c229800f036a09cc098413b8f4605e4229842b05962aa420f845901ae190a01cc4530042139424c8d83023e14143d184ab0072021c09d823f02120eec06b8105018605344ab89150b36331460d410982f2003c12080d70212015a09dc179059e114c27284991d16360c3d1824b083204ec00781b504e611bc2dd845b084e392c4ab413b82f2092c13f84ab0762035c0828109018611640a6868f12960b72043c7a302f2114c21582cb0a360934138823f0dee2d2c01dc10907f100e6229817909ca126408f87a30b4210ac28d8271042e08fc5a58915020a1cdc1278400804300ec2448453007212cc01088e706ca))))) (q (q (q (ReplayFast.packedGroup 6 0x25246ae8355015d001e003895700ce04645bd80ab00eb01d44ac40ab82f223d41b48a83042e08c410f8b6506d61a4c429853904de02ac06f853c823300341a583b1045a102412182e304ee0b7403089db00a20a9a089c4b302e9043e00686e709160c6c38f410385c2238207fc4b3102a07dc0dd84230f3a00ea078c71b0cd900a60f783a307b21fc423080f10d0e0ccc1a1894b1bda00a207ec4e710ba0daa07cc23f082d03de062893281cb0c6c3c940d7801a0cc44ab40c18b160f6440483331296163438187070b1d02f600683d90746009c0f884a905fd02b6206833301ee252a041ca8d06ba01f203bc8e7007f00fc48a406f83222e9a01fc00d0f121934615825104b203a45cf8e5d1d4e193c0c88b1f104e20ac01f81c710fe0a2c31186ed07a1016e006848b14e9014e03a88e6809700343c4835b10de3a5a01dc22f08b100e60bc84d30eee12b476784e502ce0abc22c402982b203f43de4025902e12cc0e68563076a1f5a010c8190f75004600383b0801b00e401284b3004205e401d87a300b601bc008800d0ab6144c053809704021014167881712ae0e3c396813f17de003c1af82731d860df437083f5035e0fb438f83bf09020e7c07e8290801b0094259803b002201bc3d1803908a600a4006842d0aca012c1af8459067e162434882750c71012e0128565096601bc3d1803908a60e641c7845907f616243488639041209d2008c02102f2114c28784ab1d160ffc24c400d807600e4014804b001a016c0128021129a2fbc1fa81c307da0efc02987a300de008406d811102f2114c1cc838f00ee3b3c00882770496085c09440778f4600841398d4706fa0e5c2c4813507f21332006c02500de016c01c84b3004205e41d1800d092a1c0c2cc819f00ee0d42014c025007612cc03787a3010615841d9802912ae15a429c894d038622c2014c03b004a12cc03787a3010615842b2802906a611644f08402805305e4010803b001a10b41d1805b004a1e8c04182d1073200a425184bf01820512041c03b0042020c029c35f00a5020e012803b0f4601bc0bc803900b612cc041842d017a0e64056838f0fa60ff425180210f46303c060c0e3051e253a05ec4b3071e1f4c05e861a810700840bc84530a1e0c64745406f8f4612cc0108179095a154c761839900a70d84041800e8077009401081790076014c2898365040201c40b281db096a078a029c03b004a054401c805300de25345f782cf12ae3bb41fa83ed0372122c5b7871f0d320bcc52d40ad89661f6c1d780d681070374294405380760094029842d0912114c22b862f0b12020c1fc80d708a1020e01d8489004a114c22b837500a610b421882691d9e0e641a9862f00de00e42598021022205e42a9800f0156030444384b70fae05741b5895f16ed014e01080250102114c01d848900a6143c25583ff02f212cc745806f00720574041856508b20cfc2c48691015a084c1d4800f01aa0472056c45308ae1134143408382f234e41d783f8810305e42b4867680a712ac28781790aa6157433b89f10102221a00cc40502f2133c00c80530289020627880ff02a900ee01d806f804a0084040849500de144c0f7807380e20802037c02501021224041806f092a12cc0bc845316f610b4056829b067e11642568553160e0bc431a846b00e502b601284b302f2114c3e98e59041a26fa037c025092a122437f803909660084229845706ea006c21681c50c6a01bc317849d060a25442c4870900fa11642b68592810700940408495096600840bc84530a1e3a2c056829b067e11642a9855d010627c433b888707ba0552056c039004a12cc0bc84530fa639642b284590b121ffc56886908103009401081790102144c40b82011cda19ba040c039015a03945bc808081cb02b40128039096605e42298e8b06a602fa056c02501ca0a6c19f80ad12760366001894e815b115c01086ff096605e4229850f0f423a2c056845906c625f411e80d881cb05e42b88454815b008406a850f0f4202b206ccc3d04d216ec17d8136815b2e2c0ec84f281032c6c4894039804a00e44a684f9010203340108957015a153c3f78914815b009401c894d09f203343a589148073009427d80390f4612cc0bc8453022a154c2b0824b0a76270201cc025019a008401c80ad02a2153c27c80cd12ae24543f7894c819b15a41db84de815b00e401d408180aa150a01dc93b1e3e253201cc02508a6074c27d84b3159e1bfc27c8021022205e448a8b77042e092c20c89571276000c020828105e9009601c80250076012c02d895700b302544ac404b8912114c26d842b0c5e10b4010850f01f100ee012805b007200ec025805912ae0196098895880b3008428981790c661a0c13b84990199012e4ac804b0072009401d895700b625346b28e651b2e245463d8c7f115e232c1798080807712240bc845309b610ac165822d0a3632fc317870109ca14ec01d800e8097009401c802107460f64025851301e2162c0f787ff082a0fe431987f100420e8c02d815a8097256401c802500960f6402c805b018d0166244845308560b2c366404b92b2009401c83d9015a016c167802112ae24546da81e101b60ec44ec40258072009402c804b00ca25644a682b512ad019601c8059004a01944ac804b018f255c04acccb1229019601081ef0b16) (ReplayFast.packedGroup 6 0x365c04c8185025a284a00fc00d0c8a25642a28d831cca2cec6b28d9718fa22c44728751036602ea008c8e7001a122c1d8833d048609f4322870f07d2007c384807f03ca01841718693055e1c841758011093a0cac05481b7032627aa00fc93b001a122c1d8833d048609f4322870f07d20f9c4a78469003e1a4c157834f0e32004422c86e10ade11fc2cb401f801a11a417182dd00c201a4180801f0e02165a00fc55d0aaa11ec22c4011801a122c3228d45003e16aa004c00d067a090c1d381e10762258c384804f00c20a8c4ed82da800b0034002800700220024013814712ad00264ab80050022002400384950226074c5bd855f001a12540e681f716f612cc3ea808516ea04440e9842f0a0a277c1b482170462087c72c81bb1386116406280c909d2100c4138419098620e424b8429123211a46bf859107ee0282008c005000e125408981d300ae239c008817680af00142598007092a07340e9895703ee1f545bd805706d2089441680a311c1015e24a81f7010a019c1a5874109d22702002c007000a015c4ab800d07b20e8c01384a904cd015e4ab8007000a016c02b8959000e15145af87c714ee03243d583691276245402ec00d1cbe03a4469864f0de5015e00684a9074e019c1a580570c82148c59f405b92ae016c5bd81e100ae02fa02dc957001a0ec449d8b7b03c212a402b834508260efc4eb891480af003425483a700ce0d2c20a864109d20aaa020c1c91862294a017c8f516e62522002c053005e0014744898e800b00bc00380050952010411683a100ce090c0c681a509c2127a017c007000a14144ab83b107b212a41168345082606bc0ee85230e8a163c2408d3e800b001c017895709520d14002804180822b9c47340419246360c4704005845a05e40338243031a13843a0826f093e148c00289e6805f001c4ab83c1075a019c08c4009874e040a003c00700fa00340048007005e2dd40208057021203d408a8539116206f44734057816a0032020c07712ae20542f6817711cd00be00680111aba1a4c099810880230e84259895700ce20540fb808506960f940dd80ff0e92158424f80a51e120e4456a40098012001c0178011001a10bc6e98b051612332c02e4011801200bc0038053001a1e3c37380430c8e1414387867102f2004447a8b051246016c0228ae70d26119402b8041062619d47784011801a1e3c37387a91c2e12340088b091a423a1c34b8d5c802300343c786e71c2e15bc38785a11bae02cc6fc83bf002210bc25587a509ee0e14083894b082606bc0ee81b5116214e4020402f800e00bc03ec00d085e374c1d1821880bb00341d1842f1ba601746eb8f1112e50176006842f1ba60e8c08881e101b605a41d885a1068a10345c083d700c216740c0853916ca3c442de402f805e014e0298958805f00bc4ab404b9cf2015a017c00901560034003800916ea141448a805d0096239c00685390f1e2d944b98ef1008a10a42818c3909fe1d3c33a8b590dde06dc241802e809714540088505045a0d140bc837101be018c11b835f047e0f6c1ef81b511f20e0422c80610832190c03e80c50306239c00683e91862012c4b980450a05012e025894e80c705e457e405d801a0044116842f09561e9402e80410ace0904119803b098a1394031800e80bb1e94255822d068a05e411b835f00b9010606f808d0081017611f852f07be06d417185fb03ba018429a852d170201f454881ac80af08dc11f826e808300343d284ab085e037c02b800f04fe12640318105192200ec29880c2801301040068007004e14141d0878f0e1e1b9c32285a1008600240598ee91aba0c3c19086a90d561a64619889d00b902ce00887788083001c01383a112ae019c1a581710082256462188e6808300340bc824308120db4116851f04ee01442e184ba800f0034003804101b204743878671001a191c08f80b3021e244a08fc1cd022a27042b88410823b001c02080d9023a2dec05f411d801a07342f68115102a27043388947171e104206cc00d074e1e3c08186e70c8a047c06c85050916010c08e40b3801a191405940d9801a0e9c081870f010203640b1411f801a12cc27d80cd050a110419e8243053e0f4c16e806b13b60b02081c00d0966255c033881503ee040a08ecd5d0e3e327c3558699064230cc50981b31a8902ce006878f0dce010c2458d5d0e3e327c3558699064202cc69b4103869606ec30f8526808304cc02040f5821e040a020c007008201de2b4808512ad010600680b50211001e003807701ea00340888dd71292248c0018259008103d603b8007001a1e3c5ba817902220fa449d8505000624544a781a901e901de00380768157375c47a8ae7124501de0068b750a0a01dc4a488f50e16248c1288c2b0dde2e7c72e8259163e1f8c3958d0680ef24ec28283e900ed001e004800701561c3c2d08149015f06844ac40ab800e00340f083a7085e02ac05740fb8852065a057c06701b605e415084ab0a1e19dc32184d10466050c0a583d501f608f45a540ab92761ea40bc80030f8e022629c8677129d001e00380090e1e16840558959001a090c19e83b10f1e1b9c02186450a0a09f41f487a91bf2385c24683bf0af627a40ee82e50cda1a4c34b82dd05c6308c61982b302e605b438f80390112106470e40ab801a191437381a11dd2)) (q (ReplayFast.packedGroup 6 0x1724240849b0b8210fc5c0833b0e7610641448d310475001e40c806706960e9c79183bf001a1e24541869304c21d02000c1ef14c2001c4ac800d0c8a1b9c3c487a9000214042148be3120a00b6310837712260e8c5aa40018a02003401387a90c8a1b9c0888be318c20efc2be857f12c60ec46b28edd16f6226c446883b10b6219c21a80510852241424b800101e5001e4ab8915001a0d14116881900ce06340038027074e090c016850709360a94035821c8067002400280410066245400684d717f21b9c473805b00be009402c805680bf003402c894880b700340768904806701040d0803280830034019800909ae2fe43c4800512ae025c020892311c21ea454184290f8e1a7c35986eb1962032c07e4041801a001404b84d717f21e24033834b0082016c473894901da192c2148355145a2c5a02dc00d10321e243d48a8316ca36c434986b30e821b843f2857d007e015c658403f95061acc6d88b651642270c10f830d196100ce006800909ae2fe43c4800507d2298401986e70c8a00fc49188e103fa10a46b58905069a2f6431080ed01d61764177825f0cda21ac35388ae807f003400484d717f200cc3c4800514c21914373803f11ce10a4482898b0c42038c07683bf049e3b8c4a4403f801a002401980050dce1ea4630857d007e359476e889b10ce014402b800d09ae2fe402cc3a116a9015e00688e50196352c1a64051801a1e2411c825b058500fe00684d717f21ea4630857f0afa1b9c3c4864503fa0efc1f481e907621eb401f88e5085224141a6862101ce176417784b91106023c6f4403f801a1b9c32283e901e21a5c3538cb116c900ce00680050012135c5fc8033007e2d94541802f86e614fc2a3839a80130014004802f129e014400681a100a610bc6e980591292015c4914059902e04941004057801a0e9c288817903de270c13180c5077e2b1c33f83370ab60ef2029c02512b101465308959009e002e00687a90dce1e240fe8c611ada359476e800a809f1c3c04d402f929e003400486450dce1e24002802f009e239c065836b13861d543ac8be305ee11f41b78231079d013e01280ae805f00bc0028a61001225640068005085e00343d484ab0a1a05e437384330f8e15bc29c84ef0cfe3c3c05c80e0805f00340028a6100121b9c387802f12461ea4219856f006f0ec40f4850d09562b8c00d819d0b8a0d0c250402f87620cf400dc00d085e05e428684ab15c60674787806307be11642c381611d661da40f94009800a255c04b88190012006c017800d12ae025c21785110046083c49187a902f2374c25580511225006e004800512ae206404b801b005f25cc48c8067069600da00dc009000a255c04b801b005e248c4708d75019614fc2a380fc805f0014033834b0082001404b802f000a013a020c819073a0104785405186aa3682027c819006d006e0028957122a07a440c806700350106006870506ce0ee201bc00d0f121ea43e38a831b62119c34987410dc210cc3f385190017065460c4009801a00144ab8819045a0d1400581ef006e24640338243004e0e9c3a08009082900de0f789571032144448a800d068a08b421780670236090c01383a70e8211cc6bf8415054a0aac007817909561a2c108400b801a255c1a28005103210bc005850b17f22384033811b0486141c0bc81610a3e161c22c400b801a00cc4ab8005006e002c48c403f801a255c04b89230017192c0054037801a00cc0028957012e10bc325800b124623843d48b6515062dcc6b68913092214340f58eb2801700341a2822d1032019c204818d04861d0428384190902126c224803706da0a9c1d089db060a09ec16f800b00d500ce4ab8005000e2452011c17915c619da00dc1790a1a12ac5718f0f0b8e018c2c38237002308f423c4009855605e428f40079032063424d80670292075c5c08118800b003400280070c8a00241ec8461002212cc24a85930e9a15bc370801b074614142458d4506061c7a00dc009000e0044259849508c20f642c9856f000a14141a488e7037a3512008c009000a001c008801b00ca11841ec8059001a07841d183b10159006e28280050022245447389590e3a3994006848b161e35946cb80410cf6080a008c009004e00444ac8d8311cd00460028009004e1414003805309160e8401383d904860cf41d8840d035e07940ee85b100be14e406f8050801300140038009002224ec00681d30c8a122c64f83e9007e2452008c0070012001401181d300362dec1b584e706d20314067821f16a6222449d801b074e00441df88ad0e110046006848b0a0a12543228011129e10a401981968047001c004893b03a6270c01188e68067003424585050c8a26344ce83030e41004624a84b308d200cc2c984150ade034a004c005000e0044004800d09160fa448a8b0f127600fe01f800c8013007c004827d0222256400686450d5239946b28d9701321f144578c5f0eaa20e44468369086a08c43cf401f801a14143c4848b0c8a25642a28e651aca365c59d8c7d0b621d440d98a130bd6354a008c005000e0fa428280110916007c00688e511c22c3c01fc2591cba2e7c330806e803f00343228011003e252438589230dd2096472e8c2b04a2293a00fc93b07d200fa008c00d0c8a1e241f4801f0022122c64f807511ea23943548e651aca) (ReplayFast.packedGroup 6 0x82005c9590b1607bc05e80270f7e00a40638168801300340028007000210bc005801b12761c4c0f7858b00420034385892312e61b8412c80088037001400080070016006c38480330991006e1d3801b0e1e07bc2c58abb082a200c2c6851304c900862898072803700342c5842f004a006c0108949012e251a010c00d04b203a437080090042155c23485110fbe13b2010c973012e25c200dc957012e248a005c00d000a001c0f780010b1600b4387800b0ce2006c66586a912261f2c46a85130a72036c2e684050281006e005801b0042244a00dc1ef0b160d541b481790a2601c410b841109c21162005c00d085e00bc005800d074e191400d402f801a0e9c0f7858b085e0cf420a800b80161c22016c93b004a00b44ab802f0a262012017c00d16ea289c0f7858b0f1210bc3898513087201c448c8459085214041b384e908da2c842c780090b22085c118821f0ade09741c184e3127203ba016c02d07ba252c4ab851303d900b60f7858b12ae08b40bc851300e210e422c84e908da059c15b858f001e1fac4f8402583de162c03383a712ae00b45b0401b83de162c09c841480171c4c2644009801a192c3c484290a0204ac0e8837b19520efc3ab890f0b1d001e0008005000e239c004800b003600bc0188177004900c65dd8922805f074c4ac401b8b16027a005c009000e0004002800b12ae025c00d89228013239c409800500a6001e00280010b161efc0048037000e042c4a083bd0061001e0068007000a000401b8d651dba10bc3898db5001a238448c80cb005d00de00480070e1e000400287b9012a0304006403187b2162c19e810b07421052004c00d000e191400280010f1210bc0048edd1aca1c4c01888e511d6270c590842902d61fd2018c00d16e6032c49f802f86d62d7c3ad8392801300340038645000a000400486a90f8a210c473800d0eaa0da4118893b140214840184009801a00140f480010b1610bc1d889e916f60efc473893b162e00ba003c0050002002401f8007006e38bc4734037801a00dc23083d90b1610bc473800d01962ab4022836f06d601043aa8d6d16be1f144a7854706e637fa003c001007e00140048957001a07a41ec80370b1601244ef87550eb6239c6d88a770f8a001c233839280930d1440440418aae0a740658773179100fe0028001001209f41d68b79001a162c21781a716f62ddc1b580cb0192239402e871304b2175c654894e801324544ab8001000a002400dc3d907390026006895706960014000858b00ce141c0048037085e006c389800d0f12192c01f88e5127e2ab4065842906d60dbc3ac83570462101a01fc00d0c962c845b989c3042e08c410f88eb018a03240bc8429104e147c41c8459092e1534558401b80ce255c0f4802d003500de0f3800c805b0d2c2c5802c80372dec4ab858b00ce0d2c2838369042e07a40bc8ae30a3e11640b2847f003500ce006842f0e2500c6006842f005f1c4c4a7402d8e12126c293874702a61e5a00dc58f0b26172439283d48013255c0028001122a08b42c58067031a046c121849b0e12020c2c685930ee21d841374001801a00141f480010c9a002409186e706620cb418d82251d360a3438f8257011610dc4c58a0f11061d440ca8c60801300340048001000a006c072801b004336d4027401b801a193413e801b044a0da41b7895716ca0d5c54186b30d3e1fd4006878916f60e8c010894f0852140453e4021903207bc2888101009200c200dc00d0f5219343c4801b150635b45b284eb0922106c45f81fd0fca10a40ca8580803700343d487890136003440c8345003620245bd8b7f12750026000800900170014473832d1c5e001402940098002002c6da800d0012002c3d48c610afa00143d487c71aca0c2c541400b801a002426b8bf900021ea43c48005001608944db836f0d3e1acc3e38d9b0fea32c421486ea8017003400487a900162a0c01787c68017003400484d717f2000413e87a90f120014005817915c6006c47986710852012c08684190cbe00e200dc819068a00cc404400b876207a40108956801300343d480050012318400581a10ade1c3c01b894e801300040028009044a26dc1b4836f0d3e1acc1ab87f5003625c44798179029d006e40c87a903d2239c28580078f8e14e4473894f008a001a004c02d001a00240008005085e00fc4b887a50082006c199834315220b62020c8f301962ed416c401b8762006a01fc00d0f521e242178819068a00cc4048d6d129e2a0c01f8b650922024c3f2856f1d6500fe02280cb1aea072429c81af000d00ce1168819077e0f5c5c087e7093604f2016c50b11cd002600080050012035c4a34009801a09f440c834500120efc40489111ada06bc5b28a830e6212443864009801a2e7c49d4007801a19340bc8a3a800300343c48005001200cc00386e70c8a000401f850108522414016898a807f001c280800d074e009c32286e703de1e2401f8817085235ac4828a0f13162f6431085d9077e0ddc23a841510d60c2424288ae807f00343738949085224144c583770c41000600280090066001c0d08000800f00343c48957012e001c49180670696009c1d38f2312922dec1df8369042e2ebc1524007801a255c40c800103de1e240038b750a0210a45b285390dd62a0c349803f12260e8c21e856f0b8e))) (q (q (ReplayFast.packedGroup 6 0x1c4c1b4875104061a946548501085207ec2054013801a002400181790962144c4f884050cfe13342678927001e1a9420c83f9094608f42808429087e2cac10a84810ade26a2008c00d000e10bc002800b0c8a1e2400189a71642270c00e80111e3e260438983c312e61404214816b11c6209c4298a8110910046002800b1642085c001801119ea2b8a008c00d001200141aa800302f212c43c4851313e210142668927001e0fe410a8921180a0ad4237400b801a001c0018957085e00444918b750016244c05b8019002614e40108ae2802700240018513080a004a00cc009001a10a428089570006144c116802d002614e45718b8716be29dc6b680c906e626346ff836880270024001851302f227c4110801880170004006800500062dd43c4842f06e23c7c4c083a90e26004c48c800b1ada0092008c0090006255c0bc84b10a26019c0088217047a091476784cf09a214e41fc8b2116d6252417683390df608d200cc009001a10a4280800302f212c43c48513099a133c20c83f9094610fc33a8b2b090215bc00a85c50f522d942be81e30a8e106c18680fc802f0024001851302f227c433f801880270024001851302f2008c3418ae3095e0062008c95700ce002400181790962144c28f847907f23392005c8d513861a7c3598c530fe9000e0058003003e1fbc002400b801a000c00f864d00160c941fa81b90396009c11289df18a23a6c146835704ae004c1584003803e001400182f90021000e006800512ae007c3c4800307d6005c0e183f507de0c44282801b098e14e42d681950885006e004800d038610bc00184431a0a06540c889491ba6369c4b94017801a0024003842f003e19343c4800302f2036c06685051b36006c4a48dd312e6005c01784191e3600a40948ef1042e08bc125402f801a001c214843f088a169c01e88d9050204a2014c17901f200e200bc00d000e10a43c4864d0a0a366c00d8d8907ea0fbc1888017090600a46a485ac80532d642d1854b09c622e40c8884c802f001c21f8447002e0a0c094401f805200bc00281c3162600bc0028029003e1414000800d03860fd419483ef05d213ec259870f02f2267424588b11a8a077c29c819514261f4c42885d70dc6186c462834d022d00be00680290f1205e44ab802f000a070c00f84b303ee131c02a83e50a7215943ea84590cea0fd41f78505063a16c422f84830dc213a40218d68805f255c0148005038600bc26380550a7214142d88481031a2452017c00d001200044ab842f00060fac0bc892300ce046c20482430a0a09bc13f803b005e25cc2878aa680530024001800b0022009c01880810052001c006831f0c8a1e2401984d509fa10a4569848b16de2d645ec8447002e1aac101403380120034322831f07ea072c0dc86a50a0a122c5b78429193e1aac01a88308053001c18f83f5039606e45368355164208c44538847111e20dc0238029089610d417a4031801a00240058011004e0c7c32287890006248c1fa81b9039614142458b6f0e3e327c3558699114e20c401a88a10c2e10a40ff8253009a1d741aa8948804f000c06689588023255c008801f80062562008c569098d002e0048001001a001c3c4800312ce192c28280cd010215a44ae84c7085225942458b5917b22b4c64f80110d56118c04c85b1031216aa001c003001600140068c7f03723bb46cb8e651aca284c37488ca80171414004800d000619140bc800b1ace2da46b28e651b2e14e433b8a7f0023000400f895c8017000c005800d1b2e39946b286450022007e4128889001a122c07d4011801a002421780b1010d002e3df801f001a00040048007091619146b28e651b2e2284412885710d222240cb842907e2270c11c867b1509000e004800301ee036a001c5050006002c000800d0c9a253418b89c4801700343c480030c9a001400581c316760fbc5b88e0513c60fcc3a887ab08fa065440082e68017003400187890c9a002c2148b2d16b20a5400684290c9a1e2420d80270ea615e4595400b92ae0044005894e802300240bc808916c9000e28280050062000c59d8af90eaa0da41638e04800700140188003000e00342178d971b6200445ba851d1332317c4898035085202da008c00d1b62365c4ab80670022192c28e80330852317c01ac88d107600d478d82d2806b001c222849704622912019c009006a1a92008c00d001210bc0bc84690956143c1ff8d7f0c8614f4008800e806300140188545038627341fa85b101220ba406889e28063000c003800d12ae002c3c4894f0c9610a45ac841b0eaa0dac1b4801d11c605ac429402f801a10a4325822d00ce0d042048243083209bc21f85cf090228141a6400b801a0024217822d02f211a4255850f07fe35fc32184d1001e0fe4274846d056d000e00087bf0c26000c3f4800d0012255c005842f1e3e0a5405889128007000400680090f5205e448b8b65167614e433b895d000615dc49e83a5087900b613b8ce509c900a6006831f0c8a3414776873d090d009e00684290c961e2420d87510f560d3465482571945009621485210835008627387c716be1f2c06788a280372b0c006401589d211b40ab400b801a1c3c0338179045a06342048243068209fc28f8741093e01e42e1400991ce001e00a8005929a00060028001000e002400581ef0b16) (ReplayFast.packedGroup 4 0x5e4258800b04fa00442598097014e156c10084050cfe1334267892714c600041b28671001e09fc1fc876d071e09bc10482070d22174c183807900f6082c1cf84a1025e0a42008c00d0016193400287890006004c192801115c62a041fa83ed030e13ac4188b0f0c9210dc52b40118016004c387827d0022332c4ac401380262564004800d00062b8c4ab82290a72002c0bc84b1000a144c5c28017013a2dc45b58a770f8e085c3d583fb11ee13441fc87eb002a24ea009c0090006255c005827d02f212c4002851313e2101460484cd124e298c00783f90002004c4ac8017801a0894326815f039d004e00483670006144c0bc81b505320adc49087270e521732000c0010752005a005c009001a000c0bc84b10a26002c04b855b0402255c33f8a6306ca0e3c37380130ce22464137834d042e2402009c00d0012000c2ad81790962144c26683f9012e255c1008365124e0e3c0538405001e12cc002823d042a0bb42e982b7063e37141f6400b80162452008c009001a000c0bc84b10a2627c42028a630ce20a64007400b8012003400586450f12000c0bc84b10a2600440098559003211644a4804d05da0e94280842904d607d41e3846d08c2158426840198012001c006800315c614e421786450f1235945c28b5f14ee1f1c6b680cf1dba)) (q (ReplayFast.packedGroup 3 0xc003809712ae0dbc06d86450f120dac3ac800b063e265411883f508fa29c42b5400b8012003400080c50006001c04b895706d61d6406d854f16f61b9c1a6804c800f2564004800d00020314003836f042e19141b587590eaa1c3c06a80dd0a7a000c28981791bee2d7c3e2843b0a721a4c265826f083219c4005804d0a0210a467d834c801739b400040078012001c006800101b603143c4842f00162dd4491836b152e2d7c3aa89131ada151c05b842901fa106a005c00912ae000406a80c500162294015868c80170024033800101aa037429e80c502f20dac3aa87c506de1a4c10b826e8003003400480030a26) (q (ReplayFast.packedGroup 2 0x31ec23e874b1571000e0038001018a3144004800d0006255c21780050002031406d80dd01aa001c04b874b0e26002c326853d0f120dac1a9875506de085c21d800f002625246b68010802700240018513033a05e4230806d0d621302008c00d127e10a420d400b952e0002003c915001200340028001018a) (ReplayFast.packedGroup 1 0x1200343c480050002031406d80070c9a000c192836b13860fd43ac81b1037e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470910 : (runProg 6 (evenMask 217) (s2470910,get4 s2470910 0) p2470910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h3 h26 h28 h29 h30 h33 h58 h60 h64 h90 h93 h100 h106 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u36 := (R (R (R Z4053 u29 29) u93 93) u100 100)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470910 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3261,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z825 1),Z1639,Z2573⟩,⟨⟨(R u7 Z336 7),Z3609,(R u7 Z336 7),(R u7 Z336 7)⟩,Z973,Z2011,(R u37 Z2716 37)⟩,⟨⟨Z529,Z3965,Z529,Z529⟩,(R u71 Z1171 71),(R u60 (R u36 Z2231 36) 60),Z2841⟩,⟨⟨Z704,Z4153,Z704,Z704⟩,(R (R Z1366 u28 28) u155 155),(R Z2404 u39 39),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3316 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,Z871,(R u106 Z1755 106),(R Z2619 u179 179)⟩,⟨⟨(R u71 Z367 71),Z3670,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1014,(R (R Z2060 u100 100) u103 103),Z2764⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z3995,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1198,(R u37 Z2287 37),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u71 Z742 71),Z1425,Z2435,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3372,(R u36 Z159 36),(R u36 Z159 36)⟩,Z902,(R (R u36 Z1840 36) u164 164),(R u36 Z2650 36)⟩,⟨⟨(R u65 Z430 65),Z3754,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1075 u69 69) u93 93),(R u106 Z2152 106),Z2786⟩,⟨⟨Z594,Z4043,Z594,Z594⟩,Z1221,Z2343,Z2907⟩,⟨Z773,Z1558,Z2479,Z3166⟩⟩,⟨⟨⟨Z287,Z3445,Z287,Z287⟩,(R Z940 u3 3),(R u37 Z1909 37),(R u36 Z2666 36)⟩,⟨⟨(R Z487 u90 90),Z3940,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1126,(R Z2194 u171 171),Z2806⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4073,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,(R u121 Z1277 121),Z2370,(R u121 Z2931 121)⟩,⟨Z796,Z1598,(R u121 Z2523 121),Z3226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3293,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z843 65),Z1651,Z2588⟩,⟨⟨(R u7 Z340 7),Z3632,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z994 u28 28) u148 148),Z2026,(R u101 Z2736 101)⟩,⟨⟨(R Z540 u67 67),Z3975,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1182,(R u60 Z2242 60),(R Z2856 u103 103)⟩,⟨⟨(R u7 Z714 7),Z4158,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1378,Z2411,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3321,(R u65 Z65 65),(R u65 Z65 65)⟩,Z877,(R u36 Z1773 36),Z2630⟩,⟨⟨Z386,Z3696,Z386,Z386⟩,Z1020,(R (R Z2086 u33 33) u42 42),Z2768⟩,⟨⟨Z575,(R (R Z4001 u29 29) u93 93),Z575,Z575⟩,Z1202,(R u101 Z2307 101),Z2891⟩,⟨(R u71 Z749 71),(R (R Z1442 u90 90) u124 124),Z2450,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z178,Z3384,Z178,Z178⟩,(R Z911 u90 90),(R (R u36 Z1844 36) u164 164),Z2654⟩,⟨⟨(R u26 Z446 26),Z3810,(R u26 Z446 26),(R u26 Z446 26)⟩,(R (R Z1097 u30 30) u150 150),(R u106 Z2161 106),Z2792⟩,⟨⟨Z598,Z4048,Z598,Z598⟩,Z1225,(R Z2351 u42 42),Z2911⟩,⟨Z777,Z1563,Z2485,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩⟩,⟨⟨⟨Z293,Z3496,Z293,Z293⟩,Z947,(R u37 Z1915 37),Z2680⟩,⟨⟨Z499,Z3945,Z499,Z499⟩,(R u7 Z1137 7),Z2205,Z2813⟩,⟨⟨Z681,Z4078,Z681,Z681⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u106 Z2374 106),(R u121 Z2935 121)⟩,⟨Z800,Z1606,Z2541,(R (R Z3234 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3300,Z35,Z35⟩,(R u65 Z853 65),Z1655,Z2592⟩,⟨⟨(R u7 Z344 7),Z3644,(R u7 Z344 7),(R u7 Z344 7)⟩,Z999,Z2031,Z2748⟩,⟨⟨Z546,Z3980,Z546,Z546⟩,Z1187,Z2256,Z2862⟩,⟨⟨(R u7 Z722 7),Z4164,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1385,Z2418,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3325,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u26 Z881 26),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2642⟩,⟨⟨(R u1 Z396 1),Z3704,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1049 u5 5) u29 29),(R u121 Z2102 121),Z2772⟩,⟨⟨Z579,Z4011,Z579,Z579⟩,Z1209,(R u101 Z2317 101),Z2896⟩,⟨Z761,Z1540,(R (R Z2461 u64 64) u176 176),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3390,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z919,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u60 Z2658 60)⟩,⟨⟨(R Z462 u42 42),Z3820,(R Z462 u42 42),(R Z462 u42 42)⟩,(R (R Z1102 u30 30) u150 150),(R u106 Z2167 106),Z2796⟩,⟨⟨Z632,(R (R Z4058 u29 29) u93 93),Z632,Z632⟩,Z1231,Z2359,(R u57 Z2923 57)⟩,⟨Z782,(R Z1577 u29 29),(R u57 Z2490 57),Z3200⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3506,(R u7 Z304 7),(R u7 Z304 7)⟩,Z954,(R u101 Z1934 101),(R (R Z2698 u100 100) u124 124)⟩,⟨⟨Z512,Z3955,Z512,Z512⟩,(R u7 Z1148 7),Z2219,(R Z2829 u39 39)⟩,⟨⟨Z692,Z4143,Z692,Z692⟩,Z1341,Z2383,(R u121 Z2939 121)⟩,⟨Z804,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2548,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3310,(R u1 Z40 1),(R u1 Z40 1)⟩,Z865,Z1712,Z2613⟩,⟨⟨(R u71 Z363 71),Z3663,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1006,Z2053,Z2757⟩,⟨⟨Z551,Z3991,Z551,Z551⟩,Z1194,(R u37 Z2278 37),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 Z733 71),Z1390,(R Z2430 u103 103),(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z155,Z3352,Z155,Z155⟩,Z887,(R u36 Z1828 36),Z2646⟩,⟨⟨(R u65 Z415 65),Z3746,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1062,(R u106 Z2145 106),Z2780⟩,⟨⟨Z587,Z4016,Z587,Z587⟩,Z1215,Z2329,Z2903⟩,⟨Z768,(R (R Z1547 u90 90) u93 93),Z2472,(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z267,Z3424,Z267,Z267⟩,Z926,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u60 Z2662 60)⟩,⟨⟨Z477,Z3825,Z477,Z477⟩,Z1119,Z2185,Z2800⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z4063 u29 29) u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R u57 (R u26 Z1245 26) 57),(R u106 Z2366 106),(R u57 Z2927 57)⟩,⟨Z790,Z1586,(R u57 Z2503 57),Z3208⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3547,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z966 u67 67),(R u101 Z1939 101),(R u37 Z2706 37)⟩,⟨⟨Z522,Z3960,Z522,Z522⟩,(R u71 Z1163 71),Z2223,Z2834⟩,⟨⟨Z700,Z4148,Z700,Z700⟩,(R (R Z1362 u28 28) u155 155),Z2389,(R u121 Z2943 121)⟩,⟨Z811,Z1634,(R (R Z2563 u58 58) u178 178),Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3262,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z828 1),Z1641,Z2578⟩,⟨⟨(R u7 Z337 7),Z3610,(R u7 Z337 7),(R u7 Z337 7)⟩,Z982,(R u36 Z2022 36),(R Z2722 u181 181)⟩,⟨⟨Z531,Z3972,Z531,Z531⟩,(R u71 Z1172 71),(R u36 Z2232 36),Z2843⟩,⟨⟨Z705,Z4154,Z705,Z705⟩,Z1368,(R Z2406 u39 39),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3317,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u26 Z873 26),(R u106 Z1758 106),(R Z2620 u179 179)⟩,⟨⟨(R u71 Z368 71),Z3689,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1017,Z2064,Z2765⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z3997,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1199,(R u37 Z2290 37),Z2886⟩,⟨(R u71 Z745 71),Z1426,Z2437,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3373,(R u36 Z160 36),(R u36 Z160 36)⟩,Z903,(R (R u36 Z1841 36) u164 164),Z2651⟩,⟨⟨Z436,Z3756,Z436,Z436⟩,Z1076,(R u106 Z2154 106),Z2788⟩,⟨⟨Z595,Z4044,Z595,Z595⟩,Z1222,Z2344,Z2908⟩,⟨Z774,Z1559,Z2482,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z288,Z3469,Z288,Z288⟩,(R Z943 u3 3),(R u37 Z1910 37),(R u60 (R u36 Z2667 36) 60)⟩,⟨⟨Z493,Z3941,Z493,Z493⟩,Z1128,(R Z2195 u171 171),Z2807⟩,⟨⟨(R (R Z675 u30 30) u142 142),Z4074,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,(R (R Z1282 u90 90) u93 93),Z2371,(R u121 Z2932 121)⟩,⟨Z797,(R Z1600 u93 93),(R u121 Z2525 121),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3294,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z845 65),Z1652,Z2589⟩,⟨⟨(R u7 Z341 7),Z3633,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z995 u28 28) u148 148),(R u36 Z2028 36),(R u101 Z2740 101)⟩,⟨⟨(R Z541 u67 67),Z3976,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1183,(R u60 (R u36 Z2243 36) 60),(R Z2857 u103 103)⟩,⟨⟨(R u7 Z716 7),Z4160,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1379,Z2412,(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3322,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u26 Z878 26),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2636⟩,⟨⟨Z387,Z3699,Z387,Z387⟩,Z1021,(R u121 (R u106 Z2093 106) 121),Z2769⟩,⟨⟨Z576,Z4002,Z576,Z576⟩,Z1203,(R u101 Z2310 101),Z2892⟩,⟨(R u71 Z751 71),(R (R Z1443 u90 90) u124 124),(R (R Z2456 u64 64) u176 176),(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z179,Z3385,Z179,Z179⟩,(R Z914 u90 90),(R u37 Z1875 37),(R u60 (R u36 Z2655 36) 60)⟩,⟨⟨(R u26 Z452 26),Z3811,(R u26 Z452 26),(R u26 Z452 26)⟩,(R (R Z1098 u30 30) u150 150),(R u106 Z2164 106),Z2793⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z4049,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,Z1226,(R Z2354 u42 42),(R u57 Z2919 57)⟩,⟨Z778,Z1571,Z2486,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3500,(R Z295 u69 69),(R Z295 u69 69)⟩,Z948,(R Z1931 u166 166),Z2686⟩,⟨⟨Z500,Z3952,Z500,Z500⟩,(R u7 Z1139 7),Z2214,Z2815⟩,⟨⟨Z684,Z4140,Z684,Z684⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2375,(R u121 Z2936 121)⟩,⟨Z801,Z1614,Z2542,(R (R Z3235 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3304,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z854 65),Z1656,Z2593⟩,⟨⟨(R Z360 u136 136),Z3645,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1002,(R Z2035 u39 39),Z2753⟩,⟨⟨Z547,Z3982,Z547,Z547⟩,Z1189,(R u106 Z2262 106),Z2863⟩,⟨⟨(R u7 Z723 7),Z4167,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1387,Z2420,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3327,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u26 Z882 26),(R u36 Z1819 36),Z2643⟩,⟨⟨(R u1 Z401 1),Z3742,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1050,(R u121 Z2106 121),Z2773⟩,⟨⟨Z581,Z4012,Z581,Z581⟩,Z1210,(R u101 Z2320 101),Z2897⟩,⟨Z762,Z1541,Z2463,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3412,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,Z921,(R u101 Z1891 101),(R u36 Z2659 36)⟩,⟨⟨Z467,Z3821,Z467,Z467⟩,Z1113,(R u106 Z2168 106),Z2797⟩,⟨⟨Z638,(R (R Z4059 u29 29) u93 93),Z638,Z638⟩,Z1235,(R u106 Z2361 106),(R u57 Z2924 57)⟩,⟨Z785,(R Z1579 u29 29),(R u57 Z2493 57),Z3205⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3519,(R u7 Z305 7),(R u7 Z305 7)⟩,Z958,(R u101 Z1936 101),(R (R Z2699 u100 100) u124 124)⟩,⟨⟨(R Z514 u3 3),Z3956,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u7 Z1149 7),Z2220,(R Z2830 u39 39)⟩,⟨⟨Z693,Z4145,Z693,Z693⟩,Z1353,Z2385,(R u121 Z2940 121)⟩,⟨Z805,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2551,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3311 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u26 Z866 26),(R u36 Z1724 36),(R Z2615 u179 179)⟩,⟨⟨(R u71 Z364 71),Z3665,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1009,Z2057,Z2758⟩,⟨⟨Z557,Z3992,Z557,Z557⟩,Z1195,(R u37 Z2281 37),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u71 Z736 71),Z1391,(R Z2432 u103 103),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3353,(R u36 Z156 36),(R u36 Z156 36)⟩,Z891,(R u36 Z1829 36),Z2647⟩,⟨⟨(R u65 Z418 65),Z3749,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1070 u69 69) u93 93),(R u106 Z2147 106),Z2781⟩,⟨⟨Z588,(R (R Z4034 u29 29) u93 93),Z588,Z588⟩,Z1217,Z2332,Z2904⟩,⟨Z770,(R (R Z1549 u90 90) u93 93),Z2474,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3425,(R Z269 u5 5),(R Z269 u5 5)⟩,Z932,Z1905,(R u36 Z2663 36)⟩,⟨⟨(R u106 Z479 106),Z3854,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1123,Z2188,Z2802⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R Z4064 u29 29) u93 93),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R u57 Z1250 57),(R u106 Z2367 106),(R u57 Z2928 57)⟩,⟨Z791,Z1588,(R Z2511 u33 33),Z3209⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3550,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z969 u67 67),(R u101 Z1940 101),(R u37 Z2710 37)⟩,⟨⟨Z523,Z3961,Z523,Z523⟩,(R u71 Z1165 71),(R u36 Z2228 36),Z2836⟩,⟨⟨Z701,Z4149,Z701,Z701⟩,(R (R Z1363 u28 28) u155 155),Z2392,(R u121 Z2944 121)⟩,⟨(R u1 Z814 1),Z1635,(R (R Z2565 u58 58) u178 178),Z3258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3263,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z833 u145 145),Z1642,Z2579⟩,⟨⟨(R u7 Z338 7),Z3612,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z991 u28 28) u148 148),(R u36 Z2023 36),(R u101 Z2729 101)⟩,⟨⟨Z535,Z3973,Z535,Z535⟩,(R u71 Z1174 71),(R u60 (R u36 Z2240 36) 60),Z2850⟩,⟨⟨(R u7 Z710 7),Z4156,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1370,(R Z2408 u39 39),Z2999⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3318,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z875 26),(R (R Z1761 u97 97) u100 100),Z2626⟩,⟨⟨(R u71 Z369 71),Z3690,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1018,(R u57 Z2076 57),Z2766⟩,⟨⟨Z573,Z3998,Z573,Z573⟩,Z1200,(R u37 Z2291 37),Z2888⟩,⟨(R u71 Z746 71),Z1428,Z2439,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3375,(R u36 Z161 36),(R u36 Z161 36)⟩,Z906,(R (R u36 Z1842 36) u164 164),(R u60 Z2652 60)⟩,⟨⟨Z440,Z3757,Z440,Z440⟩,Z1088,(R u106 Z2156 106),Z2790⟩,⟨⟨Z596,Z4045,Z596,Z596⟩,Z1223,Z2345,Z2909⟩,⟨Z775,Z1560,Z2483,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z290,Z3488,Z290,Z290⟩,Z944,(R u37 Z1911 37),Z2674⟩,⟨⟨Z496,Z3943,Z496,Z496⟩,Z1129,Z2201,Z2808⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4075,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,(R u26 Z1296 26),(R u106 Z2372 106),(R u121 Z2933 121)⟩,⟨Z798,(R Z1603 u93 93),(R u121 Z2529 121),(R (R Z3232 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3298,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),Z1653,Z2590⟩,⟨⟨(R u7 Z342 7),Z3635,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z996 u28 28) u148 148),(R u36 Z2029 36),(R u101 Z2742 101)⟩,⟨⟨(R Z544 u67 67),Z3978,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1184,(R u106 Z2250 106),(R Z2858 u103 103)⟩,⟨⟨(R u7 Z719 7),Z4161,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1381,Z2414,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3323,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u26 Z879 26),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2639⟩,⟨⟨(R u1 Z389 1),Z3701,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1022,(R u121 (R u106 Z2096 106) 121),Z2770⟩,⟨⟨Z577,Z4009,Z577,Z577⟩,Z1205,(R u101 Z2313 101),Z2894⟩,⟨Z754,(R (R Z1444 u90 90) u124 124),(R (R Z2458 u64 64) u176 176),(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z181,Z3386,Z181,Z181⟩,(R Z915 u90 90),(R u37 Z1876 37),(R u60 Z2656 60)⟩,⟨⟨(R u26 Z454 26),Z3813,(R u26 Z454 26),(R u26 Z454 26)⟩,(R (R Z1100 u30 30) u150 150),(R u106 Z2165 106),Z2794⟩,⟨⟨Z626,(R (R Z4050 u29 29) u93 93),Z626,Z626⟩,Z1227,(R u106 Z2356 106),(R u57 Z2920 57)⟩,⟨Z779,Z1572,Z2487,Z3186⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3501,(R Z296 u69 69),(R Z296 u69 69)⟩,Z950,(R u101 Z1932 101),(R (R Z2694 u100 100) u124 124)⟩,⟨⟨Z503,Z3953,Z503,Z503⟩,(R u7 Z1143 7),Z2217,Z2817⟩,⟨⟨Z689,Z4141,Z689,Z689⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2379,(R u121 Z2937 121)⟩,⟨Z802,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2545,(R (R Z3236 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3305,(R u1 Z38 1),(R u1 Z38 1)⟩,Z859,Z1657,Z2594⟩,⟨⟨(R u71 Z361 71),Z3651,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1003,Z2051,Z2754⟩,⟨⟨Z548,(R (R Z3983 u29 29) u93 93),Z548,Z548⟩,Z1191,(R (R Z2274 u100 100) u124 124),Z2872⟩,⟨(R u7 Z725 7),Z1388,Z2424,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3328,(R u65 Z71 65),(R u65 Z71 65)⟩,Z883,(R u36 Z1822 36),Z2644⟩,⟨⟨(R u1 Z402 1),Z3743,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1053,(R u121 Z2109 121),Z2776⟩,⟨⟨Z582,Z4013,Z582,Z582⟩,Z1212,(R u101 Z2322 101),Z2901⟩,⟨Z764,Z1542,Z2464,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z247,Z3415,Z247,Z247⟩,Z922,(R u101 Z1892 101),Z2660⟩,⟨⟨(R u106 Z470 106),Z3823,(R u106 Z470 106),(R u106 Z470 106)⟩,Z1114,(R u106 Z2169 106),Z2798⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z4060 u29 29) u93 93),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R u57 (R u26 Z1239 26) 57),(R u106 Z2362 106),(R u57 Z2925 57)⟩,⟨Z787,Z1584,(R u57 Z2497 57),Z3206⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3545,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z961,(R u101 Z1937 101),Z2700⟩,⟨⟨(R Z515 u3 3),Z3958,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1158 71),Z2221,(R Z2832 u39 39)⟩,⟨⟨Z697,Z4146,Z697,Z697⟩,Z1355,Z2386,(R u121 Z2941 121)⟩,⟨Z808,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2560,Z3252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3313 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,Z868,(R u36 Z1728 36),(R Z2616 u179 179)⟩,⟨⟨(R u71 Z365 71),Z3666,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1010,(R (R Z2058 u100 100) u103 103),Z2760⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z3993,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1196,(R u37 Z2284 37),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u71 Z739 71),Z1392,(R Z2433 u103 103),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3357,(R u36 Z157 36),(R u36 Z157 36)⟩,Z894,(R u36 Z1831 36),Z2648⟩,⟨⟨(R u65 Z424 65),Z3752,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1072 u69 69),(R u106 Z2148 106),Z2783⟩,⟨⟨Z591,Z4035,Z591,Z591⟩,Z1219,Z2333,Z2905⟩,⟨Z771,(R (R Z1551 u90 90) u93 93),Z2475,(R Z3155 u93 93)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3427,(R Z270 u5 5),(R Z270 u5 5)⟩,Z935,(R u37 Z1907 37),(R u60 (R u36 Z2664 36) 60)⟩,⟨⟨(R u106 Z481 106),Z3866,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1124,(R Z2191 u171 171),Z2803⟩,⟨⟨Z652,Z4071,Z652,Z652⟩,(R u57 Z1251 57),(R u106 Z2368 106),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z794,Z1589,(R u121 Z2516 121),Z3210⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3551,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z970,(R u101 Z1941 101),(R u37 Z2712 37)⟩,⟨⟨Z525,Z3963,Z525,Z525⟩,(R u71 Z1167 71),(R u60 Z2229 60),Z2837⟩,⟨⟨Z702,Z4151,Z702,Z702⟩,(R (R Z1364 u28 28) u155 155),Z2394,(R u121 Z2945 121)⟩,⟨(R u1 Z821 1),Z1636,(R (R Z2567 u58 58) u178 178),Z3259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3292,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z840 65),Z1647,Z2586⟩,⟨⟨(R u7 Z339 7),Z3613,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z992 u28 28) u148 148),Z2025,(R u101 Z2734 101)⟩,⟨⟨Z538,Z3974,Z538,Z538⟩,(R u71 Z1175 71),(R u36 Z2241 36),(R Z2855 u103 103)⟩,⟨⟨(R u7 Z713 7),Z4157,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1373,Z2409,(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3319,(R u65 Z64 65),(R u65 Z64 65)⟩,Z876,Z1765,Z2627⟩,⟨⟨(R u71 Z370 71),Z3691,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1019,(R u57 Z2080 57),Z2767⟩,⟨⟨Z574,Z4000,Z574,Z574⟩,Z1201,(R u101 Z2304 101),Z2890⟩,⟨(R u71 Z748 71),Z1437,Z2444,Z3105⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3382,(R Z162 u3 3),(R Z162 u3 3)⟩,Z909,(R (R u36 Z1843 36) u164 164),(R u36 Z2653 36)⟩,⟨⟨(R u26 Z443 26),Z3773,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1089,(R u106 Z2158 106),Z2791⟩,⟨⟨Z597,Z4046,Z597,Z597⟩,Z1224,Z2349,Z2910⟩,⟨Z776,Z1562,Z2484,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z291,Z3491,Z291,Z291⟩,Z945,(R u37 Z1913 37),Z2677⟩,⟨⟨Z497,(R (R Z3944 u29 29) u93 93),Z497,Z497⟩,(R u7 Z1135 7),Z2203,Z2811⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4077,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),(R u106 Z2373 106),(R u121 Z2934 121)⟩,⟨Z799,(R Z1605 u93 93),(R u121 Z2532 121),(R (R Z3233 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3299,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u65 Z851 65),Z1654,Z2591⟩,⟨⟨(R u7 Z343 7),Z3641,(R u7 Z343 7),(R u7 Z343 7)⟩,Z997,(R u36 Z2030 36),(R u101 Z2746 101)⟩,⟨⟨(R Z545 u67 67),Z3979,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1186,(R u106 Z2253 106),Z2859⟩,⟨⟨(R u7 Z720 7),Z4163,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1384,Z2415,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3324,(R u65 Z68 65),(R u65 Z68 65)⟩,Z880,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2641⟩,⟨⟨(R u1 Z395 1),Z3703,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1047 u5 5) u29 29),(R u121 (R u106 Z2100 106) 121),Z2771⟩,⟨⟨Z578,Z4010,Z578,Z578⟩,Z1206,(R u101 Z2316 101),Z2895⟩,⟨Z758,(R (R Z1446 u90 90) u124 124),(R (R Z2460 u64 64) u176 176),(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z184,Z3388,Z184,Z184⟩,Z917,(R u37 Z1885 37),(R u36 Z2657 36)⟩,⟨⟨(R u26 Z457 26),Z3816,(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R Z1101 u30 30) u150 150),(R u106 Z2166 106),Z2795⟩,⟨⟨Z629,(R (R Z4057 u29 29) u93 93),Z629,Z629⟩,Z1228,Z2358,(R u57 Z2922 57)⟩,⟨Z780,(R Z1574 u29 29),Z2488,Z3199⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3505,(R Z298 u69 69),(R Z298 u69 69)⟩,Z952,(R u101 Z1933 101),(R (R Z2697 u100 100) u124 124)⟩,⟨⟨Z509,Z3954,Z509,Z509⟩,(R u7 Z1146 7),Z2218,Z2824⟩,⟨⟨Z690,Z4142,Z690,Z690⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2382,(R u121 Z2938 121)⟩,⟨Z803,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2547,Z3240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3306,(R u1 Z39 1),(R u1 Z39 1)⟩,Z864,Z1658,Z2606⟩,⟨⟨(R u71 Z362 71),Z3661,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1004,Z2052,Z2755⟩,⟨⟨Z550,Z3984,Z550,Z550⟩,Z1193,Z2276,Z2875⟩,⟨(R Z728 u143 143),Z1389,Z2427,(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z141,Z3351,Z141,Z141⟩,(R u26 Z884 26),(R u36 Z1825 36),Z2645⟩,⟨⟨(R u1 Z405 1),Z3745,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1056,(R u106 Z2144 106),Z2778⟩,⟨⟨Z586,Z4015,Z586,Z586⟩,Z1213,Z2325,Z2902⟩,⟨Z765,Z1546,Z2468,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z264,Z3420,Z264,Z264⟩,Z924,(R u101 Z1901 101),(R u60 (R u36 Z2661 36) 60)⟩,⟨⟨(R u106 Z473 106),Z3824,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1118,Z2170,Z2799⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R Z4061 u29 29) u93 93),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R u57 (R u26 Z1244 26) 57),Z2365,(R u57 Z2926 57)⟩,⟨Z788,Z1585,(R u57 Z2499 57),Z3207⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3546,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z964 u67 67),(R u101 Z1938 101),(R u37 Z2703 37)⟩,⟨⟨(R Z519 u3 3),Z3959,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u71 Z1161 71),Z2222,Z2833⟩,⟨⟨Z699,Z4147,Z699,Z699⟩,Z1358,Z2388,(R u121 Z2942 121)⟩,⟨Z809,Z1633,(R (R Z2562 u58 58) u178 178),Z3253⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3315 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z869 26),(R (R Z1737 u33 33) u42 42),(R Z2618 u179 179)⟩,⟨⟨(R u71 Z366 71),Z3668,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1012,(R (R Z2059 u100 100) u103 103),Z2762⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z3994,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1197,(R u37 Z2285 37),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u71 Z740 71),Z1393,(R Z2434 u103 103),(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z158,Z3359,Z158,Z158⟩,Z897,(R (R u36 Z1839 36) u164 164),(R u60 Z2649 60)⟩,⟨⟨(R u65 Z427 65),Z3753,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1073 u69 69) u93 93),(R u106 Z2150 106),Z2784⟩,⟨⟨Z593,Z4042,Z593,Z593⟩,Z1220,Z2339,Z2906⟩,⟨Z772,Z1553,Z2478,Z3158⟩⟩,⟨⟨⟨Z284,Z3430,Z284,Z284⟩,(R Z938 u3 3),(R u37 Z1908 37),(R u60 Z2665 60)⟩,⟨⟨(R u106 Z484 106),Z3868,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1125,(R Z2193 u171 171),Z2804⟩,⟨⟨Z665,Z4072,Z665,Z665⟩,(R u121 Z1276 121),Z2369,(R u121 Z2930 121)⟩,⟨Z795,Z1597,(R u121 Z2519 121),Z3211⟩⟩,⟨⟨⟨Z334,Z3608,Z334,Z334⟩,Z971,Z1957,(R u37 Z2714 37)⟩,⟨⟨Z526,(R (R Z3964 u29 29) u93 93),Z526,Z526⟩,(R u71 Z1169 71),Z2230,Z2839⟩,⟨⟨Z703,Z4152,Z703,Z703⟩,(R (R Z1365 u28 28) u155 155),Z2401,(R u121 Z2977 121)⟩,⟨(R u1 Z823 1),Z1638,Z2568,Z3260⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470910 ok2470910)
