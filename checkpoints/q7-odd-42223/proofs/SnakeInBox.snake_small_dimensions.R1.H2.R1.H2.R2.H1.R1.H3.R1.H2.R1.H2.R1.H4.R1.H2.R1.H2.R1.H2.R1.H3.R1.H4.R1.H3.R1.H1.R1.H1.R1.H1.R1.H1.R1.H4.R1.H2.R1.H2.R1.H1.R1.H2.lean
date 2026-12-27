import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2470950 : Store4 := (node (node (node (node (node (lf 286725) (lf 12282290339) (lf 14027432081) (lf 8523849851)) (node (lf 9961593105864873607174) (lf 3557187619) (lf 14967070875) (lf 3227943)) (node (lf 84023517546408279781031942) (lf 11732696719070564040734) (lf 15772459235) (lf 15301927012)) (node (lf 6509830175) (lf 468414498119122952) (lf 68726792478821) (lf 12885549120))) (node (node (lf 2483101701) (lf 127555161342088) (lf 14832787653) (lf 8389607532)) (node (lf 10805715081) (lf 3557179412) (lf 16980386013) (lf 3244363)) (node (lf 13745371906056) (lf 140200551833759) (lf 1062975421309026468) (lf 117657945423896)) (node (lf 106113677861009) (lf 745551) (lf 16980484301) (lf 15033983072))) (node (node (lf 73735) (lf 4228259887) (lf 51682885648406) (lf 140204511576254)) (node (lf 10403094675) (lf 105015642742935) (lf 105785658223678075989245982) (lf 3211631)) (node (lf 1269787) (lf 811075) (lf 1071983720075411622) (lf 125355869110316)) (node (lf 15235080355) (lf 6241787981) (lf 17114718383) (lf 139651399532616))) (node (node (lf 10268778629) (lf 1369121227842879504) (lf 119311441666201) (lf 3326217)) (node (lf 12147925139) (lf 2072749) (lf 123710025212113) (lf 12885426183)) (node (lf 4228112407) (lf 15369609413) (lf 1925227) (lf 139650057355316)) (node (lf 125905692565667) (lf 1695823) (lf 129757943038128) (lf 138552827412566)))) (node (node (node (lf 1106053) (lf 15503646887) (lf 8265082710607389065360) (lf 8523833435)) (node (lf 1695889) (lf 12282405043) (lf 1810525) (lf 3244337)) (node (lf 100615985504407) (lf 17114341567) (lf 15772442787) (lf 16912539772)) (node (lf 4362346521) (lf 110514274869385) (lf 68726792429613) (lf 125357211287616))) (node (node (lf 4630814725) (lf 129204361715875) (lf 14832836757) (lf 16980484317)) (node (lf 14027071633) (lf 12148170901) (lf 1826911) (lf 3211601)) (node (lf 84122774184073) (lf 4362584112) (lf 61029808136231) (lf 138548666662936)) (node (lf 864779649745617040) (lf 1695949) (lf 130307497500845) (lf 15436636262))) (node (node (lf 1122439) (lf 7449600047) (lf 122609976631495) (lf 3187075)) (node (lf 7748434236364146507923) (lf 100617260679318) (lf 140202833862871) (lf 3342703)) (node (lf 14698111123) (lf 1859779) (lf 7047274569) (lf 100067638165556)) (node (lf 1351717) (lf 7315497029) (lf 16040960233) (lf 15034081376))) (node (node (lf 110511187435657) (lf 1450159) (lf 123709622395033) (lf 3244303)) (node (lf 12147925125) (lf 16980025517) (lf 1013431976714764496) (lf 1105987)) (node (lf 10805829783) (lf 56630687899719) (lf 7449960547) (lf 109963377180726)) (node (lf 15369347237) (lf 909391) (lf 811091) (lf 138553498501216)))) (node (node (node (lf 1204359) (lf 11879637157) (lf 12470404365078690807826) (lf 2072827)) (node (lf 1187857) (lf 1499315) (lf 68725987057741) (lf 3277119)) (node (lf 118209782145171) (lf 140200686117039) (lf 486445941139456068) (lf 98966247473176)) (node (lf 6510092321) (lf 7969930299079227113608) (lf 15906726117) (lf 13422362691))) (node (node (lf 10000375941) (lf 59926672416811) (lf 120960776290452) (lf 69826438225983)) (node (lf 1543675923) (lf 34638307680295) (lf 69825498701911) (lf 3211615)) (node (lf 88520954912905) (lf 4362469408) (lf 495453140528185382) (lf 105564659515436)) (node (lf 2617548835) (lf 1794255) (lf 69826438291503) (lf 17047249022))) (node (node (lf 1122313) (lf 11745452199) (lf 972895731106496662) (lf 3260675)) (node (lf 3556941843) (lf 1564827) (lf 8265145767599913156766) (lf 10200743943)) (node (lf 50579682574356) (lf 11953832472922519257092) (lf 15638257893) (lf 109963242962996)) (node (lf 29140078338053) (lf 14832771277) (lf 16040730801) (lf 15436734566))) (node (node (lf 5167751181) (lf 12953460909) (lf 6241869907) (lf 3326229)) (node (lf 47830433718291) (lf 35738356211743) (lf 1013431976446263456) (lf 1695751)) (node (lf 12819095707) (lf 7896134315035445444742) (lf 16846266603) (lf 123157516910646)) (node (lf 125906229436549) (lf 1958095) (lf 2056419) (lf 139653278580836)))) (node (node (node (lf 1597603) (lf 96768164659336) (lf 14698602707) (lf 2056427)) (node (lf 3288604689) (lf 1466515) (lf 15101305051) (lf 3211591)) (node (lf 7896026205551422750854) (lf 17114325175) (lf 130307497435301) (lf 13087473688)) (node (lf 53330676293649) (lf 8560262142083443753096) (lf 130307900350637) (lf 1695939))) (node (node (lf 13221666949) (lf 11611185293) (lf 1761367) (lf 69826371108926)) (node (lf 3422740499) (lf 34088551858198) (lf 52232909938719) (lf 3342687)) (node (lf 972865490711134356) (lf 1597507) (lf 1071984270166999238) (lf 11543371820)) (node (lf 3615787041520735256611) (lf 1925339) (lf 17114718443) (lf 123158724870216))) (node (node (lf 9740205138888510980100) (lf 16040583343) (lf 14564384969) (lf 3178761)) (node (lf 3556941829) (lf 1581229) (lf 53332622934096) (lf 12080021511)) (node (lf 2214846487) (lf 112713432342661) (lf 15638241481) (lf 123157382692916)) (node (lf 10773348923200854310916) (lf 13758931085) (lf 130857723297968) (lf 17047347326))) (node (node (lf 139271) (lf 1450129) (lf 16846135515) (lf 3326231)) (node (lf 47832446984211) (lf 69823216672815) (lf 7181475939) (lf 14362402902)) (node (lf 14966841503) (lf 44535120453701) (lf 16040943787) (lf 139650191573046)) (node (lf 56628540203047) (lf 53331750363153) (lf 1859763) (lf 56628540203047))))) (node (node (node (node (lf 548869) (lf 15503515811) (lf 15101206729) (lf 8389615723)) (node (lf 1187975) (lf 3557187603) (lf 14698569883) (lf 3309863)) (node (lf 87421443301523) (lf 12953575607) (lf 15369789603) (lf 15435874311)) (node (lf 35736342749209) (lf 468418346611163144) (lf 59930565189677) (lf 13893107776))) (node (node (lf 4630585349) (lf 127555161325704) (lf 14832787605) (lf 8389607516)) (node (lf 11879456905) (lf 29140413874196) (lf 139103322218701) (lf 3260747)) (node (lf 17593863946248) (lf 1581121) (lf 1062977070777794724) (lf 123155503644696)) (node (lf 123705863905425) (lf 876623) (lf 16980484269) (lf 15301640259))) (node (node (lf 188423) (lf 7449485359) (lf 47834259308566) (lf 140203706269886)) (node (lf 12013707411) (lf 855784546461073558) (lf 123710025195735) (lf 3244399)) (node (lf 1270064574955216914) (lf 1614019) (lf 1908841) (lf 126455380754476)) (node (lf 12013887651) (lf 7315529805) (lf 140203773485287) (lf 14362001487))) (node (node (lf 110511187370117) (lf 11879702701) (lf 15101272265) (lf 3178765)) (node (lf 99516071190661) (lf 12953493677) (lf 123710025212065) (lf 12886007872)) (node (lf 6375596055) (lf 15369543813) (lf 7449976939) (lf 105565330604086)) (node (lf 125906229436579) (lf 663631) (lf 1007715) (lf 139652339056726)))) (node (node (node (lf 1204357) (lf 100617059360931) (lf 1728595) (lf 17114833147)) (node (lf 1302663) (lf 1482931) (lf 68725987057755) (lf 3309873)) (node (lf 118208171548823) (lf 106115691372719) (lf 8634112179769926238370) (lf 17046683655)) (node (lf 6509830169) (lf 119311039013063) (lf 59930162339885) (lf 126456722931776))) (node (node (lf 10000343173) (lf 15771984035) (lf 14564237461) (lf 139105000063196)) (node (lf 14027202705) (lf 12148056213) (lf 53332690034775) (lf 3293521)) (node (lf 119307280507029) (lf 4362584096) (lf 495453140528414790) (lf 139648178307096)) (node (lf 1008894837821472912) (lf 1679555) (lf 9298226494919463764140) (lf 16912449603))) (node (node (lf 1237127) (lf 11879702695) (lf 122609976533143) (lf 3195139)) (node (lf 1220629) (lf 104465886920854) (lf 123710025162911) (lf 3252619)) (node (lf 119857371898002) (lf 1613893) (lf 7047258185) (lf 105565196386356)) (node (lf 29140078338083) (lf 7315628109) (lf 16040960209) (lf 15301640271))) (node (node (lf 13490069641) (lf 12953460911) (lf 1008925627905540248) (lf 3260687)) (node (lf 810731505810817156) (lf 138551351476396) (lf 8302034753247350751392) (lf 1597575)) (node (lf 12819112095) (lf 98530627489893313900199942) (lf 8255299691) (lf 12214460470)) (node (lf 12148056197) (lf 1712335) (lf 811059) (lf 139653010145376)))) (node (node (node (lf 1335431) (lf 11208532105) (lf 1761491) (lf 17114816747)) (node (lf 2214731785) (lf 12282388643) (lf 6510321741) (lf 3350935)) (node (lf 118209782210711) (lf 140200686117023) (lf 486445941139456036) (lf 100065759117336)) (node (lf 35736342700049) (lf 8560226109437932765320) (lf 16980484331) (lf 13423370312))) (node (node (lf 11074117765) (lf 26941055082509) (lf 118761350267028) (lf 69827176546398)) (node (lf 1812111379) (lf 30239992635415) (lf 53332690001951) (lf 3244383)) (node (lf 119307280490633) (lf 12953575601) (lf 495452590436827174) (lf 11543273516)) (node (lf 6644080675) (lf 1925327) (lf 13503516619794991923246) (lf 13422420040))) (node (node (lf 40133852209157) (lf 16040452267) (lf 999917878962077846) (lf 3285391)) (node (lf 1677893637) (lf 1466539) (lf 9371954918371161129118) (lf 10201653272)) (node (lf 50579682574348) (lf 11953940561512599404548) (lf 15638257865) (lf 12080242740)) (node (lf 55528894341157) (lf 15906513101) (lf 15906709713) (lf 16912449615))) (node (node (lf 9887797121270329483268) (lf 11879686289) (lf 8255152219) (lf 3211543)) (node (lf 30238650343447) (lf 69823350956087) (lf 1013430876934635680) (lf 1105999)) (node (lf 14966579355) (lf 8486430125394151096454) (lf 15906726059) (lf 125356540198966)) (node (lf 8412526040113556504708) (lf 1712209) (lf 2056403) (lf 138553901154406)))) (node (node (node (lf 873787397950718084) (lf 127555161342116) (lf 14430134419) (lf 2056411)) (node (lf 5436088337) (lf 1482805) (lf 139103322218715) (lf 3227975)) (node (lf 1253401) (lf 17114325167) (lf 1062977070778040516) (lf 109961363914776)) (node (lf 106113677910169) (lf 647245) (lf 16980484325) (lf 14362001475))) (node (node (lf 13221798021) (lf 8707655931444491223180) (lf 52232641470487) (lf 140203773386943)) (node (lf 5570224147) (lf 30239925518358) (lf 69825364418591) (lf 3178861)) (node (lf 972861642219094152) (lf 565315) (lf 1071984270166999206) (lf 13892943916)) (node (lf 11208532131) (lf 1053962173398220994) (lf 16040943791) (lf 125357748158536))) (node (node (lf 84122371432581) (lf 1450033) (lf 14564384921) (lf 3211529)) (node (lf 10182836929063844724740) (lf 2072769) (lf 53332622934048) (lf 12080701492)) (node (lf 4228128799) (lf 15369576645) (lf 1908965) (lf 125356405981236)) (node (lf 11611185315) (lf 15906611405) (lf 1071986469257216176) (lf 123159664394326))) (node (node (lf 647185) (lf 12953460881) (lf 14832853147) (lf 3277083)) (node (lf 47832447049751) (lf 69823216672799) (lf 7181492323) (lf 15033171975)) (node (lf 1318945) (lf 40136939708425) (lf 15772442795) (lf 12885450816)) (node (lf 10846928735012479320070) (lf 12396576851988690042896) (lf 1728691) (lf 10846928735012479320070))))) (node (node (node (node (lf 548899) (lf 12282355879) (lf 14027399313) (lf 8389615707)) (node (lf 1302673) (lf 3691405347) (lf 16846119067) (lf 3326247)) (node (lf 100615582834835) (lf 12953575599) (lf 15772475619) (lf 15436144742)) (node (lf 53330676293663) (lf 468418346611146760) (lf 68726792478765) (lf 117660629778496))) (node (node (lf 2483200005) (lf 11611234467) (lf 14161584277) (lf 68727664902236)) (node (lf 14026940553) (lf 29140413874196) (lf 16980353229) (lf 3342667)) (node (lf 17593863929864) (lf 35738356162593) (lf 1892455) (lf 125354526933016)) (node (lf 123708011454617) (lf 876635) (lf 15906480301) (lf 15302418532))) (node (node (lf 319495) (lf 4228243495) (lf 51682885550102) (lf 1148555359906676926)) (node (lf 10403111059) (lf 104465887019174) (lf 140202833862875) (lf 3285391)) (node (lf 10671579283) (lf 1630403) (lf 7047274597) (lf 138550008840236)) (node (lf 15235113123) (lf 5436448781) (lf 140203773485231) (lf 14362992726))) (node (node (lf 13490004101) (lf 11879702701) (lf 15101272217) (lf 3162383)) (node (lf 10268876933) (lf 16980123829) (lf 123710025179297) (lf 548871)) (node (lf 6375858207) (lf 8412634141899923931268) (lf 7315742819) (lf 12214362166)) (node (lf 12148121765) (lf 647239) (lf 1007699) (lf 125359358771296)))) (node (node (node (lf 1335429) (lf 127005875298467) (lf 6107619411) (lf 16980599019)) (node (lf 1433759) (lf 12148170915) (lf 6510321755) (lf 3326257)) (node (lf 118209782161559) (lf 106115691372703) (lf 1876069) (lf 17046757502)) (node (lf 4362346513) (lf 119311039013061) (lf 68726792233005) (lf 138551351017536))) (node (node (lf 11074084997) (lf 1053937981860438178) (lf 14832672917) (lf 2089087)) (node (lf 7674638256168252833928) (lf 99517749035156) (lf 69825498701915) (lf 3342673)) (node (lf 88520954929289) (lf 35738289045536) (lf 495453140528414758) (lf 98967589650476)) (node (lf 1008911880453079184) (lf 1794253) (lf 1957999) (lf 16913031292))) (node (node (lf 1368199) (lf 12819243183) (lf 999917878962176198) (lf 3227907)) (node (lf 1677893651) (lf 855784546461073558) (lf 140202833862815) (lf 3187075)) (node (lf 6241394709) (lf 55530505183301) (lf 15638257893) (lf 12080144436)) (node (lf 55528357404707) (lf 3984911095072614285324) (lf 16040960177) (lf 15302516836))) (node (node (lf 13490135177) (lf 11879686289) (lf 1794139) (lf 3293455)) (node (lf 1237015) (lf 1564735) (lf 1013431976714764448) (lf 13422362631)) (node (lf 14966595743) (lf 98531217785703672605851654) (lf 16040960235) (lf 13893025846)) (node (lf 15369412773) (lf 1695943) (lf 679987) (lf 126459138850916)))) (node (node (node (lf 1335443) (lf 15637733541) (lf 1794259) (lf 17114816731)) (node (lf 3288473609) (lf 12282388627) (lf 8389402717) (lf 3178821)) (node (lf 6715326495144419672198) (lf 12819292335) (lf 468429893160960036) (lf 105563317338136)) (node (lf 53328528744465) (lf 8560262138234951729288) (lf 15906726061) (lf 1695811))) (node (node (lf 13221601413) (lf 59926672416805) (lf 120960373522580) (lf 69827176546366)) (node (lf 3422724115) (lf 34638307581975) (lf 69825498701855) (lf 3277151)) (node (lf 720660063086346376) (lf 12953575585) (lf 131407143526599) (lf 13087637548)) (node (lf 3422871587) (lf 1794243) (lf 13503584176538449985582) (lf 13893173320))) (node (node (lf 40133852274697) (lf 12819226791) (lf 999917328870719638) (lf 3326211)) (node (lf 3556974613) (lf 1126004372394033306) (lf 9371950412022486253726) (lf 11543085063)) (node (lf 50579682525196) (lf 13758963909) (lf 1908967) (lf 13893009460)) (node (lf 55528357404677) (lf 14832738501) (lf 15906513073) (lf 16913129596))) (node (node (lf 112159850864772) (lf 12953460881) (lf 14967087323) (lf 3227927)) (node (lf 47830836387863) (lf 69823350956079) (lf 1859683) (lf 1695879)) (node (lf 12819095703) (lf 8486466157489704943750) (lf 16040943843) (lf 126456051843126)) (node (lf 1368103) (lf 53331750395977) (lf 2056371) (lf 139653412798566)))) (node (node (node (lf 1089541) (lf 1044931881714614408) (lf 14698569875) (lf 2072701)) (node (lf 5436219409) (lf 29140480991253) (lf 16980353243) (lf 3162443)) (node (lf 13745439023113) (lf 17114325151) (lf 1062977070778040484) (lf 10201194520)) (node (lf 123705863954585) (lf 630851) (lf 15906676941) (lf 14362894422))) (node (node (lf 7231862348606289805445) (lf 1433647) (lf 47834326425623) (lf 140204511707358)) (node (lf 5570256915) (lf 34088551759894) (lf 105784551419033653416149022) (lf 3244397)) (node (lf 972865490711134344) (lf 581699) (lf 1044962122311188646) (lf 117659287601196)) (node (lf 11476983971) (lf 1679437) (lf 17114718439) (lf 126457259802696))) (node (node (lf 9731907717) (lf 35737416622125) (lf 123709622509769) (lf 3227913)) (node (lf 99516071190675) (lf 1482925) (lf 53332622835744) (lf 12214255623)) (node (lf 6375612447) (lf 13490495621) (lf 15638241481) (lf 126455917625396)) (node (lf 12148056227) (lf 14832738445) (lf 130857723101360) (lf 125358687682646))) (node (node (lf 647199) (lf 1466419) (lf 14967070931) (lf 3178789)) (node (lf 84022336846697872777953286) (lf 11732417495893667069982) (lf 6913024035) (lf 15033491552)) (node (lf 2214846489) (lf 44535120437257) (lf 9224444023324234498218) (lf 13087801408)) (node (lf 10847144907794593103878) (lf 12396644407632502292496) (lf 137454121795762) (lf 10847144907794593103878))))) (node (node (node (node (lf 9518817198302440767492) (lf 15503581351) (lf 15101206673) (lf 8523833451)) (node (lf 1433745) (lf 3691405331) (lf 9224371956933029675162) (lf 3178801)) (node (lf 118207768879251) (lf 12953575583) (lf 15504007331) (lf 16912449543)) (node (lf 2214797329) (lf 114912455614661) (lf 68726792429645) (lf 123158187999296))) (node (node (lf 4630683653) (lf 15772000427) (lf 14832836805) (lf 8389492828)) (node (lf 11879587985) (lf 3557064724) (lf 1135030266232520908) (lf 3178833)) (node (lf 88520954929301) (lf 35738289045536) (lf 61029808365607) (lf 126454038577176)) (node (lf 123708011454609) (lf 12175328519692063703106) (lf 139104127590605) (lf 15435874371))) (node (node (lf 581639) (lf 7449468967) (lf 122610110881991) (lf 3162371)) (node (lf 12013756563) (lf 104465887019158) (lf 123710025195679) (lf 3309935)) (node (lf 14698143899) (lf 1728707) (lf 57731273498697) (lf 139649520484396)) (node (lf 8338730055520019054755) (lf 6241755205) (lf 9372022478413690945710) (lf 15033172047))) (node (node (lf 10268844169) (lf 12953460911) (lf 14564270233) (lf 3211535)) (node (lf 12147957909) (lf 16980123821) (lf 123710025113761) (lf 1597447)) (node (lf 10805829787) (lf 1630279) (lf 8255283307) (lf 13087719478)) (node (lf 11611185285) (lf 778319) (lf 1007667) (lf 126458870415456)))) (node (node (node (lf 1597573) (lf 8486322024707295297670) (lf 5839151123) (lf 16980599003)) (node (lf 927837191354318982) (lf 12148170899) (lf 8389369947) (lf 3211583)) (node (lf 100615985488019) (lf 140200686117047) (lf 59930162520101) (lf 94568200896536)) (node (lf 6509830161) (lf 8560262142083443769540) (lf 13429720636300764741676) (lf 139650862661696))) (node (node (lf 13221568645) (lf 1417261) (lf 120960776290500) (lf 69827243663423)) (node (lf 1204243) (lf 1499191) (lf 53332690034719) (lf 3227987)) (node (lf 119307280507017) (lf 35738289045536) (lf 468430992672604198) (lf 100067101294636)) (node (lf 1335331) (lf 1925325) (lf 69826438324327) (lf 17046683715))) (node (node (lf 1630343) (lf 16040468655) (lf 999917878962176150) (lf 3252619)) (node (lf 29138736029715) (lf 1564843) (lf 140202699612375) (lf 3219847)) (node (lf 17593931038732) (lf 55530236715013) (lf 128108608659657) (lf 13087703092)) (node (lf 55528894275619) (lf 14027432133) (lf 16040927409) (lf 15435874383))) (node (node (lf 7379382255801213173892) (lf 1450157) (lf 6376104027) (lf 3326223)) (node (lf 30238247673875) (lf 35738356211759) (lf 1013431976714698912) (lf 13422878792)) (node (lf 10671579287) (lf 127008023060679) (lf 15906726115) (lf 117659958689846)) (node (lf 15369281669) (lf 1827023) (lf 67076786634802) (lf 138553766936676)))) (node (node (node (lf 1597587) (lf 11879637129) (lf 1728659) (lf 2089211)) (node (lf 5435957257) (lf 1466531) (lf 8389369933) (lf 3227973)) (node (lf 7895918115861830975622) (lf 12819292319) (lf 486444291670442020) (lf 10201096216)) (node (lf 53330676293657) (lf 8560262142083443769480) (lf 139104127639781) (lf 1597519))) (node (node (lf 11074183301) (lf 59926672416781) (lf 120960776175764) (lf 69827176415294)) (node (lf 5570207763) (lf 34088551858214) (lf 69825364451415) (lf 3318163)) (node (lf 7969714099905612644488) (lf 106115624206496) (lf 131407143297191) (lf 109962706092076)) (node (lf 6644097059) (lf 1925315) (lf 16040943847) (lf 117661166649416))) (node (node (lf 9739988966106397196292) (lf 16040452263) (lf 15101272279) (lf 3350935)) (node (lf 29138736029701) (lf 1581237) (lf 1843297) (lf 11543830572)) (node (lf 1302559) (lf 125907840344261) (lf 15638257865) (lf 117659824472116)) (node (lf 55528894275589) (lf 15906480325) (lf 130857723298000) (lf 17046683727))) (node (node (lf 112161729912964) (lf 1581233) (lf 14832853203) (lf 3277079)) (node (lf 47832447000599) (lf 69823350956063) (lf 6913040483) (lf 14362001415)) (node (lf 14966579351) (lf 1646665) (lf 16846282987) (lf 138550679928886)) (node (lf 56628540137507) (lf 53331750395921) (lf 1859795) (lf 139654889193596)))) (node (node (node (lf 1409359877) (lf 127554490237064) (lf 14564352197) (lf 68727664902236)) (node (lf 10805715085) (lf 3557179428) (lf 15101305037) (lf 3195211)) (node (lf 17593863946260) (lf 140200551833775) (lf 1044961022799544484) (lf 13892780056)) (node (lf 123708011454623) (lf 876621) (lf 15906676909) (lf 15033172035))) (node (node (lf 1105927) (lf 3288719399) (lf 51682885648454) (lf 140204511707326)) (node (lf 10134659219) (lf 105015642841255) (lf 105785658228184424664121374) (lf 3162479)) (node (lf 972865490711117960) (lf 680003) (lf 1071984270166769830) (lf 123156845821996)) (node (lf 12013854883) (lf 5436448837) (lf 16040911023) (lf 138551887888456))) (node (node (lf 110510650499205) (lf 35737416605713) (lf 123709622509721) (lf 3293449)) (node (lf 10268876947) (lf 2072757) (lf 53332488618016) (lf 12214919222)) (node (lf 4228112411) (lf 125907571875973) (lf 1908937) (lf 138550545711156)) (node (lf 15369281699) (lf 8707854109071898083468) (lf 130857454665904) (lf 126458199326806))) (node (node (lf 647215) (lf 3691421747) (lf 16846151899) (lf 3211559)) (node (lf 84023517438318590189256710) (lf 11732696719620923834398) (lf 15504023779) (lf 15301640199)) (node (lf 4362346527) (lf 468418346611163204) (lf 1941613) (lf 109964048269376)) (node (lf 11745419427) (lf 15101206733) (lf 2056315) (lf 11745419427))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x136a3fcc35b085d 0xae23fdc48d0956 0xbc43fec4410bda 0x110a3ffc0fb0966) (w 0xedc00d480181ee 0x15541048220876f 0x7740f5801a9007 0x201e24a84d8900b)) (q (w 0x98433286cd0d0d 0x9bc2ec48098102 0x1c32b86549017 0x101c13c85de8cab) (w 0x203e12d8328901b 0x88411181bb041d 0x204e2bf86209023 0x1a8240ac4a10c55))) (q (q (w 0x1c1d3864d0d96 0x20660c8832a902f 0x206e24d84a30775 0xae240ec27f0545) (w 0x9fc150481f81da 0x1c327864c9043 0x192c36786668c9b 0x1782327c0070102)) (q (w 0x156c13c8223014a 0x209620e85fc9047 0xab2413c1890655 0x65c195482983da) (w 0x9e403382209057 0x20be2cf851c905b 0x9dc04780671021 0x9dc10d48118626)))) (q (q (q (w 0x67c0d3808e9063 0x20d6137821a9067 0x83a41bc1f50439 0x74c14f4839837a) (w 0x20f60e4829e9077 0x19ba41fc49509b5 0x189a32bc0810cae 0x21062bf866f8912)) (q (w 0x210e29685eb0575 0x16433286cd0cb1 0x62419848458102 0x21260288122908f) (w 0x212e13b819b066d 0x23a408c30f1021 0x724111484d8346 0x7d410d484f853e))) (q (q (w 0x37c20b843090a3 0x2156209844c90a7 0x18ca42bc413089d 0x12c426d48598952) (w 0x5bc062811490b7 0x13fc2a8853a90bb 0x21862ad851c90bf 0x136a431c6110bf9)) (q (w 0x104c22848658322 0x21a6179832890cf 0x147a435c4a10861 0x45a436c5f7083e) (w 0x21be16282c902ea 0xe9c33386cf0d3d 0x5cc0a548718102 0x21d613b85de90e7))))) (q (q (q (q (w 0x21de07384670275 0x1d6a43cc55b0f75 0x9dc2ec487b8ab2 0x1e240d287e490fb) (w 0x1e4c377880490ff 0x220620b80c8900b 0x10ba441c0df0035 0xd6c28d88858bee)) (q (w 0x13dc2a28514910f 0x222e20183969113 0x4ea446c1e50e81 0x1cc2447c46701be) (w 0x2202448c26f04ee 0xdbc29e489381c2 0x140c4418432912b 0x69409b48838bee))) (q (q (w 0x226620a8430912f 0x88c11081bb03e5 0x2276133808e9137 0x227e13382050441) (w 0x934450c16b011d 0x80414982c2849b 0x81418582ca9147 0xc1e183808e914b)) (q (w 0xe52453c27f056d 0x22a600d8343068a 0xb22455c2010431 0x147a456c2010526) (w 0x162431048af86b6 0x1142459c6011163 0x185c16a48b586de 0x22e62af8750916f)))) (q (q (q (w 0x18aa45dc5bd0c7d 0x82410f48bd8c16 0xf5c1ea862a917f 0x79413782229183) (w 0x13cc0b681a89187 0x166c28e48c589d2 0x232627f851a918f 0x88a465c1df043d)) (q (w 0x882466c26f03d2 0x81404748cf84d2 0x234e10082c891a3 0x88a46ac303058d) (w 0x23a46bc2210376 0x10c246cc3110626 0xc5416148db8bee 0xc6416348dd840a))) (q (q (w 0x2386258863691bf 0xcc2182c305060d 0x13243204307812a 0x23962cd878891c7) (w 0x239e18d831d011d 0x1472474c69f074d 0xd6c28d48eb8a06 0x23be2f3862291db)) (q (w 0x882478c5af0c65 0x177a479c257049e 0x18da47ac5c104d2 0x25c1bf48f78bce) (w 0x15a428848f98702 0x6c40fd48fb8ac6 0x23fe300862091fb 0x24061ba855706e1)))))) (q (q (q (q (q (w 0x144a481c6cf0c95 0x1a741d3490589ee 0x101404746498c92 0x227613d889c920f) (w 0x22ea484c55f0bc1 0x17c431f48bb8c16 0x16f4104853a9217 0x18c1ae8394921b)) (q (w 0x24460728432921f 0x1644489c5010a35 0x245e134808e922b 0xcaa48cc415085d) (w 0x694279491b82f6 0x130c20c844c923b 0x16dc2828538923f 0x16e42c985d69243))) (q (q (w 0x170c184863e9247 0xd8c28f49258c16 0x153c28f492783de 0x10d2494c4ff06b6) (w 0xd84217492b882a 0x5b4053808e925b 0x19ac3628690925f 0x24ce04083011263)) (q (w 0x24d60d08275066d 0x24aa49bc47b0295 0x178c3104939893a 0x11415d493b8a26) (w 0x154410d493d8086 0x250608682c8927f 0x47a426c19d1099 0xd7c28f494381da)))) (q (q (q (w 0x140440d862a928b 0x7d4297481b8be2 0xe9c32986a2928f 0x1a8e10082c48ca7) (w 0xcc2096c12d0431 0x434163494982f6 0x25362a8851c9297 0x11424a7c2ed0589)) (q (w 0x13dc2884951821a 0x1a8635083a692a7 0xcc24aac1110591 0x82416249578322) (w 0x256e08380c892b3 0x1e3a4aec0d50541 0x32c150495f8312 0x14aa4b1c43512c3))) (q (q (w 0x199c040496589ee 0x259e07b811e8ccf 0xae24b4c3690a5d 0x804437496b81ee) (w 0x3cc077864e90df 0x25b613f829e81df 0x25be27d84fd102d 0x4924b8c5e70c49)) (q (w 0x17ec219497381aa 0x84c1564975855a 0x95445042c38586 0x121a450c2c9058e) (w 0x11642184977893a 0x9fc15d49798826 0x25f62b685de92f7 0x188a352c6a5074d))))) (q (q (q (q (w 0x4c4037497f892a 0x134a4c0c0a10056 0x260e22884530832 0x17f24c2c5a10c55) (w 0x16f429c49878a0e 0x262e1b3843e9313 0x110a32ec6cb0cb9 0x1b4110498d81da)) (q (w 0x1a5e3658696931f 0x26463668647000d 0x10fa4c9c6010c6d 0x8824cac40d0956) (w 0x71a4cbc27900d6 0x15e41164999844a 0x13fc28085c69337 0x3b4254844e933b))) (q (q (w 0x268647782a0933f 0x188a4d1c4ff1311 0x156428d49a58c02 0x26a6477829e934f) (w 0x26ae1f883eb0bbd 0x110a4d6c0670159 0x43409e49af86d2 0xc7c190808e9363)) (q (w 0xd0c1a2838e9367 0x25c64b8829e936b 0x26de186830b011d 0x11024dcc5ad10b1) (w 0x11d422649bb81da 0x15b41dd447788ee 0x26f62ef85e107b6 0x148a4dfc2050589)))) (q (q (q (w 0x42446849c18ab6 0x2692468c2c7058a 0x41c22749c38912 0x207e176881e938b) (w 0x271e2a985bd0bbd 0x17724dac9b51379 0x242c4c449bd8b4a 0xad422149c98b7a)) (q (w 0x19ae362866a9397 0xbfc498c9310101 0x27362e1863e85ff 0x273e2cf81e90a45) (w 0x274625d84b710e1 0x4d24e9c55b0bc1 0x167c29149d580ce 0x27662dc863e93af))) (q (q (w 0x19324edc10d08a5 0x17d432049dd803a 0x278608982c693bf 0x4fc1ee803100ed) (w 0x1b02018c067135a 0xe9c2d9869f0d9e 0x9cc132808e87bb 0x100c22e84e884cb)) (q (w 0x163a4f1c4c90d3f 0xe9c34e86cd0d76 0x191c366867c874f 0xb1a323c00703b2) (w 0x180430f469d8222 0x27962f585128d77 0x9324f3c5f10a75 0x12a432240a7814e))))))) (q (q (q (q (q (q (w 0x27a62d6852c849b 0xbf2325c64b000d 0x185c32242fd9262 0x1c48186729263) (w 0x19ae33580808ce7 0x13b2481c36f0a71 0xc3c19b49eb8992 0x2176025885c93db)) (q (w 0x266a4c0c0491301 0xd141b9425384a6 0x171e1f885c686e7 0xdd21b8c34506e1) (w 0xfbc2684375868a 0x13561f784d489a3 0xd92285c3490a15 0xfbc26943658686))) (q (q (w 0x83e026820e89a7 0x45241cc2511071 0x12c08c41158096 0x45e02581168233) (w 0x1ba204c3eb0811 0xfbc497406f8092 0x24c618c8930925f 0x3fa4cdc3f11339)) (q (w 0x10c08040ff8086 0xff61f183fc8203 0xdb21b5c04706d5 0x10402b436d808e) (w 0x166020805880af 0xd4a1a8c33b06a1 0xf9c25f43538676 0x12f61f384bc897f)))) (q (q (q (w 0x16ca260c3e70981 0xf8c1fd45b387d2 0x16d61f485b487f7 0x7f2208c33f0821) (w 0x10c07e41fd808a 0x7ee02281fa81fb 0x2372466c55b1199 0xd1448048dd8522)) (q (w 0x24162a289049203 0x243a47ec04111f9 0x10544bb490f88ce 0x265e2af899692ef) (w 0x211240dc3491035 0xd2444148458082 0x25be1a0896e9107 0x3ba1eec3e907b9))) (q (q (w 0x26ac4da40ef8086 0x1e3288006933b 0x202328c6690101 0x19b404046658cca) (w 0x104635784108103 0x1992334c6cd0d7d 0x1b3c32546658d9a 0x19b636788e88c97)) (q (w 0x19d234dc6cb0d35 0x1b2c34046758d96 0x104636584108d03 0x197a003c6c5000d) (w 0x1adc355465f8d6e 0x20635b80808d57 0x19c2330c6930cc1 0x1a4c33c46718d26))))) (q (q (q (q (w 0x1a1634986848cf3 0x6a346c6930d19 0xd0c00d43498692 0xeae1d5801a8687) (w 0x6a1a3c3470035 0xd1400d43398672 0xed61da801a868b 0x6a349c6e70035)) (q (w 0x1e6400d46af8f2e 0x1afe3c9801a8d6f 0x6a362c7350035 0x1e9400d46cb8f62) (w 0x1b3e3d4801a8d9b 0x6a373c79d0035 0x1df400d47358e9e 0x1d9e3b3801a8e9f))) (q (q (w 0x6a38cc7190035 0x1e8400d477d8f5a 0x5e00b83ba8037 0xeea007c00f0775) (w 0x1bac1dd40198032 0xdae19e836a8777 0xdaa1b6c33d06d9 0xf941b6436b87ca)) (q (w 0x1ade37a86b686db 0xdc21b9c3ed06e5 0xfb41ba437187da 0x1bae026883886eb) (w 0xd1219cc6e90671 0xfc3494345809e 0x1abe37986ae8d27 0x24021ddc6f50775)))) (q (q (q (w 0x183c4bb46f587da 0x1afe37786be8f27 0x1b2a362c6d70d89 0x1c0436646cb8e1a) (w 0x1b3e38286ce8d9b 0x1cd2373c6f90dcd 0x1b8c3a746ef8db6 0x1d3e36f87668e6b)) (q (w 0x1df238cc6d30e31 0x1bf400d47678e12 0x1df618888108037 0x19f4350858703b1) (w 0x1d23cbc9910c9a 0xd0c21a4799806a 0x5260a483b48f3b 0x10d23d0c27f0571))) (q (q (w 0x116c08c47a58bf6 0x10ca3d4c13f026a 0x180c35047ad8be6 0x189c310848f092e) (w 0x40c0a280c88f63 0x2202408c299082e 0xa0c32648398532 0x37c4ad48e98502)) (q (w 0x1a420280ac9203 0xa6414b83b480d3 0xa4418c88b692b7 0x25de28085fc916f) (w 0x23a4dac61b090d 0x204409a88dd00ce 0x8624f7c0df020a 0xc54047806704da)))))) (q (q (q (q (q (w 0x80416482c50212 0x26d2136c29103b6 0x15f24f8c415098a 0x193a4f9c5c30a0a) (w 0x27d63cf87c70df6 0x14e24fbc5f30861 0x12a432045c38b86 0x27ee35a84bc93f3)) (q (w 0x27f600c80170e31 0x27fe00b80190d89 0x1cd2500c28d0ecd 0x280e00c8017001e) (w 0x6400b800f0ddd 0x281e00b86cc940b 0x16844ffc00f13fd 0x13dc2974a098e76))) (q (q (w 0x194434d836c9417 0x283e470876e941b 0x1132508c1f11289 0x1d3a509c11309a6) (w 0x1db400c800f002e 0x285e05f8116942b 0x1a9a502c7551409 0x1942324c3fb0c92)) (q (w 0x114250cc2f505ee 0x1040904a139426 0x1e0c5014a1b8086 0x287602881249407) (w 0x287e1ab854f0a35 0x1a0a1abc357134d 0xd042f746ab8d56 0xf9c31949a7867e)))) (q (q (q (w 0x57431b4a2187d2 0x19cc0804a2382b6 0xf8c1f384dc944b 0xd1c1a485fc944f) (w 0x10c02081229453 0x183430789fc9457 0x58408f49fd8e3e 0x28be0cb8330945b)) (q (w 0x28c6306860f1409 0x1d6a519c59b0e81 0x3c5034a358b36 0x281e3e685a10032) (w 0x281a51bc5a11405 0x166c3154a078b36 0x1c7c00789fc9473 0x18da4fec60f0c1a))) (q (q (w 0x5c3b34a3b8952 0x28f63ea8019001e 0x148251fc1830655 0x64c3284a418a06) (w 0x291602a81249487 0x21c2523c4190bf9 0x29263e587a30dfe 0x17ba525c93d0db9)) (q (w 0x64c1984a4d8366 0x1bec3cf8870949f 0x1c2c3d7887094a3 0x141c106853a94a7) (w 0x184c31e4a558aa6 0x17a42974a578b72 0x296e27c851094b3 0x294252ec24307b9))))) (q (q (q (q (w 0x16b43194a518f8e 0x29861c385d694bf 0x22d22b4c5690bdd 0x18ca531c1110836) (w 0xbcc31b4a658962 0x29a62fb843294cf 0x276630c831913b1 0x147a535c4c910a9)) (q (w 0x26f2536c35b14d2 0x192a139c2730802 0x193a142c285050e 0x1942200c0f501e2) (w 0xd0a4dec6a10972 0x71a537c293052a 0x103c40b4a718456 0x179c31a4a73881a))) (q (q (w 0x1eb41ea89f694eb 0x29de01c83648f5b 0x29ee2178a798862 0x29f608f899f09b5) (w 0xae246ac29111a9 0x245a53fc27f05e6 0x6f4116491784f2 0x5ec09f425184a2)) (q (w 0x6141954a818196 0xd0a542c2f11507 0x119c2194a8786c6 0x231e2ad88c69513) (w 0x14f2545c5fb0861 0xa345434a8d89fe 0x2a1e1568975051e 0x47a547c3d50a45)))) (q (q (q (w 0xa344374a918316 0x2a5620985fc9527 0x14aa54bc5ad0c79 0x93c4cd4a9986d2) (w 0x171a54dc5e10bae 0x93e2f085d7049e 0x3dc4b585ed0881 0x2a7e1ae8910953b)) (q (w 0x4ea550c49d0861 0x2a8e0728433005e 0x14aa552c5050bf9 0x2aa621f8aa78bd2) (w 0x144555c25b0431 0x2abe0288382955b 0x10ba558c60910e1 0xd3c4744ab38826))) (q (q (w 0x2ac63038ab0956b 0x278255bc3ad06c9 0x11444c185fb02f2 0x2fc08a498388a6) (w 0x114422681771573 0x16f448585409577 0x277e4ef82c69217 0x25d255ec34b0a21)) (q (w 0x12cc499497581ce 0x12a442a4abf8962 0x2b0e05880fc9583 0x20fa562c1f50a61) (w 0xec10f4ac78316 0xdc10f4ac9805e 0xbdc4384acb8056 0x32c1534acd85ea)))))))) (q (q (q (q (q (q (q (w 0x2a41c84acf8392 0x2b4e2c086a095a3 0x277e0b4816d13bd 0xa824f2c9e5053d) (w 0x194432588e9019e 0x35c4744ad58cce 0x10c256bc2a7053e 0x144256cc0cb0912)) (q (w 0x12ac4384adb8bc6 0x6641984add8966 0xbbc0cc887095bf 0x2b861948331150a) (w 0xf2c571c48b0d41 0x188a572c6230c42 0x2ba62458ae78c0a 0x110a575c0f70245))) (q (q (w 0x17b415d4aed8bda 0x2bbe07b83690886 0x2b661508ad90c45 0x12fa578c1770229) (w 0xda42224af38d62 0x1a840d8864c95eb 0x21c42c6826095ef 0x188c31386030c0a)) (q (w 0x188257cc6650d0e 0x98457dc6030b0a 0x2be424584910d4a 0xbc432b86650d0e) (w 0x6c414f468785de 0x2bf6035839295f3 0x137257fc55f0bbd 0x18fa580c0970126)))) (q (q (q (w 0x2c0e2de863d02f2 0x1882582c4c90c79 0x15344d14adb95b6 0x271c58189069347) (w 0x16dc282853a920f 0x16dc2828902960f 0x2c2e2a688c89613 0x1932586c1d304c1)) (q (w 0x17ac28a4b0f839e 0xa82589c29f1623 0x23a43258b1581a2 0x88a58bc1cf03ae) (w 0x15544c44b1980da 0x27262aa89c89637 0x2c76121823f0a59 0x194258fc4c90899))) (q (q (w 0x137c26d809d02ca 0x5a448b4b218482 0x824110813f0276 0x4fc0b4813a9647) (w 0x2c9e084813c964b 0x2ca64c8869506a1 0x22ec44e8311120d 0x1882595c60b1606)) (q (w 0x162414f8b2d8bce 0x125c5694b2f83a6 0x23bc3268621091e 0x34406c85e70502) (w 0x2b9a569c2a7053e 0x2cc63508ae7891e 0x1254599c0d51341 0x75c0688796966b))))) (q (q (q (q (w 0x219a59bc9a1039e 0x223a59cc10d08b6 0x4241654b3b820a 0x9d413389b7011e) (w 0x123425684da967b 0x2d0613f883a967f 0x16245a1c1d313c9 0x180c2c08620968b)) (q (w 0x5c00780ea968f 0x107406084869693 0x107630a8a468183 0x291e308861b1479) (w 0x12c429585e30c65 0xd1429e4b4b86d2 0x2d3627f81ef03be 0x25fa4aac29512a9))) (q (q (w 0x28c10f4b4f8c02 0xa4c1a240a38436 0x4e4015813c96a3 0xa4c10682c896a7) (w 0x131430a864096ab 0x21ae22b886a96af 0x2d6606b80530249 0x88a5adc16f022d)) (q (w 0x43c1634b5d80d6 0xfc41f7863c96bf 0x26dc5af808e96c3 0x12d431b4b5f852a) (w 0x26ee25489ba96c7 0xc445b2c5c10c7d 0x2da61f984d896cf 0x10c421780e10685)))) (q (q (q (w 0x2db61b7839496d7 0x1cd25b7c68d0d49 0x1b2a5b8c293052a 0x17825b9c1dd03d6) (w 0x7bc11143d787ae 0x18d25bbc06516eb 0x2d6a5bcc2f50b62 0x72c3264b5b818a)) (q (w 0x296652c844296f7 0x2df620b80bf0869 0x1a8a5bfc5f70869 0x79c11146a38526) (w 0x21be149886e9703 0x2e0e10d802d0441 0xb125c2c1c90559 0x137a5c3c205063e))) (q (q (w 0x2e2e0c58b89892a 0x2e36025804d0591 0x10cc21883d506c9 0x2e4655e8432971f) (w 0x2e4e0ee81eb068d 0x105c5c985fb0559 0x2aae0e48aaa972b 0x2e5e30b83190c7d)) (q (w 0x177c1e980a90811 0x5d41624b998bb2 0x179421f4b9b8592 0x205a5cec4b111c2) (w 0x25a25cfc34d069e 0x13724b4c54709ee 0x66426f4ba187f2 0x44422a4ba387f2)))))) (q (q (q (q (q (w 0xd9421a4ba58836 0x21be00a886e974f 0x14ea505c5471415 0x88a5d4c5070406) (w 0x113202ec27500ba 0x2fc1a44bab8bf6 0x2eb621784310072 0xa4410283150589)) (q (w 0x28c037821e975f 0x26dc4f0808e9763 0x21c037889e93c3 0xdc602783709767) (w 0x99c5d9802d0435 0x2a32016c89f040a 0x15744894a8d8aa2 0xb125d9c35b1227))) (q (q (w 0x2ede1818bb58522 0x110a5dcc2091519 0x151c2894aa7954e 0x5c3654bbb89ee) (w 0x14525dec7d90032 0x625dfc34f03ae 0x4f25e0c499093e 0x2f0e04280670232)) (q (w 0x10ca5e2c0f71521 0x2c9408c4bc786b6 0x2f260f582ac8233 0x92c1074bcb81c6) (w 0x11d426a424b8446 0x1f640078bbc89ab 0xdce0278372977b 0x1bd21bac04f06e9)))) (q (q (q (w 0xf643cc46f5809e 0x291e30c8a468f33 0x27fa408c0df1021 0x14142e149ff8e76) (w 0x27ce30989f28b87 0x2c2a519c5a31465 0x154c5844b0b8b36 0x28262d18a089613)) (q (w 0x27c2480c41b1201 0x16741ab49f18932 0x287e27f8a1e86af 0x2532538c29714e1) (w 0x15745bb494d89fe 0x277e19089de96ef 0x2d32437c01310dd 0x2e344504b4d8aa2))) (q (q (w 0x294e3eb8a529143 0x2a4a539c33f14e5 0xcec5944a93802a 0x2d7e0088b5e9653) (w 0x27425d6c5f71759 0xf9c4de49d187ce 0x10060218400937b 0x2afa56ec3e715b9)) (q (w 0xcec5cf4abf87ce 0x2c8e2aa8b22973f 0x14fa590ca271641 0x29c25e6c3ed07e2) (w 0x104c4354a718a12 0x9b6009826c90d7 0x27ba549c0131525 0x127431549ef8022))))) (q (q (q (q (w 0x29a428d4bcf8c22 0x2f4e2fb851a97a3 0x2f5630c857305a9 0x89c2ca85b70af9) (w 0x16942ca8a3c97af 0x1eb63d68a4697b3 0xa5c28381db1331 0x16742c88a3c9333)) (q (w 0x19ac33b8100948f 0x271620d89c48203 0x188a5edc5910a39 0x2043634bdd8912) (w 0x18dc12486328d8f 0x2f860e982a697bf 0x2f8e25482ed1325 0x2f962ef83d30bb1))) (q (q (w 0x23a25f3c5f516cd 0x3541534be981b2 0x283e507877097d7 0x23825f6c27f12d5) (w 0x7242894bef8c02 0x2666101899897e3 0x1962339c6731585 0x267c31b4bf39322)) (q (w 0x2fd62f582b6933f 0x2fde5cd8baf011d 0x26aa5e6c5551799 0x190a5fcc55b04ee) (w 0xca25fdc3ef07e2 0x1f645fd8bfd85da 0x96c2ef4bfb90d2 0x156c1f583f117f6)))) (q (q (q (w 0x74c16f875497f7 0x24125ffc57f120a 0x74c2894c0183a6 0x21d42a182e50eaa) (w 0x13dc2bf83eb07e2 0x7244824c038fa2 0x301e3058b60980b 0xec41d98bff140d)) (q (w 0x199a5e6cbcd0fa2 0x2ffe336825d04be 0x1f644988bfb0ed9 0x2fee1f783f111fe) (w 0x1f545fc87830afe 0x2f341d983a90b56 0xbcc15b4bcd8e76 0x96c4344c0984fe))) (q (q (w 0x155410489ab0eda 0x26ae0e989050fa2 0x1d52603cc070fb1 0x16ac60382df1356) (w 0x15fc1d983a90a1a 0x2fec52349ab8e76 0xecc4d587cd140e 0x26ae5e6857f0762)) (q (w 0x1f342d585551805 0x1e0c13b8bf90bbe 0xfac1d483f11356 0x23fa1d9c73b0766) (w 0x97c43849ab8afe 0x2fe605882ba979b 0x17fc3008b610fb1 0x168c5ec857f0c42))))))) (q (q (q (q (q (q (w 0x1f621d8c3b30762 0xfbc1f886011262 0x2d8607684548767 0x17725fdc45b10a9) (w 0xfac1f8878304ee 0x156c3e647838762 0x301e0cc86569807 0x1774321825b17f9)) (q (w 0xec41f583ef07e2 0x1ed454c87d097fb 0x16043e685590a9a 0x1ed62a185650ac6) (w 0x1f3413788b10e75 0x6f411d47d18ab6 0x1bc03a86b70432 0xab407380e901c2))) (q (q (w 0x1f44458873b03ca 0xea42ad855f0f9a 0xecc14483b10112 0x288c04c88708113) (w 0x158c12183cb08de 0x18d447f89a50656 0x180417988690c6e 0x1bc41f08bfd0fb2)) (q (w 0x2243b681bd8f2a 0x2c43cb40898f06 0xf8445387a10362 0xea601287950de2) (w 0x1db41d482ed0c89 0x180c1d987d9053e 0x269447785ff0c0a 0xfc44d086270c46)))) (q (q (q (w 0x12543e443a987de 0x2243aa822f0752 0x3440e788168767 0x2ce43e287b5074e) (w 0xfb41f080d50e3e 0xfb61e587950de2 0x18d431982f70979 0xfbe35085630f6a)) (q (w 0xfb414f88e90d66 0x18043ca86f107c2 0x135c1178ae70796 0x1f6447f81bd0eda) (w 0xf841f741bd97fa 0x2b9c35986010f2a 0x1bc40de82a111d2 0x23fc1e584d70f2a))) (q (q (w 0x300a0decbfd0fb2 0x36415343e183ae 0xea41d981bd07c2 0x1e0c0448755045e) (w 0x1cec5978c02837b 0x2260448755037a 0x17720dec25f15bd 0xfac1f8833104b6)) (q (w 0x1f243c181910762 0xece04e88708753 0x20521f0c2f31031 0x1f541d483b10c22) (w 0x96c4ab40898112 0xfac1f885d68753 0xb22044c0890762 0xa2415643b1820a))))) (q (q (q (q (w 0xfb60f688c687d7 0xd1a1f7c0ed0889 0x2fa415343f1882e 0x1ace24b8626897b) (w 0x10fa327c1b10c9d 0x2e1428946b786d2 0x33c06b86548de3 0x1c7e148894a8cab)) (q (w 0x284c02584751759 0xdbc22c88b510aa 0xb2239dc5070bee 0x1db607687558522) (w 0xf0626d83c109b9 0x1d123c1c35b086d 0x23523caca330b3e 0x11643fc47b581da))) (q (q (w 0x141430c8bd68f8b 0x1f3623f85fc8f93 0x1f4605280ab0441 0x13fc5a689271761) (w 0x10c44608a768fab 0xe421847d9885e 0x15443ea4a13885e 0xbc01584368fab)) (q (w 0x1e5a015c1e7043a 0x2d3449f4a77839e 0x145c1a58436927f 0x185c14b89868a2f) (w 0x1941ac8b6c930f 0x23e044808e80cb 0xc121acc0890ef9 0x22441943058112)))) (q (q (q (w 0x20ce044884c8efb 0x227240dc0891035 0x224450484d8112 0x9960448264913b) (w 0x2362450c08911a1 0x22447348d18112 0x239e04489b291b3 0x26da053c089014d)) (q (w 0x22400c49b38112 0x9b6044826c8033 0x5a4dbc08913dd 0x22400740178112) (w 0x245e0448916801f 0x2c8a4f7c0891655 0x2244c14adf8112 0x241e04489069307))) (q (q (w 0x2d7a4f0c08913c1 0x2245a44b238112 0x2cf60448b3c9657 0x2fda5a4c0891781) (w 0x104c3e240898112 0x7a427f882e8f8b 0x2d7e40084c0905f 0x6a578caf10899)) (q (w 0x10842904b6d8532 0x12945014bc18bee 0x2fa62de853a97af 0x7d45fbc2ed0595) (w 0x300e1208ad497fb 0xb2a605c0cb023d 0x1142606c04b009a 0x28da607c04b009e)))))) (q (q (q (q (q (w 0xa442fe4a378b26 0x304e00c86be9823 0x10da608c6171821 0xa4446f4c1586ba) (w 0x305e1ae834291bf 0x30661b085a90a45 0x22f260dc5030bf9 0x1b3a60ec4a50b4e)) (q (w 0x307e00b8019001e 0x308600b80190685 0xd8c1b08c238776 0x3c00c801a984b) (w 0x643734c27802e 0x10ca614c00f002e 0xd1442a4b2b9656 0x115c5a4800f002e))) (q (q (w 0xa545a84b49893e 0x30ae20d85fc96a3 0x30b6252849d1779 0x147a39dc73b1129) (w 0x30be30a8895984a 0x2a32618c205011d 0xb32619c20916a2 0x309a61ac3190522)) (q (w 0x30cc2fe4c37894a 0x30e62a884ff124e 0x2d4261dc61312ed 0x17e4104853d1706) (w 0x30fe2cb8520987b 0x14fa4f3c9e71609 0x2d22582c5550b7a 0x1bd429d4b498932)))) (q (q (q (w 0x15544f346f58a82 0x158c52e49e78b7a 0x29c01b821894bb 0x31060308b530276) (w 0x4d2621c551124d 0xb2461e8acb014e 0x311603082090596 0x4fa623c4d10c89)) (q (w 0x12a4321405b80b6 0x312e17685ad1893 0x232a626c9771849 0x239c45048cb8402) (w 0x83429e4c4f971a 0x314e30a8c2498a3 0x175c62ac0ab0bb1 0x316648b880298af))) (q (q (w 0x3c00b80190d99 0x70e0e1857c98b7 0x4fc0858067011d 0x5c38c4c5d8272) (w 0x3186176832a98bf 0x4ea631c207011d 0x2ac2044c65820e 0x1854267863c8157)) (q (w 0x202e2aa880a98cf 0x23a46ac10d11a9 0x3052634c1a10336 0x2cf41104c6b8912) (w 0x184c4e64c6d8412 0x31be1048b3c939b 0x2442638c405138d 0x824165491186c6))))) (q (q (q (q (w 0x2a345a882c898e7 0xdfa622c209188a 0xd2c2ed8c7587e6 0x3c00c8c5e98ef) (w 0x30ca63cc4a518bf 0xd12619c5f91886 0x43422d8b391546 0x310e0e9873e9547)) (q (w 0x31ee1c088f900ad 0x3945a888d30d9d 0xdcc036888f0276 0x234e086845b1672) (w 0x31f607080e91451 0x2a92628c50718a1 0x7ac5c74c7f8c1a 0xf743194c81855a))) (q (q (w 0x4bc62c4c8397be 0x152c2894c859736 0x12f625e829e990f 0xa82506c3e51419) (w 0x2e656180fd0172 0x2c52541c2f71505 0x6343284ac38506 0x63c5d04b1582fe)) (q (w 0xca413e894e831f 0x8840e4825b053e 0x8240368557117e 0xb142fc86f4929f) (w 0x238431982ed0b5a 0x2ed25d0c4b10412 0x644644c32b05da 0x2e346424c8b8412)))) (q (q (q (w 0x321610482910eaa 0x2e842f2876d0881 0x1db63c284b10412 0x28125d0c2590de9) (w 0x97c1984c8d8b42 0x10c0238444991f 0x1e6c258843e9923 0x4d2649c33d067e)) (q (w 0x30c41654c959236 0xd1c3ce4c31981a 0x325e1b483808f3b 0x219264cc3691739) (w 0xb1a432c79d0912 0x16bc3524c9b85da 0x2ac432b8b3f0c66 0x32761e08a270dee))) (q (q (w 0x64464fcc9b0655 0x21c2651c2911943 0xbd404e8ab111e2 0xcac26e83c11506) (w 0x12c40c88b3f0662 0xcac17a8c9c91e3 0x1edc0c8818f1506 0x13741e083b2994b)) (q (w 0x64417b85af0662 0xf9431b863316f2 0x110422285e5081a 0xece6498ca51922) (w 0x1a2c06c8b7b04c1 0x286404082a1053e 0xcac0c785ed05ea 0x2b0c19884411506))))))))) (q (q (q (q (q (q (q (q (w 0x1f3c3de87df0322 0xecc3ae87030f4e 0x1b9c27e89dc8767 0x8640fa82010a5a) (w 0x1e6c37b84bd0392 0x97c170873c8d17 0x18c43458a1913bb 0x2b0c4ab825b0656)) (q (w 0x1bdc3db85490322 0xf9c25887df0eae 0x41409784670766 0x321465180ed021a) (w 0x12c45a787e0994f 0x328c076810d0766 0x328e6428ca708ce 0x14ba653c1ef118d))) (q (q (w 0x17942f4863717fa 0x15241b48bfd887e 0x116c3c284670efe 0x32a66518c850f16) (w 0x1e142338af50efd 0x1e2c65480ed021a 0x1e12654cca3190a 0x328c65484b108b6)) (q (w 0x32a616f87f29947 0x1f82655c0e30559 0x326c4c987bf1932 0x328c22d828905be) (w 0x1fb44598ca89933 0x36c0a84c9b8e86 0x10d435284890ce2 0xd2c1a6834f0b06)))) (q (q (q (w 0x6440a088891776 0x1f7405784171102 0x1e6c3db873d0dce 0x32641f384ad0962) (w 0x7940f581ed1936 0x39c15681c903ba 0xa2414d8c850236 0x36e2338ca308b6)) (q (w 0x7ac37384b110c9 0x50614482ad03ba 0x19c60ee81eb0dcd 0x434082812b0281) (w 0x36e65180db0096 0x17940fa8bf70c6d 0x7b43c4843f1416 0x1dfc1b480e7055a))) (q (q (w 0x12c423387850512 0x1e2c651845b0f0a 0x1cd20a0c0db190a 0xab4432c1dd03d6) (w 0x36c0a081050256 0x7ea06dcca30512 0x14bc0a0c64b0cfe 0x179c2f5828116f2)) (q (w 0x2b0c153829f01b2 0x326618b88a297ef 0xbb43188ac50595 0x2c740d889f4958b) (w 0xefc014896f0a5e 0x4d402883830702 0xcac194817b031a 0x12dc25d8bf7158a))))) (q (q (q (q (w 0x15241b48ac317fa 0x1e7c3e382af0f72 0x326e23387db0df6 0x2fdc1008aab0651) (w 0x37c5fe801b158a 0x1ee42a4836901ca 0x1f6c37d879f055e 0x23a099cc9b0266)) (q (w 0x8044518317132e 0x4ca555c8dd0dfa 0x4ce3f3845b08ce 0x245c64dc83d0431) (w 0x17b42f4852f03ea 0x1ee42a483690886 0x119c3ed87590dfa 0x3b40868109025e))) (q (q (w 0x32143f387590266 0x1fa2099c0db0f0e 0x1cfc3f288b305be 0x39c15681e503da) (w 0x7ac00d4ca38512 0x328c0994cad83ba 0x32b415640db81b6 0x328e10282188267)) (q (w 0x32be0ed82650431 0x32c620780b10885 0x110c06c84b30ce5 0x17a427e82a1087e) (w 0xb2c0fa852f0bd6 0x644561832b05da 0x1ebc38582af0236 0x862339c3690a92)))) (q (q (q (w 0x20f43868cb3922e 0x17b42f4852f03ea 0x3b4084812f0886 0x119c3e083690a92) (w 0x119c3e086730fea 0x321422d87e30fea 0x32d606d878f0fd6 0x19b465bc6c10b69)) (q (w 0x2414123834d0b06 0x26544b4852b0a2a 0x7b43a387f109ee 0x39c15681c903ca) (w 0x1ebc3e0854906d2 0x119c3f187eb0fae 0x1fd465a87610512 0x36e06d8c8508b6))) (q (q (w 0x25462fd8b5112a1 0x1372642c3f309bd 0xf245944cb5813a 0x32ee25884409973) (w 0x4ec09c80a11139 0x18c5a84cbd821a 0xd6c2ac838e80c7 0x28a40e08862997f)) (q (w 0x4342098755171a 0xdca0e0c6110522 0x260c65e813b00c6 0x1fec4384063821a) (w 0xb743a24cc18782 0x331633b80b89987 0x2f5a663c1610881 0x4344c14bd7893a)))))) (q (q (q (q (q (w 0x332620283969307 0x10fa665c2e10e59 0xfbc5fe4ccd8816 0x333e2a4836917fb) (w 0x1343aa4cd18962 0x3b46504cd38096 0x28621d9c4b10766 0x24403381050d16)) (q (w 0xbb431888a1058e 0x96c1958ca50522 0x15244ab81911586 0x1f7c3e186f70f36) (w 0xeca345c7570f6e 0xdcc4c1868b0522 0x2dda1d9ccd301b6 0x2544102844f125e))) (q (q (w 0x4f416382cb0bf6 0x702345c06d021a 0x1a2c0538b77111e 0x1b4086813d19a6) (w 0x104c4478aa28383 0x434345c8ad021a 0x2a444e4aa380da 0x22a45378105027a)) (q (w 0x232c1cb839506be 0x1f72650c06d0aba 0x1f2c37f87a311e2 0x2a8c1ba8ca10fda) (w 0x329666980db0766 0x335627b85450a5d 0x4341d9806d0d15 0x23c61f288f08d17)))) (q (q (q (w 0x24429686311939 0xbb416288a103ea 0x255c1958b1d0522 0x32766498a830322) (w 0x23c266bc8d71151 0x32742588bfd1922 0x23c62a284f71926 0xb1c1c88105182d)) (q (w 0x137417683f30d46 0x12c40c882910656 0xdd403688f10fbe 0x23c62af8cc88723) (w 0xecc3458cd30721 0xe5a1c8c0db194a 0x12409d43b38abe 0xd6c2ae83948d17))) (q (q (w 0x335a60bc06d17fb 0x1b42af8917121e 0x22b46208344993b 0x4344c1895518e6) (w 0x141c5d04ca58412 0x15445a688be9743 0x322c1c84cc98412 0x70466a87888723)) (q (w 0x1d540fa898306ce 0x260c1b9810d01b6 0x1cd20e0c78b01b6 0x4ec447898381ca) (w 0x3272645c06d115a 0x1b8c64581050212 0x1e142588ccf0efe 0x36c3c581c106ea))))) (q (q (q (q (w 0x704652876c8383 0x70606d83910dc6 0xd123b6cb4f0ebd 0x1e32645c88f01ca) (w 0x7041c88cd3969e 0xe466578c428383 0x2b1448dc91b0279 0xa84540832a958b)) (q (w 0x110c55385ed0c62 0xda42a48ac501da 0x16bc57b4a81999e 0xa44b7852b0a5e) (w 0x1441c08383077e 0x333c5fb84b71502 0x2b0c157854906d2 0x394555801a877f))) (q (q (w 0x25be036813b111e 0xdcc1df8b390fb5 0x1bec3cf87c70f72 0xdd464e43bf8fce) (w 0x25bc08681050212 0x1e1c37e80db077e 0x6a1dfc1c10eb2 0x25be5aa82c9052a)) (q (w 0x6c0478ba10d45 0x19c4b781050212 0x25be10486fd00c2 0x39415383910035) (w 0x32240bd813f0196 0x1f943aa81050212 0x1e1c4a78371151a 0x1bf4652896f0412)))) (q (q (q (w 0x36c0e08759077e 0x374082813a8383 0x140c16781c68723 0x10ca1dfc2010d46) (w 0x12c0ee8b930686 0x39c09d82ad1796 0x7b41f88b8e8dfb 0x12407382ad03ba)) (q (w 0x1bf21f8c06d00c2 0xe4614483f10722 0x2c4a0e0c0db0382 0x1934590475583a6) (w 0x14bc24480d90362 0x17a421882a1053e 0x3b4221840b0bda 0x255c3d7870b0ce6))) (q (q (w 0x152419583691586 0x19ce1c887610322 0x1b2c2f6898d1145 0x32c06f80e50542) (w 0xda419582ed0ce6 0x1f041b98b390fc6 0x1fd41c887610322 0x18c4568c8a8ce7)) (q (w 0x18e036810d1672 0x2c940d680a90765 0x22aa1d9c06d027e 0x39415386cb0392) (w 0x96c1d980cb01be 0x1b403183750662 0x1d843f581910ce6 0x7043c780db0722))))))) (q (q (q (q (q (q (w 0x9f40308c9a80c7 0x1a8c16281050d96 0x96c19582ed18e6 0x64403182090662) (w 0xe443b0878f0fd6 0x10ca031c1c101b6 0x14fa06dcb8f0076 0x32d20e0c5ad03ea)) (q (w 0xa2c43143b38132 0xd601a83648ce7 0xaf24a7cc250869 0x301a4b7c043008a) (w 0x127461b4a81830a 0x2aae12f832e951b 0x8fc1218a75056d 0x209614c8824958b))) (q (q (w 0x176257bc49d1849 0xfdc32b40ab8156 0xfde2d983dd0d92 0x2e863d58601134d) (w 0x260a4cfc99f0f41 0x32c4104bf781be 0x19d633a80fe980f 0x30de47481cb053d)) (q (w 0x199a621c1df0e9d 0x310a0dec64b037a 0xf9c31c4c4383de 0x27426f4c8987d2) (w 0x25962a289649917 0x4ea64dc503118d 0x19ac6624c9d80c2 0x179412183b30882)))) (q (q (q (w 0x1b7450786390652 0x2a0c3b784b10ed6 0x7440e5864a941f 0x63c3338651097a) (w 0x1b74170872f1586 0x2d0a652c76b0eca 0xbd46524cb58a96 0x1da42588a83141e)) (q (w 0x46c22d84670ede 0x8cc0394cc580c6 0x5440a980d9078a 0x199433d86630286) (w 0x2c8404e84bd0cd6 0x2c5c25e407389be 0x326a0a1c6670ca2 0x1dcc06f874f0392))) (q (q (w 0x50c2188a13097a 0x1cc12f84890ca2 0xbd41708b3f0e5e 0xcac561833105ee) (w 0x104c3b587650dba 0xd6c44141518322 0x12f43b981c9118e 0xcc412f86510286)) (q (w 0x1b7c3b587650dba 0x136c0728c6a878b 0x1da43978191078a 0xbdc17a8ca505c2) (w 0x5443b78a0f0962 0xf84031811b198a 0xf1653c8ab282a3 0xcaa331c2df0e91))))) (q (q (q (q (w 0xf84331467b85e6 0x1d220a8c15100c6 0x7b46404a0f87c2 0xfc437e4a79855a) (w 0x1bf420b8a78962f 0x1dda37ec0e707e2 0x18c0a883e1169e 0x31ae1458b1682a3)) (q (w 0xf542538475138a 0x116c20984330862 0x74c39849c581ce 0x32963c48c8185c2) (w 0x3316209845b1222 0x25b266ac2e10e61 0x20ec3984c819902 0x14044634cd785c2))) (q (q (w 0xa7c0e48cc5171e 0x280c031876304fe 0x10c42528151093a 0x1e22662c41308b6) (w 0x10cc662835b1902 0x116c20980630ec6 0x1d8c13f896102a2 0x199a640c06302a2)) (q (w 0x3ec123864b031e 0x1e8431c81b101f2 0x331601284b1114e 0x199c32581cb19a9) (w 0xbec17c818f1586 0xa8414f8025198a 0x9fc370877b0f02 0x1d8c64087850962)))) (q (q (q (w 0x23ea662c15100c6 0x33143bf4cd58a96 0x336e233815119b3 0x18c66ecc070ec5) (w 0x14fc2ab8cd899bf 0x10fc1b385290f16 0x18e40fa85e50b5a 0x1d8c25888a711c2)) (q (w 0x544640878500c6 0x2a8620a8aa099b3 0x10fc1b38bfd1949 0x1d8c13f829f00da) (w 0x26c0a14bfd80c6 0x12243c484d909b6 0x102c219843106b6 0xbe4662877f17fa))) (q (q (w 0x337c66d8cd905f6 0x1d8c370877b0f02 0x32043c284b100c6 0x5443a58cd302a2) (w 0x5460a88cd305be 0xab25fec501187d 0x6c06ec28f01ba 0x26406c89f4987f)) (q (w 0x2c40d8823f02fe 0x3024194832b0542 0x9fc179896d0f42 0x32060e4896c93eb) (w 0x1e1c03189f50ee1 0x80c10e49f582a2 0xb7c3ac4ca583b6 0x334e0a889f5198b)))))) (q (q (q (q (q (w 0x17bc60485270c69 0x264a293c27f05e6 0xbcc29387a10876 0x158c52845278c02) (w 0x23fc04c82430796 0xbcc4d288690656 0x264c31a84bb096e 0x1f6c300877105e6)) (q (w 0x1fa44fa8759138a 0x18c0a8878719a6 0x26411f864e82a3 0x193e194832b114e) (w 0x1faa0dec1cb0379 0xb843a349c59032 0x2b0c06c896d037a 0x1f5c3d7870b0542))) (q (q (w 0xbbc17887eb04fe 0x1e3c0318779138a 0x39444149c582a2 0x271416f876093eb) (w 0x2c432749c582a2 0xcc2058c0250f42 0x193e0c88ac300e6 0x2a1457d8bcd15c1)) (q (w 0x186c30c894e94a3 0xbbc327494f8be6 0x25b431180b10c0a 0x1ebc38582a1150a) (w 0x12543f5827f0fae 0x1de43f589c50fee 0x193e0a8878f00c6 0x1634570825d14a1)))) (q (q (q (w 0x180c30282dd0e8e 0x1ebc38586230c4e 0x18c3bc87eb0fae 0x27143fb864f0ec2) (w 0x1fdc24a81510f1e 0x18e0a887eb138a 0x5465428bff15c1 0x2b52327c8e9053d)) (q (w 0xcba4e2c0950042 0x1472556c125155a 0x14410e4ae18a02 0x10442f74bff83ea) (w 0x2bec5e6441191d2 0x334e2d685da979b 0x176a66cc2450a59 0x32ca66dc59b0ab6))) (q (q (w 0x32142ee4cb39736 0x33862c0861e99bf 0x113a671c2dd0e1d 0x1782672c41b0222) (w 0x10c0804ce78b3e 0x33a60f188ea8203 0x2f32675c1930ccd 0x7ac3624bcd84ba)) (q (w 0x330a676c1e503ba 0x68c09f4cc385be 0x33be60688a100ce 0x14aa678c631154d) (w 0x222a679c33d0682 0x2541c1488b8abe 0x2aae0c68aaa99eb 0x241267bc1dd0ecd))))) (q (q (q (q (w 0x206c28d4cf98afe 0x4fa40dc55b0b36 0x92c5644cfb80ce 0x33f61ba888a8497) (w 0x2ec2251c4a30c55 0x80410d4acb9596 0x245c5ae808e99ff 0x81410d4b5d8abe)) (q (w 0x34062af891716ba 0x1442681c1590161 0x290a682c33b0682 0x3c6094a438306) (w 0x60c6754c13802e 0x341e671871099d7 0x25b2684c263011d 0x29fc19588211a06))) (q (q (w 0x340e14282b894ff 0x342e0258113011d 0x332a686c2830541 0x19c10c4ccb85be) (w 0xd61ec80349a1f 0x2f621ecc59b148d 0x14343ca4a478b46 0x2a362508a8c8f2b)) (q (w 0x27525d6c04b1759 0x153441749d58342 0x23c603588f0905f 0x283254fc467153d) (w 0x155c0324a0d808e 0x2f660098cae80cb 0x3112044cb8d0111 0x2462045518aa2)))) (q (q (q (w 0x2e365c68cb29883 0xfda1dfc293077d 0x289c66043f787d2 0x1ce1208072988b) (w 0xefa044c2910111 0x7440de43bf83be 0x17d44a086f4837b 0xae237ac2090be2)) (q (w 0x32be0ac8a230bce 0x28a600780191451 0x16253aca7512d5 0x71428540598cba) (w 0x824166457b8af6 0x33062c385109967 0x11e02380450a5d 0xab267bc1eb19ed))) (q (q (w 0x1c62688c0e303e2 0x2e3a689c0e901c2 0x2c4268ac06d00c2 0x16a588c29f0696) (w 0x32c550405b81ca 0x186c612842e9a2f 0xd0a68cc5f30c32 0x39421b4d1b8076)) (q (w 0x39460a4d1d86c6 0x82e10582ca982b 0x347e2af891711ad 0x27d645789f514d9) (w 0x2f6a690c35b0aba 0x70415e4bdb8a02 0x10fa0e0c0f714ea 0x2daa691c46f081a)))))))) (q (q (q (q (q (q (q (w 0x2bb44b54b6b9426 0x186c6124aed81ee 0x349e30d85fc9a4b 0x34a607480e10035) (w 0xaf2695c59d0a35 0x1a9c1fe4d2d83ea 0x18644bb4d2f8cca 0x16342c286a492ef)) (q (w 0x3092699c48b1a63 0x11bc52e4d3588da 0x297647f89a50796 0x121a69bc59d0a45) (w 0xa9a42ec45510ba 0xa641a24d398392 0x34f602a83829a77 0x34fe2fb850716d5))) (q (q (w 0x308a622c5af1889 0x308e509842f06aa 0x31f254ec4b11539 0x147c53685f10a06) (w 0x35061ad855d03da 0x350e04a825d1089 0x230a6a2c2891295 0x2438c4d4780da)) (q (w 0x27a42ec4d498022 0x351e2af8d469a97 0xa9a61bcc370c99 0x126c51c4d4d83a2) (w 0x2544044d4f8c1e 0x288430087d29aa3 0x9843728b6e9aa7 0x35440924b6f9012)))) (q (q (q (w 0x35562c386269aa3 0x1e7c3d788e30f35 0x6de0db82ba91c7 0x9426abc58d0c4d) (w 0x1bdc43845798af2 0x18142f74d598f36 0x193414284bf036e 0x19ac32886670d6a)) (q (w 0x21ce2408872836f 0x21c26adc197144d 0x293e57d8bcd149e 0x28b26acc7c31ab1) (w 0x5946634a2d82b6 0x357e2de86449abb 0x35860b9848109a1 0x18aa6b1c0171451))) (q (q (w 0xeec6b14d658b92 0x211604a88449ac7 0x144a6b3c50b0bf9 0x20843bb4d6983aa) (w 0x23042d388c89ad7 0x35be0768cb29adb 0x281a6b8c3190589 0x164c6134d738b26)) (q (w 0x1064267885c984f 0x128e2d084a290bb 0x35d605380a10441 0x2d92484c4051211) (w 0x28225b2c08f11b2 0x75c5874a098b26 0x25b40e88ad4961f 0x29ae22b8a6a9aef))))) (q (q (q (q (w 0x35de4b681cb1aed 0x16245ddc1d31775 0x35ee0e5896c9af3 0x35f615080cf186d) (w 0x35f26bfc60b1471 0x18145724d7d91d2 0x17c46174d818d42 0x1e8607687a0985f)) (q (w 0x26726c1c1df0435 0x8245824d8587a2 0x34ae6128d2a960b 0x361e07684a90889) (w 0x34260518d090435 0x1ba6c4c0d51041 0x2334411852306c6 0x362e0f4859f0ab6))) (q (q (w 0x157c0f4835b13ad 0x27ae22b89ea9b1b 0x1a726c7c8db0a39 0x17d4322469d852a) (w 0x2b862cc8ae09b23 0x20aa6c9c2ed104d 0x65c198825f0d0e 0x276411688b69b2b)) (q (w 0x17824ecc8df16b6 0x318c4f34d978b3a 0x13a40b48373080e 0x295c5a489eb13c6) (w 0x104c2278c0f14d6 0x6da4f1c4570992 0xcf41f2801f019a 0x110c08f81230882)))) (q (q (q (w 0x292c24b8d5901ee 0x189c2f385e50c0a 0x2d5c61241b78c42 0x7b42ad8bdb0a46) (w 0x16242c68ae71492 0x135c31681b70afe 0xcac17782f115f6 0x156c41b41b7991e)) (q (w 0x29cc3b981b903da 0x125c2c482350462 0x17942f486230c42 0x110400f80510bda) (w 0x5840b28a2d0246 0x97c12e832b1266 0x1dac3b7833104b6 0x18b463081b70dba))) (q (q (w 0x97419441b795f6 0x12fc22041b985de 0x1102118c5e50c0a 0x1884698840d08de) (w 0x195c35a82310c46 0x6240db42318cd6 0xbbc1788808836f 0x48c198832b012a)) (q (w 0x1cf407b8189106f 0x6dc36a87390e5e 0xbc46bb41b793c6 0xcc412f825d0656) (w 0x1f0c3cd875713cf 0xcfc22149eb8dee 0xf9c2224b49867a 0x2d24118c23107ca)))))) (q (q (q (q (q (w 0x9741958a2b05e2 0x27ac07b833104be 0x35da4f5c4d70c5a 0x1f0c3cd87570372) (w 0x9fc49e4b578dee 0x2d240dc82310db2 0x60c0c98b5701ee 0x24f626b862d13d6)) (q (w 0x110402885ed109d 0x24cc0b081650246 0xcac12d825f04ba 0x74456b484f8662) (w 0x62442749eb9afa 0x1dbc59787730ab6 0x24f436e876b0e92 0x64c41b484f8c5a))) (q (q (w 0xbbc17881b115aa 0x35c5f682bb12da 0x1cf413f80f70542 0x1ccc39c872f0e5a) (w 0x278c0db884f0daa 0x110c207864c836f 0x242c3f9836903ee 0xddc15d837103ea)) (q (w 0x19443338845050a 0x97400f82ed05e2 0x48c08f832b04be 0x1c1c3d587d30662) (w 0x278c0c487e101ee 0x6de0db87770e8a 0xb52427cc4d1a6d 0x71600a81c510e6)))) (q (q (q (w 0x71428581ed109d 0x16f420985fd0a86 0x16e432084cf1ac6 0x242e30b828b0c7e) (w 0x1f9c3d387cf1b29 0xad4485852c927b 0x13d4176863f0b5a 0x185c209828b0bfa)) (q (w 0x181405b85ee96af 0xf943338bcd0c96 0x33cc29582b103ee 0x47c00f890b1086) (w 0xef449e8b570246 0x16e426784f51ac6 0x19042fe85ad0b7a 0xbc430b828b0c7e))) (q (q (w 0x28ac195825f05da 0x6240dc84130662 0xecc30b89f88563 0x20ac51782ed0d0e) (w 0x1cfc39c87330daa 0xac60db82b11087 0x1d643cf87c713cd 0x15241fd490b9456)) (q (w 0x1a1c3328cf30d4e 0x242c51383c109ba 0x28ac198893d04be 0x35da485c2f10372) (w 0x1d643cf87c70df6 0x12a44858193032e 0x18fc32085ad0b7a 0x242e0dc82ed05e2))))) (q (q (q (q (w 0x1e7c3e389eb1485 0x20ac4b7832b0eb2 0x185c485493d8372 0x6dc1588843127a) (w 0x210e0c98c8e8563 0x1bec3ed80f70461 0x20043cd490b8f3e 0x28ac6ca833d067e)) (q (w 0x28fa49ec197144e 0x24f448549e785e2 0x242e4f381b91086 0x1cfc07b8197106d) (w 0x242c36a87390e7a 0xac60db862d0562 0x24cc41bc165107d 0x65c3b586dd0c5a))) (q (q (w 0x20ac517825d04be 0x6dc158872f0ee2 0x7b42ad884e8563 0x17f42ba85bd0a16) (w 0x133c0e28d630826 0x18fc32085fd0b72 0x104c17686170516 0x6f44b641c58656)) (q (w 0xa8412e80cf13ce 0x1f4c3af827f0662 0x15d60cb87070f56 0xdc40fb89c90fe5) (w 0x33415d83770c96 0xbb400f8285108a 0xcac091811f0cce 0x210c198825d0ffe)))) (q (q (q (w 0x3dc38387ab0fa6 0x65c2ba81c50fc2 0xac43a287770fd2 0x1b1c2da41b7836e) (w 0x357c1b941c587d2 0xf1c28842b1888e 0x1b1e0768c0a8aeb 0x14ba422c2890589)) (q (w 0x18a427c3690a92 0x88a485c1a318d2 0x27260f6893d8ab6 0x134423f83b91acd) (w 0x27e63098aa488ff 0x189a51fc169022d 0xa245e44aa58b12 0x2d1c57d874096af))) (q (q (w 0x302e0f183469793 0x10d461d8c530bf9 0x302e0f88c0a9877 0x314e3a088890e85) (w 0x4ea345c04b0d15 0x17ec37e41198232 0x162449d4c638862 0xbe017824a991f)) (q (w 0x92e2038a3b09e1 0x24cc19e86b516bd 0x59404e88710cd6 0x289c1e185e50c06) (w 0x189c3118ac709be 0x28bc1208a2b15ce 0x28be0cb8495134a 0x21c418080f71691))))))) (q (q (q (q (q (q (w 0x189c31183c30c06 0x137c260866b0d22 0x289c515866b0d6a 0x19ae0cb84db02ca) (w 0xb32348c5551219 0xfbe31f85f507de 0x2f6235ac55b19cd 0x2bec572490d8402)) (q (w 0x18e41208ab096bf 0x3ec5064ce78c66 0x2192506c441087e 0xee42d54d3781c2) (w 0x115c5594d5f875a 0x33c667884449acf 0x1d2a6bbc55517d1 0x94a567cd37159e))) (q (q (w 0x265c4734d378456 0xa244144997858a 0x12945bf85209afb 0x2ff449c8c5f0b4e) (w 0x326a5bfc1f106c6 0x14041f64c9b83c6 0xfb624e84a518be 0x10d41b089fd1471)) (q (w 0x2dfc38c841707da 0x189c24886a087db 0x127463c49fd95f6 0xfb664d83ec96ff) (w 0xfb61f68c9b1a25 0x193440c818f1431 0x121c38c84a9015e 0x31345bf83630292)))) (q (q (q (w 0x1c7438b86d10e2a 0x21c4cd4c798da6 0x2a6c2ec88c10812 0x7440e58c7904ee) (w 0x140c28087110a46 0x156c2f885f70bf2 0x18b4463859b07da 0x1ca41bb84d70392)) (q (w 0x230616f872887db 0x1c440e983ed0e49 0x12f450c43ed9182 0xb8438783ed04be) (w 0x2d3c40c83310e52 0x1b4438e871b0322 0x27921f6c7230e2e 0x125439148c78a96))) (q (q (w 0xb7c388499b934a 0x266c39483ed1537 0x23064cd88c087db 0xbb41798c730e25) (w 0x12c42228b9d01da 0x1c8c1b3836f0e42 0x12c4222499b87da 0xbb46b78440973b)) (q (w 0x12c453286390bca 0x14fc39085f90b5a 0x155c104873b0a7a 0x266c1f687230c5a) (w 0x1c5c3688a7e87db 0xfb438982f30e3a 0xca21f6c8c10e22 0x18044c9863514ba))))) (q (q (q (q (w 0x32c2f585168aaf 0x17f228bc2a7053e 0x10142ef473b8c32 0x266e3018ce09183) (w 0x111252ec6191a49 0x3dc5768aa71896 0x24ae1a5892a9897 0x2f12223c44706e1)) (q (w 0x6540914c7981aa 0x16f45cb419580aa 0x102c4c682c89937 0x54075498d8bf6) (w 0x226c680806d03e6 0x13a40b6855f122e 0x118c250840309e6 0x131451c870d1426))) (q (q (w 0x20542d1840309d2 0x118c25084150c22 0x33841558d0099c3 0x131438684f302da) (w 0x118c250840309d2 0x23140438b5c99c3 0x5b407382e50556 0x13a4262870d09e6)) (q (w 0x1c3623184a10806 0x1c343b081d31039 0x1fc43a38ce10ef2 0x168c2748a39098a) (w 0x18442508403102a 0x10ba386c0cb08c6 0x3c00b8343068e 0x2a8240ec3bb0032)))) (q (q (q (w 0x128c2c9881d0e1a 0x12842318611102a 0xd6c69c85208e1b 0x33862d3881c918b) (w 0x305c49381df0689 0x3082692cd210aba 0x29e2610c35d06aa 0x3fa69cc28f01c2)) (q (w 0x3fe15d82b702c2 0x10345398b9f1981 0x17bc5df82bb881e 0x106c08384509983) (w 0x155461e8958820f 0x1760f7805c9adf 0x113448f84cf00c5 0x2b9c59b4d998832))) (q (q (w 0x189c2c486230c06 0x366e23885ee966f 0x312a6cec0cf1a19 0x29fa625c54906d2) (w 0xc1c0924a7f85e6 0x2b5e5878ad6860f 0x3542595c4991655 0xcc424b848f149e)) (q (w 0x209c17b82f5134a 0x1e9c38180d50312 0x27140924d9f8f9e 0xbdc17a8281054e) (w 0x35441382a10662 0x34cc31049c58312 0x10546704d338c46 0x29062178a4117fa)))))) (q (q (q (q (q (w 0x338630d8619183d 0x33842ad85f11a55 0x1d0a670c61b0c32 0x164c40a4da185ba) (w 0x1a7c2618c210c1a 0x368e20b8b168d3f 0x23aa6d2c0b10541 0x347442986cf03c2)) (q (w 0x343c62741e18b3e 0x1d0a475c2930402 0x15ec45b4d0f954a 0x105c46f8c11018a) (w 0x7b40ee81eb0d9e 0x28be51788189b4f 0xc643514da98e4e 0xbb412d832c9b57))) (q (q (w 0x1b3a196c6a311d6 0x644144832d1956 0x1fb2196c0dd0f16 0xcb40f681e51a1e) (w 0x1fcc6d487f3092a 0xcb63fa82df0f16 0x1c9c16f8a2f0fe5 0x135c196862d00c6)) (q (w 0x293c6d0432d8f16 0x23fc1e5824105ee 0x2694198832b15ce 0x1f3c3d387030312) (w 0x32ae654878b0fea 0x32ac39384650721 0x2ab2196c32d0fce 0x47c07682cb05da)))) (q (q (q (w 0x1c9c10081890e4e 0x3a407380e10d9e 0xa246d382ad0196 0x2b6a196c32d0f16) (w 0xb5c1964aad8b12 0x180418487f4865b 0x5ec64288f495b7 0x212c49a8337011e)) (q (w 0x47a1acc27706b2 0x1aea079c0f302fa 0x118c65f417d8afe 0xa3c44946bb8806) (w 0x23d60f685229127 0x7b424a8aa50fd9 0x365439380e7055a 0x1e9c38182dd0e86))) (q (q (w 0xcb43ba828b0f9e 0xdd2655c2d70f16 0xfc458b888b18ca 0xfc623280e70dfa) (w 0x1fd4445c2dd036d 0x1c9c0c4832b05e6 0xcb4145877507e2 0x1e2c65587e70c3a)) (q (w 0x1ca196cca905ae 0x206424a8ac315ce 0x1c0c3f989570322 0x1d7454287cf0f4e) (w 0x6f414f43f1865a 0xbbc17087431586 0x1f3c3d387031032 0xcb43ae8a8504fe))))) (q (q (q (q (w 0x8460143f187e2 0xcac1988161012a 0xa9c0cb811f024a 0x1c7a601c2a10502) (w 0x11fc3204c658632 0x12243f9840b1472 0x3b426d883f0882 0x1f7c46f86a3157e)) (q (w 0x313c4698091010a 0xa4417684d70e06 0x6441f886170eea 0xfc64ab88190482) (w 0x1c9c23fc0d51805 0x1e9c38187f507e2 0xfc6196875d0f9e 0x18b403189c50e4d))) (q (q (w 0x1f3c3d3870307e2 0xcb43ae832309ae 0x1fd41ac872687e3 0x1c145a78495166a) (w 0xfc43c5832d0eba 0x2afe16d87f286b3 0x156c1f8878b06b2 0xd6c23389f486b3)) (q (w 0xd661ac87ec93eb 0x2d7a654c0d71a99 0x116c2184b5f93d6 0x8046c14cab8826) (w 0x2dd60308b749a1f 0x2e74641837911f5 0x58426e87fb0782 0x29945ef82fd0302)))) (q (q (q (w 0x606258818f11c2 0x1f7c0c08601157d 0x1f3c3d3870311a6 0x152c1f8878b055e) (w 0x313a0c0c3590f7a 0x27b449a8c6917ce 0xcc0f947bd84ee 0x119c59340338472)) (q (w 0x31a40198069011e 0x157c11188d7113e 0xd64286832d00da 0x1c141f8878b04ee) (w 0x1c143de87f50302 0x1e2c18183f10f16 0x2cd43ae403387e2 0x2afc0198727065a))) (q (q (w 0x1d0a019c3f10f16 0x1e2c1ac883b05b2 0xcb43ae827f07e2 0x3482019c0330eea) (w 0x11844d8406988ce 0x8e658786a08303 0x22aa1acc467182d 0xa415243f183be)) (q (w 0xe0a152c353004e 0x10b409f40938126 0x22946344353884e 0x606036810d0302) (w 0x5ec3be89431149 0x1c9c01987e70e0a 0xcb43ae827f0eea 0x1df413b83368efb)))))))))) (q (q (q (q (q (w 0x1d7413f87750606 0xcb43ae82a1065a 0xcb43ae872701aa 0x1d0c5f087ec8efb) (w 0x18441708a3901aa 0x1284393832d0eba 0x1fca3a1c0330fce 0x26823efc7430c42)) (q (w 0xa040eb8817091e 0x161c6ce82a1054e 0x1f7c455c0d50b02 0x1c9c3e787a70e06) (w 0x1d0c3f9832d0eba 0x1f7c2f3895c8fbf 0x1f7e196875d0e4e 0xc645c386a313b1))) (q (q (w 0x1aec6c581b70522 0x367c3fa89e306ea 0x1e2c39387df0fda 0x1f9c3a187f30efa) (w 0x1c9e196875d0066 0x33f23a1c2590b8d 0x10bc3ec806d0d3e 0x28e42c98c1f082a)) (q (w 0x1c9c23287050946 0x1f9c30888150942 0x214c36744a38066 0xcc3f384651a3a) (w 0x32c677469f8e4e 0x1c9c01987e71342 0xcb43ae84a30fe6 0x2b4c5a382388d9f)))) (q (q (q (w 0x122424b869f0fda 0x2b0c23286cf15ce 0x1e9c381829104da 0x1c9c01987e70f9e) (w 0xcb4175875d0fe6 0x205a34fc3230946 0x34459b81cf092e 0x2b9c410896d01b2)) (q (w 0x1e9c38186cf968e 0x1fcc196875d0f9e 0x17e462647038946 0x7845e0851d0932) (w 0x156c2cf8ce113ae 0x119438187ed03d2 0x78639380330fce 0xcb4175869f0eea))) (q (q (w 0xbaa34fc3230946 0xc8c251832d03c2 0x1804232824a83c3 0xc5c3fa8833011e) (w 0x7843ba8319062a 0x1f9c382869f05da 0x128c3f987270066 0xcc23287e683c3)) (q (w 0x2b6c311424b8e4e 0x1c9c0d28277066e 0x12240f0878b0fe6 0xcda196c0330fce) (w 0x101c3828277060a 0x694196824b123a 0xcc3f381e10f16 0x7843c582db0e4e))))) (q (q (q (q (w 0x7860658c028067 0x1b7a125c2df0db5 0x119448d432d981a 0x3522251c0490096) (w 0x4c251869f904e 0x128c031869e8947 0x4c00880090e6a 0x30d419682ed0606)) (q (w 0xcb636f804b009a 0x1a2a251c59b11e9 0x32c345469f81ce 0xcb436d827f0542) (w 0x2f14196468b8d3e 0x13c02588668dbf 0x6c24a87088e07 0x1c1600980090022))) (q (q (w 0x1c14125c0d50495 0x352438186f90dbe 0x24008801b0d16 0xb7c38446df8026) (w 0x52c49b88988e07 0xb5c63c86da8297 0x24008801b0dc6 0x4c3458d49065a)) (q (w 0x19ac12587088e0b 0x199a125c32d05de 0xaf4681832f047e 0x7c25580970496) (w 0x47c09184db09be 0x1c140cb87ff10b6 0x1ba4379803f01ee 0x352400480110036)))) (w 0x1b7c19680130d16 0x3f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(15,123159798931543),(21,70125815077915212482134149),(22,8560190076241860485272),(23,70126183927231591683997829),(24,547234787033035534247176380561),(25,1884262),(26,125357748953229),(35,57181517660167),(43,1188963496839159812),(44,1787968635558502404),(45,972865490711093381),(46,1044961020584534149),(49,139653010686105),(50,8523368657784583823493),(52,1031434826593542278),(55,900803498022609028),(57,1081711380995159271675552981444570222835154950),(64,14942214005766452543494),(68,12282282128),(71,95668115996806),(73,3837283095438648680465),(81,127554490237073),(83,105015240040582),(85,71939794175231499683070152),(88,12961311758887716257744121076692197382),(92,10256632928501460303895),(96,9224371956933029175443),(109,8412688190593211605140),(110,99516809420947),(119,1582191373794443236556237485244420),(121,30238650343444),(126,10256632915856673923090),(127,84023517550922875531362322),(128,212949262803023434589264822288),(131,972895730300821651),(138,819742003801809042),(139,963857191877664914),(140,65289890285392777876488328),(150,6494001601654664929431),(153,8264956594420901363808),(160,163424407381511107640194809860),(161,250087464424338234599222149126),(164,986377389238960260),(165,972864391333707922),(168,17614238560734473457059873699915997190),(190,130300651741276),(192,7933005281335362920582),(199,53332622778385),(202,436889297707253777),(219,9408974484765070073881),(220,35737819275309),(222,132042519677083008819631920249563324235782),(224,574474000999981850562608422937),(225,75566645439072129009475747),(226,38085258972452033805811718),(240,368935451036158325489207025670),(253,1324087980348203042),(254,1324114368627269666),(261,855784546259722390),(263,1035927981531652258),(280,171523084062913868362424267772336674045958),(284,17614319690372888063741562890643193862),(294,1148555359906414687),(295,9372008967614943248592),(296,128654404575399),(297,131403183644834),(306,97318390186118),(310,100616925110425),(313,130855642439825),(322,14499438109751106387972),(338,11953940561512599298098),(344,77078245349868794726113470),(349,1393940871913751135490910928358373325824638980),(353,57430728755275262650908809),(382,193137991266166129909121024006),(383,311984466314865308045613858822),(386,106115691053190),(387,292751569643012113),(406,1105974),(412,89070240825411),(417,887298196832829572),(418,109412279795844),(419,950348591616016516),(420,1022406185653944452),(424,1459208065542299652),(425,995403830282887304),(427,125909249663177),(428,125907571884185),(434,1026932878649892996),(437,179226167279687),(438,179227241021511),(440,14362935495),(441,15436677319),(442,15436792007),(456,118759538204825),(467,269902968788186869195566759980),(468,11879063617),(469,923326993851793540),(472,824256599484997779),(473,53332622581777),(474,986377388634980484),(475,1058434982672908420),(477,128657491853447),(479,15369429155),(480,53332622811168),(482,68916889258322026267508936),(491,1044949476518174896),(492,130307497607292),(494,33551602663466231138893870),(496,69825498456119),(501,100617461989524),(502,8523404651941750906904),(503,631421358132398008641660837958),(504,1031424931794280584),(507,18445188629502782599727253331441336326),(509,1513254010118275088),(510,1513262256791060496),(512,1764762774112797123438590556241924),(516,1008921229187940496),(520,65965413987461547400656257359443705860),(526,1148542164492017842),(547,122610110759111),(571,995415928669397190),(575,29319329115003569268006918),(593,1139538264443093173),(606,1787965339506868230),(607,12913288357932669026334),(608,12913288357382577635358),(616,1008928926708973726),(617,1144037465621479582),(618,1144036915731415198),(645,1053968771944571042),(651,8117540229332121067556),(659,38388006922701498422321205),(680,8523427186984063516806),(683,4686036000755170156606),(692,549500184615862322),(698,3984965149814424313933),(700,131403183644839),(701,126459139874987),(729,1648378493627318318),(730,1648386740300103726),(737,1148547113166889158),(739,1144045712696983726),(803,247607956756579826726766428164),(804,262470492148165809933201719312),(805,14499438098204019703812),(806,14647012050793696116740),(807,14647012061240264540164),(808,14610172612439680614406),(809,14794766178158820032578),(810,123615100264523036400721926),(811,15089787958356128956422),(814,3252489),(815,3318025),(816,3350793),(817,139100435169332),(818,14351918195407746891782),(819,14462598659850004201478),(820,3187055),(822,14499618272979467206722),(823,14832083052),(824,963869837133758550),(825,139103389237429),(826,14647102120587623063570),(828,3350807),(829,69823350890528),(832,3252519),(834,3350823),(835,20771155021009460529056559064525438982),(837,14496768135),(838,3350833),(840,140203236540599),(841,89070240825351),(843,3252549),(845,3252551),(846,118210252169363),(847,118759403757703),(848,14610298737421724516418),(849,12752183459),(850,15053020595190753755202),(853,2760999),(855,89070240825423),(857,8389492813),(858,125908041466029),(859,463922444504809545),(861,125909182521542),(863,900808995714924616),(866,774708206148550700),(867,83023127379993),(869,1144003375592931454),(870,1026909785281298532),(871,37782658456577109549031430),(879,123159798931549),(883,963859390498111574),(885,126456052408487),(887,810737003167514676),(888,54710461045044336214712418),(890,1130534363857346713),(894,972887482822967449),(897,12147810428),(902,139103322054782),(908,729666712316706840),(911,118210252169369),(922,864780198695960640),(925,129207784587442),(929,1144045712696983743),(935,819744202422255670),(938,468429891147571245),(947,1134996176338190460),(950,1135006070667485236),(961,1031445275444060308),(969,139103120875674),(970,130307496837164),(971,1393944955634238029669111417706056277599240196),(972,13221625997),(974,8117297056945496178820),(976,83017289097269),(978,120959433859220),(980,55012028462222078203019400),(982,138003206013052),(984,1783494179163848770),(986,12953509911),(990,9408708776785840644230),(994,125908847091913),(996,15772475565),(998,1017936126030790834),(1000,127557375934609),(1002,8523427196330784784530),(1004,76473782489603825892737224),(1020,1031445275444134089),(1021,53332421566496),(1022,423386197889835030),(1023,436896996973273119),(1024,391858252256043033),(1025,127005875372168),(1026,900819442350571592),(1027,68725987065936),(1028,23575861470594266571079686),(1029,130857723289773),(1030,130857454805137),(1031,11878801470),(1032,10671562899),(1033,15905824890),(1035,2150158270771006118228631549427716),(1036,6510092350),(1037,139103590686916),(1038,1053963273715253452),(1039,105013494341682),(1040,3691421716),(1041,129757741351057),(1042,137454121869459),(1043,4362584089),(1044,125906229543060),(1045,53330676531225),(1046,127554490146961),(1047,15504023725),(1048,127556302192804),(1050,127554960015524),(1051,563003283963379743),(1052,84672462880915),(1053,55528894382125),(1054,11073396786),(1055,68725987065888),(1056,15906611325),(1057,35737148006417),(1058,104465887043750),(1059,4362469401),(1060,75318694191126),(1061,106115624067225),(1062,106114751643782),(1063,463924643527991334),(1064,127555161325607),(1065,120960775823507),(1066,122060287959238),(1067,122060287959190),(1068,122604070322286),(1070,631424986016823653483358371992),(1071,130857387729062),(1072,129757741858980),(1073,139103389237426),(1074,864790645331607616),(1075,118761685827734),(1076,69823350890544),(1077,139103322169492),(1078,1044961022195687588),(1079,117660026429592),(1080,2150158270771006118235229424582662),(1081,14966546578),(1082,130857454665921),(1083,905323041172668552),(1084,128106527227976),(1085,1049449226176331828),(1086,130857723297985),(1087,8412440461270913384512),(1088,801725406134829203),(1089,69219378967632266308665476),(1090,124809335472324),(1091,8707908163813305417929),(1092,56631627382820),(1093,9408974484765674053657),(1094,1026920231916568620),(1095,905307647808528520),(1096,11878793260),(1097,99516138307731),(1098,8634121187518869880996),(1099,68010047216041584393093256),(1100,120960977666196),(1101,70126110063690805182267524),(1102,824256599149428880),(1103,1044941228704391304),(1104,7010587004608242122886),(1105,104465886896278),(1106,106115154436246),(1107,34088551882790),(1108,574469467638996418572978274436),(1109,309517956776523187317496815622),(1110,12282257558),(1111,1044961022799585444),(1112,68727664844845),(1113,69827377799213),(1114,8523368657784919367830),(1115,140200014856346),(1116,128105184821300),(1117,140204712976574),(1118,140204713017564),(1119,1044962119425228936),(1120,1071984268153323665),(1121,127555496943752),(1122,8707894651363879460884),(1123,486444289992597540),(1124,1062977070912282820),(1125,1044961019913592968),(1126,15369347208),(1127,127555094233224),(1128,1148524020670529670),(1130,118210453495961),(1131,127555161317512),(1132,140200551514246),(1133,124809335472276),(1134,12282355862),(1135,17114259606),(1136,572024229395619902),(1137,9224227790059651907651),(1138,1139541010738348096),(1139,1148522920622030982),(1140,14647012061241271173124),(1141,9408663733091710558361),(1142,1062977070778040521),(1143,8389361715),(1144,118760746303633),(1145,131407210209416),(1147,69825297104947),(1148,468414498119122961),(1150,10846928735012479344649),(1151,8523849836),(1152,968371786755547283),(1153,8781695141208057897161),(1154,59380540940324),(1155,77078245412911491317088390),(1156,129755862401169),(1157,9371729704300569567366),(1158,824253850504642696),(1159,1044945627757355141),(1160,1031443076017758341),(1161,1062978720045277380),(1162,129208187396292),(1163,11879563398),(1164,120960977666244),(1167,1013430327178879174),(1168,129208187412678),(1169,1148557008972873936),(1170,1148557008972865729),(1171,127558718603397),(1172,127008962584740),(1173,120960977109061),(1174,1031445275444134093),(1175,1004400035360940166),(1176,140203706269879),(1177,311984466277931287501548421126),(1178,106115624018065),(1180,139102919360660),(1181,563009334029361188),(1182,125905893884040),(1183,1040457419816485010),(1184,968374537145335961),(1185,83015275585556),(1186,8560320698774203957381),(1187,752158319288533062),(1188,10805059632),(1189,968378385771675801),(1190,129757876101284),(1191,138004079018132),(1192,7969961814379738636420),(1193,486445941273698372),(1194,118209782268051),(1195,6510092336),(1196,127006345191602),(1197,120408536825988),(1198,3557179417),(1199,1144019866924359705),(1200,9999654962),(1201,990907379896197170),(1202,60480052568134),(1203,391843406298685460),(1204,463926292795432998),(1205,391847256133091353),(1206,3691421732),(1207,4161200135),(1208,563009333223661604),(1209,29139205824520),(1210,972885283799597209),(1211,129207985914034),(1212,120960709107860),(1213,30240126844950),(1214,1067482319874031792),(1215,8389607521),(1216,109961968525449),(1217,7084279391566741782592),(1218,139104999932109),(1219,140203236409507),(1220,1148545463832297670),(1221,109407715909714),(1222,950360137829900358),(1223,1044945626281066649),(1224,14351864145614343290884),(1225,69827377741886),(1226,53332421566534),(1227,9408744801734233473158),(1228,15503564963),(1229,68726658211932),(1230,70125851980432551737630896),(1231,534855084482293100259620347957),(1232,68725651185684),(1233,140203236565190),(1234,8523849820),(1235,8187830322),(1236,68725651185700),(1237,15905841277),(1238,7674638256168789745804),(1239,463918595878494230),(1241,869299743725060230),(1242,999920078253867162),(1243,100616052613267),(1244,131406605836410),(1245,122605680648274),(1246,8032096675049588280127517135863814),(1247,104465887019183),(1248,129757741613220),(1249,14832099453),(1250,38386272762113288078303238),(1251,1148544912532775088),(1252,125906229526664),(1253,3210102802482041643047),(1254,140203505017022),(1255,127558718357677),(1256,2576128491667288936085706539925510),(1257,129757741711536),(1258,869278850789572753),(1259,1044961020786090148),(1261,8191327264457341984921),(1262,9335016318900652875793),(1263,140200014782623),(1264,64986884071755370049175686),(1265,17114603735),(1266,486445941139087396),(1267,35737819144217),(1268,1076417492459208742),(1269,14647012061240868675590),(1270,1148524020133920928),(1271,9408979015304679530630),(1272,140202833830042),(1273,1148547663124029610),(1274,8560320685027825492102),(1275,138003475005588),(1276,1148547113099608242),(1277,14757827656764711682078),(1278,980486294030817753450192322605),(1279,1053962173263740972),(1280,9297974263098257735804),(1281,1053962173263904832),(1282,1053962173263806516),(1283,1139541013557887076),(1284,139104127500332),(1285,463926291855884326),(1286,252568180981081323446043262992),(1287,6715425560588701933620),(1288,8560320698774204096645),(1289,120960776290437),(1290,1053962173263822902),(1291,963857191877664917),(1292,119688341966159519812812806),(1293,1677885447),(1294,75318694191124),(1295,1062976521022054601),(1296,8523825231),(1297,69827175915551),(1298,1744450650320982405170890815881220),(1299,6510207008),(1300,75566497784037700388667526),(1301,2147688455),(1302,34636696854548),(1303,68725986828313),(1304,1139548708125704244),(1305,139104126533676),(1306,1139541009933041716),(1307,1139541012483932224),(1308,139105000005852),(1309,122604070322238),(1310,1135035763589218428),(1311,963858841145106578),(1312,76473007690321732706795683),(1313,119686534126683053747281926),(1314,328780366661976081),(1315,130306759041148),(1316,564532698138107373520033136656),(1317,12214222855),(1318,549484237871685667),(1319,170156138857637947955733449976270035296262),(1320,170157302175528129783450955514526300479494),(1321,628911625031406149845175746576),(1322,1071983718397567139),(1323,17114685662),(1324,3837386685926659637270),(1325,486447590608248900),(1326,16846201029),(1327,131400163344478),(1328,8781713156154645340357),(1329,8523368657784315240595),(1330,572024230268117079),(1331,572024229194113079),(1332,124809066872980),(1333,140202833797318),(1334,8560320693276645818516),(1335,887309743919513732),(1336,129203757678755),(1337,262469585527588075253608267780),(1338,4685968438514153873433),(1339,11419197076557505870962197447618498712027061600260),(1340,7969939305727585042580),(1341,8412706208290927378632),(1342,534855084482157975776111304724),(1343,38386272762113288212750342),(1344,123616244075262640916799494),(1345,69825498456095),(1346,53330676473887),(1347,8449581662795296047238),(1348,945866435820986516),(1349,120960776036500),(1350,139103926198368),(1351,8707908163813372436644),(1352,53327991848980),(1353,963870937719267480),(1354,137454121836722),(1355,140204511576175),(1356,4058752127208774099017),(1357,139098421887000),(1358,4685909891718998056985),(1359,115462211051653),(1360,139102919524500),(1361,118210990366873),(1362,68726255484973),(1363,4058752127208035762198),(1364,4058752127208505663558),(1365,35738289020945),(1366,563007134804508717),(1367,617050328923709510),(1368,2576170576490284032236265043787782),(1369,120960776331460),(1370,982954919263072627079889969158),(1371,1026941124987101316),(1372,819742003801809045),(1373,65289927305006456155340949),(1374,887268507200036962),(1376,118761685827679),(1377,434195),(1378,571991241227903023),(1379,68725987065881),(1380,127556570628229),(1381,8560190061397178253461),(1382,21103644591356310488466182758950109190),(1383,105564190449728),(1384,65289410742128095838478472),(1385,37782658456577109414674438),(1386,12961311729172318836749695477174288388),(1387,119989614136321549061472262),(1388,7969939264491938553906),(1390,2150175607069896720337866078683142),(1391,69823435900427531747131526),(1392,1058473471150235812),(1393,980486293957030778804621639746),(1394,119688268377364150849486914),(1395,1024091),(1396,8389402715),(1397,391843406298685448),(1398,391851654649405465),(1399,3800421132487614578713),(1400,534855084482612888824553070738),(1401,14462814860124271362078),(1402,463922444504735766),(1403,1139539363954925765),(1404,29140413898787),(1405,8389484589),(1406,8560226109437932765329),(1407,130855843995824),(1408,53332622319625),(1409,140204511649951),(1410,140203236311223),(1411,129208187412646),(1412,129208120172745),(1413,139103724937412),(1414,91882088771732427979923472),(1415,119989614136321549866778630),(1416,887266307975061540),(1417,468429891147571236),(1418,14610172622886114959366),(1419,972877037260972178),(1420,1044945626281050265),(1421,140203236540614),(1422,468430992672432175),(1423,9408852906269715611846),(1424,119687235224564391571881990),(1425,869295345074593936),(1426,972864940955304072),(1427,7969817686545936883848),(1428,22972247214591635689095172),(1429,4746640987073290773343550924292248),(1430,8389492787),(1431,68726255165485),(1432,14610384314610737578050),(1433,68725651185689),(1434,68725986730009),(1436,118210789040281),(1437,905324140684271752),(1438,7121267468501616107654),(1439,69825498669088),(1440,55529028624429),(1441,486445941139087405),(1442,563007134804385837),(1443,8389484645),(1444,5839020054),(1445,38387453524891685003911241),(1446,1040457419145388178),(1447,8523849825),(1448,109413689352324),(1449,972865490711134341),(1450,127005875265686),(1451,100617461858437),(1452,328791912003870725),(1453,117658147291287),(1454,905319193620234374),(1455,2535603287145373550777453458432006),(1456,999917328870719511),(1457,572024229395415071),(1458,1148555354537328774),(1459,140204511338671),(1460,114905475432540),(1461,8117540285412583686278),(1462,1008904733694394464),(1463,2150158270771006041674036698923024),(1464,864791745782644800),(1465,1144013822228578430),(1466,1044961019443748997),(1467,125907571703941),(1468,572024229798092847),(1469,982944340424173133789904551940),(1470,120959433629843),(1471,1139539363417489432),(1472,1044931882184147077),(1473,127555161342085),(1474,99517748903973),(1475,140200014921903),(1476,68725986951200),(1477,68725986951193),(1478,824256599485087880),(1479,8412688190593211465860),(1480,65289742558293058904694882),(1481,950359038251647110),(1482,116010624647302),(1483,17114710199),(1484,8781695137358022049953),(1485,100617260679327),(1487,2150185509078721673959301611405318),(1488,138546988474418),(1489,436899746289295377),(1490,999917328065290387),(1491,68916889231294380517785732),(1492,130857454854307),(1493,999917878962077875),(1494,1022438076188999831),(1495,1499311),(1496,8560190061397178253444),(1497,129758144536777),(1498,12752183462),(1499,12953510054),(1500,127008962560183),(1501,3984960646213118894125),(1502,1144042962843959422),(1503,3837377684774920298501),(1505,65289890285396626502729873),(1506,436896996301938708),(1507,1031443076018151572),(1508,125355869315179),(1509,99517748945029),(1510,20771013044145257318815120054573842438),(1511,16980476123),(1512,8707908163813036818580),(1513,1062977070777917636),(1514,1067482317055213722),(1515,1139539363417817152),(1516,779214005940240520),(1517,129208187396260),(1518,14832083066),(1519,69827176415279),(1520,55528894341140),(1521,122608365330557),(1522,130857454641328),(1524,1148545463832297638),(1525,3557064729),(1526,391847256133115929),(1527,572025878663061566),(1528,743153319124181090),(1529,9777071615334374490116),(1530,54429986775078),(1531,864780199165861952),(1532,247725469846380563),(1533,122060220711065),(1534,1139539913710534820),(1535,1044931881579372553),(1536,486445391383273517),(1537,240183944110109239443512786950),(1538,90716957892709),(1539,9999671349),(1540,571992890495377446),(1541,8449559144797226287238),(1543,118761685926023),(1544,140202900865207),(1545,1053962173263970376),(1546,990910678767444101),(1548,1044961021390069924),(1549,1126025815018324131),(1550,140204712960205),(1552,1053962173062619270),(1553,8634067138275356328137),(1554,128658230165701),(1555,9335119977568653639776),(1556,1053962173935091798),(1557,1126024166086426771),(1558,1144053409278304382),(1559,9408970009756772901028),(1560,855784545118765200),(1561,127008962437299),(1562,140200014823574),(1563,119988322805685195720671236),(1564,1126026915805282487),(1565,77077470627152845021266068),(1566,1044962119425351856),(1567,67706524358453326240579680),(1568,7969853718641088053381),(1569,1031424381300129846),(1570,1416248422593385538386665881712020217504333830),(1571,631424986680928959785380331678),(1572,140203706007647),(1573,9408303396187145691161),(1574,9224403481030305554610),(1575,1148518522240049296),(1576,1044962120432017571),(1577,8486529189183997968420),(1578,1071986469257224337),(1579,130857723297937),(1580,1040432129840840838),(1581,1053967671761666148),(1582,65289927142855976902885510),(1583,1053962173263577112),(1584,12818325536),(1585,8117540279915025473684),(1586,140202162446489),(1587,140203706245335),(1588,869290396399902854),(1589,118759403757714),(1590,70126220802705889611022470),(1591,8523265057399088816262),(1592,1148544912062808209),(1593,127006345191574),(1594,941309501624598596),(1595,589330793883374830065117896774),(1596,436896996302168089),(1597,79792941346134117385961476),(1598,9224187286254737596550),(1599,1139539913844867250),(1600,11073413173),(1601,314473646127153998485709750338),(1602,114905475416096),(1603,486444291670482980),(1604,8523472958),(1605,436899744678412305),(1606,9335119983066211582004),(1607,563007134804320292),(1608,6308945927),(1609,117656267792451),(1610,5645379307872216162366),(1611,3837386685926861209608),(1612,100616253989014),(1613,17114652855),(1614,972861642219094149),(1615,824256598410534944),(1616,69218973071709751813021830),(1617,824255500577439880),(1618,8560329678483788947592),(1619,139103590695045),(1620,29140078239749),(1621,120960708714644),(1622,1008905833407463520),(1623,571991241227771935),(1624,47833453600787),(1625,1040435979809603734),(1626,486444289992597549),(1627,1765480330611736622),(1628,32945885226412326380421124),(1629,572010484829143062),(1630,7969961814379671527572),(1631,1031443075883933894),(1632,11419342031401795003667066362762420522116263985158),(1633,12147720236),(1634,139103254085684),(1635,423386199232077855),(1636,1040457420286083208),(1637,16978968620),(1638,116004785676358),(1639,6752080344761529720905),(1640,6752080344761731047497),(1641,1062977069368344687),(1642,499958389288804420),(1643,9334917247955120857138),(1644,4058752127208773902383),(1645,1139541562978074800),(1646,864791194013007925),(1647,8781713125361339564064),(1649,99516003221528),(1650,999917878961954963),(1651,21103725730898245409430911948840632326),(1652,1062977070777671843),(1653,118477608307068424572575750),(1654,99516876472364),(1656,38387232159450402956763158),(1657,60480119693379),(1658,3837283095438648811537),(1659,1135006622973837436),(1660,130299040931876),(1661,972865490711117969),(1663,1044935730676400291),(1664,905324141422559366),(1665,118779397026608461018873860),(1666,59380608049219),(1667,83566373732376),(1668,8560068464207239299206),(1669,968374536876777616),(1670,3556933651),(1671,1044961019913699491),(1672,1031423832416788613),(1673,815240603197677592),(1674,8412688190590057349257),(1675,139102919524373),(1676,138004079018200),(1677,887299847174111366),(1678,1031445275443667077),(1679,905313145903448198),(1680,8449581673790412365958),(1681,51133398310982),(1682,69219342074146867668729990),(1683,124259512500402),(1684,1008905833206161504),(1685,8634121187518869881037),(1686,91813382119446),(1687,237708971168674583382570696710),(1688,123315045777652445849600045),(1689,123315045836203089296113709),(1690,128658229993563),(1691,131407411511467),(1692,972892981656199315),(1693,109413420777604),(1694,3837283095438648614929),(1695,8523418200130002002054),(1696,8449581673791553421446),(1697,193140409191569816914415919108),(1698,968378385771700377),(1699,110513066713241),(1700,89070643503128),(1701,71335183439204038474481702),(1703,139103590686939),(1704,1582149281112950643513230092304390),(1705,16912474191),(1706,68726255485005),(1707,68725651382317),(1708,529870376669163829950157144080),(1709,53331616079897),(1710,47834259251231),(1711,1135037413527871660),(1712,123160269340827),(1713,1126028564334477490),(1714,1139548160719134940),(1715,123709823836356),(1716,3984965149814423920645),(1717,1135007169977425940),(1718,9335178528762728587469),(1719,127006345191600),(1720,140200014921894),(1721,139104127500388),(1722,8560149529000330535046),(1723,140203236540582),(1724,4612149944719243649069),(1725,30240126902307),(1726,125906363785364),(1727,140204712960220),(1728,119688268305301607734149186),(1730,70125851980432551536304304),(1731,122605680648262),(1732,3691421721),(1734,15369576621),(1735,71335183677958597983371412),(1736,1148548761762906291),(1737,12818325529),(1739,1044961021591658672),(1740,8080646800015084748953),(1741,549493036850831410),(1742,3556974611),(1745,972893530136920217),(1746,12961311758887716257744128223987613702),(1749,17114259619)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2470950,get4 s2470950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2470950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136a04bc2d70dc5 0x1be422984a90316 0x6c027804b003e 0x1a2c6a480090022) (w 0x144200fc6df0026 0x862027c9050052 0x28bc384424b84ee 0x1cd46a4801b05be)) (q (w 0xb5c00980110012 0xcbc4ae86da865f 0x1c0a197c0131a92 0x9fc36d85e712fe) (w 0x4400d832d065e 0x4d2197c0130012 0x20c024804b035a 0xb5c19780e70116))) (q (q (w 0x12ae56180728107 0xb8436b8ac30379 0xa8414f80b105de 0x1ba4379832d04fe) (w 0x1254255466b807e 0x2c40c889570ff6 0x9fc150829f0ffe 0xfc37486f3065a)) (q (w 0x1cd43ff866b0e12 0x4c00480110036 0x7c197845b0df2 0x7e19680830db6) (w 0x7c02680490495 0x1b6c13f829f0392 0x303a00fc32d0106 0x13600f841308ae)))) (q (q (q (w 0x210c19582f30461 0x279c36b81890372 0x3dc16f870905ba 0x7c26b86e9007e) (w 0xcb404b804d0df2 0x22c008814a809b 0x1b4c232869e8107 0xcaa026c01f009a)) (q (w 0x119444b408b82b2 0x12402580d50da6 0xcb413f82a10196 0x1b8c00f804d0db6) (w 0x94c1708708812f 0x1c0416a863f0d9e 0x10dc2188c250bf6 0x27c430b83bb093e))) (q (q (w 0x5ec19582ed0106 0x1194024804b026e 0x29fc36580d50da6 0x32c379803f0dd2) (w 0x2400880130542 0x13436d827f012e 0x1b2a041c01f065a 0xfc3748a7f0b72)) (q (w 0x1b6c00880130de6 0x20c1968097009a 0xcac176863f0012 0x185c232813702f6) (w 0x32c06a86cb0da6 0x12c00882a114fe 0x1bcc01f80130012 0x9fc00f80490dd2))))) (q (q (q (q (w 0x25c196804d0db6 0x4613b89d28013 0xca009c54d0065 0x14941b9401f9006) (w 0x12629285c6807f 0xca025c52506e9 0x1414019404d89fe 0x25e292850a8107)) (q (w 0xca09bc5bd0065 0x14f4019414b8a72 0x92e29d80328463 0xca196c53f0065) (w 0x1494107432f8a82 0xdce29286ea841f 0xca1bac5530065 0x155401943bb8a9e))) (q (q (w 0x82610480328957 0xca27fc5070065 0x16dc01945058a6a 0x142e2df80328a0f) (w 0xca1b7c36f0065 0x80c019420d841a 0x14d629b80328407 0xca103c2070065)) (q (w 0x24940194537916a 0x14ee49480328a73 0xca29ec9890065 0x170c019453f938e) (w 0x15364f980328a83 0xca2a7ca550065 0x298c0194553943e 0x16de4d180328aab)))) (q (q (q (w 0xca2dec9ef0065 0x22fc01945bf9606 0x171e58580328b87 0xca335c8bb0065) (w 0x2c1c019468b929a 0x1b4e58480328d3f 0xca36bcadf0065 0x240c01946db9192)) (q (w 0x1b8e48380328dbf 0xca127c525049d 0x266401946e9969a 0x1bce3e480328dd7) (w 0xca37cc7d50065 0x24fc0194701930e 0x19603280328e07 0xca2a8c5510065))) (q (q (w 0x3144019470598da 0x1c9e61c80328e13 0xca3aec9cd0065 0x3164019477598e6) (w 0x1e2e41780328efb 0xca3d3c80b0065 0x30f401947c998e2 0x1f5661980328f9f)) (q (w 0xca3efc85f0065 0x31fc01947e798de 0x1fce5aa80328fdb 0xca3faccc90065) (w 0x2ee40194803994a 0x20564ac80329017 0xca37ac6f50065 0x32cc019482f9752)))))) (q (q (q (q (q (w 0x7060e080329067 0xca421c9210065 0x35b4019485b9a7e 0x225e582803290bf) (w 0xca017c525005d 0x149462948b597d2 0x22fe6bb80329177 0xca348c6910065)) (q (w 0x27e401948c99ade 0xfb61f6803291a7 0xca47acb1b0065 0x14942bd40339936) (w 0x149629287428af7 0x1d0e2e083110c85 0x1d9a47dc60116bd 0x2dac2448a8d134a))) (q (q (w 0x2c7c36584d7076e 0x241a2834708ae 0x241e57884509207 0x8c21f7cc4907dd) (w 0x2bf248dc4ab0412 0x1d3a48ec55f080a 0x27143658c111042 0xd2435786930672)) (q (w 0x1bbc39a80d5068e 0x2a3440e49218012 0x3aa40ec4d708ca 0x31f407542a98552) (w 0x2415486cb0c2e 0xd2433989208553 0x19ce0048323068e 0x3d404a8a4f1011)))) (q (q (q (w 0x47c092832b0482 0x32c0c4884715ce 0x23fc24483cb0f3a 0x1abc3498339134a) (w 0x28bc00d49258012 0x1d9c49286e71206 0x1e740f0801a9207 0x1bbc4d284891ace)) (q (w 0xd0c49286e71206 0x1d9c35786930672 0xb7c49041e18012 0x222a0f0c32303c2) (w 0x241a483471822 0x1b342c48a769117 0x180c302857f0a42 0x188c31380d70392))) (q (q (w 0x1bbc4d0896d1b3a 0x3044244874f1116 0x1a4c19c83430f3a 0x1b2c1a383490d5e) (w 0x78400486730ece 0x35e0f0811b0552 0xedc316881d00c5 0x1c6419183ab076a)) (q (w 0x1ca0f0c00901ae 0x116c24486e70ff6 0x2a1406584330f3a 0x30443a7827f0542) (w 0x1abc34983390686 0x35c38c83470692 0x20644ab8ac30322 0x6c0f086cb0012))))) (q (q (q (q (w 0xedc06b8719103a 0xaa600483b50756 0xaa615482df0ddd 0x11321d5c0d51521) (w 0x288c26d467388b2 0x10c51244b5896a 0x1e762508d668d27 0x189a40ec0c511bd)) (q (w 0x24426488b892a 0x23e004808e909b 0xc12441c0091105 0x2449743058012) (w 0x99600482649207 0x2342450c0091141 0x2446c48d18012 0x239e00488e691b3))) (q (q (w 0x26ca053c009014d 0x241a349218012 0xede00483b6868f 0xed2454c0091151) (w 0x241a443b58012 0xd0e00483428693 0x522492c00912b5 0x2454341498012)) (q (w 0x245e00489169253 0x16f2497c00914dd 0x2436b45bd8012 0x1b8e00486e28daf) (w 0x2e4a49bc00913c1 0x2459e493f8012 0x25660048c7c929b 0x1c122a8c0090aa1)))) (q (q (q (w 0x243be47058012 0x256e0048c5c8efb 0x1f9a4c3c00918d1 0x2465047e78012) (w 0x26660048b949313 0x2daa4d1c0091a01 0x245ae49b18012 0x271e0048d1e9367)) (q (w 0x216a4e6c0091a41 0x24514485b8012 0x27660048d4093a7 0x2d924f0c0091a11) (w 0x246ba49ef8012 0x27ce0048d2493e3 0x265a4fcc0091a35 0x2461049978012))) (q (q (w 0x28960048c0a943f 0x27d2485c0091215 0x243de49f58012 0x1a600480688f7b) (w 0x26b2004c0090301 0x39c655418184ea 0x22e04580b084eb 0x23a058c109011d)) (q (w 0xa5c5b649ad8122 0x1ef618787bc9453 0x2482527c921066d 0x236252ac8c900ce) (w 0x29be31f8a6398ae 0x1dc253bc1370956 0x1f2253fc27f18ca 0x19ac2df88d9122e))))))) (q (q (q (q (q (q (w 0x1f2446387b8950f 0x19ac2df891711b2 0x2a4639f81d30c1e 0x1fac03189c507d9) (w 0x309c3f28a91157f 0x1f1c2bf859b0b42 0x2a4619186fb0f3e 0x1bec3cf87c71389)) (q (w 0x183453b8abe95b7 0x1bec3cf87c7151a 0xfb255fca910646 0x2b7e3f5806315b6) (w 0x2a441918abf117a 0x2b7c3058a769523 0x1fa41918a910b46 0x2a4656d872294ef))) (q (q (w 0x248c2dc8bb30155 0x156c6bf8c1d151a 0x1f92055c7eb0b36 0x35454880ab17c2) (w 0x248e170873f0e46 0x29be2dc855f14dd 0xc64548c96d0ee1 0x74c30885b90c7e)) (q (w 0x2ac3f282e10e7e 0x2afe19180630c5a 0x2a3445e857f13c9 0x1f940e98545157e) (w 0x248c031862d0156 0x29dc170873f0646 0xfc59c40ab8fd2 0x61c07749239546)))) (q (q (q (w 0x4f2090c1250242 0x119c4f94187930e 0x29de49088a093e7 0x9dc2c985070bb1) (w 0x165c5d94abf8956 0x1c9c20b87028b2f 0x141c2be47038412 0x171a393c60d0106)) (q (w 0x2a346114adb86b6 0x1fa416d8786951b 0x2ae3f48cc50156 0xcb229bc4590a6d) (w 0x7d429487e98956 0x29d415e83670b5a 0x29d607b82f315da 0x18f256fc0e70559))) (q (q (w 0xa246884af1826e 0x2c0e2cd868a95fb 0x41a582c5f70a41 0xa3c00d410786de) (w 0x10ac1564b07851a 0x2c2e09b863e9613 0xd6c536886d0869 0x4c02688b490db)) (q (w 0x9dc5b386e294db 0x2c6e41d87e48dc7 0x7d413b855b0435 0x2c7e4538b410fca) (w 0x1e1c19581591b49 0xae44b681c9163e 0x1cfc3e3879f0df6 0x140c1a44b1f84fe))))) (q (q (q (q (w 0x1cfc13f8b1a966f 0x107620e8c249637 0x2f6c28f8a2906e2 0x25b40e489270a76) (w 0x28a6026855b0b6e 0x18840e4857f0d15 0x28a43f5860112da 0x10ca514cb1b0156)) (q (w 0x12c454841301be 0x27341ac81df03de 0x32aa4e6c35b00da 0xf441cc496192c2) (w 0x11dc61243d587aa 0x2f6c15080cb0866 0xfc4b689610392 0x9fc209845b139a))) (q (q (w 0x9242da49618ab6 0x13d44d2852b167b 0xa9428f839f092e 0x196c34a8c7b0696) (w 0x30dc32589910d86 0x7440e582a11962 0x15241b4896d0392 0x1f6c02583590f72)) (q (w 0x1e7c37d811b12c2 0x156c286827f0156 0x25846c4872292c3 0x1cfc58f8b1b1452) (w 0x268c0e48bea92c3 0x28a613b89ed13be 0x17445b881d0035 0xb45cc808f04a6)))) (q (q (q (w 0x27b468789df1452 0x1c8c4b0877104ee 0x8d4153481d8ab6 0x62406a87b10662) (w 0x1bec3cf89eb0f8e 0x77c4fc49df8156 0x25dc5ed851b082e 0x25de2ad85910a02)) (q (w 0x1cfc40e89df0f0d 0x1634598481d8e46 0x20743f588ff15f6 0x1f1c3cf86fb13d6) (w 0x207639180ab0e7e 0x1cfc40e8b2f0fc9 0xa446b8481d8156 0x18842f1852f03ea))) (q (q (w 0x3b44d749df8156 0x17b453f88df0fb6 0x34c24d7c7b9053e 0x309463d846d0cc2) (w 0x277c2bf85230696 0x248c3ed8bdb06d2 0x156c4d781c903a2 0x1f9408d87c70f3e)) (q (w 0x2ac3dc85491af2 0x20744b087710e7e 0x74c2a2893a8cc3 0x26243f249af8b12) (w 0x2ac0258467135e 0x25843b8881d0e7e 0x15644e649df8cc2 0x26bc3f24a2988c2)))))) (q (q (q (q (q (w 0x1cfc33089df1452 0x1a42330c81d0156 0x1dc410482c90bf2 0xdc2348c66112c2) (w 0x277e44b877d00da 0x1984348810918ca 0x198640e89610ee2 0xdc4459880b0fc9)) (q (w 0x1b438246918156 0x1a46086869106ea 0x21346878b770035 0x23e2514c55d0e0b) (w 0x274434b82a5854a 0x23fc2f6858d0d42 0x2a9c22185af0b62 0x15241b48ccf096e))) (q (q (w 0x22cc3f28a290f72 0x42408687db0d22 0x1e7c37d80ed020a 0x2742348c0ab0f8e) (w 0x110c2d885ed054a 0x12ec05c8369154e 0x1a8434b8d310cf2 0x152457d88ff0b1a)) (q (w 0x1f6c66780b9896e 0x46c3e3879f0df6 0x2ce43dc87710156 0x15443b887eb007e) (w 0x1dc43f580630d22 0x1b444742a58a1a 0x1dc43f580630d22 0x258440e8661054a)))) (q (q (q (w 0x1dc403187050e7e 0x207433082a50aba 0xd62382c73f12c2 0xb2c10480090096) (w 0x1a441528705061a 0x207433087eb00c6 0x2639f89610ee2 0x24152c8b30fc9)) (q (w 0x1cfc05586610fd6 0x248416181348013 0xa2445289d5130e 0x1d6407380090eb2) (w 0x39c3ac42c38012 0x41414481330012 0x4ce00487590586 0x9442bc83b9188d))) (q (q (w 0x22dc6b086408587 0x35c46a281090586 0x17fc031831911be 0x4cc00487590512) (w 0x2bf40f68c3e8587 0x198445887e48cc3 0x1d64055873f0402 0x2e32161c2c30012)) (q (w 0x239c0828067195a 0xa2416182c9058a 0x4cc03180090eb2 0xb0e14586fc8267) (w 0x1d6439f81ed0549 0x249a152c0ab0012 0xab42fc8b070ab6 0x39c45987e503da))))) (q (q (q (q (w 0x1d6405587eb0e7e 0x22cc39f46618012 0x1c1624b8d568d23 0x2ac4cc866f0861) (w 0x13d427b88f48cdf 0x724643481d8a22 0x178c23382ad0f72 0x2ac310866f0516)) (q (w 0x33ea337c0090eb2 0x15744a2488f8342 0xbc2df89169163 0x1842ad851f0446) (w 0x17e42fa828d160e 0x198409981ed055a 0x19ba017c0090eb2 0x2ac01787e50b12))) (q (q (w 0x243ac80e70e7e 0x2416b8758805f 0x190c01f81368267 0x7741564661889a) (w 0x12ac418466f851a 0x22ba418c1dd0406 0xbcc2ab48b78ab2 0x1dc40db87eb128b)) (q (w 0x2ac30e879f0412 0xbc39181330f0e 0x1a4634880aa92c3 0x18746948201036d) (w 0x243ac802f0e46 0x28a605581330f0e 0x2ac30e8d7d036d 0xbc39181330f0e)))) (q (q (q (w 0x241253fc0090eb2 0x1f941448589170a 0x1cfc5148a7f036e 0x4cc3c380ab0c3a) (w 0x243ac802f0e46 0x209c391496192c2 0x4cc3c382f3005e 0xfac3b889610fd6)) (q (w 0x1d644b087eb054a 0x26ac67442a58012 0x1f94152855b1a52 0x2ac4b087eb1166) (w 0xa9600487590e7e 0x2b2a4b0c8ff0155 0x6dc53f8289132e 0x4cc3c380ab0c3a))) (q (q (w 0x7b4152802f0e46 0x28a62ad80090eb2 0x1024043804918ad 0x148c127835b06c2) (w 0x28a43f589610afe 0x1d640f6855b17b6 0xa246b8424f8012 0x1f9445987eb036e)) (q (w 0xbc391873f049e 0x2ac30e81330f0e 0x93e15280090eb2 0x1cfe0f689ab0d15) (w 0x1d6405586910fca 0x6da127c24f0012 0x187412787eb1ae2 0x1d6414582a50156)))))))) (q (q (q (q (q (q (q (w 0x1c8c09987870012 0xbe16e8009805e 0xcac12081611aa1 0x47c004822f0662) (w 0x1d6406a86fb0f8e 0xec2017c189005e 0x157c58c4133852a 0xa9608288de849f)) (q (w 0x76c0f3801b1522 0x1c8c03180090392 0x1b3a0f3c323005e 0x2ac3e3879f0df6) (w 0x7d44b487da8157 0xc646b8894b102a 0x1ee405587710522 0x2413781e7049e))) (q (q (w 0xc8c017872300c6 0x22c15c40ab8fca 0x22e13f896d0542 0x2ac0f4855b1069) (w 0x1e6411d41e78012 0x184033801b044a 0x1c8c13788cd0012 0x156c4eb859f005e)) (q (w 0x6e00480ab03d2 0x83c11d80870f31 0x543c582a506e6 0x1c8c031826f0036) (w 0x7a44eb8323005e 0x24055859f0ab6 0xb743ac401b83ce 0x2aea00dc0090036)))) (q (q (q (w 0xb643c3402f86de 0x1f22004c0090036 0x7a00dc90919f2 0x4b445240ab94aa) (w 0x3aa096c987040a 0x220a0f3c015001a 0x1caa112c35b08ce 0x18c0048b35169e)) (q (w 0x8e611c83a68763 0x122c2488a831799 0x7442084691934a 0x16bc27d84bd14ca) (w 0x97c43886511562 0x90424982e10e1e 0x20644ab8a8300e6 0xfb40c88b3f1586))) (q (q (w 0x1c7439583b10e52 0x18c00487170da2 0x28ac51389c480e7 0xec60048073032e) (w 0x10e409280950201 0xec464983ab01aa 0xcc46ce824105e6 0x65c5138a831056)) (q (w 0x11fa1d8c00900e6 0x28ac51383b10f5e 0x1ce0048073032e 0xbf21d8ca2d16c5) (w 0x12c44708b0117be 0xa0401083b10d26 0x49415388210bce 0xeac06a818b0542))))) (q (q (q (q (w 0x1b843c082fd9b3a 0x1cc38a878f0ef6 0x137a031c0630012 0x2b72039c3f50922) (w 0xec626f84db013a 0x289c590849115c5 0xf941f4852a87db 0x104c59587c48823)) (q (w 0x1aec23189150096 0x2acc025447f86b6 0xd6c35d8463093e 0xbcc644447f88fe) (w 0x156c23489cc89f7 0x1bee13b898e8d77 0x1bec3c083a9131d 0x62c26e46fb8ab6))) (q (q (w 0x1c7400483e707c6 0x11fa37dc0090df6 0xa6c37d847f8d76 0x15240fa87b30ab6) (w 0xfa41f284110a66 0x1f2c2a284108a67 0x178c51045338a66 0x29ac3e146bb8a66)) (q (w 0xf9c01f87b30d6e 0x14cc35d87d70bd2 0x1bee23389cc8d77 0xa6c35d855908fd) (w 0x11fe29984f70f96 0x17ac27a883d116d 0x1aee29984f70f96 0x1364244841312c5)))) (q (q (q (w 0xdfc1a583e707c6 0x1ecc2a486b70f86 0x17a423f80090d76 0xf941f185330bd6) (w 0x534150447f87ce 0x14ce2f48410829b 0x333421746bb887e 0x11943ce84a10f86)) (q (w 0x532391c3e707ca 0x288426c8a270bce 0xf8c6a987230012 0x53426c472387ce) (w 0x53651383e707c6 0x225c498844b1869 0x10fc3b587c30412 0xf9c1f285ed04fe))) (q (q (w 0x1f5c0a6847f026e 0xf941f1837e829b 0x1d6616d8d528897 0x135c0a6862d00c6) (w 0x206c6a78c24829b 0x17b408e82a28ee3 0x1ce421f844503a6 0x1e74173871d0f86)) (q (w 0xe0c1bf834b0e46 0x2afc3b887cb0a96 0x354c1f383e507c6 0x47623f814d0012) (w 0x1e74435803901d5 0xa4438f88330222 0x1794176843f0f86 0x13ec3b58a211912)))))) (q (q (q (q (q (w 0xa6c6a9811d0f02 0x2423f83e707ca 0x16fc047411d829a 0x14f419685f1040e) (w 0x4dc40689e306e2 0x11fc255811d0fae 0x4760a6800906ee 0x1eca0a6c1e90d15)) (q (w 0x8c2151c11d0e1a 0x183c546423186de 0x274a29ec5f30c1a 0x1c2404186af00ca) (w 0x11741188555123e 0x10fc3e1829106de 0x1dac2ff85e50412 0xb6c3c084fb1442))) (q (q (w 0xdd41f383e50546 0x19623f811d0f66 0x11fc2de87590fad 0x245a151c11d0f66) (w 0x236227dc66b063a 0x18c27d866b0f92 0x1ecc03282a308fe 0x3c3574063823a)) (q (w 0x2a3a032c019002e 0x118c00442a387b6 0x1286250800888c7 0x22232c4650011) (w 0xffc004449f893e 0x1326264800887ff 0x22262c4c50011 0x133400444c7898e)))) (q (q (q (w 0x132e2658008899b 0x22270c4e10011 0x100c00444e389c6 0x139e27380088807) (w 0x22203c4070011 0x1174004446988d2 0x117e22f800888bb 0x2222bc4570011)) (q (w 0x69400444e589ca 0x126624c8008834b 0x2224dc49b0011 0x67c00444c38986) (w 0x6760ce8008833f 0x220d3c1a70011 0x13cc00441a38346 0x13a6274800889e7))) (q (q (w 0x22276c4ed0011 0x13ac00444ef89de 0x26278800889d7 0x134a268c4d709a1) (w 0x135c20444d389ae 0x11ae26b846a8813 0x6b2253c4d7094d 0x135c0d541ad89ae)) (q (w 0x135e2338c148357 0x242a278c55b139d 0x118c29e44fb810e 0x6060d081808a7b) (w 0x2a32083c461020d 0xeb4695455588c6 0x50602281408b7b 0x1d4a0adc15b195d))))) (q (q (q (q (w 0x1c72386c06305ca 0x1c8e23384631ab6 0x19aa3acca1f0865 0x1c343c0882705da) (w 0x1282335c7d70e3a 0x102c218848909b2 0xf9c1f283e3087e 0x1c343c0872301ce)) (q (w 0x104c2a087588ee3 0x1dc43e1454186de 0x19ac0738aa10a82 0x1f5c38687810e46) (w 0xe541e7800e8a83 0x80c118466b872e 0x134c250423189fe 0x39c6558aa10eb3))) (q (q (w 0x2a843ac84308ee3 0xbc38480d68eb3 0x1c743ac80e901c2 0x114442a81770ee2) (w 0x1c8c316836f0826 0xbe38687810a82 0x356c29e8ccd0bf9 0x78438e828d09fe)) (q (w 0xf9407480e101ce 0x1504386878107ce 0x10c22a0c02f0f86 0xf946ad84a1199a) (w 0x17ec6d1475987ce 0x287c14587ec8ee3 0x1c7455087710866 0x1c343c087230eb2)))) (q (q (q (w 0xdd401787c30a82 0xbc0318752805f 0x47416f8752805f 0x289a017c02f0f66) (w 0x14cc35b40638322 0x100c2f0453387ce 0xf9c1f286ba8a83 0x14ce2a485328d77)) (q (w 0x128427485cb0c79 0x1f0c35d802e8e47 0x29241ad84a28eb3 0x150c2a485450f66) (w 0x1fc03e807b0eb2 0x1d4c1d183a10736 0x1e02251c02f08fe 0x11fc3a9806305ca))) (q (q (w 0x115c2514063805e 0x39c0d4475980c6 0x114c0b484130862 0x13a40548403007e) (w 0xbc23f875309da 0x18c3ac870d0946 0x14f42c9862a8e1b 0x1524225453d8aaa)) (q (w 0x2acc1a5853d0f66 0x130c3ac802f0826 0xbe03184a30e1a 0xba225c4c914ad) (w 0x13a2017c0630942 0x19ca031c4ed0152 0xa3446940a986de 0x127c24c86af00ca))))))) (q (q (q (q (q (q (w 0x10cc21780e901c2 0xeec02688ec8947 0x14f60f6853a8777 0x1f5a251c34b0945) (w 0xbc2db85559aa6 0x152c35d45338a66 0x1f5c44b876a8d77 0x1aec2228d5301ee)) (q (w 0xdc429987cb0d77 0x118c3e1871d0f66 0xf9c1f2845708ca 0x128c3eb470d805e) (w 0x10fc6a9837f0816 0xbc1f383e507c6 0x2342251c11d0ea6 0x152c2514759880e))) (q (q (w 0x127c274476b8e1a 0x104c1e2477187fe 0x19452b8554878b 0x1dac6ac83c50932) (w 0xe6c03f807d00f6 0xbc3b883a30742 0x1ee3d987cb0e1a 0x141c05386430aa9)) (q (w 0x2424c8065133a 0x1ec1ba840309d2 0x1ee017870d0ee2 0x151403ec4f70821) (w 0x1ee3e5807b00ff 0x1921cdc02f1aa5 0x156427489150932 0x1c343b8840306b6)))) (q (q (q (w 0x156c53143a180f6 0xe8e2c885b90c86 0x1552208c1ed17b5 0xe8e03d802f0746) (w 0x156c4e485d519d1 0x13a44d884311302 0x19420a849909da 0x1ecc08e87530746)) (q (w 0x1c343b8807b0742 0x80c2a4853080f7 0x38456586af03ea 0xf9449480e901ce) (w 0x1d4c0f6837707d2 0x14cc3e143a1823a 0xe8e1bb8457088e 0x1ec1d1855b0741))) (q (q (w 0x11d423e842e8743 0x127c44283568747 0x156448a83a300ca 0x1eca1abc46306b6) (w 0xd5e03d83570742 0x133403e89170a7d 0x1f2c201839b0fae 0x128a03ec07b06ae)) (q (w 0x1f2c03e87b300fe 0x1eca03ec7c306ae 0x118c223871d0d76 0xf943e1807d08ca) (w 0xd5c3e5802f07ce 0xe6c3eb407d80f6 0x1f603d807d0992 0xdbc3698a1f071d))))) (q (q (q (q (w 0x1fe20184630986 0xe6e2ef82170659 0x141c04784c700c9 0xe5c1aa839b0a16) (w 0x118c03d88f1071e 0x127c279439b8806 0x23c1d1816d00ca 0x118c03d806b0712)) (q (w 0x131c4e389b080cb 0xe6450f847508fa 0x118c03d850b00ca 0xe621c4c39b0806) (w 0x9a42638065143e 0x1ec1c485df122e 0x1961cd840308c6 0x177c48b84cd0aa9))) (q (q (w 0x1ecc20180650a0e 0x1f42a1854b0a8a 0x1ec1ab87cb005e 0x133445987d680cb) (w 0x1ce401787d3122e 0x14fc2aa407d84de 0x11fc3d9840300fa 0x1ec0328753023a)) (q (w 0x19601783570f96 0x104c469804d0839 0xf9c1f1880680f7 0xbe01787d300ca) (w 0xdbc3698477143d 0x372032c45910b6 0x240c274407d83da 0xd5e0f6888c823b)))) (q (q (q (w 0xe2624184850bf9 0x213a1cdc47d0f99 0x146a159c5eb0566 0x30942f8855b0b36) (w 0x7821d0c60d0c1e 0x280c00b8019001e 0x12a45d2874887c7 0xf9e10487de87cb)) (q (w 0x202c104895506e1 0x10761ff84f287d3 0x3ba223c02f1265 0xbc3d840ef805e) (w 0x120e017879688ff 0x1a82242c02f0ca1 0xbc33244a3805e 0x20601780808a67))) (q (q (w 0x195a29fc02f0ccd 0xbc3524555805e 0x195e017866c8ca3 0xe9a329c02f0ca5) (w 0xbc43843a7805e 0x199e0178a188ccb 0xbfa200c02f0801 0xbc53942ff805e)) (q (w 0x1a1e01786868cdb 0x2b92350c02f15a9 0xbc56946a5805e 0x1aee0178b9e8d5f) (w 0x2a02386c02f1629 0xbc558471d805e 0x40601781008e73 0x5423a9c02f14a1)))))) (q (q (q (q (q (w 0xbc4044151805e 0x1e060178bcc8ed7 0x50a0dec02f0379 0xbc5214143805e) (w 0x1e5e0178cea8f0f 0x34ba3ccc02f1599 0xbc5b7479d805e 0x1ec601788168f3f)) (q (w 0x350a3d9c02f1a61 0xbc32447b9805e 0x1f0e0178ce68c93 0x27f23e3c02f1981) (w 0xbc15d47c9805e 0x1f2e0178c028577 0x27123e6c02f11f5 0xbc45547d3805e))) (q (q (w 0x1f6e0178d328faf 0x2e2090c02f0241 0xbc36740b9805e 0x22e017808a8d9f) (w 0x1a4211cc02f0471 0xbc17e4691805e 0xbe0178d8085fb 0x1f7e65588530231)) (q (w 0x1f961a886970945 0x17f2054c4130151 0xdd403f47eb8512 0x1fe209836f0ce6) (w 0x19ce24f84991779 0x1fb61ad87c5122a 0x201e20a84990ff1 0x134a404cbdb1129)))) (q (q (q (w 0x158c1d3480d8902 0x1b0c2d948178796 0x17bc05b82a08b67 0x206e587850f0506) (w 0x87241ec9170bbd 0x1324320485b80d6 0x15062af854090d7 0x25a40fa8aaf0431)) (q (w 0x21c204487186d2 0x100c1cb48858092 0x22562c48904911b 0x199244bc3a11471) (w 0x69c04748ab85de 0x9942ee48d1833e 0x234e09b87a684cb 0x20d246cc4c90899))) (q (q (w 0x20d60f282090956 0x13dc15d8add0d6d 0x3e607c844291db 0x2d1c2f286050d76) (w 0x13dc2c485110c42 0x145247dc3690a8a 0x19ea481c1d5069e 0x16fc268490b832e)) (q (w 0x298436d45bf95e2 0x1b6e09b85b70026 0x209a48fc4c515e1 0x122c3a9493185e6) (w 0xf3c2eb448b8922 0x152454c49338a36 0x258648b85dc9297 0x1fd62a881050fe9))))) (q (q (q (q (w 0x271614982950d95 0x30da4e4c4a10c55 0x9c15349cd83a2 0x271453b40298052) (w 0x87c134820e938b 0x340308b7515fa 0xa2c15649cf83da 0x278e0f689d381ce)) (q (w 0xddc06d897f08c9 0x128455287f693fb 0x4fc24484fb035a 0x21dc233810310a6) (w 0x1d1c5b980e700da 0x278c3f889d303ca 0xb7c3fb410385ae 0x1f042a58c8f10ef))) (q (q (w 0x7943a381c90206 0x40e4f187f113a6 0x7124e9c657196d 0x82434f49e3848e) (w 0x2e6c3be4a198956 0x233a510c2890412 0x13ec04748cf840e 0x157c2018398944f)) (q (w 0x290e5b0811e9453 0x2b9c3d986b314a5 0x1c2c2aa87af15f6 0xcc44f381b904be) (w 0x1de4081872b0312 0xb743a382df0fee 0x24da524c2d70f1e 0x1e3a49bc921137e)))) (q (q (q (w 0x287410c49bf85ae 0x80450ec84704b6 0x3a407080d70312 0x1cac4df83eb0196) (w 0x2052528ca490206 0x292414489051b26 0x724081872b137e 0x1fc40f287470b12)) (q (w 0x2872081ca5103da 0x80415580cb0312 0xaae07480e101ae 0xd9243bc10310ed) (w 0x3844d8843508c6 0x252a1b2c00b002a 0x180c1d849bf8b5a 0x158c4a54a1d8c46))) (q (q (w 0x180c31085658aca 0x1f545cd89169493 0x1b5a381c2090e06 0x1de4395846700da) (w 0xa9c13f80cb01aa 0x24142a587c1053e 0x1abc3f84a519276 0x1b411188cd0392)) (q (w 0x9bc2af87af0e16 0x1f5c3104a538e8e 0xa846c685e70fe2 0x1c2c529872b01aa) (w 0x176a3ebc7470f5e 0x162452845358a6a 0x8bc3eb4a5383a6 0x34435d47d78fee))))))))) (q (q (q (q (q (q (q (q (w 0x180c30282a10a22 0x152c31085e70bc6 0x29543eb87c094ab 0x1fdc3858a51039e) (w 0x2b9c56182388faf 0x1abc528c5870b02 0x294c3a387d714ab 0x1f5e3fb87af0e16)) (q (w 0x3441e386bb1651 0x181415085110c4e 0x18842f385e30c06 0x118c33984f28d77) (w 0x1f5e30e87d694a7 0x241a530c8770ec1 0x30aa483c5fb051e 0x8245db4a63851e))) (q (q (w 0x74c2c488c694cb 0x2c4c55a802e918f 0xbe49d8581053e 0x27ea2e9c5d30c55) (w 0xbcc04546538ca6 0x29ae25883b293f7 0x16ca539c1a5066d 0x181c21f836d0d36)) (q (w 0x12c447086390bca 0x16ce04d84d886db 0x2c041c283c707b9 0xd9c196854306da) (w 0xfdc26c81f50b5a 0x91c2f2843f0a52 0x1ff407d88f7056e 0x10e464986390c0e)))) (q (q (q (w 0x12c4470860912de 0x15c00081fc86db 0x196434183c7070a 0x14cc0408a0d0e72) (w 0xfdc2a184d906da 0x91c1b38529065a 0x16b415b843f03ea 0x3ec2f286090c0e)) (q (w 0x1ff4470863911ee 0x12c421c896f1926 0x119c09f4001953a 0xb6c3a541fd80da) (w 0xbcc1eec2df06db 0x335c3c443f78002 0x329c39a443f85b6 0x17e414b829905b6))) (q (q (w 0x28e44bb8bd689b3 0x10fc26c82db0c22 0x417983f704fe 0x10fe2d984da87ef) (w 0x5f226cc1ef1161 0x99c4c3417d8912 0x14a61fb876c84cf 0x417982d70f19)) (q (w 0x14a62948b4f07ee 0x14a41fb8c790e51 0x81c10d45b3969e 0x1efa303c26b0956) (w 0x1fbc2428069031e 0x72441d81cb0c9a 0xa7c3a280d101b2 0x12c43c682d90542))))) (q (q (q (q (w 0x417c82fb05e6 0x9fc52583f71742 0x2d3c2d98529055e 0x1a620185d68003) (w 0xbee23284a110a5 0x13ca2d9c4a1086d 0x1c3231cc4630806 0x8fc3b546598c9a)) (q (w 0x75c52886ba8e1b 0x34741a346bb839e 0x11940d7843110a6 0x11fc24484950c9a) (w 0x974242447f8c4e 0x68c047473984be 0x23de20b83469163 0x1fd235dc6bb0d5d))) (q (q (w 0x1b455183590096 0x25be0ce808e86b3 0x7443d84a0d8346 0xa9c528cafb1497) (w 0xf241e1837e94ef 0x236620988d88793 0x206c3524a7f88ae 0x12443108581005e)) (q (w 0x1f2a017c6230a96 0x28b42234a8181aa 0x19c12c8d0a951b 0x15443ea881506e2) (w 0x154640587f507ce 0x8640968067149d 0x2ae3f380aa8fab 0x271466889230dcd)))) (q (q (q (w 0x2ac09689ed14e6 0x19c490806d0d7e 0x1f9e14a829300c2 0x1f9e3f382171299) (w 0xcda4e2c0e50ecd 0x9dc10c812d057e 0x17a422147e78fce 0x13424f6c369109e)) (q (w 0x33443654a8f88ea 0x2ce406f86e70d7e 0x2a660728a91807e 0x296254ec0e50dcd) (w 0xc3c49a4aa186d2 0x4b23f3c7e7189e 0x2a644ea412d84ce 0xcdc10089210582))) (q (q (w 0x1f9c05582770faa 0x24d40474267825a 0x1f523f3c1090582 0x8143f347d5929a) (w 0x119c09e47e78faa 0x1f9c096826700da 0x1b4234813c84cf 0x19c10b8a4e93ab)) (q (w 0x1d6a3eac7d5025a 0x99c2324a4f8ab6 0x4b43f387d5027a 0x99e06f8a9c825b) (w 0x1f5645289870269 0x1afa0c3c8a5030d 0x8545db47e7806e 0x37c3ea4a99825a)))))) (q (q (q (q (q (w 0x278c5534a9d820a 0xc427949e394b2 0x22a442688d68063 0x261c233890f164e) (w 0x248c0258a9d113e 0x7d44f64aaf8156 0x235c11086bf0dce 0x61c59380ed109a)) (q (w 0x2ac491889f130e 0x2a420c3caaf153a 0x27b407687d50f7a 0x2ac49186e70d7e) (w 0x119411081f5153a 0x2ae13b8aaf030e 0x4b40dd894d11ad 0x8841608934830f))) (q (q (w 0x1f54084884d011e 0x227c09680ab006e 0x2eda055ca99030e 0x2ae09680ab0426) (w 0x245c08483170595 0x2e6a096c2011a1e 0x61e14a8917042e 0x5c410d8205011d)) (q (w 0x22041638067030e 0x1afc082829501be 0x23a0c3c061025a 0x22040b88217862a) (w 0x61c10982cb01be 0x19c35f8295020a 0x13ea0c3c12d00c2 0x884102808f054a)))) (q (q (q (w 0x220409a8167122e 0xa542a1818701be 0x15242a287bb020a 0x3944a481348427) (w 0x2dd412d89170212 0x4b40c382130d7e 0x15242a2877f0f76 0x2dd2109c0ab0a86)) (q (w 0x1dfc09686bf0752 0x2d465c42c18156 0x241401487bd8502 0x74c5f08755053e) (w 0x2e0244fc6ed0fab 0x76c10d494980c2 0x252435f8201129b 0x1eec1d4889f0e6e))) (q (q (w 0x2ac3bf82130582 0x1efc1a585b28583 0x1f04459888908ca 0xa4c0ed8c4f0e6e) (w 0x7240c386bf0f76 0x81410d82211706 0xea61608917011e 0x4240ce84650271)) (q (w 0x352a1d4c2c10752 0x1eec27b89050afe 0x72435f81f503de 0x9e411188d70442) (w 0x9bc4a645b380ce 0x1eec100889f0e6e 0x84c03081870d7e 0x88c46b87e6830f))))) (q (q (q (q (w 0x674232813c8fcf 0x61c3f389170212 0x84c2d983a90582 0x8040ee821e830f) (w 0x38e0718b568583 0x2b7a160c2c10d7e 0xb0403086bf03ba 0x61e0c387510512)) (q (w 0xb0640280e707d5 0x24121d4c2e10e6d 0x2f8441d87550f7a 0x1aec3df45b383a6) (w 0x84c00e85b30752 0x61c43c87910dda 0x1cda00ec2c10ea2 0x313a2d9c9af04da))) (q (q (w 0x1d5614988eb04f2 0x16cc3ea83a90f7d 0xb043a8801d0d7e 0x1bb4109818710f2) (w 0x61e1498c4e803b 0x327a131c2631945 0x23a160c13502f6 0x13ec0a283a991ba)) (q (w 0x414440862d136e 0x32520a2c29501be 0x313c163806705da 0xa5406f81450f82) (w 0x74055877f020a 0x41414a82c0803b 0x191a0a2c06701be 0xc5c16342c18502)))) (q (q (q (w 0x4142d9c8dd011e 0x16ca0a2c295028a 0x13f432345b3852a 0x23a27ec84f12d2) (w 0x50235fc8dd062e 0x17b457c47bd848e 0x2a9c22182470282 0x103c15080d914b2)) (q (w 0xda45a484430bda 0x4fc10288b08fab 0x1d5437380610432 0x61c3734755922e) (w 0x1d520c3c06100ce 0x16b45cb475588ca 0x17ac6b881f50a5a 0x172445e47e784fa))) (q (q (w 0x59426d84890c7e 0x9043f08223088e 0x64440c897f04b6 0x424048875512ae) (w 0x237c18c8617189e 0x1bdc31682af0522 0x32c14f81c9030e 0x1d52402c1450542)) (q (w 0x1d560c38465164a 0x7d429685ad0c7d 0xbb42ff85e30432 0x255c40c880504b6) (w 0x32c14f81c90eaa 0x5140c382130542 0x1d5649182130fce 0x1f9e37382671939))))))) (q (q (q (q (q (q (w 0x5ec09e80670d7d 0x1f9c45182ed0656 0x2016033808e8d7f 0x196243cc13f175e) (w 0x179c14181d116f2 0x21e406582a1054e 0x343a43cc1af02f6 0xbdc0a187dd0ab6)) (q (w 0xcac12d825f04ba 0x9b439e88790662 0x23a43cc79b0dee 0x4fc27d889f975e) (w 0x21e4373826700c2 0x1afe3f186bf0212 0x26dc09d80a10b65 0x1afe35f810501be))) (q (q (w 0xebc2b984090bb9 0xb54170857904a2 0xa4427d8c3102ce 0xb2c30888df04b6) (w 0x4d403081e084a3 0x228c1338251136e 0x2d3c40c87e105da 0x237c3f1846712ae)) (q (w 0x6b464c87e683c3 0x4ec09c80670b66 0x946055878503c2 0x4ec09c806712dd) (w 0x94646e825108ca 0x13ec09e81e108c9 0x228c18b808f00ce 0x237c46e825104ce)))) (q (q (q (w 0x1e120f0c0ab0f0a 0x35c43be80ab0d7e 0x4ac09487570402 0x42414880e704ce) (w 0x1c241a4412b83c2 0x824255891b0266 0x1b403083710d7e 0x1b5a128c0ab0f0a)) (q (w 0x2ac3c282510d7e 0x27740a1412b8256 0xcc440c8a8305ea 0x11945a781910fc2) (w 0x1f8c3cd86f70256 0x2dd2095c0ab0f0a 0x4bc1f886e70ab6 0x255c12d81e1020a))) (q (q (w 0xdc440586bf08ca 0x1e1409587dd06b2 0x4140f0412b8156 0x39c1568671025f) (w 0x4ae09587570512 0x4ac05587550f09 0x202a128c75703c3 0x38c3ab837103c2)) (q (w 0x38c0a286e681c7 0x2e32071c0ab0f0a 0xa4c10081df030e 0x38e09580e3002a) (w 0x9e44d985190bc1 0xe346278b87010a 0x26242ae835f125e 0x4ac03687f50096))))) (q (q (q (q (w 0xa5426c86e683c3 0x78448e8c4f0bf2 0x15743fa88cb0096 0x38e09580e300da) (w 0xa541498a9f0dcd 0x12c10441e18bf6 0x313c4cb891d06bf 0x20ea0f0c12b03c2)) (q (w 0xe36144875704fa 0x25221f8c0e30fba 0x1b9c1f8873d04de 0x277a1f8c2950526) (w 0x13660958c4f010a 0x245c111867104a1 0x235a28cc067010a 0x4ac627806704f2))) (q (q (w 0x4ac15286e68ce3 0x1afc00585188d7f 0x13640958c4f0ce2 0x1d5a0f0c1e107e2) (w 0x99c1f8c3eb0eaa 0x2ac3c28201042a 0x2d5c12844d98256 0x784255855f04a3)) (q (w 0x4ac1498d708a33 0x1b9c13385188ce3 0x157c26c81330ce2 0xfc20f0c1e10956) (w 0x1e14137801f049e 0x78401c812b0156 0xd0c39e812b030e 0x4ac15281e113f2)))) (q (q (q (w 0x4bc4fc89a284cf 0x4ac627808503c2 0xd0c01c820904a2 0x1f741c681e1025e) (w 0x18fa01cc26701c6 0x2e342e788e70bea 0x27e410f821904f2 0x4ac01c8133030e)) (q (w 0xe60958dab03c2 0x2e940b888df1019 0x117c086841b0192 0x116c09d4085997a) (w 0x212071c10d00c2 0x32f41048461007e 0x1cd414a89550d3a 0x43445680ab01c6))) (q (q (w 0x260c01c80df010b 0x43445680ab010a 0x1c7c01c40858072 0x68c15f889c81c7) (w 0x38c0868b531882 0x4f2095c03908be 0x276a097c0670346 0x23c4ea8179007e)) (q (w 0x814104812f113a 0x117c09589511282 0xe60718039021a 0x38c17688190109) (w 0x13ec10b40858072 0x184072813502d6 0x13dc54b852a81c7 0x10d454788bf06d2)))))) (q (q (q (q (q (w 0x150c0f789f90eb6 0x4d405389f10432 0x10e423380e50ea2 0x3462080610016) (w 0xb242fc85f50bf6 0x21407188e70642 0x23c27d89b681c7 0x4ae06f888102e2)) (q (w 0x38c45681330ddd 0xc5c513813481c7 0x814377806101ca 0x81409580e30402) (w 0x38e46f80e3057e 0x16c42d781570cc9 0x2d2c61883c1031e 0x1d343b084fb0962))) (q (q (w 0x2143fd87750db2 0x19142d685308257 0x1524042836902da 0xd8c0f7803c82d7) (w 0xf44b4875a807b 0x17d40b58c31013e 0x1d442a4812b058e 0x39409a813b08ce)) (q (w 0x1dd416581f500c2 0xf60c8808501c6 0xf43778295058d 0x313a01ec0e31146) (w 0x3012071c8e71b22 0x19c4f182190ac6 0x12a425980e30122 0x7d455384450b5a)))) (q (q (q (w 0x277c48b896906d2 0x3b436c84390ea2 0x18b43ad803d0212 0x4ae2af80850a86) (w 0xe5c37782010fa1 0x4d60338467121e 0x25a40fa82790441 0x10e402581350ea2)) (q (w 0x1d6c042803d020a 0x10e44ef813580ce 0x4ac042803d0212 0x10d454780e28277) (w 0x1840728ac911e6 0x81435185fb0dde 0x4ec04788e7189e 0x41404284390256))) (q (q (w 0x882071c03d0212 0x1c22095c205122e 0xdc43a886ef19a2 0x10e4095806d00c2) (w 0x334445c412b810a 0xa4418a813b902a 0xf408481050256 0x4ae04280e30ec2)) (q (w 0x18dc14882ed0275 0xf407684410bca 0x21407187610962 0x38c09a877c81c7) (w 0x424095808f00ce 0x2dd437740e3807a 0x156c095c917025a 0xf4082810901c6))))) (q (q (q (q (w 0xf4232812e807b 0x1b4234888c81c7 0x4b42d986ee826b 0x38e071850d149e) (w 0x4140848a4f0255 0x2d4a071c50d01c6 0x4ac084819d08ca 0x2c286803d149e)) (q (w 0x195c57940e381c6 0x4ee2fd88a08257 0x2c9409f81a3113d 0x1d7a0b5c03d08ca) (w 0x67409c41719166 0x19c5d7808f0212 0x5ae01e846502d6 0x7ec0c3c6850ca1))) (q (q (w 0xe042d885af069a 0x333c25b8a0b0a56 0x1d8427b854706d2 0x4a43a88c4f0fe6) (w 0xabc028806d00ce 0x38c3ad874d010a 0x37c3778293035e 0xea2071c16b01ca)) (q (w 0x1194097813d033a 0x227a0f0c0e3007a 0xc210bc1e10212 0x85c203846504f2) (w 0x7840848127121a 0x39406f86ef01c6 0xc201ec03d02d6 0xdc419740318346)))) (q (q (q (w 0x5ae137824e81c7 0x119c1ae8ad100b5 0x4d62af813480b7 0x121a0d1c0830af9) (w 0x268c037416f82de 0x2c00a81f30432 0xcdc51f81a702d2 0x15b429241e18596)) (q (w 0x156c20385df0bc2 0x44422b8866842f 0x99e468833684a3 0xafe1cc84590095) (w 0x18a43ae82cf0a99 0xcbe055870e859f 0x24621c6c4a10fb1 0x10543ec43a9893a))) (q (q (w 0x2bca1f8c49d0c1e 0x110c35b865701ea 0x1cea20dc3691a46 0x119c1c844d98106) (w 0x136228cc72d09f7 0x12641a58a1f1176 0x26640e484310866 0xa2423189d907d6)) (q (w 0x1cb43a28a2f0556 0xaae39885190e1e 0x8c228cc503116d 0x100c274423186ea) (w 0x1cb416f82aa8a4b 0x14c616f872c8557 0xab4073886f12b1 0x104c20b8289127e)))))))) (q (q (q (q (q (q (q (w 0x18044fe85478be6 0x143414480e7055a 0x2d3c232454d8e5a 0xab42a683568ac7) (w 0x1536396828901ce 0x15343a382a519d9 0x1cb414480e7055a 0x14c43a282ab0e6e)) (q (w 0x5841b48aa68a9b 0x1b0418085b50066 0x1ccc2c386570d1e 0xc062a58747055e) (w 0x179424b841b1029 0x1ccc18086210c4e 0x2b9c2868bc90512 0xfc282430185da))) (q (q (w 0x13246088645089a 0xc0439e841308ae 0xbb43a387370c2e 0xaac19888270482) (w 0x1c3c3968a2f0312 0x1cc429887450a9a 0x35f435189588603 0x1d0418c86170512)) (q (w 0xc0639687470602 0x32c1a589990869 0x15404e8125070a 0x205419885490ed6) (w 0xbb417b82f50312 0x269424486d5104e 0x153438783010512 0xaac39b85310e8a)))) (q (q (q (w 0x862155c7310e5a 0x2241768067101e 0xa443988209102a 0x252c65887bc8603) (w 0xc0427b896906d2 0xa7c01281c9039e 0x21415787330542 0x1ef44a543018556)) (q (w 0x19c3be441b92d2 0x106c10480891736 0x17ac1408283177e 0xa4415787330602) (w 0xc0615580850a96 0x804362855f121d 0x2cec04284390096 0x724588450580da))) (q (q (w 0x32e210fc21f072a 0x279414082830052 0x87a014c29f1626 0x12c23385050abe) (w 0x21421c82ab0a8a 0x87e180873700da 0xdd41cac82d0111 0xc0439b821f0412)) (q (w 0x22437480a2843f 0xc0600982090266 0x28c46581ef0d89 0x1d04099808900ce) (w 0x87c3a0855b043e 0x87c2ad87408147 0x26dc49386c48a0b 0x3344506884f09ea))))) (q (q (q (q (w 0x87c3a08301010a 0x28c102820103ea 0xd6439b45318a0a 0x14c610f87410a62) (w 0x313c362827916e9 0x14142988747054a 0x87c3a080a30402 0xa6c17540a38522)) (q (w 0x2f3c4ff421f8556 0xa6e3a3859b183a 0x87e1488977043e 0x1ccc39887d30e1d) (w 0x28c10f82ab0daa 0x2f4c4bb8c24843f 0x7ea152c55b082a 0x14bc33f82eb848e))) (q (q (w 0x14ba282c64b0a56 0x2722175c52b05d6 0x90c19445319412 0x904413454d8492) (w 0x25420045b3908e 0xcc414081d70d26 0xa9c08f8125145a 0x62456188270542)) (q (w 0x1d042d9873301aa 0xabc398870f043e 0x2aca051c2ab0146 0x15342da421f88ae) (w 0x10542de89fe8557 0x1fe426b89151106 0x10062ac835b08ce 0x18aa26bc3690791)))) (q (q (q (w 0x16ce50489ff094a 0x13ba197cb35065d 0x1c3a2e7c74311a2 0x36406a80d108fe) (w 0x18842f382a10196 0x306a338c7330daa 0xcbc05146858526 0x1a3e5d78266865f)) (q (w 0xc8c44880a3065e 0xb6c051432f8146 0x177a197c32f0e8a 0xc0c05146938956) (w 0xb5c396432f865e 0x2702051c0a3065e 0x1cb2197c72d06ae 0xa1c5fc46bf9042))) (q (q (w 0x180c30284a28daf 0x1cf4625870e8e77 0x28c397845708ca 0x1d560db870e8e87) (w 0x18fa3aecc4b0e79 0xbb42d68bdb185e 0x1d04453852d0ab6 0x1cbc0e781b10366)) (q (w 0x27fa0d9c1c90146 0x295c09b877118ce 0x12644ff47bd8992 0x32c07386be8fb3) (w 0x1afe051872f1956 0x2b23f3c1370c89 0x1cba056c1a104f6 0xe9a0d0c0a3180e)))))) (q (q (q (q (q (w 0x19c45738a490792 0x1cf4399854906d2 0x27fa338c50d0d7e 0x10dc44c83611086) (w 0x16dc3a38b4f08ca 0xdc40d086710026 0x6863a286bf06ee 0x4338c46518c5)) (q (w 0xa2c1ab82ac8fe7 0x68439680e70a1a 0x39c1bb86708343 0x10d45e58ab686af) (w 0x17c42fb85f90b7e 0x1cb4073837111ea 0x161c01088ec8b7f 0x14441c088f919aa))) (q (q (w 0x266421a834b0a2a 0xda40fc81f70a56 0xd5c2df84f712d2 0x28c39787330daa) (w 0x1d1435f873d06ee 0x39c0d087410a96 0x1fcc3a343578e5a 0x1cbc39680e706ae)) (q (w 0x1afc39e83770146 0x2d1c28787c686af 0x73c2a5860111fe 0x3445f98c7a8b7f) (w 0x10dc1a588f506d2 0x46c399846511b6 0x94065837706e2 0x16fc3a381cf1042)))) (q (q (q (w 0xd5c13f854b053e 0x1cf43a281a10e82 0x1b54051872f0d7e 0x222c06884828b7f) (w 0xbc5a38605004a 0x208414f81cf0b7e 0x6843a0835704fe 0x1cbc39986d50e8a)) (q (w 0xd2c40e402f8146 0x22f42bf8a091272 0x27dc1f885308343 0x6843a383f708ca) (w 0x1d042a588210196 0x1cf4051872f112e 0xbc1bb86bf06e2 0x1cb416f802e8343))) (q (q (w 0x6fc536402f8342 0xfc03d80c70d8a 0x11ac267848710ba 0xd8c051802f06ee) (w 0x190203dc615082a 0x28c397896b05da 0x1c3c2818c3b04fa 0x13142438149005e)) (q (w 0x115c39e8615082a 0xd8c44c807b1132 0x12a407b8af480f7 0x1b1455d80c10e7a) (w 0xddc0268503007e 0x28c397802f0e1e 0xa8439640c7882a 0x9f406186c5051a))))) (q (q (q (q (w 0x32c21580c70bfa 0x10541b1861500f6 0x188440b863280f7 0x5244da84a90c46) (w 0x180452e85fd0a06 0x2494236850d0e66 0xd8c20a807b0e8e 0x30e6c48cca80f7)) (q (w 0x28c397807b0e8a 0x1cb203dc02f0e1e 0x1cbc16b80c79b12 0x1ec61241a18146) (w 0x684498873080f7 0xbc38780a30e5e 0x6fe13f89628343 0xd5e28182970bf9))) (q (q (w 0x1cb459a8d7f0e89 0xfdc145895887ef 0x10d430b821f06ae 0x1b14625870087ef) (w 0xbc38780e101d2 0x1cba298c0a30e5e 0x14c439680a3037e 0x1c3c21a83f70e7a)) (q (w 0x31c39741bf805e 0x167429040c78146 0x10544ff80c7144a 0x1d1c0df85f7082e) (w 0x1ec017870f0342 0xbc061870e80f7 0x1cba061c0a30e5e 0x1cba063c0a31262)))) (q (q (q (w 0xbc38780a31b12 0x59425f41a18e5a 0x1ac407b896b0882 0xd3410f86570e7a) (w 0x179430285110696 0x23fc31085e70bc6 0x1d042a587331792 0x1cbc017870f00f6)) (q (w 0x6fe06187450146 0x14e029805501dd 0x234408f8125047a 0x19921fbc4f302f6) (w 0xbbc0c48ae7148a 0x3cc1fb8731104e 0xf141e781af0196 0x115c10f89b10862))) (q (q (w 0xddc39986d50826 0x28c397802f0e1e 0x6fc2c385810342 0x30c3a2807b0e82) (w 0x6fe16b873081e7 0x29d41fbc1b70e8d 0x1cbc017870f037e 0x1cf406181a10146)) (q (w 0x161c32840f381e6 0xc120d0c99b0c3e 0x5ec31c44bf80ce 0x39c0fe45318656) (w 0x13dc55e89628b7f 0x105439b8a870a8a 0x28cc50486290186 0x332c13f86110afe))))))) (q (q (q (w 0x29ba338c0a30e5e 0x2e8c3b546b18c22 0x22c12082f10d7f 0x16cc358873712ae) (w 0x22f44e48bcf0912 0x1ccc36a8ccb0ce2 0x16ce30880a30e5e 0xbcc30888191391)) (q (w 0x28c39785b30e8e 0x20842338d168ce3 0x332c39b88270e1e 0x19c4504849d0186) (w 0x1cbc2d9874705e6 0x8c09240c38146 0x1992011c351004e 0xbc415c45b38b5e))) (q (q (w 0x15a62b585688ce3 0x1cdc2b5c463100d 0x1ac61dc849900f6 0x148c0e4896d065d) (w 0x28c397855906b6 0x1cc1d3432f8a1a 0x188c31386030322 0xcbc39b807b0912)) (w 0x143406187450e66 0x1ee358846d0772 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69825498636343),(3,14794586003383372529668),(4,999917878492004448),(7,128657491853445),(8,129757741711553),(9,15638241382),(11,128657491853459),(12,128657491853475),(13,9408744797883727650852),(14,900820541056540744),(15,100617126215782),(17,11953832472922518978585),(20,3837377670479926820870),(21,70125815077915212482134149),(22,8560190076241860485272),(23,990886486289752108),(24,65289668897452741293645920),(25,17114259558),(26,125357748953229),(28,100615582384214),(30,824257698123489332),(31,13423403111),(35,57181517660167),(36,1144045712696524903),(37,14362927207),(38,15369789542),(39,3984965150914137309189),(41,180759195041038193900940091401),(43,1188963496839159812),(44,1787968635558502404),(45,7416482914479830532229),(46,1044961020584534149),(49,999920078052008032),(50,8375790193898161610854),(52,1071986469257158752),(55,900803498022609028),(57,563003284903239712),(61,8707894647513642704940),(62,125906229338259),(63,118210989703264),(64,1823983139865886726),(65,15772442726),(66,12282175574),(68,12282282128),(69,2435262985793991778310),(71,11678236816),(73,3837283095438648680465),(75,1053967672365301863),(81,12282331180),(83,12819243169),(84,122060220735590),(85,12953510041),(86,7674714813513627435144),(88,824254399589310608),(92,11602063183101902525606388716474940692308470988806),(96,9224371956933029175443),(97,139099764170796),(99,774688959258525721),(107,729663412841750553),(109,8412688190593211605140),(110,99516809420947),(113,8781668110262699606118),(119,163424709612943488351884935172),(121,8634067112978534703148),(124,391858252256043027),(126,10256632915856673923090),(127,84023517550922875531362322),(128,25993897577256564964868112),(129,139650124464253),(131,968384431072108646),(138,819742003801809042),(139,963857191877664914),(140,65289890285392777876488328),(142,66498890009090488085520480),(144,163424709612943488351683543044),(149,311992929976338370547667189790),(150,1044961019913592985),(151,972861642219069536),(153,100616455266451),(154,110514207400032),(155,17114718310),(157,950363987261989008),(160,19949268479188367631859716),(161,30527812154203187353616390),(162,100615582801985),(164,120407396147332),(165,1071984269831225446),(166,129757741424742),(168,2150175605558333572413412574863366),(173,69822679621663),(181,110512529768601),(183,75566055071195379098968215),(184,9297969730908307488813),(190,130306959990909),(192,936854835633987724),(195,1328620170230988866),(199,53332622778385),(202,436889297707253777),(206,88521357598816),(207,106113677910112),(208,123315045836205289259089986),(209,9224444023324234039398),(210,106113677860960),(211,106113677795424),(213,725166411626971233),(214,864779649745551457),(217,631401407683174036486282846243),(219,9408974484765070073881),(220,35737819275309),(222,16118228248874171040719107805424009222),(223,99517345562668),(224,574464024742419781414476505113),(225,75566645439072129009475747),(226,38085258972452033805811718),(240,310373079395758651212896523106840013373536),(243,98966986490005),(253,1324087980348203042),(254,110511657263252),(257,11208515686),(259,11745419366),(260,12282290278),(261,855784546259722390),(262,100616522457190),(263,819750800901554279),(265,900820541056557159),(267,76775239014599007151120480),(271,120960709066848),(274,1031449122727731332),(280,118210990202982),(284,18112881600839644942529369742768226310),(293,1071984269830963302),(294,1148555359906414687),(295,110512731095193),(296,968382783817932896),(297,131403183644834),(305,824254950687408264),(306,1071986467646316702),(307,869299193499730016),(310,100616925110425),(313,130855642439825),(314,120960708944025),(322,14499438109751106387972),(333,9335106469515462950956),(337,1044961022464073892),(338,129757741736114),(340,1139499775965560897),(341,1648386740300103745),(344,77078245349868794726113470),(345,3800421132487614685207),(349,170158797841034074156605337931620347330564),(351,70125372288516094969315431),(352,2028404384470501588559092529545220),(353,118760679055513),(359,1148557008972783718),(373,88859885128367218314625058),(381,139098489774176),(382,38386973738387539285450758),(383,38083524784854321131028486),(384,125906363555942),(386,12953575568),(387,292751569643012113),(406,1071984267951915110),(412,89070240825411),(417,108312768168068),(418,109412279795844),(419,116009349562500),(420,124805442584708),(424,1459208065542299652),(425,995403830282887304),(427,137454323122339),(428,125907571761305),(431,117661100335271),(434,68916889231294379242709088),(437,179226167279687),(438,139100301033524),(439,118210990497894),(440,14362935495),(441,100067035111527),(442,15638012006),(452,124259512238235),(454,76473782489601626466746464),(456,118759538204825),(458,127555631104153),(461,124259781009586),(464,16980599013),(465,122610245107908),(467,32947139744651717296799788),(468,139102919524548),(469,53329870921750),(472,17614238565688953697295518918458474502),(473,53332622581777),(474,120407396073604),(475,129203489095812),(477,129757741654118),(479,15369429155),(480,53332622811168),(482,8412706208291262922952),(484,490949539156009030),(490,8560284664479895593096),(491,1044949476518174896),(492,130307497607292),(494,16979066932),(496,69825498456119),(497,9335106463470297022591),(498,64987068525668260530012212),(499,130857253134438),(500,1031434278112747622),(501,100617461989524),(502,8032143720095996018362022384369670),(503,77077802506396241289207878),(504,1139536064748912840),(507,76169042025252877785989145),(509,1513254010118275088),(510,1513262256791060496),(511,14027432032),(512,8449599688189458718764),(513,14027399264),(515,14026940512),(516,941364485729419361),(520,129208187396277),(525,17115859211763305212382388664364318724),(526,990910679035936864),(543,53332622934033),(547,38083487850833777065590790),(549,140203504885856),(555,14564384864),(558,119311441666144),(559,119311441272928),(561,14564270176),(562,14563876960),(564,119310501748832),(565,977398780306587745),(571,995415928669397190),(575,4645050653623121351632791376281604),(577,170159296342070068353503555246717845684228),(578,1783450743219552262),(581,2535541388934040735788810249805830),(588,14832853088),(589,139103053766752),(591,14832738400),(592,16980353120),(593,1783483732595408962),(595,1135028616763637857),(597,1908838),(602,572024229395660831),(606,1787965339506868230),(607,106115691126921),(608,12913288357382577635358),(609,122610245099616),(610,140202699612256),(611,122610244640864),(612,140202699579488),(613,122609976205408),(614,140202699120736),(616,1004422578033639521),(617,1144036915529629793),(618,1144036915731415198),(619,4021858639060616716361),(620,129206710583398),(624,122610379268192),(625,122610378874976),(626,122610110439520),(627,122609573568608),(628,999920078052524128),(629,8191345279406278180960),(630,999920078052130912),(631,999920077515260000),(632,15369535661),(633,990910679237263456),(637,110513200996505),(638,17115575196125504194137196443079852036),(639,15235047526),(642,17282053276050488806794379043757146116),(643,16040943718),(645,16040452198),(651,8117540229332121067556),(652,125907571605667),(658,999920078052466784),(659,38388006922701498422321205),(660,572010484828921908),(664,990902425383084094),(665,1751925545827958790),(666,71335183583371458252169318),(667,968389382095683686),(668,1148557008972554342),(669,125907571605606),(670,125907571744870),(671,1765436344710070278),(672,129755862401120),(675,14161469621),(678,7449616431),(679,1071967224515027046),(680,1031434278112796774),(681,1062975419899781222),(682,1841997538375368710),(683,4686036000755170156606),(689,119307280310397),(690,490951190168395849),(692,61030076661810),(693,125908779868256),(698,3984965149814424313933),(700,131403183644839),(701,125359560679527),(715,139103993372873),(729,21103746035594396545697023082532831238),(730,1648386740300103726),(731,140203102093414),(734,1053969871523299533),(735,110513066606745),(737,1044935729870864486),(739,139103590449254),(743,9408839397669386854496),(745,1139548160316375249),(771,106114617475174),(796,120959769247840),(803,247607956756579826726766428164),(804,32039854998554296940249104),(805,14499438098204019703812),(806,14647012050793696116740),(807,14647012061240264540164),(808,1837526928123854914),(809,262472306053458114634186244126),(810,123615100264523036400721926),(811,1769972933713297474),(812,163427731927492529322532585476),(814,3252489),(815,3318025),(816,77077212327697068034949310),(817,139100435169332),(818,262470491963644309505084358662),(819,14610393299268996825094),(820,3187055),(821,579426064126848921316006887557),(822,32039744327097051387052036),(823,12148039828),(824,292764215704543254),(825,1144042963044647008),(826,14647102120587623063570),(828,3350807),(829,69823350890528),(832,3252519),(834,1126025815018365091),(835,2535541380773754550894716847783942),(837,129757741351014),(838,3350833),(839,869299193969508448),(840,314474552489315170598563192838),(841,130855843790950),(843,3252549),(845,3252551),(846,118210252169363),(847,129208186880102),(848,1338770269389075937576639440928772),(849,12752183459),(850,14610384323408709820482),(853,2760999),(855,4612140918277193105414),(856,1031444722734596140),(857,8389492813),(858,125908041466029),(859,463922444504809545),(861,37782769240624343101571078),(863,1967621534586735046491702955327494),(867,83023127379993),(869,1144003375592931454),(870,1026909785281298532),(871,4612140918277327462406),(873,129207046316134),(875,30239120072723),(877,1148547662721130598),(879,8781695138458540515430),(881,1148555357423411302),(883,963859390498111574),(884,1031415585207107686),(885,11611168870),(887,810737003167514676),(888,54710461045044336214712418),(889,15772000358),(890,1130534360635875430),(892,8449509596954115588198),(893,1044961021121470567),(894,972887482822967449),(896,140201826738278),(897,137454322901094),(898,8389238829),(900,1044943977483362406),(902,1807979099049630498822),(908,729666712316706840),(910,15089873537195483340806),(911,118210252169369),(913,77078356178964120791089248),(915,1139540463868788838),(922,864780198695960640),(924,14610114067294798987270),(925,1783494180170465346),(927,1031423828994007142),(929,77077027662036367032524844),(935,819744202422255670),(937,20771155050723043823357217581513940998),(938,77078318979195459884032044),(940,1148532816898154592),(942,631414103913037195112970813465),(947,1134996176338190460),(949,1807988108997664309254),(950,1135006070667485236),(952,122060287877216),(954,104465886789734),(958,100615918256230),(960,2535524052635556007099489067450374),(961,1031445275444060308),(963,14610114065644726198278),(965,15369347174),(969,139103120875674),(970,130307496837164),(971,14462540113055049785350),(972,2576128490155725788161253572739078),(974,29017208385589903601303558),(975,262470491963567748312358699024),(976,83017289097269),(978,120959433859220),(979,130857722814566),(980,55012028462222078203019400),(982,138003206013052),(984,262470491963644302907209203716),(985,15053106174029839482925),(986,12953509911),(988,21763063050494030152540164),(990,77076990962240937144352812),(993,2576138394884965890809283632824326),(994,125908847091913),(995,1393962650317601929158577436838118042936557574),(996,119688268314308807794114605),(997,29318886388635601662541830),(998,314474552489315164001224826886),(999,1044935730877825126),(1000,127557375934609),(1001,4685770268035317440518),(1002,31435871731112846089953302),(1003,1143983582974091317),(1004,8634071634175448580140),(1005,15053106181177134825517),(1007,8117540270017541734536),(1010,32039854976034099578814468),(1011,1148555358832672870),(1012,130855172620390),(1013,1126024165750923445),(1014,76775349866221679483535456),(1020,1031445275444134089),(1022,423386197889835030),(1023,436896996973273119),(1024,391858252256043033),(1025,8560081978854344818790),(1026,95668116070537),(1028,1044961022799724708),(1029,125907370434662),(1031,11878801470),(1032,10671562899),(1033,15905824890),(1034,104465887019110),(1035,33551713334925124348428332),(1036,6510092350),(1037,982961267451935292378220634118),(1039,105013494341682),(1040,3691421716),(1041,129757741351057),(1042,137454121869459),(1043,4362584089),(1044,125906229543060),(1045,53330676531225),(1047,130857454297190),(1048,106115020120166),(1049,855784546460942438),(1050,100617462063206),(1051,563003283963379743),(1052,84672462880915),(1053,55528894382125),(1054,130857454665886),(1055,68725987065888),(1056,15906611325),(1057,129208187142246),(1058,104465887043750),(1059,4362469401),(1060,75318694191126),(1061,106115624067225),(1062,12953460894),(1063,463924643527991334),(1064,127555161325607),(1065,120960775823507),(1066,122060287959238),(1067,122060287959190),(1068,122604070322286),(1069,8560194570494498078865),(1071,9335178528762594173030),(1072,129757741858980),(1073,139103389237426),(1074,864790645331607616),(1075,118761685827734),(1076,69823350890544),(1077,1148555358362910816),(1078,8560320695475669074068),(1079,117660026429592),(1080,435804463624444750185036906569),(1081,14966546578),(1082,130857454665921),(1083,17047134334),(1085,1049449226176331828),(1086,130857723297985),(1087,8412440461270913384512),(1089,8449631221634798133380),(1090,628945781908712744723743039585),(1091,8707908163813305417929),(1092,56631627382820),(1093,8389492833),(1095,972883632652976273),(1096,11878793260),(1097,99516138307731),(1098,563006585048506404),(1099,16980418780),(1100,120960977666196),(1101,70126110063690805182267524),(1104,855784546460967056),(1105,104465886896278),(1106,106115154436246),(1107,34088551882790),(1108,70125667436400930001584260),(1109,17614096549201299612075528564729053190),(1110,12282257558),(1111,1044961022799585444),(1113,69827377799213),(1114,1148545463496261734),(1115,125909249630372),(1118,140204713017564),(1120,1071984268153323665),(1121,127555496943752),(1122,8707894651363879460884),(1123,563005483657895981),(1124,104465887002726),(1126,15369347208),(1127,127555093987430),(1128,106114550341728),(1129,140203571650662),(1130,118210453495961),(1131,127555161317512),(1132,1148536666665304160),(1133,124809335472276),(1134,12282355862),(1136,572024229395619902),(1137,9224227790059651907651),(1138,1139541010738348096),(1140,14647012061241271173124),(1143,8389361715),(1144,118760746303633),(1147,14161297540),(1148,468414498119122961),(1149,2535556246633138598861260141641734),(1150,10846928735012479344649),(1151,8523849836),(1152,968371786755547283),(1153,3837377684774920232965),(1154,59380540940324),(1155,65289927250954464466985112),(1156,129755862401169),(1157,572010483352526873),(1159,1044945627757355141),(1160,1031443076017758341),(1161,1062978720045277380),(1162,129208187396292),(1163,1450142),(1165,124258102992998),(1166,110514207752337),(1167,1148555358630625376),(1168,106115691372688),(1169,118209782161511),(1170,14698307716),(1171,127558718603397),(1172,1031443074071691412),(1173,120960977109061),(1174,1031445275444134093),(1175,108314177724548),(1176,69823350890521),(1177,8781713156156524609741),(1178,106115624018065),(1179,968380035039117456),(1180,139102919360660),(1181,563009334029361188),(1182,125905893884040),(1185,83015275585556),(1186,4686036000755170156599),(1187,752158319288533062),(1188,1044931882184286341),(1189,495452590436966473),(1191,138004079018132),(1193,486445941273698372),(1195,6510092336),(1196,1125999424591642773),(1197,7969961809430661243028),(1198,3557179417),(1199,1144019866924359705),(1200,130857723101342),(1201,990907379896197170),(1202,60480052568134),(1203,391843406298685460),(1204,463926292795432998),(1205,391847256133091353),(1206,3691421732),(1208,563009333223661604),(1209,29139205824520),(1210,972885283799597209),(1212,120960709107860),(1213,30240126844950),(1214,1067482319874031792),(1215,8389607521),(1216,109961968525449),(1218,139104999932109),(1219,106114550341785),(1221,109407715909714),(1222,950360137829900358),(1223,1044945626281066649),(1224,14351864145614343290884),(1225,69827377741886),(1226,53332421566534),(1228,14161453204),(1230,70125851980432551737630896),(1231,534855084482293100259620347957),(1232,68725651185684),(1233,110513200857246),(1234,8523849820),(1235,8187830322),(1236,68725651185700),(1237,15905841277),(1238,11678236689),(1239,563006585048571949),(1240,990910679371653282),(1242,999920078253867162),(1243,100616052613267),(1244,131406605836410),(1245,122605680648274),(1246,8032096675049588280127517135863814),(1247,1076416942367760457),(1248,129757741613220),(1249,14832099453),(1250,9297888680411887976572),(1251,110511858630792),(1252,139105000063072),(1253,3210102802482041643047),(1254,119988322805685196995837958),(1255,8560320674031970852967),(1256,2576128491667288936085706539925510),(1257,38085258972476226149040174),(1259,1044961020786090148),(1260,1031443075414007986),(1264,1044930232447172766),(1266,486445941139087396),(1267,35737819144217),(1268,1076417492459208742),(1269,14647012061240868675590),(1271,140204511051920),(1273,1031448572971917458),(1274,1044961021121560729),(1276,108312969625746),(1277,4685770268035451887622),(1279,1053962173263740972),(1280,9297974263098257735804),(1281,1053962173263904832),(1282,1053962173263806516),(1283,1139541013557887076),(1285,463926291855884326),(1286,95668317397088),(1287,6715425560588701933620),(1288,8560320698774204096645),(1289,120960776290437),(1290,1053962173263822902),(1291,963857191877664917),(1292,15772082278),(1293,1677885447),(1294,20771155055678128895442060686624292870),(1295,128657491828933),(1296,100617461760102),(1297,69827175915551),(1300,972888033585070176),(1301,2147688455),(1302,34636696854548),(1303,68725986828313),(1304,1139548708125704244),(1306,1139541009933041716),(1307,1139541012483932224),(1308,139105000005852),(1309,122604070322238),(1310,1135035763589218428),(1311,963858841145106578),(1312,76473007690321732706795683),(1313,67103316034428389850030100),(1315,130306759041148),(1316,563008784206323785),(1317,17614096549201299169272596107070947334),(1318,549484237871685667),(1319,128105185050676),(1320,20771013039190474367419137875236765702),(1321,76775423558614682814103648),(1322,37782953708065080197087238),(1325,486447590608248900),(1327,131400163344478),(1328,17046683700),(1329,1126024166086451347),(1330,12953509990),(1331,572024229194113079),(1332,124809066872980),(1333,572010484828872721),(1336,129203757678755),(1337,869299193499557984),(1339,20771013039190474367419136225029799942),(1340,7969939305727585042580),(1341,8412706208290927378632),(1342,534855084482157975776111304724),(1343,140202162569312),(1344,3578965623612744343558),(1345,69825498456095),(1346,53330676473887),(1348,945866435820986516),(1349,120960776036500),(1350,311979932474030298972809199622),(1353,963870937719267480),(1354,137454121836722),(1357,139098421887000),(1359,115462211051653),(1360,3837386685926860963862),(1361,118210990366873),(1362,68726255484973),(1363,4058752127208035762198),(1364,4058752127208505663558),(1365,35738289020945),(1366,563007134804508717),(1369,120960776331460),(1372,819742003801809045),(1373,65289927305006456155340949),(1374,887268507200036962),(1376,118761685827679),(1377,434195),(1378,571991241227903023),(1379,68725987065881),(1381,8560190061397178253461),(1383,105564190449728),(1387,119989614136321549061472262),(1388,7969939264491938553906),(1389,139103590490214),(1392,1058473471150235812),(1395,1024091),(1396,8389402715),(1397,391843406298685448),(1398,391851654649405465),(1399,3800421132487614578713),(1403,1139539363954925765),(1405,8389484589),(1407,130855843995824),(1409,139103590187110),(1410,1062975420302393508),(1412,977389433182896292),(1413,140204511314022),(1414,91882088771732427979923472),(1415,119989614136321549866778630),(1417,468429891147571236),(1419,972877037260972178),(1420,1044945626281050265),(1422,468430992672432175),(1424,119687235224564391571881990),(1425,869295345074593936),(1426,972864940955304072),(1427,7969817686545936883848),(1428,22972247214591635689095172),(1430,8389492787),(1431,68726255165485),(1433,68725651185689),(1434,68725986730009),(1435,125909316288644),(1437,905324140684271752),(1438,1648386740300103743),(1439,69825498669088),(1440,55529028624429),(1441,486445941139087405),(1442,563007134804385837),(1443,8389484645),(1445,38387453524891685003911241),(1447,8523849825),(1448,109413689352324),(1451,100617461858437),(1452,328791912003870725),(1453,117658147291287),(1460,114905475432540),(1464,864791745782644800),(1466,1044961019443748997),(1467,125907571703941),(1468,572024229798092847),(1469,982944340424173133789904551940),(1470,120959433629843),(1471,1139539363417489432),(1473,127555161342085),(1476,68725986951200),(1477,68725986951193),(1478,824256599485087880),(1479,8412688190593211465860),(1480,65289742558293058904694882),(1483,17114710199),(1485,100617260679327),(1488,138546988474418),(1489,436899746289295377),(1490,999917328065290387),(1491,68916889231294380517785732),(1493,999917878962077875),(1494,1022438076188999831),(1495,1499311),(1496,8560190061397178253444),(1498,12752183462),(1501,3984960646213118894125),(1502,1144042962843959422),(1505,65289890285396626502729873),(1506,436896996301938708),(1507,1031443076018151572),(1508,125355869315179),(1511,16980476123),(1512,8707908163813036818580),(1514,1067482317055213722),(1515,1139539363417817152),(1516,779214005940240520),(1517,129208187396260),(1518,14832083066),(1519,69827176415279),(1520,55528894341140),(1521,122608365330557),(1522,130857454641328),(1525,3557064729),(1526,391847256133115929),(1527,572025878663061566),(1528,743153319124181090),(1530,54429986775078),(1531,864780199165861952),(1533,122060220711065),(1534,1139539913710534820),(1535,1044931881579372553),(1536,486445391383273517),(1540,571992890495377446),(1545,1053962173263970376),(1548,1044961021390069924),(1554,128658230165701),(1556,1053962173935091798),(1558,1144053409278304382),(1562,140200014823574),(1563,119988322805685195720671236),(1569,1031424381300129846),(1570,1416248422593385538386665881712020217504333830),(1573,9408303396187145691161),(1574,9224403481030305554610),(1578,1071986469257224337),(1581,1053967671761666148),(1583,1053962173263577112),(1584,12818325536),(1589,118759403757714),(1594,941309501624598596),(1595,589330793883374830065117896774),(1597,79792941346134117385961476),(1600,11073413173),(1601,314473646127153998485709750338),(1602,114905475416096),(1605,436899744678412305),(1606,9335119983066211582004),(1607,563007134804320292),(1608,6308945927),(1609,117656267792451),(1611,3837386685926861209608),(1620,29140078239749),(1621,120960708714644),(1626,486444289992597549),(1629,572010484829143062),(1631,1031443075883933894),(1633,12147720236),(1635,423386199232077855),(1639,6752080344761529720905),(1640,6752080344761731047497),(1641,1062977069368344687),(1644,4058752127208773902383),(1645,1139541562978074800),(1646,864791194013007925),(1647,8781713125361339564064),(1649,99516003221528),(1650,999917878961954963),(1652,1062977070777671843),(1656,38387232159450402956763158),(1657,60480119693379),(1658,3837283095438648811537),(1659,1135006622973837436),(1660,130299040931876),(1663,1044935730676400291),(1665,118779397026608461018873860),(1666,59380608049219),(1667,83566373732376),(1669,968374536876777616),(1670,3556933651),(1671,1044961019913699491),(1673,815240603197677592),(1674,8412688190590057349257),(1676,138004079018200),(1678,1031445275443667077),(1681,51133398310982),(1683,124259512500402),(1686,91813382119446),(1690,128658229993563),(1691,131407411511467),(1692,972892981656199315),(1693,109413420777604),(1694,3837283095438648614929),(1699,110513066713241),(1706,68726255485005),(1707,68725651382317),(1710,47834259251231),(1711,1135037413527871660),(1713,1126028564334477490),(1714,1139548160719134940),(1716,3984965149814423920645),(1717,1135007169977425940),(1721,139104127500388),(1724,4612149944719243649069),(1725,30240126902307),(1726,125906363785364),(1730,70125851980432551536304304),(1731,122605680648262),(1732,3691421721),(1734,15369576621),(1735,71335183677958597983371412),(1737,12818325529),(1739,1044961021591658672),(1740,8080646800015084748953),(1741,549493036850831410),(1742,3556974611)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2470950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec197c57f1115 0x1ee06187450d62 0x43a384010ea9 0x1cbc06187c50e7a) (w 0x180c1d344018146 0xef4573897f0c4e 0x12242ac891513fe 0x1434399835b0802)) (q (w 0x1006061874500f6 0x129a26bc54909ad 0x159c30283a7077a 0x143439986270c46) (w 0x1224061874500f6 0x20ac17983f68acf 0x1cdc2b3802f0e1e 0x30c051872f0802))) (q (q (w 0x127c2c889fe87ef 0x27fc489807b07ee 0xd6c1fb807b093e 0x214c2fb89f28803) (w 0xfdc23284010ff2 0xdc426b85b68acf 0x189c1d3844b0e7a 0x27fc30186050e8e)) (q (w 0x122424f8623134a 0x1ccc2b38737005e 0x1ec28680c30e8a 0x32c4b3407b87ee) (w 0x6243e284370e7a 0x1c3c051872f0802 0x1ec1ad83f708c6 0x104c22b84308803)))) (q (q (q (w 0x21ac3ae8b0a89af 0xbb417987470c2e 0x1c3c2008737104e 0x28c39783f700f6) (w 0x312c37e870e80f7 0x28c3978b0b0e86 0x122401743f786ee 0x1d1406389a50e1e)) (q (w 0x119437e40c78186 0xfdc17688270e1e 0x31c3a3828b06ee 0x1b5439986bb0e5a) (w 0x1d1403d87410a96 0xbbc50e40c78186 0x255c40c807307ef 0x1b5406384950322))) (q (q (w 0x1d14051872f0e66 0x161c1fb40c78186 0x64444588190662 0x12c09a870e87ef) (w 0xbcc3a38b0b036e 0x28c39780c305da 0x16fc453872c8803 0x5fc387876b047e)) (q (w 0xcac413817b0132 0x1ccc1fb84010652 0x28c397807b0e82 0x1cdc06187450daa) (w 0x14c211fc73d018e 0x30c3a284950912 0x6a44298b1687ef 0x199439680910516))))) (q (q (q (q (w 0x15140b68bc90d76 0x1d1c585863909d2 0xbb417982f105de 0x123c231840307ee) (w 0x8fc2448495092e 0x30c3a287330646 0x28c397807b0e82 0x1cf406387370daa)) (q (w 0x287c231842e818f 0x424f80f30e6e 0x185c30d874713fe 0x1cbc06385f30c32) (w 0x13a2063c73d0146 0x132422587710fb2 0x1922079c4590806 0x189c19883c3013a))) (q (q (w 0x3cc24a819109be 0x2b9c063873306ee 0x30c3a2807b1792 0x125435f895681e7) (w 0xbb417882ef10d6 0x132401f8854847f 0x8fc40c84570f7a 0x1b5430b80f30e6e)) (q (w 0x1cbc0618745018e 0x5fc33240c78146 0xcac5bc84970132 0x180443489a50aae) (w 0x2f24063874705e6 0x1cbc39986d515ce 0x1ec06187450146 0x30e209899e80f7)))) (q (q (q (w 0x206c2878d9b0945 0x16042c3829f134a 0x1b54063c60111fe 0x28c397827f0e66) (w 0x8fe582896281e7 0xbc1fbc0d50e1d 0x8fc1ad87370803 0xa7c4d281c90912)) (q (w 0x1d0447f88210afe 0x28c397827f01e6 0x1ec16d873081e7 0xa6a079c0f30e8a) (w 0x152c2a487410a72 0x8fe3a3807b0e62 0x127425282cf13fd 0x1ec41fa88708537))) (q (q (w 0x6c44ca88910c8e 0x1ccc36a84fd06d2 0x18fa167c1c900f6 0x1cf422d8867103e) (w 0xa6c01f85b9059e 0x128425289ff0ac2 0x344387802f093a 0xa7c41080d501b2)) (q (w 0x1cbc13f860b047e 0x1cdc07987470146 0x116c2678660847f 0xef439e84a70826) (w 0x3443878239059e 0x180c302830901aa 0x1ccc36a86230c4e 0x2084012823f0e8a)))))) (q (q (q (q (q (w 0x9fc39b8549053e 0x3cc3a380a30e5e 0x8e6244807b0e62 0x1adc0ec85e90575) (w 0x18f44c884a90cfa 0x152439986d50366 0x112c2dc873d0c26 0x12644ff80d10ac2)) (q (w 0x8fc3a28239093e 0x1cdc14f8821004a 0x1d1c051872f04fe 0x1cdc410840101e6) (w 0x2c2a0d9c0a30e5e 0x1ec39885ff0612 0x8fc3a281b317ba 0x1c3a079c0f30e8e))) (q (q (w 0x1cdc079802f12ba 0xbe051872f04fe 0x22442af8b1907ed 0x724150802f00f6) (w 0x28c397827f053e 0x12040b984d0805f 0xd7407484328147 0x1cb403d81be81e7)) (q (w 0x81c4c7402f805e 0x10dc209846a80f7 0x14a43ab4173886a 0x77c28c41b38e92) (w 0x8342a780e2837f 0x140443040e389fe 0x7661d0862b17ae 0x1d2a103cc550811)))) (q (q (q (w 0x7640e4896d03da 0x74414f41d98b36 0x1f243108c370bce 0x31ec32f86828473) (w 0x9140fd423f85d6 0xa6e11a8330848b 0x13dc2a585110a2a 0x9261248cd88577)) (q (w 0x1ada15dc1910575 0x103c040844302c6 0x11c17581410d06 0x2061b4852b048e) (w 0x192c142840f0ad1 0x2043ff81510a7e 0x14ac1238995008e 0xde417542cf86d2))) (q (q (w 0xef60b282f109ba 0xfe41fbc46f09b9 0x199c2da44019746 0x6d4505444b8d86) (w 0x11cc23883790bde 0x12bc1de84db09ba 0xbaa1dec54b09ee 0xde42f78a0b036a)) (q (w 0xbcc26d84dd08e2 0xef40e286310c5e 0x13dc023844b0d02 0xe962a58401074a) (w 0x7ea1dec2bb0656 0x137a0dac1b5050a 0xde429543f787ee 0x137431884c08803))))) (q (q (q (q (w 0x25a42968379077a 0x1ae40c882bb1416 0x255c12f825d0aaa 0xef627b854b008e) (w 0x15a405b80bd029d 0x130426e83790a56 0x7ec32682cf05e6 0x160c48281cd0466)) (q (w 0x155435c834d0cca 0x14fc0c883bd036a 0x97412f84850d02 0xaec19d834f12ae) (w 0x2f627b854b008e 0x13dc1fb83a50801 0x15a432b41b58a96 0x53c33f80b5016e))) (q (q (w 0x73411981fb0282 0x195c3608b3c816b 0x14ac05a89050b06 0x57c26e83791416) (w 0x2f45418a8502ca 0xd3419d84f7036a 0x6442a582bb069e 0x1dda05ac95704ba)) (q (w 0x2d440c40b78cc6 0x2f62a58902816b 0x5062c1858b0cad 0x6d63b280390e2d) (w 0x29e215dc4570e41 0xb3e14486a31a26 0x199c1bcc1d30c9d 0x1324167872b0e22)))) (q (q (q (w 0x1c8415d841310aa 0xbb415781b50072 0x1cac2648660859f 0x1c8415d82f30826) (w 0x29821d2c2ed0e26 0x2da1decb4105e6 0x1de433388b306f2 0x236205bc3bd036a)) (q (w 0xb0c3ab437988be 0xde43b784651682 0xfc16783a5016e 0xb5469b85dc816f) (w 0x138451e887317aa 0x47c0658431093e 0x219c26180ed0222 0xe343bb829110aa))) (q (q (w 0x104c22b822f0a1a 0x1eb436388668587 0xb0e01f84570586 0xbb405a83771166) (w 0x1d8446382c2859f 0xddc1de82cf10ee 0xb0e176825b016a 0xb0a167c45710a9)) (q (w 0x2d41bb803f14fe 0x6dc42287568587 0xde611787e11af2 0x7d41bc85a11391) (w 0x16b42dc8c290a5a 0x13dc320863f098a 0xbb405a854b0c2e 0xb7c3e9875686f3))))))) (q (q (q (q (q (q (w 0xde43f188b30fc2 0x97c05b82c30f36 0x11c05e83310656 0x2d427b854b06ee) (w 0xa0c140841a816f 0x1d7c0e9896d053e 0x1d22161c4f70f56 0x24ec0e68b9711f6)) (q (w 0x16b40238d790b12 0xda42a584f70a56 0xcac176863e86f3 0x2f41bc82c30c16) (w 0xda427b852b0b5a 0xcac1de80b70a96 0x17741ff8a3086f3 0x15fc16184a10c56))) (q (q (w 0x2040e68905112a 0xde4198825b04be 0x2f44b480b50e9a 0xda427b852b0b5a) (w 0x202161c0b70a96 0xcc4140833b04be 0x74c4b6829f1112 0x2dc05e89690a96)) (q (w 0x18444e4437989ee 0x21dc3188cce871b 0xda41c6877707de 0x22542bf82ed0b5a) (w 0xda429580b5120a 0x2dc4b481f509ee 0x152c19583790586 0x8d4682808086f3)))) (q (q (q (w 0xcc412f8379039a 0x2dc05e89690a96 0xbdc31b40b789ee 0x5042da84b90c12) (w 0x14ac482879d0b06 0xda427b854b008e 0x19a4354833b04ba 0x2d41a683fd0d4e)) (q (w 0x26f420686b6817b 0xcec32d865d0282 0x19921bcc583069a 0x1adc222840d01ea) (w 0x12e40a040f586d2 0x274415581c50d82 0x160c1bc805701ea 0x11c29589050706))) (q (q (w 0x9741b484f70a96 0x2f41a7834d0676 0x3c422140bd9112 0x10432e864d00ae) (w 0x15c4de86b680af 0xd3419d83690cda 0x3ec24240578082 0x1adc222840f0c9a)) (q (w 0xbc424240f186d2 0x103c21d864d0572 0xacc22142ab8bda 0x15c07882ab0ad2) (w 0x2041b4852b0082 0x152c27b833b12d2 0x58c68186a88083 0x1e7407883fd02ca))))) (q (q (q (q (w 0xd3404080410706 0x11c4b483690676 0x8d428884f70a96 0x97405e81d5039a) (w 0x10605a84f70a96 0x1541c1809b0245 0x2061b6875e80af 0xba05ec0d517c1)) (q (w 0xb8401740f185ce 0xace16c802e8557 0x323215cc4a51309 0x9c401742d98b26) (w 0x2a5414c86ee84e3 0xb9e20986170e02 0xde61f482090df1 0x14fa1c1c9d7005d))) (q (q (w 0x13a21d2cbdf087e 0x2acc2648855070e 0xfa6311875e877b 0xfbe4a585e90d6d) (w 0x1d4c200c4911aad 0x2ba420dc1b9081b 0x1d6c2a587508877 0x112e5068008887f)) (q (w 0x56414386750e71 0x22d40fa82bd056e 0x1b64194832b149e 0xb9a143c04d0a1a) (w 0x1f9c15884491222 0xbb402686170b6e 0x25143b08757050e 0xa1e08d874d0e96)))) (q (q (q (w 0xd2c1a68151043d 0x178c30284890a22 0x16242a586210c4e 0x2bec3ab874d0db2) (w 0x6dc388421f8e96 0x1d344a28761050e 0x1d2c157822f0c3a 0x6de3a8821f0eb6)) (q (w 0x288c2c6846f0f01 0x264c43489a50656 0x87e179860111fe 0x1d843ab803f14fd) (w 0x1d2c3a681b7043e 0x2ba420641b78db2 0x6e43a686d9036e 0x29c2f041b78e96))) (q (q (w 0x117426486410012 0x181443d87530806 0x15fc2c4858d0bfe 0x269431383e90ec2) (w 0x6e430e874d0db2 0x16243e2875a850f 0x23fc1de87608563 0xa1c244845d0562)) (q (w 0x6e40db82870916 0x1d2c3a686d90eae 0xcc41788780836f 0x63433242878656) (w 0x1b643a6828702fe 0xac63a581b915f6 0x16243ad887b110d 0x122423986210afe)))))) (q (q (q (q (q (w 0xb9c24b82b085cf 0x1b643a6843b08c6 0x12c09a42b18e96 0xa1c3cb86db0e22) (w 0x1634302875b0cae 0xfa43b0857f0b12 0x6e415889a50c4e 0x6dc21d84390c3a)) (q (w 0x1d2c57d86d90e9a 0x17944e5884e8563 0x24a173c3690bc6 0x199414380938136) (w 0x188c3108d230b1a 0x2c2c2a4836905ce 0xbcc17887610c2e 0x1d4457d81b905da))) (q (q (w 0x1d343a581b70562 0x1acc328409b8db2 0x2bec2aa8ae70f66 0x1ff2143c32904be) (w 0xcac143815d02b2 0x1d2c0db81b90136 0x331a04dc74d0db2 0xda43c241598966)) (q (w 0x6de46b820e82bb 0x10243e88087014a 0xef62ef8be50563 0xd220f4c1e9005d) (w 0x5c1a243e989fe 0x225a206c019001e 0x252a224c5c715ee 0x13aa22ec1f913a6)))) (q (q (q (w 0xf1426b83ff024e 0x122e25288bc88e7 0x112a257c03d0e91 0x1264502444b8806) (w 0x118c2508ba68967 0x13062cf802e8973 0x13ae12d8c850bc1 0x156c44b83310912)) (q (w 0x50a27ec1910b36 0xb84388802f04be 0x2a0c19582f505be 0x64436887170662) (w 0x143e2448cde85c3 0x1c6a170c2e10e55 0x279428b854b08c6 0x168c0178a9b03a6))) (q (q (w 0x145625089c90afe 0x128428a8a390e49 0x156c5d845158c22 0x3a468985190402) (w 0x1fe228bc1ed1afa 0x34d43d8451988c6 0xa9c0e481d117b6 0x2b6406582830502)) (q (w 0x1eca294c42f0862 0xbdc05d80fd0cf2 0x264c35b84451a46 0xdc440580b906d2) (w 0x1c6c29484570576 0x156c28b87110a32 0x12243688717054a 0x1c9457d86010c46))))) (q (q (q (q (w 0x23fc2c6857f1166 0xa4415785150e52 0xcac0bf82868173 0x87c38940bb8372) (w 0x1ca436887170172 0x292438d40b98a2a 0x2b0207ecd8d029a 0x18cc01f87210576)) (q (w 0x205c6c6814d01fa 0x180438b8725074e 0x23fc1e5857f005e 0x3f452a8d0681fb) (w 0x1804311848f11fe 0x1b4428a87290172 0xbd42ab40b98e2e 0xcc207ec60116f2))) (q (q (w 0x180434887db0e3a 0x25fc05c421f81fa 0x16841f142bb8c02 0x13f439245178b26) (w 0x1ca405c862d05c2 0xdd436f40b98576 0x9ce139802e8577 0xb86009859d1265)) (q (w 0xb1227ec36912c9 0x2e5c2d6852d03ea 0xcc2a484f70522 0x74c01445198632) (w 0x14e62a280b50a53 0x143e198825b0a1d 0x1c522b3c60b1391 0x130c276459f85b6)))) (q (q (q (w 0x6c0e4885a8b6f 0x5dc48b89ef0abe 0x1c6c29681f5186a 0xcc28c854509ee) (w 0xc6431f85ad0c82 0x225a00dc0b90e56 0x16e400d872516fe 0x1cac18c860b0c7e)) (q (w 0xba00dc59f0172 0x2e438a403385d2 0x14660fa832c85d3 0x28f22cfc5550d59) (w 0x131429245e9893e 0x166c4e445ef8936 0x18be506841c8c13 0x8962fb8a9f0449))) (q (q (w 0x4fa171c2e3005d 0x272209ec13d017e 0x191e3c6860b146e 0xd0619e83410a5d) (w 0x22a2327c3430865 0x1b41ba8231121e 0x1bea32ec10706de 0x66c4ad465f8aba)) (q (w 0x8a40e3419b811a 0x8e20ffc50903fe 0x72c06786550f66 0x9fc14f8ae90542) (w 0x8a60f68928819f 0x292a16ec2dd005d 0x16342c282a715ce 0xa8447f82830502)))))))) (q (q (q (q (q (q (q (w 0xa0453b458581aa 0x163461b873a8cab 0x2bb41b381c08cc3 0x7960f2802e8cc7) (w 0xba137c26f005d 0x168c01741db83b6 0x16962d2802e8b47 0x7ca2cac595005d)) (q (w 0x16a401741f3845e 0x8ee11d802e8b53 0x16aa116c22f0459 0x166401745ab845e) (w 0x89e113802e8b33 0x226a03bc22f00ed 0x230c0174669845e 0x19e6466802e8ceb))) (q (q (w 0xba129c22f04a5 0x291c017426d84da 0xae015802e8cfb 0xba341c78b005d) (w 0x2f6401746919832 0x1aa66a3802e8d4f 0xba2bcc22f0af1 0x13c401746ad9b1a)) (q (w 0x1ac6570802e89e3 0xba359c9e1005d 0x8bc6af46b58d6a 0x1aee3d3802e8d73) (w 0xba35fc6f3005d 0x200c01746c58dd6 0x5360a6802e8d8f 0xba36ac8d3005d)))) (q (q (q (w 0x99401746db906a 0x78611781e084cb 0xba0b5c16b005d 0x8bc018426384c6) (w 0xbe4a4802e8063 0x344a117c8f7171d 0x35c38c46df81ce 0x1bce00b800f0dd7)) (q (w 0x2f6a03ac0750475 0x6437946f98ab6 0x2cf4122852c8de7 0x2c7404c8b0c8df7) (w 0x19fc37d83290656 0x23a432586890d86 0x13dc2a280470506 0x88233fc1cf03ae))) (q (q (w 0xd0c28f41b7836e 0x1c062d189c88df7 0x122e5e7848b0de5 0x19c2200c40102a1) (w 0xdc44140fb81f6 0x13041c1851b17a2 0x19c6584851e8707 0x154a28cc5ad0a31)) (q (w 0x24545de804b0b3a 0xd6c65f856b0fda 0x154e23184030ab2 0x9bc1cb835f0439) (w 0x4940e481d300a2 0x3544108779054e 0x154c3f884630806 0xdac428852e86bf))))) (q (q (q (q (w 0x74c325826f0d32 0xa40e481cf03ae 0x1fc2a284f71b3a 0x1fc42af835f0872) (w 0x1ebc38583770aa6 0x98404a897286bf 0x74c198832b0482 0x1c2c6ce8b0f0d12)) (q (w 0xacc3c7459d8f5e 0x16765f581d30b3a 0x49451680550ed5 0xcac06a86898482) (w 0x1c2c159878f0662 0x28b234cc35f0f82 0x35ec350470f81aa 0x1c3c3d7870b088e))) (q (q (w 0x97c12e832b16b2 0x1a641af87c10662 0x494028893c86bf 0x99a34cc2a70392) (w 0xb613b855b005a 0x16743f882770d31 0xd7e06a835f0f1e 0x1a922cec3ff1b2d)) (q (w 0x8e457d8c370cc2 0xb6c3e5878e8473 0xd7c3d7870b01aa 0x2bec61b83ec8d33) (w 0x1a6459a87f687db 0x1e3a1afca6106be 0x1a661af818905b6 0x1fdc0818d890ec1)))) (q (q (q (w 0x6241af46a18d32 0x248410b83788d4b 0x1a943c78277005a 0x46c2a986a10ef2) (w 0x1f0446382b2842f 0x177c2b68a528aa7 0x154c20185410abe 0x1fc41af817b04ee)) (q (w 0x1fdc0818761042e 0x62c1af895f0d32 0x58c095410386be 0x58e13785408257) (w 0x22a210bc3ff04c9 0xdd40368231020e 0x8c62098536820f 0x38407480d71a25))) (q (q (w 0x130434540d781ce 0x14de1b8891a86bf 0x110a2a9c9eb0909 0x60c3b5412b8256) (w 0xc1e3c383068d33 0x1a8607381e507d5 0x14440ea81cd1651 0x2a4c06b46a58a26)) (q (w 0x367465482388e1f 0x1cb62af88c08e3b 0x2ac397c1030e55 0x2c2399c7790e63) (w 0x283409f813900ce 0x21dc3eb87608163 0x1cde5d780b08273 0x1cee065877908d2)))))) (q (q (q (q (q (w 0x2c446e80ed0fa9 0x84c180803908ca 0x1cec3e080cb0602 0x1cee43b87610ef2) (w 0x1cec39ec7d70fe1 0x1cee43b87610fee 0x29241758d23030d 0x1fc4180821306d2)) (q (w 0xa0431083cb0272 0xa844d085e70bd6 0xe43fb87af0f82 0x1cec43b87610ef2) (w 0xe41ac87788073 0x21dc3b087f70e7a 0x119439b40398e5e 0x1cac5f080cb0ef2))) (q (q (w 0xbae43b87610206 0x1fc417582ab0071 0xe41d0860885d7 0x2141bc403985d6) (w 0xbae40583710872 0x1d843d7870b1501 0x169c315430190ee 0x2ff449c8c2d177a)) (q (w 0x1b2c0f780e506c6 0xc043958145077e 0x1e3c1d080390ef2 0x2d4155414585b6) (w 0xb6c3c787f10f82 0x23220a2c1450072 0x206412d830185da 0x1e3c01c877912ae)))) (q (q (q (w 0x5163bc8731028a 0x20541bcc5390555 0x1c2c40c82ed0522 0x1de4055878f0072) (w 0x1fc21dfc8770ec2 0x5143bc83bf06b2 0xd6439e41458e5e 0x21dc3b081450fee)) (q (w 0xd663bc81030e56 0x180c03982410761 0x6444ab8819092a 0x2141ac87c112fe) (w 0x1ebc38581030e56 0xe4399878f0ef2 0x1d201cc1450fee 0x1a0c260869106e6))) (q (q (w 0x19c0fa86d70472 0x9dc5ba82230436 0xa840128ae9055e 0x9fc14f81c90ab6) (w 0x1c2c43b87610072 0x1762039c7f10f5e 0x130434886b5110a 0x1be42ad868304de)) (q (w 0x27d4039878f0836 0x2ba414f81c90ab6 0x9fc3d7870b0fe2 0x1f5c43b87610072) (w 0xaaa039c8770ec2 0x21dc3b0827f1076 0x1d603987f70072 0xa7c0e486f91859))))) (q (q (q (q (w 0x1d8444b803904fe 0x1d43f8810390ee 0x1c02039c0730fee 0xe443b87611682) (w 0x1cc08187f10c22 0x40e12b821c80eb 0x27cc06f84171511 0x4e43fb414586b6)) (q (w 0x19cc6c7413980ea 0x119423f86f90afe 0x72401280cb01a2 0x1ebc385829f1042) (w 0x1fdc039803904fe 0x156c43b876100ea 0xe639781390fe2 0x1ce27984d50011))) (q (q (w 0x1d6033813d1785 0x4e627a84f71235 0xdbc0838d990cd5 0x1184036855f0da6) (w 0xd6648f8038820f 0xdbe2098459178d 0xcc457387050f01 0x14421d8c0bb05e2)) (q (w 0x125c0ea85e30fca 0x16245528c8f0c42 0x1d7a1dfcae715f6 0x258204dc7490136) (w 0x164c4e4441b89c2 0xb443c944618c16 0x11842d086f308ff 0x122e23284610916)))) (q (q (q (w 0x1874245847f0c8d 0x22f223fc60b0c82 0x1bca245c6430b96 0x159c2d08a3708ca) (w 0x11fe230847f098a 0x4d226ac4c50e45 0x3c00b86f3068a 0x169e23085ef0032)) (q (w 0x6400780170551 0x11fc23085a707e2 0x280a154c5a10b36 0x182c2d082a909aa) (w 0x182c4e4847f08c2 0x11fe31485668553 0x152c2a286e31825 0x13562d0860b140e))) (q (q (w 0xaa42e787590915 0x13545a1447f88fe 0x11fc2628a0705b2 0x159c2bf85a305ca) (w 0x144a154c4610552 0x272216cc4f90b06 0xe32172c5930c1a 0xe417283e30b42)) (q (w 0x1072172c2db0552 0x18ba08ec3ff023a 0x59c3c9446188ca 0x59e27282e5122e) (w 0x5b427485d50c55 0x126c3078167122e 0x2d043b1416785ca 0xfc2245c74b08ff))))))) (q (q (q (q (q (q (w 0x245a26ac4e90806 0xe342ea84ef098e 0x59e172849b02ce 0x6a227cc4030bbd) (w 0x115c031c4ed00c6 0x183c20c8487028e 0x46c172849b0986 0x43422f844e828f)) (q (w 0x130c20c81470a2a 0x225c26a414785ca 0xfc220cc2e50936 0x82c1da44d5912e) (w 0x22645098315024e 0x100c0398a0d10a6 0x51c154849b09aa 0x106423e84c70a2a))) (q (q (w 0x82410e407385ca 0x74c5a188890a86 0xbb419587890e96 0x21c050822d05aa) (w 0x12040f381a903e6 0x24bc274817b098e 0x168c20186390696 0xea444c8a130afe)) (q (w 0x46c20a838d07e2 0x59c30783b900e6 0xb9424d889705be 0x1d44161875a80e7) (w 0x30043d187d28143 0x49e0c48a2b0142 0x285c08b800b0971 0x17e448d416788ca)))) (q (q (q (w 0x51c039846306e2 0x11946c9851483cf 0x131c3c9420b80e6 0x10541d68b5b02ce) (w 0x82c419416788ca 0x51c039816703ce 0x49c172849b112e 0x118c24d889705be)) (q (w 0xb941c685a30afe 0xe403984650a2a 0x32d43bf41278552 0x168c09387890e96) (w 0xb7c1c684630afe 0x1cc172849b112e 0xb7c245878880e7 0x168c039849b112e))) (q (q (w 0x1f4a093c2e5071a 0x1cc49887650dba 0x51e1548039024e 0x18e4098819d138d) (w 0xfc444c8a13076a 0x51c28a846510a6 0xb9420a849b112e 0x119429883f08263)) (q (w 0xbcc172849b112e 0x1cc16f81310e92 0x51e09382a90072 0xbcc0a388270a29) (w 0x1cc09381310e92 0x1ce154803905be 0x142c2ec412785b6 0x51e24f892c8263))))) (q (q (q (q (w 0x59e3b4827d126d 0x1efa0cec2011595 0xa4469341e7824e 0x1f8400087768417) (w 0xaa6409868a845b 0xe6c064842b19c9 0x32608884130712 0x22ba161c49d112d)) (q (w 0xe4a0f1c50303c6 0x101c2f042bf857e 0xfea172c9210666 0x954196438d8b3e) (w 0x126421842558a16 0x175a1c9c41508ca 0x17d41624207840e 0xfee233865c8737))) (q (q (w 0x1b5220cc4c90071 0x2d1c597862d0cfe 0x179c310857f04fe 0x264c183866688fb) (w 0x11bc23e803901fa 0xa7450d8ad70906 0x2d1c5978d9d03ae 0x179c31088ef0502)) (q (w 0x1daa14ec95d17d6 0x28b41208307812a 0x6244138331024a 0xa74372847d81aa) (w 0x17dc0a3429d965e 0x32fc48a840d0b7a 0x118c1ad84030ab2 0x1aac1fe44818ad6)))) (q (q (q (w 0xe041bf854d11fa 0x152447c8cf30682 0x20842f381c90552 0xcec19e82a1054e) (w 0x28bc2408791073a 0xa7606a829d0f46 0x29321a0c5530ed5 0x1af4311864d08e2)) (q (w 0xdfe1d3858f0c0a 0xa120d1c2270345 0x89e15b8bf51ad2 0x209c17b8341108d) (w 0x9bc255802e850b 0xade176808a805f 0x6f654281bd12d9 0x72c17780d10cb1))) (q (q (w 0x2dec39c4341804a 0x1144bd86dc8703 0xebc2de40458086 0xf5e1ff83d6873b) (w 0xff606c80d10f61 0x11c62d485990de5 0xc1a241c4990de5 0x2f840928a2d1436)) (q (w 0x62406a88270482 0x1f4a183c1890662 0x122e18387a30dfe 0x97c12e827f1519) (w 0x35419888270542 0x1bfc245849b8312 0x1bfc23e448b860e 0x113a183c3070916)))))) (q (q (q (q (q (w 0x2cca089c1130996 0x15fc596447d8912 0x17dc06588c50542 0xc1c23187f90f06) (w 0x1094290448b88fa 0x131401c44b98bee 0xd0c06087d3098b 0x10bc4308503189a)) (q (w 0x1bb414e84b91426 0x15fc15381c904fa 0x346415085e70c42 0x30623e83070916) (w 0x15f40fa89e90419 0x150c47b822b14e2 0x14741b083631826 0x236c21b84311132))) (q (q (w 0x11f41838d190182 0x1da415381c90bd6 0x18842bf848b1042 0x1482060c2a10bce) (w 0x26d2106c5f7083e 0xd0c0a488391376 0x21841b18503189a 0x9f423e894f086a)) (q (w 0x122c22b87b70bda 0x18842bf80c1041a 0xa9c0e482a10bce 0x10ac4e0420d860e) (w 0x18842bf80c1041a 0x72418382a10bce 0x1ce2060c0d5054e 0x1a24195420d8c9a)))) (q (q (q (w 0xa9c11a8a1b0182 0x35415085e70c42 0x8ac0c986988457 0x17ac50d8235163a) (w 0x72415485490c42 0x35415085e7054e 0x111a115c0c1060e 0x64c0c18249050a)) (q (w 0x152411583310652 0x179c2f581c90552 0x286c15082a71042 0xa7418380c101aa) (w 0x93401c40c1966a 0x55411982a68307 0x65c244833101aa 0xc8c03982ab112e))) (q (q (w 0x1f4c24d4073860e 0x30403987070f56 0x49401082c08327 0x64c6ce82a70542) (w 0xc1c28680d50312 0x30403987ab0e0e 0x1ce24f86f28043 0x1e32060c2250289)) (q (w 0xa2440a4145824e 0x8962c987268327 0x2422115c0e916ad 0x9bc35a424d84f2) (w 0xa7625588ce850b 0x4b2154c55b0821 0x9e4396412d8ab6 0x68e30c81a284f3))))) (q (q (q (q (w 0x34e2160c61b1049 0x180431a4307882e 0xd9620b83648823 0xa9220fc55b139d) (w 0x17c02d42a58bf6 0x17e234844a80b7 0x1f92170c04d05c1 0x266453c442b8676)) (q (w 0x10612f8040886f 0xbf2016c0ab0059 0xbe456242fd8042 0x32614a80c885f3) (w 0x11ca027c4f7009d 0x12d41d2444b88ca 0x11ce2878126874b 0x215a07acc9101e9))) (q (q (w 0x185c01c447d88b2 0x126e30980388917 0xe225ac6150071 0x18ec01c43198632) (w 0x4de09b80388973 0xe2263c5b90071 0xc3c01c44c98b82 0xc261848038861f)) (q (w 0xe2265c4cf0071 0xc7c01c43218642 0xc461888038863f 0xe2189c3130071) (w 0xc6c01c431d863a 0x133e2e280388637 0xe2266c4cd0071 0x18fc01c44d58c86)))) (q (q (q (w 0x144e32080388a1f 0xe2290c63d0071 0x18b402440398c8a 0x134e31684d28093) (w 0x1dfa298c1370bad 0x1e122a6c463118e 0x287a2a9c5ad1296 0x5b4262891712fa)) (q (w 0x100c31c855f09d2 0x159e264808e8ab3 0x13f62d684fd026d 0x9922b5c4c90a1d) (w 0x245c57f457d8b2a 0x166618c88148b1f 0x1e122cfc5ad09a9 0x5dc26945a7889a))) (q (q (w 0x144a228c4510b53 0xc6428745b98146 0x170624c88988b7b 0x113a034c37500d1) (w 0x171620984570832 0xb2a2e5c1370fd1 0x8640848b27014e 0x804233806d0d4e)) (q (w 0x22b40948b8c8b9f 0x8040728b71159e 0x218c0b845d597ee 0x541f480210d8a) (w 0x12c44c545ef801a 0x1d7c3ab81271236 0x17bc459840b0826 0x541f480210526))))))))) (q (q (q (q (q (q (q (q (w 0x1d7a006c6c5001a 0x14742bf8a3511fe 0xa4e0ef85030a1a 0x18cc3ab82f307c9) (w 0x1d7c300894b0822 0xf942d685d887cb 0x1d4401f834309ea 0x1ab41b1851d06ae)) (q (w 0x186c27884c104de 0x1a443588a05082a 0xaac0f4835f03d2 0x97c2d987c286af) (w 0x2a0c0c883c104ba 0x1e4c254812712ae 0x148a1f2c46d0292 0x7bc2868363146a))) (q (q (w 0x1b64527829307ca 0x6ca149c50d0e9a 0x1054492820b152a 0x49c58185c70076) (w 0xee149804d0c22 0xbcc0d9c819024d 0x10d40a08abc8527 0x47c0ca80cb0a7e)) (q (w 0xbdc17a883301da 0x1c440cb882b05da 0x1d3436c845708b6 0x65401e846a832b) (w 0x49c05a820b09ea 0x10fc53d87490522 0x1d4401d875b0526 0x127420a846d075a)))) (q (q (q (w 0x82e1ba88c08077 0x14fc332814114b5 0x217c28382068527 0xe84224859b0026) (w 0xd341e643ad824e 0x1c62c5849300e2 0x2a611885a90151 0x5ba098c26b0261)) (q (w 0xe2c1d4416f82ee 0xc242874177870e 0x52a1c3c13704d7 0x12d424d838b881a) (w 0xc3c28943a98be2 0x101c02485de879b 0xc2e490830b0666 0x316a199c04d0fd5))) (q (q (w 0x280a1f2c4b50936 0x132426a440b8de6 0xea41ac838a8893 0x13840bc883c8717) (w 0x11ae25585210a1e 0x16a62af840310e9 0x16ce1898311011d 0x39c4cc80db12e9)) (q (w 0x6dc03385b281b7 0x144a12cc2590092 0xd1c32745c798c2 0x39c0078019002e) (w 0x23421a3c49908ca 0xb3a224c4e30892 0x103c07c45ef8832 0x1b0c340864d03f6))))) (q (q (q (q (w 0x6c412385b503aa 0x25a41b4894b120a 0xfc27b85ef0fc2 0x1c1c3d587bf08d6) (w 0x1ada07cc57f024e 0x4ae1b4834d0256 0x15c42b6884101f1 0x49c1ed85ab0ac2)) (q (w 0x3e431387ee81f3 0x3e6093857f0912 0x1444095813708d5 0x178c2f286030c0a) (w 0x1b9c2a586250bfe 0x5c60985ef0672 0x316c206800f0032 0x122407c85950cfa))) (q (q (w 0x3e24c83db0afe 0xf6200cc4190a41 0x3e00788410932 0x5d4205830f0229) (w 0x113422a845f09aa 0x5e00b840d0832 0x3e646883110891 0x3a08ac31f0a1d)) (q (w 0x118c004412b8abe 0x163c26684d5014e 0x3c20185df0806 0x118c4ce40a78256) (w 0x17342e4800f0806 0x602007c499014e 0x29e03b8305080e 0x1b42df829d1419)))) (q (q (q (w 0x5d60be800e8257 0x71a0bec4ab0d3d 0x1fac07380d7120e 0x60622b84130866) (w 0x1adc4a586310651 0x71e27b80410cda 0x2eec3f081810ebd 0x7341a5834d038e)) (q (w 0x241402785110392 0x1c1c0be803f09ee 0x49c3df854b0ac2 0x1ddc09082e882fb) (w 0x10cc3f580cb01ce 0x16c41a584570826 0x14b428887e106f6 0x1eac27b89691416))) (q (q (w 0x56c29f41218a96 0xca41958aab04ba 0x4820adc2f3044e 0x2414027875f039a) (w 0x56c3bb8a191776 0x1c1c3c6817d03ea 0x49c3df854b0f56 0xc1420380308243)) (q (w 0x2d0c3af403194e6 0x1efc2a5812105ae 0x1fbc33e800f0afe 0x15cc2b7857107b2) (w 0xf6c24c8175147a 0x15b42d44121824e 0xf6c24c8175147a 0x1dda0adc121024e)))))) (q (q (q (q (q (w 0x4ac50c875f1682 0x15144a9412b824e 0x1b41cc834b0256 0x118c20183db147a) (w 0x19f41ec87ef0abe 0x5d4093857f0932 0x2cc32641218242 0x8cc242815302aa)) (q (w 0x75417a82f704be 0x24141958331039a 0x286433d87768257 0x48417481890256) (w 0x19f43f7815b0f1a 0x1c1c3d583d9147a 0xf6c007849902ea 0x48624481270afe))) (q (q (w 0xbcc407815b8bb2 0x141c2558a190eee 0x49c24f8499147a 0x1e34255887c82fb) (w 0x28f4283812102fa 0x5f6093849f0932 0x141c0be849b08d5 0x49c24f8499147a)) (q (w 0x39c232822882fb 0x71e2328c6a8303 0xd2c0e4888902f9 0x105c06e88530866) (w 0x5f623280e7038e 0x49c0be81810fdd 0xbcc0c9877682fb 0x16fc394418185da)))) (q (q (q (w 0xcac0e3c17b0312 0x77467f41fb8302 0x24142c58022844f 0xfac0e480239112) (w 0x13ec394822701ae 0xb7439c86970abe 0xbdc179825b0eee 0x7ec0e3832b0662)) (q (w 0x71e3f783770e0e 0x49408f81af00a5 0x1ca2029c0cb01ae 0x6be19581258312) (w 0xa2c21b819108c9 0x71c19581af01ce 0xc9405b8cc2835f 0x1fbc0d782f30302))) (q (q (w 0x4920d7c1c70f7e 0x60416e80b502fa 0x1efc0d783310652 0xe32092c7ef038e) (w 0x2064535825d05ee 0x9340d6417d92ae 0x26642188b250c52 0x119c07385bf00da)) (q (w 0x49616f81248303 0x2140d7c9fb0ee5 0x10e40e3c7a30dfe 0x20520fdc1250eb6) (w 0xbd453587c3188a 0x20644ab83c105da 0x12c43d186ff0322 0x8a654180010ee6))))) (q (q (q (q (w 0x411482910ee5 0x50a0fdc1fb0fba 0x2a0c40c8a6b05ea 0x12c41988c931922) (w 0x2140a1c1910872 0x8a41f0876e8453 0xde41fd42298286 0x19ec04286dd0452)) (q (w 0x283c114c1910286 0x12ba123c439010a 0x8a412387570002 0xaaa0fdc12503f6) (w 0x12c426e83c102fa 0x8436c81970eae 0x222414d851082fb 0x3b4118854509ee))) (q (q (w 0x2acc065834b023e 0x1e62114c45912f2 0x4ac2b0809d0b16 0xf8c59f89571032) (w 0x129424e84df0152 0x65c19182290912 0x1d341bb817d0556 0x843ad80210db2)) (q (w 0x49c09281fb0172 0x27942a587b68153 0x15fc28b83f108b6 0x2d428384728173) (w 0x89416984d88257 0x1bb43db85390826 0x129424e83e30256 0x6440a180b90c56)))) (q (q (q (w 0x74c308802105d2 0x2e609383230556 0xa440428cd11029 0x206417682f30ee6) (w 0x1eec191802105d2 0x1d2205cc1270172 0x4ae17682f30eea 0xfa425281951425)) (q (w 0x2a541f1811109ea 0xec1488a191066 0xbb417987490c22 0x104c19180b51032) (w 0x1d440938191167e 0x12ac66941438556 0x255c541825b0f86 0xf0415583f3016a))) (q (q (w 0x1d340c8818f09ba 0x1d5c25881270db2 0x50e09387510286 0x50c2d1803b0a2d) (w 0x2a405c843f0eb6 0x1daa054c1250646 0x9fc07d82f91682 0x96c04c801f0eee)) (q (w 0x1b4383832b0652 0x152c3df81070fc2 0x151419180210e52 0xa4440a40b98ebe) (w 0xbb41798777020f 0x2e62a280b90287 0x8240448067003d 0x1daa044c32904b6))))))) (q (q (q (q (q (q (w 0x5f60208ccf0976 0x7240e985cf1389 0x5f43df802903fa 0x26dc04484f7163a) (w 0xcac194817b0132 0x2e44fd8777010a 0x8439487070f56 0x16c04740898ebe)) (q (w 0x9b44e28767164a 0x7240e98b3b04c6 0x1efc014846700da 0x18c44a5405b8e0e) (w 0x13dc025805b199e 0x21421c80890286 0x1ca405c89fb0eee 0x1eac3f7875f0042))) (q (q (w 0x16e09280a90e0e 0x22613f8a650eed 0xeaa03dc07b130d 0x2a605587290f6a) (w 0x143a05cc30f066d 0x843ab4125826e 0x28bc3af41438f0a 0x2443b5417d8042)) (q (w 0x144c26484cd011e 0x17d40c483310a1e 0xc8c04d82ed0db2 0xbcc0be82ef13ce) (w 0x8441382910e92 0xa6414b86ee8123 0x63e1b5896482fb 0x83c2448d651705)))) (q (q (q (w 0x132409b825b09b6 0x144c28789570952 0x65c41382ed05e6 0xa5c04885f5024e) (w 0x84148874902fa 0x5f6263840a8123 0x2420cac4990bd1 0x133442640918516)) (q (w 0x1c61fa807083f7 0x1daa0fec28f1401 0x644112c3310766 0x1ddc1788bfb0952) (w 0x8a63f08707010a 0xe6c1658d870071 0x255c1fc8cf48463 0x103c4b68b0f090a))) (q (q (w 0xad416e84430ebe 0x16b4118877705e2 0x25a41b481f512ca 0xbb43d587070452) (w 0xfc05a850d00b6 0x151427b824906ee 0x8c616e875e8453 0x8a439482478042)) (q (w 0xd2c48e4229816a 0x1fbc025808f1112 0x35f4088810f0392 0x81406b876707d6) (w 0x8ac16282c70d46 0xee42538434821f 0x222404b834b075e 0x105c07087ef0bfa))))) (q (q (q (q (w 0x72467b81dd03da 0x3bc3dc8122812f 0x1a5c01181cd03aa 0xcc4124c25f0e72) (w 0x94c01c4263832e 0x129c23d847505aa 0x157406b886d0546 0x25c13187ef037e)) (q (w 0xbc4177848b05ba 0x1d7c087877705e6 0x1c1c39480910042 0x25e3df82ed0f56) (w 0x43e2fc8a1103f9 0x4dc2d983a90249 0xd8c4978c4c84c7 0xc3c287426d8842))) (q (q (w 0x12c4708134852f 0x15d40d042998872 0x12dc4e885550b0e 0x238409341a18976) (w 0xa764d5887c8537 0x13c413784c118ed 0x156c14e874b050e 0x13b214ec6d90e9a)) (q (w 0x1d2c0d282b59386 0x68404984650656 0x12ec14e875b09ee 0x16b42d785b10952) (w 0xda45f784110c6e 0x1d3414c87510a92 0x24e14d875f0db2 0x1d2438880f70889)))) (q (q (q (w 0xbb420885b28533 0x1d7c2d68407066e 0xb43a4429b824e 0x104407b875b05da) (w 0x15241b48aa712ca 0xa763a881270ebe 0x12cc27785d10535 0xa74285850711a2)) (q (w 0x16b423184650e22 0x12cc276429b8eae 0xb2e285850711a2 0xad609382b50ebd) (w 0x1c4425985250539 0xad446881a50b76 0x1d5c2d6829b0596 0x49c3af860110b2))) (q (q (w 0x2cbc35f429b8b5a 0x164c2558206856b 0x1e2415a878d024e 0x68a165c507075e) (w 0x23fc2bf85071166 0x8417481c70347 0x1b4c21c82cb00b6 0x450c8762838f)) (q (w 0xad43c2878d024e 0x6ba0e3c789038e 0x68c37f87a31432 0x143a0d1c1c700b6) (w 0x3ec14381af85da 0x1dca0e3c27f0372 0x9f613e827f0b32 0x1842e184010ee5)))))) (q (q (q (q (q (w 0x2ba411c80af0d9a 0x8439287a30dfe 0x71c3ee406195f6 0x1e8c37f848b0032) (w 0x12ac09b882f00c2 0xa7c15080250392 0x45405841c784fa 0x11940e387730dea)) (q (w 0x724255882f00c2 0xa8414f80cb004a 0x84392813704fa 0x316c139808e804b) (w 0xd6408a84cd00c3 0x1c9437a86bf0a42 0xbb408341158042 0x41e3d181150aae))) (q (q (w 0xd6418e831b00c1 0x251424586bf0a1e 0x1863d181070ee6 0x41e453870d0651) (w 0x2e2208ac68712ad 0x4540cc8331013a 0x41a08ac6ff0f46 0x454194832b0132)) (q (w 0x1aca04cc6ff150a 0xfac06b82011736 0xb1208ac1e50512 0xc7c16241c78af2) (w 0x7ac0ee86cc84fb 0xad616f87ee83bb 0xb743d186ff0875 0xb1e18c82c68597)))) (q (q (q (w 0xfac0ee8105169e 0xad416587730512 0x28bc15a42cb81ce 0x106a165c2cb0e4a) (w 0x4842638521099a 0x127c1f2849918b6 0x12843f789a50596 0x268a165c4890596)) (q (w 0xbdc3c042d38226 0x269424b848f104e 0xb743d186ff108e 0x158c21842f980b6) (w 0xbe439280e71332 0xb1a17cc05b0596 0xa241f581dd020a 0x10ec15a410581ce))) (q (q (w 0x10c423281050ee6 0xb743d186ff1332 0x41616580e705f2 0x104c0c48943089d) (w 0x13fc01f8a4283bb 0x28bc3f786110bfa 0x35c0ee845708b2 0x1c940c480910196)) (q (w 0x171a0eec413020a 0x135c51787ef0c22 0x1c940c482cb03ba 0x18aa0eec2f9020a) (w 0x28bc3f786111ae6 0xb2c0ee84190996 0x776082872505f2 0x10d41f5821507ad))))) (q (q (q (q (w 0x1b3406b82c506ca 0x8ac2a38a9305da 0xec412d87730656 0xb7c3f78a2f0662) (w 0xb2c16e87a30dfe 0x41439281890122 0xb5c3c4410583ba 0x12a42cf4105820a)) (q (w 0x2f94203826283bb 0x144a10ac1370bbe 0xd044b642b58612 0xb2e198808b1042) (w 0x49c16d89570f11 0x6f656181bc85f3 0xbc406880d90701 0xc8e045882112da))) (q (q (w 0x1bfc17c825d0379 0x414093875b0f46 0x6f615582db0f12 0x1a8c051825305a9) (w 0xc642de85130e3e 0x1c940de87730522 0x16c308875b0042 0x41409382ab0c3a)) (q (w 0xada051c2db0f12 0x4143ad87a30dfe 0x9dc2558214837b 0xda459e8aa684a7) (w 0x1e2215bc0f712d6 0x1d6c3d186ff13f6 0x7d455042f9820a 0xc6416382c501da)))) (q (q (q (w 0x4dc03043258522 0x28c3f781050eb6 0x43608685c480c3 0x1f7202fc4cd00bd) (w 0x10642d6813707de 0x6f4289850f0952 0x28a20dec48b0f76 0x1b40ba83398ab2)) (q (w 0x1fbc0de834182c6 0x8439284650146 0xb2a0dec1050eb6 0x1d6c37f81bd0646) (w 0x13a20dec7a3020a 0x223c2d9417582ea 0x1c9443f8465066e 0x4143ad80cb01aa))) (q (q (w 0x1d6c13b88210f12 0x1dcc0de8789020a 0x84e1098324837b 0x1c9404287bb00c2) (w 0x6f4082875b0042 0x184109802480c3 0x1d6c0108725010a 0x6f405187ef020a)) (q (w 0x9dc34740258f76 0x84e3c48061861e 0x2ed2012c1bd004a 0x153c36642cb8632) (w 0x28a4025835d026e 0x11a421c8b3b026a 0x84392808500da 0x940de81050eb6)))))))) (q (q (q (q (q (q (w 0xf3420c8116804b 0x2294162839b052a 0x2ac0cf88d1040a 0x941094117861e) (w 0xacc17c4025837a 0x1c920dec773004a 0x119401842139b12 0xbe40de803184ee)) (q (w 0x1d6c1098773004a 0xc020dec773020a 0x205c1d384110aca 0x273425e421384de) (w 0x23fc1098afb0946 0x26945618497091e 0x1bfc0108725010a 0x1fbc082875b0f46))) (q (q (w 0x1eec0de80250146 0xa9c52882b28427 0xa8424b848f0502 0x1c9406a89a51586) (w 0x1bfc10987890156 0x1fbc082875b0f46 0x960de80250146 0x1df45a881090591)) (q (w 0x28a4025835d0412 0x1c940368aa3026a 0x1d6c3c4802108c6 0x42601281bd020a) (w 0x95c043893703c1 0xacc13b85a904ce 0x42405582910606 0x9608281bd004a)))) (q (q (q (w 0x98a084c3c30c91 0x6f61ba820b17ca 0xa7c11c837f0c4d 0x179c30180d907ea) (w 0x2b0c31189a109be 0x7860c8849515d2 0x82e245831b0ad5 0x28c3f780990ee5)) (q (w 0x4143ad8789004a 0x28c3f787730876 0x1e2401286ff0f46 0x9040ac879e8133) (w 0x3641e1809d07da 0xcc440c85e50c06 0x2b0c31189a109be 0x264042888b15d2))) (q (q (w 0x1e2401081910e4a 0x4143ad87a30dfe 0x28c3f78025092a 0x212c105808e8133) (w 0x2cd43928309126a 0x28c3f781050eb6 0x945a78099004a 0xd62012c0a30fde)) (q (w 0x122c2de4099896a 0x41628a87288147 0x15f202fc08d00bd 0x56626384cd09c2) (w 0x102a109c5a50815 0x9cc20542c587fe 0x131c00c42738afa 0x5bc03142f98936))))) (q (q (q (q (w 0xbe420584b50932 0x171420984570ee2 0x16941ef40638832 0x9cc263840b143e) (w 0x5b40d484c5013e 0xb5204fc6390806 0x122c0518319038e 0x19f426284e882db)) (q (w 0x5be132800f801e 0x19f400b810b042d 0x642f984b5089e 0x5e17c845f0832) (w 0x118200cc49f068d 0x1afc1058a05093e 0x3552085c48b06b2 0x65431c41c7892e))) (q (q (w 0x132427e8a0d0f7e 0x27a0cac127098e 0x13a2039c4c500e6 0x100c03987710906) (w 0x126c379407388c6 0xff46864217896a 0x75c5738b470f62 0xc060e386af039e)) (q (w 0x172a181c1370d75 0x81413e43478412 0x4dc27c877e84fb 0xd362a185450a96) (w 0xd963bd83010e95 0xde6012836b8dc2 0x345400c82f90231 0x37415689991516)))) (q (q (q (w 0xdee23280e70722 0xfac54980e10e69 0xb741bc437f8456 0x280a1c6c1450703) (w 0x12ac09b884317ca 0xc1c432837a8723 0xe340128b410e96 0x163a1bdc76308ca)) (q (w 0x133c26a405f80be 0x283400c84e30636 0x39c2df87df0033 0x1b4232847f0e96) (w 0xdee1c6802506f6 0x2a2c09f84e30a25 0xe6c450813b1a2a 0x2c40438205063e))) (q (q (w 0x4ee232837b0baa 0x48450184c70bad 0x245c1b48390863f 0x12a426684c5088a) (w 0xda40fa87e886f7 0x13541768aed057a 0x1dfc1b884fd06f6 0xc7a15ec78501ee)) (q (w 0x93218fc49f0932 0x13340d4806b0672 0x100c18f863909d2 0x18c15e84630abe) (w 0x4ec3b18715004a 0x5b45ad82c68353 0x16ac18f811c857b 0x2864201853104d2)))))) (q (q (q (q (w 0x24143bf8543069a 0x74c2a688c713ca 0x1e3401285890352 0xa2415e411d871a) (w 0x4ec1c6811d0e96 0x49c09d80630352 0x100c0078540823b 0x1502007c26f08d2)) (q (w 0x1a4a09dc40302ea 0x100c02f4175826e 0xdc400e834680bf 0x6a65a0809a803b) (w 0x58e039859502c5 0x12ac4218be51ac5 0x1b3a15ec359026e 0x41a18fc79b0dee))) (q (q (w 0x1e444d382e711f2 0x3ec180833d0676 0x9fc1578545008a 0xea42fc82bc81f7) (w 0x12ac0ba83d30296 0xc7c07d8303026e 0xd0207dc26f06e2 0x264206410788ca)) (q (w 0x17bc17c8771007e 0x9408380fb0832 0x117204cc11d08ca 0x1d5c4278b4715ce) (w 0x71c27b803f0bde 0x1d3408387510216 0x5ba04cc0250132 0xc6c18e808f080e)))) (q (q (q (w 0x1f8427e848b0a1e 0xfc09b40fb8f7e 0x3c07d85ef002e 0x3e23280250132) (w 0x3a00bcb410049 0x3e15780250352 0x34542188019027d 0x6623280e71332)) (q (w 0x1419d823f0f21 0x11c180833d0006 0x2852001c54509ee 0x16541d4820906b2) (w 0x12ac0ba85cb07a6 0xdc40018303026e 0x1b74180400584de 0x10e408681b50133))) (q (q (w 0x160128107000a 0x1ddc04281950145 0x12bc012800501f7 0x1608e8019001e) (w 0x17c3b4810d0039 0x2d1444a854b026e 0x12bc00280fb03a6 0x4740128019001e)) (w 0xb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69825498636343),(1,60450903130676176703889432),(2,76170739215794499113189400),(3,14794586003383372529668),(4,999917878492004448),(6,453140462054542420189802668057),(8,129757741711553),(9,15638241382),(11,125348016988205),(13,139100503080984),(14,7896107284088744820808),(15,100617126215782),(16,4362510361),(17,802216279023348081639809089561),(18,1867876),(20,3837377670479926820870),(21,70125815077915212012101676),(22,8449509611800073003104),(23,84121565839404),(24,106113140523053),(25,16980025388),(26,125357748953229),(28,1126030763626053758),(29,626463855946534667286370222125),(30,824257698123489332),(31,13423403111),(32,31133566489232894696235053),(34,12214247431),(35,57181517660167),(36,1076488965479981159),(37,14362927207),(38,15369789542),(39,486445941273698309),(41,3671485066457990861005299957104665),(43,3837251568588969656337),(44,1787968635558502404),(45,125352849408065),(46,1044961020584534149),(48,106115154034784),(49,968379483202502752),(50,8375790193898161610854),(52,1071986467175972960),(55,900803498022609028),(56,454916893846347821),(57,579416693992227944492322791468),(58,7969957310229080383633),(59,112159649464365),(61,70125113998057619284238438),(62,125906229338259),(63,118210989703264),(64,98964368523316),(65,15772442726),(66,12282175574),(68,9298028276054262980659),(69,2435262985793991778310),(71,11678236816),(72,12013019161),(73,445704660241359649037070352436),(75,623967723556233468830531723327),(76,6715177848313464930357),(77,9298023804345707298861),(79,552187755857814299540653342764),(80,564561110846405909847411630112),(81,15973408894),(83,61662338103830190123384877),(84,9298028308491332755509),(85,12953510041),(86,7674714813513627435144),(88,7969817694242115584096),(90,3800484196077745479725),(91,31133566426178101128306720),(92,869295345208918142),(93,37781367125942955701280774),(94,55528894341145),(96,15369576601),(97,65289926931165897587875893),(99,38388006913682753490141190),(100,8338914727845833400467),(103,309514328707688668331512111110),(107,99516675170369),(109,8412688185095385161881),(110,99516809420947),(113,1071974371340607590),(119,163424709612943488351884935172),(120,16980123692),(121,972892981723308165),(122,17614360265098335764491118244803059728),(124,995401631326519392),(126,572025876582506543),(127,84023517550922875531362322),(128,25993897577256564964868112),(129,8818588599115484266632),(130,83571205996568),(132,32947139699610772952334352),(135,76170886956406666973044860),(137,7969961829223414095968),(138,1044935731011133484),(139,869295344202006624),(140,65289890285392777876488328),(142,1026926276613242944),(144,15906611296),(146,137451705188454),(147,2072672),(149,54407196477893657858924596),(150,125906363637913),(151,972861642219069536),(152,1062977068361703526),(153,100616455266451),(154,110514207400032),(155,16040050790),(156,108863932899427),(157,8191327256759283720288),(158,972865490711109768),(160,14499631789826468495405),(161,963875885453852697),(162,105561438552128),(163,1031443076018184288),(164,120407396147332),(165,1071984269831225446),(166,129757740843052),(168,2150175605558333572413412574863366),(172,8670974138864884252716),(173,1071984269495500896),(174,7896071211305891586112),(177,60755606669975839532654636),(179,64987142371189699713089587),(181,110511925698604),(182,824256598679470125),(184,9297969730908307488813),(185,8117468220120018092129),(186,114361021481062),(187,1139531116275376327),(190,8818525564115004620926),(192,9334957830387398811745),(193,1126030761478045791),(195,1328620170230988866),(199,12027772588649265938504),(201,104465887043686),(205,7969961819875954598036),(206,70125077059526878655873173),(207,106113677910112),(208,11602063208964359515170906937417545549282594127878),(209,8670996640920169660469),(210,106113677860960),(211,106113677795424),(213,725166411626971233),(214,864779649745551457),(215,137454926413887),(217,16979075134),(219,8560109002102114680935),(220,35737819275309),(222,8781555508725532311654),(223,15369576611),(224,574464024742419781414476505113),(225,75566645439072129009475747),(226,38085258972452033805811718),(227,8389435469),(236,1139536612691542071),(237,11074297900),(238,104462061264991),(240,309515236545832583814845997062),(241,1044961021121700003),(242,12148056108),(243,109959485063240),(244,15369281580),(249,8412526036265064235053),(253,1004408831655002208),(254,1135006623913246844),(255,1058443780712333475),(257,11208515686),(259,8781713156154846675041),(260,12282290278),(261,1433726),(262,1338799980857118997800977933844484),(263,819750800901554279),(265,8744810653110785736748),(266,8560158541694794252384),(267,1130515666857607233),(271,38388006895668355785924614),(274,240188779776408636472539987974),(275,1044935731012042915),(276,623959260300723908131319980095),(277,12282404997),(278,9298122883533953269857),(279,8412688185093103190148),(280,138546787024940),(284,2535541388027346317029143402823684),(285,8707655929794820931628),(290,1324092928687398946),(291,1134975280180723737),(292,9409543075962502455093184150505746830264012840966),(293,1071984269830963302),(294,15839338641),(295,110512731095193),(296,968382783817932896),(297,106111328632928),(298,1044943978020331622),(300,4848075321335953630440586065682535),(305,8560208090637752320102),(306,1071986467646193708),(307,869299193499730016),(309,137454926962814),(310,9224403482680109867191),(311,1450028),(312,12953460780),(313,589325352831720320805253554220),(314,120960708944025),(316,15973556369),(318,100617260753022),(322,15369633836),(323,309504959495724688157089972230),(329,141574247968162237132455074069538412822534),(331,1126030761679839358),(332,55012766304930989133578292),(333,591800023836902029828777836596),(334,33234614845373203191244281526606004249),(337,1044961022464073892),(338,15839568083),(340,15772459189),(341,2072620),(344,574467352129663713993913327713),(345,1581100),(346,137453853220990),(347,60814736653244685496054321486259175449),(348,16980590797),(349,1071980970558169190),(350,75565169438305011553321056),(351,8560226109437798056039),(352,15168397459),(353,16980418779),(354,8634058126126688174176),(355,100617260548222),(357,12282282110),(359,122060220711008),(361,65289927305008105489989728),(364,481942341511651364),(366,1482796),(368,130857253314662),(369,12953493548),(370,8707908144020149690464),(371,4538362960727824130103),(372,105563317854232),(373,125907504652390),(380,129207045701728),(381,139098489774176),(382,4685909880173521739782),(383,38083524784854321131028486),(384,563005483188133894),(386,12953575568),(387,118760679055507),(388,12953575550),(389,579426063204399117739475394656),(391,106115691372670),(392,106115691307134),(393,106115691176062),(396,12819292286),(397,12819226750),(400,105015642677374),(401,19949674348098083476578310),(402,6752075841712262144073),(406,1071984267951915110),(407,15905824865),(409,9224403476630446973030),(417,108312768168068),(418,109412279795844),(420,124805442584708),(424,1459208065542299652),(425,995403830282887304),(427,70126146957152007385153580),(431,125905088069676),(434,7084360440963649765382),(437,864790092891070528),(438,139100301033524),(439,125908511432852),(440,14362935495),(441,100067035111527),(442,15638012006),(444,1026926280237359168),(447,64684615723365213932814400),(448,1026926276545871916),(449,8560320693276310183980),(451,137451906515046),(452,124259512238235),(453,589330189420595642534363709536),(457,120406792110176),(458,127555631104153),(462,127558718603469),(464,16980599013),(465,122610245107908),(466,118479416344720868509450246),(467,32947139744651717296799788),(468,9261337509270549151846),(470,139103590482022),(472,37781367125939106739388422),(474,120407396073604),(475,129203489095812),(477,129757741654118),(478,71939646457140629971198049),(479,4612154448318804017197),(480,53332622811168),(482,8412706208291262922952),(484,490949539156009030),(486,1126021965586817150),(490,8560284664479895593096),(492,130307497607292),(494,16979066932),(496,69825498456119),(499,130857253134438),(501,100617461989524),(504,1139536064748912840),(507,53332421509152),(510,262470491963644313353643532294),(513,14027399264),(515,14026940512),(516,941364485729419361),(517,1053962173263904920),(518,128657491853511),(520,69827377872958),(524,122609975935072),(526,990910679035936864),(527,1031423830738903143),(533,3911115109379162546180),(541,37782510828580774588293126),(547,38083487850833777065590790),(549,564567761414657793586715877472),(552,552187151948410429119451357281),(555,14564384864),(559,119311441272928),(561,14564270176),(562,14563876960),(568,8744788135109963817004),(571,995415928669397190),(574,122060220735638),(576,15369576544),(581,2056318),(588,14832853088),(589,16846250110),(591,14832738400),(592,16980353120),(593,1783483732595408962),(595,1135028616763637857),(597,1908838),(599,810732049928732724),(602,16846119038),(604,131406606360702),(606,1787965339506868230),(607,106115691126921),(608,15906676780),(609,122610245099616),(610,122610244370528),(611,16040943742),(612,16040452222),(613,122610245099646),(614,122606217838688),(616,1004422578033639521),(617,1004422574275289185),(618,130856783429758),(619,120960708673632),(624,122610379268192),(625,122610378874976),(626,122610110439520),(627,122609573568608),(628,999920078052524128),(629,8707908091236946681888),(630,999920078052130912),(631,999920077515260000),(632,15369535532),(633,990910679237263456),(637,110513200996505),(638,1076429586952806473),(642,17282053276050488806794379043757146116),(643,16040943718),(645,16040452198),(647,137454926938238),(649,137453853196414),(652,1044943972651024423),(656,137454927200382),(659,38388006922701498422321205),(660,3837377670479926894598),(665,1751925545827958790),(666,71335183583371458252169318),(667,1017931176953176166),(668,31133566534264492118089734),(669,125907571605606),(670,125907571744870),(671,1765436344710070278),(675,14161469621),(680,1031434278112796774),(681,72241213793185400758018112),(682,1841997538375368710),(691,131402243899518),(692,61030076661810),(701,125359560679527),(702,1071985917890379820),(706,38388006756049619169517574),(711,130855843995806),(715,139103993372873),(718,1044961021390094432),(723,67103352927916548007051328),(725,9298226494919463764013),(729,106115691053182),(730,1648386740300103726),(731,8117553799512282366048),(732,9224335911639040639073),(735,110513066606745),(736,120411019968608),(745,1139548160316375249),(746,864791744037953600),(759,118210788573280),(771,106114617475174),(805,14499438098204019703812),(806,14647012050793696116740),(808,1837526928123854914),(809,262472306053458114634186244126),(810,20771013039190474367446163870107975686),(811,1769972933713297474),(815,125907571515495),(816,2535605766651786799972926737137668),(817,70122383470058209267867673),(818,262470491963644309505084358662),(820,70126110063690802766315565),(823,12148039828),(824,70126147164367076053106852),(826,127555496640556),(828,15369044012),(833,15368765484),(834,1126025815018365091),(837,129757741351014),(838,3350833),(840,1044961021389996076),(843,3252549),(845,3252551),(846,118210252169363),(847,129208186880102),(848,100617461899308),(849,12752183459),(850,2190757759251544614304473008979974),(851,747687158945480748),(852,110513066549292),(854,15369576492),(856,1058473471150161964),(860,1135037413527871533),(863,15771418668),(866,10939580460),(867,8560081973354974461996),(877,100617461481516),(879,99516675170328),(884,1031415585207107686),(885,729666712316706881),(887,810737003167514676),(888,54710461045044336214712418),(892,15772459172),(893,70126147164337937719640196),(894,972887482822967449),(897,137454322901094),(900,1044943977483362406),(903,7896030721795500974145),(908,729666712316706840),(910,309514329593181923465471664134),(922,864780198695960640),(924,14610114067294798987270),(927,1031423828994007142),(935,819744202422255670),(947,1134996176338190460),(949,1807988108997664309254),(950,1135006070667485236),(960,2535524052635556007099489067450374),(970,130307496837164),(972,2576128490155725788161253572739078),(975,262470491963567748312358699024),(976,83017289097269),(978,120959433859220),(980,55012028462222078203019400),(993,2576138394884965890809283632824326),(994,125908847091913),(995,1393962650317601929158577436838118042936557574),(998,314474552489315164001224826886),(999,1044935730877825126),(1007,8117540270017541734536),(1012,130855172620390),(1024,391858252256043033),(1026,95668116070537),(1028,1044961022799724708),(1029,125907370434662),(1032,10671562899),(1034,104465887019110),(1036,6510092350),(1040,3691421716),(1041,129757741351057),(1043,4362584089),(1044,125906229543060),(1047,130857454297190),(1048,106115020120166),(1051,563003283963379743),(1053,55528894382125),(1055,68725987065888),(1057,129208187142246),(1059,4362469401),(1060,75318694191126),(1061,106115624067225),(1062,12953460894),(1063,463924643527991334),(1065,120960775823507),(1078,8560320695475669074068),(1079,117660026429592),(1086,130857723297985),(1092,56631627382820),(1093,8389492833),(1095,972883632652976273),(1097,99516138307731),(1098,563006585048506404),(1099,16980418780),(1105,104465886896278),(1109,17614096549201299612075528564729053190),(1110,12282257558),(1113,69827377799213),(1115,125909249630372),(1128,106114550341728),(1130,118210453495961),(1131,127555161317512),(1137,9224227790059651907651),(1138,1139541010738348096),(1143,8389361715),(1144,118760746303633),(1147,14161297540),(1148,468414498119122961),(1151,8523849836),(1152,968371786755547283),(1154,59380540940324),(1157,572010483352526873),(1162,129208187396292),(1163,1450142),(1165,124258102992998),(1166,110514207752337),(1169,118209782161511),(1171,127558718603397),(1173,120960977109061),(1176,69823350890521),(1178,106115624018065),(1179,968380035039117456),(1180,139102919360660),(1186,4686036000755170156599),(1187,752158319288533062),(1189,495452590436966473),(1195,6510092336),(1196,1125999424591642773),(1204,463926292795432998),(1205,391847256133091353),(1206,3691421732),(1208,563009333223661604),(1213,30240126844950),(1215,8389607521),(1216,109961968525449),(1219,106114550341785),(1222,950360137829900358),(1225,69827377741886),(1228,14161453204),(1232,68725651185684),(1234,8523849820),(1236,68725651185700),(1237,15905841277),(1238,11678236689),(1239,563006585048571949),(1240,990910679371653282),(1242,999920078253867162),(1244,131406605836410),(1247,1076416942367760457),(1249,14832099453),(1250,9297888680411887976572),(1256,2576128491667288936085706539925510),(1260,1031443075414007986),(1266,486445941139087396),(1267,35737819144217),(1276,108312969625746),(1277,4685770268035451887622),(1281,1053962173263904832),(1282,1053962173263806516),(1289,120960776290437),(1290,1053962173263822902),(1292,15772082278),(1296,100617461760102),(1300,972888033585070176),(1301,2147688455),(1302,34636696854548),(1303,68725986828313),(1306,1139541009933041716),(1309,122604070322238),(1311,963858841145106578),(1312,76473007690321732706795683),(1319,128105185050676),(1327,131400163344478),(1329,1126024166086451347),(1330,12953509990),(1331,572024229194113079),(1332,124809066872980),(1337,869299193499557984),(1342,534855084482157975776111304724),(1345,69825498456095),(1346,53330676473887),(1349,120960776036500),(1353,963870937719267480),(1354,137454121836722),(1363,4058752127208035762198),(1364,4058752127208505663558),(1366,563007134804508717),(1369,120960776331460),(1372,819742003801809045),(1373,65289927305006456155340949),(1377,434195),(1379,68725987065881),(1383,105564190449728),(1389,139103590490214),(1395,1024091),(1396,8389402715),(1397,391843406298685448),(1398,391851654649405465),(1399,3800421132487614578713),(1405,8389484589),(1409,139103590187110),(1417,468429891147571236),(1424,119687235224564391571881990),(1425,869295345074593936),(1426,972864940955304072),(1431,68726255165485),(1434,68725986730009),(1435,125909316288644),(1437,905324140684271752),(1440,55529028624429),(1443,8389484645),(1445,38387453524891685003911241),(1447,8523849825),(1448,109413689352324),(1453,117658147291287),(1460,114905475432540),(1464,864791745782644800),(1466,1044961019443748997),(1467,125907571703941),(1468,572024229798092847),(1470,120959433629843),(1471,1139539363417489432),(1477,68725986951193),(1480,65289742558293058904694882),(1485,100617260679327),(1488,138546988474418),(1489,436899746289295377),(1490,999917328065290387),(1493,999917878962077875),(1494,1022438076188999831),(1496,8560190061397178253444),(1506,436896996301938708),(1511,16980476123),(1515,1139539363417817152),(1521,122608365330557),(1522,130857454641328),(1525,3557064729),(1526,391847256133115929),(1528,743153319124181090),(1533,122060220711065),(1534,1139539913710534820),(1535,1044931881579372553),(1536,486445391383273517),(1540,571992890495377446),(1554,128658230165701),(1563,119988322805685195720671236),(1569,1031424381300129846),(1574,9224403481030305554610),(1583,1053962173263577112),(1584,12818325536),(1594,941309501624598596),(1597,79792941346134117385961476),(1600,11073413173),(1601,314473646127153998485709750338),(1605,436899744678412305),(1611,3837386685926861209608),(1621,120960708714644),(1629,572010484829143062),(1639,6752080344761529720905),(1640,6752080344761731047497),(1645,1139541562978074800),(1646,864791194013007925),(1649,99516003221528),(1650,999917878961954963),(1652,1062977070777671843),(1656,38387232159450402956763158),(1660,130299040931876),(1666,59380608049219),(1667,83566373732376),(1669,968374536876777616),(1671,1044961019913699491),(1674,8412688190590057349257),(1676,138004079018200),(1678,1031445275443667077),(1681,51133398310982),(1686,91813382119446),(1693,109413420777604),(1694,3837283095438648614929),(1710,47834259251231),(1713,1126028564334477490),(1717,1135007169977425940),(1726,125906363785364),(1730,70125851980432551536304304),(1732,3691421721),(1740,8080646800015084748953),(1742,3556974611)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2470950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5c007c3010049 0x6600287290da2 0x22aa02fc0051a0e 0x123c301818d02fe) (w 0x71c31083b10176 0x162436887170c4e 0x1ca4012811d00be 0x1c5c180405f800a)) (q (w 0x29400440bb8da2 0x342c353806b1302 0x2a4c5cd841908ae 0x9f406b8201115a) (w 0x1c440f2828907d6 0xc640c940098176 0x2fc2035c5ef007e 0xdc406b83eb0272))) (q (q (w 0x1c6c2a5806b10de 0x47401280090b12 0x1c4c00c87110e52 0x2e42035c00500be) (w 0x1a8c27a80d70a8a 0x122c18c85fd0326 0xa242a3806b08c6 0x242c480190e22)) (q (w 0x14394805f0e26 0x1d5a002c11d004a 0x1dac031805515d6 0x28ac010811b0ea2) (w 0xcc417782dd0312 0x260c4882713ce 0x4ec0398159013d 0x46c004846304de)))) (q (q (q (w 0x238c4a582bc8013 0x7142ff85e30f22 0x2bec31082ed0762 0x97c41389e71456) (w 0xdc4198825b04ba 0x13a200cc1890122 0x1a42c78121099a 0xefa02ac403026e)) (q (w 0x118c02a85451a0a 0x1624031801906ee 0x1408d80250012 0x141238009823a) (w 0x10415e4019823a 0x6bc193404184b6 0xdc427e848b0082 0x1063f080910f7e))) (q (q (w 0x1540258849072d 0x104231855f0806 0x62403187e101ee 0x46c01280090032) (w 0x28a004c11d000a 0x58c3ab875109fa 0x8408d874900c6 0x10638783ea8033)) (q (w 0x357200cc2dd0031 0x18843ab84470bca 0x97412f8063104e 0x8408d86d9108e) (w 0x1eda02fc0190b12 0x58415e8441016e 0x111c2ff85e502ca 0x97c4138a2b0c42))))) (q (q (q (q (w 0xdc4198825b04ba 0x1a62c481890122 0xefc0e480410ec9 0x118c02a8545112a) (w 0x18c02f806906ee 0x9408e80090032 0xb5200cc0050236 0x1a8c2bd8349018a)) (q (w 0xc6416385fd0326 0x1ddc11585470916 0x24400480190ebe 0x49c08e80050042) (w 0x2624582b4800b 0x85200cc49f0839 0x1d202ac5430a8a 0x1202fc1a708ca))) (q (q (w 0x17cc28740698612 0x13dc288834b085e 0x139c2ee857f004a 0x132407c84d509ca) (w 0x94c02a8267066e 0x1a4002802504ee 0x1566c48728800b 0x1f845f6805f0209)) (q (w 0x1e84097405f8eee 0x7ec05c406988be 0x13d42fe406b879a 0x2f5c26380a280e7) (w 0x2de46b89f8813f 0x2e63bd86e10601 0x9416e836b0f19 0x3160b2879e8177)))) (q (q (q (w 0x20fc5d18ae90482 0x12540c889571032 0x3e644585810b0e 0xc04346807904c1) (w 0x5ac3c840798ca2 0x23bc14f81c900f2 0x2064120849515d2 0x1e7a03cc1910662)) (q (w 0x12545428ae91916 0x64419888190482 0x1aa41f5876881f7 0x3ec25781e501ce) (w 0x222c2c3858100f2 0x454388407981f2 0x157c07d83010e26 0x1e438b86d10e36))) (q (q (w 0x3e444585810b0e 0x1e605d8005004a 0xbc424581830449 0x255c045824105da) (w 0x3e60c887ab0e0e 0x79406e802f0ecd 0x4dc41780f90ebe 0x15a42da40dd8956)) (q (w 0x3fc297852d087a 0x157c10e81f512f6 0x1efc361867700da 0xbbc114864d000e) (w 0x7240eb81cf01a2 0x9fc4b688210116 0x13dc39487ab0e0e 0x1ca406e82310a8a)))))) (q (q (q (q (q (w 0x4cc3b3400784de 0x4dc0718209005e 0x1daa045c0850872 0xca41218199030a) (w 0x1c1c114894b0656 0x7240b540dd89ee 0x151406e87bf0052 0x214350875f0116)) (q (w 0x1c1c39480070eee 0x2ec002802500f2 0x1c5178004800f 0x2ec00382470176) (w 0x1e946b140078556 0xf404d40799272 0xb2a05dcb410117 0x2ec3bb80dd8412))) (q (q (w 0x22c59787070a72 0x7421c80848177 0x2cbc388401d8ed2 0x843a440e3945e) (w 0x19421940f98e26 0x19620984590576 0x180c248842b1559 0x188431381d50c0a)) (q (w 0x3ee2a28589112a 0x14e207fc0970655 0x17ac0928545008e 0x18440d9883b05da) (w 0x12340138154820f 0x162c11b814106a2 0x2d40c889051112 0x14b41cf85b4804f)))) (q (q (q (w 0x87428881f506a2 0x9c0e481d5046a 0x14fc2aa86970d92 0xbc412d825f0e72) (w 0xcc4036855f05de 0x13dc2a280a10656 0x940038191016a 0x12bc3a686d9000a)) (q (w 0x9c6308124804f 0x940038191020e 0x3e2013c611000a 0x6e0108b410036) (w 0x41e12e89e70491 0xf04126857f0d49 0x594105808f019a 0x41c2238157145a))) (q (q (w 0x2d427b85450142 0x97c0d982ed024a 0x1b643a6884704ba 0x644013801b0e22) (w 0x18440028025000e 0x1ca4010875e8037 0x9400d80bb01c6 0x48a00dc007000a)) (q (w 0x9e0e6837d01de 0x34140af80b30419 0x8cc0a98155008e 0xcac48281cd03aa) (w 0x2862a284f70322 0x14cc065815f029d 0x16842c9869500f2 0x144431583510696))))) (q (q (q (q (w 0x2842448493008e 0x754119825d04be 0x151448283310656 0x134203cc19109ee) (w 0x1942c7825502ee 0x9e406b8179011e 0x4dc092882f0a42 0x5f2050c6110abe)) (q (w 0x2f3c31585d9094a 0x1e4198857f04b6 0x64430881810142 0x14d2050c55f06ee) (w 0x101447886b9036e 0x6b42538221010e 0x2c943ef83d5122e 0x39c2df84fb08ce))) (q (q (w 0x6c050806d0abe 0x2ce0128005000e 0x64407d837701fd 0x12a426a40bb86ee) (w 0x64440c84db05da 0x48c0698058819b 0xbc407b8bc50e72 0x206417681930eee)) (q (w 0x1ca43f0884704be 0x19406684950e0e 0x2ec09b882f01ae 0x2cc2af83770322) (w 0x9400d80070142 0x16244454059800a 0x28605a87bf00cb 0x1bb43c8843b0039)))) (q (q (q (w 0x1cc378401d8f7e 0x742a5848b0516 0x16416f80e71332 0x9400280070036) (w 0x9f41908804803b 0x1ce1448a21102a 0x176c0a883f307ed 0x1eac3bb833104b6)) (q (w 0x162c2c485830e0e 0x4dc039801d0afe 0x64416f80a10956 0x14012801b000e) (w 0x2d403c401d80b2 0x49417681b280e7 0x1a5c59040798c22 0x8d431580230912))) (q (q (w 0x1c6c198832b0afe 0x1e405a80730dda 0x9400381910c22 0x8e00e8059000a) (w 0x1ce3df8a2f0e35 0xa4c16c834f004d 0x136c26e848d02a2 0x122c17880390952)) (q (w 0x1c1c39481930eee 0x2064682888b05da 0x255c12e825f00e2 0x9e05a854b0322) (w 0x13741fb81650cc9 0x97c2ed881907e6 0x1eac4ab825b04ba 0x162c2c485830e0e))))))) (q (q (q (q (q (q (w 0x12ac09b80270afe 0x740118073016a 0x6c0038191004a 0x23a00dc059000a) (w 0x9e429081790636 0x1943c6401d824a 0x9e2a285288047 0xddc01382df0e95)) (q (w 0x6c01280070dc2 0x1401280070046 0x184400e40278036 0x140138023026e) (w 0x76012801b000e 0x5b2011c28d0685 0x248c14883190b72 0x1d2c0e9896d0ec6))) (q (q (w 0x94003861105be 0xf72013c0050036 0x19c00f87631682 0x245c0ba8be50812) (w 0x12ac09b852102f2 0x1e343088027024a 0x74012800700ca 0x1c5200ec0050036)) (q (w 0xb7c3c64027817a 0x1d2c00280650073 0x94003801d004e 0x33e42ec40078036) (w 0x93c0db81c90992 0x1b405582770abe 0x143a00dc025000e 0x184442589350ace)))) (q (q (q (w 0x7cc1078218803b 0x19c3d4800b002a 0xc4c2d98311066a 0x1c13b80ab003a) (w 0x5660080248017 0xedc28481c30bf9 0x9e06f80e50846 0x18ac50a84c70016)) (q (w 0xae400a857f179e 0x1c5a086110156 0x9c5024015804a 0x2c1f884b90c52) (w 0x116c5fd83c5003a 0x184415c801b007e 0x10a42e9401b800e 0x19c03a80ad036e))) (q (q (w 0x18442d98311066a 0x1dc00e82770156 0x1c30882b901ca 0x2e00a801b0016) (w 0x2ac5a080650eed 0x6e032875e802b 0x14012800b002a 0x2e00382d7000e)) (q (w 0x5638d8d890ed1 0x17645e784c71409 0x9e16d8006803b 0x6c4d780bd0e51) (w 0x2c0028025004e 0x2c16b80068017 0x2c94426807a8017 0x1bb43c880ce80b3))))) (q (q (q (q (w 0x6f438d87bf0ed2 0x49414b8313109a 0x22414f4065826e 0x1d6245826a80e7) (w 0x74c2c4849512e1 0x1401281d300e6 0x1ce013800b000e 0x1401280270035)) (q (w 0x16409f400580e6 0xeda00dc06d06ea 0x88c1b881eb14c6 0xea405288430106) (w 0x2f942ef85ab04c6 0x12ac13b81bd0bb2 0x1c0058831026e 0x1c1598027000a))) (q (q (w 0x1e26485d8800b 0x2e25a84cb0a25 0x5c3b182090729 0x5e002805b0956) (w 0x9e2c488ff0009 0x5e0128545002d 0x192c256848d0749 0xa0406c84a300b3)) (q (w 0xa9c25e82d90bce 0xa40388ac3053e 0x74c3bd86e1002e 0x5e002805b004a) (w 0x6c3348037049d 0x1efc036846704ee 0x150c2a2854b05b6 0xb6c3bb401b804a)))) (q (q (q (w 0x36402c83fc8053 0x10c65d86f680b3 0x162c01488d500b2 0x9fc14082830676) (w 0xb644f285e70bda 0x6c41d82a71626 0x5c002802503a6 0x1b8417e82e8802f)) (q (w 0xbf4394401b8ef6 0xb6c014c7070f56 0x1402d80170036 0x10e5a78004802f) (w 0x16c0404017802e 0x944598017000a 0x1a402f4017800a 0x1ddc53982ed060a))) (q (q (w 0x5140558277024e 0x22cc00b800500b6 0x9202cc025000a 0x16400b8105017a) (w 0x16601280051166 0x5c02c812702e1 0xe400bc005004a 0x5c16b800500b6)) (q (w 0x39c4cc8d14802f 0x94013801680b3 0x2acc1e783c4802f 0x17e045874a804f) (w 0x1e34019c0330e95 0x1c600b80f080d3 0x1132039c2e30ebd 0x2e9203bc47708a2)))))) (q (q (q (q (q (w 0x31a03cc69d17c6 0x5c159407b84fe 0x1402d81450103 0x11143188aec8107) (w 0x17742be82128113 0x139c26186330b5a 0x104c089844d0952 0x28600b800508ae)) (q (w 0x228c052c0d70e69 0x8ac1f580e1147e 0x27469e40ad83ca 0x71c57383310f32) (w 0x151427b80470656 0x16bc059c005004a 0x1d343a883691296 0x1401284f70e96))) (q (q (w 0x1dec18040b582f6 0x50c05a80bb8042 0xba40238017015a 0x942a2800509ee) (w 0x105416889b4815b 0x101c13282730242 0x18dc04785ad0952 0xbb418b83150822)) (q (w 0x9bc30080a1015a 0x2b6002803f002e 0x16b42be84e1004d 0x12a426186330816) (w 0x104c00c8113089a 0x9e002801708ae 0x252c2d781890165 0x1d2c3a6875106d2)))) (q (q (q (w 0x9400284f70286 0x9c16e80bb0167 0x151401f8047015a 0x5c300802509ee) (w 0x28ea013c00505d2 0xd140888ce50256 0x28400689c30056 0x9bc30080250e96)) (q (w 0x1b6c255800505d2 0x115c0138209002e 0x9401080b8801b 0x1e7a015c00505d2) (w 0x71c0b48b47135a 0x4ac17b84b7108e 0x142c208863305ea 0xdc40a187e90b5a))) (q (q (w 0x94015874b001a 0x5c36d82e90c02 0x20400280270412 0x12642db400d8106) (w 0x6622b80190816 0x270c27789b50589 0xbb425482cd16b6 0x17e42d684110c66)) (q (w 0xdc448d87e90bee 0x2864104800d0032 0x2040418601004e 0x3dc044400d800a) (w 0x1e143b183691296 0x36243b140198efe 0x14174874b004f 0x3e417981c08057))))) (q (q (q (q (w 0x1417481430056 0x92044c4ab06e2 0x24c407c40a186ca 0xba427b80470142) (w 0xb740128545000a 0x34b412540a1802e 0x113c2d680ed175a 0x299c17984a90822)) (q (w 0x1b1401580f91386 0x104c22b80050c02 0xb7400b80a10956 0xb74059402b802e) (w 0x5c27b80190042 0x28600282e9004a 0xac05082dd0111 0x2040418017001a))) (q (q (w 0x1a6c2d6818e801b 0x71c2bf84a30bb6 0x9447f8ae7168e 0xde4010874d000a) (w 0x14174801704de 0x10e42af840306ee 0x794169402b80fe 0x118c00b84130056)) (q (w 0x12dc0c382448057 0x104429686330362 0x16042c385db0b5a 0xd2c44485110afe) (w 0x13dc2a2804b071e 0x2260028601004a 0x22436d800f0e95 0x9bc3bd86e10f0a)))) (q (q (q (w 0x157c2318403002e 0x204006802b055e 0x25409140a18106 0x4ac17b876b01da) (w 0x624413884701fa 0x1d3400286d9002e 0x1d5c3a680890042 0xac0508021022a)) (q (w 0x5c1378083055e 0x100c002808105d2 0xae006855f08c6 0x1427b804700f5) (w 0x1d8c3bd80250a8a 0x25616e874a8113 0x22603f80170112 0x13c23783c70855))) (q (q (w 0x176c2bf861f0a22 0xbcc20885ad0b5e 0x13dc30080f914ce 0xb7400280250a8a) (w 0x9bc03f8089009f 0x157c2018377002e 0x22600b838080ff 0x198a027c017009d)) (q (w 0xba40a180f905e6 0x1fc044804f05ba 0xddc201855f0056 0x20400b826f001a) (w 0x10ca006c083000a 0x16bc0d088f90696 0xda4667852b131a 0x1b843bd84650c02)))))))) (q (q (q (q (q (q (q (w 0xae00280250a96 0xac255850b0659 0x1754058823d040a 0xdc409c84650efe) (w 0xae01280850872 0xabc08d80030049 0xb24094822e8007 0x82401787090f9e)) (q (w 0x12bc00184ab003e 0x9bc04183710056 0x1a8415784650102 0x340428439002e) (w 0x2cec05b8a288007 0xc2af806d02d6 0x34232801704de 0x7e03d874a8007))) (q (q (w 0x1b843bd8005004a 0x2eac27183528057 0x1bf413a80db00b2 0x3423280830056) (w 0xae04080030ec6 0x462017c27f0f8d 0x1d2c18380e700b2 0x14ac0fb85af005e)) (q (w 0xac3c2836912d2 0x20c30084f7007e 0x1d8c370800d08ca 0x2043bf854b0006) (w 0x12015c025000a 0x1d8c370877b003e 0x164111401f804a 0xac255801f03ca)))) (q (q (q (w 0x20400b826f0106 0x7e001800d08ca 0x104c232844b089d 0x1d9418087488057) (w 0xac254899305e6 0x13dc2a280471386 0x2512015c005004a 0xbe00284af0e9a)) (q (w 0x13e01287650131 0xbc02782f30185 0x1423286010056 0x1d5c17980928057) (w 0x1e6c4fd407b895e 0x11c03d804f0a4e 0x180401284f70a8a 0x14642084047800a))) (q (q (w 0xbc02782f31812 0xac1b880470956 0xdcc255402b800a 0x19d410c81210476) (w 0x1644cc8431006a 0xac07381e501b6 0x5c1378083003e 0xe001800d08ca)) (q (w 0x22240e489470439 0x281200fc4f70a8a 0x37c1aa86bf0b82 0x1aa400f86c70686) (w 0x9409a83670696 0xd7400b826f0abe 0xc232806d1452 0x1704206402b801a))))) (q (q (q (q (w 0xd0c06f802b0346 0xd541ae801f0d8e 0x4d451483670696 0x1194001855f00da) (w 0x941378081001a 0x1d7a001c017000a 0x16c3c6400d824e 0x10c001401f800a)) (q (w 0x94039878c804b 0x5c0788025802e 0x9400b80328057 0xb8c3b640258056) (w 0xae0028003002e 0xc014cb4f0051 0x1400d8071000a 0xaa012c0250006))) (q (q (w 0x1a2015c01701e2 0x12240028017134a 0x1d8c000878504ea 0xc002802b0e96) (w 0x1b84007402b804a 0xbe00b82aa801f 0xac040800f0f1a 0x3c0558024801f)) (q (w 0xc5a7801e801f 0x3e007802f000a 0xc0028b4f00b5 0x9600b82dc803f) (w 0x1d3413f82ab1741 0x143b28017004a 0x1eaa002c01f001e 0x1d340018b3505b6)))) (q (q (q (w 0x3c00b877b05c6 0x2ac38b4003803e 0x3c3bd80050006 0x162868003803e) (w 0x21f2007c6830005 0x13b422b81ed0536 0x1a2c09884a911a2 0x23fc57d857f1906)) (q (w 0x188c2448497091e 0x4c1ce8601169e 0x5e001800f009a 0x8542ef83f31715) (w 0x5c09b826304f6 0xc0268013073a 0x115c68c8a94802f 0x2a5200fc003009a))) (q (q (w 0xc026828b0916 0x1bbc1608470804b 0x4c493814d0d8a 0x1d2c04d8003009a) (w 0x1cfc001402b8236 0xce00b802b005f 0x13400981370295 0x210c1c540358006)) (q (w 0x134009839d026e 0x941b840438006 0xcc001853d006a 0x26c200bc0170056) (w 0x19c41018425085a 0x7f429d8bb1055a 0x4c49381ed0a3e 0x1d7c08d8003009a)))))) (q (q (q (q (q (w 0x126c5024017802e 0x2d3c0184025896a 0x4dc03a402b801e 0x26c007402b8056) (w 0xae00b87110056 0x1b7c38c828f0559 0x249c0f68bb10406 0x14f4001804d0026)) (q (w 0x19bc37d40338006 0x4c49381ed00fa 0x4e00180e7009a 0xae01580170066) (w 0xac3af80130e51 0xae5328017802e 0x270c00f84810a6d 0x24436c804d043e))) (q (q (w 0xc007874b0e22 0xac3a5803d01ba 0xa00fc0170ebe 0x157400140339046) (w 0xf61ad8002806b 0xa023c1ed0005 0x156c001404f8b36 0x16e260800280b3)) (q (w 0xa034c5010005 0x148c001406d8a06 0x1ce28e800280e3 0xa03ac51b0005) (w 0xd84001407b86c6 0x2060f8800280ff 0xa041c1ef0005 0x147c001408983be)))) (q (q (q (w 0x2662c880028127 0xa050c6790005 0x1451a40ad924e 0x2d600283a68167) (w 0x239205bc8970005 0x2ddc00140b9800a 0x2f637480028177 0xa061c3d90005)) (q (w 0x1f1400140c78f2a 0x34e6128002819b 0xa06dcbfd0005 0x310c00140e399d2) (w 0x3c666d800281df 0xa07dcd1d0005 0x1ab400140fd93b2 0x41e278800281ff))) (q (q (w 0xa085c6b10005 0x174001410d989a 0x446142800280bb 0xa089cd7d0005) (w 0x1a2c00141159482 0x46e68780028233 0xa026c04d0005 0x2c0c001411d9016)) (q (w 0x48e15180028243 0xa092c86d0005 0x197c0014129922a 0x4be5ba80028257) (w 0xa098c005149d 0xaa4001407d80fa 0x4d640480028267 0xa09cc8b70005))))) (q (q (q (q (w 0x107c001413b87ce 0x5061d08002827f 0xa0a2c1d90005 0xeec001414d854a) (w 0x5460df8002829f 0xa096c12d0005 0xbac00141538d0a 0x55e348800282ab)) (q (w 0xa0acc2e10005 0x7a4001415f8b2e 0xb6016800282c3 0xa0b1c36f0005) (w 0xe0c00141698b3a 0x306060800282d7 0xa0b6c7030005 0xd7c001416f9052))) (q (q (w 0x5d637c800282e3 0xa008c0110005 0x1544001417783c6 0x5ee56d800282f3) (w 0xa0bec4810005 0x51c00141818586 0x60e1ce8002828f 0x7820c2c3570005)) (q (w 0xccc0014005800a 0x43e0878002830f 0xa0c7cb370005 0x9b40014193875a) (w 0x1ec04080928007 0x11e45be88928103 0x102c0c38389076a 0xf40bb812911ee)))) (q (q (q (w 0x12ac04081830512 0x2060098155009a 0x29607480e10149 0x5c00f802b0101) (w 0x23fc2bf8118802f 0x25b45f58712803f 0xae00b801f0392 0xac02ac0550eed)) (q (w 0x320400f402b802e 0x29cc25f813c8103 0x7c0d2827701de 0x5c0408b4f08ca) (w 0xd0c408808e81d3 0x88c303820300ce 0x12ac05680930436 0xaa033c277009a))) (q (q (w 0x320403340e981d2 0xac0748777002e 0x1d3c0ad885280cf 0x141c03d81bb0422) (w 0x60c50a81290d3e 0xe4c232804d0956 0x3a406f80ee81d3 0x5c5a78081003e)) (q (w 0x27ec3c640818056 0x19c04087770e0e 0x4dc4174067802e 0x12ac05680af0e32) (w 0x33c0e88ae90472 0x134022817112da 0x5c640801700ce 0x33e574871c8103))))))) (q (q (q (q (q (q (w 0x20436e8713001e 0xbe41b8400f802e 0x60c09b80430716 0x10e255817d009a) (w 0x3e30e8067001e 0x17f404883870ef5 0x1e6c2098b4f0916 0xcfc19e804d1002)) (q (w 0x20600787650e2e 0x724023896d0e99 0x10c0078765003e 0x5143b1400f8102) (w 0x206090802a8087 0x1d5c54a809106d9 0x25b4023804d0282 0x1d22000c1c90002))) (q (q (w 0x11c0e4800117d6 0x416d82e88003 0xac093802b0102 0xae063814e8003) (w 0x1e3406184b500c9 0x53c01587290042 0x132c1b8402b86ee 0x81c290814b0186)) (q (w 0x4dc25581590752 0x5c000802b009a 0x843c68253001e 0x40078729002e) (w 0xae0bd81928003 0xac3d540018002 0xba2000c00f0002 0x324069400f94ca)))) (q (q (q (w 0x206532878c80cb 0x53c03a806506e1 0x2f42bb89ab009a 0x12ac00f811d02da) (w 0x8404082090276 0x400780170002 0x5e0a0816c801f 0x1d32007c001001e)) (q (w 0x7e00787ab005e 0x7c0108a650ef5 0x5c00787170002 0x374000400f8002) (w 0x9fc5d04001801e 0x1d9400080130e9a 0x3040bc400f80ce 0x2a52007c00f0002))) (q (q (w 0x2b441783711a76 0x1340a580010182 0x3c24581370956 0x4bc05340018056) (w 0x3e13b816914e6 0x17c42fc80691ac5 0x2134003808e8027 0x5e6c284a6800f)) (q (w 0x132c1898ab908f9 0x9dc5a780170016 0xd40b18459019a 0xc3c1d184d28017) (w 0x5e34e8ce5061a 0x5c07582770175 0x2c22c8163007a 0x5e02381388017))))) (q (q (q (q (w 0x3cc0b180e1031e 0x2e00584590826 0x1d7c06a818b14f9 0x122422c84130e52) (w 0x116407e401f819a 0x2c00f8035021e 0x3dc42482be8017 0x2e2c3ab874907e6)) (q (w 0x401e818b166a 0x7242bf8070803f 0x1c4413f829f0c4e 0xf424a801f0e26) (w 0x6ac0468b22803f 0x247405d83370dde 0xc3c0a8803d04ee 0x40258b35169e))) (q (q (w 0x2d3c13e8b228057 0x2ec0158719052a 0x12c00f8277123a 0x54401e80350016) (w 0x2a43bb400b8002 0x2c394875f1b12 0x17e44ac82ac8017 0x11c0a880170be2)) (q (w 0x5aa005c0c10016 0x5e233803d006a 0x177a005c00b02f9 0x12a40cf884d14be) (w 0xa8200fc4e909e6 0x1aa015cac30caa 0x2f3c009402f822e 0x50402782b900ea)))) (q (q (q (w 0xf400580350097 0x36c01b8b508017 0x1dc009840d0bfa 0x58c22c849d094a) (w 0xf40a08413019a 0x136014876c806f 0x23c15882570bbd 0x223c0cd821b0246)) (q (w 0x25b406581c91956 0x1ddc116882108b6 0x413b800b169e 0x136026876d00b2) (w 0x9dc2f083d10561 0x2c02c804f016e 0x13602680658002 0x17405685f9126d))) (q (q (w 0x33443ab80790dde 0x2c01f875f0ea2 0x402c82770236 0xa602680ab0052) (w 0x17603681db00e5 0x2dc0c080030095 0x134001c14100b2 0x12a400440298052)) (q (w 0x263af8711158e 0x44401981570811 0x16c005805902c2 0x1c5c06c82388067) (w 0x12545748ac31342 0x240228055166a 0x2da2019c0330052 0x15fc1e680110952)))))) (q (q (q (q (q (w 0x12544bf86270bfe 0xa401980090152 0xef426382588013 0x2c02c8277066e) (w 0x13244c340118002 0x16413b8011077a 0x2401480010016 0x1c2004c0090156)) (q (w 0x194004401181a6 0xb3a001c0090006 0x1d7c30086330952 0xa60ba82588013) (w 0x16c43e85ad0011 0x49c02c800b007e 0x22409a40098002 0x21f44dc84528067))) (q (q (w 0x284c075857f017e 0x115c20984d711fe 0x2400786230912 0x164093875f0c02) (w 0x1d5c000800b007e 0x101c0b340098006 0x35408888210542 0x282007c00b0e36)) (q (w 0xd2c1f9838500a2 0x12e2a481070222 0x3e0008003001e 0x2c007804b0f6d) (w 0xcda007c0010012 0x58405585d90052 0x3c014c1a500b2 0x4001805b04e2)))) (q (q (q (w 0x11bc0b28652801f 0x17642d686330c6a 0x23fc57d83cb0afe 0xb92025c6010c46) (w 0x136000830b0132 0x1c6c3c886ed0b09 0x122463a801e80cb 0x12c311833d0676)) (q (w 0x180400580650a92 0x134016401f8002 0x115c00f402d8016 0xc09380550006) (w 0xc02c8277005a 0x12a004c00f0012 0x1e6c3f0805904ee 0x3c00181270012))) (q (q (w 0x26001800f0062 0x5d403781030091 0x1764203800100f6 0x164083811102c2) (w 0x9c402d80030016 0x252c2f582a0801f 0x4389876901aa 0xa64318829c803f)) (q (w 0x1c443a4836915da 0x12e000800b0ea2 0x20845d081cb07f9 0x163457d827f12da) (w 0x18cc25b801f11fe 0x23fc2bf85d90b5a 0x2c300804b008a 0x33c44b5401f824e))))) (q (q (q (q (w 0x3dc2a4836904fe 0x1d7c08281e70eee 0x16413b802d003e 0x400181270016) (w 0xb606a802a803f 0x26007801f0011 0x4138805b0051 0xc004800f8062)) (q (w 0x2c01f85ee8013 0xbb40ee401f8002 0x3dc5768299154e 0x1d2400f875706d2) (w 0x9dc0b48025005e 0x1d44388854900b2 0x400180090016 0x144c2f88072803f))) (q (q (w 0x101c2d98007099a 0x16c02c811102c2 0x52003c0030012 0x126449540158016) (w 0x5d432d8c5f18f6 0x32c06883690c96 0x7440e587170e42 0x25b46c488210392)) (q (w 0x1412012c0010a92 0xa9c2f5828103a2 0x367406a83690542 0x9438987650ede) (w 0x17bc0008549008a 0x7c005803f002a 0x2402c8169000e 0x18400082770006)))) (q (q (q (w 0x28a003c0090006 0x1a004c5eb137e 0x2001c003001e 0xb5c00140079552) (w 0x7e40b282fe8007 0x2bbc576844500ae 0xf3c158400b81ee 0x3fc088810704de)) (q (w 0x1f32007c00100b2 0x26c01080450ef6 0x1dfa00ac0030c3a 0x7e00187510042) (w 0xc1748015001d 0x2aec2e08012801f 0xfc02d816100e6 0x115c0a3805902fa))) (q (q (w 0x9a00ac0010826 0x54012c09b0042 0xc174800f0c3a 0xd2c0288c96802b) (w 0x4013c1070142 0x540a180250053 0x5f400f85490c3a 0x400182e9001e)) (q (w 0x1d7c010878c801f 0xc02140158006 0x941f080f8804b 0xc174800f002a) (w 0xba40078015024e 0x21c024400f8006 0x1fc0ba85d90812 0x41c0b0826f01fe))))))))) (q (q (q (q (q (q (w 0x402c805b0222 0x1b84067874a805f 0x87a018c0030ef6 0xc4010874d0db2) (w 0x11600182e9005e 0x50c64b8bff109d 0x1cc1a184f504a2 0x9bc02e834b00f6)) (q (w 0xfc02d810702c2 0x1640be801f0a92 0x4d2024c0030002 0x284c2618acf031e) (w 0xb3c22b84d704a2 0xc0be803f0826 0x348c016404b8002 0x1224025814306d2))) (q (q (w 0x1d2c47f89a50b1a 0x12402c877b0dc2 0xc000817d003e 0x1bac0c78032805b) (w 0x115c1288a130986 0x5f401f8413059e 0x3d2019c00100b2 0x50c423825f13a2)) (q (w 0x2bec310858d0066 0x270c5bc874d0db2 0x3c024802d0042 0x1140be801f0c02) (w 0x7e001800105d2 0x54093801b0e95 0x6e00182e9003e 0x47a016c0210309)))) (q (q (q (w 0x1bbc06580af0202 0x1c4252808302e6 0xbdc01d810d0026 0x211c0d9825d04be) (w 0xdc20981530bfa 0x65c0a082af0872 0xba4010802d0122 0x16b407840338006)) (q (w 0xcc412d825f0f86 0x13741e083f31506 0xb401981430962 0x65c027800f00b2) (w 0x6c01086d90e9a 0xba400f8015024e 0x2d3c01c800f8006 0x242c3bb401b8006))) (q (q (w 0x228c3bb401f8226 0x97440c805305da 0x1efc08f895701da 0x7c06580a502ee) (w 0xb7c00181970f56 0x2d3c00d8059005e 0x6e001800f05d2 0x13d408984d70031)) (q (w 0x15fc0718073014a 0x11c4d288ff0912 0x29200cc0010006 0x6200fc113033a) (w 0x5f400782e900b2 0xc00d81270f1a 0xb616e800e8033 0xbcc17b87650f01))))) (q (q (q (q (w 0x62441383311456 0x34c052846d0226 0x15fc2c6807101c6 0x64174802d11fe) (w 0x3c0998059008e 0x24c43bb402d8006 0xb400f800305d2 0x49c007804700b2)) (q (w 0xc00c801b02fa 0xc59a8094801f 0x17bc2a985d88033 0x13d40c0878d0032) (w 0x1cc01f877f0816 0x3c07f81570216 0x58402c805b0e2a 0x66001800104de))) (q (q (w 0x121c15b84270b4d 0x1dfc0a487630a92 0x34c3608113007e 0x195c052803d00f6) (w 0x12a40718071029a 0x189c563857f0b1a 0x11c2f385ff0c06 0x12544bf8ae90266)) (q (w 0xc02c877b0062 0x27c012401b8002 0x6c3c6801f816e 0xc00f401b8006) (w 0x6400d8714803f 0x2a00cc003001e 0x41b485490dc2 0x24150400b8006)))) (q (q (q (w 0xdfa004c00101aa 0x243a58003008e 0x17bc3c2800b0ec6 0x640be803f0efe) (w 0x40018715001e 0x2e00a87288013 0x5600085490051 0x1c4400280ff0e35)) (q (w 0x2451786d10e2e 0xf401a80708033 0x64155800a8037 0x18c00a87568033) (w 0x64007817d0ea2 0xa600180090042 0x18c2a480270e41 0x64007817d0e36))) (q (q (w 0x6600180010052 0x222c301825f0211 0x25fc574833109be 0x1c5c3688711000a) (w 0x640c88495145e 0x129400e40058012 0x96c0598059016e 0x240078021108e)) (q (w 0x131c0af8206803b 0x13c05b84a516fe 0x2c00e800f00b2 0x840064005800a) (w 0x2e0028009020a 0xda42d684a9000d 0x1d5c10b850f0a26 0x18c0b482ed0a92)))))) (q (q (q (q (q (w 0x1640be88270ea2 0x3c010884704b6 0xc0008009000a 0x189c06c8660800b) (w 0x1e56186231342 0xac25180d9186d 0x2b9c57d8007092e 0x1c5c36887111586)) (q (w 0x1600c800b000a 0x25c40c400b85ba 0x6c06b81250c52 0x140238151006a) (w 0x41bb8009145e 0x11c04882ac801b 0x1dda00cc009000a 0x6406b8053044e))) (q (q (w 0x1efc4ab825b04ba 0x16400681910f56 0x240058005145e 0x13c5e78010801b) (w 0x11c02c8133001a 0x338c002400d800a 0xcbc00d4011801a 0x199200cc005008e)) (q (w 0x97412f83f5106e 0xcc426f88190c06 0x6438d897f15d2 0x1b4438b8191092a) (w 0x460048011001a 0x140998b7f016d 0x3600680110e52 0x85c20584c50a25)))) (q (q (q (w 0x1402c813302d2 0x209c176833104b6 0x340048189001e 0x125c31140118006) (w 0x634143866505ce 0x2bec1d881b902fe 0x10200cc00115ce 0x1c4c0028009008e)) (q (w 0x1c6c2f787210032 0x3c005817d007e 0x3408286d10e2e 0x1600080090022) (w 0x2d4480815d0791 0x25fc31386030292 0x1cd42fc846d092a 0x17403d80731406))) (q (q (w 0x41c0b081570216 0x152402c877b00b6 0xc000812b0efe 0x12540034009800a) (w 0x1dec370874b0012 0xf0c06240078006 0x274120888b107e 0x206419884df0c06)) (q (w 0x12540c88ae912fe 0x22c0024009800e 0x8d4445400b8006 0x25fc4ab85e7053e) (w 0x187400380090016 0x4095877e800f 0x12004c003000a 0x24a006c00300be))))) (q (q (q (q (w 0x1640c7816f0046 0x1403e813f008e 0x1c007c0e70002 0x116c6cc4007800a) (w 0x1fc00980150fc2 0x164083816100e6 0xfc00380c70f7e 0x40028003002e)) (q (w 0x16b45a540118556 0x942528207010a 0x1642a4801f0172 0x243c680b70256) (w 0xc0028001000e 0x21466883248013 0x15244ab83230eee 0x1c1c3d5812b0f7e))) (q (q (w 0x4400480070ebe 0xcc2000c0050002 0x12240c8805909d6 0x24000804f016e) (w 0x34a000c005001e 0x11940b5816102ea 0x29a2003c0050002 0x11940ba813501a6)) (q (w 0x2600280010726 0x2dc405889a504f9 0x214c2448c810ec6 0x1e3404480830e6a) (w 0xc002800108ca 0x2602c80088023 0x46001874b0022 0x1d2c00885d519b9)))) (q (q (q (w 0x10a008c0050006 0x2a2c06981ff0162 0x1cd404481150726 0x119425082fb01f6) (w 0x4e00280030002 0x4400985d50085 0x56a001c0050006 0x1ddc05882690b76)) (q (w 0x1224069896d1352 0x3447b84310866 0x1c0e480890106 0xe4c23280590012) (w 0x409380050002 0x1bbc02d805c800f 0x1ca004c00b0262 0x1884153857f0392))) (q (q (w 0x63c06582a10bce 0x16400380df01ca 0x4b46b5400b800a 0x37c065800b138a) (w 0x3940048005000e 0x14003800301be 0x140078001024e 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h56 h58 h59 h60 h64 h84 h92 h93 h94 h106 h120 h122 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470950 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u84 Z945 84),(R u120 Z2053 120),(R u57 Z3106 57)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1244 57),(R u101 Z2317 101),Z3501⟩,⟨Z519,(R Z1579 u29 29),(R u121 Z2519 121),Z3928⟩,⟨(R u14 Z762 14),(R (R Z1842 u44 44) u164 164),Z2758,Z4068⟩⟩,⟨⟨(R u1 Z38 1),(R (R u84 Z1021 84) u92 92),(R u106 Z2148 106),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z365 71),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u106 Z2367 106),Z3665⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1598,(R Z2592 u122 122),Z3952⟩,⟨Z801,(R u37 Z1879 37),(R u120 Z2793 120),Z4090⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1137 7),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u65 Z418 65),Z1384,Z2408,Z3820⟩,⟨Z599,(R u37 (R u1 Z1678 1) 37),(R Z2646 u123 123),Z4011⟩,⟨(R u65 Z853 65),(R u37 Z1907 37),(R u120 Z2841 120),Z4113⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1205 u20 20) u56 56),Z2258,Z3359⟩,⟨(R u106 Z476 106),(R u94 (R u93 Z1535 93) 94),Z2463,Z3909⟩,⟨(R u7 Z722 7),(R u106 Z1755 106),Z2700,Z4033⟩,⟨Z897,Z1958,(R (R u120 Z2911 120) u128 128),Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u84 Z952 84),Z2059,(R u57 Z3117 57)⟩,⟨(R u71 Z322 71),(R u121 Z1265 121),Z2329,Z3547⟩,⟨Z525,(R u93 Z1583 93),(R u121 Z2532 121),Z3936⟩,⟨(R u14 Z770 14),Z1848,Z2771,Z4073⟩⟩,⟨⟨(R u1 Z45 1),Z1062,(R u106 Z2156 106),(R u94 Z3204 94)⟩,⟨(R u71 Z369 71),(R u94 Z1320 94),Z2382,Z3690⟩,⟨Z574,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2613,Z3958⟩,⟨(R Z805 u78 78),(R u101 Z1889 101),Z2798,Z4094⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1149 7),Z2207,Z3318⟩,⟨Z436,(R (R Z1391 u92 92) u123 123),Z2414,Z3825⟩,⟨(R u93 Z644 93),(R u101 (R u65 Z1704 65) 101),(R u60 Z2655 60),Z4017⟩,⟨Z864,(R u37 Z1911 37),(R u120 Z2886 120),Z4119⟩⟩,⟨⟨Z185,(R u120 (R u84 Z1215 84) 120),Z2267,Z3385⟩,⟨(R u106 Z486 106),(R u94 Z1544 94),(R Z2482 u128 128),Z3913⟩,⟨(R u71 Z736 71),Z1773,(R u37 Z2712 37),Z4038⟩,⟨(R u84 Z903 84),(R u37 (R u7 Z1974 7) 37),(R u57 Z2926 57),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u84 Z997 84),(R Z2086 u42 42),(R u121 (R u93 Z3138 93) 121)⟩,⟨Z334,(R u121 (R u93 Z1274 93) 121),Z2343,Z3610⟩,⟨Z535,Z1588,(R (R Z2562 u58 58) u178 178),Z3942⟩,⟨(R u14 Z774 14),Z1866,(R u120 Z2780 120),Z4079⟩⟩,⟨⟨(R u65 Z66 65),Z1080,(R (R u106 Z2166 106) u122 122),Z3231⟩,⟨(R u1 Z389 1),Z1352,Z2388,Z3752⟩,⟨Z583,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z4002⟩,⟨(R u1 Z814 1),(R u101 Z1895 101),Z2824,Z4102⟩⟩,⟨⟨Z141,(R u71 Z1167 71),(R Z2220 u123 123),Z3323⟩,⟨(R u14 Z446 14),(R u94 (R u93 Z1476 93) 94),Z2430,Z3895⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R Z1734 u42 42),(R u84 Z2677 84),Z4022⟩,⟨Z881,(R u101 Z1933 101),(R u120 Z2895 120),Z4123⟩⟩,⟨⟨(R u14 Z267 14),(R u120 Z1223 120),(R u37 Z2281 37),Z3420⟩,⟨Z497,Z1559,(R Z2486 u128 128),Z3918⟩,⟨(R u71 Z745 71),Z1813,(R u101 Z2734 101),Z4043⟩,⟨Z910,(R u101 (R u71 Z2000 71) 101),(R u121 Z2939 121),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u84 Z1017 84) u92 92),(R u121 Z2102 121),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u7 Z342 7),(R u121 (R u93 Z1280 93) 121),(R u106 Z2356 106),Z3644⟩,⟨Z545,(R u93 Z1592 93),Z2586,Z3947⟩,⟨Z778,Z1870,Z2786,Z4084⟩⟩,⟨⟨(R u65 Z70 65),(R u94 Z1119 94),Z2170,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z401 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2395,Z3757⟩,⟨(R Z595 u92 92),Z1659,(R Z2641 u123 123),Z4006⟩,⟨(R Z833 u145 145),(R u101 Z1901 101),(R u120 Z2834 120),Z4107⟩⟩,⟨⟨(R Z164 u20 20),(R u71 Z1175 71),(R u106 Z2251 106),Z3351⟩,⟨(R u14 Z457 14),(R u94 (R u93 Z1528 93) 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3903⟩,⟨(R u7 Z710 7),Z1751,(R u120 Z2685 120),Z4027⟩,⟨(R Z887 u20 20),(R u101 Z1938 101),(R (R u120 Z2907 120) u128 128),Z4131⟩⟩,⟨⟨(R u7 Z303 7),(R u120 (R u84 Z1227 84) 120),(R u101 Z2310 101),Z3430⟩,⟨Z509,Z1571,(R u57 Z2493 57),Z3924⟩,⟨(R u71 Z751 71),Z1819,(R u101 Z2742 101),Z4049⟩,⟨Z935,Z2029,(R u121 Z2943 121),Z935⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u84 Z947 84),(R u120 Z2054 120),(R u57 Z3110 57)⟩,⟨(R u71 Z319 71),(R u57 Z1245 57),(R u101 Z2320 101),Z3505⟩,⟨Z520,(R u93 Z1580 93),(R u121 Z2523 121),Z3929⟩,⟨Z764,(R (R Z1843 u44 44) u164 164),Z2760,Z4069⟩⟩,⟨⟨(R u1 Z39 1),(R (R u84 Z1022 84) u92 92),(R u106 Z2150 106),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z366 71),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2369,Z3666⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1606,(R Z2593 u122 122),Z3953⟩,⟨Z802,(R u37 Z1880 37),(R u120 Z2794 120),Z4091⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1139 7),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u65 Z421 65),(R Z1388 u92 92),Z2409,Z3821⟩,⟨(R (R Z625 u5 5) u29 29),(R u101 (R u65 Z1692 65) 101),Z2647,Z4012⟩,⟨(R u65 Z854 65),(R u37 Z1908 37),Z2843,Z4116⟩⟩,⟨⟨Z182,(R u84 Z1209 84),(R u106 Z2260 106),Z3372⟩,⟨Z480,(R u94 Z1537 94),Z2465,Z3910⟩,⟨(R u7 Z723 7),(R u106 Z1758 106),(R u37 Z2703 37),Z4035⟩,⟨Z899,(R u37 (R u7 Z1962 7) 37),(R u57 Z2923 57),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z954,Z2064,(R u121 Z3132 121)⟩,⟨(R u71 Z327 71),(R u121 (R u93 Z1268 93) 121),Z2332,Z3550⟩,⟨Z526,Z1584,Z2537,Z3937⟩,⟨(R u14 Z771 14),Z1849,Z2772,Z4074⟩⟩,⟨⟨(R u65 Z63 65),(R u93 Z1067 93),(R u106 Z2158 106),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u71 Z370 71),(R u94 Z1331 94),Z2383,Z3694⟩,⟨Z576,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3959⟩,⟨(R Z806 u78 78),(R u101 Z1890 101),Z2804,Z4099⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1161 71),Z2214,Z3319⟩,⟨Z440,(R (R Z1392 u92 92) u123 123),Z2415,Z3854⟩,⟨(R (R Z647 u69 69) u78 78),Z1712,(R u60 Z2661 60),Z4019⟩,⟨Z869,(R u37 Z1913 37),(R u120 Z2888 120),Z4120⟩⟩,⟨⟨(R u84 Z186 84),(R u120 Z1217 120),(R Z2274 u124 124),Z3386⟩,⟨(R Z487 u78 78),(R u94 (R Z1552 u78 78) 94),Z2483,Z3914⟩,⟨(R u71 Z739 71),Z1787,(R u37 Z2714 37),Z4039⟩,⟨(R u84 Z904 84),(R u101 (R u71 Z1988 71) 101),(R u57 Z2927 57),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u84 Z999 84),(R u121 (R u106 Z2093 106) 121),(R u121 Z3142 121)⟩,⟨(R u7 Z339 7),(R u121 Z1276 121),(R u14 Z2344 14),Z3613⟩,⟨Z538,Z1589,(R (R Z2563 u58 58) u178 178),Z3943⟩,⟨Z775,Z1867,(R u120 Z2781 120),Z4080⟩⟩,⟨⟨(R u65 Z67 65),Z1088,(R (R u106 Z2167 106) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z392 1),Z1355,Z2389,Z3753⟩,⟨Z587,(R u94 Z1634 94),(R (R Z2620 u59 59) u179 179),Z4003⟩,⟨(R u1 Z821 1),(R u101 Z1896 101),(R Z2829 u56 56),Z4103⟩⟩,⟨⟨Z156,(R u71 Z1171 71),(R Z2221 u123 123),Z3324⟩,⟨(R u14 Z451 14),(R u94 (R u93 Z1478 93) 94),Z2432,Z3896⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R Z1737 u42 42),(R u120 Z2679 120),Z4023⟩,⟨Z882,(R u101 Z1934 101),(R u120 Z2897 120),Z4128⟩⟩,⟨⟨(R Z270 u5 5),(R u120 Z1224 120),(R u37 Z2284 37),Z3424⟩,⟨Z499,Z1560,(R Z2487 u128 128),Z3919⟩,⟨(R u71 Z746 71),Z1814,(R u101 Z2736 101),Z4044⟩,⟨Z915,Z2011,(R u121 Z2940 121),Z4160⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u84 Z1018 84) u92 92),(R u121 Z2106 121),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u7 Z343 7),Z1288,Z2358,Z3645⟩,⟨Z546,(R u93 Z1594 93),(R Z2588 u122 122),Z3948⟩,⟨Z790,(R u37 Z1873 37),(R u120 Z2790 120),Z4087⟩⟩,⟨⟨(R u65 Z71 65),Z1125,Z2183,Z3257⟩,⟨(R u1 Z402 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2401,Z3810⟩,⟨(R Z596 u92 92),(R u37 (R u1 Z1666 1) 37),(R Z2642 u123 123),Z4007⟩,⟨(R u65 Z840 65),(R u101 (R Z1904 u69 69) 101),(R u120 Z2836 120),Z4108⟩⟩,⟨⟨Z178,Z1182,(R u106 Z2253 106),Z3352⟩,⟨(R Z464 u42 42),(R u94 (R u93 Z1530 93) 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3904⟩,⟨(R u7 Z713 7),(R u106 Z1752 106),(R u120 (R u84 Z2686 84) 120),Z4028⟩,⟨(R u84 Z891 84),(R u101 Z1939 101),(R u120 Z2908 120),Z4140⟩⟩,⟨⟨(R u7 Z306 7),(R u120 Z1228 120),(R u101 Z2311 101),Z3446⟩,⟨Z512,Z1572,(R u57 Z2499 57),Z3925⟩,⟨Z758,Z1822,(R u101 Z2745 101),Z4065⟩,⟨(R Z938 u20 20),(R Z2034 u56 56),(R u121 Z2944 121),(R Z938 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u84 Z948 84),(R u120 Z2056 120),(R u57 Z3111 57)⟩,⟨(R u71 Z320 71),(R u57 Z1250 57),(R u101 Z2322 101),Z3506⟩,⟨Z522,(R u93 Z1581 93),(R u121 Z2525 121),Z3930⟩,⟨Z768,(R (R Z1844 u44 44) u164 164),Z2762,Z4071⟩⟩,⟨⟨(R u1 Z43 1),(R u93 Z1054 93),(R u106 Z2152 106),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z367 71),(R (R (R Z1313 u30 30) u58 58) u154 154),(R u106 Z2372 106),Z3670⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1614,Z2594,Z3954⟩,⟨Z803,(R u37 Z1885 37),(R u120 Z2795 120),Z4092⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1146 7),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3263 u123 123)⟩,⟨(R u65 Z424 65),(R (R Z1389 u92 92) u123 123),Z2411,Z3823⟩,⟨(R u93 Z637 93),(R u101 (R u65 Z1698 65) 101),(R u60 Z2649 60),Z4015⟩,⟨(R u65 Z856 65),(R u37 Z1909 37),Z2847,Z4117⟩⟩,⟨⟨(R u84 Z183 84),(R u120 Z1212 120),(R u106 Z2262 106),Z3382⟩,⟨(R u106 Z481 106),(R u94 Z1539 94),Z2468,Z3911⟩,⟨(R u7 Z725 7),Z1761,(R u37 Z2706 37),Z4036⟩,⟨(R u84 Z901 84),(R u37 (R u7 Z1971 7) 37),(R u57 Z2924 57),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z958,(R u57 Z2076 57),(R u121 Z3136 121)⟩,⟨(R u71 Z330 71),(R u121 Z1270 121),(R u14 Z2333 14),Z3551⟩,⟨Z529,Z1585,Z2541,Z3938⟩,⟨(R u14 Z772 14),Z1855,Z2773,Z4077⟩⟩,⟨⟨(R u65 Z64 65),(R Z1072 u69 69),(R u106 Z2161 106),Z3211⟩,⟨Z386,(R (R Z1338 u92 92) u122 122),Z2385,Z3696⟩,⟨Z577,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3999⟩,⟨(R Z808 u78 78),(R u101 Z1891 101),Z2806,Z4100⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1163 71),(R Z2217 u123 123),Z3321⟩,⟨(R u14 Z441 14),(R Z1393 u123 123),Z2418,Z3866⟩,⟨(R u14 Z665 14),Z1724,(R u120 Z2674 120),Z4020⟩,⟨Z871,(R Z1931 u166 166),(R u120 Z2889 120),Z4121⟩⟩,⟨⟨(R u84 Z187 84),(R u84 Z1220 84),Z2276,Z3388⟩,⟨Z493,Z1553,(R Z2484 u128 128),Z3915⟩,⟨(R u71 Z740 71),Z1788,(R u101 Z2729 101),Z4040⟩,⟨(R u84 Z905 84),(R u101 (R u71 Z1997 71) 101),(R u57 Z2928 57),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u84 Z1000 84),(R u121 (R u106 Z2096 106) 121),(R u121 Z3143 121)⟩,⟨(R u7 Z340 7),(R u121 Z1277 121),(R u14 Z2345 14),Z3632⟩,⟨Z540,(R u93 Z1590 93),(R (R Z2565 u58 58) u178 178),Z3945⟩,⟨Z776,Z1868,(R u120 Z2783 120),Z4082⟩⟩,⟨⟨(R u65 Z68 65),Z1089,(R (R u106 Z2168 106) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z395 1),Z1358,Z2392,Z3754⟩,⟨(R Z593 u92 92),(R u94 Z1635 94),Z2632,Z4004⟩,⟨(R u1 Z825 1),(R u101 Z1898 101),(R Z2830 u56 56),Z4104⟩⟩,⟨⟨Z159,(R u71 Z1172 71),(R Z2222 u123 123),Z3327⟩,⟨(R u14 Z452 14),(R u93 Z1499 93),Z2434,Z3901⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R u106 Z1749 106),(R u120 (R u84 Z2680 84) 120),Z4024⟩,⟨Z883,(R u101 Z1936 101),(R u120 Z2901 120),Z4129⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u84 Z1225 84),(R u101 Z2304 101),Z3425⟩,⟨Z500,Z1562,Z2488,Z3920⟩,⟨(R u71 Z748 71),Z1817,(R u101 Z2738 101),Z4045⟩,⟨Z917,Z2022,(R u121 Z2941 121),Z4161⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z1019 84),(R u121 Z2109 121),Z3158⟩,⟨(R u7 Z344 7),Z1296,(R u106 Z2361 106),Z3661⟩,⟨Z548,(R u93 Z1595 93),(R Z2589 u122 122),Z3949⟩,⟨Z791,(R u37 Z1874 37),(R u120 Z2791 120),Z4088⟩⟩,⟨⟨Z87,Z1129,Z2185,(R (R Z3258 u123 123) u128 128)⟩,⟨(R u1 Z405 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2404,Z3813⟩,⟨(R Z597 u92 92),(R u37 (R u1 Z1672 1) 37),(R Z2644 u123 123),Z4009⟩,⟨(R u65 Z849 65),Z1905,(R u120 Z2837 120),Z4109⟩⟩,⟨⟨(R u84 Z179 84),Z1184,Z2254,Z3353⟩,⟨Z469,(R u94 (R u93 Z1531 93) 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3905⟩,⟨(R u7 Z714 7),(R u106 Z1753 106),(R u84 Z2689 84),Z4029⟩,⟨(R u84 Z892 84),(R u101 Z1940 101),(R (R u120 Z2909 120) u128 128),Z4141⟩⟩,⟨⟨(R u7 Z315 7),Z1235,(R u101 Z2313 101),Z3488⟩,⟨Z514,(R Z1574 u29 29),(R u57 Z2503 57),Z3926⟩,⟨(R u14 Z759 14),Z1831,Z2748,Z4066⟩,⟨(R Z940 u20 20),(R Z2035 u56 56),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z940 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u84 Z950 84),(R u120 Z2057 120),(R u57 Z3116 57)⟩,⟨(R u71 Z321 71),(R u57 Z1251 57),Z2325,Z3545⟩,⟨Z523,(R u93 Z1582 93),(R u121 Z2529 121),Z3935⟩,⟨(R u14 Z769 14),Z1845,Z2770,Z4072⟩⟩,⟨⟨(R u1 Z44 1),(R u93 Z1058 93),(R u106 Z2154 106),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z368 71),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2379 u78 78),Z3689⟩,⟨Z573,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2607,Z3955⟩,⟨Z804,(R u37 (R Z1888 u5 5) 37),Z2796,Z4093⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1148 7),Z2201,Z3317⟩,⟨(R u65 Z430 65),(R (R Z1390 u92 92) u123 123),Z2412,Z3824⟩,⟨(R u93 Z641 93),(R u101 (R u65 Z1703 65) 101),Z2650,Z4016⟩,⟨Z859,(R u37 Z1910 37),Z2858,Z4118⟩⟩,⟨⟨(R u84 Z184 84),(R u84 Z1213 84),(R u106 Z2264 106),Z3384⟩,⟨(R u106 Z482 106),(R u94 Z1541 94),Z2470,Z3912⟩,⟨(R u71 Z733 71),Z1765,(R u37 Z2708 37),Z4037⟩,⟨(R u84 Z902 84),(R u37 (R u7 Z1973 7) 37),(R u57 Z2925 57),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z969,(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1271 121),(R u14 Z2339 14),Z3608⟩,⟨Z531,Z1586,Z2548,Z3941⟩,⟨(R u14 Z773 14),Z1865,(R Z2776 u56 56),Z4078⟩⟩,⟨⟨(R u65 Z65 65),Z1076,(R (R u106 Z2164 106) u122 122),Z3226⟩,⟨Z387,Z1341,Z2386,Z3701⟩,⟨Z581,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z4000⟩,⟨Z811,(R u101 Z1892 101),Z2817,Z4101⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1165 71),(R Z2219 u123 123),Z3322⟩,⟨Z443,(R u94 (R u93 Z1475 93) 94),Z2420,Z3868⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1728,Z2676,Z4021⟩,⟨Z873,(R u101 Z1932 101),(R u120 Z2892 120),Z4122⟩⟩,⟨⟨Z189,(R u120 (R u84 Z1221 84) 120),(R u37 Z2278 37),Z3390⟩,⟨Z496,Z1558,(R Z2485 u128 128),Z3916⟩,⟨(R u71 Z742 71),Z1799,(R u101 Z2732 101),Z4042⟩,⟨(R u84 Z906 84),(R u101 (R u71 Z1999 71) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1002 84),(R u121 (R u106 Z2100 106) 121),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u7 Z341 7),(R u121 (R u93 Z1279 93) 121),(R u14 Z2349 14),Z3635⟩,⟨Z541,(R u93 Z1591 93),(R (R Z2566 u58 58) u178 178),Z3946⟩,⟨Z777,Z1869,Z2784,Z4083⟩⟩,⟨⟨(R u65 Z69 65),Z1092,(R (R u106 Z2169 106) u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z396 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2394,Z3756⟩,⟨Z594,(R (R Z1657 u92 92) u128 128),Z2639,Z4005⟩,⟨(R u1 Z827 1),(R u101 Z1899 101),(R u120 Z2833 120),Z4106⟩⟩,⟨⟨(R Z162 u20 20),(R u71 Z1174 71),(R u106 Z2250 106),Z3328⟩,⟨Z454,(R u94 (R u93 Z1527 93) 94),Z2435,Z3902⟩,⟨Z705,Z1750,(R u84 Z2683 84),Z4026⟩,⟨Z884,(R u101 Z1937 101),(R (R u120 Z2906 120) u128 128),Z4130⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u120 (R u84 Z1226 84) 120),(R u101 Z2307 101),Z3427⟩,⟨Z503,Z1563,(R u57 Z2490 57),Z3923⟩,⟨(R u71 Z749 71),Z1818,(R u101 Z2740 101),Z4048⟩,⟨Z932,Z2026,(R u121 Z2942 121),Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u84 Z1020 84) u92 92),(R u106 Z2145 106),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z362 71),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u106 Z2366 106),Z3663⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1597,(R Z2591 u122 122),Z3950⟩,⟨Z794,(R u37 Z1876 37),(R u120 Z2792 120),Z4089⟩⟩,⟨⟨Z88,(R u7 Z1135 7),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3259 u123 123) u128 128)⟩,⟨(R u65 Z415 65),Z1378,Z2406,Z3818⟩,⟨(R Z598 u92 92),(R u37 (R u1 Z1677 1) 37),(R Z2645 u123 123),Z4010⟩,⟨(R u65 Z851 65),(R u37 Z1906 37),(R u120 Z2839 120),Z4112⟩⟩,⟨⟨Z180,Z1196,Z2256,Z3357⟩,⟨(R u106 Z470 106),(R u94 (R u93 Z1533 93) 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3906⟩,⟨(R u7 Z719 7),Z1754,(R u120 (R u84 Z2692 84) 120),Z4032⟩,⟨(R u84 Z894 84),Z1957,(R (R u120 Z2910 120) u128 128),Z4142⟩⟩,⟨⟨(R u7 Z316 7),(R u57 Z1239 57),(R u101 Z2316 101),Z3500⟩,⟨Z515,(R Z1577 u29 29),(R u121 Z2516 121),Z3927⟩,⟨(R u14 Z761 14),(R (R Z1839 u44 44) u164 164),Z2753,Z4067⟩,⟨(R u84 Z944 84),(R u120 Z2051 120),Z3105,(R u84 Z944 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
