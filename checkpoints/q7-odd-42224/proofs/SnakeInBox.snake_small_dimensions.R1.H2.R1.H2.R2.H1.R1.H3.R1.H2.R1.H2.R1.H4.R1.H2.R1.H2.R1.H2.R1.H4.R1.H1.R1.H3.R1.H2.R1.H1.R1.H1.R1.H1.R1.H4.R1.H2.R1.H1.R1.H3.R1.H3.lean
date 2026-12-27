import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2296213 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 138551351017536) (lf 286725) (lf 286725)) (lf 1400875) (lf 123709085556937) (lf 132507192107217)) (node (lf 5436088337) (lf 132503030800529) (lf 136903762026649) (lf 3293443)) (node (lf 7969714099905612644488) (lf 4362592287) (lf 140202833862815) (lf 3211631)) (node (lf 864779649745617040) (lf 40136872591368) (lf 1117024664621220008) (lf 11274838056))) (node (node (node (lf 581639) (lf 126457259802696) (lf 581639) (lf 581639)) (lf 130303739125901) (lf 6107619411) (lf 16712007896)) (node (lf 3025491222364862709779) (lf 101716973625493) (lf 14967087323) (lf 3277079)) (node (lf 761883) (lf 140200686117023) (lf 123710025212113) (lf 12080701492)) (node (lf 1351717) (lf 745539) (lf 7584194637) (lf 13423181896))) (node (node (node (lf 92919001391241) (lf 16912449615) (lf 92919001391241) (lf 92919001391241)) (lf 16040468655) (lf 118761551593620) (lf 2072701)) (node (lf 5704687637) (lf 136902151184565) (lf 8389402717) (lf 3309873)) (node (lf 10805829787) (lf 869299194036617376) (lf 7315431461) (lf 15033491552)) (node (lf 2751782947) (lf 7315628109) (lf 62129856929895) (lf 13893009460))) (node (node (node (lf 1187975) (lf 139652339056726) (lf 1187975) (lf 1187975)) (lf 11215908654132681310224) (lf 122060220711062) (lf 69827176415294)) (node (lf 118208171548823) (lf 104466155389082) (lf 53332690034775) (lf 3244363)) (node (lf 4362346521) (lf 14228750533) (lf 15503777959) (lf 10201096216)) (node (lf 26940786663433) (lf 909391) (lf 140203907735727) (lf 123157785346106)))) (node (node (node (node (lf 1335431) (lf 14227767363) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 132505178579089) (lf 1085498367919587536)) (node (lf 11879456909) (lf 434227) (lf 136903761928345) (lf 3211529)) (node (lf 7969822190145161560200) (lf 4228341807) (lf 9371954918371161129118) (lf 3342703)) (node (lf 1008911880453030032) (lf 128107668906183) (lf 7449960491) (lf 116559507521576))) (node (node (node (lf 1630343) (lf 139651399532616) (lf 1630343) (lf 1630343)) (lf 1062946280693907596) (lf 51132995625029) (lf 136904768684216)) (node (lf 46730922074131) (lf 101167217803412) (lf 1810525) (lf 3309861)) (node (lf 761877) (lf 1144019321196232862) (lf 123709890961617) (lf 12886007872)) (node (lf 29139809902597) (lf 1794253) (lf 139104396091627) (lf 14362706006))) (node (node (node (lf 756688309946753158) (lf 117661971955796) (lf 756688309946753158) (lf 756688309946753158)) (lf 12819226791) (lf 47834326425623) (lf 16980476124)) (node (lf 14228324501) (lf 106115288604825) (lf 8389369933) (lf 3277119)) (node (lf 12819095707) (lf 680003) (lf 7248314404) (lf 16107233392)) (node (lf 3154436131) (lf 15906513101) (lf 62129856897071) (lf 126455917625396))) (node (node (node (lf 1302663) (lf 138553498501216) (lf 1302663) (lf 1302663)) (lf 106114751783085) (lf 119311441764505) (lf 17114710206)) (node (lf 13745439023113) (lf 483381) (lf 53332690001951) (lf 3178833)) (node (lf 6510092321) (lf 98531217785703672605851654) (lf 132506789404841) (lf 116558433779736)) (node (lf 26391030841352) (lf 1958095) (lf 9372026984762365821102) (lf 138550948364346)))) (node (node (node (node (lf 4630585349) (lf 16107044931) (lf 4630585349) (lf 4630585349)) (lf 102816082649251) (lf 132506252353681) (lf 1085498367650955440)) (node (lf 14026940553) (lf 417827) (lf 9150593986187843141784) (lf 3162383)) (node (lf 10404369013426501148690) (lf 69823216705567) (lf 53332689952801) (lf 3309947)) (node (lf 3422904355) (lf 7969930299079227113608) (lf 15906726059) (lf 131952670539816))) (node (node (node (lf 40134925950981) (lf 14362992726) (lf 40134925950981) (lf 40134925950981)) (lf 3288719399) (lf 50583239802900) (lf 8389615707)) (node (lf 1677893637) (lf 4228177943) (lf 68725718605909) (lf 3309863)) (node (lf 4228128799) (lf 35738289045536) (lf 1013431976714764448) (lf 1695751)) (node (lf 10773132748219717271556) (lf 1925339) (lf 139104396091565) (lf 16644407416))) (node (node (node (lf 1207006482650996740) (lf 136353669906516) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1450033) (lf 47834259308566) (lf 16980476124)) (node (lf 1677910035) (lf 864792845361676440) (lf 123709890928845) (lf 3195205)) (node (lf 1318945) (lf 5704851525) (lf 7382818854) (lf 16912539772)) (node (lf 127004935774371) (lf 15906611405) (lf 69826438291503) (lf 139650057355316))) (node (node (node (lf 1695919) (lf 138553901154406) (lf 1695919) (lf 1695919)) (lf 106114751766697) (lf 136903762043081) (lf 3162371)) (node (lf 13745371906056) (lf 8389140533) (lf 69825364418591) (lf 3277139)) (node (lf 53330676293649) (lf 1035941177416278150) (lf 136905372803273) (lf 131951596797976)) (node (lf 128105521160359) (lf 62128917192781) (lf 62129856946225) (lf 12885549120)))) (node (node (node (node (lf 1105927) (lf 13893173320) (lf 1105927) (lf 1105927)) (lf 1053944579064422562) (lf 8855446076609906966672) (lf 679987)) (node (lf 7674638256168252833928) (lf 1482805) (lf 6376087635) (lf 3293455)) (node (lf 2214813717) (lf 106115691405487) (lf 53332622934048) (lf 11275395112)) (node (lf 1351843) (lf 8560262142083443753096) (lf 7584194667) (lf 12081004596))) (node (node (node (lf 40134926082057) (lf 15436734566) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 121510599237781) (lf 8523833403)) (node (lf 46730922074117) (lf 4161060886) (lf 68725987057749) (lf 3309867)) (node (lf 4228112407) (lf 869299194036617376) (lf 1925351) (lf 14228185172)) (node (lf 99517413531813) (lf 6241787981) (lf 1135039063399415980) (lf 105565196386356))) (node (node (node (lf 385041) (lf 126458199326806) (lf 385041) (lf 385041)) (lf 35737416572945) (lf 999917878962077846) (lf 69827243532351)) (node (lf 2080563219) (lf 12752216234) (lf 1008927827197329612) (lf 3227975)) (node (lf 35736342749209) (lf 5704818693) (lf 15638257863) (lf 11543969816)) (node (lf 1035923583015338118) (lf 1695823) (lf 140203907735787) (lf 12482895930))) (node (node (node (lf 2214731785) (lf 139654083887216) (lf 2214731785) (lf 2214731785)) (lf 132504104607917) (lf 136904298930389) (lf 3227907)) (node (lf 101715094446217) (lf 1564735) (lf 123710025195735) (lf 3277151)) (node (lf 106113677861009) (lf 40136939708425) (lf 1117024664621465800) (lf 11544100904)) (node (lf 8560081976655523119240) (lf 62128917192721) (lf 62129789829168) (lf 123158187999296))))) (node (node (node (node (node (lf 286739) (lf 139650862661696) (lf 286739) (lf 286739)) (lf 1342104577880973346) (lf 132505178579145) (lf 132507192107185)) (node (lf 5436219409) (lf 132504104607889) (lf 136904298930377) (lf 3326211)) (node (lf 7969822190145161576596) (lf 8523358271) (lf 140202699612375) (lf 3260783)) (node (lf 1008894837821472912) (lf 43985364631560) (lf 1925227) (lf 109962437656616))) (node (node (node (lf 1122439) (lf 131954818023496) (lf 1122439) (lf 1122439)) (lf 130304007577765) (lf 5839151123) (lf 16712007864)) (node (lf 1220629) (lf 101167217803412) (lf 14832853147) (lf 3326231)) (node (lf 2214764557) (lf 140200551866543) (lf 123710025212065) (lf 12482723847)) (node (lf 29139809902627) (lf 876635) (lf 68727060930637) (lf 1409103))) (node (node (node (lf 110511187435657) (lf 16913129596) (lf 110511187435657) (lf 110511187435657)) (lf 11745452199) (lf 120960574849172) (lf 68727732019293)) (node (lf 46732801122309) (lf 101716973658265) (lf 68725718556749) (lf 3326257)) (node (lf 12819112095) (lf 106115221553312) (lf 884804) (lf 15435874311)) (node (lf 56627600613411) (lf 3984911095072614285324) (lf 69826572574827) (lf 116560312827956))) (node (node (node (lf 1302673) (lf 126458870415456) (lf 1302673) (lf 1302673)) (lf 11216124826914795094032) (lf 123709622509781) (lf 69826371108926)) (node (lf 86871620378758) (lf 4362559541) (lf 69825498701915) (lf 3260747)) (node (lf 6509830169) (lf 1630279) (lf 1071984270166769830) (lf 109961363914776)) (node (lf 26940786647049) (lf 1712335) (lf 140203773485287) (lf 126456320278586)))) (node (node (node (node (lf 1327238) (lf 14362001475) (lf 1327238) (lf 1327238)) (lf 102815948431523) (lf 132506252353737) (lf 1085498367919587504)) (node (lf 14026940557) (lf 3557187619) (lf 9150593986187843240136) (lf 3227913)) (node (lf 1269787) (lf 4228341791) (lf 9371950412022486253726) (lf 3252619)) (node (lf 1335331) (lf 128107132035269) (lf 549499634927362090) (lf 117659019165736))) (node (node (node (lf 1122313) (lf 14227767375) (lf 1122313) (lf 1122313)) (lf 1062944631225090188) (lf 46734814781461) (lf 136904768684216)) (node (lf 3556941843) (lf 12148048020) (lf 53332555817045) (lf 3326245)) (node (lf 414348759649124364) (lf 1581121) (lf 123709890961569) (lf 1105987)) (node (lf 3557105701) (lf 1925325) (lf 132507057873069) (lf 15033794656))) (node (node (node (lf 900803498022609030) (lf 123159530176596) (lf 900803498022609030) (lf 900803498022609030)) (lf 16040452263) (lf 52232641372183) (lf 2072812)) (node (lf 14228553877) (lf 136902151184553) (lf 123709890978005) (lf 3326271)) (node (lf 14966579355) (lf 1613893) (lf 1892455) (lf 16643981319)) (node (lf 6912532515) (lf 14832738501) (lf 69826572574767) (lf 131953475846196))) (node (node (node (lf 1433735) (lf 139653010145376) (lf 1433735) (lf 1433735)) (lf 132503030849709) (lf 123709622509769) (lf 17114579134)) (node (lf 18143619768329) (lf 8389091381) (lf 69825498701855) (lf 3211601)) (node (lf 35736342700049) (lf 98531217821735768159698950) (lf 136904835915977) (lf 117657945423896)) (node (lf 26391030824968) (lf 1712209) (lf 9372022478413690945710) (lf 139650460008506)))) (node (node (node (node (lf 2483200005) (lf 16643981379) (lf 2483200005) (lf 2483200005)) (lf 129205167055019) (lf 8855446076609906966728) (lf 1085497268139327664)) (node (lf 11879587985) (lf 417811) (lf 9150593986187708924056) (lf 3211535)) (node (lf 120409073901723) (lf 8523341871) (lf 53332555735073) (lf 10200743943)) (node (lf 225203073663139875) (lf 8560226109437932765320) (lf 16040943787) (lf 136350717116456))) (node (node (node (lf 22541666230281) (lf 15033172047) (lf 22541666230281) (lf 22541666230281)) (lf 4228259887) (lf 46734747664404) (lf 8389615675)) (node (lf 3556974613) (lf 4161159206) (lf 6241869909) (lf 3326247)) (node (lf 6375612447) (lf 106115691389105) (lf 1013431976714698912) (lf 1105999)) (node (lf 95119098552483) (lf 128657491869900) (lf 132507057627309) (lf 16912842876))) (node (node (node (lf 112711552868493) (lf 138552693194836) (lf 112711552868493) (lf 112711552868493)) (lf 35737416622121) (lf 51682885550102) (lf 2089087)) (node (lf 47830433718291) (lf 1116994424494424216) (lf 139103322218709) (lf 3227973)) (node (lf 2214846489) (lf 46734143692805) (lf 6912786470) (lf 17046683655)) (node (lf 127005338443943) (lf 14832738445) (lf 110620845065368920025317422) (lf 105565599039546))) (node (node (node (lf 927837191354318982) (lf 139653412798566) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318390276241) (lf 119311441666201) (lf 3187075)) (node (lf 17593863946248) (lf 1024065) (lf 105784551419033653416149022) (lf 3342675)) (node (lf 106113677910169) (lf 1035945575865442438) (lf 136905372803241) (lf 136349643374616)) (node (lf 101716168319113) (lf 53331750395921) (lf 62129856716849) (lf 13893107776)))) (node (node (node (node (lf 73735) (lf 116561655005256) (lf 73735) (lf 73735)) (lf 97318390292645) (lf 5839167571) (lf 8187953202)) (node (lf 1543675923) (lf 3557187621) (lf 8255168603) (lf 3326223)) (node (lf 270363) (lf 106115691405471) (lf 53332622835744) (lf 1409031)) (node (lf 11476983971) (lf 630851) (lf 68727060930667) (lf 12483657786))) (node (node (node (lf 79790579942186610048679940) (lf 16107044943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449468967) (lf 120960776315076) (lf 8255266875)) (node (lf 46732801155093) (lf 34088216215574) (lf 6510321749) (lf 3178801)) (node (lf 6375596055) (lf 106115624272048) (lf 1892515) (lf 14362001415)) (node (lf 98967322140834) (lf 7315529805) (lf 1080994218401956012) (lf 12080144436))) (node (node (node (lf 253959) (lf 131955757547606) (lf 253959) (lf 253959)) (lf 62126769446953) (lf 122060287959190) (lf 69826438225983)) (node (lf 5838659603) (lf 12752216218) (lf 1135030266232520908) (lf 3342663)) (node (lf 53328528793625) (lf 97926090784102505085681668) (lf 15638257831) (lf 98966247473176)) (node (lf 1384489) (lf 663631) (lf 132507192090799) (lf 13893058618))) (node (node (node (lf 3288473609) (lf 138555109113976) (lf 3288473609) (lf 3288473609)) (lf 132503030833297) (lf 123709622493337) (lf 3252619)) (node (lf 119307280490633) (lf 4362592315) (lf 140202833862875) (lf 3318163)) (node (lf 123705863905425) (lf 44535120453641) (lf 1117024664621465768) (lf 98967321215016)) (node (lf 8560118005452542083208) (lf 101553310987325458780586000) (lf 62129789599792) (lf 126456722931776))))) (node (node (node (node (node (lf 548883) (lf 13422362691) (lf 548883) (lf 548883)) (lf 1342130966965370923) (lf 132506252353741) (lf 132507191877809)) (node (lf 9731940489) (lf 8855234388183685070992) (lf 123709622395033) (lf 3350935)) (node (lf 7969822186296669536392) (lf 69823350956079) (lf 140202699579551) (lf 3285391)) (node (lf 1008911880453079192) (lf 43985364615176) (lf 7449976939) (lf 11274936360))) (node (node (node (lf 1237127) (lf 136352864600136) (lf 1237127) (lf 1237127)) (lf 792728653582860428) (lf 102157552558725185994768402) (lf 16711876792)) (node (lf 1677893651) (lf 12349513892) (lf 14967070875) (lf 3195163)) (node (lf 270357) (lf 140200551866527) (lf 123710025179297) (lf 12483354682)) (node (lf 2751766563) (lf 12175328519692063703106) (lf 8389501005) (lf 1695916))) (node (node (node (lf 110512261177481) (lf 17046683727) (lf 110512261177481) (lf 110512261177481)) (lf 12819226795) (lf 1761367) (lf 8389615709)) (node (lf 117110136316053) (lf 136901614280873) (lf 6241820749) (lf 3195197)) (node (lf 14966595743) (lf 565315) (lf 884772) (lf 15436144742)) (node (lf 3154452519) (lf 14027432133) (lf 62129856929839) (lf 117659824472116))) (node (node (node (lf 1433745) (lf 131956428636256) (lf 1433745) (lf 1433745)) (lf 11216124835161333678096) (lf 119311441764553) (lf 572024230268092478)) (node (lf 117658348609670) (lf 532539) (lf 53332690034719) (lf 3293515)) (node (lf 4362346513) (lf 56630687899719) (lf 136905372803303) (lf 10201194520)) (node (lf 26391030841380) (lf 1695943) (lf 140203773452463) (lf 131953878499386)))) (node (node (node (node (lf 1409359877) (lf 15033172035) (lf 1409359877) (lf 1409359877)) (lf 129204227498147) (lf 123709085524113) (lf 8892402629997261095088)) (node (lf 10805715081) (lf 3557187603) (lf 8265118743802991411352) (lf 3326217)) (node (lf 3959644179) (lf 8523341883) (lf 1843297) (lf 3187075)) (node (lf 2617548835) (lf 128107668906181) (lf 16040960235) (lf 123156577386536))) (node (node (node (lf 22541666164741) (lf 14228774996) (lf 22541666164741) (lf 22541666164741)) (lf 1062946280693858444) (lf 51132995510293) (lf 8523849851)) (node (lf 5704425491) (lf 4228276247) (lf 68725987057755) (lf 3211559)) (node (lf 1302559) (lf 4362592289) (lf 1013431976714764496) (lf 13422362631)) (node (lf 2751766533) (lf 1794255) (lf 139104127639725) (lf 15436447846))) (node (node (node (lf 900812294115631238) (lf 126458065109076) (lf 900812294115631238) (lf 900812294115631238)) (lf 16040583343) (lf 51682885648454) (lf 2072796)) (node (lf 1237015) (lf 136902151184537) (lf 139103322218715) (lf 3350935)) (node (lf 14966579351) (lf 46734412161093) (lf 61029808136231) (lf 16644104312)) (node (lf 6912598055) (lf 15906480325) (lf 69826438324327) (lf 136351522422836))) (node (node (node (lf 1433759) (lf 131956831289446) (lf 1433759) (lf 1433759)) (lf 106114751783081) (lf 136904298930391) (lf 140203706269886)) (node (lf 18143619751945) (lf 1024059) (lf 69825364451415) (lf 3342673)) (node (lf 53328528744465) (lf 127008023060679) (lf 136904835915945) (lf 123155503644696)) (node (lf 128104447402149) (lf 53331750395977) (lf 1974385) (lf 12885450816)))) (node (node (node (node (lf 4630683653) (lf 16912449603) (lf 4630683653) (lf 4630683653)) (lf 129205167022243) (lf 8265082710607389065360) (lf 1007699)) (node (lf 14027071633) (lf 3959840803) (lf 1794139) (lf 3244303)) (node (lf 12483543195) (lf 8523341855) (lf 53332622934096) (lf 10201653272)) (node (lf 11208532131) (lf 8560262138234951729288) (lf 1925291) (lf 138549740404776))) (node (node (node (lf 40133852274697) (lf 15034081376) (lf 40133852274697) (lf 40133852274697)) (lf 7449485359) (lf 414377900465750036) (lf 8523833451)) (node (lf 5704458261) (lf 4161159190) (lf 8389369947) (lf 3195179)) (node (lf 2080595991) (lf 106115691389089) (lf 1013431976446263456) (lf 1695879)) (node (lf 99517145063587) (lf 1679437) (lf 139104127393965) (lf 17047060606))) (node (node (node (lf 13691388045) (lf 139652204838996) (lf 13691388045) (lf 13691388045)) (lf 62125695688745) (lf 122610110881991) (lf 69827243663455)) (node (lf 2080579607) (lf 1116998273120665752) (lf 139103322218701) (lf 3342661)) (node (lf 4362346527) (lf 4899512325) (lf 60480052314150) (lf 17046757502)) (node (lf 783718705347707014) (lf 15906480269) (lf 110621361578709332567638062) (lf 12482797626))) (node (node (node (lf 1187857) (lf 136355548954736) (lf 1187857) (lf 1187857)) (lf 132503030833321) (lf 136903762043033) (lf 3195139)) (node (lf 17593863929864) (lf 1024053) (lf 105785658228184424664121374) (lf 3211615)) (node (lf 123705863954585) (lf 1646665) (lf 132506789159081) (lf 138548666662936)) (node (lf 6789194545579406164104) (lf 62128917192777) (lf 62129722499121) (lf 116561118134336)))) (node (node (node (node (lf 188423) (lf 117661166649416) (lf 188423) (lf 188423)) (lf 130304007577771) (lf 6107603027) (lf 2039929)) (node (lf 1812127763) (lf 3557072917) (lf 6376087579) (lf 3211543)) (node (lf 6241394715) (lf 140200686117051) (lf 53332488618016) (lf 1409159)) (node (lf 1368227) (lf 745549) (lf 8389501035) (lf 12886310976))) (node (node (node (lf 79791760533807327459983364) (lf 16107823216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449600047) (lf 990910679573102740) (lf 8255135803)) (node (lf 3556941829) (lf 106115288703145) (lf 68725987057741) (lf 3211569)) (node (lf 6375858207) (lf 106115624272032) (lf 1925283) (lf 14362402902)) (node (lf 98967590576290) (lf 6241755205) (lf 1135039063399170220) (lf 109963242962996))) (node (node (node (lf 385055) (lf 136353804124246) (lf 385055) (lf 385055)) (lf 62125695639569) (lf 118761685827734) (lf 69827176546398)) (node (lf 5838725143) (lf 104466155389082) (lf 1135028616763703500) (lf 3162443)) (node (lf 53330676293663) (lf 117111747322053) (lf 131407277777095) (lf 102264782405656)) (node (lf 26940786663461) (lf 647239) (lf 140203907735783) (lf 116560715481146))) (node (node (node (lf 5435957257) (lf 139654620758136) (lf 5435957257) (lf 5435957257)) (lf 106114751733905) (lf 136903762026697) (lf 3260675)) (node (lf 119309428007061) (lf 69823350956091) (lf 140202833862871) (lf 3342687)) (node (lf 123708011454617) (lf 44535120437257) (lf 1080992019110232232) (lf 102265856147496)) (node (lf 8560118009301034123400) (lf 101553901283135817486237712) (lf 62129655382064) (lf 131954281152576))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1695811) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218878664867) (lf 123709085556881) (lf 132506789224625)) (node (lf 10805715085) (lf 8855301943827497287824) (lf 136904298930329) (lf 3178761)) (node (lf 7969822190145161576584) (lf 69823350956063) (lf 8265145767599913156766) (lf 3309935)) (node (lf 1008911880453079184) (lf 128106595147973) (lf 8255299691) (lf 13892911144))) (node (node (node (lf 1368199) (lf 138551887888456) (lf 1368199) (lf 1368199)) (lf 1062946280693907620) (lf 1744981) (lf 136904768684216)) (node (lf 29138736029715) (lf 12349513876) (lf 122060556427418) (lf 3277083)) (node (lf 761889) (lf 1144019871287591070) (lf 123710025113761) (lf 12885426183)) (node (lf 3557072931) (lf 1695949) (lf 13429788193594314408012) (lf 14228488276))) (node (node (node (lf 110512261243017) (lf 17047347326) (lf 110512261243017) (lf 110512261243017)) (lf 16040452267) (lf 52232641470535) (lf 68727664902236)) (node (lf 12080840853) (lf 136901614280857) (lf 8389369941) (lf 3309885)) (node (lf 10671579287) (lf 581699) (lf 557092) (lf 16107044871)) (node (lf 6912548903) (lf 14832771277) (lf 69826572574823) (lf 123157382692916))) (node (node (node (lf 1695889) (lf 136354475212896) (lf 1695889) (lf 1695889)) (lf 97318524526761) (lf 136903762043093) (lf 17114710238)) (node (lf 1253401) (lf 8389140539) (lf 69825498701911) (lf 3342667)) (node (lf 6509830161) (lf 98530627489893313900199942) (lf 132506789404873) (lf 13892780056)) (node (lf 22542538801160) (lf 1827023) (lf 8855513644349823500462) (lf 136351925076026)))) (node (node (node (node (lf 2483101701) (lf 15435874371) (lf 2483101701) (lf 2483101701)) (lf 129205167038635) (lf 132505178546321) (lf 1085498367919390896)) (node (lf 11879456905) (lf 483379) (lf 9150593986187843240088) (lf 3195149)) (node (lf 6107389979) (lf 69823216705583) (lf 53332690051153) (lf 3219847)) (node (lf 3422871587) (lf 8560262142083443769540) (lf 1941739) (lf 126455112319016))) (node (node (node (lf 40133852209157) (lf 14362001487) (lf 40133852209157) (lf 40133852209157)) (lf 1433647) (lf 50583239802948) (lf 8389615723)) (node (lf 46732801122323) (lf 3422871575) (lf 6510321755) (lf 3227943)) (node (lf 2214846487) (lf 4362477601) (lf 8302034753247350751392) (lf 13422878792)) (node (lf 3557072901) (lf 1925327) (lf 139104396091597) (lf 16107536496))) (node (node (node (lf 900812294652502150) (lf 131955623329876) (lf 900812294652502150) (lf 900812294652502150)) (lf 8781505959783715651750) (lf 51682885648406) (lf 16980476124)) (node (lf 17044108140563) (lf 136901614182553) (lf 139103053766869) (lf 3178821)) (node (lf 14966841503) (lf 5167980613) (lf 7382818886) (lf 16912449543)) (node (lf 88859811084653856798556166) (lf 13758931085) (lf 69826438324271) (lf 138550545711156))) (node (node (node (lf 1695903) (lf 136354877866086) (lf 1695903) (lf 1695903)) (lf 132504104607919) (lf 123709622509721) (lf 140203706269886)) (node (lf 17593863946260) (lf 532533) (lf 69825364451359) (lf 3227987)) (node (lf 53330676293657) (lf 963883583378350214) (lf 128108608430249) (lf 126454038577176)) (node (lf 101716705222823) (lf 62127843418185) (lf 62129856946257) (lf 109964048269376)))) (node (node (node (node (lf 4630814725) (lf 17046683715) (lf 4630814725) (lf 4630814725)) (lf 1053937981860438178) (lf 8855378520966094717072) (lf 1007667)) (node (lf 14027202705) (lf 3959840787) (lf 6376104027) (lf 3260687)) (node (lf 14631026843) (lf 96114251527134608856825886) (lf 436900847076114464) (lf 11274616839)) (node (lf 11476967587) (lf 8560262142083443769480) (lf 1941613) (lf 139649252048936))) (node (node (node (lf 40134926016521) (lf 15435874383) (lf 40134926016521) (lf 40134926016521)) (lf 4228243499) (lf 50583239688212) (lf 8523833435)) (node (lf 29138736029701) (lf 3355754518) (lf 53332555767885) (lf 3244331)) (node (lf 6375596059) (lf 106115288670369) (lf 1013430876934635680) (lf 14227767303)) (node (lf 99517413499043) (lf 5436448837) (lf 1135039063399416012) (lf 102266661453876))) (node (node (node (lf 253969) (lf 123159664394326) (lf 253969) (lf 253969)) (lf 62126769446959) (lf 122060287959238) (lf 69827243663423)) (node (lf 5838675991) (lf 1531963) (lf 139103053717709) (lf 3211591)) (node (lf 6509830175) (lf 5704884293) (lf 16040927463) (lf 92369177608216)) (node (lf 1035923583082487942) (lf 8707854109071898083468) (lf 132507192090855) (lf 109963645616186))) (node (node (node (lf 1140957193) (lf 138554572243056) (lf 1140957193) (lf 1140957193)) (lf 106114751766673) (lf 123709622493385) (lf 3219847)) (node (lf 88520954912905) (lf 1423205656265441332) (lf 105785658223678075989245982) (lf 3244383)) (node (lf 123708011454623) (lf 44535120453701) (lf 136904835670185) (lf 139648178307096)) (node (lf 8560118009301034123428) (lf 53331750363153) (lf 62129789829200) (lf 117660629778496)))) (node (node (node (node (lf 319495) (lf 123158724870216) (lf 319495) (lf 319495)) (lf 130303739125925) (lf 5704933395) (lf 136904835801273)) (node (lf 5570224147) (lf 29140413874196) (lf 4501428942933745877018) (lf 3227927)) (node (lf 221205) (lf 140200686117039) (lf 123710025212121) (lf 12080021511)) (node (lf 1400995) (lf 876621) (lf 8389533805) (lf 1409091))) (node (node (node (lf 79791760605864921497911300) (lf 16644694136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819243183) (lf 120960776315028) (lf 114248139091603012690067514)) (node (lf 5704425477) (lf 106115288703129) (lf 6510321741) (lf 3244337)) (node (lf 3468267126628559306774) (lf 106115624206496) (lf 15705358498) (lf 15033171975)) (node (lf 1368103) (lf 7315497029) (lf 1957999) (lf 12080242740))) (node (node (node (lf 9961593105864873607174) (lf 138552827412566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446929) (lf 999917878962077846) (lf 69827176546366)) (node (lf 84023517438318590189256710) (lf 12550750362) (lf 1826911) (lf 3195211)) (node (lf 2214797329) (lf 13691846853) (lf 16040911047) (lf 105563317338136)) (node (lf 22542605918217) (lf 778319) (lf 132507192058031) (lf 117660227125306))) (node (node (node (lf 3288604689) (lf 139654889193596) (lf 3288604689) (lf 3288604689)) (lf 132504104607913) (lf 119311307448473) (lf 3285391)) (node (lf 6789122479188201341064) (lf 4362592303) (lf 123710025162911) (lf 3309933)) (node (lf 123708011454609) (lf 43985364631620) (lf 1117020816129196200) (lf 105564391079976)) (node (lf 8560118009301034107016) (lf 101553901350691461298487312) (lf 132507192107241) (lf 136352327729216))))))
set_option maxRecDepth 524288 in
private def p2296213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfa41f2856295271d140054a918c22184c1e8858d07652a3e2df865e951b128422b4a8b87960f1c1c74a8987d20f9c3c388390cda0be44eb4a87804e00a42b14a8589fa115a541c4a107652a060608a0c928b09f44a24a7f8756228a53ec3e907c6184253dc31d068129e630a842e94ef106c2284a7587ea17f2539c0cd08b529c6012802908c129be392807294db033426f845a94d7164c10b4a6986a2151a533c1b304160892532c42109c21132531c62d0cc119c63868671000d1b4e38586d294c308c42fc4a5f81ae03c252ec04703f91a2e385868a853b0a742a24a5b81ae113a52cc5af0c91295e138833a8097023407b804a8c5715cc3154a55857a0a8a529c2f11005294617988028dcf1b9c1d24a4f835607aa526c57112bd25de4bb87ea94970b2c3154a4985120ada523c465087d291626784a694870fdc1c14a41814603d251fc0bb01e928f61a88432947712e42184a398ae228de2418628946b18542184a3381aa034433d4a318356253a517c3510a85281e01c8a06945b0a7c30c84309457137c2304a2988da1892513c1c30aa5289606b82b494470d942a94a2184ee09a4039489f84c2227c02f4a1f82c6147250ec5bf0c1d1a4e349805e94370d942a74a19859a22da50bc2cf116d28562b58620942712243124a1180be1ba438686908cef03d407780330ced283e1608622941b106c2184a0b857a0a92504c0b513d9281e1fa8384940b0fd428e46e18dc20e92501c25b140300e40f549ff883610ba4fec3d3045927ee0b780ee93f303044fbc4bb13e527d61a8893293e70d4421b49f1859a27be23a862493db058c4f5c03901e927a6243862493cf02ec21946e38aea184a33fc3a50cfe1b8a4f2c0cd12ad278e0df85528cef0a3c06880d5000e19d433b869300be27860e283090565277e0e3855293bb00e407849db841e08aa468c17511a127661fa838293af071c15949d5803a007c15b49d3838e07924e8c1c703cd273e2678442939b128c08b46c98d2e1c1436449cb828a024c03949c98a76002a4e3c28304de01ca4e2c31f0cd1270e2d489c18b5e0eca36ec36d08ad19ce33986dd074926fe2e384e70cc526f6387867493770b6c252866e8313171c4454185830a018c0c449b980f601e419849b78b0a150a4dac14b094a14224d9c41b089d26c61c0807d06fd26be30b8660931f09c44c749ad861a0ad24d5c17d068526a610582d8934f09240fe49a58b8e17da4d1c5970ca126861b68460933f0324153499d859615dc311499b8372032415549998dbe0e9248cc7291231265e16182a6932b0c8c1928072932713f43354991861a200a4c7c1b303e9263610582de92930c644a4498b89ce1982465c8cb05b125d60a082db05be050c4ba4989895219324c3c32305b124f6167893c930b15c431049838e72246244bc577112d260620584850a6d25fe18f832100e506560fe819503fd25f6178877492f7082c1134979866225de17c82da92eb09140394973891225c6166862492df0f2c1b0496d836e0aaa4b5c1b7054925a62cb8967895219224b2c2750b62184a4b1c1b904ea07fa4b0c3cd079619224afc4830c4125762ee866892b716c43244959801e00442a3495786da11724a8c9511271255615e88db8e2a236a4a9c47d0c4d25461cb839506ba10624a7c289053d25360be8487020d252e112822707aa01524a4c31b00e508fe11f814300e5251e1f183e5072d25161368072928706d41524941863a0b6a48cc899123124fe18e866a927b122449dc5770c4d24e61cb8395078a0d8249bc17d020124d606581009267106c21949318b62192a352c70f0d4924be3a4800a925b1ca444c492b8e9a002a494c27103720af40fa4927924e09c413a87fc924f1e7413f87ae924b1c840054923895210ea490c71d0015247e25d84368d6b1c3c35a491d8592246e13881f492330b0c152491785860b243dc4915857e0a92489c4890c55244616782c30f99243e16782c90ffd243639c882d00e5242e394800a92131c94005490784fe182a482c27f03f9240e15f82c30efd240616382c30f2523fe244847310b923f613f861091f70b1c31248f98296045a47bc3cb06bd23d6233862491e7002c478c199054923be186866091db017c1d2869311d71c3c36f48e98762136a473c2f911cb137c33548e389a610fa470c4810c4d237e06282a691bb12ec0b4851891b7226415248d985b2067c00548d7828e038a46ac4e70a31234e2cb864a91a305ec03948cf859a188a466c05f007e1a4438686869197082c00548c98952191a34dc6db0d0b017c342869a918f130428c419b83360762462c279067d230e0bb817f00e523063c188bf859622ba45ec0a3054d22ee2b988b0917308b41148197043122de2408624916b104429948b3857a0cea458c2c50c4522be2b986228cf7001c02f86750e1e1a4a33cc0070cf619e2456c4cf09ae0eca455c461019a0ad2454c0a30555229e1ab88a5800e0e9433c870b0dc1228e1d884dc8d07001c34286829143017c131889f8d221c3435d489d83720a9244dc5e10cd122660da800a912f0b1431348958fae1f74449c351085d22460cb800a911f1a4c446c6770cea0704003488b838e1542444c0d708a117260e685c90aa1221e06e84e90602221622786190569220e1f884bf0a39220625784e10a31) (ReplayFast.packedGroup 6 0x19825f4c3e107be19725f3c3490c352f9631c84eb17852e762fe85f907e22e72187c639061e0a5e2e5865e852b2f9430c8295052e10cc1ac867497cb2f8c5efcbcb17be151a5f1c1a5035a2c6c33a4be1979615245efc3570dc92f76326879497b71e1c1d94bd9871e02440244bd78b421b825eac1af0a8d2f4e0ee854697a31ecc0db8b22979f171c32e4bcd8a3617cc3314bcb8b3215125e4c41d095610c25e3c5fb0a22198a5e2c5c30b3217e25e1c3110cc12f0629d892a977f1fcc1d94bbd88362eaa5ddc01d003603c25a5cb4b01dd0c1e18283070d012ee61fe86730dd10ffe1ff86830dd92ede3e083b2976b16342f34b6d96da1e825d9c35107092ec612d8baf82de0cc25d6c3f50bf52eae05a8ba9897610c25d3c63913152e964d1854497470d2c2a34ba1895612dc3734b9f87ee0fb45c64b9d8b861b925cdc36306fd2e662e3865e972f1a0436c8368972b15c45bd4b9381760a7a5c8c1ab14d12e3e4788b22971b138c27588ec971700cc0b680f4971303d4077803314652e1e01681e6970b107c06880a093831e944e087ae9707107c2184b8185c61fa25bfc46d0c412df62b58b7b88e218825bcc87116ef14ec5914b7580be2dce38385d296e31dbc29d899896df0d4c1c24b6d92d61c2a5b5c96b125d2da64b5874096cf25ac39c4b65819a26b25b1c3f111d92d8626f836308b12d7e2b2862296bb06841524b5b86e214ec3794b59834222a25a6c30d051e2d344d64b5792d626625aac2e50fd12d4e42f8471104d2d464b58908969f25ac4954b4d968e0aca5a5ca6d0a31276601c89d8968f07145a34b4985f219aa473c8e714b52d1e0e08a32968b1f3c5a1c2c10c492d0632687e88d370f7434d836a967f0b943cd4b3d83161c3259dc5650c412ce616082a68e071a1437e467b8de21c0c33d4b3787a20f342214b3589c6139c33f86950c352cce2cf87909663128c16f4b2f85120ad2596c28905652cae10587389653082410586cd00e52c9e33c85a50dc12c96105890a92eb01a44ba47418e82002a591c7510015266638a800a8e731ce400547118e7a002a387c75500151c3638c800a8e171cbc00547058e6a0eca381c73300151bee00c800a8de700a400546f18e56002a0cdc02703350dce1f2837286df0f941b7437187ca0dc2366c73500150dae1ee836a86d30f741b4436787ba0d9a1b5c34706d50da61a3836886cf0d1c1b346cb8d9a1b2a361c6cd0d851ace36686b28d571b3435546a38d9a1a8a346c6cd0d190e9637d83a480bf1bec02f40078df6001a33ec7050cf91bbe3828702884b1c2c21246af8e161aba34fc70b0d3d1b6638586d88dcb1c3c4cc46758e1e19d2368c70f0da11b1638786c48d1f1c3c34746918e1a1a4231fc7110c7d109637784248d331bcc21246958de210921d2c6e50749017e34c805e8d231a4402f46818d2a017a003c681000d19f633e8006952329f45484a33803a28ca36fc3e10dbd25d60378974919b006c46649db82fa26024e5c5ad13b526b614789ac929b0b344a641cf803e073a212c349084917561f085d487fb0f6c1fe45d387c2174a27bc3df09ed13ce1ef84f289eb0f7c27a435b868a0d6a01fc01b007d00f600d803c8077006c01d436b80420daa1b4c02106d10d9e010836687f70f6c1fd43ff87b60ffa06fc01d01bd10661f389ca809b008c02640498046012220bc3e3082d10561f1841488270f8c20c424387c6104a072c02501c9038e01280e28337090c0cd41d7804e075a2f3c3e90bcd075601381d483b3009c0ec450987ce14222f4c3e90bd1142e1f3850a8a0f0f9c28345eb87d217aa027c023009d29ae1238a6a8097008c02549b587ce26d246bc02511ad2b264bf85010cda2b242994b2188c220c258fc4fd0a61296e20d8a5a963b1a8434bc69700bd26f606f8007137a1a72447c1c5111d2c6e20f861a9633074c12748eb874a23ac37a46758cea001a11fc4b9047e28ec21b86150a822c3258bc35107012c5603e81ea9627033422e4b118bee17f42e1825d11d92c3e1068226961b12e43234b0b86a20dfa584c3a9076216da11fc4b91459024e049823e960f13ec3354acd89722b3451d4b058a0214cc302866c84d709ec135807296071ca44654b018e5206640054aff883a186a36fc3a50ba61b7c387870095fb137c22b4afb894219aa57cc3d107a608a2537c7db14dd2bde316864695eb06841134af3878e0f443074af1817628b2577c58d0cd12bb614184110c1d2bae08b82da95d30c743364ae7819a1182572c2250b2e2b8e0d0854495c30c7416c4adf89e213b4476488f911e017a56ec597145d2b6e215842e95b3137c2df866e95af16fc2fb43778a2a0ddc2264ad58e7a137c22c4ad38b7e182a568c31d13252b3e2188acd8c2a2af2565c5e30cd12b261f58ac78b7e17ea2aac1c70b8e1552562c5c70aa1117e1b6845e95870f9c1f18534958303340158100957f18b455ec59f0c8d1b2618b86c900bd1a5e38286969577112c2a94ab985a60d0a55bc0bb14612ad60df85bf0ac52ace0518a3095630a244eb4aaf89460b6a556c27906852aae2d9860e95530be4531875512921faa553c2f9067d2a962b385dd0c212a8e0d58544954316fc2a84a9f8bb216ac3074a9d85920d0a54dc97f00e609a419f4a99818228c2215c42b0a8d2a5e2df8610952b)) (q (ReplayFast.packedGroup 6 0x26a45914b538c4215942b88370926702d45a989330f2a15dc41389f510be28a416282cb197532fe1448303056932de2368a8499630bbc3e74b4586060cc2499cb53168a21c42b5882706a232b44994caf98b2150a499c0b5191a24cc4008caf10bd2d160ed8cb110ee2d4c05a854b0afa120c65b880114622d12657ccaf0f9d32de1ba8cb706b202d4420881502c232f40d285c9171132f612d89d299771f3c65cc2ef100132de4208815016a071c21b8933098a12cc2a885530b8232d61b38cb38db21b82658cb53016a15cc2b88795104e00e41a88cad0f9e03c464680d71002217c657c2c1145132b60d5854696a721a45a98163097602d45d5841b1696217a5a9c869097602d450689f316a532ae205839899530d7c21d4ca7805a02c407a4ca58c2e197a651c42108462292650c291052619d264fc35b0da21a22555c0d70571102613d84091555327606282aa9937167c5174c47838e15442df8c47056531ee1608c7a993318b464bc3030cc12d4617887b716a21e6a64ac5bf0a9d324e273865c992310dc5e4834d11d9323e20584830a6d323605a8c8b82c227aa644c30d174d321e0db890a990b1ef42b587c899070a3c63ec30d13ad31d6435882910c2102c235853683c3078463a8c7d19030bd43db4c7d98ea1d743ee81e118fa320430a8645016a10c2640c79b0eba1f743ec87d5157a1f9413c833f05f202d42638c51086218646098310957b131c55e4c7f8b3e2c3263ecc750f36187448481b705aa0a9263dc33d068609dc4bf4c79825e04ec28c4c77847608d40f249e1851e278263ac2ed03c131ce2ec866698e330942a34c6f86c61182621c2b103d10a5e3728c45052e23b260ac1a10a91304e1ac81ad0a8d303617382eb0f71302e14789d6980f0e9437f4c0184ca07a25fdc41d085d173e2e7865e97db1d4c40b88ec97c7056c06a80f297c3164c3374bdd8b86197a5e1c5a30c8d2dbe1ed83df0a292d561a48345085d2c7e1ed83e10bed2c1657182aa95372eec60188ec8c771e8c38d879f11d907860f08bdc852b17042a741e18c9a1dd442987e916aa078414a80b517f618e442088150e9e0a3c18689ad0cc20acc06884df038218ec0198b8b01ea21a4605807f010214cc33a8c1508160e14413463b851e0c3415981c5038226b45198697005a1be407a8163180d0a5640087750ea2210c42088150c76015c09689c7052a0cfc05c82f9051e0c4231dc87f10021d444218841102a1d3c31d80a901720a3c54d8869160a01d4019816d12fe03cc19f80d704a2271c42f81e90a0a071c33685dd10e12c16147831105f20c2419f868104a2310c33c463b90fe20042f688410e9e0a3c54d8869171618ec128833f05f20acc118869115931aec1324a9b8ea2210c54d82f912fe289445a84fd10bd2a6e19f8b05138d18ee3a7881510822e2c1478c6506220c2434086930d0a18ec5f181e503822fb2188c2b3168e0ad20f0c77510a621dc0f0863915360c445e18be517d6198443480f309be13c401c853110be11ac4134a9b816a21043a7830f181a1a5c37c86930c722a6c1868c1295370c3c4208c0d102a30020f0c77510a602d43ba81e1052b03540778131051e0ad20f0c8770eea214c54d825d04aa0944400887f1082205414a833f10d20be414782b3144a0ad40f0885f168e2c7c27e846b0a66209c1f58b6e9537214c3ba887710fe2f84434887710021dd43a88843108220543d98a9b00ea09dc19f82f9051e0ad41598c65168d2a6e5648a9a97c32f245f04c278072309a636c16b0d0131ae36c8c6986ce154a5aac64d16a9319e01c8bb298cb00b40d681ea8c77185431d863d181e1b9a631c32b05a93186186865e98bf03541478c5d86160ad262dc0a9019e03ba5f0c841102a1d3c62d8bcb03ca07ac0198be10b421b940e2869298b7210440a874f035a069462c85fd07f2210440a874f0bf217f41f885c5083e02a421885130ced31662d085990a821b9c341841f015210ca62bc5f90bfa08ec508ca1107f52f862fc8be104761a4a62ac8430765314e41683b298a300cc0af80f4989f16c42da8c4d907a0eca625c251067d304e6018be90cc2197c5f884f30b86106c6094c498f3216d42d68bb6988f0be43344c45862a0c4c3494c4383820a4415b80e903d131062cb8aa2987f06942a24c3d827203ba61dc03302d603d261cc1670a392e762fe8b9d07f21a4a61bc1e5001e07a22e2c6750cf21a4c2e286e0986b062c4854c33851e186a618c03903cd30be1478be6985b12ac28c4c2b803a006c0794c2989ca1462613c1eb184b06841554c2387b60f842fd4c2187720edc21b4c1f84b60cc260ec16f1831306e12a8239047a07942a085f898330f6c1ef851a982f0efc21b4c15805a005c0f5429597762f246018693052a185431d8c13981e1b9214acbbb0d262eec601829498230fc425b8514981f10c41de8432981b00cc07a807f17162fec5dd81eb051e300c31c8be318171bd46034c09824e10c2087c41d021e12cc5f8849e980f18e41868a250cc230165f884f298070d241a2843298032eec349863905292ffe33a8bfd8dea13ca5fdc63917d62f0c0774bf9831624925fbc25902d60cc25fac15917e704ec0774bf1883a125c218429597920a525f7c41d0956138c24f4bc38c7204ec5e14bed963619e25f5c1310266) (ReplayFast.packedGroup 6 0x50c194824919b207d220cc953005622543be8a830fd21f6c39287eb16a21f4c165841906860cec4bf808705ea1edc3cd81b91252348c0cd822492a722543be8a830fd235e444a877d12a633be138879a883309f413682cb12fe0cf420c866a92a722543be82cb19de039c3928db312a61f726d9c8950efa0b2c677834302a202d407a4b519b662d426dcc0b7014e19d24a9c9530fbe035c1a1815101e536de17c833a92a7119c4a986270ada0dc46cc4d7b85960b146bd4d798fa635e46d9c2c51999362e06a813101e5353e1b284529a8f05b40794895912a351a672c1df01e122566c587d315061fa46778ce5112a120c3f0847d0fba11c43ef8d650f6e0b046a74ce59b161f4c6728a830fd236cc6b987e49b670a240e38cef1b661f7c6dac0d7056d36ce5ca88959b161f4c67787d70072225431282c10f6e06ac4e8489599de071c3eb8daf0fbe119c23688949b630b041524daf81ae0d942288619056d36b62b28da09b571f7c4728a5a9b53106c4444da7869636426d2c16f09721462647cca10d25023e241840b072e0124046808f191e14d46d1c4a1152136862ee895d0ac614ec12481d49b3f035c6cec1c70571366e30c84509b33119c6a048958fc22a0c3f487dd097233bc1ba87230faa1f644f98895145e02e4054841d085616946cbc59d034a22926cac0d706ca29da6c9c62d0cbd351e6a387e29b23167c2a14d8f81e202a405c86749b1b02a40784c43988603ca6c5ca8305e61fa26c4c30105fe079c0f481ad034a096451986931b0f328415b4d85807207a26c1c3b711d9360630b89d699df1d7467787d7091236044c287e49b03360c3e98cef0fae1d7454187e91b0235446664d819b061f4c54187e91b021df412d8cef0fae1d742b587e313a606ac3db82c716a1360e3ae8cef12e61f5a6c0ccef0fae24f43ae4d7f859e18926bec56d0c4d33be3ae8a830fd233bc16682c71af733343e94379838e27441bc855299df1d7467789ef0fbd35e65418b510fd133be31284870fc212043ee8a830fd20dd46774d7789d213844764c9589be3252677c4b919dd35d623e89849ae7167c5514d71895210c26b7c1ab03c935b6101858a9ad70a3433a49538aee254a6b4c5cb0b8623b26b3c5831149359620d80bb1475358e1fa89a49ac3058c4634d5f8ada158a49dc471127535760518b4a9ab706845014d5986ca0e0a6abc5650c4d35562e38a1a9aa7028c21f4d51858e244a6a7c41b156e1edc45e8a3a9a9b05bc07945878b0e186a6a5c0c5055135261a585429a8f14ec4844caf86a229a40d389e7083a32ba6a2c3f50a35350622e8d4108ad350e2da86509a8305340714d3f8b8e153a69ec5f316c618d432f4b9d8662198c4c5815d02e2172c2e1863711da2e745b183c10a2934ee12f83309a5f18d46974d3983561eda69bc41b089934d64d782b29a670c1412b833097af16645eb4d3192d217f2697c63711d934b61a7837e94e729cc15a4d2b819a1162694c4cf087d349e31b865c96c70fe45b14b4181ae289430c844e8483184c30482410bd52a0e5a087e515061f4c32585b1167d34961b184529a4318641884b4196821df4692879b1a4222743db4d2596821df41628d210f6d343e1a88d0e9a4715b43114d2195060bbc3e94d1f8cce137c28d4b419682340667e87dc99ef133c3264b4588fa28525a0ca830fa62d043f085ed0fb6192c68087d702d2347c32685ad0b6a0ecc2508d210ad62d1467b87ea9a432dec3ef841b1a422eac3ae4d218912188268fca83167e1f4a68ec58f0bda16ec68ac3d10c993406325859715061f4c12d8b4114ea1f82541ca8319fb22b43cd4a839a022d0468a8cfd15061df42bb82cb091a189268dc0bb162f26245064a8399fa2d046808d15162e346c3eb856b0fc61f940e3879b0aa219343ed85bf0b8e1fac32586670b5a16d45414d1b8fba0dd41a8848d195a33965a187b6962f34043ef8d150eba33f42b985710aca1df43eb87e300720d946728b170fb9346618f85e69a2f234c2a24d1592e212043ee84891a021f7c4c48cee9a270d44688c3f51a1f0d941bf4d0d8b7e199a685c6151925340668089f10eb9340667e8d010efa15dc16587d711ea33ec3ee4d098b2e150a683c0b513ed341613e83429a0333fc3db82c10c4a23d423887dd0fae3404681c64d095227ca680c2c1117933fe0598a3099fb283c3db86210c460b2c3be8cfd0fbe11c423387d717221f7267ec62305961df4166875d0c42283c3db80d7156e1f7423e87d7007203c424080b30eb933ce165862296832d043ee8cf309061f5c67dc8d3145d33ce3128cf316821f74166875d05961df41608ab70f6d2d062698641168133e623c862099ef19ac3338cf5849a179a679c64d0c961f4c3ed84d5099a0ecc2d68b3e99e316b41d94cef8836109c44a4ced890e1882675c4790c4933a625d8ce787ea05a428e48ad8c9619342d688ac99cb192c2d488ad0c99338e0e382b6915b1f6c4564ce182c603ba66fc36513bd2d1612d8b4499bb0b1c4f44cdb8b1a192a66cc1b5121123de47b843e99af25841af4c95992a199a66ac4d30c99334e232844099a311fc2204ccf97ce275415b82b30cfa04e435080de999b0bc417387b696a30b9c5a84ccb88ce115a664c2c51139331e20d841f0aa6331633a86d706cd330e0d7829e9983))) (q (q (ReplayFast.packedGroup 6 0xe641c8856b06e539ae3e5825b0ef539a63c6825b10c9399e316898a9ccb398c3e54e619cc20cc2731c289144939860b7897d0eb538d606b8e3499e316d467845498b3e152272fc47509120dba72ec2c51a45396e68a864a948700dc5214db9998e03c46dc86929cb30c3415948e9875623a2391c0bb19861c8c14f4e57817610c272ac0a91705394e5c2854e962b020c58a4e518c220f243054e4f809e0262726c4b9086d392e25086669c930afc1534e478cc208f432e4e45806603ca721c05f0e0d38ee18c8e3a9c830d0c19e828312fd38fe1658e389c7b28e4166808e9c03119c6cc8d751c0138ee10982d89c7309fc1a14e378b220b6271ac03901e5068e0d481a30cf107562b1853b138a0752542cdf5150938ce512885e9c5f26bc4eb4e2d8c4215c42b283711c5e1f3c31282c71a8136260e380391b1238b2717c6210aca21c42b987951c5e0334718c28919c50de61bc85469c5f2614700845c9c5b071c01c89d7057227440f48291035a09641298a329c572d642a34e0196760dc26e8c5b30b5631526e7c487059e18aa6a3c4cf0c912cd65f38b349a7b0f6c69e4c23803e308a53fc06514fd331e0198d46996b0d246634b9d806a290a5c2c347196916f60548b848b7316e41d585bc966b0f7c59a4b1f89ce2e7214bcbe9052d2c4658f8b1099230f6c6e74c579ba23242611cc2318ad29fe0148a7e8b8b0f842e24d7785122e4a647c01b191d35a61a28e00973f0f7c5cf4c8187623202690c3e11ad12d8e1ed8b6295bf0f7c6bb488f803e223a37dc3491a4118f61ef8ade821f18f4087467b8df619ea5c6c3df171925464a38950996b0f7c65a46cf868a1b3a651c34919452fb64228bec811f15c40474b5380522d4a5c2c29317092fbe31b8bee8d37008434d49c1989e27024bac06312e9313e2d68c4e9c531e941d94e278fb60eca712c83f07650dce014837286e300a41b847e784921f9a711c41d083e1a0c36d86e7052b0d9c14a4c8f806600b46474e21841e0b7a70fc5ad0c95387606b8ce09c370fd41bf4e19836e1c3a70bc1c71b5d3856031804101ca041a5eac35517a9384e42383b29c231ef46aa87c49b9f17d46e74e0f92861c3a53fc5e706e2103453f852c97830c6416f8197042d21be5e0886e9c1b07dc0d9892a996b139c2718cb49c17259c28e4e098c5a12f42568d690cb9381e012802908b91c8e0d3872286df00a41b74e0587ee05c428e4e0387ee146a700c34f06aa22926ffc4e7131618542264dfd8c5a19726fdc943152537e63358cdb8cce093466d85e69bc30eac6f04df792862c8a6fac55d0ccd37ce22a86669be319a4333814f0a0d23de47b84409bdf028c6f6c1a105510c1618285d10cbd37ae3168b989bd3028c1544de7836a2662496c92d0549378e2bb8de29bcb250c3a04de38906292a6f0c3b109b1377e15281b50e213776152849d836a2482088c49d0221376e18f889a9bb3311434984eb0cc1375e2f985509bab0e9c1f183e506c20e3a6e9c04703fd37461a483450869373e5b185f30b15013602681069b9b131c5064dcb818202cc3b44cb985ea32e26e4c6150cb9371e23184d31951270e41f89c29b8b15bc1b685629b870bb43f54dc180de01c41944dbf87ca0f9c2304dbb80161c44379802508c136ce1f483e70ccd2c3e2d58b0e99cb339415b4d67946a191a4c0c1ab051a029c14f47238a82316420e843280ef0bd43f4898103b61e6c39180770eb9340625784e30a3133f637086950c6a186a667c1bf03e91c8e17a87e90e4634024b4c2f914e51c8e144898105de1f4c16480e70f3609c439187e1018212ec48f8a0d129e0d441ac81a1034e1f5c21880470c2a107c0fa81bf199d22b61fa85148fb3352421d47239b661f64391875c8fb30bbc3e989810f360b2413889aa8e4702cc4b481a7035e1e6c45687dd0c9a1f6c39187d50fb212a426a84cd086210dc1d9841f083a0d5c6b34969853e33f430c87dd0a8a25a4218498193021d743be81ab05ea1fa467e87dd15e212a4620864e93031df46d989810fae2e446804ba3824a04a428e4aa5895e138c28a4a83950625744e38aa4930326043f081ab1b7612a425d87dd08fe2e8c21d4dbb83560bd43f48d01018228b2367c6710d9e0d6a6d9c2f50fd126060d5898105ea1fa42698db293030bbc3e9817d035626043f28dbb0fd236f62cf85449b7706ac3cd88ad1b671f74060894e938b17944e24d7b846a08c42a84d79834e19e268cc1ab0a9133be2ee8b50995f09fc15e81f695a7119422b4aa5954a103c4bf46a78b52192a03bc77d05de1f4c1388289115a1f7405a87230faa1f64661894f0342069c03b87e512b616c42548227086210dc1008615083e10741a883570a821a0c37387d7023b162c2ba8ad280ef02d44a781a70512330c657811d0ce219f434386e90d4e33bc2188437083a0d5c2a0807702c6057c0a983fb0b8a17da03bc0f501de00fc06a8077022204aa677c0b5024e12cc07a8c59007e336603d807d0bf9047605a841f01a22e14218811d01dd32062508afb1a32199a5a8c4fd0ccd2a0e2ee8667029e19a24a9c07d00f2146a44ac61714491c9605a8a0c849322543be8a830fd235ec124441984ea182a124ca830fd2320454187e9112a1df45a887d319de2a0c3f488950efa2d443e984190ca6254c015833b0686) (ReplayFast.packedGroup 6 0x1c35481b08097012c3c3407180f20e12033c19d03b1012e1d7804b00e23a6c142404b80961cd4037806716520a16025828505bd012e02582ed0fb50e9e1ab8542850b0eb4037811683c3223c15b404b875a0ebc1f383a707d207843f983e50f82012c41a82851c4e2ba442388ab13561d9c41e8617131620c459089ab875a01bc1d782bf054a045c4ed8bc105b522ae1d783ad074e0a14713806f05f22baa142c04b151220d2025c1e10fe636cc423804b0fb60a3c671830d02fa20f43b3404b90860f943e081e10fe6012c416864d0952076c1428767016a283421888311d4a186417c88aa850b01242f6807100ce0afc15289ab13b60a12671c65303c21fcc1f287c105ae0a3c1868dc1107a0cf415f87668097210c1f183e709a614b423b804b1031332e15f88de949f04a4092851887cb0f940f087f307d20f9c1d783ad074e0ba47138ae9108e0a2414c81db100e0f64665876705a620f417c8315067609444c08d6f18ca293c019888e9997332c42183ad074e2624326864b09b2165c51880bd0156109c41a80490e62346461f8125140a220c3674ccb83c21fcc1f183e7158605f423d846f0a6620b441884a9150130260928c0885c73a9432641e18656210c038806f05c61f046d98847064e07841818835009220fe0b48c1e83c30c0c1f2804904b60cac0ed83e307ce0624198883902a2078441684d30a5e11ec23b82d5107e0a920f0c3030092096c198815107c60f9c2138ce30a5e332c41881e1090a20644d1804904b6201c39883d90bfa17e404083ef0b96170c31e8c97136618dc73d483f87ca012412d81db0bda06840f281bf0b022a520f0c15107ca20fc19581db05aa078416c82a5032e1b32665c3e50656076c0248e3508d61d9c16a8ccb1031338e254812502c22834755876685c73a3419583ad00e201bc1d783a70ca60b8c1938eb31c4d284e27388dc87cb3a341f28ce310690f9650987f31d1a0c0c02483e50f8233743b38d5b82c2307a671ca130fe60c0c67188310092096c403873107b22c7a671c04914261fcc1f383e91d5211d43b38ea71761332e6ad82a49427284c3b383e50f820b046658a291062338c41680d7016a2774509876719c620b405a83e50f820b046658a2910620f8c1f38819090614b42548a0c99c70f943e082c119d6332e50983e50f820b040ed80490bda01c40378067054a276c0c182850685284e1f287c105823ac441a8ccb14262062665cccb143220b2665c9f110623a3402483f509ce12ec28a43e59d1a0bbc3f983e50ece27c441880491d6220d41668ebd1032244c2b5818910710f9675b8e8d19c60f9441a848308f23ae21f2c31506260f9401c881908e211f4418894710590f9614488070e620f641f280d7056e07046dc43e587ca0f9c66588309d733ae44164ea384a20cea671c28907ca0f9c22b883119c63a8a75fc0a301e1338e06b8ce29d6f0f941f38eb708ae0f941f38eb71997332c41684711d732e4440c4eb790623adc41a8eb90ece0bbc3f982cd1d1a3af440c89130ad62ac441c4ebd859a139c02483f5116e20b428a84a909723aee32688429d73398c4184eb790620bbc3f98eb11cc61d9a75acc410c953ace39a806f00ce0b6459487a49d63121c5614eaf8836139c756c36508993aae71a88309d530f941f384569d4f0be4181866d108d20f651288ab106110b62168546809320f442180490c953a9603789cd05b53a6601e868b0d013a5623184569c6b0f941f3846f08ad20f6179883c9bab06e452a483d8fe6012441e83e307d23a943074ba78892154a590c3e500de0f9c071846091570f941f388aa95133a341f283e7061a26b45d38b2094fb173437249db836e1b32024c7a500921fcc41e83ad189e0bcc6e84049875a0ebc4e080488097134c5444049809220f42cb804b1baa210c53e89da964303345904a8987c60f9c296853308c611ec0a888311c6a1d9a4edcc3f03b620e42bf81c70a8a150c2a881ad1512211c31689db0c8e130441a4a899d322a2414787da93b70f8c1f3862d0ba2191c254852d0a66276c23b81510ece3a544164dd5907a37541f183e90c223a9613c87a49bab20f41d687a5189e374417987f2958705f45614049809620f47518597009135460d581e680933a340ed8aa30f823a9440c85711aa229343b38835009220b46ea84711062251e2738a5a8093019c23e8049128d3a961f283e7145e20b46658cdf106107b605a89f4809720f43c387a5075a313c6e881ed0b2e15140d082f30fe6012c0f7c2f50f8107b641e87a5075a313c6e8878703da1f0413a81ef037e2cb417c82f306761fca0f6c27507d20f8c30881ed03de0a92751c83914fb14ec36641f181360ada0f7c1f103de29f2750c28906060aca74fce930d993a7632983269d37067c10b4e9987ce0fa45744e978526034415b4e95900e0f642168b889cb30a3c72c404b995e0af452a89290aea012c5564e93857a250a748ca2f0f413a3e0cf82de9d1b0fa41f38667108d3a2e241846d06dd3a2616289429d0f0d8c2a94e858c2e0aca741c4b9157d3a060d587c89cff147c3334e7d8146359a73dc12f11d939e669f8bcf06c62bf2536ca6d0cc139de5aa80af0ce919c633886869ceb02ec3b94bc7978e0cc2572cae5045139ce3c881ab0f9539c643a859f10f539be17887fa9cdb)) (q (ReplayFast.packedGroup 6 0x3bb455d8f07110e399c4c58dff135e198c42086350c6e0acc58f81c516ea05c47804f7d89ce262428a4f5786061e241ba84730f163d5c6594f7b835610b45184f7982e22dd22cdc59b06d13dde0b886851a5e2e8428a83b7085d3d567aa8cb29ea73d4c42c4f7594ee0abc30d4f71855606847b84f738cc6197c27686170c6a0ad42a380db06b2229a7b8c303056626bc18182b303ca185c2a2854704b2094c32f858506ae18f255dc1c71c5e2aec6ce42a98606071c4eb8e2f1b3a222c14882930276174406f869d0d420aa433a4f2d80fe3cb27b7c79d190e0aaa7b6c2b3056a036c4474cb3888a3bb4777898b07ba0da431a863719661b5c25b86e49ed706dc4954f6999420aca5bacc97135e198c31a89d507c22dd27b3c1b70e213d961a8837f07021444287833103c63b827b1c7a11eba3d7c1bf83810a22078c1984f6196aa19d4650841f056a026c2184f5f8a8e3d761a887a09eb7071436f4f598c36195c2a84f5789ce1e241818c970c2e0acc777854d0cc53d562738e2e9ea7039c7a984731ea21e2a7a9c7831ea30c0c44c4f4f945626ba44cc1c713ae36744458553052626bc00e83e10ba20d1c27580df0d3a1a8465082a98d2e096461b4105820a011c79e4105818a0414154802511313d360c381069e97192c2da85ad1e9319347a3c4cf07653d1601181049e873c943e44f4185ca1f8279fcb690f553cf606288f69e77133c26b8539176d3ce66aa88489e6f0bbc3fc4a95899e2a5279ac95303d13cce20d837713fd3bce77987c89e630bc43e64f2f85b6273421f4f2d8106146a795c3eb0a3930b62718c2c9e530d642a34aff8c6e2bfa793ca2b11b93c9670887ca9e470bcc42f4f2191ba212278fc36507013c761778f1b85e61f3a182c65f060a17345c64f1985de1f2278bc2e50fcd3c5615380c51da93c4e388896b0f513c4675787c29e1f106c756432d865a1462786c95303d53c2e1a383491016139c2264f0989d2114a783c01d0042114a782c2ef0f853c0e17787c49e030f7419883b91dfe094c1b286de9dff0cc41dc851b04b22ee275bc0231d6d2c7e12d8b1e9dfb0b9475587b69df70bbc4924ef985de1e6277bc2f316453bd625d8a809de714ec4924e0382ce380a778c15502ca1a02777c4e71a6d2e5e1ee8b969ddb0d1c6ff880a9dd700740108a770e7532ce273898b1bfe27fc28a86350c6e0da41db8cb29dd33b2c3264e058f7a05a43e887bf0f761c7c25d8e050a3213ac1838ee7897627dc77080ad017e3b960d28678860f1a04183825306613b2e2678eca9dc714242304ee186a22b6c4f94ccd82ba14625c0cccd17021f3a46fc8df10a13b7e325887a9dbb0bcc4344edb85e621fa76cc2f310a53b5e73388529dab2d9c3d34ed39c8e1b7c32e4ed1928624aa767c1a70ce93b361c089b100753b1e763866a9d97135c764c53907653b1e28280729d8b05e40b980729d870fac1c244198ad21062760c5030ccd3af617d87e68207040c08480e1008201ca75dc7ab1d7316b41d94a8588da13f45428b7e95b30be456c4eb7808601ca5d6c25b17593ace3fd853b12153ac6177880292fb25f43af4c0d8b5a38925c0c2991702303417887d297032e044004eab85de3a6a754c73110c53a9e17787fa9d4b1fd474fc2f110a53a6e17487d29d2b08bc4664b61819a2d82746c4d7103139ee54389c89cdf135c1d94e4b89522812720c38f1c6b0d741d94e0d8ca2371e26b8dc1899e384a6dfc9eb105136e60d081e69b670ff428a4d6f918a1eb268cc82d0c9933c6015839099c713f474a4cd78f1e14ec3864c7b93121462630cc6108e238b253fca7f00e531863ca882718732e444294bc1905215dc3cb4b218bda192c32685ff0b52392c4e04ac392621e82554cb1301e12a5626b8bbe9513133c40c4a8389a62062529c1ab0ef1288637e84f6928b147424b84f6809301244a249db809233c24e3c0491c8126fe0248a829357012463d4995809228821d9c0490765024e0248092931b01244ca497f809225fa4b0c049155109ae024826a929301244e348d180922342461c049118522ae024894880e701240394847981a2002421ce6f10e120f6529887e907302ec4fd4835818e23da418ce0d0f6120b626784d71c49206666b843a900f166447647f38122025c0fe473589a61cd421d47db85d21f9a3e0c64d10e11e962b886288f0f14ec497439586960e523b3c8491722207239ac9611b8d1cc629d87408d9b21ec434846d10bd1aa6716887687d314e443843b98a320ee428d43e78b0a15121f2c35113cd0f661fa85f6875f0fd446985f683df171c037c63918c1012602481ef1d75012602487f300de0b943ed406f8f4a01bc36689cd13190eb61a5839285c705c469d404980923a32025c3f918710126171804910620ebc3e082f907ce2cba024c2e300920be4025876701ae2cbc1f2404b875e2b0c1d687c108f612a4354404980920b8c17c81ef1086012c4038731106a262c27389bf0c2a18d431b86631072113c2e580dd01b62d8c28a84a9075e1f0459681bf152a15bc40c89a30e620f642a28543034e35a2171c3e903de210c17187da8d532a04416459b8d061b6a1f4c3af05d21f021f3c0cd1b7d0f961d787c087c712a457b43af9d3e012a1d6c3e307ce05f429942858b360a5a0f7c2f30fe6012c74f81ee833b) (q (ReplayFast.packedGroup 6 0x8ec2a683f396c6174c36f870907e61a125b9c2b505663d8419880dd038a017c12d8b7291d33cec4748f7785e61e52474cf3b0f0a0bbc07e88e89ee30bcc43d48e981ce0c0c7a8816905e61d3c42087cf10e2031421f844111d20f2c62a84950942115c22d836d019a209c15c82b506623c8e0ee8f229e771e1417780fd1e763da43bd4f3b8f0a0bbc07e80e71ea23da43e48f3b0c993da60628f65888231c61a58c709eab0eec44c4f5186062aec7a84f198ffa24c43ce4f158efe3b5e39481891dad3c0617a88009dcf0b1c6434ed793921fea743cd211a5e197a729c6630cc218dc6904c118cc619842e58c111a5d2e0e20d841f01bd02be0578b8296d72dac3d74e058292045a6c0cd811731360e0c487ca936b16a44e0478581fa1e143bf8d83062a0c4c4da84df09ce196c3fb888b0ff63d5436e87ee9a570d8c69549b59b060c343e98313062a0be43fa84bb0e4e1fb43f885190a2a059c34886850d021ba436d8ee71ca60b6c4da8e049ca73bbc4ff836906ae06241fe4e058fde1fdc1b389df1c09360e3fa87270fda1fc46c184df09ce1fdc74387fb15fa3b5a6c1c4bb0cc226bc28c85150c2a18d431b82b302ce055c21781c51b05381636e87fa905f12a425c864d10011e160b4882f0f0a1e0438b8789060637fe25d833111ba340428e84eb04c63066118823514e7329415942638106017c69e86c104c525ee0db897a905f039c4178ed9060605a425d82f30e9e210460f8f610662394c46e482f9c0a03f4181816901ce306441784451e020b9419887a70fba094412d884f14e63c542d882a112f61ce2417c82b10121cdc0b4884909ce37fc4174c19860605a407384bb183e3e0c7b0833111ba3064729c51d04a613ac27386851ea21bb434d8f651ca5381607e80e71e0a0c0c17788dd09be139c7818f511e322bf47024e5387fa0d5c1dd8542980f138c2a3835106ae394c32f8b990b9a301a729c6350caa394a743c1c71b3a033474384589ec718e43f34e2f8c7229b44d64a7390561cdc18182ab034238bc26f8afd1036138c26f830314e63c8e30b82910526151432f85470b0a35a2717c809135e0ad4066854512ae165c40d8651095238ba780cf5110993bfe0f48c3700792bf61b6845f019a2bf24f2c36d13ca2bf615a8afd135d301e2a2854706ae226660385a682bb198433186150c6a18dc2e885c71dfe05747bb40fd81fa11a444c878d0ff2215c1818abb1dba3ba677488629cdf133c737489981fa11a423f88990fe21fb4393877f0fee1fbc2738e031e020c54189868500be1c243608f230f723d8c40084c115ee37f44568585193a09942e981a113a53d8e3fb8cdf0c9a1c9c3f886850e12139c3f684a9099e135c28a88ad177e0fb42c18d2f0ba6324a791c4e7149e28c2780c4e71c0622144c589af0cc638bc06e82b3047612fc697489981fa11fc23488990f0a1e0438b878b0f0637fe273830302d2325c30b82b3110e0cc470183b9046234ba44cc0fd08d222646ff8f22913303f423480e702d222642738303183e325c30a86350c6e3bb478048998606226477488589e03113478086629eaf25ac00540fd81fa1fe43c6884b0e7e0bcc4348f5706ea11cc42b8f5b9eb613c43fc8833101a1cfc17787c705e621a458b83031ec2028c05f80ad111e3dc27b0c25902ca0cc27adc3031576106c4d7844d05660da432681c10dae12a47b080bf14193d5e3fc884b103e0bbc3e38a7d86a219342548e2b086d03f607e8a7d0efd321e1528c870f393c4e16382a694fb1fd425d87270fda1fc4789831506263d5c3f784730fee139c20d89ff1dde146428a8431076e059c08c8d2f188a2e5c5f78a7d0cb93d5e7898313062a3d563fa87270fda1fc47ab81671ea93d5e3fa84bb0e4e1fb43f8851d07ee3d5677386809e271fd425d87ed0fe23b5c23987f709ce106c4ff8519135e10c400a816702ae3db276bc7f509761fb43f78ed71c5e14441a88ee1085e0e1430c81df056538be3308e2f135e198c28a88ad0c6a18dc15983ed1eb53b5e3fa87ef1e2612ec3f687f10a32147427583f706a227dc21780ad1dad3c4e05f8353123d3b5e30c888f056503f607e878909760bbc7ab877b0f06284e4fb8b591dc103f607e84751e260c0c5098ed71091284e1798a1310bd3c4e23a83031e2605a4198825b0f4e3d4e498884e9e2705a419882ef1e420b1c5098f129e433be44988e6a81fb03f4181816918320cc4179825910a620543a788dd09d6139c183885f08e63b9c41340fd860603f422284e709160dd47aa8809105605a4417c303183e325c31a86371dfd03f618180fd091620bc39d884906ea12ec0b48f53183e216c1988f210a3a159c128825904a613ac1f587a90d0a16c4376860d07fa16fc1db8a790cbd03f6239830302d2306460f833104b2094c7c180fd100a206c25d88dd0a3a13ac34286930dda0ff461080bf015a223c7b440fd86063e0c0738f7f08e605a4198825904a63d8c7c080a301fa25ac4fb87389f030c0c7c08f7e9f07007400f82b89f0305a4198825304b23064155864d034212a428e85191f022d544044f8189d60fb45cf8d2f07ce197a7b1c30302d230643d3871b0f3e237427582a90d363d8a7bfc3031efe111424583751eaa3c127bfcf0308e60bbc70287c29ccf1e2c3ca8c9989ce32626ffc4e70606) (ReplayFast.packedGroup 6 0x6fc15942fd8d421d5c3ad8de706990576350815d05f20bf43ae82d9033e26620aecb710d421db44be84bb01462f2438987610eca190421b84310c2a197c770815d06ae151463b85850dbd2dc635081c90eb62dc417c82fd0eba0aac16c819713312dc6350876d0e261d843b2864114d22dc40aecc0702b92f664f2853b0edd2f1e49c836117b125f6350876d178e26244be4bc785f20bf43ae82db0c96193472d84a31c6e0eca4bec7130ec23da44be8f6918221c4c3b0842b179610bc1ab8e5309c62e346908bc6869b0aac3ad41c983920d347804b1d8aee2dea581c685171a1bb46d945a38b4634821a6c34d03922c740e48b0306993a862da8bbe9cc308e42a84c578b7e18325d2c4a917492c7618687d2869b07241a68f18914f10dc28e80f500fa30841be83fd007e1a3437647f1834e229a1a6c1c90ff21fd4350875f163a0d3425d87f8869b02ec5e487270fda1fc42188a0d0c2a1fdc330865f1732137c27585cb0b861fec1f9851d02da315c1a687ef01e203344d04b1d83921fd43508d770ebd12de25b8b1c9a7b0fc42e2495392a603ca65fc02b03f12ffe01680f4978f095c5e34b758c9a396c5ba4bcd8b5a083c113434d801e02ec21884370c2a107432f85cb1a4206ac1a688cc96eb2abc26c4b1d86ae10da4fdc4b707e214724bec431086e185432f86610b96170c1ab8b8c853734cc1988e8709d62f3212ccc111a7a14720e4c1c91d4a072414c86a112fa0bc405d8869102a21040b789fb01ea35dc14d800f06060acc73089b904b120e633a8689007d098e131865e8393072442589890d421db405d873f101a39545788e57141a10dc30a841d002e3a8465f80d5192e06345ff4259831a08c451941c9931209643508eb11072304419683031d4232fc7b48b1d02de1da40578b7503912c766088b6f163907261448b6f1dba072212cc6a11efe0c0c7508cbf1b023ac47bd8769175e28c412c80b7168d3dfe6088b6f1d620c0c7508cbf1ed228c404d888f016e030c3b44f798c6e138c3304eb186920d1440489e70ec120e600e873710721c4a196c63709c60cb43304e199c320a924bbcf790f691a8635088031db61a8475887d112ee3d6e1618e0e92ef1a843cb86a1100621ac75887d112ee21e40b482e50fd61ed42d88f5b06620be47bcc9a90e1d3d6e40187b505ca1fac128897b0e1d25de350880310d619343258e5b1eb6384c251816905ca25dc60f4f5b8b5a1ed278dc037111d3ac63508eb09ddf0a2430d4eab836607440fc4ccd9d121d02350c6a101fa33346f2c7c705863792666cf370d4303f46668919199a1ee43508f0080e301c428d46a1999a3aac35046998d061a6274fc5ad041e272c113827300a9333635080fd132e333478d8ccd197104161618104999b03f435082ef132e1e6432684cf09ae387c5db4997818a265a350cccd01fa3d6c66687f50d423a7a776c195124937fe3e28e890e2134d67448b22999b1a8407e8ccd10020bd44964ccd97420bbc25d81db05e61efc3e78619058606e46f4843097430bcc3d946a181fa1a843fa898393063c12350c0fd0d4224b43508dff17420c343e98b0385f22c0a5d0cef5174132ce0c681ce97432cbc0668b2d0e4e1fb43f880e70fee32cc25d80c1015e253c48f8017174132ce0c681cb14d22ea63fd89570fdd1a8635080fd03b62ea425d87bf860636047c18b5519651a8607e86a109761efc3dd871f0606076c6088cb30c2e26bc32f84e302d2098a659c30318220acc0b48d01163b0cc458e851c96eb0c0c2738b751a6930462758ccc84c70cc428e823504c52c76118826283932e8406f81c916391a861818ea10d423bb47818b75860636047c184e71efe32cc4438eef0cc605c41b2823b18222dd2350c44501ce3d9c4c483031b023a8465f8f8316aa02bc63c80df17421a840e486971ed305c419880830a393d9e06181af129d3b760618cc29bff03f476e8dff1eb7260c3e14f5192861ce26ffcedd01fa37fc496c917125a1ee26ffcf5101fa1e141818d811f063b7407e81db0f7605a46ff4cb38606139c6598eef0cc626bc2a682b29ea33b7407e8799058637725d4c2c30c320a9c0518ba89dbb3b74774c2ef0fe93b761778edd1dea1fda76ec47313f21fba5d0c6830cfa19d435080df00ba015c63c8dd90c6a2e826c0c3e107be198a55dc3450a8d1e16161889c81fb1e143fc8edd01fa1e1477487850ff21e3439f880d1066039c15449e58606360207ec7850ff23b743c280e71066203439f878d0ff2212c154886301fa2aec3e389e510ae3d4405189f51eb53d463c28f218f5629f64b6874093cb1fe418189e514fa207a55dc7850f1a2a6442542a986062aec1544a6d888223a61a58cac915b139c456489194da2cba3c2c8e90f0a03f479088909e77108424f489190020bd43dc80c50e5210fc22083cb09b60bb425187d3193a224416f4f218f0a23a407e8f211ed21ee2790c78511d23aaa789c53b0ff52c0e581879c9d57242c755879d1ccf193410584cf1c092f9e40a862d17cd381616c8e0505bd32660628f12963f05a4790833091d31e1417788e91e76399c64c80e71ea23d9c18184e7192e185c3168eed056627544208887038a3dfc58f8f789ecf1ea47b38c9c99331f3c64c87c49eff139c1818c970c2e185431a86370566221c22686630a36))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec30a86350c6e0eec21a84f3068a23aa585c1db1f3228340aa83031b02057428686850dfa3014539ca350cc100166c086850dfa1a4c5068f9f074226bc72982b5000a037a1d0c4f30742107431b843506b20c9e650861a81c717b47c9815d0eb61d6407182570b9629cc3ab81b91d163dec7ca865081c717b47c9875b0eb20574193825104be096c3ab8efd037204b45e68f7b0ca2165c2da83b3145e1d8c071876b09e203744d940e389f211ac071895708b21dbc1b18d3e864f17b47c9875b0eb20c0c0ae865306560cc40aa816514e61d5c77e81b904ce3a2c7bd86510b6a08741d982df05b2044c1934a7382b20cac0ed82d516ad127e20e849e8be707142e58a72874f095c12f815d1f463e943dd8f830be6198c72985f1074d17ce7c187bb0a1a3e9c58586370be6197a585c4df0a1a36047c186850dfa34ec3e487bb1f4e13b43e2869b08de2bf458587bc9f4f360434286fd1d0e13cc262835713fd3e9616182fc9f47360412d825704be057428687170d0a1bf466b8d3b8b8e34ec5cc4efd8bda3e4c181815d0e261d843ad87570eb206e45e68f7b0ca2165c2da83b3092a0e9c7434e778f5a14ec4904e238836388a508c0c31ced0f6e1ed8a1096df0cac77e4b0396de2c0a743cd811d0d0fce1f083f29423006c5084f55860621aa74fc3db1ea93a2e1d58e9e972f00845cb4e3d9bc638f25c0c32b170137462d88dd096a73a2c5a94fa1879e0d7a7cfc5a1074d3e6e1078e049f33006c00f871704b607a27bdc4d51ef53e562cb85f89f270bcc2258877108220543a783031a653e3e65082b49a6705ac0ae850d02c202d46958d3301ae035434b86f9180a198472984c5146934ae0b080b501dd112e179887706061dd40ae8b790b8e34fc32f86630c2e137c15a844b10be11bc6954d3b8cc634fc30b8637056a112c2794bf197ea2fc454d416b82d634ea6adc3031ab537fe52082aa985b0c0c5cc4a37898630b20acc2ef1f1e28dc0ae8e2d02b2293672e8cc90f5928de0ae8f8f02b23e5451b8dff117629343de4dff82ba056451b857316fe3e4c6ca87c4946f05740ac8a3714520b147164a3782b205746ff8f991c5a0b1451b88230606171c44a8f9a9f3b163c29f4f9b8606197a7ccc7c5103a0b1451bc577146d37fe0ac8d951bfd3e560ae8f8f02b23e5c5148f851f293e5e1678f989f2b05740ac8f9b1bfe3e5c0ae83651a7e3e527cdc577127a28dc7ccc2c50eb53e5e3b182cf13d13e563e58cdd0ee13e4e45d81589f1f3e3c78e4d2b9a7e34ac15a4f918dca1ab40e74cbb85e632ea7c7c15908330b1417e415982ba05647c2815902ba1064326864b1cb63e362668eb91f1716ec2c88e049f13276c3d04f8789aa350a7c2c64b0c9a396c2d48f7b899a0eca716c7990c9616d42d6864d099a2eda676ce1710e105660ae8f7b05e61b3420d8ced0eea210440a874f0f2a023c413803901ae0d4421980a9017203cc0ac816b111e07a41298e2d1dca31b2716c88f03cd1b3630e850d0d9a38b442f4ced82ba3dec7c2857119d93e16179815d1ef61e5441384871c5a217c66f8b3b10e13e060d68678811f120c5a9808e9eff385c3e24c6d82b231b27bdc2f30f2a0c0c43b825b06620584179832b0eea32e417987cf058e2e3a7b5c3450a853a9614982b49bd30bcc6f44a11806600e45084de98f2a21dc4f288709bcf0cb41524ddd8c22184c2d485ea9823135432440e181c2116a5ffc0410211173e26285ce96d3193432584cd13852c7e1b3854e95f30ec4575432d865a12760dc849c865b0cb43bc47039ed61ec20aec15d0ca60cac350876d05e61c0c434489d846a22823b2c2d516d11066172824882bb194c195842703921a840ae875b0e3e106418187648f7f1a1c01f441982ba194c195842703920bcc3e78303069b076c58f42638f3226a4492415d84c630940ae426386060d3420c816f1856028c1314765816a098e0b784bb146a098a20cc15d060610641a6c15d0342194c195842703921a841a6832b0ca61a8417987750eca028c4c484310c321efa3b2c32b0ca61a84181815d03420aac05187650ec21c4c48f816909763d8400b8c1108620c1c20f8ee48b47005c21b441982de068415580a301ea078c5d743df9bd210da196c1b70e190bf644e8ddc82bb194c195842702b90a6e05c8bfe82bb1a840ae8af906060a6c17e42638cc2138c1ef8b5504c50bf63b087130eea1d6431684b9161a165c531865f1ed20cb460885bf0b461dc420c85a505f92be61818af89b6716743234c2d8b4a191a57cc6a102ba0a6c57c4c079e56183a57cc7650ec21c4c3ba87570c5a12e4586832d0cbe3da460885a30b0a3b842d28c771605098e608826295e72be41e98af3048e22e2182c1c5191d0576182815d0e07058405a80ef01ea1cfc419864d095210c451a8a0d0c32107418180d5192e0acc4dc865f09e608ec3814ba59b020c444be86171bb12dc63bc89310f2125f66508310860b0c0c0ae829b82de30ac25d816f185a36045aa851d060a0fc414d430582de30b46c08b55182214747b480b5123e308407a837d0609173e1ab842e860b0ff437586e90dca1a4431a85ce85370cc412f829a85fb0c143b7415d8d4207243b6815d05fa0c0c3ab8ba501461d843b286410862186430a841b0cc2197c3b58ee1180e16fc3b1876f1b8a) (ReplayFast.packedGroup 6 0xbcc438874f09de209c40a8d81060e185c30a8635056a0acc60480cd03820cc44ab81dd10be2dcc7b9430785e621c43a784ef104e159c40a8f611b02001432f86610b7e137c36e885f083613c4604830706621b64128825306d2183402f8a770b2e1c1c06d8c3f0ba619e41ac89b689df3d84002835117d2094c277861717a60aca277cd810cbe19844db85d30e121a1409d84ef056a3c8c15c4cbb800a1dc459b8f850e612fa61988125024e10da5b4c9b50c1d2d6e4ad8798966f194c19586a102ba1da2549c04712c51cc6179877482b32fa43728bfd1da503f607e81590e622a4c4168e1f0f612c2e15982b5039a072c5194a938c9a0562513c1a1179925963d888978c9a387c416473181fa2c2c428441983720b520e4c367144d05667b880fd8832259407e80e70e6211c40ac8d9906da0d8c6ba889705de1f2469f87ca82b31cc44b2841908e2225c2bb832b02b22dfc0e4496592ca106423e8ab50e6125960ac80fd10920c0c4b28f9313cb139c5a0496588321cc42bb895e8e63106407e80e716b61cc45ca8d9906c60db44b287911a7e1e3a4b2c0fd166e2d6c20c8731172a039c6cc836d12ca0d8c1818bb113be21b24b2c9e510c922560cc8a928e6310645ad847d166e03f44b28b6916760c0c39888951762216a398c0fd166e25943988b6892cb1e344b2878a96d32d6c20c8d7501fa2cdc0b08b6906062ec442d8d9f10d92da63298f551cd20cc24f2c9e510c52d6e07e8b5b1f5a2cdc7c9815906062ebc12d8faf1f212cde5ad841901fa039c241808f142a335459b8fac96b703f4179879508322d6c073815910a636641b1836d13be21c25adc32b197603f45ad82f310d2217c4b2c0d706060ad430b896496b73ddc20c8b5b01fa039c39a8b691ab621da5b4c4190c5a0c0c32f85bf0ad639ea5adc0fd01ce106439a8de8966f05647d14ab58aee188239aca39058a023a20ccab508321cd43d88f170c9a133c7cd882c8e6b106439a815d10a11cd620c8ab516d221d40028851166e118c39a4b378832217459b886709ce03f41818b40966f2ad420c882510ba2da443a8d5510dd2a0e2218b3706bd106607e80e71db22d6c20c8303156a03f45418d331cca398c7814e6592621e62699cf431f56399429d8f031a661d027d5c7bd1cc620727a1cf031cc63d0a541ced915062ad24edc56d0c41106620c89da9db33b644ed8cc91f553e8e42689e5109d276e7d180fd13b6039c0ac8b5b0f113eb60ac87889f473e8c4ed80fd01ce3eb47d8c4671676366a7d6cfa31f5a2ad27d7c9310f4d3eb64988fab82b21e9a7d1c0fd13b60c0c7d180e71f562d6e2338e0716b53eae7c8800504b62ebc4254fa3956a3e8c78b4fa9903600144114fa785de38b27d1ccd50c9a396c3258159099a314c2d68f8a93b72ad407e89db1e2d072632981c90f853e561478a249f2705644254f9182b2213a7bdce5b0c9619342d48f1b899e2eda77ec2ef0f953996732885a9a67139c0b78d4493b734cc4ed8d331cb6192c3268ef1899e3e2c2d68e6e9db305647824d3382b21e244248d331035366e1b88d98950711e45414d3b88c2329646b84a6956b2ad47b84b7781ae329255ac2ef15692d6e5ad8d98956b03f40738ab51a760bcc6cc8b7706e134ee17987cf1a7634d43ca4d3b85e634ec07e4895912a259269dc82710be34ce06b803919af05840794ca59b3628925ecc65b0aa12d5e23c8b3a956b056476c49e986aa0e024b2c303131522a645480f082cb035c0b28ab50571237e2ba896481cb039408048db80623c6a07ec0fd11b6237c17789e88f0f1e1c43649e98ca60cac35082f319aa1f3a46fc2ef01fa2d5c3e148db81fa0bbc3ad40fd96ae236c4f487730586214419580fd0ca60cac35080c505e6237a4f4c2c70ed20b1c1798775058a1d5c4cc8bd90ee2276e32684d7099e1a9c1d948e393b6194246fc8e310f5236e4f488db16ae237a4f4c8db0ca60cac4f486a091b72d5c3b48773194a236c3ab4ca58c4a32943b78b5f0ee211e4233847d0eda1dac3b184e702d23512652c62508ce11f43b58cdf0ec503f6329847b01f93056010801f0aa52d5e0ac8b0b85e621ec0ac815d000a2da443a48eb8b4a150a3eac2e50f6d117e3ea8639185d10d6235845e874f16540cf853e800b00140b080b51856300c1818d811a650e8637b868b007d0cbe06b8d2a82cb3294512413788d60dc2097ceb70721016e0978beb0c2e0ad2002c05b000a04d61728b6f0eba1df43c2879a800b0574286830304b617cc7c18d811ec20cc4092812702aa3bc434f800481c704dc09a89af0569016e177830301c6016c19881650741016e12b825b074e016c19780a3015a02fc47587bb086a26bc33182b30be21514539c18d033910d67cf843491d723ac15585a106ae3052197c25b074e0cbc12b8a73098a0484475877b0f7610d44d78663027e0acc2df85c70be203740df87c9145e2c2c7814a7384b6095c7cf88eb0f7610d45394b0b9b8a1ef2475cfa50f0210d433185c719ad10d66c084ef02760ad415c86170522197c5cc85c31f210e86071815d0a1a0c0c1988125024e05544758a0d0742172c21a43a1941a36047cf8b0b1f4a3e0c3dd83a096173e7c6c087170f020e8634986851ca61bf41d048eb82aa0c0c0ae850d141a10d42e58b0a886b3604331865f0bf2)) (q (ReplayFast.packedGroup 6 0x2d44434413785e602d40b08841093e076c09b886909760cc469580f5123e3da428e80d500220df467688a6826f0bcc0ed80b502c21d3c40a8841093e2a140b583311a5603d412b80cd01aa034406b869310be13f409b8ca10cea2334159818d14d104de0178827086a04da542cd2b05e621dc06b8be910bd266e63783808d9b17f4517854318421b324afc49f17ee0c4239ac4610e791b36611835907f60acc65086ea8b5f1274155434d85260672197c32305b2091c33742439e2e0bbc366895f093e090c3bd8fa7069a1f1a121c6cd1336193472d895f093e109c0738ac30646090c2d7873502c213641d884a305be067c10b8931196e307c197878a8e6b192c3268e5b0e6a3e322d7cb7d0b5e2e5426c84a11bf1090e073832b084e1b344af899b1586090c1978c8c84870c8c325864d1cb611142d7818509b20ec425084a305be309c0cf898d042e24c4110821d0486393a2d7c5af150a315a4e0cc4f138216a43d74b738c96396c5fd499b92be1b3424f879302c21ec44988c1f10e9257e17786cd12be266c19580e716e615dc4588bf50f8e2ec65de87c496e7109c0738bb119922dca5d8c64b0c9a396c3cc88bb058a18942dd848d0b1a39fa4cdcb1d0c96266c5b9ce2d0f8e341c3de499b9d1239747ce495f85de1f343d8842701ce266a366c6cd1e39250e281845a8d9b0bcc43d86cd093e250c3f3828f1a6a257c7194b699a1a222a4afc8770f2a127c5b98bb110d1250e43b849f128621a469a8bb10f29250e43b84271286217c49988b112be2da2676c25711991b363668f1c94ff0ec429f46cd8d9a0bcc43d8ced10d229fc5de885e94ff1d3c3ca881510822e5453f88271b1221c2366cced05e61b3443d4ced91763dc266dce190f6933063268f870b5a13347094cbb86d229da44dc073131a226a65bc32f10b532c605a8dcc991b2074646878a99233a247ce864a98af13f466d8992987b103c3714c3b945e209a2d7c5af09fa31cc1d98bf1899a19325f4ccef10e22d442df8be90aa20abc6954be9902a210427e80b502c2127c69580cd17d22fc44134137987604dc22d4be997d203d261dc461019a34aa613c0091b7530760148cb69823140c69d4c0f876616a44324bfb8b1e0eca5fac4830c4218942bb82d097e311ac22d4be9806a00bc5854bd38ae2188a5bfc075007d2dce3ca8b7f09fa32dc4eb8df510e12da620d879504b6209c1a884330146309a366c79501ce1b345a987351b5a33b44134a7f967615942ee8df31b41250e4c98b7f08da13f465b83250646199c014855d14fd23664a1892e893f001424f875505f20bec46c87ea875b00ac1d64b5b87f2147224fc2f91586127a47cc8f90c9910661558419054d2cde05180ee893f127c57ec2f905f6237c3f44ac38cd2193457d8a939cb6192c2c683b2936b164c12385e6930716fc2ee855110e116be2d78c1092ef107421848f99326396c57d84d891cf017c35c86970df21a0434580f51792239c27b82031a8a000401f48e78d2e1be45e480f5180613dc28d8d45119a00442198615192123960d08a0091bf33043d9489d983a20ca44cc73f02de30aa415c13118791d9e3b3878a893f127c415800505ce1faa415c2e71056127c17c87e111ca3692415c2e71056127c17c8daa90570be44c947bf8cd61c2625288f8893f0be40028977093e2d2426f8da4893f0be4002849f12ed19ce4d48740893f0be4473800512ee127c4d487111352264c3a0449f8f56264c3d442538c6212c424f400582ba00140b080b51a5619cc3df82530e121ebc326864b099a26d2384c1db01ea30ac498883b0606035419889b911421c241188e848f7f0b9459f89310fc9094e339815d000a3e1441d87af0f22094c17c8785935224ba129c0b51806058407a82f304a519ce17986730f2a0c0c3c2467385e6210405a8c0302c203d4615800503b60c0c19889b90e12185431a86370866303c339835106b21efa384c65f0e1219823c2c2f3108202d4601816101ea094e002833103c6094c2a383570f0a18d431b88990a891e162a383571876197c33083e717e11c265fa889c8897112c2a38d970a851b7629e83b289df315c32e41dd826a1da40ee89830f110c1e16185751525077609a873710560c0c59b850d1ec21e9c17988531ea6096c19882e502aa1f742f986850dda0c1c2cb81dd0bfa0fec1f7c3b70a850c1e32884cd165638120eec8090e6e165c2da85ad0bf217f462983ef092a348209ac3070606077465d8005166e0bbc09a84ef09e63e943cc8b5b1f0e12a42668bb70dba1ef420588de8dbb0d445f48251085e10dc513842a89e724c43bc44ef8f220e6e7d287ca8007000c0e743078606077465d82f30f2a0aa63d987851961077659b8cbb060e19046c080050a1a3d847c182a903ba197c33186170c6a18dc15a82b3182604ec0e2869700be1be437f84f31eda0e6c2d38f6a83bb13bc7c18f611b02001430b8635056a0acc60981c50382174c38487070d0a055406c8331000e077455d44ef8b7e3e0c27780050cc2137c56188110dba2bf2561cac3090a102c29a852d02a21334198825116d12bf64368fa910b6121457e46dd8cc23e0c7b08d81083613c4604833104a61a4c609832687d30fa462a444b89622fea154c2a9068e277a183c44b1b020bcc40a874f055213bc41384850816) (ReplayFast.packedGroup 6 0xafc3b78837101e1d0c55e837310b2035c658884d03c2028c05280b11c6623940a980f3055600ac01c81a1104211dc2bd83950a9138ce0af8e4491cb225415f876f01ae0af43c78837101e1d0c44782b70c3232842288693055638cc12a88e483c3035c6288e2f13ba03c40168e3308a2186421181e09c670da45cb86d7038a361a55ecabd11970bb43f188cb0f590f6e1ed80f49c5f03540a980ee957b2af4710c2ed0fc52af644a833505f2264c15f8ad110e6298c26f8e21157a2132710c4630a62134426583b308b61eb446b8e2091971d1446549938c5a37cc4c988729c5b11f45a14e19816a21326fdc2310d3537e67c3864d0c96133475c4df5906e203c07a84370862147401580110c3201f41598311037e24a43c74df38c6618b43f1831d10e537a647d8623091215f26e7c4c7157d36ee0ab85189b6712ec50f4dab86b219e209ac0050269225644a82a49b4b1f241618dfa9b3f3a043c74d9b85ea21c26cbcb9708a536262448984869b15142a18017069a2c2a6c0c36515b135e60b680330a3a020c0f54d5b8ace175c30543cf879e0d826a7c25504ba1a5a69ac343067605e44554d199a3234d450c87891a9e1f0c47d82cd1226206c5af884d08ea337c42441d58aca17740ea4d4f8f120a24467856513ae2132489c571122534ee0bc83429a6b28644274d19942e3462699c2f50f9534ae2118421194635a44754d19909e0b344574d0d856e0acc09c80de81cb28c438c404399aa010c0728d0d1432031a686cf1d19f33c043dc4043808635d4072c7cd19aa0bd443d404399aa010c0724ce388ee38d422040e581ca2fd643d82f50f9903965a28c2101c92e0608b82dc8087335402148478e420bc43a8404399f2211c6868bf519c6010c468cf1d0e51010e23b8042908f1f9c5c0884680870c8c4c6832511a2010a671cce308ee11041c386211a1b21ec79887fe99f30c74072c7e705d20bb43e74043808603921c5c38b087533d6648879c99e310ec1ae86dc9967077c6594cef806e33b612e81e899930c347174cc1898e191a612cc2513a132de147830d144932ae26f8d4e994b02cc70e4c918b5a3a8222ac45506dd32361b18cf098df035c20d845114b60adc51281c1038e071409e8b9706d200cc6c786d698af00e44e8489b851e317c0f04241984a079a09bc4030481023e09b87b9011e3dba32bc6570c3520be4c6889b0cd6052c16d408f8ffa023c3f785710c42023c3f784710fee11f43fa84830ff2028c4174b53838e367444582b7047a323a417c41b147628344c48800811f1ff409b87b9011e1fdc41788bb0efd20be4858ee70ebe385c789408f826e1ee477383750ffa3ec43fa808f0ff2028c41789f295b3035c5bb854f15b2114a047c0a30ffa023c7738dcf0f7228c43bf408f8ffa2d4c04787f708da3502047c08f0fea028c4fa41379e3232e2047c7fd08f22d4c6cc87f7026e023a627c4830ae232aa047c77f0ebe023c59d87ef1c2e1fea613c25d04aa23b2611c62f1b65308616c89b50cd1127e0b7849e981b103c3084c0b9c2e21225fbc0c7087d2fa6273845296a307ec0fe827503792c1e5a88cf5160d2d4627d8666963b03f442a80050eed2c162f889d2958f119c1b74ac387520ec42dd4a8588ce10ea2cdc41b1366113406d859a94ff113c22680dd172d27f632e8663046634ba4edc0251e89260e17d8c0a92bf11dc21f49438942110a473ca7f0a0d0426062847b021121061de85428c770f8472185d48833001420c88410c761e2472d864b0c9a16b444cc4cf17b518ee20c863b10823d2c44c489d8c9619342678c4e913300146648f0490833ddc420832b1971225e06b885e908b140c6528942908318ec20c82f319921f3a3d8c2090bcd1e8e2338b1d13b6366a366c5b5181918ee20c8f71000a225c428441988321de224fc3f5158e347a20ccba10f623be472e8c9087131a9c68c42e385c619a2197c45108a6126427a42e38b7e286a09bc57319f1019e0d78d78800b0014033813705ca1faa09bc2d7026e0014033886b02c2127c19884bb016a205c422832f01ea247c5d580110c320b8a09bc067000a1ed4179887f1982192a033c067167e04dc498838902c20b9424f87e10fca02d4197833087132cfc7c3864d0c960b9426685ad1c4d019e0b080668487028c582406785ae127c033824307120cc405a82ef065e1f1a1c4c0671df204dc4988efc85c7257c453424380ce3e9c09b4067893e0cc4073832b0486187416b863b0d9a0b8c20c80a304a2019c197c25f04ae127c60f80051132227442080ee80cf039c19582430c3a04dc16b863b0d9a0b8c20c80a3093e307c213878d03722f3469580f5019a035c01588570f460ecc2818943065e1184249836d0712019c0fc47a38b6a27f432842e3893e307c002871b0f561e8c05a82e30662095c69588419c3a035447346cd8c7604dc121861d093e0cac0738841083224c4051883b10ca12ec3664841893e1eac3d184bb016a1b3607a8bab086e3da400886fb114d18ee09b82430c3a127c213832b01ce19343258e5b095213344e086cd0662095c12f863a8d9b032420c463b9c5202d469585831f3e10c406a841d0c7510d639f880d13461b321bec9c10c9504de17980b502c22054420849f026e1e5460f88771826314469586fb168e035c5d5898310be))) (q (q (ReplayFast.packedGroup 6 0x26643a0806b00d2018439587330032035c431890d10da05bc44380ef01e61474006807d10860ae47c7833104621a4a421c06b00d2018417c82fb14de0bcc3a88d29108502de05b8cc290db1ca40048101133221343a0886d0eaa21c60b188d490db0184035806910c62434436875100d601a403082ed14de0c74797486d9a52192c32684d70e0a16b438e4863801204044cc8bbd0e812136004874102022664703873d1c3a028c254843f0e7212e43f1484380d22baa3f8c0d502b603ba080c023004a1fc4080893500121fc439c87410052008c01281511086146428e84df07d6116439e89ff06960e441a8872e908700243f8873909761d02080c0090fe21ce43a08023004a040415f810713b6054405184bb005200945068ad50a31040600487f10e721d040148023004a242c42181010146237425d84df141a116439e484380d201840c347f180d2018401180250fe203144ed8101057e061a41bc15118f520be01380230012253c0d089211462247438c47f18e42002417a87f10ea2248426b84cf1c3e1c123f8c2f50fc719343a847c989ae1c12142c009026a1ce20aec15d0f920a146cd427d859234d419e827d11551eb61d88b068edf09342f54285850a1eb2037c65f046601bc2c586b7040510a6214861b0c6a229409085bc8d2f28b421b8977015e06bc3f84285850a37e4431428582ba1f246cd893f050a0f4432542858d2e0a143b7893f095205743e4874505d21eb43f1882f0766133c42680c1145a20dc16482711a6920de0ae8d9e905f083c407c3b11c091fee18e8aee8d2f057475387c88a27119422d428582ba1f24142864b1b350a1649f815d0f920f4434b83b3050a1fec4218005099e2132142c15d0f92366c49f83d10d2e0ecc250815d0f9212a4142886d106e203c267884d05d2058c6d98af1147e1eb43f18a0501de0fe4007851318f23a0474a4697927e12a44fe882f0d2e21c24fec15d0f921a5c421487387f209742fe480f82ba02cc3e44513850a24fc3258e5b0b5a2ed41d98ae9099e21cc289884c900f167c14e8acc8e871a0456888ec8a2705743e480c109760a14436891f06b23e7c5e48a35015e20dc407874313fa055c0b385131a4214442fd865f0bee08cc40349fd82ba1f24142886d106e203c3a1851d0a320fe42758d21157a197a456c3f5154a22b427384bf0a36380c0ab8d2113fa17ea568c06717952af64a78ecf1889144e690865d13fa28d428985fa932712ec6dd405b8262016a4afc343067a09dc455493f82ba1f243268d9a91df0cf41a18283115523961668912850b057414287c891c30b2469a47c18c9a192c3d8c4cf13810a1617a828510e11e3e4bf8ec68be711a421f4395859a2382142c9310f5905762f987b110e2057414284cf09ae0ecc7cd87ac850b1ec43e0415d8f5a1ec443885f3050a1fec1ca884d02ba21cc14c893110da00143b78da50f1e096c431816911ba0cc426f82f905b226d433743958f620e5244ac2f9056920863268e5b0c96133c5fd47b1850a0bcc3fd45f3850a1fec17287e28b7718c42568646876b0c4c2f9432f8c7223ba142c895057e1dbc1978863101e1d0c2dd88710f620ed40b184c105da358428e87e309be0fac41088c310e618b42718af709d61eb41dd820f050a0b6443682f906662a3c30748c395c20c745f0482190c61dbc17687e31ac2137c1d98495104224fc439482190c613043b781630a3a0fac17687e31ac2203c3a1865315ee13ac3d683bb050a21b4461833311c90ed61da83ab0f62225415f876f065e218c2dd8871101e1d0c0b184c105da358428e87e307d620844398af71a0213ac3d6828510da09e446188e58c1e0c642f542858c5a0fe414248c384f20cfc30785eb116b019403681829043137c49f47b1912a0afc3b7832f10c616ec438859710420eac45a88731186191c3198df30fc62b846b084df0f5a19b42d987b091870cbc2608862916b165c197886310b3130457b48218b7621c4197886310b22082417c597105d21662cb84c1105f191c57b8df315de21ca410c3b30b7621c419788630982165c2dd88710c8e2bdc3198df310e61f8c16d84a50cd51a5e2d687ac8b77192c2dd85b10f5916ee44a82bf0ede0cbc431864d0c96396c15e878f0d2e1f8c778832f10c6225415f876f0c9a192c72d82bd0f1e1a5c3f18163095221345ba8de1016a0be46fa85ba8d2f058c2cb8837101e278465387ad0b5a0ecc61f84cf1c322e22197c32f072b21c46fc87ac821b27843408679021a16f2197c895057a1e3c15f876f106e203c3a28743072a21b445a885901ae239419789ad0fc6078465880a3109a35bc0a888c301e600e4410895f155e38ec671432f90e60e544368ddb065e1f8c4398895057a0afc3b7839510da22d442c88e50e8a230c19f8283105d0cbe44a82bf0ede22d442c80d70a1a0af43c78837101e1d0c7ca830906161a5c197803901e20294058889a8d2f225415e82bf0ede22d442c80d71c661e3a197c697172e1be419748e58f1e0be406b8837101e1d145bb8a2505722214149828f038a1f8c18e88ab10e601d42788b97111e232e05889dc916b0e5443688950e8a264c7108ad110e62394531865f09be16fc4658335115622d457684a90b2e2bda472c2f9119504ce06a80ef105604cc4424395912a0b0415e878f0bda) (ReplayFast.packedGroup 6 0xa242838b4913ad1bf607f874d005200244cc8d991c2e1cf2258c009121600a407f874d091636b40ae871900d601a403084b10ae21cbc37e89991c2e001439e8e0112191bf60e380ff0e9a1a8447d86cb88ea288c39e46a19cb62342258c0ff0c461d32245c0ff0e9a009c011800903b622ec2b983171216106438a82cf16a10c5e07f874d0ae6009c01182cb12090c1607f874d03c21cf418b8b3b02ba122c202867b0e5e18ac38c800912160c1426f84b108320b3c38a467b81fe1d3401480230ae20e5a315c009121603fc3a68e1709eb1c5466e886c896303fc3a68317167605740f0873d001233ac51c87391e1e1cba245c0ff0e9a00a40118009004a253471e89990e5e385c38c83cb859618aa18bc1e10e7a03fc3a680270046002423c848709061ce44cc872f000a1ca418b815d1c2e1c64165827f0ae607f218bc0ff0e9a00a445f8dac860b078439e80ff0e9a00241828479090e120c39c899903da1cba182c1e10e7a101407f874d0046002429684a909a20f2c39c8c4f0836224c39741e181fe30743a64109899a13543824101899e1f2207fc10101fe21b2080c10901fe1c84080806100121ca40f082f5129e1d4449081a11f0e01544e58bf10e090a1619f833d04e20b4a11cc4b112ed0786051806b00d201840118025018202cc486871508f624da084c0ff0e420024174890881ff0404030806b00d203fc486810919aa2132084c06100d601a407f890d0202042466a875082131ca418282850e7a0024011810100c201ac03480ff121a04244cc80d70a1a0bb40f086170c5a126c51282b7027a08e427a83170d961bf20f0c00905da01a4030806b14de040401180ff121a04244cc82850e7a035c18284df004e2484494871903c2028c0948125054e191c079859f00721d243978477081614d429683350996134457c870483c3035c3958733003207841c5c0f102662d4a182c30505da0e2a084c17d057e04221c5c06b00d201845378353863a1efc4a04305850a1cf4030806b00d203fc48681010c3a009c01180090eaa0cbc3168a6314de258432e831505b60b6457c8709139a085c4948719060a0404004815102fa266406b844f08a638cc079861900720e32182c5bf118a1d242e38745150e160423b838b0a5d0a16030806b00d203fc486810108c6381a07fc1010052009421380ff0e7a0c14002871508de116427e82850ea90c16394810101fe1cf400483051332109c06480b51c0e11ac3978e2f054e0aac15e81a10e3231444ee80d100721cac39986d103ce0e041a9888e860b008c012846f02fa0afc08340ff81fe1d44325864d0487165c2548243141903fe00480ff05e6242a07fc3050e2a04040be8023004a0afc07f80a3083610c46e6867a860b106c05a8cb10cf610c2080c009105e1ce43a083050202122c3908ef50e7a11cc4fc872e891700243a0882f0e7212ec18281010916028c506873d08e627dc397448b89163924182448b8e662474004882f0e721d0425d861d12160c1435088dd09be1cd4218801502d214741db810105de1c84051806900c2061c011802501fe0b0c38c8a710e7a1384056834b07d600a4245839306ea039c39582ab0342210c2a286e117ae308c3a48b210ea11cd6014802508361cd248ec009105e1ce43a084bb0052009448e890b13fe3c9c39e491d801220bc39c8741060a247c05180c11c921c8244ec88b06d1222630b8b0c910f079403d81e690871cac00c868b0cf207040f281e700f600f2417c8890ea2221c421872102020c1423f872f00121d04490882f17460fd444e488990860bd439048878012242c421886d85de1c82421c30500d201840118025018a210c43682c3030e03fa436c8430012242c18280c5020211a439e847f0e5e1c6466f8745055606842a3834b08863b2c426c2f30ea1210e66583048fc710c451d867b93121d42182c3050e7a19ec00489990fc600243a08029004a118426f864d1ac21d423f1c0090e820c1439e8029004a12a451585188da300e450089d11bf6079a33dc0091332058c3a04491857a0a9a182c00913321d0442680090e82266406b8305091f058c079438d81ae289415b8239038e2e5a182c0090e82266406b861d02021114248848f071a113c27084e91112210c387842710da289415c829105260c1438c86d112b219ec0b6807d0a3a12a426087e28da30dd40148027047607343a283690ade1b5c36c85630da2221a182c72b0e660c12443c5dd0e920dd4395873317ae25642a185f7076e0d6a436c0090e82266406b861d02021114248848f071a113c26f884316921c3a41cc6490ea10e36004874110861864512838d09be0be4004866b0e1d0e3630c8a2501ae0adc11c8421084600243a088430e1e0dd42228453071a071c0e58863107219ec4ac80f1002600542a348398e5600644158d8b001a20e2431c16d12a51ace2a280170a850e3611c82f906ea040400487410e561ccc3a283690db61b64359838d0bba1d2443181cf031a2f5c2a248638db21b6c11c872b0e66006466381c10d021a0c0168d8a871b01a43378a870a0e0e344a1484386ea035c27389e517d2113c18983150c32185415b8c930a9a16fc3a28b97150e331c2b787188203210c004810113321d04426873d00523502426c0a31c39210e4218e070e79210e42680090202)) (q (ReplayFast.packedGroup 6 0x1ac03480290046002409b872f07220e4c23885770ae215ac28387190e9205742f381c7158a20e209bc13700121d0407283cd07a203fc3a6806b00d20184182890d150a1cf40de8009121607ec01c8402837b00243a081bd0e9204dc07f874d00c201ac0348305121a03941e883cd150a1cf406b87150e8a1d543df87188eab03fc3a682cb1a451c5607f874d0012385c6aa83650e321c3c16588e8837b03fc3a6806100d601a4182890d01ca0f441e68a850e7a04dc07380090e820eac014848b0b661c6437e82170e8a36b43aa89e519120be416c8a6e826f002438a81370e7206f4397830595ba03920dec0e507920f3407f874d0052008c2448390826f002407283cd07a203fc3a68481087a0314390813705de242a09bc0ff14321d32072c3ab075203fc3a6806b0012039409b8719108606f448580fd0e1e07ec38a82cf10da15b42f38304916303fc3a6806900c2008c01284811e990c16182862490db03fc3a682cf0c4507ee07f8418837b04dc38c80ff0e9a21b43978577004f009c01180ff0e9a0b2c0fe827103f6002445881bc90db210c1d4806910da141c39e81370e3203fc3a682cb01ca0eac03588d11176179c33348e991762b640ae48d18e9203fc3a6806b0052009c3aa85e91aaa357c3a2486d826e1c6442180e511a221b439748d181fe1d340308029004615dc2388950917703fc691874c90db03fc3a681370e320b2c00488f50e720d4401380230a8e068448d8920908704dc38c80ff0e9a210c0f0875501fa1ca41658a28908704dc38c80ff0e9a002439e8843109a242c50b84191331213607f874d08f2211e1658624908703fc3a680090e721b2c24184870e5e26643508721106b02ec4fa46a18e5e03fc3a68e5d0d411b2e004873901fe1d340118025030e1ca44a68de314962664397856d0d4336540ae418780121ce407f874d000a1c541678cdd0196276a09bc0e501fe1d3400481371216061c41a87150d96337435046cb81fe1d34004890b106a1c5424483ab00d601840148023004a25442b585e708ba0ea436548398cce1c3a41ac0ff0e9a01ac03480610052008c002890d06ba11f41c883c70875061e004813712161cbc0c38039106a01840358069000a243407f874d001211e4233874108061cf241ac009026e242c0c3872f007200a4012845d0e7a035c66b440381ae35320c3c0ff026e03943a6806900c2008c01287150806061c66e82c71e99061e0728137080604dc1d5806900c2008c01288350c92042426b8187126920d60048137108e242a201c74908061cba365c00901fe242c07e8df10e1d100e00480ff0e9a121c3a084810e720024674890a826f03fc3a681370e2a100c24484750d961cba3a8c9db1686032a365c0ff0e9a0094011894d0e7a00243a08a190e72100472d87508803106c25c8892860b11d46f84137860a1cbc07f874d026e03941d583a900d601a40308029004a10044868b451c5a11f422e85e7008637c2200c3050e5e03fc3a680230d9620d42418401168639b44748720906b0eac0728137060a1cbc36580ff0e9a0ea40358ab70e420b04311856b0bce37c2365c0ff0e9a00a4012847108b90c1607380ff0e9a03943a4802900121b2c6cc873919360c12365c0090e7a1b2c0f68738905f02d421946cb8e7a1b2c07f874d001211e43a087c981ae1efe01c848e8e6b0c7433446cb81fe1d345a187210072039c035806900c200a45c8890d1b321b2a38ec0ff0e9a2d0c390803903c21b2e39e84b181ae0c5e05980f0826f03943a483a901fe1d34035806900c204dc18b87450ad61cbc25886cb0c4a0b043908b91106a2432365c0ff0e9a0c5c3a2856b0e5e002430f86cb145233ac39e873906a22e4420d8433117a1c82365c009096226643aa80690e561ccc00c87410a1229c439e80d709ce279418a864b0ea22afc6638e08896303fc3a6875500d2008c0048025129a1d0428483f514e21cf4273840309021ce428a84a9097220e2201c0ff12e21d3218bc1890ea90c163258750826f01ac07283ab0bd200a4013856302ba1d540c4874881cb03fc3a6806b00d2018418280e5121a100c09b872f01fe1d5407e87290e9a286407f875501fa1ca418b87190dfa0572201c0ff0e9a0184035806901ca2434182875501fa1ca418b871900122d142b28b3b14321cbc233899900721cf406b871d0c260f1c1e28ebf0885039607f83050eaa03f439483170e321d34014802301ca1d142b28b5f05821c845c88cad0e5e0d2c201839281cb03fc3a683050eaa03f4394854b026e1cbc365872101ca028c05d8715059a12c2072c31701c91b2e18280ff0e9a1d5407e854b026e1cbc39482c1062e1c640e383a900d200a40128a230e7a28a47714137875615c409b44b181fe1d5407e87290e9a00240118025129a276c3a084751d5e1cf2182c0ff0e9a00a4004848b0e3236b40ae81c709621cd4397830514321ce454c87210d962d0a182c009060a1d0425887350e5e122c38c802901fe1d346d6815d1332385c39e8e0114121ce239ac0ff0e9a15c420186130e3b09e438e44b181fe1d34004890b09621cbc6ba84030cf61ce42448005133112c6258802901fe1d342458dad02ba1c64182800912160ea407f874d0e6a1ce40028715058e1a8239ac0ff0e9a01a401480250dfa0b1c240872108ba) (q (ReplayFast.packedGroup 6 0x640ed8009004500a600c81db00121d242b680270047242c43681fb133100663a4800900460064385872900121c340e380ff005203f448580230e920064385847d0212249416086290ae22b14497410980121c3407f802901fa242c3a480190e1604244728189125d042614480090e1a071c01180250e2236d44cc402980461d2400480190e160094388870d0052266406b8729038e04244858e2d14922492084c00900321c2c01187490e1e1ca4012804300d204244738b488213002400c870b00461d246ba892f00861d04386825b00522ebc4cc402980121d240218023143222c4163892512160064385870d0e5235d449781ab1979006600480230e1a1d240148019125e0424387871d0dfa286464c8efb1215042600480230e9203fc07e890b021228644cc4109801203fc07e890b003224bc01180250e221d2438680391c2e035c42182c1062e2492080c2f5124900660118009004a1c443a480430e8203fc1fa810116460bcc48580190e1e28644cc859f02120be418e8f950fcd042656b866880330024021874102022c8c179890b00461c3401287110e921cac39980190c5a139c50c859f1332191c32e80d713ca12b425e85c30b96331c18a88ec82030024084890b00460094388870d0e9228644cc8e170a72040432641098012010c3a083f50e1a03fc07e81090e1e347c2df8bac804b1d24014802508ce1172084c009008605a43a0402380861d2407280610052008c00481bb1332061c385848906c204220c3c06100d601a44868009037626643a48187058e24945c8870c830f00240dd899900c201ac034890d0e92061c38581e1050e27bc388428780121c3466f800901fe242c07e870f00861d043a480290e3a33a449741e1801206ec4cc800900c201ac034890d030e1c2c0f08749001211d4388841b06a2010c3a084bb085d07863a88748830f1d24072848906c2061a0ddc0090e1a06ec38881e1001201840358069121a1d240728361050e1c2c5c88925060a24bc1f2c84316ba315a182c00900861d041a88a06850f1d24238818683c300240dd871100c201ac034890d000a242c38680430e9203940148023058224941b08b910e1611c4084c109127106ee004806100d601a4486800512161c343a481bb05822adc49241bb801201840358069121a1c3400480430e822adc492841b054e028c3f1418780861d2407280610052008c3148109872215c420940438e9201ac03480610012010c23684790906121c388890d0e16266420d830502121c341a88b91086622f449241098e920024021848713320184035806908f22434241870b08da1c4420d86a107ca2492021c7490012010c0ed8109121607ec0c38a171331042602186cb0e91010e3a4806b00d201840148023001200943868109129a010c4978e3d0e1606ec3888d99080624341608b91124906ee004810900521d24021892f1c7a1c2c0128023129a26643868e17120a0c14484404380121d240128023021225344cc870d00861c2c01c806b00d201840148b43124a2e444868d9909621c42021c74902120094011894d00121c34072802900861c3c0c4856b0e522f1a021c0090e9200940118109129a266438680ff005207845a18711124a010c06b89391492071c2b5410980121c343a48029004604243858287125e06ec2b5872912710a1e205867a837700243a480ff121603f4387870d01ca01ac03480610bda0a1c1798b2319aa152c4868705000a266447d8921124a06ec1448bcd1d7a275a084c00912161d341ba80e500c2105c07f80fd0e1e0784388862b0a721c1427d852d02123bda3a6c00901fe242c07e870f03c21c443a4862b0e291d2607f874c8917122c3a4454b8a961eb23b7c54b0edd24de2a58de8874f152c1d349358a9626d20aecd5b02b9239e2a588e692533b240ae491d8a9630820eac1d502b905960b2815c9237152c6ee49099aae0572482cb5702b923a650a815c91a335f40ae48bb9d560572426c9c902b9210e5af815c90732b2c0ae482f934205723aacdc502b91d164e2815c8e7b152c64047399b420572397c95d02b91ca65a2815c8e43348c0ae471d9b5a057238cc9bf02b91c5659d815c8bd72df40ae45e7963205722f2c95702b9074e0e9815c83a307440ae436d86da05722efc5df02b9178e2f2815c8bbb178c0ae45d78bae05722afc55f02b914ee29d815c8afb152c2be455d8aba05722b4c56902b915b62b6815c8adf15bc0ae457f8a9615fa2b5c56b02b9159e2b3815c8337152c0cd41d78a96075a2bdc54b0bcd07662a581d88ac7158c0ae45798bba05722acc55902b915862b0815c8aaf155c0ae455b8ab6057229fc54b0a7d14e629c815c86e7152c1b945658a9617aa27ac54b0af50dc62a58578837b152c1b841378aca0572072c0e5001204dc07f874d090e266423c873908da1cf420d81bd0e5e0d44417430580121ce4002872901fe1d3416582c10e322e4439040e580120c1448580e509ea1ce2072c0e5079b0f341e8843a89eb04dc07f874d000a13d2182c13701fe1d3418287190d970b2c201873d109a1b2a201c0ff14521d32182c069075204dc07283c907a203fc3a68009004a008c4a689990a5a06f4397871d1c0e142a0dec13701ca0f241e680ff0e9a00a40118483072104de07283c9079a0eac1d480ff0e9a) (ReplayFast.packedGroup 6 0x86e13f821a87bb0f741f0854e8e531ca456386208e830fb425e851c8e7f1ed4397c64b1cb619342d68dc08dbf190465c46bf81ae38cc35f8c770dbe18f42108a7e8d7f197c32e83130c7919ce4b6800a8047008c754406f80fe1afc6368264804719cc40f80230f1a01bc3e381ab06f101be037872f0ce6207c011878d0e7e337c42b846911ed1cfe3b68673103e008c3c68039184a1cbe339881f00461e340378833101a028c43487c7018a1d043b6818b0072315c0e381ad1b0a35ec41d46738e5e01bc39f87c7018a19cc232806f0e7e1f1c06280230f1a277c1b18d408e7f008c559878c8e5f3c8443487c68ce71db4011878d038e215c06b8d9d056e154417c86190b7e113c26f865b0cda21aa139c31d123901be39f872f0fc201bc43587ab063a19ca037c06f04e621946e7884a8e5f0bb4037427380de008c3c682ed05e61f843fc827310d60c7439781c715421cd2436c239086e308c1a880430dca10d60e186d718d109ce3d5806f05e61fe413c88690f8e0bb43f0884b098e18b4323859712f61d02133c27304ce01aa1e4c2711165008e037802305da1f82011c7ab086a1fe4138806f0e820f240d9820b1296021c17a80230f8d21a617a806e90cf0b3c45741d18aea374a0dac1b503a215a4657478f82f22ffa3c2c287067605e408447498ad6189a10dc2c914b9065e1608db1063a2b8419d8669032e086c535473f8ff210d6179806e82ab076c20c406f8f56055443384350ff221a403787c70c9a396c3258ebb099e212c002876d058e100a21ac15510ce01bc3e382c1086a12a43c289ef10ae1cfc3c78a19103e1d24425473f82aa219c434806f0f8e0b043c28ccd0e7e24da3c2c06f0f8e055443382c10c4a1e14064806f0f8e055459c88668f0b10d403787c702aa219c21c8b388ecb163c325473f92621eaa0b5c17301c905563d5815502d601bc3e38741019225b20aac06f0f8e05543fc82bf1e7d10d6326886882d72084434415580de1f1c3d5832b02d618743b2806f0f8e05543d580c514f90d36604833082ab01bc3e387ab14fa1eac425816b10d224c473488650f1a028c3a082e50fc2082c4d4870505f22cc41988f6102aa10d20dcc5790ccd05ae0b5806f1bc905ae3c287f91e821e143fc886d00de1f1c43487ab03721db4002884b03b61cfc40688330e823a2c0c5853b135239bc17c88b102d6165c1a648b5874e0b6217fc25705fe0cc2458c65110d121b63b687850ff20014436884a915715a42b1489388ca1792436c8690c9a192c72d84cf181d1e1603787c71d261d02037c06f0f551cce1b68d4080df01bc43482ef0f0a1cca426c3130b962984596483b81ea03c40af8a328f0b1fe475a878d04e221345e681b30e8101be79b806f0f1a20ec42580bb10d21e1408ecc4102391e1603781ab0f1904764b38a2c80df20ec425886900de02ec08e469780e60b6a08ec27f0e7e2034419894f03421eac4ad85b10952089c34b8437146a08041a88541023a207a037c83b109621a4432806f0f0a0c74426c2e90fc101be435873f101a20cc4c480bb146a02bc4a782890e46069c34b80670b8601bc5e2478581761e140ed80e70cd61414024884d116a0cfa426c28901761cfc4068833067e0544391894f1dba28fc0778a2f034e035c06888570cea122c3448b7e90771db441d878d109a09c43d5484d85920ba420b87e090773ad443447e3819a17923d6c1090cd506ee0dd82d88f1f12244744785962e215a3a8c2f91cc51d3605d8d028e93106c44947339cde1932395c2cb0e411c6606980f08dfb28a43e345f3818a17ca2dcc8d90f95030e14c8e731aee0a64739894f053239cc53480c30f220a64739883b0e8e16de0e38289056e2ac409c89d31aa208cc03d8e9887ab18ac20b817303c10f261388a66866f01a43f286cb0ffa1bf4497887910ee18b42c785970e321f2c39582a10b72082c2db83d107aa0f241128333066e0b743238709098214cc432472b92da16e238cc2f510ed1c161058e048dfb21dc5b58d328d97163c13e864c8d431ebc33dc9a9001509f626b84cf189901a63fe87e500d22b82004c00904f918ae004895e8a97002447744b180122382245c0090f1d105e0048d34880700247ab43d9801223ca18bc00910990c160048ec482070024081404980120122143c009138d09ae004871883f700244d541e1801226520ddc0091651024e0048092830f00244c64109801225fa07fc00904d50396004894880e70024455406b801201ca034c19f125d01863fe831d1c6e018432683d1155e3132030c31d0f0a16e2021cc130472395445240298b3e213a013c4eb17d61462012c0b319c1008e15e83428017002400540198bc20c7c336400980121d2400c81db004e26640fd890b0596189400c87490012010c3a0848b004615dc38583f5005200942e380690bed009601187490012006401389990aee1c2c014870f00c200946c0871080c3002400c848b00c201a62cb859f0c962c8a030c0090e1e018400c8749004615dc02187410e160f642454061801200643a480230aee1c2c030806b00d224340218027091a03942df8ec10e0a28bc00480190916167c5918e1f1241009e00480430e8200642458749004615dc38583f5005201ac0348061004e11d424087111a1e2432013c0191afe1d22011c019004e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14741dd859704ae167404a42598c5a09642608a4a812b08843fa802904ae011442a82790c5a02542608259037605dc19f409584421fd41ed87690052095c02288550c5a0254525c27905f2096432f81630b7e301a04ac2210fea00a413c8257008a21541ed862d067e25d413c833f02a21cdc40481bb0306340403a80950dca255c5478ac68377281c0dd425985f20c6c039865f082216fc5634029909e08843fa83db0ed2095c014825887b70afc1ea4259808a215412b82210fea1cdc4048af70992130425a81270252096417c83c90f120c541da83db16210966022885504ae2bdc09484b50982132431682210fea1cdc4048a630cbe172c2e1825907921e246288a4a84b3095c11087f5008a215418d81e114de298415e878884af08843fa804510aa1cdc40488531566192c3268931155e128c266884f05f201cc16f8075043e0a9415f82bd0ed21e240b183b5194e2e92110c04510aa1cdc40482f310a62acc3268931092a2abc25484cd109e0be40b4833104ae096210ec3a705bd0616266864c808b2b2c335804514ba24c44294045909e2b2c335831d0fea061c17c8a5d10a62acc325864d095213342518169140a0b7c198881b043a088412d87891f4a01140c28f2b0131297618e8a5c95971c2459582de958f03fc3074abd82ee05fc0354ab390a6192c72d85ad18a52a1e42b81db0afe2a1c44585bf1566182c13c87a6956716c43d34a8790a6215c0ed857f1036071c39b888b0b7e1e9c13c860b0b2e2a1c61f8543092a3b0442a862d0b9a2584149861b013e0ada558c46d0c41215e42b8a9f9f5e214a42bc2f510ad283e07281730679215e54f87dd141e15cc3c487c30582210c42b8c8310a92a7e5078571103615cc3c487c30582152c15380a3153e03940b980c8953f054420b89eb0ed1215e42b8a9f141f283c3e14a9f9f5e22e617a885290af15cc09b85710f12206c0de8857059a0b0430f87690f86385c7188b131091215e3d38571103615cc3c4813704f21e141a1833b0ed20c74084831f1c2e02540438849153e22e442b8a8695370bd43e14a878b6616ac6294245848a01aa419c57510652a1627e866a83f301140fc4a7d8c96214a538c0a3016637543e14a6f8c560cec0bf807294d7120c236836e94c318b432f85c314c60ed42f68737101200a457b84971082292c03a807314bb0bcc3fa4a4b987e23b4370813b056a0a4c7c0854494732abc26c4a33894a1422515c40b0ace11ac1b6878f11ce14dc54583608f1f05fc0bb878e945313442658e1291c30db4569856711c1285e43c8a1592621ed2503c17f05060cfa4fec35b0da61b824edcc9f007d2746062896c841b08342d6822691f7121c47d49cb88f218824e4c36507ea35642288453005e108c27483dd8cf21a02037c3dd00dd21b61ee886c90770f7441d45b787ba16da456c3dd115904361ee810c88530f74214474387ba1d0a4e3c3dd1a5527161ee8d4e937f0f745eb49bd87ba309a4dac3dd16a5226e1ee889a93570f745dc444b87ba112a452c3dd114926861ee8b0a91b70f7446d48a187ba22824bec3dd12f926561ee8d2e931b0f74711472387ba1c8a4bfc3dd191d227e1ee889e92cf0f7467e496187ba35a24afc3dd1bb1223e1ee888e8df70f7437d495d87ba328a364c3dd0d9125661ee8c5886230f74188495787ba3112476c3dd11d9254e1ee8bde92a30f7454d43a587ba0e9233fc3dd0cfd1b961ee86e48dcf0f74373468587ba1a12349c3dd0d25017e1ee805e8d230f74348494d87ba2d1a370c3dd0dc11a061ee868092930f745c4494387ba2d3249fc3dd164d24de1ee8a328cef0f7433b48cd87ba2332494ce7510a1247672c89ad191207044de490d880a14da1a6c41b06990e2e1ee80d70715010e1ee84b9146a308c51b804292131d64002879c920b09fc19d429589ee0f7437b86f50db20a5437248f382ee01aa477c40d02fe008a473c36d08d60e3a472c36d0a722a3471a48e1881611dc27c836d0a72390208ac4cb0a62002c21f886b094e03140a08115030201ac1088ae091b3132c1d948bd880a134429648b389a2132c49448b186da2b4a435c531012a14b2434c2c110cb11b4312481f8d4e207a42bc5ff1d81212e24386249067102c30943dd87ba0c5a40fc64d101b396c26683b28ff3134c32647e18a5a14dc0a2817f0f1f01ac07285df0c2114d6242817d0a6d086e2ba821a8a1b0b243c744938a1a124a0c1c50d0305136e28684da89b3143426c448d8a1a123220ac50d0829104e2868412830b14340c245098a1a1422283c50d0a0d008e29a80228a5f14bc01145338a66008a298c531004514b629680228a6f14dc011417b82f6008a0bfc17f004505d60ba802282ef05dc01144f989f2008a266c4cd0045132e26580228a5714ac011417d82fa008a292c5250045118e231802288df11bc011446b88d6008a242c485004514a62948022880f101c01144118822008a293c5270045103620680228817102c01145238a46008a290c521004513fe27f80228a03140401144fb89f6008a27ec4fd00451016202802289a3134401144d589aa008a28fc51f004511ee23d802289a7134c0114487890e008a236c46d004511e623c802288ef11dc01147c784b617ea3d5c27f09611e3603982d88907120c011476d8b3e17da1f0c1bd1b31) (ReplayFast.packedGroup 6 0x4189831509ce13046118af7089a167c2d28b028283000427389b280630004186830305f2139c1f38031034620dc1bb877d0f2205043bd88ad089105063bf864d12060b6c4e681410a950dde000830303463c64273800105f20c0c186863707ce00c40d1883706260c54164858909ce3c1c2228f0b0f56236c28a844d00be1c1c1bb884f066e194413e85830ba6324c30a899507da29fa1bbc44d083610bc1bb8a7e91b71eac25484bb109e0cdc32848378ebe1d5c3b8827f106e0cfa0d1c63700020c4c18a84e7034625fc22683f91a6122b64988a528d8b0a94358c9030ebe0af43ab45898efa1f4c48287e4889b2b4428c4449949e253a0f5c1bf056234942b140318c6e0004189831509ce00c40d183f915a9068e2738f07088a3c2c0d18b9714fe299468581a98b8634845b184bf0a29068e2738f07088a3c2c45640318062139c78384451e160f9c31b864100020c3418181a3137a0ac40e0844f08a6108c0d486d71c060da20d4c6c50cea06a417b41a389ce0ab478384451e160c4c18a830d0606255c34886bb03d6068c227844d0562099456b81e883471b14340842303460bda0f5c31506261a4435d868706062e5c5f482b104ca3bfa018c4e700020ab4783863706260c5446d89570d22017c374870703d60adc0f380db006229fc30a8c930ba60e7c1fe86b08063139c783805f0e0e111478580310cea112422686151926064c2c485d28893139c78384451e16112456bc37b0a2a12fc564c9950c3507ae0008313062a139c78388db088a3c2c31b82b1089e114c21181eb172d236e273897f1e1907ae0008313062a0c0c46d81eb12fe232e3488ac88d631454093851a87cf18dc0008313062a139c22280d71e160ab4227845310c60adc2118b9707ce232c44743e789ce035c2298001055a0adc31b844f0c2a324c18983151e0e218c02f87070d622e5c2228f0b039e063445683e70ba518de00084e70c6e035c156844f08a60adc30a854d192518de00084e70c6e26ce0e3898b055b1864156844e93170adc5d38f588c6f18dc20d800109ce26cc15682b11eb118de000830d05f218dc45a80769133192c3268e5b0b52226231bc001061a0be445a87b70efa1f744cb875c8003279427384451f063c2c442898b0cc626bc06e80db0c2a18dc31a82b3089a08ec2a683f30a2a2b5c348805f14fe265434386b1077a0e1446d803b0002073a56bc4e7131618dc7c184451e16198c31a888501ba26bc159823b0c2a11342a683f315ab059c28d4ad1810214524dec4e71e6a25fe2738f2c92fb11ec21f496b8626197a11bc87f06ea11e45474131862e20a401c81c718ae3614569825504b604c44b580171bae0e12098c0f101e6004c0e388171d2e226c6ce8131046d25ae40b8255126e062c387488d81ae03546358680810b022c04283928d7332847c782b301a2223211bc8170ea61a4c364897c8323308c31585a5074a1b8445286b912d606440e08205046e0aca4b5c679034a1cbe14881c1032518ae6118c3f0a86304c1ab88a48ab7223c0f341ff8c5609c452b8073010e023411281f503fe066c2ad456b85b20b7c18d89cc885b1ed443f83750ad61cbc21688548ad71e5c5e08cf2885b21fc70f842d0fa20b04311896b0a7e15aa216c87f0c9a12a40d580c113e620a44b98d770eed03b60d68b8681d3304c07681e5034a3a5c33c8ad115a61a04216841d179212ac074842f18360ae2216c9590bfa34f42fc40ed95a209540f18bcb01da2f2425b87f1137903b607480ed085a0adc15c8519027a25fa568cad318262f8c56881e9034a095449b8d8f0d252b4e0198cec95a32f8c0f581e704aa09740e089371b1a223a560c2891aa22b0415b4acd88ee28a429b4acb8bbe179a12bc3ab04ad29de53b8aca9523102c5484acb95961934528887e9597200c565885500160b943f58edb1b8e133c10a8e0495973d6c3bb8005100629de15e8e0e8bdf0d941a88f0f14ee288c2a78a2f13620dfc09d823b136e17bc31d4ab39bda1512547c4d310312a1e5468c1094fb13f4236845694e3137c1f5852c803311ac00c4a6190362a1c6054a5d899a135462948f382ee13fc0114019881613f4477801911e6008a143c2bf050d292e2ba827f1521276e5ae8544938f01d44d04975899a124c54648598aee120c31447f5938e2b7c7564095812a1e9a024c2bd06760cf44ba80488dc70c742da46778f120af47a845b5857a0cec19e81770091095e1d884d8812b095c2cb809514f9152613a86e287b705dc0bf81e102120cea184c22d044e021c122425784ae0254429425983421522122c1430489095e325802980521f7439b8809012a214c2d885b50b5a213c62984950c9a12a426682590ed2058c50282e51106147428c87f507f20c245e5854304ae005c3c489db14e203d2184cc5f051e2d8c33f830f06121be451284f684b30b943fa82bf16cd095e62f89e1187e06b43498677014a19d2110c57b0ccd025601482ed0fb901161b68a8c80532b2c022885504421fd412b83db0ed200a413c809504b21e2415e885914dd096642a862d0c8e12a42608127025227ac077881b01ae102c42481bb88d614b204ac2210fea00a413c83db0ed2011442a82570b2e096419f809502ee06ea04ac2210fea00a413c804510aa095c1ed87690b2e096419f81510982)) (q (ReplayFast.packedGroup 6 0x328411e81a5056e221c4464a7f874e1e74665875902c61e7c15382a512420cb405187330342062c0e381e5111608d453dcca7129129563da80010f521ccc51d81890ef128ee1d389950f39052e0a585068b5319343258e5b099e16a22e9cabd0a6214dc28085d2946717b449385750c15055e0b38157113d0e9e1d38ba094232b7c53f43a78c9634741d345a98b1e38a22d1c0af0cea28442d1894e860331e418082b482e305c45ad43a78f5e16a4213800503ba1ed4172879b0c9a192c4e084a309420b7c1d381b8937305a419889b901062e8c07a49b181aa038c275813e92fb0d6c00a801101e9247600c87b29213337c29c4819829628ca017c001171a0c4c271865f0dc208ec2e886d91d2e0acc1b582910cf2258401783808feb056c61447c99846191c2d286e68d0f0af417e4645932a1de2317c163098227b405880f30a3a028c1fb82ab129a36e2223c02f087b00d449b43278252049c077425f8fea1ebc32687b30f92097c23d8da70879097e40c87a90fea1ebc32687b30f92039c6c8834f06aa167c1fa85f714ea08d438d854503420374343879f0e36111c193825f04ba01fc3ce87790a3a29543228eef0f310c9e2748adf0d2618bc193468787ea3514093851481bb0fd42fb8235070633640f1803b0d0e1a4406e8f08829f19a40a785068feb17b43e087f491d7270432747f5937a1e6406287b310321ea43cf871b11d639dc5118365039a072c2a784430696151c2a18381136226dc2d2800f0fe923ae062897c90330dd440c87b308d223aa40cc469103123ae3e4843e8edf13442658e28849f177c12740198ede1e64060801891d3107c475844a801b003400981e683e30a4c0f8476f91d2006405182a7057e02d43ac46438986150c60986430eab010c22540198032131c6b346e38dc61dba34fc5f9159217da1f3c4c715ed0b9e0728aa68033167c2ce8018850f102c242802280870a4c58d40198f5e010c3ac84270f3e1c6c00c862d04722b640ee879d050e1de460982e702fa0f9c3d08f5d147a107c22543e78dc21b641ba840b090a008c29b84df09523b4c506836713bd0b9e60982390c5a1e7c38d84b91476009c20f891d03210a1e00c8427008608e43cf8ad903ba1e7438d86e112121a7c3d787590b2e249c143883304360f9c51d81bf083e3432143c019084e010c0ee879d0eb20b244938f5d1c9a05f41a14019803212e43da87af00861e7c38d823915b2393451d8a0d0dc20d441ac8619083e1ea434f87a10cf234340df81c103961de42bc8754803300643218a3480331ed43d780430eb200643cd82e70f320a1c47449098c320a441498dab08650a1e0be828685cf28c417887790f3a249c164817d14f5006656e828f0f5e0b9c3ce80190c36106c3d440438b3a08e4002859700861de42cf87af124e24244198add9eba131c21b49098b3e010c72684b906b2058c45340438b3e1c6c3cf8add15b21b8436c86e50f5e010c48489f501ae0e2c65d40439826010c5c5829112ae0c42484c4c701ce24243d484270f3e1c6c21b886d14563d7256ec7b50ede039c1a9890895b3130c60b4ad7867a0cec0bb80e48a1311942844ad1877e0eec1c24ac98106227a532c4630875294e205852c83330664490450986da179422b814d0a1126f617a87b29367058c5024729826e1ca439c45a98f4e193472d864b099e38a42d48f8b167d269605a89f2932b3a4c490498b87ea25fe46989a4920b28c43bc48e985e61e7246dcc951e1d218e2438970906f133c21d47c9818a0bd43cc476f85da1e6a212c48311d1027e04f80d708491c1e3c982bd1da1129e55e834082f71844309858d0edd051e0a384a6820f137c46e4041808205ec08346578082333a31bc18b001505d60bd817500d5174e206806a8b1305ec20680228a9b11ac2f2454b88ee1126205853684df3a3c00541d382fa0b2471c411b8382195c159400182360bd400041418846036c22740018a9a00c4000830310020ddc08d828913aa2f9c189831509ce054418285190772146c25784490342162443b826f03a605043ca82c903a2209c1b28a2305622fa20e9c8770342152c13782c90ad2074c0fb458989ce0fe40d48995192515360188001060620041bb811b05f2139c224833d0592152e0d5879487cf046c01883e71dea214a1f9c2c906790ce6164833887cf0bd408d437782360bd408d8031194a1dd20d1c62d0c35046e0d1811b0062000418983150606139c1bb83e70982200442983f3054e0afc15e87750f2a035c0a088631b2d0fce05180c51c3a1dd21f3c1a306ee00c4000830309ce14640b183e71bfa20043ba8ccb10a50f9e000831509ce068c7838313089a1a443748515088a3c2c08d83e717d2299415881a907fa0e7c2a983f287cf139c1568313062a2e5c2a6898a86ef139c00082ad1e0e11147858313062a106c25d842f089a14541db8ac88237046c273837709763cca08dc03100020c4c18a83030236200415f82bd0eea1f243ca437780620f9c42988090e6e0dda1f3c03105fa0f9c3ca82a7014603144f6877487cf000418983150237139c2228f0b1e0e046c6fe433984fe0ce20d1c0310f9e1eec38f81a30f7a0dde3168c9300020c54189811b8c5a139c26088c71c062bdc28a811b0b0a0fb479d88ec84db09b418241a38f761c7c01887cf06ea) (ReplayFast.packedGroup 6 0x18c62268e47160518be650895684e71894165877b0f96179413987cf03121f440048e1f1cb6193439e8bb684e71f2c2f2859f0c3a18bc3e18543069618c43f387cb04e61f444918abe8c6318cc464843a8c5f1f2c31282cb0ef60b343ad84c70b3e1eec38f8e550c57191c318862a8be323bc3d645e5990a18822daca090ef516a66bc89aa8b2b102c2b388e68b0f0afc0be833c8aab0d441ab898c8a9b11e4312450b868609c613880088a0f1b644df449b85d201da040c0350706020407944218842186c24d8eac89d31da4231876a895f161c372445188a2147222cc4e31a4d114624b851a88471a1451043a7895610ba1c6c23d1cc10df660a85530a9e08ec5c685d50c761c0427286e4829f17640a78c7286ef118c6644327883a12cc21742ad8d3a343214ec77706ee1daa12fc4df0a6508464f78f3880f31c8c5174019973a227a004c07900121e9c00c87b304221e645748759016a22a42a6421180121e9c06080790f42006468187b280130024108829d0eb1084603c87a104221ecc1d3879d04be12a426984cf06fa2814092890519961e62004c2110f6601e43d083a70f3a28ec3cc82e90f361fe43e0829d0eb2097c2548a0502a2002214ec0790f4208443d987f90f8226244d9426b8dee058c144888313663514257896709ed08461d3879d05ea1e6432283a70f3a0bd43cc8ccb0eb201e43d0879f042209ac6288e330146035c3d4846311ed09ae3cf80790f420bd43cc83a70f3a332c3ac821100721c6c13589eb1c5e03c409380cd01ae1ea4231845b09be13f43da862d15ee1984723865d05621a440f486bb0be20992135c039014602c409282ab01e606844a68c30842300e43174079874e1e743cf871b06ea08443d480790f6609ac3d3829d00020ab419380a315be1d6406b84910ef2331c1768d61014a02c4274888f05720adc3648619194208f422886d711390c9e15682110f520a7413587a715be38743ac42ad80f22bb214ec0790f660ab41c687b504d61e9c23b82110f520e9c3ce84230f32332c3ac80d715ba0a741938af6884701e44de438d874e1e7403c87b305da0d4c3cd42ad80f21ecc176879b04d61e9c10887a9074e1e743b782f50f32332c3ac80d7055a1ed418e86e3118620e456c8778855b08443d483a70f3a09ac3d380790f660bd43cc82ed0f36332c3ac80d70ede38ec55e84cb095211dc1ba865315ee0a743d7840b1496008c3bc84df0a1638cc4428453055a04b41c6429d80f2167c3d9426b80f22472099c6670cd20c84283407982661e9c10887a900f21e64325864d0b2e12a414e8a0c833313842cd413380f21e6410887a9074e1e743fc80010f6a192c3268e5b099e0ba471487fb0f3501e610887a9074e1e7403c82bf0eb216a43d38bbd0a9901e615383a70f3a265413580a304221ea41ba879f0e361de40cc875901ae0e2c099836901de03c436b8079005a32841c6426b814608443d4879f14761de41358759018a2c5c3d3426b81ae04cc22880ef01e218642118079005a223c15b4211842211cc3ac84650f4e11ac22283750f3e1c6c25d80b502c609ac3da89b101de03d45d5891f0a32147406680110c32137c03e882f154e233418989a084d7084423287a708e61d6405a80190f6611ac1d3879d0f3e192c32688f91cb60be4084831d09b201d43cd891f15860a3c1ac89a104d509b60b184bb01760a2457889b1146202dc0d38bc91caa229c28e89590cf20fe44268680842308443d3891d0c96165c10887a704da1d642aa85450342150c1ac835708b21de405a83a70f3a1e7c38d85950f320a240d385b5175610c452d84b308521ed22dac0b506ea0e9c3cf871b196a26340df81cd0f5e249c41d8575197d16561d38a0b0f391556136873288b308443d3826d0eb202d41ba8a31122a1e642a681630fc603ba136c26d0f360ba40cc879884db09b43258e5b15863e2a136c211074e1e743d5877904da1e64206c2bf07b109b654c87a6842b12c41368008842311141ba83a70f3a1e7c38d82110f360bb417487b30f32332c3fc875914762a143bc4211874e1e7410a8799199608444a082df0d2e11640bf840d0a6e16543b74459874e1e7453f82bd15d619343258a550f61085617a85a90f6508465778921074e1e7452d87b51996235c2f2870911de116403983630b6a0b643bc8215042215543b78abd0a961eba577c3a70f3a332c46b85e50eb211141ba879f0e3629fc15e8ac90ef12bae3d98aeb15db26f43cc4aeb8ef200643d3844506ea0e9c3ce879f0e36332c3ac8a8595921cca30bc5c71732185c69f82b516c2198a52dc46b09fa2a1447781089363056c18a89b091533d7448f454d8f4e192c2cb8e910c96165c3d3837515d61534325859714b61de461f8c1306ea2bac3cf871b11520be432684a907a2133472a8e290cea20e405a8c5112ae1ed2454c6b905721ab42a281c5034232cc4544a5b874e1e74325859714b5153606680d70a9a1ea2575c3a70f3a24543bc8a5b857a276a48ac79f0e36304c4458aa70b7e035c52d8d9d09be0be432d866d0f6906660cc891495d324540d08f5e922b0e9c48a879c943f130450f4adf874e332c3ce4ad9838e367426f8ad895bb1ebc3d480d70a96054459b843e95572aac56cc2ad056d2b260b18ca7154f071c44589df1d2e0d9c36b86b90cea))) (q (q (ReplayFast.packedGroup 6 0xccc13c85730ef6117437e8f7e88bb0e543ad80b5029e0f843e582790ae61dec01c8375037a187c70b8aa90f890cce0a783e10f9609e42b9877b072a1d6c1ba8332872b02e43e8814f0c3a03f43dc877913e21794240845c84f3053c05c87d10c3a03f43dc82790eb61de44f8839508bb3c443e2427987c21f2c30e80b90fa203f43dc814f04f22ac43e28e170ef60f2c23c8d950f8509e607383e10f96187405c87d101fa1ee40a7837508ba1f147d888bf0f861dec004827918ce0fac54b888a88bb0f843e5861d01721f4407e87b9029e0dd470b8a1b0ef6288c2df82cb04fe06fc3088e510fe610521f0c14f01721f441f0871b0c4e11e422e43e1894e187405c87d101fa1ee41f0875b059a053c45b845c894f187405c87d101fa1ee41f0875b029e0fd43e789f11efa1f121f0c0b90fa2053c1fa861d01fa1ee41f0877b094e1f3c4bf872a87c3053c01c83e10f860fd45d944a7829e0f8422ecc9b0f850f861f087c501ae129a1f0c3e108ce02e43e8814f06ea187407e87b9019a11741b181bd0e5627643bd44a781721f440a783751c22053c30e80b90fa203f43dc872b0f7e1dea1f0c0b90fa2053c073861d01fa1ee425389d90ef60b2c1f088d108ce2fa43e243e18bda053c1ba80b90fa20f8479244a78bda039c0a7837501721f441b18ef31b323c92203c4b90265100618a8957111e361a168c88f057218bc15b427383da053e13987bd08e21f1423e87c308021d6c24180b9128e1f42099c351182623a421740b981721d6c20082d10f72053c3e585e50fc612043e281330f8510063de848904e50b4605c875b14321f0c0a787cb0bca122423a87bd0f8a04ce64d876e8173053c3e580e705a2100413980b90f8a04cc1fa862505961dec01c84071b322ecc3e14407880209cc16881330c4a0b2c3bd814f0f960d8c4ec413385a202e43e284fd0cd60424200817f004621ac1e3866701ce188431282cb0ef61ebc2ae85dd150e2eda05cc40104e60b440a787cb01721f0c31282cb01ae1dec70b813308aa129c20345b581e2127e09280f2880f1d1441c866b093e140427d806b080e2eda24fc8390e8a19ac55e84fb0a6e13445db445587ea287a099c40105a209cc05c862505961dec70b87c3088a0dd43e7871b151204cc2ee8e8d176d02e6200827305a2106c1a8845505961dec05c875888ab1894200c40109061ef438d840108da1f1424187bd08f21f0c6ca82d1080211b43e284830f7a11e43e1872b0ef602e61a8841b0f761c7c21980b901520d4420d842f0986112a200c455029e1f2c1fa8401093e177468387c3143e1f3c3268e5b1e35127e24f84671a0e1f0a24fc2d10f8a19a417c831d1f2a1eda200c4010f86119c24f44a785f20c7415a828f0f6d127e3e2814f0f961eec38f848d86ca2e746d780d7039607344e44401829e1f2c64d8a2f11a61f3a168c14f0c3a1ee400281550f860b4423c847d093e1ef2168c61d0f72055407382d10c49053e30e814f0bca1d6c20083cb0f3110060a786250ef6053c13983750e2a17943d8875b0667385c3e28fb10f3d053e199871d0f721ed43de84010f4e22bc3ad877b029e1ea2200c33310861ed43de84010eb62274200875b0f6a1ef419985b5084e10043fd87b50e3a1ee41998445091a1e743bd827f1bb6129a3cec4010f6a1ef4199879d108510063da87bd090211d424387c308021f123fdc3330f6a1ef442188470eb611d43e28cdf0ff5211e3da87bd0666210c423889d8f8622bc2338f7f0ef5211e38e87b9063a1edc14782f906661ed43de8a250b6b1f1423688af0b691ed61998bd28e3b0ccc42183330f6a1ef438e87fb915e1dea3dac47d12261ed238ec7e30f8a1c743cece170eb50cce19987a70eb50cce19980e70f3a0b423f1c46708ea1ed63e180050eb50cce45f82cd0ef61d6c3d482cd0eb60ccc22ac7bd08fa11c45d887c286670b3430f81db06ea1ed42bc87290e72123422a8ec118e619b45db83331ca11ed6166875b1c2e1f14233879e8f631d6c3d8861f090611b4535879d0f7a1f1439c8e170ef51ec63ad861d0f621dec20c83cb0f711ec63d8875a8f6709e400447af84e60dd43d7875a8f6309cc1ba87150f5f06f453e8f7e8f5b24c400447a983b6120c2368a6b0f7a1f1470b81d48f4f187438e877b122222ba38ec1db0bca122424084751cbe1ef43e187c50e3a1e861b288da829f1e743bd814f0f3f28243e1479d8c3a22fc3ccc1550f71053e07387cf06ea1e640a7879b89ae29623ccc1db0e520dd454484671efd053e5db8fb1029d127e3e58e6b093d1de624385e48e371c6c23684790f8a1f0c3b7c41b06a21d663ac84a9085d1d6632687ce8e371f3c3fc87cf0f8619342f2875b06a212a4380c0b5086d189e2f286270ef606242cf862d0e0233043e1470197ee132c26886bb8a722eda322c62d0c8e17dc32e84a914e1189e30e80fd108e1ee2026c06302e6053402645e581ce09cc1ba86270f9e17943e886210c4a0b347cb87b9164215f473587cb04e619144698a748c8b14e472d864d099a2eda2f2c61d01fa1792313c2f30bcb25c43dc42738bca1ef430e82730f7203f43e886bb0f9e189c3bd86450dc716fc44546458cce0024325864d1cb616b432246278c3a15dc0aa8f970c4d1aee139869785e61ee2322c4a1176d09ce3de898504e5) (ReplayFast.packedGroup 6 0x1e44408874706b20642030c0610ee20e6c17780610ee20c6410a87fc80c3018443b8d3300c221dc17382f30ff909f64bd800880c3018413e887906320d4c3fe406180c209f600287c1109d0186030831910221d1c3fe82bd0f960a2405984af04da213c3658009124e194414f8a2704f901862dc8457109e0c6418588110e8e018443c826d095f192c32684cd13810186030864a88af0c6418587fd0d960b9c32887cb04fa0a240598009124e0a7c1078af4878711bc29843b986b222921d1c24d0af50c6618c87e507721f2c15e83a287730ba43f243a385d216e218cc7fd05ca1f92187cefd0ff90c2e17785b885cf3a4c497417385da1f9a081c2c900da05cc0814209841200220fac1f503ee011c1b8423b847608f4596405780b2015c27b86f70df21b6437783670baa153a071c28913aa071c0718a30844b0894004411989c62fbc5e481190a310a7631a8bdc8297137c27f82e70cc104c6062867280bf0a7402f40eb93a22c8a02fc1c71cb20a3c4eb814b00be0ba43e8809f857e336a02fc1c7073e0c3c14789d706160be44ea82b71cb227844c1888b053a1ddc0a5813110fe18cc075805f013e143c18c86470b0a18ec01980831885027e06b80850a3a114437b86f5097a12e404f84ae81d7071c0a880eb189607a2098c1c71cb20a743bb828f056e27544f08a1715a604c41ba888c8633071c56983f51119017e0e3830b0a360ee41c1831900be1a4436086e907fa00e4600439f868e154a1c1c0331e5a310a18cc1c715a63514446430f851e275c18582f9038e39644f0888b0b7e0bb418783190eee21fc17487d10c9a1fe472d84a9099a025470980b50b063144087843706ae2fb218cc28f056e19b427e879f112e1dd2187c2e9051e275c17c81c71cb20a740a585870fa10a761478c46843323140044217883a2e0c35186e68353078419f414b85f6264209fc64b0c9a1334648412382fa0afc08dcaad0011042604a87c281c706ac00685b6810b251428d407f88c63502038c6d70db619d4342800d1715016e6c28c37198900c634286ec80072dcc32680030eba133c3b484a10762192c02d85970ee601c4187877703722bec33387451586042413b8a2f0ec614ec2ab855f0432150c572834b0109000e25183b1155e250416f8319033e1ddc10b805b12621dc43b98031000501c6325864d00b601c43b8807b8b620022038c773099e1e7c2f6873d0eee0a7401881bd12e9016e325859715c636c201dc2db05b224d44dd814b0cdd00c61ba87790ebe00c4329879f0bda00ec14e87570ade0c3c3ae87790ebe194c02d836d0ca60be418c85390bd2158c0df82b9056603347a7403b8ef21d7c329879f0e261d8414e830f0eba18bc3b4803b00b70b6c46b8819105d00ee17c807300ea00ec1f885a110820d5c25b89fb02460f0a01dcf79076a3a1c27580e300b6198433189af027e185431a811b01b2304c452403183121e7c018832b0ec200de2e38d3f0b9211641b386db0db21b0c4df85f70bf20fe413040038f3e0cac3b0876307ea000c0c485c71ac611642fd85c90b2e16642d086e50d7a098403f8e0a80071e7c3b1861d07ea17b401887130ec2000c0ed83b50b0200dc275805b0a3500de1fa803b006e0e7c2cc8b10806f0fd43d883f51486097401b85fc80770e741d184590f7e16fc5218cef06c606fc2b140038f3e0fd401887130ec2000c18a831300760e741d184e30f7e14547968d3080770fd403d85c30cb600ec03881a880071e7c1fa80310ec23de4001863500f6195401d837f0a860cbe283836a80770d3c1aa86e50dae1a241b58ad500760e0a03dc5f70bf626fc36c868b06d60dfc1c1835500f600ea001c79f1ef20fd401887610cc2197c27585c30b96000c1bf838506d61a6c2838cd880071e7c3308f790eae1d841a783510dca1ab44aa875b05122cb40018b34861f00247a58009061a18e43cf8653053a1874389876112621dc45cc832f061e2f9432f8f7909be170c5b1845716ca20ba22bc7690ec6124c1a88b9b08ad1fce3bc875e8fc7019403681828f7f0fd43dacaa511d91ec634d86851a5a1b9a33dc67b00111ebe3b2880c8f53036c05047a789f214c23cfc0090c9619342d6880c8f3b102c2b3878e88131024004479986ae29e451b47798ef20b943ae477980120bcc3ba81dd1cce26623b7c4d30eb3256c00446dd89a21b72395c5fd046a17da38ec4cb176d0f8620583e0806f0dac34d86d7006e2b44372471b89d60c5463c80e300b604fa37ec4a1004518be23287328c4f215c427461f9b46008a2f8c97b125514d620585348bcb133426a8e248abb13ec2f844a78b7e18447288091882a1fcc032809103b306540ec448f8c3a03f43bb81db0e5238040e3848194461daa22ec00b04162cc426d83d107a608aa20cc4190ead1136773875e88070b0420143e182ea008a1cac4bd17850cce2318e7884f313c433042739c8e1134349414f8c3a02e43e880fd0f720f843e582790e561dec1998843029e0b343ad871504e61f14504846c84e70f843e582790c3a02e43e880fd0f72210c166833304e61d6a199c14f0c3a02e43e880fd0f720f843e582790e561dec42182cd0eb600e438a87c308f2119c3e280d7091d09e61f087cb029e0dd413c85730ef60e543ad83330f863ec47bf433387c21f2c1ca875b029e)) (q (ReplayFast.packedGroup 6 0x9220b5c7ad0bda023c05c861d01fa20f40aac03b029d013602688fb029e17b404780b90c3a03f43d6883c809b121c166817d0c520d0c0be80e50c0e01340114137867a05ac20b40b98f5a05542f681d5011e02e417184748173122c222836f026e02e42f681d5011e0b8c3d08826826f05544218137059e1ce223ac85f08ea1aa205cc1550902326405c85ed03aa0bbc047448183aa1066774810882ab17b40ea808f0f5a055423882e385e20b8a0aac7ad0bda075404781550eea106445782f11f2d10660aa87570bda075404781550916123c3b141559c0217b40ea808f0c3a0554394803b0bda075404787ad091618740aa841909020a9a245cd750f5a17b40ea8d89007602e404782f108e1120617880b888e31dd400288528373137c0dc4455915e1d5a226c483130907563d981d5089a23042b884550c45119e3ab878b1aca1e5222acd7510ae11c405c8ddb08aa11340ea82cb08ce3bd43c5447185822f4a22ac5710906174c2ae8a90889b11343718578889b187439a87e700760ba405c41d583aa0b8e01d80b883ab1134171837506de076c0ea8455038e0a240d589d703ca0be4751445586ea11341b782e303b6075416681c70902113467f82e2889b115413f82cb0ae6210c6ed848b03b2023471f41d983b207f2171c8bf06ea0dbc0ea878b05c61d5c3d9844c85c71d44171445593e21152233cb950f05115601d80b905ea115222ec4710f49115605c8e010f5a3182226c2cd0f0905ee0bd8340880701843c8438786a2112a191c28f18f23172163c41f015a10c208ac4eb1c92242a01dc403007604540cf8ee70191045601d8095000a045416387710f5a00ec04a8005058e1cc208ac115058f0b1c1ec411585e604542f6861d007602540028b1d0eea192c0b48e5b0c9a0e6c1d984a115f6199c5a4824d0af6293460f875685cf0be433d42218b2e30fa098c3590aa900ee01d81150c3a04c4173843916862c04110845d02e62002173c40309d60c8a110c03b032f192c1cd8a948263067c098864d193200ec08a80a3032e2d0c005844d1d12058c3bf89eb0fde38743fb82e70e65065e01d811508fa065c047844d100211543f74197826218740cb8db10fce0bb45e8413182621d94737864d026304c411043238076242a110c03b022a088464e845d1b62242c401808f089a20040b184c108ce21c43fb8621087635041c3832288cf023c401846708fa1fdc3f78d550a75088630e82210fcd0c8e50287ee844300ec6d882ed100100ee01d861d01fa088476d42c58b621c3a110c03b0c3a03f439f419f89d6002a01dc61d19320c5c08a800b036e208401d82e708ba3c5a01dc61d00160f644108c99058a10640cf853d062e045401d8d7505e60a9a01dcf1700760b7c191870904410a9e153877485cf119c6cc81bd108a33c20fdc0c5133104563cf81fb0c3a045478b42a790be385c4134115854e0b9c04a8479022a19562d8800a822b13ec08a4425854223da0fdc2e7012a07ec40081fb011e167c23c85430696242c21d84cb0db90b9e0fd8655000a20041738cb10fed0f6e15581a11b790b9e1ed82c503f600143bf82e7054e13f45b442e783f600141ed82c50efe1c9c3f6842505ce1fba32ac3db058e1dd41ed82c703f60bcc3af43db83f6153431288f1012a121c4cc8005121507ee15382c107b607ea153c6550c4a11e432a867311e221a415386c10d161c42360c65509062db234dc4830f4919ce32a867310061a6c3f7854d0c4a11b43fb868b054d1a6e0478859084a06243bf46918eca193426684d517b51a2e05189f5012919ce30e854d0c4a121c58e466f8eee04dc7008e1710c1195630e865501fa0b1c58e82f30ff221fa330c7f9100119561608803011e0b1478a464383120c5a31dc039148104c60db800a801304c400440eb81d600220d4c1a9001104fe09f80088be317c4004445d88ba0022201c403001117a6579800887b70f6c00445d5958e00222dccd43001116de53780088a931524004420d841a0022014c029001107fe0ff80088b6727440044309861200221eac3d5001116c6382800884cf099c00443c9879200222d6c8bb00110a1614280088b57238c00445878d9a0022183c307001116165e680088b032d3c00445639ba200222afc9a90011155e58780088a2b295c00441fb83f60022287cb25001107860f080088a0f299c00440ff81fe002227fc98f001113ae4b68008895f258c004445792960022103c207001109ee13d800884d309a4004420f841e0022111c22300110e6e2d68008843f087c004420b84160022115c22b001108a6114800880a7014c0044227844e0022116c22d00110e2e2d5800884ef16cc00441b3836600220dbc1b7001109d613a8008848709dc004406980d2037c12181910ff90d4e73e8ab286330c2c6f78e4c861712e456d8e4c84870bcc43b40df8f0e12bc030879100d2213c609805f0c9a037c121864a83231dc415f8b6a81bf1f94030879110221d1c06f82f91169037e4eb8d9d0526328434e80df0276264a034c84f032221dc3c380610f22001440887471826071c68b8e970342069433c830b10f201a44f08c5f0d0202d4628430b80c21e440e38e970e8e204433c89df1116174415580a307162524037805a85cf04cc1a886428323213c26380b50472395421b82ed00c2) (q (ReplayFast.packedGroup 6 0x67e00a809f0eed03e623e887914ee1e5c23682f305ca21fc3f580f902d2307c3268e5b05f228e207cc46d10aa00143bb8a770f2e117423e88790c3a0bcc12d82e510fe336c3f5848509020d8416286510b2e17f41f5819f01f20e641c884f50ab10b1626682c4890313542dc447d9db601ec32882e50fd6002c23cc5b104162cc2236c73f1db5119e6a4883688bb00ec43e44578b3e131c31544558eea217c7ca87e888a301dc3be82bd0f6d08ee19582c912061dea0d4cae1063a19ac1048501157a06a2119c23b0bf208c41198b2c885b213444f85fc882b2af410c43ef84fa002a1cec597044d0e0e10485e684bf104412f8a6283330664452426584ea20ca11ac5a7074a1bfa0dcc88b160a151209cc4890e9101c6126817480b709c42db402d87ee30c450082311195008600a802103723582010c7b3065617b4445802100e2016c01640718b7e071c0ed804d0bda0dd401c8d850afe2f8c11a88cb0c22394403a841480b7008402f888b0f6600542f6805a804300844ef405b8b7e071c195805b13ae0adc17c8139047a0cfc33686c902a2137c1c1405b838e3a5c1cf82910aa6016c5f181e9046a01c4465836701ae331a02dc1c70aa60a4430c8e97073e078c02d80d7089e367409e89b4805b071c1cf8c7703ce221c0f2801b005a09944468d870d79033e17a87b8802b033c0b18014819f285443f829b002a285443f839d0f2e058440188170ea6033c25483ef10aa304c0998829196221845538a2a87df033c00a8161100628a43d9870f036e155a067c015073a1e5c0a883ef10aa152c4148039019e218406b812501e10fbe00a8a1510fe0e743cb8151102e1d4c2638cb1026631d21ceca1510fe29dc14dc2f50fa105ae0528718819f118c532853706963b0a05cc81714ee1e5c44781e880af175c4834015902e17b40b58057002a0e7405c84bf0a3a3a7c1f740b980ae00540b584bd0a3a0eec1f7405780ae215406780b910fd033e2c1807b1c1902e60b584c11845015e2f6816b142e21fc25c8c22802b17b405c87d102d629dc3cb88170ea6005402b8a17053621fc25c851d1caa229425c8133034a16a202bc5ed017205ac00a80cf085a035c02b442d8fa2205c53b8797198e03cc01c89ab143d015e05c87d114ee1e5c42a80cf102e17b40b580150cfe1be421680a300ae00e407988c7089b04ec27b405790c2205c2f6882908ca291c22084a911ca147428c8057135510b633f86f9171627ac07789ab010a04ec28d40cf902e17b405c87d102d600541d286ff0cfe1be453b87970ea6169c6538c3f114a02940698b8b13d603bc4d580cf010900562f68015142e21fa04dc73f10a9005624a816b01721f4453b8797102e12b42dd84510fea146426f84e109322184216803913d60fdc079809b019a266c2a08015111e30c2216c86102d602e43e88a770f2e205c3a9882907ca14245d5885487cb2a9c0e380ec81a7034c05280ee82d705ac1f2876f10fd0f9638780b90fa229dc3cb83e50fd6278440b818b09d6028c53d43e594a21ecc05c87d114ee1e5c0b5870f09d6082c13e81b70146115c1c5817f08222b346df42e385aa0f620b5c85501721f4453b87970bda285c43f88170ea602d42638dcd13d610dc4308829069616541ab886c81730bd40b5409188c6132c654404d8bda0134047803b05de053a026c0910582053c05c82e3009a0f2e67f8821049102e604882c1029e0bd42f6862701720244160814f0f5a0f2c77a885e87970244160814f0f5a0b2c63042e381220b040a782cb05c60bd43ca42e381220b2c171889910ad0b8e04882cb05c60bc6279879485c7024416582e30f060d4402687570582053c05d8e4d01710b8e6ba809105960b040a7804d017217b43138b9516e2119a05cc44d01710a9e2418620817302e4236804d0e2a08de0de8d4081730b8c01d814f0bda02e411b862707961d9c15388350f050a9e171803b029e02e42f68237156e189a11bc04d07960f943d68fb103aa0a9a05cc03b029e013405c861d0bda023c07e8b1d1aea20a4178823687cb11e438a43cb8122013405c861d0bda15cc165808f13962c72153c2a70f290b8e02680910bda187405c877701fa023c160814f0f3e092617a87748123075404841ed84921f9a0eac2f502a9024631281ed01221a6c02685ed03aa023c23c8627115e1d8c3c18ab7085907b631280910bda0754047804d08f211b4313879f02f71dd40f6885e81230f9417184550bda07540478857113217b40ea808f1086013405c8573079609fc23e879b012205ec3f1891a88ab17b40ea808f05c6215c42188f507ca1e5442f857304fe267441384a714350b8e45783e508aa0b8c683878308ba251c3c5445587ca013422a43e5809a0f9423ac7ad0ee910b64cf814e87cb2f4c1f287ad104d105e369868087cb105c1f2814e882f0dd42f681d5011e01345c8885711ea210c3d682a685c717b40ea808f017222bc4218623085a02e44148797009a1ddc683866f14c107560ea803b05e2053a0eac0b90c3a03f40b5c7ad10fd0136433804c826f0bd443f404d9b1202e430e85ed009a05ac16681d5026e1f9c124882708ea21fc1868d191d5e210a124c2eb02a904de0b582cd026e105c141807283ab05ac50c85ed02d6189c1668843017200ec0a7828916e22e444148c7d07aa) (ReplayFast.packedGroup 6 0x192c67a839b0a060e8a2bdcc9b131620022bcc865059f1fdc24187ef00761ee441a875f011e0b3c6898720890724f401d87b9011e15e4400859f090612e43af80bb1acd15e62bb803b0f7224f45bd875f1a361fda241c48315690e8e00a83a30ab915ce1b1836d1b521fda2b8c38b0ba915ae29e85588acb16fc50d850e817302cc05c43298ca60ca22b0c6530ac9005633380148abb19ac00a45598cd200522abc66d0029140628080148aab177400a4325864a0052190c32100290c7e18f80148a07140c00a45058a0a005229fc5e300290c7618e80148a7b178400a451b8bb20052287c579002909ce013827285c700ec17145099f061ae227ec313183113ee1d585e88987130c3cc44f58f5622b2279c8e1145510761a289fc87c312141f042178692085a1d3c41d074d030e03080c281bf207c06f427f84fe20ca184c4850b1100a62cb80288127024c1844389809a0e22140c281187913ae0308e72894f01344e1405d8076017209ac135094d138606b8aaa859f0b3c42544d5903e037c3e544c9904a0134411439389f60052131c773009a1dc212bc4d70b71061e05e80ab1149007e00e801f1491014e17787d5094e23740b484bb058e0bcc3e7871f0f760cac0c380750f5a0c3c44180530b2e34541cd8bb7092a095c3bd8e6b183e304c61f85f9027a171212bc0530b2e129c25d82c70e3e1eec49281dd83b6062c2a286b30339014e25380050eb613240c3806309760cac17987cf0f5a0c3c67387bd1d6e05a428e865104ae07745db805304c6094473585071249098e0b4833105f2098a0fccc13111e3bfa0eec4a312f20fac1288e6b0bea25bc598820b0a7e15142b781a103f215841c94187894e00140ee8015030e098a264c4a7000a0774255c4ab002912d632787ce895708244c344a785de0422236c13d149e20aa0f1c1a103c637fa00dc01b003e079a141c4fd002904662558118829718b4208817f140e052c17c85330cbe12a42df8af70b2e0a0a044c47b08d901762c082bf0ffe01743f389011256260c29d405d811201742c3892b04162cc432640898b020afc43d82f30ffd01763818581057e017400a84a71256082c2af827d045602240c344a78b020afc78b87fe893311ac27c8022891f0afc478448b898221c2187c069061d122640f8826850b082455e8284890311c4400428388220a0c3074213843210541098177170111b6265843e878713e41e1445d809a184c307857f0bbd06ee27c81ba87df02d405987c284f305f454e41a985d2049a0cfc4d314b9049e0a787cc80bb03f43ff40179666191c2548403084e1c5c3c082ed098204a409384c905ea12d43be877b0352332c00a87570e1a01740c5819f0a861c5c3c0834b002e29940ce80d30f15067e5e5819f052d09661a5825883471e4c096c04d080501763c4862d0eae0c5413c878b025a01742d284c90c8d04b6611859d09523524532405d862a0354752812d062a1e0402e80d50c5a09e431b845d1bd6100c072867f0e2e229434a81a3051e1df4359859707dd117637286ad039e0ae2196c7950eae117400a832d0c5a1c5c3c081631ac2287c2608d0115ee308c2cf85a5005e26ac03e8dfe805f0fdc017445d8f2a11743bf846d08fb0bb43be446d95c2082c386445d8076318a1c6c4d117b50c2e05189f6858b33d4325426b859a0f520aac1550c3a03f42e38c9304d61c9c4f8873a84d7234c2e38c93145e15147b58543035e069c69f855506ce186c6b586d682730b3409c415f952a143c407410f90be24ec413410d871a04f434f40f18596016a05cce2f046620ec04dccd91199005608680150eca11b200ac09b0fa202e43bb801510f2057c08788170ea60216144829f02c603d4007802501a232943f881a701e2019c33a867d0dee09ac344808507f200fa078c7f105120a7c05b80790e46069c11982c5126e233407842c582da336451f429b82da067e66c80f482bf026c3e880b901661dda087c0b90eee026c3e880b3013628c43e840b98172215404d87d10182043c5188796826f13343d3410f81361f44177880301361f4410a82e90fd502e605c873f10fd043604d81370fa102e604d829a813f03045e4409b94ee1e5c04d882901720434401810f013e1ddc3b2864d1cb6384c50484cc821f215439f80b8821b026c4148a770f2e04343bb801510f2280c0d082ab0146322a086c10d0172026c67d8828821b002442a40b990fe02e4528410b89720c2c21781ad11d102e604f887f033e21e43bb8d91033e29dc3cb809b105200e443c859f187e205c1aa83db014627744f580d501a2057c41d8255017103e623b879d0891026e07c880301361fac04f8777002a21e453b8797102e1d4c0858855016a304c4f08c5f18a2043c0868693034a254a085c80301361fac162809f0eee29dc3cb88170ff2058c02f862f10c2329c06b80d31c66226a04dc2c50136027c3bb801510f229dc3cb88170ea602d46098e2f18a2117416c82db041e042c2de888f01d211b624081851c25117617c86fb1ae21932162c87f058a027c42a8a770f2e205c3a98777002a21e426383f1858e115a162c2c510fe1c3c2138a770f2e0dd440b85b30eee005443c859f07e211dc3ec43f18b3e130450f81631b2216ec61183f1194e27f2162c87f058a370a1b0c4cb0b610b162b5820b0e1d))))) (q (q (q (ReplayFast.packedGroup 6 0x15ec12046078b2e09fa302c2cb10b1180e17c8d928c0303ec2964041819a01022ffc50107c117d6165854c8bdf30b418b45e98b7e222c2aa433d86860cf419081e08bcf0c742f1c55d067e14040f0421f863a15620ffc1ff043e2cc22f0c1e106850f0e266817d0785177e2dc855c8bbb039469d45338a6603ec30741e9911e07a42edc4fd11951766309860f0dc6159a2ebc62d095a138c2774527867e149c30745d38ab216f62df85d28b53070445244f3881611ac27988f31116039450e426986760cf41348abc8b4f05fc68245198b7e207c3e7862d0a32163e26f865c8a331f1421385bf0b1e169c28c8abd0bb60f4452985888a33146401145a78bbe175c55e83d10a61163e3e284270b7e11dc2c485df0bae2af41e885330a33181428c458994361ef228cc81f0f9e16fc208833f05f2364c2dc451180aa08a2278c2f914c6137c298853308c611ec20887c50eb601cc65b87b683e313c4276863d0d0a169442087c8801b071c0f8800d18d21b5c36d8ca10d463432277c0270c61136e1f5851109dd0ec6207860e87570ec41d586a709b514260b18518848316e425141e38f2a20541208039095e06ac0d687cf129a07a40b181e2895f00e406880d501ae079c36889e9111d090606b885f019a20543a7882707ca224a019c795198e00cc12080d7019a205415881c70a121b5c42f889306d6290c4134395872a089217dc4550fd20bec40044a38a1e1562238c2e90fd1018e03184711e39126623183cc88fb0edc20e406380c611c64108134888f05bc19889b911410bf62e3831680c704d4075806306560b8a031c06306060cc417e82c302c21dd2170c5af0146002c07a80ef0316111a031c25100c6002c17287e904fa0a1e58485b080c70944195800b05ca1fa413e850704ee015403280631d3a157a070c47b009a15fc40f88270f2a03ec0eb8cdf0b7e217c304860b0a420384072424b8b7e075a0efc60b01f7169c10e859709522bdc07d821d099604d4250881f1002077c0be828683bf08742cb84a915ee132c2cb881f0b1d03ee265821d0b2e12a440f80fb15ee163a07dc4cb043a165c254881f01f62bdc42940fb843a165c254881f054603ec57b877481f7102c10e8597095202d407d85b304962bdc40f87950e9e102c1ba85670b12151424c8c13034a054407a843103be32d207dc21d0b2e12a457b84a3103e03ec3e78471049a091c17482e10fd111c610e85970952207c05a840b157a12642c4421d903e0874257853d0b52128426583e108e212bc29e821d0b5212841f084cb103e03ec2058cf908fa12642de88b9021116f625485bd10be1f3c3ba85c58836395a2dec4a905ea1f14392875a8b5312bc30185ff15220872257c5bd0b4d11f655e831f095d0f4638e8108843b0e2c1e8847d043a16a440f85970b1e03ec17a87bc8b53207c2cb821d0b1e34241a882f50211163e4138a2f10a51636141801489bb0bd409344af8a4616a455e447d8b7a0eca137c59709522bdc14c826f0212132c2b1426f8b2e12a440f8af71875092e3d98610843b163c12540fb84de03ec10e82bd0c0616fc2cb84a9095e2bdc29e8abd15ee222c19f831d08f9120644586b084df03ec10e82bd0c0216342ff85bf07a2165c40f8c5503ae132c287878f012a09bc24c8c3a843b03ec2c685bf07a2207c10e82c311b2120440081d7026a143a240c21d01f60b0c1e884a9103e137425084a3090112be2cb84a90bb91206300859705da0bcc3e984af05b601c4011421d8b1a0f442cb84a9103e0ecc25184cb012a0a8c287848105e60bb410e87d285471fcc00282a284970f4446c41f785da1f4a07dc6030b1a17fc1e885970952207c07d85c503ee06fc125811b0766132c2ec847185e611c22ecc5bf10022bdc2a8850e8b8b03ec2c685bf07a2165c254881f0b8a046c1d984cb012a17643bf88011116177657b850e8bb316fc00281350eae174e445850e8b8b16fc40f85df0b8a14f207dc6030bfe16fc2cb84a9103e03ec12585df0a7a07dc2e2caf703ad03ee30185ff02ea03ec2e281f7893a07da2e2c1230c02180c2ff85970952187c257c81f0b7e11ec2378485012a12bc2878eeb11161e2c2f7878283af222c3ca40fb824616341e885970952207c07d81d70766143c26584af826a0a8e57b880081f705d430085ff07a2207c24e84af0546031407d86fd09b9046e55e811a8b7b128400a45b986420c7c03545b38aea102c47e45a98a7a155a2d3c3d117f50e662058567073109be13782bf0b2e12a440f8af70eea1fa465b885e8b2301940318329140d09be1e8881f11460f441d984a304dd162657b814d941a217a0a3c14d028d16065468a8b09b115ee2b38c0c8af31ff440f880089071fdc06b87ef06de00e43bf8b7705720d940df850f1155116e231828308b5113e28c80ef09be033441743f9841e203a1cac591045909862cf83950b760bac2fb83f90bf208cc2a8826103961af435a8d6d0dc9023e01d87b9011e32e20f5c0d709ce07ac22785bf1b910f361e68ca883d7035c27389e503d62922167c7f908310b1626f8014832f065c326408f858a023c67b8418811f0b3c3bf803b0f72023c5518d7311a6200209fc13f10010b3e01d87b909061fbc0478c9b10021874167890f0e9a1d7a167c4830fde023c2bc8c9b10021c84167804d0af6) (ReplayFast.packedGroup 6 0x1dfc40084c705da1f4c26184ab058e304c1c384570fde01a42de85590b7a0be419280ff00d6103c2bd860f13ae165c444405b804632e402987b88093217409385c510a1008e3cf811700b601b4011804904e20f242db849b0f9d045e02d806d038a008a02dc06d0046012415e82c9022e1f3c02d861d0302126a08bc04900da008c15e833c80b7016c43d82cb10ca17d44298605104e0b2c138834102fa05ea02dc87b0596219430288270bea214c2dc811702f501260f68141004601b402481e104d1012602d80490c3a0b240c041ed80da16e418e80230b4e07860ed82ed08a1045e0bf8487022d07162d385b8828301b40118141079213720c0c28505b10506036831d0fce008c0ed814105d61c1c0934141863a07b208bc2c91c29008e15480230f2a01b408b855d102a0be418e85b90fd201d41478a2510be0c4415a81ad1e52033422d8852822f1e5440a84df0a020a0c0f0885f01ae22140a082f9067e045c71981510fd2329c44d408b944a216a011c02300da0bb40c0877c80470aa4011806d0116157428081e1067e2af411785250a4605441418cff05aa30ac65381c5087e028c62880ef1c5e002c06b80d10d02062c4058678838b042403484c7016a16f42938b55044229ea08bc33f09562af2045c06d0b7205fc03a832103c20c7417c832b01163e0c08b87e5051e317c4f088cb18ca204418841178b7a1044299408b85f23e0c1a6828f0c66317c4f088cb18ca30bc1884023855201b417a8023076604242cf8f6b187e0bb404585570b7e17e444582510a7e0992045c18109be140414181e10fbe0cfc27081510a4614940e28d5314f5008e08b82a901ce01b419085b903c205fc173806d064207842dc831d05f20bb41a683b3012a008c23184770fbe1f5c06b8039093e2772011c17f0686008c29888ef078e022c2658425072a389a1d9c4c703ad0d3626f828316821f7a173c61d15710aa603682a90f2a188c0be82e70f9e0d3454c885308f60cfc0f085010aae14c42df84d10996222c62a85550ab10d3631182e7067b1f3c18e8470855301b4154818105ce0bee176875c85cf05f415f833c85c3134448642d58ba61f2a160c49b0f6d0aa608b806d05521874153826905a605f42f342a980da0c74153c49b028f0bb43db4117854e0aa43ca806d028e045c0938a1919fe188a154c06d028e045c26e4147828e0a9e43d806d030205ca132cabd067d060618e84ab157a178a0a3c03b024e13743ca8853028e188c4998c39054e209a0a3c86300d9045e160854c80e300ec02e877280db01c43fc818105520bbc17387cf00e201b40a3847702c2102c08b826482c3127417287e9001619ec10585b1064a2c241338226828f039c4138161028e217c16a82fa82c3058417787cf102a018417f82e085cf0bcc0c042a983020aa439842d5862e0b9c1b28b7680e31e7c03842c38f8a0b0c6ef407183020aa420c800500e10aa6036818105e60aa210ec40b0c0220ca0c0c13f00da033c24e821d069a1d7c1c987fd028e0b543f784770816099407d81810a590b561ba836f0fee159406b83b3051e289416a8db487670dd43fb87d30b5e242c051855f14be0be424143938b3e0a643f6872705da1f4c48581dd0abe0a4c0688894869b01b40ed83099206352a16ac2f9037e155c65588aa859f0d441ef421d85ea1ee420c84c700da08743fe82ad0fde102c132830701f60e2c13b875f177e02d41c98a0d0a5a11ac3fb42ad898e0d4415687010ebd0ab6263835113fe1fb439380e7145e10bc21b8327058e16742d28619017e10ac49f86e5031a0ab210ec2f50f721064263806d12321d7c0ebc0b5159d01b603681d70d221e520ebc06d02eb0bcc3bf411d87362f6a044c7f910f501b6044817500da0b8c08e417580da0b3c062847b1ec904763fc8f1c80db022420c800500da01c6179862280db0b3c20c8089061201c406f830f00da16342df81d70a1d01b6036885e822f08742b183930a5901b617287e9095605d40948827081601b475b83e1089201ac07f8393023a02641e98c5480e3045c237828305ca0b540388015099a2a4a16ac46f0fd212ac16a411784b61e7c172885f0fd20d3417c855d05b614041c9811682530d4409489f486130bcc04442d582ea187a167c08905e60bbc3cf87ce825304a44ff4089811204fa0c0c54b081605140c08393010e0b3c28d83b31c6a09dc1eb41478506116c23188bd05aa0ecc26581470a6221ac0c042d58a361632167c5710811047628d85010a4215c2044c089023a023c056c2d5190d022608e80ad018a11ec21f811d015a022406284d111b20f6c3fe851b025e102c0368570825f1fdc48487ee8113031404485f309a20ecc2f4858c815b106426387ed0e4e04bc16787f7141a02b44ff83510fde115c24287fd08161124036852d0c4205d2167c28308de14c40ba82cf0a7a1632097c419098e1fb439383090fee283405689ff06960d443f7848508ae1ff407d840b00da175429e850f06e604ba036c06d0bfd0c261418419059e16f42c642cf8ffa326c17687ef0fa60c2425586090ab9047606788010f720b3c06081ab023901c6141858d0a6201c42ae4449890a1122311c79f0ee918861c9853d0ae2175413b8bbe8c3f0a0c011858d07d616fc3e34611811e1ffa204c40907651826192806a8483)) (q (ReplayFast.packedGroup 6 0x1400a806d007e0c5c029c61d000a222c02f85bf018601ec3d9860b00a6156201fc00500da008c3bd8789007e0c5a036c2c902c100fe25d80c1123e0d1451682e9003e10c40d382c1026213d42014015824e0c5c00a81db000a2a64428897300d90056002812f02c21e4c01f864b00da011432684a1002a157429f8321060a17820b0c50b0a2a05e42dc415f85f2271c2dc41418a1e1ecc120405f800a222c02f81b90b7e087c69c40c3909e030c3e5405380a615fa09ec0cd01ae224c42f412f85920b343c9411d857a37da06ec04d0712049c494894e81a70c7c2b5409780761e4a02dc05b141e0cea036c005009a15f4467405b864217742dc4053864216e407283b0807f25cc3c940198d121bd401f84f700fa145a007c9a703b1001e2818505094e0a040354005800e003c02d8019004605a4007800705fe01b4410841900a6001425d849d11ba012c38982ab014628344bb84310c320c04211406d85de0b94073811d04ae265c38f87b7062e0fe47a386510b2e15143598543069610ec234847f05861ef453a836501b901862d6892a8033001c007801900b71eb40304019804601b475981631106016c20c87ed0e4e003c00381db010a1ee404b87d3051e00643fb848d1b6a387406981cb016206743678546803312740ed80190fde119415580a301de2d2c06684a90b56140c28940978f7212743f687270556242c1fc80a3152a03bc32880d10b2e077200cc727140a351425484df0ca2165c67a801914890216059808480330fd407388d708c20d8c62f85fd0e560062036c05b001e001c011875f00da0c5c48c87b908323a6c48c87b9088a0dcc2f687ed0e4e190416b8257025e1fbc23f8047012e165c0af8650812f15142a181a106960e4441b8413012e16145df412f851210846888a1b14462f541a785c103960e944ae863f0c3501b63af800712321ee43fb8e9b000e016c20c89190f720a24234890b0b62157c281896880b7008c3f6805b02c612ec68380b51c3a38bc4fd850912ee1fbc07787f7052a137c2b98ae680b7008c003875f12321ee43f68727062e12ec0608431086e01b44a7400f800e008c007812f00b604f417787cf093a1d3c0b781db15fa0cc418b82ab014635ec3f88446827b17b4007805b05de1f3c0b08006825f003c003805b025e1dd417789970f9d04be011805b0eea001c007811d9f4a014a02dc2f3001f001c011880100b604740978cf9093a249c21387ed0982058c1768d61143e308c3e982ab1216028c29d827d01ea165c09e8545001e02b209ec74107ee0dec1be412f9002008c003805b072633e208ec023000e076c20c811d02c602d425c80f5114e0044726411d8972075a02dc1db0ebe016c20c8cf9093a0c2202dc1db100212e402d806119f2127448180c5860e0b3c3f7405b8972167c40387b9122e0d4a003c0070efe016c17781410ef5016e003805b018a044e3d68402818b001c3bf80230eae016c089816905de1dec0628c9d034215142a385970696194466884a9140a1e0a089c0070efe008c02d841900a612ec17282c70efa044c32884790e19044e14c87170f02165c2a183590a8a2cf40ce40459a2a0472003c00701ce016c01180451e320bbc002841905c63bf403d8d47027a1922022c0070046039c02d8045000a05bc60f8f990832220c23682e304ae0be412d816f000a0bbc5b784ab05b20b6c1078bb7099e044c328806b0b2e150c03a8a751836105c4be4045800e008c02d804502c604bc0b887f702f612a4328859719ea15142a181a106960aac41b80a308ca27ac3f7417b82c628143f784651aba3d920b8c1631106329c21387271102034c0b886510b2e30fc2a2854303421b3c31d82aa82e31c9c21387ed09522a545028583114a10740d28546825f33fc3dc40458fda001c011841902c6220c05a8a09177a12ec5e480ef0fde1fdc28480cd18f2137c14a882e801301541124007808a1064003800905c5001e02d80450832001c09787c0827b135c1d58bb6825f008c12d816906620be433d8b6e808b001c02d8023084e1eb4187825b1f3205a425d88dd058e33a460f817118262d5409e888f03ca3bfc0d28670807b30fc2fc8675047a1a4a003c75f00b6008c0bd803d000e106201ec05b018a095c63889cf19a211045df8469025d001e3d687fd05321fb4393864109760b1c609803d034a001c33a86790d8e1a240228541074e26fa022c4bb00960b1c51780450d0209540fc404589760c8c17b403d89761eb43fe804b18260b1c3af87ed0e4e00f42cb86510fda1c9c2a3834b1dc21fbc5e581b903021fdc239836d0a7201145df8655078e1f4c1c883230056156a0c0c3570836066450882910382306c159403d8976304c163854706ae2f2c770804b187e19d44528689007a079c44784e5132505ee01187b90356023c0cb8418811f030425d8a2c80b7023c02d880105de1f3c0a0c0e705c5023e179808e822f00e425780f2815b16ec28e8c2308fa150a047c05b01ce023c17a80ad0f71045626081630a3a308c05a8a090766130c11c8c511355016e08a805b022e1dd40048f1c822f0bcc08ac05b10021d7c17a81078f7203fe062811480db069c098405b8046016c03680ff1eee01a420c85bd058a237207fc02300b601b47bb806d083220fc17c81070ab901b620c87270fda) (q (ReplayFast.packedGroup 6 0x3e2018a9f0806001409a800f05e2100c493806b00ba1eb4683877480bb245c496805d0f9e0c2c248406b924e100c035808d0f5a1a1c3e7408d800a008c3f9406b922e24b402e8827060e1f3a02ec07b00d5003e2018005026a003c3ca805d00c3008c3ab405d8efe0304174894f09ea1df2007c40313f2003c7588005003e09b423a400f862e0014000813500ba0ba4164892700c2011c2ba800e80c31eac3eb405d800a04d440087ef0fee01ec023857508e628cc2df854f06c624e2026c005009a18b4030808d025a00ec02e804d024e032c3b480bb01ca15b439b800510122afc25e84ad01c6111408085cb0b861b9c37286d706d62e744ab868501aa2cba080c3f50ed903962cf8d63000902ee046812d000a00ec02e81350c22013409380cb0ed20b2c40d8577017624ec071c00503d6212205dc12d000a202431681350b8e0982046c005026a184404680978d0e049a046c85100ba0134494823e809b017402681a30f26025c3c087170f121d5c0938ef51a0e1e2c3c180bb0bd5013600281350c2201341658721009a00ec0938005025a04d430882cb00ba023442987751dea341c087408d800a04d430882cb0a2a142c0a185c703060ebc165850b011a019428a814304e200140ec83290aee192c32681ff1f110136437800510f61eb420181350c2201743b988510e96204c05d804d024d02ee05d894f034e12ec5d58131086d01860d18c7f0f110176030805d09b9032e741800480c30c5c0308005026a184409780cb10a2084409640cb80c201744fc812680d71d643d584fb0a2a142c0bc82450a21018600281350c22038c03087930f2a1e243c180cb0271018600281350c2204bc072806b00c21c84412406181ca01ac00281350c2209c4023856f02720182072c851127a206a035c005026a1844071806b104a209c065c15504d63d8a035c05d024e01ac77a88fe80d724f400281350c2204bc02e812704e2038c2f68ef510ba01ac0d081f5037e2b12035c005026a1844097805d024e15142cb80e50aee21ec17487e70196040c286806b00e6082416e89cd0ca103960238005026a18441388939032a1bca071c12f0806068c26487b30aea0c5c023800f801e0cea06ec7e9061a0ddc22a40d38d261a0433a86af039e3a5a061c9190efd02b601b831680db01b40ad8948814f118c1e68ca9121a10140bb8abd01ca117204ecc15038e0e7c1f240858c361964159405f8c7230ca011c0b5123e0d64011405b8eae06d44cc402382c612ec05a88a6804317342c5400790ea0e24428400580460014003805b00be13040b18ca70042167c1d98a0501590086176802080a3287c0b188c709820bb465389ed171603bc63c80ad0b4a0ff4375868f0d4a0144095809d0221008601087e5063a1a8202fc05b01ce001404280070c82008c6f382bd0659016e0028085000e008c053805b0ec21c4c176875d063a157c06187710b3e017c2a28769034207ec15540c3863a0cac3d984a30ab20cec2df848080b70afc02d8191057e2d746de40a7810a001419586b107b1021e1ea82a6810b001c00282ed05820c742af810080bf13041f8401983560062014c2f504750076097875705961dca003c0050046001c00e802900be076c3a78163194e021c429808f01460294019808503c61fa4079831d05b20aac01c82010342151c2a283bf0e5e1b3a047c1db1716078c077408782c6329c40a874f097602d45048bbd1caa38bc5c588271592223c0a080e910ed02160ed88150066078c44d406d971612dc5e48951126e33945e5405f800e007400280538eea00f615f8b8e8053001c00e8795023a001200ec0230c961eb43b2864d1cb6017c0298f4902c612a42cb802909b201a405a8bbd092a14240778ca7089a007409d86f9138a0a6c72a8bab16aa00f437d4053800a192c02982bf0005017e002802300be058c3b287ad08061934254864b0b2e396c284804b140a01b47a4802880db058c05a8bbd0a862f2407780f506b20e84226405f86561ac4478800300da1c32029c59713b501363438096800f001400388210f9e126c18e88de8093165c119403f814e1b3a00cc37901c500563ca827105961e8c42f80119b6e398a003c0050046001c3e7885300221dd400a8023102a1d3c25d82891dba17140b180c1123e2e4c1a881a70b4603d4717809f003100463e78011002b06ac04740118f9e1e5413882c900220ba4160831d07e60c1429f838280231e5425d80c1102a1d3c48f8351145a209c21881a1034e04c40e88402800f001c00a8011062e076c0294011804600443e1876910121cdc04281128023008c0028317097630545aa82c7007e1d6c1f781630e4a03d46838bab1c5e247c5e480110c3200640af86750ab2072c550403f89760b1c5aa8c151b963bd451689f91ece0ba40d3867505821b5c1b3854f0b7e087a003c015000a008c09380070092192c68a839b0c9a314c250803f0ab9012618b802300922adc3b94007862e001c4288049809a192c68a839b0c9a017c26c4007800e1e4c026864b0736011402f864c800f12ec024800680bf12841d140498bda09c40938dcb129e068401f833f0ab2157449a8145044a021c0c1403f863a1f6a003c271025a100c131807b0eb2012400380dd092606f40d08a8d045a0f4c26c400781a60a0400385de802b) (ReplayFast.packedGroup 6 0x176c632803913ba03440f440bb801606dc105808c814f00440328091002e18740ed87cb05a61ecc2db82a6812300143218010811b10ec1e68fa1045501be15b82b905261002032c0170022015c032807f10ee01bc044c7b300c2102c07d85d880ff134c67b88ea80df188c00b805700ca01bc06e800480df004401180390ff21d3c40a887700fe028c05280b1055623dc0d08463140230c442f82310382035c33c806f01e501fe3d987f9000a004401c81db14be217c053826f04fa2c8a032c62300ca004400284770ff2062409e89ad0fd22c8c10585b10f1a0b7c25288ee80cb188c00b8057002200143fc8815104e0ed403280a3014a02c415581a1140230c412e888f02a6045a032cbbb18a2277471784af01a21a040d68ee4802f0bd400b40238912208a00bc62319fe00460028023002201243bf4011804600442f6800500ca1e54316801680cb134c67b8059808a193a011c01100460164032807f000a18b44cb85ef0f7101fe02c86df00cb001402c80631002134c48580650fa607bc18b4065800a1944105855f1a2a0b7c0a482671d3a141c0328054807f03f430840238046004403f803e81030bcc0fb407f800a167c23b82fd0c8900fe002803f004611dc031880109a619442cb846719e900fe0408011007e0cac343871f00fd0206008803f0656020201fc023011a015c01f8088811b1fe408e4089800a11dc3fc87e9061a18e44488454807f188c00880050656008c23b8375084e1fe408e874f0f9e0a2405b80890b8e2b142e481cb011a0c5434f85970b4202440d08547007e253a048c7f904e2089c1058b22811b398c30b885e81131fe45bc4023804611ec0448f3d01221a5c04640918dbe0236002847b00c62a3c400408980460166138827880470014011804985e6018a011c023009218443fc80590fce001443d82cb061a23d422a405981e20222024c0230092200426987ef000a004432884990fee355418b404980921a1c02b40498c460234008801f04e202cc02c84d30996134440a882701223154144894f041e02dc0d081a7044e0124062405981660014008801f04e2193440a88270512253c71780b7034e024405d80c500b2172c27e8233062617ec2d08e631ca60fac42f84df08c614ba062ce2f107600d406940bb82a22af407a80ef045e10f2048c815000a18742f68371158a06fc059882717aa07340e5894f1076068465f408d800a1fe406e40578f9e134c67b8c490c9d008e01180110d0e015a011c08d0045015e39380571d6502360088081803e01fe18b8057800a167c31685c71bd604345e7402380223bcc3de80050c5a355419987c48023004401181750806015c205801100461ecc17a877b00c203ec26584d10c1e2f6c2df800505da1df4301821280c31ecc2a5800b157a05fc0db8207044a089c13b805480af0044179805700460044201877f02460bd43bd4057804600440ba802308061d5c3c1800500221c5c3c080570f1632dc3be80610a7201ac265838c80d71ecc2db800500d60be419a825f00e501ae20a8a0704121e32030c0d7000a18b41b28a231436020422981cd0b9a07c202bc0110046100c00280a702960ddc26584d10efa2f6c0398212804700441798057004611ec201881f020a33e2011c011000a015c2018275103e1fcc0118375081615d4030807f062e109c035407f9d661fdc06b847706e632e41cb87b900563afc2d740618aea102c1ba8275084e2384030806b800a18b464b83031b2616fc2e6860d0b2e191c2a186b3092e0ef420e406188ee09d440f8cb90f720bb43e9890b04fa165c07d87d880bb16fc58f402380ae00440118317000a1fcc179805c8047008c18b405d8fde1fdc1b28a1b01ae018202bc40303a6100c13a8005002218b402b84770b6608742df858e80af100c09680570d0e1d6c34380050f7a01740de807f0f8a035c1b2858900c3114c32d8b7680bb09d4002856900ba1f141b78cb702ca1edc17c8415050a2b2a02ec56908c601ac04886ba80af0bd4008c403103e04b400280630af21e540e9881f023a1f3c3d980050eea0a24008805d00ae217c5128db5196e0be40df87e9082a0a1412740578ad2118c035809100c2158c02b406b89a210143f04061903e024462a405d903e1f3c3ba8005104e0a24011885f01ae0d9450d8a250cb6114a011c463046d004640f811d0f9e1ecc002840b08ee15d413f85b301f6158c13b838b01f214dc296856102fe13e4123885f06e600441cb805503e60892009c01300c2004c02e80230ef608ec6f3405b86a20c62011c2f5001d004e02e800f0972001431682f500460d447708b5513e60e9c05180130f9212443558bf90361008e007805d00d6016c011876280b70bd420180230aea1ecc3ad849d195e016c002862d03360e74586406b80ba003c25c80050c5a100c07382c905ea01ac04683511dc22c3418c859d0b4a1c7c3dd802713fe27cc21783a70086004c30c82170f921b940ce868d0dae09cc0c68ecd05762f641b5408d85ea1ecc002862d0f7a1c2c586859705da09f43eb406b85921ecc1838575008e3bb202ec00f000a100c09a877f055a001409a806b0fe61c9c3f687ef0972001457b805d0986165c2ce816d0bae1b9451989570b7e364a035c4b905ea1ee448b849d0189017625c800515ee14742cb83eb0a91)))) (q (q (ReplayFast.packedGroup 6 0x64c02f820480ff00140c4807f010101ce20d80050db219e41b482910382021469b40678f8a0f0c02ccc490c9501066098351145e0b1c19385a10a8e069404040299532005a010c017000a00340be801109522a643e787bb0e3e13543278597189206245178c3f07861ef43e284850a62304c26f859a802f005c0068029010d005e00b800d000a004409a8041001a03040be894f15020ba40d0807700421e543c583c3008a192a010c2c904e20fcc17c80730cae2cb200bc00d000a004409a80410182131425984a9001a0084144894f05d2007c20d81291986048403b8c03002e14d420187a9008501060be877b122e142a010c4c709520ba403b8021042a1e2a010c17d08de008416483f305f201cc0208b2e80431e541e18058802f08543c1400d802e001400881350e4e1fb420c800d01861ee406082f50af20a244a78cc300423e7c03380af0085019e57f80048043001400881350832005c00680c30f720bd42bc80c105d20a24661894f10021c9c3f684a90966131409080210086107c05080cd01b61fdc23789a3145e2ea2021c1a7000a019c33a88a5137e170c14e8bc50bee020c4ab40218512001400881350e4e1fb420c85c7158a1724010841f0086028431a80d90562036c3728bfd0cc500860d3800500ce229435b89bf0c6a080c010400d800a004409a8419001a2a643dc400d8022001409a800d1dae0012040c005114a19d414e8bc504ba255a03fc4ed0b3500ae6e78004801b00140088135083201a42bc84c715ee004420c84c7000a18b409a8c130b4a167400b80e70e4e1fb4163838708961fbc1a58541090a102c00685670b2a0e641c787f700560d8c20d8f7503cd00362638c13058e112c1a58387000a18b4035842b023e186c006818f03ce32342a9400d914a094c276800c80d7283411c88a50dca10d200bc005002204d439387ed08321fcc00b87b905ea15e402b8061145e01962a281af034e02e2030c5a10b321c8c30c828b051a395c4f384b30771015e6098aa3035626042d085990e462bc414584b31149005e0028011026a005c09f4055816a054c4158c5b053a229200bc005002204d43f980170efe127420c84c70c820a8c17685970b3e1f4c2018927055a08b41138cb10fde0f3c104820f0fee102c2ba85950ac2183200bc0110832131c00280b5026a1c9c3f683b3141a2bdc03487f70b3a169460981331caa25dc21b87ef0dca22941a586d703921652008c05705e60044002801700aa11ec3f9872708c61fdc23b87ef007205ac7598039000a286c5118f1f0b9a070c1aa8961069e25742768eac80ab015c00b80550996134417982ed177e0fe43e9405580ae0bcc00b805700c202443fe80550101018e2e88d9280ab10fc1ec82a100160224105843b0696150c2cb827d045609ec02a406185e6033a02bc017000a018c330404f80e6086200bc01708f6332c0be8011000a018402b804f05ea1f2c3d982e10a6a102c07d860f09e61462027c05700c2004400b847b199605f421382f50f961ef43d982e1009e03ec1e882ed0f6e083c29c822703420de2027c017199605f4027800480af018400b817d08f600440ed806b103e1ecc17080570a6a102c26580fb18aa183c125815c80af018400b8057093601ac00b817d08f60b8440f801103b6086403984110a6e132c07083e880c3005c665806505ea051c03087f900ca005c23d859f000a0f8c17a85ed014e36f40d0892500fe02261d485b080ff082c143822b0132089a032c0610ff20dd4008801702fa11ec21380570e9e20540d5894f014602f40558ac103821a0c36a8cad06b616842a2406180ca005c0308057081a051a032c01700c2015c2cf800507c6018400b805708f602ec492820b0876096404640579996015a030c017002211ec0d5894f014629b200bc065002e05cc00b808b011201fc093803b10ea1ecc03080fb0be1022e032801702e6005c03f8127007601942f6808908ee190404580a7801610ec0db820b06ba0a1c13e822b0133090c02a4089802e01fc093806502e601c401d80890176022e1b0892a81130044412803908c6217406b85b480ff0bd4032406b80fe21da00bc0650122005c0538011000a01ac04487b300c2102c2c884cb09a203ec307851105da164c7134089800a24bc3f28c830a7501ae04482d7065624bc19b820b04fa090c3c6404f8f6613c419f40178122005c03587710eb61ecc04588b300d6005c3ad806501221dc43d9808b0a7607ec17d84431f421ecc00881db1506013c1af8229078a082455e8415013201ca045c7630c3a00440ed8427000a320c66f888b0afe1d7427485bf03be02ea035c0a70022001403280910c5a187419581db0196118c03584a9087214a4295851f1846191c2cb85a50556068406281251856022c4118805103a1ecc309857f0d7d022e01c8a01186203cc12882af0562364c04585bf0a6503160028c51177638bc2ed80c51402274c40286be80d7029c03580a308860d2c715406b8196118c008800500ca02441958c51177638bc06980c5196e035c4ee806b0fad031640e880b0189034e40880c51045032e053801100ca024419580cb09960bb447b8005014631445dd8e2f01a616c422f80c50fad034e37880c50e15032e002843f014631445dd8e2f0bb6319405d845f018a250c3eb40c5800a) (ReplayFast.packedGroup 6 0x127436240178006001400684bb16aa0004011800d000a12ec5aa8119007a0b1c1fa89f700623b8405f85c714e61542001c03d0026005c02080030ee9005e002800d182612ec0258b55058e109c09a87270232005a020c03d0082103438f4041801a001425d8b550232304c02582c7002f000400b871b076a0f7201ec00d000a12ec0608a35004e12dc04f804b16aa0b1c00f8d2112d61d0a018c351145e0cbc1bf4023800a00340008427026a02b200bc017034a254c34e401783820a44686400380061d6a009c013000a109c09a800d002e008c3f681150fe5008e00b8013001a12e45aa8115001a001425c82ed05ea008c3d98af70b2e1d6c3ae802984fa2662011c00d000a18b463f84b9084e008403484eb15e21dc200bc013001a12e4002862d084e04d407380230fda1c9c63f8af70b3a1694609840702160b1c2a08027002d004e002862d084e003463f80128047039c00684b9000a18b463f8af70b3a16945aa802718260b1c01182bf00b60c642a080168047003425c8005058e304c17a862d004e2d5457b85a50b3a31fc38f84070046005e0088b55179210c430c821713aa16a415b4011801a00145278ba309c62c544d5400d8022005c00688530c9a1d940cf400d8022005c00681d510a1005e0028011026a00343088017005100ae55f8004805300a40ea8029005600c41f38004806300142638641002204d400686110b2e39c43d9803100822092018c00d0e96204c099402b805207540028011026a0034308879305ea025a014c623001a00a40158ab7000a004409a800d0c2200c401e80f10f2a0614022403d801a21ec0c28586806300140088135001a184401880f10c961e52018c00d1dbd00ae00687e705da003424d8029824e00ec43d87650bca1932011c1ad0a821d52010c0690f9500360088021001a008c3e182f50356345c42940238042004404a400d8042004401188531536008400886770019008e006801100421e24138810904f2372c4a782e903421f742c2819f0c9900860068011000a00f401080230052131c01580690f662bdc2cb85a5182600c43b0871300821d8c16383868083102c2ec40318052131c01180050056304c57b85a50b3a18b405a8bbb196239545aa897713e601ac0ac8ed302a62fca015c02b0053008c0ed8021007a003400280110c4602d46098bbb18a2300c0148375006201a406f87b3081638bc0208563009e03ec0dd885e809f31bc06b829305a10106309860f0496159a018c03d0c4602d40118c03182600c451a82c712ee3e7c0204031800a00f431180b50046300c25984c5006216640274031898a12cc002802906ea00f431180b50046300c6288bbb182600c2027cc5117760ed471788ec805300f431180b50046300c6288bbb182600a41a8803914d227cc5178a3d070a2b440d2804f083e0ffa014c8270f5e00a2027c03d0c4602d40118c031776304c25484b3005229a451781a512b100a641381851f12193a011c02300520034010803d000a004409a804f0eae1ac40158054809f008c1ba8029098e00140068011016a2bdc2cb859f0b3a16942018b55196208e43d9840b04fe1e2c372860f14561b5c02e4023807a00a42638021001a001457b859700461d5c4d287828053003401080290f5e013a02ac40315ae046c12685b2809f06143278687008900a63ca8021001a124401e80110191008e24e8271057a0f2404983428043013c01084c7000a00f4006802b004600a457b83750b3a169417a8c130f761c7c3ad87cb058e02d4035879c809f003401e80210056100c263800500460bd457b86070ef5008e26382f50eb626943de4021807a004431180b500b2008c0278021035628b2027c03d0c46016405a8023086e0d5c4bb8a351caa300c6098041800a31445dd80811c5e0a5c2cc8c3e804700f43118059016a00440118a310041008e254802306ea1314259803d0c4602d40028059180631445dd8c1300ae013c018cc3f00aa34842fb85f907f60954018402380b2004402080211722008a02cc03d0c4602d402f806500b2100c40f840b0f2a152407d85630376053202cc065007a188c05a843706b23e7c4bb8c03001a017c5dd8061141a0dd471780730f8a11ac03384cd00b1019e327804f1892019c09b40739caa010c578406580be004403284030042207c3ca840b0a92165c40f88150e9e00f43118289098a12cc0028545035e069c214854280cb2624030c03d0c4602d45dd8c0300be0dd43e7806100c9019e0a88abd01ea08bc04d405f807a188c05a805f00ce27cc011406780be00f431180b51caa300c21b89771f3e0d641a887bd0e5a010c516405f807a188c05a800d000a187400884a90966131402084030042008c40f87b306a21d3c40a8c3b14d20ba409484330b2e06840d781a7044e01dc30a841f114a19e41428e2f136e1bdc17c8c050cc9010601e8623016a300c0208a2f147a18640278bbb00f1013e2cb84b480831934413403d801a005e0088017024601a4015800d002e00f415f817d0f5e193c1a182230549005e006817d002e00a62638005001a00ac57b859705ea0bb43e587b70432013c17c831b0822364c2df85d4804313543e74017802e003400280110042304c01487cf0f761c7c26a8189076a0104033841b0b9e0b1c03986b700fe069414881c11796)) (q (ReplayFast.packedGroup 6 0x1c50c83cb10420014000803f0006002c17a801280170014000803f14320bd400a4007862e00040048127000a000c00582f510f60624003400b862e0004002803f00061e4c138800f000e0e24005801d0ee6004441283711aaa2174234892b036620c4106819b105a0232008c00100161dcc002803f003a0c5c0078003000e1e4c0238ac5037e13fc495400b8002003c0048127002e217400c87e70022002c4124019800206a200bcca5001900460008005007e1e4c1388001024e02cc073894f0342161441680c7148d003e000800917e9002e00680010006001c0b1874b140a12a43288597001a0fd40598163000a000407e80f51c5e00d42164009800200ec18b800912ca21ea004c00102e600ec000800b104a001401f800d09821c1c0e38abf10ea1ecc31680710e963a5c44585d1001e06840d681a50cea24ac4af827d041601d413b800880170dd40028001007e00ec0068707038e01c43a5848b1d2e277c1b386d70016062c0768674801f003426080050c5a058c00189ed0e8234046b080a50a8e308c4b08291166900060018011001e20243f68345068e0014000876119961eec6568781062e117c69f87ab10210006008800f000a0034000880b000620241a28347002e1eec144802517ce03343d688111a7e224c70d8804802f00140068011001e00043f68017062e02743438780802f004400787ed068a0d1c1c0854700720684505878080230124002400f8006005c39b84190022039c00680050c3a000400d82f5062e00640078789158a17b42e3803704e20b240df81cb08b2358c0fa85990b4206840c3894e8037000c20c87c3057e3b5200bc01700360bd441088008037005c00d801101ce006418b401b8022005c00d800d000a000418b801f0f5a008c201401b85ea1e5413882e909621fa200bc011020e004400d8017062e332c0028f7b1b05005e00d8011001a001430e823b002e3dec3bd80010f9609c416184691de600dc562861706ea06fc17c837103fa0fcc07b88f680370044016800d098200ac002862d0c3a006c0ed8af71846009c2cb85a501fe1c7c3e583170f66277c44585d1005e0dd4014857f02ce136c3da402f801a00145c284ee805b03ac3e7401b8022003400b87cf098200ac00684c1000a2bdc2d2862d002e1c6c611877b0e3e100c779801b005205440b3833905f23de46c985d111d900a600684c1000a2bdc2d28c231a02231c28e86e507ee2e7c4ab806280371c7c00680050f7a13bc10d8b8513c5005e24789970e1900460018011002e1da46e5800d02c60014680802505ea000c39b82891462253c0688cc30036003a00bc0111042005a011c5c7006e17241fa8d630bf6165c0ab8e4b0ca1005e124800d000a058c17a80b30e9e0a2414f80ef1a0202dc06880170037220c0214017816600340b1800501de034414480b705ea1d3c14f81a70cfa000c6808ca50d3219e430d89670c6a005c25f8543076e1472008c003021220840084017801a058c0028d01046a3a7c1e0851c8023003400280030022214c3a7877510021f3c0b1811d0f2a26c4653808f01460294019888f03c601ba008c00d000a130400b87f302c6147457b83bb0b3a004400d8316802f003426080050c5a000c01580170e6e1da43e1816315ee14742ce85a51ac23404008802f13561e2403e8a410921005e00684c10056001400b82ed15ee165c2ce85a5004600443b8875b0eba00043d9827d0ed607ec15581a10a8e0de41a58cd30ec5008e00d87570d0e1d6a00dc005001a3054260802b0c5a058c28e88c71a0200bc3e486ab0dc21b4c0068163000600145c289ab12fa154c03e8547031a03d405881b0802f0034260802b000a005c1768af70b2e16742d280110ee21d6c3ae87b3005100460068005098200ac316800302c60144653851d1856340401380a5114a06940168010802f0034260802b000a18b4201801b02c6005c28e8af707da1674615802f1ac1006e3ab875b092206d40fd4017801a130401580050c5a058c28e8af7077616746158d6111aa005c26f86870035008601d814f05122f9c002401b8f8a22c43de4017801a00142778783001a001426f84e711621e2a009c8530eea286443d4003801a12ec0028427026a005c39387ed0026000c00780010fee006c5048163016a1fbc564844e803700142138135002e003400087f70026000c00784bb18260b1c187880100f61c9c3f687f3186a1a0c32886db00421fbc1b389df003500860098005084e04d400b800d0006003c54c87b90976284a00dc36d0ace11cc2c040178026000c00b881510222d542548758802f003421380130006003c54c80170e9e006a00bc4270006005a00dc42700060034009800f15320084002800110be006c5048163016a36cc564882701ea247c1f5836d0ace0eb200dc00d084e004c001800f1532014c3e740178f5a0082001c0030036005c05a8bba8037000c00683491755005e0018005001a12ec0b180b5009628d44418027001a001408c8d210cbe005c2138135052e0c4c44f8bc4802f2a64001801717761c7c5ac801a802f008c00b8abb16b2300a00bc005001a000c609801680472a64002800d0006304c3dd8017823226c41da80e90382005c054829300d9005e0e0800d111e19e44df88728007000c01e8005084e04d400b87170e3e) (q (ReplayFast.packedGroup 1 0x140008021102500160008003001a001c428804d0076053c0028dcb14610016001800110a2001401d814f007e09ac24d4007800200240938005007e) (ReplayFast.packedGroup 0 0xc00288091042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296213 : (runProg 6 (evenMask 217) (s2296213,get4 s2296213 0) p2296213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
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
  intro h14 h22 h27 h28 h30 h44 h50 h52 h58 h59 h64 h66 h73 h113 h128 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2296213 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4077,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1023,Z2048,Z2888⟩,⟨(R u7 Z343 7),Z1227,Z2265,Z3325⟩,⟨Z594,(R u27 Z1559 27),Z2418,Z3820⟩,⟨(R Z805 u78 78),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2699 u114 114),Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4109,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1112,(R u57 Z2076 57),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨(R Z410 u137 137),Z1328,(R u101 Z2304 101),Z3427⟩,⟨(R u30 (R u14 Z662 14) 30),Z1589,Z2463,Z3904⟩,⟨Z864,(R u37 Z1882 37),(R u50 Z2765 50),(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z184,Z4128,Z184,Z184⟩,(R u71 Z1165 71),(R (R Z2167 u105 105) u122 122),Z3158⟩,⟨(R u14 Z459 14),Z1433,(R u14 Z2345 14),Z3550⟩,⟨(R u71 Z733 71),(R Z1657 u128 128),(R u50 Z2560 50),Z3926⟩,⟨(R u27 Z919 27),(R u37 Z1913 37),Z2807,Z4024⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4146,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1203 u22 22),(R (R Z2222 u105 105) u123 123),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z526,(R (R Z1499 u89 89) u125 125),Z2383,Z3665⟩,⟨(R u14 Z770 14),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u113 Z2636 113),Z3946⟩,⟨Z976,(R u37 (R u7 Z1974 7) 37),Z2841,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4085,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1051,Z2053,(R Z2906 u128 128)⟩,⟨(R u71 Z363 71),(R u57 (R u27 Z1239 27) 57),Z2269,Z3352⟩,⟨Z598,(R u27 Z1564 27),Z2432,Z3825⟩,⟨(R Z810 u78 78),Z1852,(R u37 Z2716 37),Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4113,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1126 u94 94),Z2122,(R (R Z3103 u123 123) u128 128)⟩,⟨Z444,(R (R Z1338 u89 89) u122 122),Z2329,Z3495⟩,⟨(R u30 (R u14 Z671 14) 30),(R Z1605 u91 91),Z2472,Z3910⟩,⟨Z878,(R u101 Z1891 101),Z2781,(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4132,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u71 Z1172 71),Z2185,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R (R (R Z488 u66 66) u73 73) u78 78),Z1437,(R u14 Z2349 14),Z3610⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1677 1) 37),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3932⟩,⟨(R u27 Z928 27),(R u101 Z1934 101),Z2813,Z4029⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4151,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1210,Z2253,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z548,(R u30 (R u14 Z1506 14) 30),Z2389,Z3689⟩,⟨(R u14 Z774 14),Z1788,Z2680,Z3951⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 (R u71 Z2000 71) 101),Z2856,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4095,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1060,Z2057,(R Z2910 u128 128)⟩,⟨(R u71 Z367 71),(R u57 (R u27 Z1250 27) 57),Z2274,Z3382⟩,⟨(R Z625 u5 5),Z1569,Z2444,Z3871⟩,⟨(R u1 Z828 1),Z1866,(R u101 Z2736 101),Z3995⟩⟩,⟨⟨⟨Z157,Z4117,Z157,Z157⟩,(R u7 Z1135 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R u14 Z451 14),(R u27 Z1358 27),Z2335,Z3505⟩,⟨(R u7 Z713 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2484 u128 128),Z3918⟩,⟨(R Z885 u22 22),(R u101 Z1901 101),Z2794,(R Z4014 u22 22)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4137,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u27 Z496 27),(R Z1441 u91 91),Z2366,Z3633⟩,⟨Z758,(R u50 Z1726 50),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3936⟩,⟨Z947,(R u101 Z1939 101),Z2824,Z4033⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4160,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1219,Z2257,Z3317⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u30 Z1513 30),Z2401,Z3703⟩,⟨Z778,(R Z1814 u97 97),Z2690,Z3956⟩,⟨Z1005,Z2025,Z2863,Z4068⟩⟩⟩,⟨⟨⟨⟨Z88,Z4104,Z88,Z88⟩,(R Z1075 u69 69),Z2061,(R u57 Z2928 57)⟩,⟨Z386,Z1288,(R u37 Z2287 37),Z3388⟩,⟨(R u14 Z653 14),Z1581,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3900⟩,⟨(R u113 (R u65 Z847 65) 113),Z1870,(R u50 Z2754 50),(R Z3999 u22 22)⟩⟩,⟨⟨⟨Z161,Z4123,Z161,Z161⟩,(R u7 Z1146 7),Z2156,(R u57 Z3118 57)⟩,⟨Z455,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2341,Z3524⟩,⟨(R u7 Z722 7),(R Z1653 u94 94),(R u121 (R u113 Z2525 113) 121),Z3922⟩,⟨Z901,(R u37 Z1907 37),(R Z2801 u114 114),Z4019⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4142,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1199,(R Z2218 u105 105),Z3227⟩,⟨(R u27 Z505 27),(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2377 u78 78),Z3645⟩,⟨Z764,(R u50 Z1732 50),(R u113 Z2623 113),(R Z3941 u22 22)⟩,⟨(R Z969 u91 91),Z1958,Z2834,Z4054⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4164,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1223,Z2261,Z3321⟩,⟨Z586,Z1553,Z2409,Z3754⟩,⟨Z801,Z1822,(R Z2694 u114 114),(R Z3980 u22 22)⟩,⟨Z1019,Z2031,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4078,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1044 u5 5) u22 22),Z2049,Z2889⟩,⟨(R u7 Z344 7),Z1228,Z2266,Z3327⟩,⟨Z595,(R u27 Z1560 27),Z2420,Z3822⟩,⟨(R Z806 u78 78),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2700,Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4110,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1115,(R u57 Z2080 57),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨Z440,(R (R Z1335 u89 89) u94 94),(R u101 Z2311 101),Z3430⟩,⟨(R u14 Z663 14),Z1594,Z2465,Z3907⟩,⟨Z866,(R u37 Z1885 37),Z2767,(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z185,Z4129,Z185,Z185⟩,(R u71 Z1167 71),(R (R Z2168 u105 105) u122 122),Z3166⟩,⟨Z460,Z1434,Z2346,Z3551⟩,⟨(R u71 Z739 71),(R (R Z1658 u94 94) u128 128),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3929⟩,⟨Z921,(R Z1931 u166 166),Z2808,Z4025⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4148,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1205 u22 22),Z2250,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z540 u73 73) u91 91),(R u30 Z1501 30),Z2385,Z3666⟩,⟨(R u14 Z771 14),Z1765,(R Z2645 u123 123),Z3948⟩,⟨Z982,(R u101 (R u71 Z1988 71) 101),Z2843,Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4087,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1054,Z2054,(R Z2907 u128 128)⟩,⟨(R u71 Z364 71),(R u57 Z1244 57),Z2270,Z3353⟩,⟨Z599,(R u27 Z1565 27),Z2434,Z3854⟩,⟨Z811,Z1856,(R (R Z2722 u49 49) u181 181),Z3991⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,(R Z1127 u94 94),Z2126,(R (R Z3104 u122 122) u128 128)⟩,⟨(R u14 Z446 14),(R (R (R Z1339 u89 89) u94 94) u122 122),Z2330,Z3496⟩,⟨(R (R u14 Z674 14) u142 142),Z1606,Z2474,Z3913⟩,⟨(R u50 Z879 50),(R u101 Z1892 101),Z2783,(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4133,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u71 Z1174 71),Z2188,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨(R (R (R Z491 u66 66) u73 73) u78 78),Z1438,Z2356,Z3612⟩,⟨(R u71 Z746 71),Z1712,Z2594,Z3933⟩,⟨(R u27 Z932 27),(R u101 Z1936 101),Z2815,Z4030⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4152,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1212,Z2254,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z551,(R u30 Z1507 30),Z2392,Z3690⟩,⟨Z775,Z1791,Z2681,Z3952⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2011,Z2858,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4097,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1064,Z2058,(R Z2911 u128 128)⟩,⟨(R u71 Z368 71),(R u57 (R u27 Z1251 27) 57),Z2275,Z3384⟩,⟨Z641,(R u27 Z1571 27),Z2450,Z3895⟩,⟨(R (R Z833 u49 49) u145 145),Z1867,(R u101 Z2742 101),Z3996⟩⟩,⟨⟨⟨Z158,Z4118,Z158,Z158⟩,(R u7 Z1137 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R u14 Z452 14),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u14 Z2336 14),Z3506⟩,⟨(R u7 Z714 7),Z1637,(R Z2485 u128 128),Z3919⟩,⟨Z891,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2795,(R Z4015 u22 22)⟩⟩,⟨⟨⟨Z289,Z4138,Z289,Z289⟩,Z1187,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3211⟩,⟨Z497,(R Z1444 u91 91),Z2367,Z3635⟩,⟨(R u14 Z759 14),Z1727,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3937⟩,⟨Z950,(R u101 Z1940 101),Z2829,Z4050⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4161,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1220,Z2258,Z3318⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u30 (R u14 Z1516 14) 30),Z2404,Z3706⟩,⟨Z790,(R Z1817 u97 97),Z2691,Z3957⟩,⟨Z1010,Z2026,Z2869,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4105,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1103,(R u57 Z2067 57),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z389 1),(R u30 Z1293 30),(R u37 Z2290 37),Z3390⟩,⟨(R u30 (R u14 Z655 14) 30),Z1582,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3901 u22 22)⟩,⟨(R u65 Z849 65),(R u37 Z1874 37),Z2755,(R Z4001 u22 22)⟩⟩,⟨⟨⟨Z162,Z4124,Z162,Z162⟩,(R u7 Z1148 7),(R (R Z2164 u105 105) u122 122),(R u57 Z3123 57)⟩,⟨Z456,(R (R (R u27 Z1367 27) u59 59) u155 155),(R u14 Z2342 14),Z3545⟩,⟨(R u7 Z723 7),(R (R Z1654 u94 94) u128 128),(R u121 (R u113 Z2529 113) 121),Z3923⟩,⟨(R (R Z914 u66 66) u114 114),(R u37 Z1908 37),(R Z2802 u114 114),Z4020⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4143,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1200,(R (R Z2219 u105 105) u123 123),Z3231⟩,⟨(R u27 Z509 27),(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z2379 u78 78),Z3651⟩,⟨Z765,Z1734,(R u113 Z2624 113),Z3942⟩,⟨Z970,(R u37 (R u7 Z1962 7) 37),Z2836,Z4055⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4165,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1224,Z2262,Z3322⟩,⟨Z587,(R u27 Z1554 27),Z2411,Z3756⟩,⟨Z802,Z1825,(R Z2695 u114 114),Z3981⟩,⟨Z1020,Z2033,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4079,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1047 u5 5) u22 22),Z2051,Z2895⟩,⟨(R u71 Z361 71),Z1231,Z2267,Z3328⟩,⟨Z596,Z1562,Z2427,Z3823⟩,⟨(R Z807 u78 78),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u37 Z2703 37),Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4111,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1123 u94 94),Z2086,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R u14 Z441 14),(R (R (R Z1336 u89 89) u94 94) u122 122),(R u101 Z2317 101),Z3443⟩,⟨(R u30 (R u14 Z664 14) 30),Z1595,Z2468,Z3908⟩,⟨(R u50 Z868 50),(R u37 (R Z1888 u5 5) 37),(R u50 Z2770 50),(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z186,Z4130,Z186,Z186⟩,(R u71 Z1169 71),Z2170,(R u30 Z3168 30)⟩,⟨Z482,Z1435,(R u14 Z2347 14),Z3599⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1666 1) 37),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3930⟩,⟨(R u27 Z922 27),(R u101 Z1932 101),Z2810,Z4026⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4149,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1206 u22 22),Z2251,(R (R Z3237 u59 59) u191 191)⟩,⟨(R (R Z545 u73 73) u91 91),(R u30 (R u14 Z1503 14) 30),Z2386,Z3668⟩,⟨(R u14 Z772 14),Z1773,Z2678,Z3949⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 (R u71 Z1997 71) 101),Z2850,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4089,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1056,Z2055,Z2908⟩,⟨(R u71 Z365 71),(R u57 Z1245 57),Z2271,Z3359⟩,⟨(R u14 Z605 14),(R u27 Z1566 27),Z2435,Z3866⟩,⟨(R u1 Z814 1),Z1858,(R u101 Z2729 101),Z3992⟩⟩,⟨⟨⟨Z155,Z4115,Z155,Z155⟩,(R Z1128 u94 94),Z2135,(R u57 Z3106 57)⟩,⟨(R u14 Z447 14),(R u27 Z1353 27),Z2332,Z3500⟩,⟨Z705,(R u30 Z1609 30),(R Z2482 u128 128),Z3915⟩,⟨(R u50 Z880 50),(R u101 Z1895 101),Z2788,(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4135,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u71 Z1175 71),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨Z493,Z1439,Z2358,Z3613⟩,⟨(R u71 Z749 71),Z1723,Z2613,Z3934⟩,⟨(R u27 Z935 27),(R u101 Z1937 101),Z2817,Z4031⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4158,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1213,Z2255,(R (R Z3262 u123 123) u128 128)⟩,⟨Z557,(R u30 (R u14 Z1510 14) 30),Z2394,Z3696⟩,⟨Z776,Z1799,Z2682,Z3953⟩,⟨Z1000,Z2022,Z2859,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4099,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1067,Z2059,(R u57 Z2924 57)⟩,⟨(R u71 Z369 71),(R u57 Z1253 57),Z2276,Z3385⟩,⟨(R (R (R Z646 u69 69) u73 73) u78 78),(R u27 Z1572 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3896⟩,⟨(R u65 Z840 65),Z1868,(R u113 (R u101 Z2745 101) 113),Z3997⟩⟩,⟨⟨⟨Z159,Z4119,Z159,Z159⟩,(R u7 Z1139 7),(R (R Z2142 u58 58) u170 170),(R u57 Z3116 57)⟩,⟨(R u14 Z453 14),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u14 Z2339 14),Z3519⟩,⟨(R u7 Z716 7),Z1638,(R Z2486 u128 128),Z3920⟩,⟨Z892,Z1905,Z2799,(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z4139,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,Z1189,Z2201,Z3225⟩,⟨(R u27 Z499 27),(R Z1445 u91 91),Z2369,Z3641⟩,⟨(R u14 Z761 14),(R u50 Z1728 50),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3938⟩,⟨(R Z964 u91 91),(R u101 Z1941 101),Z2830,Z4051⟩⟩,⟨⟨⟨Z334,Z4162,Z334,Z334⟩,Z1221,Z2259,Z3319⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u30 (R u14 Z1519 14) 30),Z2406,Z3752⟩,⟨Z791,Z1818,Z2692,Z3958⟩,⟨Z1017,Z2028,Z2875,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4106,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1106,(R u57 Z2070 57),Z3052⟩,⟨(R u1 Z398 1),(R u30 Z1305 30),(R u37 Z2291 37),Z3424⟩,⟨(R u14 Z656 14),Z1583,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3902 u22 22)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1875 37),(R u50 Z2758 50),(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z163,Z4125,Z163,Z163⟩,(R u7 Z1149 7),(R Z2165 u105 105),(R u57 Z3124 57)⟩,⟨(R u14 Z457 14),Z1431,Z2343,Z3546⟩,⟨(R u7 Z725 7),(R (R Z1655 u94 94) u128 128),(R u121 (R u113 Z2532 113) 121),Z3924⟩,⟨(R (R Z915 u66 66) u114 114),(R u37 Z1910 37),(R Z2805 u114 114),Z4022⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4144,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1201,(R (R Z2220 u105 105) u123 123),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u27 Z512 27),(R (R Z1497 u94 94) u125 125),(R Z2380 u78 78),Z3661⟩,⟨Z768,Z1749,Z2626,Z3944⟩,⟨Z971,(R u37 (R u7 Z1971 7) 37),Z2837,Z4056⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4166,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1225,Z2263,Z3323⟩,⟨Z588,Z1557,Z2414,Z3757⟩,⟨Z803,Z1831,(R Z2696 u114 114),Z3983⟩,⟨Z1021,Z2034,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4082,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1050,Z2052,Z2904⟩,⟨(R u71 Z362 71),Z1233,Z2268,Z3351⟩,⟨Z597,Z1563,Z2430,Z3824⟩,⟨(R Z808 u78 78),Z1847,(R u37 Z2714 37),Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4112,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1124 u94 94),Z2117,(R (R Z3102 u122 122) u123 123)⟩,⟨Z443,(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R Z2325 u105 105) u125 125),Z3446⟩,⟨(R u30 (R u14 Z668 14) 30),(R Z1604 u91 91),Z2470,Z3909⟩,⟨(R u50 Z873 50),(R u101 Z1889 101),(R Z2777 u22 22),(R Z4008 u22 22)⟩⟩,⟨⟨⟨Z187,Z4131,Z187,Z187⟩,(R u71 Z1171 71),Z2181,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z487 u66 66) u73 73) u78 78),Z1436,(R u14 Z2348 14),Z3603⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1672 1) 37),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3931⟩,⟨(R u27 Z926 27),(R u101 Z1933 101),Z2811,Z4027⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4150,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1209,Z2252,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z546,(R u30 Z1504 30),Z2388,Z3670⟩,⟨(R u14 Z773 14),Z1787,Z2679,Z3950⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 (R u71 Z1999 71) 101),Z2855,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4093,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1058,Z2056,(R Z2909 u128 128)⟩,⟨(R u71 Z366 71),(R u57 (R u27 Z1248 27) 57),Z2272,Z3373⟩,⟨(R u14 Z609 14),Z1568,Z2437,Z3868⟩,⟨(R u1 Z825 1),Z1865,(R u113 (R u101 Z2732 101) 113),Z3994⟩⟩,⟨⟨⟨Z156,Z4116,Z156,Z156⟩,Z1129,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3110 57)⟩,⟨Z450,(R u27 Z1355 27),(R u14 Z2333 14),Z3501⟩,⟨(R u7 Z710 7),(R u30 Z1620 30),Z2483,Z3916⟩,⟨(R u50 Z884 50),(R u101 Z1896 101),Z2793,(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4136,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1177,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨Z494,Z1440,Z2361,Z3632⟩,⟨(R u71 Z751 71),(R u50 Z1724 50),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3935⟩,⟨Z940,(R u101 Z1938 101),Z2821,Z4032⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4159,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1217,Z2256,(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u30 (R u14 Z1512 14) 30),Z2398,Z3701⟩,⟨Z777,(R Z1813 u97 97),Z2683,Z3955⟩,⟨Z1001,Z2023,Z2862,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4101,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1072 u69 69),Z2060,(R u57 Z2925 57)⟩,⟨(R u71 Z370 71),(R u57 Z1254 57),(R u37 Z2278 37),Z3386⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z1577,(R (R Z2457 u44 44) u176 176),Z3899⟩,⟨(R u65 Z843 65),Z1869,Z2753,Z3998⟩⟩,⟨⟨⟨Z160,Z4122,Z160,Z160⟩,(R u7 Z1143 7),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨Z454,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2340,Z3521⟩,⟨(R u7 Z720 7),Z1649,(R Z2487 u128 128),Z3921⟩,⟨Z895,(R u37 Z1906 37),(R Z2800 u114 114),Z4018⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4140,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1191,(R (R Z2217 u105 105) u123 123),Z3226⟩,⟨(R u27 Z503 27),Z1447,Z2372,Z3644⟩,⟨(R u14 Z762 14),(R u50 Z1729 50),(R u113 Z2621 113),Z3940⟩,⟨(R Z968 u91 91),Z1957,Z2833,Z4053⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4163,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1222,Z2260,Z3320⟩,⟨Z583,(R u30 (R Z1522 u22 22) 30),Z2408,Z3753⟩,⟨Z794,Z1819,Z2693,Z3959⟩,⟨Z1018,Z2029,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4107,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1109,(R u57 Z2074 57),Z3098⟩,⟨(R u1 Z402 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3425⟩,⟨(R u30 (R u14 Z658 14) 30),Z1588,Z2462,Z3903⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1876 37),(R u50 Z2764 50),(R Z4003 u22 22)⟩⟩,⟨⟨⟨Z164,Z4127,Z164,Z164⟩,(R u71 Z1163 71),(R (R Z2166 u105 105) u122 122),Z3129⟩,⟨(R u14 Z458 14),Z1432,(R u14 Z2344 14),Z3547⟩,⟨(R Z728 u143 143),(R (R Z1656 u94 94) u128 128),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3925⟩,⟨Z917,(R u37 Z1911 37),Z2806,Z4023⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4145,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1202,(R Z2221 u123 123),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z515,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2382,Z3663⟩,⟨(R u14 Z769 14),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u113 Z2632 113),Z3945⟩,⟨Z973,(R u37 (R u7 Z1973 7) 37),Z2839,Z4057⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4167,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1226,Z2264,Z3324⟩,⟨Z593,(R u27 Z1558 27),Z2415,Z3816⟩,⟨Z804,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2697 u114 114),Z3984⟩,⟨Z1022,Z2035,Z2886,Z4076⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296213 ok2296213)
