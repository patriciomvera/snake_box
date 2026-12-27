import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2479550 : Store4 := (node (node (node (node (node (lf 17314365458) (lf 14832771277) (lf 17314365458) (lf 17314365458)) (node (lf 2214797335) (lf 140754603065566) (lf 2214797335) (lf 2214797335)) (node (lf 99517413499013) (lf 2080924) (lf 99517413499013) (lf 99517413499013)) (lf 12349513892)) (node (node (lf 22541666230281) (lf 5839044630) (lf 22541666230281) (lf 22541666230281)) (node (lf 981886983952621714) (lf 3211591) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 468400752277372936) (lf 17047060524) (lf 468400752277372936) (lf 468400752277372936)) (lf 833265998702641304)) (node (node (lf 1216014783430770704) (lf 655392) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 4362346521) (lf 1278087) (lf 4362346521) (lf 4362346521)) (node (lf 1433647) (lf 1695930) (lf 1433647) (lf 1433647)) (lf 17114292383)) (node (node (lf 10335994003) (lf 15638257833) (lf 10335994003) (lf 10335994003)) (node (lf 29139809902627) (lf 12483493912) (lf 29139809902627) (lf 29139809902627)) (node (lf 106114751783085) (lf 13893173320) (lf 106114751783085) (lf 106114751783085)) (lf 1468220762757857351))) (node (node (node (lf 1204359) (lf 647239) (lf 1204359) (lf 1204359)) (node (lf 972878685320454294) (lf 3227907) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 30239321546787) (lf 105564391079976) (lf 30239321546787) (lf 30239321546787)) (lf 3691298838)) (node (node (lf 92919001325701) (lf 119311441666201) (lf 92919001325701) (lf 92919001325701)) (node (lf 120957017759884) (lf 3244363) (lf 120957017759884) (lf 120957017759884)) (node (lf 8560118005452542083208) (lf 13087703092) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12953542831)) (node (node (lf 1433735) (lf 60480119693350) (lf 1433735) (lf 1433735)) (node (lf 106113677910173) (lf 12214919222) (lf 106113677910173) (lf 106113677910173)) (node (lf 7449468967) (lf 13087801408) (lf 7449468967) (lf 7449468967)) (lf 1581121)) (node (node (lf 434201) (lf 15638012073) (lf 434201) (lf 434201)) (node (lf 29140078370853) (lf 125354526933016) (lf 29140078370853) (lf 29140078370853)) (node (lf 106114751766697) (lf 15302516836) (lf 106114751766697) (lf 106114751766697)) (lf 972891882211819656))) (node (node (node (lf 1597603) (lf 1695943) (lf 1597603) (lf 1597603)) (node (lf 87421711769747) (lf 3162383) (lf 87421711769747) (lf 87421711769747)) (node (lf 56628540203047) (lf 126455112319016) (lf 56628540203047) (lf 56628540203047)) (lf 106115288719513)) (node (node (lf 110511187435657) (lf 14967070875) (lf 110511187435657) (lf 110511187435657)) (node (lf 1319071) (lf 3318163) (lf 1319071) (lf 1319071)) (node (lf 102815948431523) (lf 17047126068) (lf 102815948431523) (lf 102815948431523)) (lf 12953510047)) (node (node (lf 3288604689) (lf 1908841) (lf 3288604689) (lf 3288604689)) (node (lf 106113677893777) (lf 1105999) (lf 106113677893777) (lf 106113677893777)) (node (lf 1450033) (lf 117660629778496) (lf 1450033) (lf 1450033)) (lf 4362469408)) (node (node (lf 30238650343447) (lf 1957999) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517145063587) (lf 11544002604) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953460909) (lf 125358687682646) (lf 12953460909) (lf 12953460909)) (lf 1679555))) (node (node (node (lf 1122439) (lf 5436416017) (lf 1122439) (lf 1122439)) (node (lf 102815008776339) (lf 3277077) (lf 102815008776339) (lf 102815008776339)) (node (lf 8486322024707295297670) (lf 12483657772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 101716973658265)) (node (node (lf 95118293082253) (lf 1826911) (lf 95118293082253) (lf 95118293082253)) (node (lf 1318945) (lf 3252619) (lf 1318945) (lf 1318945)) (node (lf 1417261) (lf 17047142454) (lf 1417261) (lf 1417261)) (lf 12550856879)) (node (node (lf 14027202705) (lf 7047258153) (lf 14027202705) (lf 14027202705)) (node (lf 11208532131) (lf 10470227992) (lf 11208532131) (lf 11208532131)) (node (lf 26941055115281) (lf 1695939) (lf 26941055115281) (lf 26941055115281)) (lf 1153027619828400288)) (node (node (lf 118209782161559) (lf 140753462165680) (lf 118209782161559) (lf 118209782161559)) (node (lf 95119098552453) (lf 12886179904) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953460881) (lf 17047535718) (lf 12953460881) (lf 12953460881)) (lf 1925327)))) (node (node (node (node (lf 1106053) (lf 14832738445) (lf 1106053) (lf 1106053)) (node (lf 2214797321) (lf 17249067201) (lf 2214797321) (lf 2214797321)) (node (lf 8412526037914533249156) (lf 94569274638376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1499191)) (node (node (lf 40134926082057) (lf 999917878962077846) (lf 40134926082057) (lf 40134926082057)) (node (lf 87971467575436) (lf 3227975) (lf 87971467575436) (lf 87971467575436)) (node (lf 468400752277356552) (lf 100067638165556) (lf 468400752277356552) (lf 468400752277356552)) (lf 12550758555)) (node (node (lf 1187975) (lf 827429) (lf 1187975) (lf 1187975)) (node (lf 4362346513) (lf 11275395112) (lf 4362346513) (lf 4362346513)) (node (lf 3288719403) (lf 15302344804) (lf 3288719403) (lf 3288719403)) (lf 17114259631)) (node (node (lf 3556974611) (lf 15638241481) (lf 3556974611) (lf 3556974611)) (node (lf 55528088969251) (lf 105563317338136) (lf 55528088969251) (lf 55528088969251)) (node (lf 11879702701) (lf 117661166649416) (lf 11879702701) (lf 11879702701)) (lf 7896134315035445444742))) (node (node (node (lf 1335431) (lf 778319) (lf 1335431) (lf 1335431)) (node (lf 972878684850667656) (lf 3252619) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 30239724216359) (lf 13087604776) (lf 30239724216359) (lf 30239724216359)) (lf 3691298838)) (node (node (lf 110511187370117) (lf 14564376776) (lf 110511187370117) (lf 110511187370117)) (node (lf 2214846487) (lf 3260747) (lf 2214846487) (lf 2214846487)) (node (lf 8560118009301034123400) (lf 109963242962996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12953542815)) (node (node (lf 927837191354318982) (lf 57181517430822) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 106113677910169) (lf 1523847) (lf 106113677910169) (lf 106113677910169)) (node (lf 1433771) (lf 109964048269376) (lf 1433771) (lf 1433771)) (lf 532528)) (node (node (lf 151736094490642) (lf 15973834922) (lf 151736094490642) (lf 151736094490642)) (node (lf 55528894308389) (lf 126454038577176) (lf 55528894308389) (lf 55528894308389)) (node (lf 97318390276241) (lf 15435874383) (lf 97318390276241) (lf 97318390276241)) (lf 1044949476249747592))) (node (node (node (lf 873787397950718084) (lf 1827023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102815008792731) (lf 3211535) (lf 102815008792731) (lf 102815008792731)) (node (lf 100616656707747) (lf 17047027752) (lf 100616656707747) (lf 100616656707747)) (lf 101717107875993)) (node (node (lf 110512261177481) (lf 14832845004) (lf 110512261177481) (lf 110512261177481)) (node (lf 1302683) (lf 3178861) (lf 1302683) (lf 1302683)) (node (lf 129205167038635) (lf 12483739702) (lf 129205167038635) (lf 129205167038635)) (lf 17114341559)) (node (node (lf 5436219409) (lf 57731273498665) (lf 5436219409) (lf 5436219409)) (node (lf 106113677861009) (lf 14362402902) (lf 106113677861009) (lf 106113677861009)) (node (lf 26941189365801) (lf 125357211287616) (lf 26941189365801) (lf 26941189365801)) (lf 12953526449)) (node (node (lf 47832447000599) (lf 201218077605934) (lf 47832447000599) (lf 47832447000599)) (node (lf 125905424130211) (lf 12080873524) (lf 125905424130211) (lf 125905424130211)) (node (lf 11879686289) (lf 17047404630) (lf 11879686289) (lf 11879686289)) (lf 1794253))) (node (node (node (lf 1237127) (lf 1513254010252492816) (lf 1237127) (lf 1237127)) (node (lf 120409073868947) (lf 3244321) (lf 120409073868947) (lf 120409073868947)) (node (lf 1384489) (lf 105564659515436) (lf 1384489) (lf 1384489)) (lf 106115288604825)) (node (node (lf 95118293049477) (lf 1144036915530023070) (lf 95118293049477) (lf 95118293049477)) (node (lf 2214846489) (lf 3187075) (lf 2214846489) (lf 2214846489)) (node (lf 792728653582860428) (lf 12886425664) (lf 792728653582860428) (lf 792728653582860428)) (lf 12550856863)) (node (node (lf 7674638256168252833928) (lf 15638257893) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11476967587) (lf 92369177608216) (lf 11476967587) (lf 11476967587)) (node (lf 35737416605713) (lf 14362894422) (lf 35737416605713) (lf 35737416605713)) (lf 1630403)) (node (node (lf 100615985488019) (lf 130857454665904) (lf 100615985488019) (lf 100615985488019)) (node (lf 125905692598437) (lf 1597596) (lf 125905692598437) (lf 125905692598437)) (lf 1482805) (lf 1794243)))) (node (node (node (node (lf 1204357) (lf 1695823) (lf 1204357) (lf 1204357)) (node (lf 828750302635278472) (lf 3187075) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1368103) (lf 98967321215016) (lf 1368103) (lf 1368103)) (lf 450598)) (node (node (lf 1188989885655154697) (lf 118761685827734) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 120957017759898) (lf 3162443) (lf 120957017759898) (lf 120957017759898)) (node (lf 6789194545579406164104) (lf 12483723316) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12550750362)) (node (node (lf 1433745) (lf 15571132580) (lf 1433745) (lf 1433745)) (node (lf 10625612834976808763408) (lf 11543830572) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 3288719399) (lf 15436562534) (lf 3288719399) (lf 3288719399)) (lf 17114259615)) (node (node (lf 204819) (lf 15638241449) (lf 204819) (lf 204819)) (node (lf 29140078338083) (lf 13087473688) (lf 29140078338083) (lf 29140078338083)) (node (lf 11879702697) (lf 126457259802696) (lf 11879702697) (lf 11879702697)) (lf 8486430125394151096454))) (node (node (node (lf 1335443) (lf 909391) (lf 1335443) (lf 1335443)) (node (lf 7969822190145161576584) (lf 3285391) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 56628540153895) (lf 11274936360) (lf 56628540153895) (lf 56628540153895)) (lf 12282290327)) (node (node (lf 110512261111941) (lf 14564376728) (lf 110512261111941) (lf 110512261111941)) (node (lf 6375612447) (lf 3178833) (lf 6375612447) (lf 6375612447)) (node (lf 8560118009301034107016) (lf 125356405981236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 17114341563)) (node (node (lf 1187857) (lf 130857454854310) (lf 1187857) (lf 1187857)) (node (lf 88521223381137) (lf 12886007872) (lf 88521223381137) (lf 88521223381137)) (node (lf 1433767) (lf 12885549120) (lf 1433767) (lf 1433767)) (lf 532512)) (node (node (lf 1237015) (lf 827437) (lf 1237015) (lf 1237015)) (node (lf 55528894341157) (lf 17046896664) (lf 55528894341157) (lf 55528894341157)) (node (lf 11879686313) (lf 15436734566) (lf 11879686313) (lf 11879686313)) (lf 2703438))) (node (node (node (lf 11074084997) (lf 1958095) (lf 11074084997) (lf 11074084997)) (node (lf 102814874558611) (lf 3244303) (lf 102814874558611) (lf 102814874558611)) (node (lf 100617059377319) (lf 98967589650476) (lf 100617059377319) (lf 100617059377319)) (lf 106115288703145)) (node (node (lf 110512261243017) (lf 14832844956) (lf 110512261243017) (lf 110512261243017)) (node (lf 1302679) (lf 3244399) (lf 1302679) (lf 1302679)) (node (lf 1053937981860438178) (lf 105565330604086) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 17114341551)) (node (node (lf 10805715085) (lf 7047274537) (lf 10805715085) (lf 10805715085)) (node (lf 2617548835) (lf 15301927012) (lf 2617548835) (lf 2617548835)) (node (lf 35737416622125) (lf 126456722931776) (lf 35737416622125) (lf 35737416622125)) (lf 12953526433)) (node (node (lf 100615582834835) (lf 17114718439) (lf 100615582834835) (lf 100615582834835)) (node (lf 99517413499043) (lf 12215091254) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953460905) (lf 126459138850916) (lf 12953460905) (lf 12953460905)) (lf 1925325))) (node (node (node (lf 1368199) (lf 14027399313) (lf 1368199) (lf 1368199)) (node (lf 981871590655615122) (lf 3178801) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 468400752277372964) (lf 13087637548) (lf 468400752277372964) (lf 468400752277372964)) (lf 864792845495992488)) (node (node (lf 112711552966797) (lf 770128) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362346527) (lf 3219847) (lf 4362346527) (lf 4362346527)) (node (lf 96768634470540) (lf 1597626) (lf 96768634470540) (lf 96768634470540)) (lf 17114292407)) (node (node (lf 1204243) (lf 128108608659625) (lf 1204243) (lf 1204243)) (node (lf 1351717) (lf 94568200896536) (lf 1351717) (lf 1351717)) (node (lf 35737416572945) (lf 15302418532) (lf 35737416572945) (lf 35737416572945)) (lf 827465)) (node (node (lf 118209782145171) (lf 1153052362061512880) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517145063557) (lf 13423050824) (lf 99517145063557) (lf 99517145063557)) (lf 434212) (lf 1925339)))) (node (node (node (node (lf 1597573) (lf 663631) (lf 1597573) (lf 1597573)) (node (lf 972865490711134344) (lf 3195139) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 25841275035683) (lf 12483625000) (lf 25841275035683) (lf 25841275035683)) (lf 450582)) (node (node (lf 84122371432581) (lf 122060220711062) (lf 84122371432581) (lf 84122371432581)) (node (lf 120956816408716) (lf 3195211) (lf 120956816408716) (lf 120956816408716)) (node (lf 8560118009301034123428) (lf 105565196386356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12953542839)) (node (node (lf 1302663) (lf 1892455) (lf 1302663) (lf 1302663)) (node (lf 88521357631641) (lf 12080701492) (lf 88521357631641) (lf 88521357631641)) (node (lf 7449485359) (lf 2080954) (lf 7449485359) (lf 7449485359)) (lf 1144019870683611294)) (node (node (lf 434195) (lf 128108474212521) (lf 434195) (lf 434195)) (node (lf 55528894275619) (lf 13892780056) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953460911) (lf 17047289928) (lf 12953460911) (lf 12953460911)) (lf 8486466157489704943750))) (node (node (node (lf 1597587) (lf 1712335) (lf 1597587) (lf 1597587)) (node (lf 972878685320454280) (lf 3227913) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 56628540137507) (lf 13892911144) (lf 56628540137507) (lf 56628540137507)) (lf 101167352037526)) (node (node (lf 92919001391241) (lf 14832853147) (lf 92919001391241) (lf 92919001391241)) (node (lf 6375596055) (lf 3293521) (lf 6375596055) (lf 6375596055)) (node (lf 102816082665643) (lf 126455917625396) (lf 102816082665643) (lf 102816082665643)) (lf 12953510063)) (node (node (lf 3288473609) (lf 127558852591782) (lf 3288473609) (lf 3288473609)) (node (lf 106113677893785) (lf 13422878792) (lf 106113677893785) (lf 106113677893785)) (node (lf 1958063) (lf 13893107776) (lf 1958063) (lf 1958063)) (lf 4362469408)) (node (node (lf 30238247673875) (lf 24428445740) (lf 30238247673875) (lf 30238247673875)) (node (lf 95119098552483) (lf 11275567144) (lf 95119098552483) (lf 95119098552483)) (node (lf 106114751766673) (lf 2080975) (lf 106114751766673) (lf 106114751766673)) (lf 1695949))) (node (node (node (lf 90169349832837) (lf 1712209) (lf 90169349832837) (lf 90169349832837)) (node (lf 120409073885339) (lf 3293455) (lf 120409073885339) (lf 120409073885339)) (node (lf 127005875314855) (lf 100067101294636) (lf 127005875314855) (lf 127005875314855)) (lf 106115288703129)) (node (node (lf 95117487743109) (lf 14832730268) (lf 95117487743109) (lf 95117487743109)) (node (lf 1826975) (lf 3309935) (lf 1826975) (lf 1826975)) (node (lf 1053944579064422562) (lf 13893025846) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 17114341535)) (node (node (lf 10805715081) (lf 57731273269289) (lf 10805715081) (lf 10805715081)) (node (lf 23092294615075) (lf 2080903) (lf 23092294615075) (lf 23092294615075)) (node (lf 35737416622121) (lf 17047224384) (lf 35737416622121) (lf 35737416622121)) (lf 17248559265)) (node (node (lf 100615985504407) (lf 140753462165712) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517413531813) (lf 1523868) (lf 99517413531813) (lf 99517413531813)) (node (lf 11879653521) (lf 17047519332) (lf 11879653521) (lf 11879653521)) (lf 1794255))) (node (node (node (lf 1630343) (lf 1761367) (lf 1630343) (lf 1630343)) (node (lf 981886983952629915) (lf 3309873) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 468396903785332744) (lf 126455380754476) (lf 468396903785332744) (lf 468396903785332744)) (lf 864792845495992472)) (node (node (lf 918828891648401540) (lf 770080) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 2214797329) (lf 10201653272) (lf 2214797329) (lf 2214797329)) (node (lf 96768634421388) (lf 13423296584) (lf 96768634421388) (lf 96768634421388)) (lf 17114292399)) (node (node (lf 188435) (lf 15638257865) (lf 188435) (lf 188435)) (node (lf 24741763391523) (lf 98966247473176) (lf 24741763391523) (lf 24741763391523)) (node (lf 11215908654132681342992) (lf 2080963) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 56630687899719)) (node (node (lf 1253401) (lf 1876149) (lf 1253401) (lf 1253401)) (node (lf 125905424130181) (lf 15302099044) (lf 125905424130181) (lf 125905424130181)) (lf 12416622757) (lf 1053962173398220994)))))
set_option maxRecDepth 65536 in
private def p2479550 : Prog := (q (q (q (q (q (q (q (q (w 0x4f21bdc10d0491 0x5440e5437d8346 0xa2415c82a886ff 0xa221c0c00103da) (w 0xa4a144c0010516 0x40208287057a 0xe0e01c813e8517 0x4da1c2c0c10399)) (q (w 0x36e09f813d01b6 0x16a09bc10d0309 0x3a40be43878072 0x5f406e812c81d3) (w 0xa4c15e82a68713 0x4a1c5c04103da 0x49219ec33d0596 0xc6a0b4c19b02d2))) (q (q (w 0x12a1c6c16d02ea 0x6ac025438f8162 0xe4e089818e8723 0x4b21cac1170251) (w 0x4a21cbc0f702da 0x52c025439981e6 0x4ac06c812c8737 0x6d40db804a81b3)) (q (w 0x694058839a873b 0xe460d483908163 0x12a1cdc1310349 0x7621cfc1bf0382) (w 0xa9c0f643a182ea 0x6e40dd804a854f 0x83c10a827a8747 0xa1415281ec874b)))) (q (q (q (w 0xe9e10e804a850b 0x59e0bc81670095 0x7320b2c1650095 0x6dc0b343a98172) (w 0x94c086811c8757 0xebe03c818e875b 0xa360f6828d0555 0x63a154c2a903d9)) (q (w 0xa4c02042ab80fa 0x5bc0b0804a8527 0xec6039818682c3 0xa2a11cc239044d) (w 0xe3a1d9c07100de 0xdda0a6c18f029a 0x6540c0438f84fe 0xa3e15c828e876b))) (q (q (w 0x2a21dbc0350255 0x4aa1dcc039019a 0x2921ddc1770066 0x3bc07c8013012a) (w 0x3e6165804a81df 0x7ce11b81f30469 0x3b61a980ed02f9 0x3b413681ad0685)) (q (w 0xb9c0da804a81db 0x34406480cf057e 0x6b4170423583e6 0xa0c0cd83a0846f) (w 0x19c07283808743 0x3a418683bd82fa 0x8d611a82370742 0x8de0be80dd0489))))) (q (q (q (q (w 0x3b411a830904ca 0x12a076c06901d2 0x12a11ac1c3038a 0xe220d8c1b1035e) (w 0xc4c0cd803502ea 0xbb41bb826301d2 0x994122426384da 0x3a40be831301ba)) (q (w 0x98c1b381dd06ee 0x3b603480ed06ae 0x5f2122c0fb0489 0x9d413e42638486) (w 0xe4051430d84be 0xe1e10e83868713 0xe860f781f70465 0xd1a1dfc06905c1))) (q (q (w 0xdf406d43c1873a 0x28c117823303ea 0x114068816f0072 0x5bc1c841f383e6) (w 0xaec159826e845f 0x98c0f6c1ed054a 0xb8a137c34d01da 0x7cc1c842a580d2)) (q (w 0x6b416b42b38742 0xf02159c26f0566 0xb2c13783a103e6 0x9d413c41f38566) (w 0x3b4190426f8506 0xc640d6831a8567 0x3b60f982b301da 0x88a07cc34101f1)))) (q (q (q (w 0x80c09e41f380f2 0xee41cf83568407 0xcec166834f01da 0xc601883868447) (w 0x58e0b981630095 0xbe4111c2230549 0xace01c80a8854b 0xe741a383b90721)) (q (w 0xb2e07682a50772 0x49c132826306d1 0x66c0778185020a 0x4dc1b640ef86b2) (w 0x98c1b483a504b6 0x3be1a080ef061e 0x3bc19b81b306dd 0x3be15280ed0596))) (q (q (w 0xe72082c2b30721 0xa9408283470566 0xa1c00040ed81da 0x3b403482e68003) (w 0x6b418040ed81de 0xb62077c2a501da 0x3bc17b410580d2 0x76c0f240ed81da)) (q (w 0x49e0ed81e281df 0x8ea0f1c1db03cd 0x7408c41e58426 0x79e103821a8233) (w 0xeea109c20d04e5 0xa54020421b84d2 0x98e14880408477 0x98a020c2970081)))))) (q (q (q (q (q (w 0xaf400042638576 0x9ce15e82a68003 0xaba143c2b90545 0xac402042918562) (w 0x7c60f880128083 0x4a0edc1db0025 0xc7400941fb83f6 0xa5e1858012852b)) (q (w 0x4a151c35f0025 0xbec00942a586ba 0xabe1ad8012854f 0x4a158c3290025) (w 0xb9400942b38692 0x3e00781fe8027 0x7fa003c00703fd 0x8240f040118022))) (q (q (w 0x3be10880ee83c3 0x78a093c211024d 0x7c0ed41e38422 0x7fe162829483b7) (w 0xa8a104c2c3052d 0xb54152421185ae 0xa5e16082a6852b 0xac2151c2d3055d)) (q (w 0xb3415942a5858e 0x4e15f8012854f 0x3ae17780eb05fd 0xabe08480df023d) (w 0x1c008800f0679 0x79c14282ac8563 0x79e0f38240850b 0x8f2156c03b002d)))) (q (q (q (w 0xd4a103c2070416 0x4240c2420b84fe 0xae613f82fe8567 0x5260a481470239) (w 0x2ae05580af047d 0x592057c16f0705 0x2f40e6416582ee 0x57406181d08577)) (q (w 0x7460ef822082bb 0x42e08581090515 0x77e13a80b70501 0x12a110c30d074e) (w 0xa22064c0d10192 0x51412440e781ce 0x64c1ca4147828e 0x3cc0ed824e8493))) (q (q (w 0x3408141db81fe 0x52c09a4005800a 0xb407f812c8207 0xa0608b818e8297) (w 0x63a016c02d03d5 0x32215ec01b003a 0x63a15fc1d9036a 0x30c120418f816a)) (q (w 0x1f411342198432 0x49e00f812680fb 0x93e08b825d049d 0x340fe81030349) (w 0x3c108409b8136 0x692081c36f0022 0x1c08142c18266 0x7c077400786de))))) (q (q (q (q (w 0x40e00f81e281df 0x52a0f1c3410561 0x99c016414b84ce 0x76e12e81da805b) (w 0xa220a6c2bd0299 0xeac0ec40e181c2 0x10602082b68563 0xade19c81ad0665)) (q (w 0xfa165c0970735 0xfe05280a700aa 0xe8c0e3814f04d5 0xe441cf81a50166) (w 0xb2c01e80390022 0x4f2008c1310016 0x2cc008800b02c6 0xba2008c131034a))) (q (q (w 0x1bc0c4405580d2 0x5540ad829280df 0x6b41b740a584e6 0x7dc0f781e3069e) (w 0x3dc1da40a783f2 0x56e141836e82ab 0x72a0e3c10d0315 0x81410c838b028e)) (q (w 0x9a41b683610576 0xe2a0a3c25104c2 0x72c06181e382ae 0xc3c15d8205039a) (w 0xd3a053c0a7028e 0x9dc13d837f02b6 0x29e10a820f014e 0xa2a0a3c28f0049)))) (q (q (q (w 0x80c054415b81aa 0x29c025403d807a 0x7be05383908097 0x59a058c0a70161) (w 0x29c0a64167814e 0x58e0538162829b 0x8d20fbc0a70739 0x29c0d841f9814e)) (q (w 0x816053822e8363 0x3a0b0c0a702c1 0x29c0b2400f814e 0x32605380c882cb) (w 0xac2107c0a70441 0x29c15f4215814e 0x4605380108433 0x29e00d801f0449))) (q (q (w 0x7e2110c1930501 0x44c1cc4225857a 0x5cc0668030845f 0x8960c982248063) (w 0x32e06980cb0095 0x2404a83890095 0x94606380a2846b 0x21211cc239047d)) (q (w 0x12a11fc02f019a 0xa411f8085018e 0x9de1d4808484d7 0x9da092c1650249) (w 0x15c0a641658326 0x22603c808b0112 0x22a049c09304a1 0x76c124408b8032))))))) (q (q (q (q (q (q (w 0x7a20edc11704ba 0x7741bb4249842e 0x97602f818684a3 0x3a13bc27f064d) (w 0x272007c0950582 0x5f204ec1a50166 0x14c120428181ca 0x6020e7c0c3039e)) (q (w 0x56a145c19901ee 0x7340c28051028a 0x19c0be82bb0396 0x40401582ac82b7) (w 0xaec05281ca8057 0x4960c78124855b 0xc0c08080f50411 0x3c407e81fe81eb))) (q (q (w 0x18207ac0f501ee 0x48203dc07b0122 0xa0c10a40918046 0x63e129837a8243) (w 0x492104c00304d5 0x43c1d94125857a 0x43e0c281870222 0x4a088c035072d)) (q (w 0x442009c0090006 0xa22088c19904d2 0x35c1c042158502 0xce01981ea81af) (w 0x4d60df81350349 0x10610680410425 0xd0a0f5c2650259 0x22a106c31904da)))) (q (q (q (w 0x25409a408b8036 0x86e10d81f8826b 0x4f2129c1a90191 0xd52099c133040a) (w 0x4f61388275031e 0xe02048c2570121 0x3a418d425780ce 0x14c09142238446)) (q (w 0x8605f80210482 0x19408e81070701 0x20e041824080a7 0x14c0a1814501ad) (w 0x2ec0f3405380ca 0xa7414f82630522 0x48c14280828177 0x8402980bb02be))) (q (q (w 0xb8c10582590486 0x88c1938139069a 0x20e008833a80a7 0x31408f81470535) (w 0x90405680510216 0x4f413d8217047a 0xe02028c151069a 0xcd4028811d0212)) (q (w 0xa9c02e824303f2 0xd5c166834d0106 0x964015803100fe 0xc9c1a5827f06a6) (w 0x51c15a402b8446 0x52408f8213009e 0x63c121810d075a 0x17616681f880a3))))) (q (q (q (q (w 0xac12f805106a9 0xd4c12c805d066a 0x14c03f803104fe 0xd2c1ab8223064e) (w 0x14611182768057 0xac02881dd06a5 0xc6c136820a8057 0xae11183270056)) (q (w 0x1461bc81ad0689 0xd5200ac01500b5 0x78a029c0510396 0xaec088831102ba) (w 0xe1417581dd06ca 0xd541b5827f06ea 0x29202dc05300a2 0x14c02d831f0576))) (q (q (w 0x146028835506d6 0x90c12b80e503d9 0x144197836b02fa 0x7640bc81ee80a3) (w 0x8140ec405384a6 0x17607382a880b7 0x892041c1af0195 0x6f416b40a5805e)) (q (w 0x124023804301f2 0x92416740438592 0x7c00c81dd0482 0x11c13f82d4808f) (w 0x6400d80870172 0x91415682c4808f 0xb3c0ee82d504ca 0x33c153819d03d2)))) (q (q (q (w 0x22c1208217052e 0x7c00c82d10172 0x2400180470306 0x6c04380430016) (w 0xec402140478032 0x11e00580470026 0x11e02380a705a5 0x11e023821f0459)) (q (w 0x4c04081870085 0x6c11c40138016 0x4c02382d3003e 0x7400c81688027) (w 0x474027811e803b 0xb1c0cb8084803f 0x6606780190036 0xc15382d102b5))) (q (q (w 0x6e021800b0012 0x17c035828d0531 0x6c0c3807f05a2 0xb0a00dc0430026) (w 0x7fc154801d01c2 0xb440be83bd01ba 0xa5c00d801900ce 0x2c00480030026)) (q (w 0x2612d80508007 0x40a005c24701dd 0x9d40284013848e 0x6e12680508033) (w 0x14200ec2470231 0x984028404384be 0x12608b8050808f 0x142027c26f00a1)))))) (q (q (q (q (q (w 0x83c028408783be 0x29e11080508117 0x142056c1db00a1 0x6540ec4051849e) (w 0x9a410e80328177 0x2fe15b83348067 0x12a062c1e10495 0xc0f7404b8006)) (q (w 0x2c600180b081af 0x58a06ec00302cd 0xc0fb40e18006 0x39e00181f881cb) (w 0x3b2077c0030361 0xc0f840ed8006 0x40e001820481f3 0x582083c00303f5))) (q (q (w 0xc06441098006 0x22e001808a8193 0x862085c0030241 0xc06541178006) (w 0x466001821a8197 0x4ca08ec00304a5 0xc029411f8006 0x16e001805a80a7)) (q (w 0x272001c0030105 0x3600681310022 0x6440ec817901dd 0x27601780ee8107) (w 0xeda001c0030105 0x37404540838336 0x392043c1b5010e 0x4b2045c10b01a6)))) (q (q (q (w 0x47407640dd833e 0x17602e81ec81df 0x912041c1750105 0x9a4041410b84ca) (w 0xb741c2831a8107 0x48610383b2823b 0xaa2096c2070475 0x81c1494133840e)) (q (w 0x4f610382728273 0x7b20a1c2070519 0x81c1564147840e 0x43e103810e82a3) (w 0xa120adc2070701 0x81c1de415f840e 0x176103805c82c3 0x7920b1c27f0661))) (q (q (w 0x56409041678462 0x8c04882af02a6 0x1d40564023821a 0x58402e4091814e) (w 0x12a02ec06702fa 0x1ee03a823f00f6 0xddc145826d0641 0x55419040ad84fe)) (q (w 0xbb41c2835704da 0x1a056c38f015a 0x28c0d18097007a 0x6a406481ab0212) (w 0x47a003c0d70072 0x7f400782110076 0x1e008800703ea 0x312007c2b302b5))))) (q (q (q (q (w 0x1cc038812d050e 0xae01582f8807b 0x64c0d780cb0109 0x20c1154071831a) (w 0x75c047408380e2 0xebc04181930006 0x1c604e819300e2 0xcfa041c1150095)) (q (w 0x12a047c367037a 0x59204cc0990372 0x18204ec02f00ea 0x89403a83470132) (w 0x1640164099813a 0x5dc0f5402d8296 0x16607f80290326 0x16602c822506e5))) (q (q (w 0xd4402c80990545 0x294092405980e2 0x64c02c811301e6 0x4c024405986e6) (w 0x64c11281190066 0x7741b1403386e6 0xce019805906e2 0x27a02cc23f05e5)) (q (w 0x2cc1188167037a 0x1e403d806100fa 0x82417c407b8326 0x1f603880790326) (w 0x21403e80450299 0x11603c81930052 0x124114800b00f5 0xa9c1558089022a)))) (q (q (q (w 0x1e41c98071008a 0x7ca022c0330326 0x12402580b70016 0xd401783af022a) (w 0xcc03c8193011a 0x1160e6804480e3 0x212038c0710172 0x64c01480450172)) (q (w 0xcf2014c03300f2 0xa408381e5037a 0x89c05b81930726 0x1ea014c03300f2) (w 0xa40c982ab022a 0x2c05340298066 0x1e403882290052 0x164073400b8066))) (q (q (w 0x142014c1930662 0x87c093832b03a2 0xb404181288067 0x8bc00982a501fe) (w 0xcc01a82670122 0x1b4005821f0326 0x23a005c07700ea 0xcb40c9811903ba)) (q (w 0x63419880290016 0x6ec1a3400b8052 0x6f418c4013838a 0xa0c19040298642) (w 0xb40298318805b 0xfa016c19505e2 0x25404d81f50466 0x3f4190820d026a)))))))) (q (q (q (q (q (q (w 0x9fc0c080f501e2 0x4740cc811b05e2 0x974007402d805a 0xb41818029062e) (w 0xc54033815a801f 0x3540c2402d801e 0xa418b802d02fa 0x4e2007c00f062a)) (q (w 0xb7a014c0bd0186 0x840af400b8016 0xb60b8800e8043 0x8ca019c151064d) (w 0x7201ac0f9020e 0x3ec007401d81b2 0x1161c282e8807f 0x3ba028c283010d))) (q (q (w 0x9541bd40538206 0x19e09d800e80b3 0x4ca036c12f001d 0x8c0e34071842a) (w 0x92c03981e08047 0x37c00082a10316 0x71a000c10d00de 0x400f8149007a)) (q (w 0x43412a80590046 0x940ab81228003 0x4f414782410052 0x574099815f0486) (w 0x5bc007401f83ba 0x9607b800e8047 0x3a01ec16d001d 0x404007406f82d6)))) (q (q (q (w 0x1d609f800e80e7 0x3a03bc0db001d 0xec00740798262 0x1ee0b9800e8077) (w 0x3a01bc037001d 0x38400740398072 0x20e076800e80fb 0x3a042c203001d)) (q (w 0x2bc00740878212 0x2360aa800e8113 0x3a008c011001d 0x8d400740318062) (w 0x246088800e811f 0x3a04cc28b001d 0x16c007409b8216 0x36006800e80b7))) (q (q (w 0x3a003c007001d 0x1141a9400f80a6 0x7600e812a808b 0xc041a38071000d) (w 0x9b41c7405380c6 0x82031c0690662 0x51c12c81dd01c6 0xc4c120806502b6)) (q (w 0x1a41988063015a 0xd5c00383468043 0x304003c30104da 0x14c0b140638042) (w 0x3041ab806306ee 0x6b417b40218042 0x3940bf808880a7 0xb402981170342))))) (q (q (q (q (w 0x46c010807f0506 0x4dc17a40218306 0x14e17b82ef034e 0x14c0cd808b0601) (w 0x82031c10500a7 0x23417940018002 0x600082ef00c6 0x4032c26d0571)) (q (w 0xbd2000c06305e6 0x618080010366 0x6000805305b1 0x43417e809105dd) (w 0xbfc02f818903ba 0xa6413f806b05ea 0x19417b8143037a 0xc041c282d902f6))) (q (q (w 0xbca000c00105f2 0x6000805380ba 0x17e08d80eb02f9 0x402f8009046d) (w 0x9641c2801e80bf 0xbcc13f82ff003f 0xbf2031c2f900be 0xc04000805103ba)) (q (w 0x17c17982b900c6 0x5d4027830080a3 0x402882ef008e 0x54401281808003) (w 0xbe41c282d90332 0x14c02882ef0002 0x13e13683768003 0x18403680b5011d)))) (q (q (q (w 0x14604a80b1034a 0x1f4025806d00cd 0x84401d80730126 0x4018801100a2) (w 0x13c1c282ed068e 0x4400383768023 0x1c1288366800f 0x174198400784fe)) (q (w 0xe1416d4007800e 0xc240d683068023 0xc22008c0070022 0x33c000402b8056) (w 0xee05480008063 0x8ca007c00f0001 0x1a027c1f503fa 0x640034051835a))) (q (q (w 0x14e0de80068033 0x17e0c281450051 0x174182800b0645 0x17c1c2802902ae) (w 0x2e0e681cb027a 0x1a014c283000d 0x70c003405f8366 0x18e0da800680c3)) (q (w 0x1a032c1b7000d 0x6fc00340678382 0x1ae04a8000800f 0x2036c0970001) (w 0x3440004071819a 0xe601c80008113 0x2045c0c70001 0x18402540018146)))))) (q (q (q (q (q (w 0x3403681a480c3 0x14050400d80f2 0x12a002c00100ea 0xbc046c06500c6) (w 0x1d200ec14f003a 0x5601b8201002a 0xa540398027002d 0xe4038800100d6)) (q (w 0x1c00680670096 0x5440e480450686 0x8c04481d8801b 0x1441a14017811a) (w 0x62006c00d06a6 0x762011c27100b2 0x2340cb80d302f2 0x74c04140278052))) (q (q (w 0xd4c02d800d065a 0xbc0188054805f 0xd0c1a9800d065a 0xd2017c3530052) (w 0x8cc042801500f2 0xec000806d00d6 0x1c02540018072 0x34005802e802b)) (q (w 0x1c40458014805f 0xcb40b0802e802b 0x19c025400d801a 0x11c13e4007800e) (w 0x12400d402f8032 0x17c05f401b8032 0x2c01540358392 0x1c03d8000806f)))) (q (q (q (w 0x32000c151060e 0x60158001003e 0x73c0e380ab0081 0x50413d804300b2) (w 0x22c19f804b00fa 0x1c199802303ba 0x90410b826d00e2 0x7740af401f8172)) (q (w 0x7c1708007009a 0x405c800d0482 0x1c4030401f8056 0x14c17040138026) (w 0x4e00f80010026 0x4c16d8015060d 0xe1401540018002 0x17419340018002))) (q (q (w 0x2440ee834a8027 0xcea009c2e30026 0x9403a8039000e 0x41c68069064e) (w 0x4e000800d0026 0xb8403a8039000d 0x2c012803d0132 0x6a000c0130002)) (q (w 0xe140004015808e 0x9b400640018026 0xa000c001001b 0x14417040038052) (w 0x2ec044808c8027 0xe4002401b82ea 0x144032808d010e 0x902002c00d0002))))) (q (q (q (q (w 0xa400b401f8102 0x66c0288306802f 0x5c00080130002 0x1da011c00d0002) (w 0x74c002803903fa 0x4028808d00c6 0xc4011811b001a 0x14419240058002)) (q (w 0xb7c00782e08047 0x3400081c9000a 0x160068001002e 0x43c0178217003d) (w 0xc1c199804d030e 0xa4028805f011a 0x17c0d0400f805a 0x403f800f0236))) (q (q (w 0x400b8005001a 0x9c0094005801a 0x42007c0050002 0x3c03f80290036) (w 0xea002c001000a 0x75401c8077009e 0x82008c08d00c6 0x3c0028001001a)) (q (w 0x9fc000c001006a 0x361328000800b 0x2007c09b0001 0xfc00040098012) (w 0xa401682788003 0x8c0b080190012 0x15c06e4009800a 0x1c037808300e2)))) (q (q (w 0x58402380010676 0x2400583270056 0x540154001800a 0x1400480010016) (w 0x1441df83248003 0x5d400e8278800f 0x4014819b001a 0x5c02880108003)) (q (w 0x3a41834009805a 0x8c004800100a2 0x140038003000e 0xda001c0330003) (w 0xa000c00f0002 0x2800102c2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2479550 : (runProg 5 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h28 h30 h33 h42 h48 h56 h58 h60 h62 h64 h94 h95 h106 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u60 (R u48 (R u42 Z2235 42) 48) 60)
  have u46 := (R u62 (R u48 (R u42 Z2341 42) 48) 62)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u61 := (R (R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64) u190 190)
  have u54 := (R (R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u53 := (R u61 (R u54 (R u37 Z2708 37) 54) 61)
  have u118 := (R u54 Z2753 54)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have u34 := (R (R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u46 46) u58 58) u170 170)
  have u10 := (R (R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u46 46) u58 58) u170 170)
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u74 := (R u10 Z440 10)
  have u98 := (R u34 Z1712 34)
  have u38 := (R u54 (R u37 (R u34 Z1911 34) 37) 54)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R u101 Z1933 101),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,⟨(R u10 Z547 10),(R (R Z3258 u123 123) u125 125),(R u10 Z547 10),(R u10 Z547 10)⟩,⟨Z907,(R (R Z3979 u14 14) u63 63),Z907,Z907⟩,(R (R (R Z1335 u74 74) u89 89) u94 94)⟩,⟨⟨Z158,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z158,Z158⟩,⟨(R Z651 u69 69),Z3644,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z995 u28 28) u148 148),(R Z4016 u63 63),(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩,(R Z1444 u124 124)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64) u176 176),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u48 Z777 48),(R Z3898 u14 14),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1129,(R Z4055 u29 29),Z1129,Z1129⟩,(R u95 Z1595 95)⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R u120 Z2680 120),(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,⟨Z866,(R Z3944 u29 29),Z866,Z866⟩,⟨Z1210,Z4104,Z1210,Z1210⟩,(R (R Z1787 u3 3) u33 33)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u37 (R u7 Z1971 7) 37),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z595 u74 74),Z3321,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z919,Z3984,Z919,Z919⟩,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155)⟩,⟨⟨Z181,Z2258,Z181,Z181⟩,⟨(R (R Z704 u74 74) u94 94),Z3665,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1020,Z4021,Z1020,Z1020⟩,(R u95 Z1581 95)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z2616 u49 49) u59 59) u179 179),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z787,Z3906,Z787,Z787⟩,⟨(R u7 Z1148 7),Z4066,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z1606⟩,⟨⟨(R u42 (R u10 Z456 10) 42),(R u120 Z2692 120),(R u42 (R u10 Z456 10) 42),(R u42 (R u10 Z456 10) 42)⟩,⟨Z875,Z3954,Z875,Z875⟩,⟨Z1219,Z4121,Z1219,Z1219⟩,(R Z1866 u98 98)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u101 (R u71 Z1997 71) 101),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z626,Z3382,Z626,Z626⟩,⟨Z935,Z3994,Z935,Z935⟩,Z1426⟩,⟨⟨Z185,(R u101 Z2317 101),Z185,Z185⟩,⟨(R u95 (R u71 Z739 71) 95),Z3756,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1054,(R Z4033 u63 63),Z1054,Z1054⟩,(R u95 Z1585 95)⟩,⟨⟨(R u7 Z342 7),Z2647,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z798,Z3919,Z798,Z798⟩,⟨Z1182,Z4071,Z1182,Z1182⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨⟨Z499,Z2806,Z499,Z499⟩,⟨Z892,(R Z3961 u14 14),Z892,Z892⟩,⟨(R u120 Z1223 120),Z4141,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u101 Z1890 101)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u48 Z2029 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z637,Z3417,Z637,Z637⟩,⟨Z969,(R Z4001 u29 29),Z969,Z969⟩,Z1434⟩,⟨⟨Z287,Z2382,Z287,Z287⟩,⟨Z758,Z3854,Z758,Z758⟩,⟨Z1076,(R Z4049 u63 63),Z1076,Z1076⟩,(R u95 Z1590 95)⟩,⟨⟨(R u71 Z370 71),(R u60 Z2662 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z840 65),(R Z3939 u14 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1194,Z4084,Z1194,Z1194⟩,(R Z1658 u94 94)⟩,⟨⟨Z529,(R u120 (R Z2907 u118 118) 120),Z529,Z529⟩,⟨Z902,(R Z3965 u14 14),Z902,Z902⟩,⟨(R u120 Z1228 120),(R Z4161 u63 63),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u101 Z1896 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1940 101),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u10 Z557 10),(R u120 Z3299 120),(R u10 Z557 10),(R u10 Z557 10)⟩,⟨Z914,Z3980,Z914,Z914⟩,Z1341⟩,⟨⟨Z161,(R Z2218 u105 105),Z161,Z161⟩,⟨(R (R Z699 u74 74) u94 94),Z3645,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R (R Z996 u28 28) u148 148),Z4017,(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩,(R u95 Z1487 95)⟩,⟨⟨(R u71 Z319 71),(R u54 (R u34 Z2560 34) 54),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u48 Z778 48),Z3900,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u7 Z1132 7),(R Z4059 u29 29),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u95 Z1597 95)⟩,⟨⟨(R u10 Z443 10),(R u120 Z2685 120),(R u10 Z443 10),(R u10 Z443 10)⟩,⟨Z868,Z3945,Z868,Z868⟩,⟨(R u120 Z1212 120),Z4106,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z1813⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 (R u7 Z1973 7) 37),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z596 u74 74),Z3322,(R Z596 u74 74),(R Z596 u74 74)⟩,⟨Z922,Z3986,Z922,Z922⟩,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155)⟩,⟨⟨Z182,(R (R (R Z2270 u106 106) u112 112) u124 124),Z182,Z182⟩,⟨(R u7 Z710 7),Z3666,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1021,Z4022,Z1021,Z1021⟩,(R u95 Z1582 95)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z2618 u49 49) u59 59) u179 179),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z790,(R Z3908 u29 29),Z790,Z790⟩,⟨(R u95 (R u71 Z1169 71) 95),Z4067,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨⟨(R (R u10 (R Z461 u2 2) 10) u14 14),(R (R (R Z2748 u113 113) u118 118) u125 125),(R (R u10 (R Z461 u2 2) 10) u14 14),(R (R u10 (R Z461 u2 2) 10) u14 14)⟩,⟨Z879,Z3955,Z879,Z879⟩,⟨Z1220,Z4122,Z1220,Z1220⟩,(R Z1867 u98 98)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 (R u71 Z1999 71) 101),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z628,Z3384,Z628,Z628⟩,⟨Z945,(R Z3998 u63 63),Z945,Z945⟩,Z1428⟩,⟨⟨Z186,(R (R (R Z2376 u106 106) u112 112) u126 126),Z186,Z186⟩,⟨(R u95 (R u71 Z745 71) 95),Z3810,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1058,(R Z4034 u29 29),Z1058,Z1058⟩,(R u95 Z1586 95)⟩,⟨⟨(R u7 Z344 7),Z2651,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z801,Z3924,Z801,Z801⟩,⟨Z1183,Z4073,Z1183,Z1183⟩,(R u95 Z1637 95)⟩,⟨⟨Z503,(R (R (R Z2830 u53 53) u56 56) u63 63),Z503,Z503⟩,⟨Z894,(R Z3962 u14 14),Z894,Z894⟩,⟨(R u120 Z1224 120),(R Z4146 u63 63),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u101 Z1891 101)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2034 u38 38) u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z644,Z3471,Z644,Z644⟩,⟨Z970,Z4002,Z970,Z970⟩,Z1437⟩,⟨⟨Z290,(R Z2432 u112 112),Z290,Z290⟩,⟨(R u48 Z765 48),Z3866,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R Z1123 u94 94),(R Z4050 u29 29),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u95 Z1591 95)⟩,⟨⟨Z386,(R u120 Z2674 120),Z386,Z386⟩,⟨(R u65 Z843 65),Z3940,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1196,Z4088,Z1196,Z1196⟩,(R u101 (R u65 Z1698 65) 101)⟩,⟨⟨Z531,(R u120 (R Z2908 u118 118) 120),Z531,Z531⟩,⟨Z903,(R Z3967 u14 14),Z903,Z903⟩,Z1288,(R u101 Z1898 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1958,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z593 u74 74),Z3318,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z917,Z3981,Z917,Z917⟩,(R (R (R (R (R Z1363 u25 25) u28 28) u31 31) u59 59) u155 155)⟩,⟨⟨(R (R Z163 u2 2) u3 3),(R (R Z2220 u105 105) u123 123),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z701 u74 74) u94 94),Z3661,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1017,(R Z4018 u29 29),Z1017,Z1017⟩,(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z2590 u98 98) u113 113) u118 118),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z779 u14 14),Z3902,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u7 Z1135 7),(R Z4060 u29 29),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u95 Z1598 95)⟩,⟨⟨(R u42 (R u10 Z444 10) 42),(R u120 Z2686 120),(R u42 (R u10 Z444 10) 42),(R u42 (R u10 Z444 10) 42)⟩,⟨Z869,Z3947,Z869,Z869⟩,⟨(R u120 Z1215 120),Z4109,(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z1814⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 (R u7 Z1974 7) 37),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z597,Z3324,Z597,Z597⟩,⟨Z926,Z3988,Z926,Z926⟩,(R u95 Z1384 95)⟩,⟨⟨Z183,(R (R (R Z2272 u106 106) u112 112) u124 124),Z183,Z183⟩,⟨(R u7 Z714 7),Z3689,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1022,Z4028,Z1022,Z1022⟩,(R u95 Z1583 95)⟩,⟨⟨Z334,(R (R Z2642 u113 113) u123 123),Z334,Z334⟩,⟨Z795,Z3910,Z795,Z795⟩,⟨(R u95 (R u71 Z1172 71) 95),Z4068,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨⟨Z493,(R u62 (R u54 Z2771 54) 62),Z493,Z493⟩,⟨Z882,(R Z3959 u63 63),Z882,Z882⟩,⟨(R u120 Z1221 120),Z4123,(R u120 Z1221 120),(R u120 Z1221 120)⟩,(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u45 45) u53 53)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 (R u71 Z2000 71) 101),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z631,Z3385,Z631,Z631⟩,⟨Z948,Z3999,Z948,Z948⟩,Z1431⟩,⟨⟨Z187,(R (R (R Z2378 u106 106) u112 112) u126 126),Z187,Z187⟩,⟨(R u95 (R u71 Z748 71) 95),Z3821,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R Z1072 u69 69),Z4035,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u95 Z1588 95)⟩,⟨⟨(R u71 Z362 71),(R u60 Z2656 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u1 Z814 1),Z3928,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1184,Z4074,Z1184,Z1184⟩,(R u95 Z1638 95)⟩,⟨⟨Z522,(R u120 Z2837 120),Z522,Z522⟩,⟨Z895,(R Z3963 u14 14),Z895,Z895⟩,⟨(R u120 Z1226 120),Z4153,(R u120 Z1226 120),(R u120 Z1226 120)⟩,(R u101 Z1892 101)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2056 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z647 u69 69),Z3545,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z992 u28 28) u148 148),Z4004,(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩,(R Z1442 u124 124)⟩,⟨⟨Z293,(R (R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64) u176 176),Z293,Z293⟩,⟨(R u48 Z768 48),Z3868,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4052 u29 29),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u95 Z1592 95)⟩,⟨⟨Z387,Z2677,Z387,Z387⟩,⟨Z864,Z3941,Z864,Z864⟩,⟨Z1199,Z4092,Z1199,Z1199⟩,(R u42 (R u34 Z1726 34) 42)⟩,⟨⟨Z535,(R u120 Z2910 120),Z535,Z535⟩,⟨Z904,(R Z3968 u14 14),Z904,Z904⟩,(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154),(R u101 Z1901 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u37 (R u7 Z1962 7) 37),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z594 u74 74),Z3319,(R Z594 u74 74),(R Z594 u74 74)⟩,⟨Z918,(R Z3983 u29 29),Z918,Z918⟩,(R (R (R (R (R Z1364 u25 25) u28 28) u31 31) u59 59) u155 155)⟩,⟨⟨Z178,(R (R Z2222 u105 105) u123 123),Z178,Z178⟩,⟨(R (R Z703 u74 74) u94 94),Z3663,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1018,Z4019,Z1018,Z1018⟩,(R u95 Z1580 95)⟩,⟨⟨(R u71 Z327 71),Z2594,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z785,Z3904,Z785,Z785⟩,⟨(R u7 Z1139 7),(R (R Z4064 u29 29) u63 63),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u95 Z1604 95)⟩,⟨⟨(R u42 (R u10 Z450 10) 42),Z2689,(R u42 (R u10 Z450 10) 42),(R u42 (R u10 Z450 10) 42)⟩,⟨Z873,Z3950,Z873,Z873⟩,⟨(R u120 Z1217 120),(R Z4113 u63 63),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z1817⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 (R u71 Z1988 71) 101),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z598 u74 74),Z3353,(R Z598 u74 74),(R Z598 u74 74)⟩,⟨Z932,Z3989,Z932,Z932⟩,(R (R Z1391 u89 89) u123 123)⟩,⟨⟨Z184,(R u101 Z2311 101),Z184,Z184⟩,⟨(R u7 Z723 7),Z3694,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1051,Z4029,Z1051,Z1051⟩,(R u95 Z1584 95)⟩,⟨⟨(R u7 Z340 7),(R (R Z2644 u113 113) u123 123),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z796,Z3916,Z796,Z796⟩,⟨(R u95 (R u71 Z1175 71) 95),Z4069,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160)⟩,⟨⟨Z496,(R (R u54 (R (R Z2776 u38 38) u53 53) 54) u56 56),Z496,Z496⟩,⟨Z891,(R Z3960 u14 14),Z891,Z891⟩,⟨Z1222,(R Z4131 u63 63),Z1222,Z1222⟩,(R u101 Z1889 101)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z2011,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z635,Z3388,Z635,Z635⟩,⟨Z952,Z4000,Z952,Z952⟩,Z1432⟩,⟨⟨Z285,(R (R (R Z2381 u106 106) u112 112) u126 126),Z285,Z285⟩,⟨(R u95 (R u71 Z751 71) 95),Z3824,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R Z1075 u69 69),Z4040,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u95 Z1589 95)⟩,⟨⟨(R u71 Z365 71),Z2657,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z833 u25 25) u49 49) u145 145),(R Z3938 u63 63),(R (R (R Z833 u25 25) u49 49) u145 145),(R (R (R Z833 u25 25) u49 49) u145 145)⟩,⟨Z1187,(R Z4078 u63 63),Z1187,Z1187⟩,(R u95 Z1642 95)⟩,⟨⟨Z525,(R u120 (R Z2906 u118 118) 120),Z525,Z525⟩,⟨Z901,(R (R Z3964 u14 14) u29 29),Z901,Z901⟩,⟨(R u120 Z1227 120),(R Z4157 u63 63),(R u120 Z1227 120),(R u120 Z1227 120)⟩,(R u101 Z1895 101)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2170,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z649 u69 69),Z3550,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z994 u28 28) u148 148),Z4012,(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩,(R Z1443 u124 124)⟩,⟨⟨(R Z296 u69 69),(R (R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64) u176 176),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u48 Z776 48),Z3896,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4053 u29 29),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u95 Z1594 95)⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R u120 Z2679 120),(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨Z865,Z3942,Z865,Z865⟩,⟨(R Z1206 u56 56),(R Z4102 u63 63),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z1773⟩,⟨⟨Z546,(R u122 (R u121 Z2981 121) 122),Z546,Z546⟩,⟨Z906,(R Z3974 u14 14),Z906,Z906⟩,(R u122 Z1329 122),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2479550 ok2479550)
