import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1245263) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 31338833174537) (lf 12544200349672429731860) (lf 8255266875)) (node (node (lf 1433735) (lf 116560715481146) (lf 1433735) (lf 1433735)) (lf 11215841098488869093392) (lf 139103053766869) (lf 3244301)) (node (lf 119307280507017) (lf 16980074653) (lf 55531981545509) (lf 3547567)) (node (lf 123708011454609) (lf 1477229061658411016) (lf 130307497500845) (lf 3482023))) (node (node (node (lf 2483200005) (lf 10469629980) (lf 2483200005) (lf 2483200005)) (lf 792726454291169416) (lf 12618104419557378146326) (lf 14020102025499227553884)) (node (node (lf 14027202705) (lf 16913006716) (lf 14027202705) (lf 14027202705)) (lf 3959840803) (lf 69825498701915) (lf 3326235)) (node (lf 981871590655615122) (lf 11732696719070564040734) (lf 13208400242012121219142) (lf 3440973)) (node (lf 3020202019) (lf 7315497029) (lf 1144045712696787118) (lf 3441021))) (node (node (node (lf 581639) (lf 123156577386536) (lf 581639) (lf 581639)) (lf 1417261) (lf 6241869851) (lf 140204578693311)) (node (node (lf 1946329107) (lf 14228774996) (lf 1946329107) (lf 1946329107)) (lf 31339772796951) (lf 70925010329681) (lf 3522857)) (node (lf 4228128799) (lf 565315) (lf 136355080093924) (lf 3277151)) (node (lf 125905692598437) (lf 909391) (lf 1007699) (lf 11275395112))) (node (node (node (lf 1155085) (lf 138550008840236) (lf 1155085) (lf 1155085)) (lf 11879702699) (lf 68725718605909) (lf 3285391)) (node (node (lf 1237015) (lf 125359358771296) (lf 1237015) (lf 1237015)) (lf 104465887019158) (lf 1013430876934635680) (lf 3506485)) (node (lf 8191210140627843104918) (lf 125908377247941) (lf 7315742765) (lf 3539301)) (node (lf 88858040197222780681601030) (lf 1728595) (lf 974951) (lf 15301927012)))) (node (node (node (node (lf 1597573) (lf 15302066276) (lf 1597573) (lf 1597573)) (lf 10920724719606218145828) (lf 121510599237843) (lf 16980599003)) (node (node (lf 1140957193) (lf 16644522042) (lf 1140957193) (lf 1140957193)) (lf 106114751766673) (lf 123709890928797) (lf 3260687)) (node (lf 972861642219094152) (lf 16979959965) (lf 13134568224772871192612) (lf 3375433)) (node (lf 2886000675) (lf 1679555) (lf 1957999) (lf 3391859))) (node (node (node (lf 10000343173) (lf 125354795368476) (lf 10000343173) (lf 10000343173)) (lf 1044931881915941000) (lf 729173) (lf 16980599005)) (node (node (lf 1812111379) (lf 14228676692) (lf 1812111379) (lf 1812111379)) (lf 12282388627) (lf 8523604059) (lf 3178785)) (node (lf 18143888236565) (lf 140200686117051) (lf 128108608643239) (lf 3473749)) (node (lf 55528357437477) (lf 14027432133) (lf 8657936433) (lf 3359103))) (node (node (node (lf 1630343) (lf 138549740404776) (lf 1630343) (lf 1630343)) (lf 11068532859376786243596) (lf 6107586587) (lf 140204511576254)) (node (node (lf 5704491029) (lf 15436734566) (lf 5704491029) (lf 5704491029)) (lf 30239992635415) (lf 106390194929471084095537184) (lf 3440941)) (node (lf 6375596059) (lf 1614019) (lf 1925227) (lf 3440993)) (node (lf 1026915284316102818) (lf 1958095) (lf 679987) (lf 12482723847))) (node (node (node (lf 42334217805837) (lf 13893025846) (lf 42334217805837) (lf 42334217805837)) (lf 11745452199) (lf 68725987057749) (lf 3416479)) (node (node (lf 3691241495) (lf 139653010145376) (lf 3691241495) (lf 3691241495)) (lf 3825655849) (lf 6778806307) (lf 3424567)) (node (lf 1297054836638056464) (lf 954875284410613892) (lf 7315693645) (lf 3457383)) (node (lf 127004935774371) (lf 745555) (lf 2040040) (lf 16912449543)))) (node (node (node (node (lf 1597587) (lf 17046896766) (lf 1597587) (lf 1597587)) (lf 10920724719606218129416) (lf 990910679573217476) (lf 17114816699)) (node (node (lf 5436088337) (lf 1597632) (lf 5436088337) (lf 5436088337)) (lf 864788446778294416) (lf 139103053717661) (lf 3358995)) (node (lf 32437673631771) (lf 34638576148527) (lf 128108474179749) (lf 3490121)) (node (lf 11476983971) (lf 1925327) (lf 7449927727) (lf 3539315))) (node (node (node (lf 13221601413) (lf 139648446742556) (lf 13221601413) (lf 13221601413)) (lf 58827831877675) (lf 123709622493337) (lf 69826438225983)) (node (node (lf 10403094675) (lf 15302418532) (lf 10403094675) (lf 10403094675)) (lf 3825623061) (lf 140202833862875) (lf 3457315)) (node (lf 10478164982626875818004) (lf 140200686117039) (lf 1071984270166999206) (lf 3408215)) (node (lf 3020201989) (lf 14832738501) (lf 13577380159482921353264) (lf 3473791))) (node (node (node (lf 2751602697) (lf 12886310956) (lf 2751602697) (lf 2751602697)) (lf 4228259887) (lf 16846151899) (lf 70927023841377)) (node (node (lf 117108257235091) (lf 16913129596) (lf 117108257235091) (lf 117108257235091)) (lf 93696104703966975552176150) (lf 123710025179345) (lf 3359023)) (node (lf 86441664369572614550798358) (lf 1613893) (lf 16040960235) (lf 3539297)) (node (lf 25841275035683) (lf 6510223437) (lf 2056371) (lf 1597575))) (node (node (node (lf 918820095555379332) (lf 126456051843126) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040583343) (lf 68725987057693) (lf 3490053)) (node (node (lf 100615985504407) (lf 139653278580836) (lf 100615985504407) (lf 100615985504407)) (lf 11585104751532957843482) (lf 15504023779) (lf 3359035)) (node (lf 123708011454623) (lf 113263053914246) (lf 7315497005) (lf 3244399)) (node (lf 127005875298467) (lf 14698569875) (lf 2056315) (lf 10470227996)))) (node (node (node (node (lf 872488965) (lf 102265050841116) (lf 872488965) (lf 872488965)) (lf 128104984289447) (lf 990910679573102740) (lf 70926889492573)) (node (node (lf 14026940557) (lf 15033958496) (lf 14026940557) (lf 14026940557)) (lf 417827) (lf 9298167940976811344028) (lf 3178773)) (node (lf 10404368998033204142098) (lf 69823216705567) (lf 1062975421309026468) (lf 3244363)) (node (lf 1351717) (lf 1053962173398220994) (lf 140203773485287) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 12886278184) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129205167022243) (lf 123159866671256) (lf 115457138711704186097745982)) (node (node (lf 12013756563) (lf 16913031292) (lf 12013756563) (lf 12013756563)) (lf 1387139474911428628) (lf 1144036915530023070) (lf 3326247)) (node (lf 14832345229) (lf 140200551833759) (lf 136904835916005) (lf 3539287)) (node (lf 95119098552483) (lf 1695823) (lf 974947) (lf 1245319))) (node (node (node (lf 92919001325701) (lf 123156845821996) (lf 92919001325701) (lf 92919001325701)) (lf 7449468971) (lf 1810525) (lf 3187075)) (node (node (lf 117108257235077) (lf 126458065109076) (lf 117108257235077) (lf 117108257235077)) (lf 105015642841239) (lf 8302034753247350751392) (lf 3375413)) (node (lf 10671579287) (lf 6778691653) (lf 9224444023324234498218) (lf 3391845)) (node (lf 56628003282983) (lf 6510223377) (lf 137454121795762) (lf 14228185172))) (node (node (node (lf 1187975) (lf 12886425658) (lf 1187975) (lf 1187975)) (lf 26941055115281) (lf 68725718491165) (lf 3178761)) (node (node (lf 88520954929301) (lf 16913465468) (lf 88520954929301) (lf 88520954929301)) (lf 12953542813) (lf 15504007331) (lf 3522875)) (node (lf 123708011454621) (lf 5436383241) (lf 139104127639781) (lf 3375473)) (node (lf 8486322024707295297670) (lf 46734814781461) (lf 8389615675) (lf 12483493946))))) (node (node (node (node (node (lf 1106053) (lf 1695896) (lf 1106053) (lf 1106053)) (lf 31339370061861) (lf 12544182333624451366932) (lf 8255135803)) (node (node (lf 1433759) (lf 123157785346106) (lf 1433759) (lf 1433759)) (lf 106114751783085) (lf 139103053766813) (lf 3162383)) (node (lf 720660063086346376) (lf 12953428125) (lf 1603340847750594628) (lf 3195205)) (node (lf 1335331) (lf 876621) (lf 139104127393965) (lf 3506545))) (node (node (node (lf 4630683653) (lf 13892812828) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957412) (lf 12618104422856315682838) (lf 1711436586065690716)) (node (node (lf 7674638256168252833928) (lf 17047224446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959840787) (lf 8523620447) (lf 3490077)) (node (lf 981886983818403986) (lf 106115691405495) (lf 13208400242012121219110) (lf 3375445)) (node (lf 55528357404707) (lf 5167947789) (lf 8657952877) (lf 3473789))) (node (node (node (lf 1122439) (lf 125355600674856) (lf 1122439) (lf 1122439)) (lf 26941055131685) (lf 6376087635) (lf 140203773386943)) (node (node (lf 46731190509587) (lf 15033172047) (lf 46731190509587) (lf 46731190509587)) (lf 34638441930791) (lf 70925010313305) (lf 3309867)) (node (lf 6375612447) (lf 581699) (lf 128108541542568) (lf 3318163)) (node (lf 125905424130181) (lf 1712335) (lf 1007667) (lf 11543085063))) (node (node (node (lf 24740152582149) (lf 139649520484396) (lf 24740152582149) (lf 24740152582149)) (lf 11879702695) (lf 51133398294557) (lf 3293443)) (node (node (lf 30238650327059) (lf 126458870415456) (lf 30238650327059) (lf 30238650327059)) (lf 100617260679318) (lf 1859683) (lf 3522869)) (node (lf 1318945) (lf 125907840311429) (lf 68726792478821) (lf 3359079)) (node (lf 88859811084653856798556166) (lf 696403) (lf 7986798647) (lf 15436144742)))) (node (node (node (node (lf 1204359) (lf 15436284006) (lf 1204359) (lf 1204359)) (lf 10920688686960707141640) (lf 119311307530389) (lf 16980598971)) (node (node (lf 2214731789) (lf 138550948364346) (lf 2214731789) (lf 2214731789)) (lf 106114751733905) (lf 139103322218701) (lf 3293455)) (node (lf 972865490711134344) (lf 105565599924380) (lf 1603340847750348836) (lf 3408201)) (node (lf 87650737709102135901454371) (lf 1794253) (lf 7449960551) (lf 3424627))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 1400875) (lf 794713) (lf 139105000063196)) (node (node (lf 1812127763) (lf 15033172035) (lf 1812127763) (lf 1812127763)) (lf 12550824099) (lf 6376087583) (lf 3277089)) (node (lf 15944730714125) (lf 106115691372719) (lf 131407277777063) (lf 3490133)) (node (lf 2751766533) (lf 14832771277) (lf 1657395038999380048) (lf 3383707))) (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 104576584825608357357961242) (lf 140203706269886)) (node (node (lf 5704425477) (lf 2031695) (lf 5704425477) (lf 5704425477)) (lf 93694038668630720082395158) (lf 106390194929471084095471648) (lf 3457325)) (node (lf 4228112407) (lf 1630403) (lf 7315742763) (lf 3473761)) (node (lf 1026915284114751620) (lf 1712209) (lf 13651140118577370775602) (lf 12483354682))) (node (node (node (lf 9887797112474236461060) (lf 116560447045686) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040452267) (lf 53332555767837) (lf 3449251)) (node (node (lf 10256632915856606773254) (lf 126459138850916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 11584834533905444192282) (lf 7181492323) (lf 3473719)) (node (lf 1297089471455674384) (lf 1026932878448541828) (lf 7315693613) (lf 3506535)) (node (lf 100617059377319) (lf 679955) (lf 2040024) (lf 16912539772)))) (node (node (node (node (lf 1597603) (lf 92369446043676) (lf 1597603) (lf 1597603)) (lf 97318121824421) (lf 990910679573217428) (lf 16846119099)) (node (node (lf 5436219409) (lf 1572943) (lf 5436219409) (lf 5436219409)) (lf 1466419) (lf 139103053652125) (lf 3391763)) (node (lf 32437539397651) (lf 34638576148511) (lf 1062977070778040516) (lf 3539273)) (node (lf 12013854883) (lf 1794243) (lf 8523735087) (lf 3252619))) (node (node (node (lf 11074183301) (lf 94569274638376) (lf 11074183301) (lf 11074183301)) (lf 10994736874783114616866) (lf 136903762026649) (lf 115457138711704186634747998)) (node (node (lf 10403111059) (lf 2031683) (lf 10403111059) (lf 10403111059)) (lf 3825508373) (lf 140202833862815) (lf 3178789)) (node (lf 10478164980977407000588) (lf 140200686117023) (lf 1044962122311188646) (lf 3424599)) (node (lf 6778363941) (lf 15906480325) (lf 1657395038999150640) (lf 3506559))) (node (node (node (lf 9740061023700435124228) (lf 11543273516) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449485359) (lf 14967070875) (lf 8658083937)) (node (node (lf 117108525670547) (lf 17047347326) (lf 117108525670547) (lf 117108525670547)) (lf 93696104730989123407757334) (lf 123710025179297) (lf 3457327)) (node (lf 10805829787) (lf 5704884293) (lf 16040943843) (lf 3228003)) (node (lf 30239321546787) (lf 794705) (lf 1859795) (lf 1695751))) (node (node (node (lf 918828892453707908) (lf 16644489270) (lf 918828892453707908) (lf 918828892453707908)) (lf 1450033) (lf 68725718556749) (lf 3514795)) (node (node (lf 100615985488019) (lf 16644882534) (lf 100615985488019) (lf 100615985488019)) (lf 11585104749883086422042) (lf 15772459235) (lf 3391803)) (node (lf 88521223381137) (lf 1035941177349128326) (lf 68726792429645) (lf 3285391)) (node (lf 127005875364007) (lf 981901281160872082) (lf 8523849851) (lf 11275534376)))) (node (node (node (node (lf 4630585349) (lf 12886179868) (lf 4630585349) (lf 4630585349)) (lf 128104984289445) (lf 7986733127) (lf 14020102025499227553884)) (node (node (lf 11879456905) (lf 15302393956) (lf 11879456905) (lf 11879456905)) (lf 417811) (lf 9298167940976408625308) (lf 3211543)) (node (lf 120407060603027) (lf 69823216672815) (lf 1062977070777794724) (lf 3260747)) (node (lf 24741763391523) (lf 1679437) (lf 131407411994799) (lf 3375485))) (node (node (node (lf 73735) (lf 13087604776) (lf 73735) (lf 73735)) (lf 837765199746654370) (lf 136354006204568) (lf 115457138711701987074490430)) (node (node (lf 14161240211) (lf 17046683715) (lf 14161240211) (lf 14161240211)) (lf 169328146415636) (lf 1843297) (lf 3375401)) (node (lf 8117288054694580748428) (lf 9371806279240076607646) (lf 128108608659625) (lf 3359067)) (node (lf 125905424130211) (lf 663631) (lf 974931) (lf 10469212167))) (node (node (node (lf 92919001391241) (lf 125355869110316) (lf 92919001391241) (lf 92919001391241)) (lf 7449468967) (lf 53332555817045) (lf 3195139)) (node (node (lf 117108525670533) (lf 16644735060) (lf 117108525670533) (lf 117108525670533)) (lf 100617327796375) (lf 1013431976714764448) (lf 3391797)) (node (lf 12819095703) (lf 5704818693) (lf 1941613) (lf 3424613)) (node (lf 56628540153895) (lf 123709085556881) (lf 8523800679) (lf 15033171975))) (node (node (node (lf 1302673) (lf 12482797626) (lf 1302673) (lf 1302673)) (lf 3288703017) (lf 123709890978005) (lf 3211529)) (node (node (lf 119307280507029) (lf 17047683198) (lf 119307280507029) (lf 119307280507029)) (lf 16980123835) (lf 15772442787) (lf 3277119)) (node (lf 106113677861009) (lf 1477229061658427460) (lf 130307900350637) (lf 3408241)) (node (lf 1384489) (lf 51133264076821) (lf 8523833451) (lf 1573016))))) (node (node (node (node (node (lf 1204357) (lf 14228324436) (lf 1204357) (lf 1204357)) (lf 31338833158153) (lf 12544200348022960848916) (lf 17114833147)) (node (node (lf 927837191354318982) (lf 125356808634426) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783081) (lf 123709890928845) (lf 3211535)) (node (lf 7969714099905612644488) (lf 16980123821) (lf 1603340847750594596) (lf 3227973)) (node (lf 2617548835) (lf 12175328519692063703106) (lf 1067481769849749676) (lf 3539313))) (node (node (node (lf 4630814725) (lf 116558702215196) (lf 4630814725) (lf 4630814725)) (lf 1044928033423917192) (lf 1777753) (lf 1711438235534458972)) (node (node (lf 1204243) (lf 1695811) (lf 1204243) (lf 1204243)) (lf 12550856883) (lf 6510338079) (lf 3522845)) (node (lf 981886983952621714) (lf 106115691405487) (lf 13208400238163494748198) (lf 3391829)) (node (lf 6778298403) (lf 6241755149) (lf 8657952849) (lf 3506557))) (node (node (node (lf 1237127) (lf 126455112319016) (lf 1237127) (lf 1237127)) (lf 11068262641749675245580) (lf 8255168603) (lf 140204511707358)) (node (node (lf 5704425491) (lf 15034081376) (lf 5704425491) (lf 5704425491)) (lf 34638441930775) (lf 106390194929471084095537232) (lf 3375405)) (node (lf 2080595991) (lf 680003) (lf 136355080093864) (lf 3375457)) (node (lf 125905692565637) (lf 1695943) (lf 811091) (lf 12214255623))) (node (node (node (lf 24740957921293) (lf 102266795671606) (lf 24740957921293) (lf 24740957921293)) (lf 12819243183) (lf 68725718605853) (lf 3326211)) (node (node (lf 2080563219) (lf 16644833376) (lf 2080563219) (lf 2080563219)) (lf 104465886920854) (lf 6913040483) (lf 3359031)) (node (lf 53328528793629) (lf 125908377182341) (lf 59930565189677) (lf 3408231)) (node (lf 88859811120685952352403462) (lf 6107603027) (lf 974903) (lf 2031623)))) (node (node (node (node (lf 1335431) (lf 2031768) (lf 1335431) (lf 1335431)) (lf 10920724715757726105608) (lf 121510330785989) (lf 17114816747)) (node (node (lf 5435957261) (lf 139650460008506) (lf 5435957261) (lf 5435957261)) (lf 864788446912544936) (lf 123709890863261) (lf 3326223)) (node (lf 972865490711117960) (lf 138550948757660) (lf 130307766132963) (lf 3424585)) (node (lf 11208532131) (lf 1925325) (lf 8523735147) (lf 3473779))) (node (node (node (lf 13221568645) (lf 16644276252) (lf 13221568645) (lf 13221568645)) (lf 32438747504683) (lf 6510288981) (lf 2089087)) (node (node (lf 82814444134824463330082835) (lf 15033983072) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550824083) (lf 8523603999) (lf 3359011)) (node (lf 51129237069845) (lf 106115691372703) (lf 128108608413863) (lf 3539285)) (node (lf 6778331173) (lf 15906513101) (lf 1657395038999380016) (lf 3408255))) (node (node (node (lf 1140924421) (lf 100067101294636) (lf 1140924421) (lf 1140924421)) (lf 8707655931444491223180) (lf 14967087323) (lf 1148555359906676926)) (node (node (lf 10182981046450943836164) (lf 2031823) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 93696104730989123407855654) (lf 106390194929471083827036192) (lf 3506477)) (node (lf 6375596055) (lf 1728707) (lf 7449960491) (lf 3490145)) (node (lf 1026915284316102788) (lf 6510223437) (lf 2056419) (lf 1572871))) (node (node (node (lf 112710479126669) (lf 123157516910646) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 68725987057741) (lf 3457285)) (node (node (lf 87421443301523) (lf 16644866148) (lf 87421443301523) (lf 87421443301523)) (lf 11585104751532957909034) (lf 6913024035) (lf 3506487)) (node (lf 106113677910169) (lf 1630279) (lf 8389501005) (lf 3539303)) (node (lf 127005338443943) (lf 14698586323) (lf 16712007896) (lf 17046683655)))) (node (node (node (node (lf 873787397950718084) (lf 94568469331996) (lf 873787397950718084) (lf 873787397950718084)) (lf 92919941079177) (lf 972894631594852500) (lf 2072701)) (node (node (lf 82209907429036952849055752) (lf 1695936) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 450611) (lf 9298167940976811344076) (lf 3424531)) (node (lf 50031738724379) (lf 69823216705591) (lf 1062977070778040484) (lf 3162443)) (node (lf 15235080355) (lf 1925315) (lf 69826438291503) (lf 3449251))) (node (node (node (lf 13221666949) (lf 100066832859176) (lf 13221666949) (lf 13221666949)) (lf 102815948431523) (lf 136904298930329) (lf 115457138711704186634747966)) (node (node (lf 12013723795) (lf 2031811) (lf 12013723795) (lf 12013723795)) (lf 169328549183524) (lf 140202699612319) (lf 3211559)) (node (lf 10478164982626875768844) (lf 140200551866551) (lf 1071984270166769830) (lf 3473751)) (node (lf 6778298373) (lf 13758931085) (lf 1657395038864932912) (lf 3539327))) (node (node (node (lf 84122371432581) (lf 13892943916) (lf 84122371432581) (lf 84122371432581)) (lf 3154468903) (lf 14698569883) (lf 8658067553)) (node (node (lf 86321931657349) (lf 123159530176596) (lf 86321931657349) (lf 86321931657349)) (lf 93696104730988573316399126) (lf 123709890961617) (lf 3522863)) (node (lf 12819112095) (lf 6778626117) (lf 16846282987) (lf 3342691)) (node (lf 56627600613411) (lf 6510223377) (lf 1859763) (lf 1695879))) (node (node (node (lf 139271) (lf 138550679928886) (lf 139271) (lf 139271)) (lf 3288719405) (lf 51132995575837) (lf 3547567)) (node (node (lf 711652314142883974) (lf 138553901154406) (lf 711652314142883974) (lf 711652314142883974)) (lf 9224227823600260169882) (lf 15369789603) (lf 3440955)) (node (lf 106113677893785) (lf 5436399685) (lf 68726792429613) (lf 3309935)) (node (lf 6715398561535624495238) (lf 1744981) (lf 8389615723) (lf 11543969836)))) (node (node (node (node (lf 1409392645) (lf 10469531676) (lf 1409392645) (lf 1409392645)) (lf 128104447385737) (lf 12618104422856315781190) (lf 1711438235534573676)) (node (node (lf 14026940553) (lf 15436611686) (lf 14026940553) (lf 14026940553)) (lf 3959873587) (lf 1826911) (lf 3195163)) (node (lf 102815008776339) (lf 69823216672799) (lf 1892455) (lf 3293515)) (node (lf 2751766563) (lf 7315529805) (lf 140203773452463) (lf 3391869))) (node (node (node (lf 188423) (lf 13892911144) (lf 188423) (lf 188423)) (lf 1053937981860438178) (lf 1794139) (lf 115457101795695841518534718)) (node (node (lf 7748434236364146507923) (lf 17047249022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 169328549068820) (lf 53332690051153) (lf 3408169)) (node (lf 1302559) (lf 12953575601) (lf 136904835915945) (lf 3490139)) (node (lf 125905692565667) (lf 647239) (lf 974899) (lf 10470088732))) (node (node (node (lf 684626317392527492) (lf 126455380754476) (lf 684626317392527492) (lf 684626317392527492)) (lf 7449600047) (lf 68725987057755) (lf 3227907)) (node (node (lf 702645114753925252) (lf 138552693194836) (lf 702645114753925252) (lf 702645114753925252)) (lf 105015642742935) (lf 1013431976714698912) (lf 3424565)) (node (lf 14966579351) (lf 6778560517) (lf 7315742821) (lf 3457381)) (node (lf 56628540137507) (lf 123159329751244) (lf 1040503) (lf 15033491552))) (node (node (node (lf 1433745) (lf 12482895930) (lf 1433745) (lf 1433745)) (lf 3288702993) (lf 139103322218715) (lf 3227913)) (node (node (lf 88520954929289) (lf 139654889193596) (lf 88520954929289) (lf 88520954929289)) (lf 12550774941) (lf 1876069) (lf 3309887)) (node (lf 123705863905425) (lf 1477229060987322376) (lf 139104127590605) (lf 3441009)) (node (lf 26940786663461) (lf 51132995510293) (lf 8523833435) (lf 1245251))))) (node (node (node (node (node (lf 1335429) (lf 15033630816) (lf 1335429) (lf 1335429)) (lf 31339370061833) (lf 12544200349672429617172) (lf 16980599019)) (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (lf 106114751766697) (lf 139103322218709) (lf 3244303)) (node (lf 972865490711134356) (lf 16980123805) (lf 1603336999258325028) (lf 3342661)) (node (lf 2885984291) (lf 1695949) (lf 1135037413930401964) (lf 3359091))) (node (node (node (lf 78582687194285503361908741) (lf 123155772080156) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1044931881915957384) (lf 6510288981) (lf 16980599021)) (node (node (lf 1543675923) (lf 14227767363) (lf 1543675923) (lf 1543675923)) (lf 12282388643) (lf 69825498701855) (lf 3440927)) (node (lf 1286173) (lf 106115691405471) (lf 13208400242012120989734) (lf 3424597)) (node (lf 3020234789) (lf 100344827939109294114897932) (lf 8657952817) (lf 3539325))) (node (node (node (lf 1368199) (lf 16644374568) (lf 1368199) (lf 1368199)) (lf 11068532859376786292772) (lf 6376087579) (lf 140204511707326)) (node (node (lf 1946329093) (lf 15302516836) (lf 1946329093) (lf 1946329093)) (lf 31339772698647) (lf 106389051217826615441096736) (lf 3391789)) (node (lf 4228112411) (lf 811075) (lf 136355080077480) (lf 3408225)) (node (lf 774711505958748292) (lf 1827023) (lf 811059) (lf 12214919222))) (node (node (node (lf 24740957888517) (lf 12886392886) (lf 24740957888517) (lf 24740957888517)) (lf 16040468655) (lf 53332555767885) (lf 3350935)) (node (node (lf 3691175955) (lf 138553498501216) (lf 3691175955) (lf 3691175955)) (lf 855784546461073558) (lf 7181475939) (lf 3408183)) (node (lf 53328528777233) (lf 1026937276964839618) (lf 8389501029) (lf 3424615)) (node (lf 100616656707747) (lf 5704933395) (lf 16712007896) (lf 2031751)))) (node (node (node (node (lf 1335443) (lf 16912679036) (lf 1335443) (lf 1335443)) (lf 10920724719606218145800) (lf 121510330785941) (lf 17114816731)) (node (node (lf 5435957257) (lf 1572931) (lf 5435957257) (lf 5435957257)) (lf 797232803100295312) (lf 139103053717709) (lf 3490065)) (node (lf 1269787) (lf 1564735) (lf 130307766132933) (lf 3457353)) (node (lf 12013838499) (lf 1794255) (lf 8523735143) (lf 3506547))) (node (node (node (lf 11074117765) (lf 138548935098396) (lf 11074117765) (lf 11074117765)) (lf 32438613270563) (lf 136904298930389) (lf 70927023595583)) (node (node (lf 10134659219) (lf 15301640259) (lf 10134659219) (lf 10134659219)) (lf 837769598262853778) (lf 105785658228184424664121374) (lf 3391779)) (node (lf 51129237020685) (lf 140200686117047) (lf 1071984270166999238) (lf 3359063)) (node (lf 55528088969221) (lf 14027432077) (lf 1657385143260282928) (lf 3441023))) (node (node (node (lf 2751537157) (lf 102266124582956) (lf 2751537157) (lf 2751537157)) (lf 3288719399) (lf 16846135515) (lf 8658083965)) (node (node (lf 86321931657363) (lf 16912449615) (lf 86321931657363) (lf 86321931657363)) (lf 93696104730989123407855638) (lf 106390194929469984315408416) (lf 3522861)) (node (lf 6375858207) (lf 1859779) (lf 109412288176133265261609002) (lf 3514795)) (node (lf 1368103) (lf 663629) (lf 2056403) (lf 1572999))) (node (node (node (lf 112710479093893) (lf 125356540198966) (lf 112710479093893) (lf 112710479093893)) (lf 16040452263) (lf 53332555702301) (lf 3482023)) (node (node (lf 100615582834835) (lf 138553766936676) (lf 100615582834835) (lf 100615582834835)) (lf 11585104751532957909018) (lf 106993846205060452603936802) (lf 3522871)) (node (lf 123705863954585) (lf 843847) (lf 8389500973) (lf 3441003)) (node (lf 127005875314855) (lf 14295916691) (lf 16712007896) (lf 17046757502)))) (node (node (node (node (lf 1089541) (lf 100066027552796) (lf 1089541) (lf 1089541)) (lf 97318121824393) (lf 990909030104334484) (lf 70926889607261)) (node (node (lf 11879456909) (lf 14228652116) (lf 11879456909) (lf 11879456909)) (lf 483379) (lf 8265136760400524181660) (lf 3490067)) (node (lf 32437673615379) (lf 69823216705583) (lf 1044961022799544484) (lf 3195211)) (node (lf 8338730055520019054755) (lf 1925339) (lf 110621361574202983892762670) (lf 3187075))) (node (node (node (lf 13221798021) (lf 102265856147496) (lf 13221798021) (lf 13221798021)) (lf 129204227498147) (lf 136354476007636) (lf 115457138711704186634616894)) (node (node (lf 14161207443) (lf 16912449603) (lf 14161207443) (lf 14161207443)) (lf 169328549183508) (lf 1008928926708908190) (lf 3227943)) (node (lf 10537312397) (lf 140200551833775) (lf 1071983720075411622) (lf 3490135)) (node (lf 88255274378863047984037892) (lf 15906480269) (lf 1007735) (lf 1245191))) (node (node (node (lf 92918464454789) (lf 116559775957036) (lf 92918464454789) (lf 92918464454789)) (lf 4228243499) (lf 9224371956933029675162) (lf 3162371)) (node (node (lf 117108525703317) (lf 125358553464916) (lf 117108525703317) (lf 117108525703317)) (lf 105015642841255) (lf 1013431976714764496) (lf 3178801)) (node (lf 14966595743) (lf 5167947781) (lf 16040943787) (lf 3375461)) (node (lf 30239724216359) (lf 663569) (lf 1728691) (lf 14227767303))) (node (node (node (lf 9961593105864873607174) (lf 139650191573046) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719401) (lf 68725718556701) (lf 3383707)) (node (node (lf 819742003734659206) (lf 139653412798566) (lf 819742003734659206) (lf 819742003734659206)) (lf 12953542829) (lf 15772475619) (lf 3506491)) (node (lf 123705863938201) (lf 5973270537) (lf 59930162339885) (lf 3342703)) (node (lf 8486285992611741450374) (lf 51132995624981) (lf 8389615707) (lf 12215058486)))) (node (node (node (node (lf 4630618117) (lf 13087506460) (lf 4630618117) (lf 4630618117)) (lf 128104984289417) (lf 12618104422856315781142) (lf 1711438235534573660)) (node (node (lf 11879587985) (lf 2031808) (lf 11879587985) (lf 11879587985)) (lf 3691405331) (lf 6510338139) (lf 3244315)) (node (lf 837756402579759250) (lf 11732696719070832476190) (lf 61029808365607) (lf 3342667)) (node (lf 55528088969251) (lf 6241755205) (lf 1076488969238724782) (lf 3416479))) (node (node (node (lf 319495) (lf 116559507521576) (lf 319495) (lf 319495)) (lf 1053944579064430763) (lf 6376104027) (lf 140204578824415)) (node (node (lf 1220629) (lf 14227767375) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 70925010329693) (lf 3457321)) (node (lf 2214846487) (lf 106115624206496) (lf 136904835899561) (lf 3211615)) (node (lf 95119098552453) (lf 778319) (lf 1007715) (lf 11274616839))) (node (node (node (lf 756683911430455428) (lf 16644407340) (lf 756683911430455428) (lf 756683911430455428)) (lf 91277957943850287122169894) (lf 53332555816989) (lf 3252619)) (node (node (lf 954848892909928580) (lf 139652204838996) (lf 954848892909928580) (lf 954848892909928580)) (lf 104465887019174) (lf 1013431976446263456) (lf 3473717)) (node (lf 14966841503) (lf 97926681115943859833552900) (lf 8389501035) (lf 3506533)) (node (lf 56628540203047) (lf 114912791199888) (lf 8523800631) (lf 15301640199))) (node (node (node (lf 1302663) (lf 13893058618) (lf 1302663) (lf 1302663)) (lf 3288670225) (lf 123709890977949) (lf 3178765)) (node (lf 119307817394327) (lf 16980074669) (lf 59930162520101) (lf 3350935)) (node (lf 123708011454617) (lf 1477229061658427400) (lf 139104127590573) (lf 3457393)) (node (lf 22542605918217) (lf 12544200349672429731908) (lf 8523833403) (lf 1597592))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c3824a4181c2108233ec7930cf928fe1b7895b86f610740e687088e67256c3994a3d8ec61e6a51dc7630d7528e615b8a379262100251ac5f913af11c430f471f8e3e0e1233bc4e513ae19dc2824a33852a0b42518c3d506fd28be50f89af0c3d28b62eb84149457170c2e3862314531d742824a2787c610a41ac840312de140a512c35b1442149429081dd1447162c4834a2189d613b44834a1f88d2100250ec5c10801286e14a82b49433073c171467386b219ca35fc2b90b921002352c6a50d7d285e3118a15935e1002509c61d1423250c2da4a0f86de149236bc28905060212140c2810dae01da4bcc5030ebb25e43ae4a0d885e17aa505c5670c391a16342807692a7181440886050b06254c46f49f386de139429049e9921e0aea4d2c30f067d254e48e88fa8cdf19bc35f426184c208fa48bc1ef05bd1e1e11789068e57174400780af122e0b8c13682e08e4b0ed428c47198e320e1233bc7590d7919ce27285028b07181440889a5084a181447d860b111a0a5c1f1858311ee17a429c853d11e2212c1ac81ad11461c9439586730dc219dc15d4725880619de0648669860e20c22c1c60511f617a430288fb0b0626941b783e3086a23a4212860b111a0a5c2f8867711e214fc42583d311460c1c41880c908d61004392872b0cd219cc38586e106fe081415d46778bc20dbc1f1835909ca254c3c387890cee19a438487230e620dec1ff84bd0839269630285eb11f5160e30288bd11a626944f4855b0afa160c4f988f110c61b7c0d9866f0eba27e61ac850a93d318144fc88a2816702cc4f44a09819211ac5004a0789ca15ac2824a058a0e17142014a01885a28024fcc60511f6182c44689f911e20c1c41880c9052e0adc370874f0e5617ac2128a0386b22562500c359080d27e630289f9106227fe18388a293f31814305888d052e27e415a88fb019227fc4fdc9fb11d127fe37086730e5611ac21689fd87c610024fdc9f5102127e630288fb0b9a066428a853f1096069c4fbc863060a228a4fac4350bd527ce3058605111a0a5c45e88d3134a15f42c188f11252218a4f8c53b0a2903f607e822093df15f428a49ed83ce0b7a38dc3610a3119861c286610e3527ae0eb8311059927a60ac81248cd71b7436f866b0cde1e843ae89e78c4627962df850493c70a5c49549cb89e214ec4e549e187a60dfa4efc5e303b60b324d0c5f90c9e0c542ef89a10c392776281850b09ca06cc0d6885d0a7a20ca4edc53b0445276628285bf0c39275e0ed820893ab076c10649d189022742397c5e10b1e128c2d9841d0ef207363d5872e8393072400381cc8df705ec145833e8d331a243b986fa819b000406686570f2e1a624e9c361082127461f68416939f070c1b28516939b03c4042493392661bc24e5c1bb0a291c5606c84148cb3196438a83849393163c2518638938f139428249c5859e0b3407381df03ba24524e1c7990cb527061ec85b4937f17cc30e49bd852e0aec492861c93771e543d0463b87c6107a047c37d011e0dea31cc63b0b6e18e24dcc5ff05d926de2de85c30c6d26d628389b3921e0ad24d8c1ad11d905de0ba8177113126be3d087278f2a1c9a4d6c5df062a0b3a4d5c58f0b551c5e38b83848d4719cc35143278c16184447e4325864a0c9a4d4c4a30c6d269e19a82e0934b181c30483989347111c22084ca934318dc4cfc7a90f35267619883330109266e113818d0451266632a8469099d265e19182e0932b07ac04249938866035c084499192620aea4c7c4f10a2526362ad84590c55262e19c82e093130ecc1d8862a930f07bc1124985886a17ba4c1c6050c55260630882f492ff17cc2ba861c92fb2464292497b8bf2187a4b4c24912d218724bcc7810f4525de0f382a705c525d60bf8435021525ce197864692e3243c2834327864e02124b7c75d0f021ca24b6c1eb04cb0cac172415584ca0554042496b850a07ac11346a58cde1b7a33ac6750d4925a63d186cb8f021b2a4b3c6c70ef52596142808492c716d428589618ef61d663cf875892bf08a4113818d039525761f6841292b719ac3a4495987c6100a4abc4770c451a763cc869c8d8f1e7c36349558dba1e543644945928a1c92454c8a90029254e1f185ca92a31f6446080848eb71e543ad45e78a72179a4a7c53f0bdd253631987a90e89252e18a8636929301dc1c286850f321c5a0adc2df05c6056c07a49478a7217a23a6c74f0e991e763ce89458f3e1d1a4a1c91f0ef525063d487788ecf1e543b346ef8cea1bba3d4c7ab0f5124fe3b387950f5d24f6278853b0a611ba63d787950dd124ee3d789398f2a1cca371c6750dc524de1978648926b172c30f878712671eac3cd493192461b82497c0d107de104a496c4770c3d1a363c385ca8ccf01dc333868c9257069c15a492983660ad20fcc19103f1249e0d682b4924b24143d049238ce61caa490c297056d247e3cf879c923b10cc2f5491b87e2176248cc7570ec71eac3b146e58f561b9248bc01503ee02bc1714915800201dc32d87990d09244e21285ea8cbf000432ec65f0cb92446282890f8dbe24363c0875c92170a5415b430b865e0cd418549098f3e1c92483c001070a19743c98718920b19ac36e49038bf2187236dc79f0db51b5e34187970dad2406442888106b20ffa1cac395002923fe1e8846f099d) (ReplayFast.packedGroup 6 0xf4423384c4873f10041cf840295930f9408a8463087e112a563c3450682100a21fc3e5087e1002562c3e508b612842254ac38282050c31b4ac187820efc3194abf868a0d1c3464abd833e13a4531868c950b16d42d683d115092aee2ff83171573164c31a47b18f621b542904ab7860e204a55ac49d0b1e176c3194ab38aba139c2824ab187ca116c2004aaf928216b2556c11305e51966124824700d608c432c867e916322544584aab8a6e23223f0c0090fc129b60d38a6c86db0db42c4852e95531d643854aa783521412552c5510b3d2a8e4b085ac954311ac20040b7816e176254fc27b10a12a762ff89a8953713c429c8514953317fc5124a978a5e14cc13785a0952b0314549c0cb120d2a46319893b927610724b1c27b0ad60f4c4b14a8f84ce167a546c3590a0d2a162c68702935317744d44a258bb6163c31a4a05860620ba4dec70d0ef926062728524917b0d6450247d980121f6245cc4a1094e25220c5c22f09da062a13cc27900ca092245ac3e7080122c6009801100121cea456c6c10e2522a62ef81d70b260b343748634912315ac4fc483b8a9a207e00086c304651ffe11889068fc3004c00887368fb3004c008873c8fab08b448a47d184f616d23e0c53909e20ece28b851507660da23dec07b051d025603283d501291ee62ef82cc8f571664297479f8b9e104a3ccc8e1034a22ac46187db12291dce0e7877305a11e5e2cc84f70ab11e5614a877f056e1b6c373479389e617623c8c2a5066a26023c7c2ad05560e4a14cc2990536197a3c6c057014504762b38842817b0ab41f780ed023a02f23c5c5cf08291e2607b81028f03175c20b477f852a0b3a3b7c29505991da62f18a248e57002c39547558bf226f200ac7dd00291d3e3f5874e8e871ee43a1473d8fce1cf239dc7cf0e751d4e3ec88a88e6f1ef439b47218fc21c8238bc7ef0e2d1bfe3e086fe87331f541cc434b80920d2a0fcc04703f10dc61e2837086e70f141b943998fa20e62009c013073100260048398802300441cc4015915a00523a7c8b900291d0e3ff80148e7b22d400a473b9122005239bc81f00291c8645880148e2f22f400a46ff907600521c9c39300290d2e1a58014869b0d3400a4389871200521a4c34900290d3e1a780148ccb1bfc33246b98dfe1ae2350c6ff0d410e163a1838480ef1d0c03b40018e860002277c79309dd1ade3c986b68e071e6438b465b8f32196a380c7990e0519c63cb867084bf1c0412f46c18e021b02367c7010d9d1abe3ca86ae8d171e54345470d8f2a1c32356c79f0d591a3e3cf868e8d071e7c34146f38f3e1bca34bc74f0d2d1a1e3a78686812b1d3c04a46638e9e198a38ec74f0e6d1c463a787108d271e0434946918f021a42013c781004d1c3e3c0877e8dab1e043b446d38f021c3a225c7ab08951a563d5869483171eac0c540ad8f5602b22e5c78d0b951b463c785ca8d631e442e546af8f16172a356c7890b95153e3b7854e89df1d4c27746a78eaa13ba225c73b08951a5e39e844a874f1c841d343858e3a0e1212fc6d504bd1a56368825e8d271b4c12f418b8d5a062a348c6b103151a3e357818a82a31a9c0a840ad8d2202b2345c69501591a1e34b80ac8d071a4c05640958d1e025203bc68b00ed19c634180768cdb1a1c03b40278cda009a331c671004d000633180008ccb19940004a2586a628924e2c5e113890dd621583748e5f194c3974a3f8bc228fa395c0110e5528861a38a2094930ce454249c98ca627224d6c29d1359079601f81e483c300fc0f040eb807a03aa0f1c03f03c513be1a384ee8b2f0f042cb44af877e12ba1afc34106bd014e01d805286d30d241b4405f8086017a02ec04300b90f7e1e183de87bb0f0c1ee40f5808a03d207bc04501ed07e613481f883ef011c0fb459f8792167a0fac04703e90fce1a683f286cf0d241b3436b86920daa2d0c3c90b4112e61e384b8896f0f1c25b437186960dc21b9c34b06e509ae1358a488a4713942914a8b943a187a4e1c32f067d1a2634480768d3700044e1869a949b11dc5264a8985360a640d5865e8cb7196c00046f98f421872378c7010df105563d586f0813f027c0aa46b38f42188a32bc5c70a0906de00081b70cae1e5c359468d8f561a32543c237032d1a7e065865d8232000432e869e950b12cc4c58a838ba21922227c44f089a1922540c00b008a000c02180df0205285650a861e937721fc4dd4a7f8fe606b44044a7d8326176253dc3290c9529e625684a9129129de53183fe86eb13141ba841c8d5301dc0b486830f2e1aa253ac1c10a3529360648a4c94e70f1c1e184de94e3076c2c7852694df17cc30f477381c2041a34cc0e10096041218fc31f0d3201da344c7730d1129b60d6885a94d70a544ef4a699106128c4464a678be618da15cc2b914cb1a941044a638b8a0fe4283499585c20b7c07889948dbb17cc36e4a6182ea05fc24c4a5f865a0cac0424a5d87920f1c434883d1192192c18789de94b706cc0d3884294b30a5449549658516259252bc3370672021252ac05b0145294e30f85c107fd29461f18420892b0e5c24a4a4f87a616d224dc4f10a5d126624d838b0931293636e82b693771f2c04246dd8dba26ec30f4a4b8b920ac42014a498aae08f211ac235032d291e14b82ba948b0fa424f841c94871e5c32b80008e0b)) (q (ReplayFast.packedGroup 6 0x220c072c1cd0ec61b4c48680e494d317a429f85eb0582222c21a843311062c944404a238bee187a480c90907fd1f2e3fc81fb14d21f2c1b88a23110e2e142f588850582222c21284350866220c44083e312012e1629c84f10bce14cc57d8433000e06341d94b8386b60d4c510493f8b1e24fa5bfc7630a4d288e2f58425086a220c219888107c60b044458a6910ca17941b7846916fe287c05f83ff06a62e0c39a874b084203842f48a2307a627844cc804b02c6040a5c1c88306de29a443281db0bca0b0444587c910f621f436986d50a4a149c275836f0caa0f4c4f0859100a22e04399c73309892e06252849f12912dfe1f1888306de29a443285e50f9221ec43e87230e5207343b186d30842291407383d30ed20dea5bec6d50e512c0624e8b0096f70f4c2388a1096f309ec5084b2588d22c925bac65705692d762b38b4094d329a4440891d0ff1262e4b9864b0ba205744c54b2d8c96183c25b4a698bd62cb45ba88850bd610941fa82c11116220c21c84690caa251c2f4888706de29a45ae8878942328443124b5d8bc21094160888b10fe1f2c5ae832f01c203c407f8a51067e1cc436b891f109e2dde2b7862496eb0b0444585eb084a0f8c4808b2d110524061ac856709fa0fd4234865512021ca4393890d0f42140c2df861a81cb0d6427285e106de19cc2838a45011e148429285730ac606d40d2825b01c92dce32789be96e30fa425485dd0b1e0dbc5484b6f8b2216ca5b6c55f0bea18725b5c5930b1a2522544c2bd15120ada517c3e308d228ba3cec79d0c3d0896014803304492da629f81c104452d9e0e7852695ab2b541c04b658ace284a4dec05107ae2d8c4de85b2927f289449f8526947b159c4f98a3d137d03ae05380ea96c70dbc1bf4a6987c6220c234888d14d217cc2ee861f0f361e843d281cd0e4e2d863a6837507fd2d7e30d879d09891cce399841c93e717742c789f296bb1784160888b10fe1f2c1b78b5d02c605b40bf817b02ea220c04288190caa10ac1e9826508e2073c26787450e8e1d8c48f85250b7e187a5aec36f0bc20b0444585eb084a10d4219888311020f4c2348a2306fe012c08180bf16621274534832f15072a0c1704a238582222c440846907c60dbc2f087c910f621f4384870b039a1d8c4848a51148a240450f83ff0a7e029c1a98023144620da5adcb2108450da627a85170a2a15f41b44b5987a61332160c2c110f12d5e51285bf0a412d561b78526928b25142644b5395362cfe59f85128cff19c433f806a96a325141ff4a19852628625a5c5fb16952d3e1f1841c969b0dec29087630e112d2e2fe894896930664025827304412d1e20e8b458b8a14825a1c4f70bb12d060d689c6952b116c2338a94967f00dc1b44b3986de148259bc53d0bd12cbe24e8644924f0f4c2d9472f852a249a185c14d12910b063fc8b2f110617ac212843311020f8c59c8837166e22144a388870bc20dbc1e98307060a206442781a7019211ac13d840116621cbc391872d093a29a42c181cd0dc619241858a51057a0aec1608864967b0cc42cf4b37967220dc2f5843311022cdc394890d035a27e42b58305109d2cde2f58433110213f45978883164a11ac59b4b3b8a8617a259cc5eb086622041f185e9084a2cbc441853f0a7a221444384e506b20f4c2f0836f06f628fc384849d14d21d8c3028b008f5f14843b587670e3a1ebc20e85c115e926ae32989aa966f0c1c40c4b3588d62cc61f1840116621072599c36f08392cc64848730965f17ac596c4350ff12cae36f866f04f60842594c503164f25bc1ff4b2587c60fd42148900964700cc28b4b218e3a1daa58fc53f0bd12c065808644963b13c42994b1b8bae104a310c621128616c258cc2f505f20482136c26d04de191a58bc359140225bc2854b1584d2064411e4b139546140a4cbc2a5132d288e5108a228a8714742a14a238a4a14840ea8a229623076c4ef8527161f1b543754b0d806a0daa585c0b501ed273652f82df05c207cc4e64ae98aca2ba2584c3e907d6241a255c42108460fac32f84aa960f0a9c154834889571c64255866c81cb252438c84a50cbe039431d4701835209ec2b586768cf71c0433d4b058ba610524a0c633128216aa581c9bf128616b2580c5890a412bf657e857515ef24343d1861c95eb17742518632957b18744a185aa9563159c0d68a638c3a249415a436d8bba07343d4841d06da18ca38fc42d080e2ac41a98948835f10b4234861f0f421d6c393879b06b2280457b8af507fe15cc2b185c90b760f9c531871f157a06bc3324aff924a25ea57ec575154d2bee299852f15f309bc0fa4af786b21a8628185c507fd152e17780ab05da0bbc2a581190d421c7a57ac3e508c22bb430f4af38ade09ec509494d929a1312578c8590606209a56ac6d30e511ac639686b107fe138c56a4aef86260c443364ac5822a2b12576c7a10e4e0ffa575c3e708052ba62738aa6925b17e449649eb853a27aa573c5c50a492b9638c84e90cbd2ae63818ad115722522571c19d0cb52b8618a863495bf163431a4add865e0b820a2c14505dd2b6e239856d0c352b661dd83c10b55067e274819e95af066c0e9820895ab0d4428c4ad381c22862568c31d06361a120cfc19f0a092b3e0b384ce950b16d454283d90d092b3622d84c895970d341a785d887a3) (q (ReplayFast.packedGroup 6 0x18dc12e863297e715d45f946bf92121afa612c5f9148e2494311436786ce00e2611c47707c610a450a4c218356067432f4c1f8a6a14bc2e684f912e62e3c0fa4235855613e40dc823497eb11ac06483e3084e28e25dacb050a252e464a98ad5890218aa560c05b02052ae62ef8ab8937b09fc4de49638352258a397c42d15a9113e307844e86eb0ba4397429188d219442f9861f0f36109c0e683e30bba128c3d0872707fe1e943a68374851b0a3403e829095732b0455c471f976a1c7a542c65315091da61a0876894d317945344b8187d22e42084c5e102112dae1a08bf4889f0e5c22743c187822daa588c3bf17012c3e01f8b0e9607178c5884a79877e29e2564c64f1605180e3018ac89523177454848b9877e22e25a2c5e116892f1e3278bc681e7002c0794a2f884e28ba1b4c00706d12dc62fe8b7096130d14584409582ce0252589c64f16252e7e29d8b9e96df09dc5b74ac58c062b120c5c2a103151cae002872a976f177c5db47978c1a1e5a3d5c4f70f551f6646687d8817b034405e4373808e0dca456c9d5115a0dfa072c35908520f8c23483ff0e4603943944c1d89ca0f8c1b7842906b214945becb7d08050426214836f07c613941ac85070eae1d7c0e68711124610841be840301c2012c05f8108946f28dc15d4c1b8d1a1d5a480c9010e15306632a862495cf0f4c1bd4a6985a229a437584210daa2b9a571c2b7056a031c571491580a2013c48a4c1780f6016c07b810a982b0d740da85069827013c4ea4b1987520f7a0acc2f502b22c62608c36f168b07343b18b450841303e154873c981b07bc58e40db81b61cf2605c359080530261918c07854a0b7a58ec53b163930162b389be956f2adc4244c0391ba25ae182885680bb25ac0f5828500ba00ac1114c01963e23aa5ffc30710552d4e3d7889c952f0c1442e49ab8ad6281c4b089aa82b72f5c0ad437189e214bc54b838d0aa22d4a024c04906e1017603e805d12d5281e0d98a0680af0a2c02b822897fb210c174886e8f5f163c32987ae933f267c54c4bfb89f207a42984bf986a2145a1eac3d50999283e2728a0e97ef0b1c2924bf586aa0d744834bf386b21a825f8c611066a191a347c6551131068e14e84e50bc6077411781a30a4a1a3c3b246d188421c74368454f8b1608c42a74ad586b20f4c56a8a0097930e345e44bef97d619ca5f6c3f30bb12fae38e875e9553178c55482d497d316245974be78ad606cc4f489c697cb011402382e497c70aa407a4be18b3e0e5c25b46a18c461e84393875b0d412f7e0d982ba97370d64393875b17360acc4fc47cb8f96203c0afc7fb163e202459b880b09ca17ac2128bdf060e057c3f8842f100a2e84513415f900e0f4c30284e5060e0c1417d87f10fea0b040d98297138e1d5c3b087630dc60aec05f8ba10bc20dbc43d852106a216244e886470c8a057c25b4bdf8ad62d2618287f48b4b0d6427285a50ce51f2e58f8809166e202c27285eb084a159c3e58655100e10bc40283590ce617841b785a58eae21ec3b185a50a411f2e58f88090ace2cdc40584e50bd610943e5880707a617841b78b490c3a17c42e085f905822f7c3248647093a162420e8b210a412f7e19487fa9693159c272879b0f421e8c3b1870d0eb61c3c292837f177e16d40e78b488f97159c27284250ffa1edc400842f100a0d6433983e30bc20dbc3ab875f0eb621ec0e6876312461e841e783d70842107429083ff16da05342c887ca97bb12742654a539212247c5294bdb882a104c1d8836a97b3002c001800d0e752f5e022804705c52f562f085bf0b821494590842097a7159c57b8bbe97a3088c0158226979f06fc11449ed854e27b25e6cae708412f2e0e18228943f11a41598625135e287a54ec31515392f261cb8496978f159c5814b138ace2c4c5df4bc5974e291a5ddc2a717752f0e5d382ba97830c5454c4bbf8ace271a5dec5df15a21a14253863681e70aa407945238bb6148a079ca5f01e52eee154873a81e703cc0424bb987920f1c32245238b1e1e6c3b18522976f0a7418a82d481e703cc1704bb5868a0d042024bb381aa01bc09d4bb18962183c3244baf854e07c41714bad80be042a014c1070052042a1b9c52d06e52eae32b82ba97530ba44334ba78dc2241449187a115152e96153834a974723a432788e69743032440249d78be6275a5cfc4f1038606ec1a58532904723c450488de8fc3208c3f04b5196a213123d7c36f0bba10ac25187af0b7e17145484725919a15e42be87d8876f0edc39242af80260aba058c3f10162115a5cec01100120372157c01100120e641578aca9737100c2e2850297330f4c2624ae589ce2b925cbc28b050a297c0428b9581e20b924bfca2912fd288e2328a229727117c25084c49723127c1ba4b8f8b3a0cc43234b8d81e2042a35bc6b70cd92e2e06082b69713069432f4b3d8182196a227c44d089e2cf43224b8780360d7a444c2c111112e161b7887a964b058c19f4b138eba26fa39fc73f095d2c3e0eb81d312292abe1ad840295532c3c2924a698bc61ce439a86ef0daa0b442e3852492f32abc31a487d8f5a1d6428148378ace2c4a3e5c46112910b063fc87cb058220da43dc50315520dea3e4c6250b8a25e2160c91d11020b0444587c910f621f42f485eb14d22cdc29f8425086a1c8c3948887110a) (ReplayFast.packedGroup 6 0x201421c8359144e0ffc5d080cb018a11cc23087f102f20be4181833f05821fd4139824704621e1a622c5b7141a201c32a861c986b0cbc2f48605186a31f2411cc85123a208c2f58435128e325c21585dd1889208e642891d128e17ac59b8435192e17742dc88f111be212c1ac81ad0a0e1d7c49188230cd1325e2ee88e8992b1c2c1bd4c93838606ec39e4c918b0215ec3ec4c8f80221d0a646c5e50fed1dd6004801100261c82000c59700021dd2640c5e5106931f63028646936b26d444f4c6582e6040c06a80cf0e792ac62ce8c7e81b7181463280db061e16dc2de86d90dbe055438782ed04561e5c23e84b113061374558855b07962f5e2c485ae8f2f1c943cb87d881b72ec406d864694f729ec306860f18d529ee27887e706ca0d8460785d907da0fbc3ec8acb03e231f24dac9b5166e29ea464cbd7119223124dac9b513ea1fea4dac9b514f51e4e3c98c6a986f178440548a5885a22924dacc810bd214e441c8899113610ac1e989b51142195443f85670eb61e8461b49b5835a223c44987fb0b7616f448e889706b2321c4da87610ebe1b8c367871112460aec1c08a0907fe032c10380511036116422d84671306156c184830110a2196416049b58b7216f44da4c8b80aa0432644cbd711920b7c17081f301e20212112c5bb06b210b41ff409f80b207bc17282e318f2089404f8102990f16e45464c858bba2042641c5b90b7a237447781ad06b226d2640c5dd11452e762ee8b9c98ff012429b40db8b321f62069c0d301b531f62cc84f70a6d31ee2bc851898f317540f7853317a22e961548ba498c718346314c778bc223ca63ac26f05bd31ce2f2887298cb122c6324c7188ee28e2637c0110012004c00a4c6d8012071a635c36506c20e640088013069131a622c897a98cf123c632c57d1305318e2cc897290ff16e443f4c6189ea176228dc3610b02146a4d3c2a5134d317e62582b498bb184415285d8981f0a9c6074c5b8bba23ea62ac2db0a65311647e88f111be23a462288a498a717944354c4d84da07da61dc30714e530d6324852b17730b9416f815d17c52b3e22c8ace973b178447b4b9789e2070428b4b5181c22c360e7830f05c921a605c845690ab21541838868959f156c4c14ab18c0a1912553c5e111b127362f089cc94f7178444e4a738bc220aa52fc5e510dd29762f0884494af178447149db8bc223aa4e6c5e510e126be2f0885c933b179443649658bc223d2072c0e512c926560728c3a922303945cb48d381ca2e72157c0e5055d03ce07280f291a303944e6400981ca0022008c0e500211b5e07286d68027039400948cd81ca297a04fc0e5013d23260728a56918f03944ce48c581ca2652192c0e50649021607280849183244415a48a58b7616dc44ac469070d21fe0d685670a0921a62f2881690ab179443a483d973e276a401cc0911111f4e016836a8dbb120424787d88d6f1044209898916191ac648685028c331b7415a45a98c0e18243ec449b8b7215ac553449190be0c1447c444985f6227a220c2f911110b362488481091e1f82072c8cd112a0b3459b88c901ca110440140e581ca2344469860518990f661b78ae687930f6456740e581ca23321dcc3e3070d03961e488c9059a225445287d30772112446987cb123a2c7c53988c1118e0394462444987922324401889508831ebc53988c487932cdc166c2cd10790f1e2b68624859b0b3446643c58ada11e431243c38ade18721c8cc3505790e3e35b81e4870f0d642b383ff135e186a166c2cd112a0e3c1c88387100629cc462865309462474460842707c60f4c3d788c90936231c617835910aa2d4423583c2832306440fa43c386061f821bbc2fb11110b3644a83c70792234c3258c5517720c3c43483c505d20a541bb86e70bca0b321bbc8d31772181446884410caa231444a8a7b10fe3154434829505d20f142f883c70792192c18781fb114a1f4c1c7839107860e1c36d86f3123e0dd448582b505de231c01080a90332067424d8c211192297437586ef0cde0ddc3118459025a314a1bbc5e3015222943e983b90ab615b42af85a90b46186438c820f1606045422483770d620332220c89511a629ec43f8bb90c0a234462a8869052a0ba42f883c70792192c18781fb114a1f4c1dc8ab1118e126c52e86e70db61bcc48f890b056a0bbc30e861f16da0084054819d0ada1104483449b8a72126a539c43514e53166070842298af03bc1714aab834e0af21e2c5cd078a0f240e781db15551ee614e87b898ab0f1c1e48c5494e705fc539467785d219da4bec4e506de25f43394a6b85d229aa62ac32f0c95126e1e283c9093529661748a5898a71f840bc84dc94f70f1c1e48a7a98a31bcc3734c4f837606e42c24c4d87920f1c32288d295470f4c2d542d39546271a165c2d30b7a0b2a625c6df120a24343d089d8989307c416f4c4785d221ca622c6150caa2e8a621caa316811a6e2e385b9059903ae06580c50d3603aa11ac1e9046931062c78bc6987f23b42b388f88e3706f42c0871a987b17cc4d44c3b8af630ea5a9c89916a6228a61dc581002530e62b3850a986f16dc30e4a3180a228c23dcc3150f7112561c68494986b031c14c4c3387a62bca618c653185d2a8e2c78aa2985f0d644b1478186ca1e02616c469080d30ae14b8bde985315d40d48968984f)))) (q (q (ReplayFast.packedGroup 6 0x7bc29d8b9f130d29de06c873c94e713ac53c48c18b8616fc4604a3b9476149a52fc4f30ab125960e68c5912c916de44f85b70bd52976507842b06de2d6a52bc7af105529260a5841e88ab11541f947158e2a0a6c5c54a2989422b32502c1ad11dd28060c2852493b70f8c1ac8b7d13e527364f986d50b9526d60648b3483c3196c35a81e092cb1ea40e68763083a17042e28637161a14922dbc5b716a522f62728359164e141a43fc0c917ea170c5174855905a10cc412479788d603244fe43d582ce0f5238acc2107211ace01e804114a10e461c882b48b7b0d643ac8909035a141c2de88bd09ce13a454a45bd86b21d644848a77140116de2db8b37113d16de44f85b7086610944518899112e206c25183e3019211ac20087270e9216ee3298b988b6f10cc02488a31072226444b829111420c2442883710ca630bc44d454b87c61eb43d989090e3a2d821b8c53906e105160a2854a891f181c5a144418bba237a047c37d011e014a1c7c48f0391092e5028860839300240098c8e81b700fc1c7409f83de027c58e8ba505c5026e0f782e4812f0d9438a4039812e31dc04b880d0fce26d42ee88fb007205ec0bf816d0202231c2ce8b2d171d00e604b85dd11f6036c47c880d0fce22cc46589b50b6e16f42f28873065e318c19f827305b6211c01c8c3f11da26c443f87610eb61b8c36787a10efa0aec311861d08b219544728bb10fb20e6c0248547183e16242d783cb07ae137427084b30f2e1b5c06580c908c2217c4168659088100e604b89b50fce20342ee88fb0bca21cc197833f18c6036c47c85bb0b6e13c40e484250072092c5d887d9013603bc07884530dae217c2b78855142e032441682f9091a1aca42ac45908ee20b417c86b381662eca04dc7e7065e0cfc17082e5149217440f986d7013625ca125c09711ca00e42ee88fb01b623e432a8854807313c40e48425012e26d43f3880d0bca21cc2ee88fb065e0cfc16d884701b623e446d824b086201244728a7b0caa00e216dc1ef122107264da80970bba23ec2f28873065e0cfc06d88f9101a1f9c2db85bd039203bc07884530dae039416d885f108e04340d3856f017e036406a82bb11b620b448284770d65036e04b80db18e5258615d86218dc2248c50440db812e26d43f3880d12ca18145c7810101b623b42de832f12e60c1419f8589060e217c139856b105a06cc310879701920aec36f890d11211e5e2dc88db086223941e9850512c216ba310c097136a1f9c40689650c0a2e3c08080db11da0c1442f81b3060e20b4197833f0b7a072431080f111b6039406488470576243c24d40db812e036c63942618ae201a412440db812e26d44b28605171e20343f385bb0b7a0cbc6318973060a0cfc17d830710be09cc1308889105a2734212809b01de03ec078845301ca211c0d3879711b6032415d86e101b6248c55088e48f2f319c1b289d10f2d026e27882e105ca303c0f7852b051e026c0818035164527364da8965012e20343f3860505f62224197833f04e60c1442f89730b1213c45c785bd039203bc0788453010a039402a8847021a069c05f803500660aec28c86df01b6156c38788e5133b0f4c2d74965812e316a452c1ef1222089a42ac4f107ea025c4728437136a025c2f28873065e20343f385b7039203bc22982db021a02fc51742db81e201540248c89010a0b6c2ce8536904701645ed478794521872310c32f039203bc22980d9021a016401680550092151c5828c551911106e2c482730c4108960bd816d01fe02140f982e48073025c1e9822510be203401c89b4849703ec06c8c0f05c100e62f2887305ee22241e9832f09e20c0c4168471146a1e843d2870d0e9a131420d89e10096040c0778453038a00e4125851888a7303c624873c86cf0d940e28518844b16dc5794207809602fc08141c98fce0b841728c0f03e600a4080c17b02da021204bc9b5039227d44da81c9012e24742f5842514ae2a9c1038965044a04044ed4225812e072448e8aa708d216ec2db8b1f14ba0f4c32a8a1515e603244d7830314e5081e2f580970392295c5ce891d154e27342dc8605040e0a9c1b3845313b60d641128729121a141c0d98305135d114e19786050c9231f458f845301fe31341724453865e0cfc18282670b3e0a3c1cb807b096d0d9e2358c3a840f0cbc170897305be1924078826f17c1072604b8c3682031954452409790461e1c48e89470b7604042f4853d0bd6109421a81c9012e297c6298c8106b221fc3af892307fe11a44ce4097886a0cbc1038b8f12e619242958c0905ca011407d80ff01e20cfc04284b70dae025c226845302760c32103c5d10c1e322416f807b0a5612dc32541c98f0e17ac21a84250bd214f4080891d128e16ec2de88dd116e233c47788e710920f4c1ac81ad190e320c3b0875f0dc61b3c388892305760e041ff8a0901960144103845b08ce20bc17c8303058221842b5865882031e1c411891d128e16ec30a85e90bd62cdc21284350202297c6408c5306b206b4643875f1246100c0648854820318145c7832f12e6192429582e505be011407780fb020203fc07882a7060a0cfc04284b70392025c1c5836707251e1e4a388090f6e1ff440088230b7616e4646832f186a203c2f584250bd214f43f98a7f0ace21fc3b0875f0eb61b3c49187a1188a) (q (ReplayFast.packedGroup 6 0x23cc234865516fa1f8c1f1829111ee0cbc58f86fb11d623141c382a50bf2221a50fc89d0caa32ac41580c9143e217451785f905ee221a50fc4690caa2df414a8cab105603245e18c8b0ade0f8c50f4cab913a23cc64582e9108a11a432a8b7d05f2221c65487a10e4e0f8c1ff8b1f06b223aa645c29508d2195444e8b7d11e632ac645882a995b0be44434c8b860621742b786250f4e1b8c494892b191623aa5d3cba7121532ae0648ba706d532a6234897a8c730f4c5c985bb094611bc26683d502ca0f0431c85b2952f15ac54b4ca786be008c01282ba994b040407f896c99470f0431c85ac988b17dc6224b798ade2de2650c3071139327e17d889c993b24744794c9b85ee227264cc297056925860648960926324c45234b0d961a23ca64bc91d11b12f2e02c8bca992b0a5c1794c918ade1f424a5c5ff1295322e58f884497f30ffc2718bf896fb10945be4c5f809a009a62ccb1f11e52eb6645889096fb17ac47949b7863226da586c91d101524ce17789330c39276648f875903522762520c5670a05279e3ac891f13cd27c615b8c58938f13c44f840578386015a4aac1a704f60aec4aa8248927711c432a8b768f631ec431e85c512751f562ff82ef1372044408987d4923300a45d6483b94821eb448f89d688ab0fac1f48b0916d611523dcca0f1232271a3d8c7b10c79061e12c802113720bbc31a854d030e02a440f40a784b2008418a89ad0f7226e431a80a7030a20ea1ccc18d18fd00461cc8013001200441a4834d08210e8e2bb82490746142a0ffc1ff16192b8662f88c10b8e1e1a549c59103b2149a107c05104fe083a4fcc5ff15c1277e0d3820893ab0dbc534493987c6159c01c835913f210a43ab87610ebe1a8434686e3124611cc23084e709d20aec5758a9282a3129408884231272054248acb7d10f10b461b781db052a00e415a86d90dbe1b943b1866f13be0b4429289d5063a0c6c07384ed122925c64b882ba94a7294c64a4a8b9212247c5454c8f8946108a532c1a7052a0ba40ed8a65056918de18c82ef029218da1c7c481071d2f6e2c58bda966b0a5c4944a758a7e29d2593cb271121160659a87fa84b30c5c17682590c6915ee2c0857b0021323615d875b0cad16de4fa86050b6d0e2e1c583970b09322e4b78bb2833709ec0cd46398c6618e41288b4a93b315d44ec4ab183da2ac2644c75d0a15321e0c6818f05bd0d160a6876e86870d0c1a28420968f1ce43b68b4696af15ec5ab4c838bf22222640c56711ad31f64bd8925124104b6096862298f70d0c1a08ae6971315d40d989c693cb06d45c4461b93ca186a228c451097131de42c88e118e706cc4fc4865852a0a5c4324c67893a2e5a257c6610e8212ba631c14d095d316e19a82de97db0a5c51c4acb8366069c4708791963e210205dc0bb0f2126264c4857d131d07561cc81d4832b06540078bec8aaf0f9420041d580222b2a0cdc1a90411062e0cd81d50315154e2ab85530f2202ec62e4c59973e241a62ac8b30fca232c3ec839b1291314e648885e962b155c58a43c788e60f1a5cfc5f7173d0a86150822f13712cfe59f8514989b06c415e4c498016000c3a149b78bfe044425389b705dd307e2e786070c12307a622c46107ca28524bfc1b312fd30f630985d897b713ac290404187de2f6a01dc04100760dfa4bfc57512fd29de0688a76987730dc497873c986f0d9406c8418806f00dc1a44c3587da31ac20c80d9069a1c6c0094c1f98d61042587c04f161d307606c8c8a982310d42db4be1808200fc29244558ae6140a05dc0bb08a92b2e004801315952d4e09f8ac30b860b3a4e2c1ef0b9a31fa169c27b05a502262ef8088803300ec00c49b5807226d24bec5e112f9153e2b0854e8f2f109c3cb42cb859627122a5c42b0a9524fe2ed893e93b710a44ed48a9863622a2590c5e116411ba62ed8b5281130c54374401981120062572c34715c926d621389b494bb178452e409f8a76027a300c5e11821153e300854e8f2b00e43ca49d78ca2275a33bc1ad0ced2e962f08c1c965b13c45964b978bc22e92507c5e1141d2b0629d8b969483194461e477f82f62b0238dc4f50e351dbe01c877e876b00e43b74031876a00c20c8c26903210ade062829b056d21f651284e510f9280e214890b1262280a4c0c36f039a29044c04bb38852280a3f0c6070c121f8234dc0550145078e34d8524831306240f14bb186820d1c2814a3b808200ec01f8a3b041d286602d810c93031d8c272898114321a3257bc3590ace2bdc61c4ba587c610a45994b9f88c2187a5ccc56f1717163c5644b2188520dbc5288b210a4d0b4e0d4856b05a5006600c867e8a130d1c1a08509115d2df6180881a96c30f9c3464b5b8a7a07bc1114b5789e6145235fc6db0d7d2b3614d8acc85330a6415a4b0f80a22c3a5a9c58f0ec61ea45ab4b4389e631ea59ac91d113d2cb629d8516964703845db4b0d830a078a566c0c515992bae0628aea8b77128c21585ba95f31e6c30f401d803a0332480c35912020dea45ac0c511691ba62ff87b90dd218da48dc2ad123516f621685bc8f8301243e04acd87ce28e2553c1db0f710dae064890a859700f401f82ca806300c41b547c18a721f02550c5330a5e063457c46b18e5216fc35847c189e22bec2998007031a1f0254ac35910b529ee5188b10930f) (ReplayFast.packedGroup 6 0x1cee1b785e117de294239bc1cd0ec62f32390c28b14a9000e0018ca4806f000c01b46ff800630d216dc00305b504060018100844b000c11246d78006217204fc003013d039600180e48caf000c48845e380062c1a2e4c0030fc5152e001878e8a03000c36b434980060d221a7c003069d0e4e0018392872b000c1ca434d80060d321c4c0030711129e00188cc870f000c463432580062312042c00306490206001808480ff0ba4485407983d214d2023c4a715861322006c4770192003415d86e1120a248c3d08043943a188a006c5c30b92285a005c4690caa0d642b387c9070d000e006800b00061d0c00680030016140400a80430fce1d4c1e986ff0a7e1c8427280470bc6020403f80790a96109421989510f5e0dbc1ac865707c61cec38b46ff80861f9c29e875280870034005800300861f9c48e874280872f6439b800d0016000c3a186ff008e0ba40214737852a011a021c079010201fc4a8800d0006002c2808015008605d45fa8736808b17e41e9865515e5010e00680030016140400a8079010201fc4a8842d00f2020403f8951001a002c0018043008a0f8c08180bf0a02005451c8a8108d20c1c3a7494784f6299228ec51d151d0ee655883b887330e641dc493d938e0ee249bc989077124d65fd83b8925327141dc4917922e0ee247bcc0d077123d65ad83b891e72cb41dc48eb8a3a295a471c9870771236655083b88f831f041dc437186e20ee2468cbaf0771123e24783b885b70b6c1dc48a5927a0ee244ec51d135d225663c83b8910f14745ce409b81360ee2229c4530771089611283b890e32b041dc485d914a0ee204fc09f0771211663f83b8907b20f41dc4235846a0ee241dcb1d077120ae5c783b89017263c1dc47ef966e0ee21b6c36d07711fae57d83b88fc723441dc47dd95360ee23d5c7ab07711cae28e872a8f9f272c1dc45e78bce0ee20f9c1f3077107b60f683b88a5b14b41dc41e983d20ee20f8c1f1077114ae29583b88b3b16741dc45998b320ee22cdc59b077113e627c83b883df07bc1dc45398a720ee229dc53b077114f629e83b883f314740fc41f78a3a07da2cfc51d0b3d14de29b83b88a6b14d41dc45318a620ee2299c533077114be29783b88a5314a41dc44f789ee0ee2278c4f10771150628e85408a8b14742a247c7928e0ee21c3c359085a195423483870d631ac41ff47538bd21f9a32bc3e3084e17c42c187eb0caa22522abc3290c2219222a5c5eb0fcd1266494890f140d0ebe230855685cf0ebc1ef40478f8e0034001800b17b21f3c3f38047001a24746244047801a31243e38045008e195c5ec82e7001a002c001875305ca0c3c2ff80390932010c3f38975002a128c4d4854b08d60c1c39b473b92b62fa45a64657801a000c005873b001a000c00587c70cae1f3e38b832f17c9195e006800b0006140432980148a03003402180450f9e14043f344998fd61f3c3e3804700860034001804500160b9419787ef0fce12643a982910fba14064ba8c4889331f3c3e38045008e0b9419787ef061e010c00680030016283400a883b0e6e264c62442e78f8e020403f8079008e00340018045001626ec15282e706461cea24acbdb14f10ee6479880b077227d447143c38bf20f0a1fcc56f16e50ee640583b907f221c4174884511e6327446c849511ea300421683b90fc611642b38b9b0f42306224acc9d11b20ee41fc887105d2211444e88f30bd22c7c24a88eb0e520d644868a9687f30fe4479444f8c0a24da1fcc7e308b212ec2f5843311b20fe447a84950e4e1d242dd88f7113a254c4b9832f089e0c1c3248bc9096e020c2cf44958f2e328441543f9913a12ec3f185eb0866185424a865507a6109422c8a6107f21d1c26285bb093a23dc197833f151e192a1fcc7e30bd610cc25d86150932195422c891f12f632b21dcc7e308b20ee442283f90a0223d432a83d316f2326c42e4501993e0fe6479880b123a0fe447a8887052e0ee442287e308b219544bd87a70dc624ac42e84bb09320c0c44e43f9910e0a5c479880b113a247446c8bf517fd0f863d9874d0b75061e15a85ff030d0ee658688d918b223ac1dc88f50fc6116421383e306b20ffc39687290dc624341f0885d060a22721f0c929036615ac32b43b9961a23641dc8b25110e1f8c22c865512f61e9c3718c9903321e8439385f9052e00e421688f30a7e0f8c5fc893487731f8c22c8655164a221c2fc880b11d623cc1f0842508660ee446c43e18fc6116432a8b25110e25ec3d088eb0f4e1b8c14b856719321d6c63e85f907c2140459783f911b12cbe21686a087f319543f1880b08b22c944438c7d017e25ec47583d30f461c3c2b385ab0b121e943a683f9081a208c0868163154b10ac26743f987a619543f184590f1616ec2158aa511ed0f8605f86550fc6116401c893514820f841fc8351082a2362592cc9b0fc6116442e856f18321e843ad880b11e6327446c8c7318012a9659784c4943f1e943af861a8fc7202c4798c9711e61f8c47a889d060e20ac3cb8729121a0bec443829717ea17a450f887105d2211458f88eb06b22a5e54b830513b9287e5ff83d316fa11ac3cb87270e9216ec47b8953065e260c3248973093a2a941338b25098d1f8e3f18845113a11a432a83d316f2217417b88870bf228bc064830310551f8e50f8871113a))) (q (ReplayFast.packedGroup 6 0x1384006417d82fa00320c0c181001905be0b7800c82e305c4006447f88fe003223ec47d001911ee23d800c82ff05fc00644d189a60032259c4d1001912c626a800c87b70f6c00644af89660032246c4b100191216242800c89171234006448989160032243c489001910c6218800c886b121c006442f886a0032202c42f001905e60bc800c877f1b7c38785ae877b27d400643bb9002224c4658039077a0eec46743bd91960efc1de89f5001a247445f89b5060e20821ddc91d117e17ac1df83bd0776109421a800d07c611a432a873286e3261400640dd8d4a1e42003c00f000e0372185c567035a2b82006c00d100e24744724299951230840658298801b00342a98882801b0c2c47288d5001a187423b80c9118e248200ac9311765003647285cb061610144208807002a05dc41384770192003447081ad0ace089651588e6801b101442088e505d221b444c8807002a05ec253800d044a179a006c40510820ba44368807002a05dc41380c9061611dc44c8039001a185417b88830bf210a41f18c2308022e8c39181cd095d005600a840510820ba44368899061618544e18ba311ca101442082e910da226400a89c311d20c2c403800d05ee220c14b85f90072090448e833f11aa2bc418784a7125a0324043879b0f4e05543d486e304b20bbc31b8a99148e044c3e381ab0f310056472840510820ba44368899100e0034185850105120a0c0b680f1065a03cc17b82e505c2220c2e881930bf200540fb8029086601241b885e90a56191a1b8c8d5080a2104185861517460dc447081ad15ed1016202861d801a09045788898880b254447088e50c3a101446640fd820207ac07e896c880b03241858477080a159c1ac84070d421ca42df890d14811876202800d0616185447287cb0fde22645d188e9050e163c2f9861d147a238230ec30b007200340e0853f16d208a40e7804b06de149c3b2876b123e1c4430e837d0ab60d4453a440591ca201c466842511ca03241858477129e238434785bf0b820d64202896f14811d3e1ac84050b8a2902347c30b0bde14f429f88e106b213942b38a410eba255a2e5c74f11a9154e44c82f70019029e14b85f9007225ec63e86190f361b940aa87a9014d12561548c568087247c4848477008508f60fb82de817705ec50c400d91ca201c2e5886d0616216401c88ab0fb6154c470800d0c5a193c05d8425009210cc24a837081770c2c2b7894f0bce210413d8b8a801b23a42a988e1061621642b788070b9621b401c88c30fb608f4347891d15961f1c2f588d5084a0f8c05d800d104e0be44418297095e1ce439886e3123e1ab45238623018a032c2308473144112be1b7832f172e294424e80e115050ebe2e882e0847b201c46683f511d2154c470830b10b215bc2e5886d0072230c45587db08520f8c05d861d0f361e840e687630e4e1f1c1b78b9717b61084070814d134e220c14b868d09da03ac1d7839f095d02ee024830b0bf2220c15289a718b603840e7875309e214e43d581f303e2317411e80ba8ea70dbc5ea455391321d4c42c85cb10da201c0d9830b123a235457b85f10bf217cc44188e917e230242a985e90a5609b42cf475390b2201c4b281b309fa0c2c46188ab0fb6247446a875306b21d7c49185eb084a292c1f189390c2e0ffa4b2c859036613f4185856f100e2b84460868f123a23543a987610eb61b8c3d08b3512ae220c17c8826892b0dbc2b785f316e6163c5c5879b157a09d413e876312ca0f3c24a498382ea0cfa4bac0c918e1172e40388e510b2172c4208a5904f61b7c486897514ca1f1a4bac91d0ea623522e5c5cb10b1256e02483708b972c7c47081b3061615bc44c829500721fbc2728bbf0ec21d6c48686e30f4224745ef88d50192209c17c88830bf2172c1fb862292a32c7c472491989e217620fec79b03fa2dfa488c0f11231231e3708923118d239e33582ba919b247446a48c78bd610944fe48c584f62e62448c1a911210c2e18588e4881f0a843ea44098bae1024207832b021a016c42ec4a706490cae2eb810102f60cac19247e789f20a9c2ec47e3894e0cfa3e4c57913051e4613d89de8ea7238442c856b18ed0c2e3a788d511ce22643a988e9060a21643f188e1163e21042f587c706de1e4446a83e3084a00e43ed88ab11860bec18382c1104e0a5c06487c90576116423a84630db21b7c4c181cd0ec61b2c2ad841d08422f6c549827906151f8e42c85e906b206cc3f1845905f6260c16083070ab60a5c41389dd019227a23a9c89911aa1d4c47082fb05820a5c182830710b2209c0d980c913222eca3f1c3e303660d642148b268e030ba4380475391321d4c1bb47c991aa0f8c2148791146d1d4e46a8753113223543f187c7052e11643ed88c30f920aec3c8830510b11f8e0648307104d1f2621483e30bfe0a5c01c86d90dc207343468923172e0ffc45a84a917051e460d387908ea722643ed88ab05f60b0414b87530c560c14183855b10b2209c06485e90a7214fc42081a704f6255415d806900ca1b6436f81cd0d96091c116823114f22e5a3c7c2c70a4d1d4e44c82fb058218243038c6f060a0e6c1838859104e0a5c58f8841034e032415d86e10e221b643b181cd00721f6c45587c70bd60dbc2128b9717b62a4c53c805107ae2d8a3a7c91d100d1d0e57580cb15c9) (q (ReplayFast.packedGroup 6 0x24420e3c5f911190636382843a82b7197c1db400987c610a42004007800e2c7c004402786de17443b1860115a6149a004c0070012009c4138538804f17a40034009881e0c1401381c7001217340c680370a26103c003853912a6182c1608027033217c42e8830706c60a5c2f582d101920aec36c815b0ffd0b461c787f082b717ac14b8039157e1d8c13d858f02b61f843c286e305760324475415b807210bc3db82d106de2d9c0ad47e18ca6249a0c6c00712a606341b1c3630f8d06360038953031a1f823ffc8070fe91f863f087f4831b009c0e3818d081d1f8641087c6831b001c4a98027031a17443f082e90f8e17ac403815b82b61fda3f0c00712a60c1c013818d0306182c16081990be217443e389e30dbe19bc14b80390db22afc0aa86e5154e208414b803904f6163c51d82110fe21fdc028804f05be0c3c3ea440f800e16dc3fd4007800e227a1ddc3bb081d1d0e1dd87428c730eec31c42d187760b4222ac3bb08a9036e1dd80da8fbb0eec4f847d587761f523dec3bb120d1da61dd8b0e80330eec00c472b87762d2a38fc3bb15c91aa61dd86a885030eec140471987762daa381c3bb177919fe1dd867e828b0eec0a2468987762c22255c3bb09550c7e1dd831e8d0b0eec38f41af877606ba338c3bb150919b61dd8aee8ccf0eec56846618776252232cc3bb0cb10e161dd83848c6b0eec330462987761c0a313c3bb0ccd16a61dd868889ab0eec3424077877601da228c3bb0ce110ee1dd8718876f0eec33642cb8776288211fc3bb0ed103ee1dd82ca800f08fc0fd8007004e06644a986090c0e182c2f88307060a1f6c1cd888911b6217c416829701920aec36c86df02aa0edc439831505de044c07d43b7800e182c4448297004e0664183882d11b6032415d86e112460c143038609047e07ec3ed86290c0a17441db880d0b9205ec3cb807b07b612e426d43b7800e182c4448297004e0664183882d11b6032415d86e1124608fc0fd80090b9a0f8c214840306a21514289423f847e211a0e3c005001e071a11fc5a9060a0c1c1cd8007004e06644a986090c0e182c2f885d1038606ec1c480a51112236c42f882d052e00e406482bb0db21b7c0aa876301f60c3c18a887305be004c0e7858f16a903ee1dd87e511660bbc17682a102220454116823118aa241c032835b18bd004e02488f68013009c30486070afa0024009857f038e2c7c3924027804e08fc31387dd104e009c31387dd047e254c07d836390421fca07dc0270b9a189c28c87dd0c1622244a980fb06c616dc18383b18bd60e3e475842e86c71fec18387f081f70d4414b80c9104217ac07d872d0dc60aec3fd81a7169103ee21280c912b1009e11f860b11120a5c4a980070c0a182430385cd11b61c942d4889f108e146428a83a907620d8c013831510e60e3c182830710be20b40d380c905761b84491880d0f2e03ea1c7c9530c162224013831510e60c3c2d485cd0c121c9428c83630ba22034166c2e101de114a013c5a90b9a1824392851906a20e6c003823f108e254c46d860b111217c41dd889f0fca22cc14b8307060a20b442f80c9034e0aec36c86df02aa0bbc17682a1022a044c118890700ce013c013423f8072182c444800712a618242f885cd059a2c7c46d87250b5222cc3f28519127a0e6c1db83a90762163c183882d060a032442f823f10e60c5421d87b50c6a18f4329849d071d10ee1dd82970dc61bc415d82ef05da0a840d8811502261ffa1c7c4db09aa05fc21d423f847e2032166c6090c0e173444f88b10a7e27ba07dc17f01f61cac06f423f89c2174442e40fb8ba2173407d80f101de11441a484db086e0434166805f032e01f411f42cd8a8a07c207dc5d105c2041c1968451086e136a069c0830f79001e07d80d3000e227a07dc8410c0e182463585cd0a2617a439240d38c0e182463585cd01a6189c28940d38a7614fc303880d0dba254c60f87af0861001e06986070c1231ac4008841000d034e18386070c1231ac06980fb1001034e303860918d6173406987e10afa144c07dc8411059034e303860918d617342e782cd082e03ec28985170afa313c58f80d281f7181c3048c6b0b9e0b3420b85cd108203ec392851881f706ec0694007871e049c00380fb108d001e21a80070862307a07dc6070c1231ac2e7880d10da311c36e8c1f082e03ec4688a7690db254c329860b1112181c3048c6b12a6173c2e686dd0e4a307c20b851901f602fc53b819911a20af443988598db21ea454e40078c0e182463585cf0b9a10d420b88d3000e15f428c8033060a071a420c9530a721ebc21a8405183d209e1c7880511b6254c410c5eb100f1ebc217438f92a6181c403891d071e307c3d78404900f181c3048c6b0a8a200630486070b9a144c28b857d0afe1f6e0098c6c8b67164413a85b28f5705c4040479982fe041a3aec4050bd51d4e56c8ca285a30ba416847218bc226020a8c16502a11a962b38a1e8d4317e449942598bfe096231bc5ff0c6d1a3e0a08b528b7b0eec2de41e1807e078230ec5e1168d179e2f08b328b97177464745538ad631ca270c17b0e41137e2ef89f889bb177c4a544bb8c9e301221bc4bb086d125e25d8496887312ec21c43dd89760f7225bc4bb096d003626f800c89b3136400644db89ba003226bc4db0019135626b800c89a7) (ReplayFast.packedGroup 6 0x1fba0c2c42906de00e4272800b0ace29042178a2712fa21ec2d287570ec21d6c08480cb030a0f3c3b186e30f420acc5ed87dc88132c7c42d84e5123a215c54a85eb084a10bc005836f07c60f4c4308901073b2b3c43d43998fde217a1c7c38f102a0c1c428438f90be0e3c44482fb10a10e3e14b8a6d0bd61fd42178433043a215a00fc4bb0f361e9c3d086cf0eb6007a1a7c4310f310a6e327829a865b019c032829d07750cae1978973071e192a192c52309750bc616e87ab067d0bae17282e397c60b7a16ec181067d0b661b7858f0f610a6e4cf83c2844f0cfc0bc830c8437086c406421d8f2e03244c8421b908e000c44f421383de21120f3c39f087e0786314873e838704540888660837f171c2df82ee83730bac2e182f082fb016c0be810a81f301645e740df865a2e5201ac29717cd00be1aa857710f500ae0bf84310219000e01a8199005e0afc0fd80df01c203bc07880e50056109400181c311661f942f0836f192623b427280f911b610c40df873d030606e442f89c311f6128c2e58a5d0e621cd43ac86d30daa14145c48c15073a14842b288f90b2a1a2418382fb03c22154444829b0182044c34141bf8386037c0778035192623b407880e5033200bc0df885f0a8215ac5e881cf0f71070e06f802b000603c407280ef006a00bc21789c303ce070c0dd839883cf037c078802b000600bc07289c3110e10bc219842501c200d40cc803305c603e61b78a5117d600de2728a8c805717ac01540338f5e23c2015c02b006605ec25380df01f20cac0778035033200bc19289ed181e00dc0e1841503ce23b2015c0350056016c10e84a70bda303c19241e78212236a019c10d01be03c407282d905ba089c01a803301be03bc01785eb0e7a06ec2a040df92da04040f3810b006a25b408080df05ca084c19f40df81be086c21888db07c600d44b6810103ce040c0198c0f15ba23ec3f288b3084a02fc0cc802f061e129c19180871112276c47681c10376217c6328297105a0aec36c86e102aa248c55783ba8437037c4b6810103ce040c21b897714ed037e0f3843301be10ba0f3c035042a016c25382e481bf25b408080df020503f614888ee81bf00d4019896d0202086c4bb802f01fa037c0e781e705c71ebc46f40df85c60aa406f421b9386086c2f441e7817e00bc0f38ba505b72c7c47841e78f5e00ba07ec7af10b9027e4758830806b027c07e840902160d3c217843111b6027c07e802f006a0b6c24784090206042c212834f085e0b8419184a7061e178405f81e7039e0f8c45987e511f63194444858f06de20b42ff8527052e1db43b286e30de2242435682bb05de100c1cf84ed09d600944134409891e07ac204448f8cae2352204c0f105ba1bec040434f85b600bc1a7891d163e10ac3d788df11e20f4c00588bf11fa11ac33443998f5e1c5a07ec8cb01f90b6616c833e869f00bc16d87af11f50b6e01a88c9065e1bea16ccb8d01c9086622684b6806b027c01a822101fa0b5c19f41c794ee236a059c477151500d604f82930baa00bc072865702da03c410c81030bd200d428b80b2806b00d42f140b3817e0a1c4768be710bd027e3f182170cad00be0f782db005e23d4110805900b6026e60785c8805f0b6c017805b043a22542e4402f813605ec03e81ef05b2245c171832f01de00bc0dc84f9073216242d083970aa21554059834f0dae14f404f8899061a035c086843111c223b420488f90976071c505440991f21e8c387856715450e5644488f9187e1d521a7c48f081218aa059c3f30fcd00be0f782d9122e0cbc17180ef013605ec03e86d70a7a027c0cc82db113200dc1a78033005e06fc3c6810d072a16841c6839707ba02cc21884b1027623b446d885f105a0ee60648bac872b05ec08686d70a7a027c0f78929108a138c27b83950b0a0f74258862b0771105e47d864f11f10ee636b853d013e23b447c85670a0a1d6c3d084bb11f50e562e983ab07b6105c21b434f872a0d3c2d0884485b30a9c15485d5013605ec03e81ef108a0ee419782d90b42040c019839487731bec04dc1ef0b92129c2ea85d705520a9c04d803701e2020442283b90b12026c36b853d05b6226419f898302fe03e4001841511c200e421588fb105a222446d85ff094611ac1e9894c91c3194c47d48d584421f8e07e805b0fc5234e20c8b19013a04321cec3a1073a0dea468c17d02de02021a6c3ef0699233e2188435125d23361f580e7083d232e142810080f313c429d89cf00f20e4a264c1e90725024604884c8918f13c428a44cd846208b4330408d81160234266409181221312461c6350e81224e2ba8892917f0f8c1b7890091571954527489983de3022335c66b06e9224e0d98ae0910700e4519486d80160ef2103c36f0f361e840e6870d0e4e29445b1800901c2081a011c02500460af242ec0d5019e1c5a3eac4350c551ba62c78763168a1ba45a88526813f027c07788e28c630f4c32a893b1286324224dc4890c550f061eb85ae803f1ea40aa85f30c9e15ac0d4827b15e62bf4614849b15d2067c1d1850b1592171c2e2808d1576007c31b83c10cfe1f5441384650c62112a420c0e5067d209e08981150f79201e024852e90031fbc41f47ff82e2060404043638ca20d8a305c2e5054e07da207c90f17110e3e30784b686c711c430c42d180f6))))) (q (q (q (ReplayFast.packedGroup 6 0xd6427283ff0e4607343b187210d1a294450782c90fed09a61a6841480bf017c1c740f981f20e3a120c24104d10e2e120838a844f0904113434186820e3a2bbc2410aed0d9e1b3838e81a7090406947db84821f6a3e8c871071d08d611a838e8af715ec1c745638ac60e3a3b6cb57071d1c6e1208b148dff1bfc1c7451b8a360e3a355c995071d1a7e38d838e851b0904146468984822a7a280c501071d17ee120895e85070a0c1c74073848201ca11bc237071d161e120858686130c241c74287850e0e3a147c241051d08ee120823a849b09341c741cb8482072a186c241061915fe2bf838e838b07141c7428985120e3a17ec2fd071d0bc641582f084e309c42cf456389f62a1a227c5f908ee101c39687270dc61e842278a468a9f19b40a883b68a83031434f44ff885e0eae00684d707560f7a227c44f09fe255a227c7270f421c8c0d281b5007217e414b89570d1a158c2b98688868b11ac251854e84bb06940da881e84b7096c12e83b4829f053c1a243058bf62b7a06ec305087e03741c740af821602bc086405f80be00b45828366887f0c14495838e8747247c21f415f8ca60f4c2b585a912821de43c287830b1a164c0aa87a90d9e1d344db827902d1020e0e4880d01061fec2f585e9089e204432983d302be1f1c53f8809084a1fcc3db87fd0e2e15042c087f105f6321425187f90bfe25042c68593060a0e3c13d85a90ef21e143bd878302aa1ea436787590e9a26dc13c83a302d115063b681c8889f1814227832f12e614ac5dc402f879a00ba041c15f0a82202400387fb03921ebc408808312e5150640685e90a82057e40686ab02be2042355c80d03921ebc3f745a98ad61f420b4c3d30b5222e433086ab16b22e4c0b447dd853a1a320e4c1c910191f0e246844e8a7f0f6c26941c983921fea136c4e504d910162a9890f166907262f58405100a1f744048007060e0bec18287f10ff20e3c5d081c90c56116424487c3001213cc3968b3f0dc614fc52381a70fe507263ee880905f61fe414b85eb080a201401c83070fe22e84182838f084a156c2be8579039210f458f87f3034e255415d806900ce1b6448281cd02aa0f8c3db87fd0f8e0dbc5cb839d084205340f086690c5e0c5437487f68fbb11142f58405100a0c1c0d987f117422eb23e5c7ef0fe51f262f5880c84db19cc13687568f8711f424481c884a716d412985aa82d716a4355816a86ff0dfc5c3837a8f731f1c44d47b18be60a7418a89ad18a20bba3d5c47d09121f621b1c29506c51e762b78a62837b06f41c744098ade102450d479995fe32622a7c9450f2d13ae14b8bf4838307041c7439d89d6153a178c2f1073a1922252c4a514911e3614e831513711db661784448c7f1e74262456583b61592305c38d072e1f24183849684db17841b781cd0ec62c045cb4083865e155431f8083096e0e5c2cf826d05c60992041c32f010605743058adc8e7f159c45542f7871e0bdc444473785ee0e3a1cec4af01c90bfe17f838e8607194c57a426b86060e3a134c26b047609a4298435f8eba237a0c2c82d10520614417835f106220a441687ef0bd611541e98425073a21543e547178ad611121cec36f09ca0d641ce88be88ab10bc3f8435f830a20bc3f782970bfe1154272803913e61d9435683e306bd11563f783d313561116182838e830b1fbc2fc8567052e00e43dd84e5030a19544818bd30f361e840d281b50ec61a343ad836f17b611520c2c81d0f761d744128359030a1fc21afc75d10490d0617b8305111506361a0818d06bd0fa60e683e90d1a11142f346d78cbe03a41db445b88b60ffa344c3e707ca1ef2334c5ff05de0a8441346578cda0ed22fec6e30eb22eaa2f6c27d138116062c08307112d172e1de88048b030c1c2c045c3839e220a2d2c21b10e516560d9850a8b0b059c0b28280855713d415585d88aef13c42c385188a73234c26940938b5a024c2d5429f853e2d82291c007123112862a388068127024c140448f854e318221fc3c514461c545b6843a812312842fe8a29184e024402386a88733076c441438f90a2123c3fa885f087e15dc4268539073220cc1c787c7060e17ac2128857102a11ac1b781db10a61f0c291835b06a60b2c39187968aef123c42b87f510be0e64419843f0a7215dc3e3838f887e1fd41cc838f106515de2f58425113a1ebc4318577172e127422788508aef0dbc42987c30e6a1b4c36a8ae714622a4c5ed83531622214418389b5102914e629c87f48a8313f42a14539877a217a21fc7f510be0ef4247885710be150442d843f085a0f4c29c886108d219543fa83991066214c3e187af113a0f8c1b788630e66127425288510aaa21340ed852306b60d4c16587090e461d143bc8a310f2e133c5b786a88acb0dbc216846914a60d6c1a982cb15f1155619786490c9617443068c750b3d1506430848f0016215a165c5e5039a1d8c39b8a450a4a039c165452386de076c2f283e307fe1c8c39481cd0ec61cdc3698a450a4a039c1bd837d09da13ac1e6804f0f7912c6240860907da1ada247c7f5123a217a204c92518310e6642f83990812218a1ccc39910be10fc29f885b09ca163c42887af02fe247442b8a95091e21842b385f30c9e20dc43e82731349123e001884d0bb6139417d884f053a17fc1f189cc887f17a442f44098812) (ReplayFast.packedGroup 6 0x69c01c8297148e1b6437086df02aa1ea4562874d0d961c3c4db82590ce20f24130856102d1061e3d48155052e00e40c389208aaf00f401f88830f890bf617e809e883700e42fc8297157d0e1e06486550e6e22142fc8c228067195430a800310de0a543ef856f11da00cc48e88d708d210b41e98c190f361e940aa874d133213140a1849d0aae221418685f9024e106c187838705da021c11686a888371314267849d02c6192c20d833e8233096408c82ee85470edc330865f04620a8c556461d87da10c423d84128c170a740df82f30622207a302cc47108d16e62f981a70f3916060c88558899b092412380690999120e241809e8aab0a9461e40118faa15f42bc8010805b036460e810d0b9200b45164487890a274a1a2c4ed140108ce17682ef046604541a2440f8366103c50d444188e615cc31142d7845e08c43de404d809a198a084c2d70211070e17682ef045a070a219c5d10c55004621a84310021109e272835910f50f464248843001620fa1d8c3bd0fe5081e2f08206874711a460c438586b20aec4b886e10b8a248c6054345870a1b0a18dc1ad13662242184c309013d05de3298039029e1a3c5ac415f82ee027a07ec7ef109100ce01981fb02be17ac608842f01fa0d1417d8889088a0a5c52d821d060f0c1c04f40fd82be17ac21783f501160c6c2f5842f01fa057a019c5eb085e0d1442180330fdd0d16217808b02be0fd418dc7af12b50c0e4848796830b1b643cd818485b7128c213858f0ca61e5c1a281670e461c9c0b287a90e920c0c4e483d106361caa135c05b015e305a0d7c5890605057e48e81af0116225c01c88dd04d620844ad85eb11ae109421781ad094625ac32988d7112e229c3eb858112c6027c17d8355111217fc0af426b835e022c48e88dd112e20fc3f787af085e0dc44a788d713e61d943ac83a3088906be04585f30bd610942198049085e225c220865507a6128c3d7895b11ae32045af894108e2162404f81af107e14f429784e312fe09aa0d7c08b0bd610cc44b842f0f5e256c46b81ad0caa022c2f984bb097a0b6c0d788888747253c29e8a0711ad0b6e3d1870f06be1cda045c8fb1022022c1d140d781ae027a045c08b07622044174884b114623ec16d88fd077a17ac58f87ef084a0f4c47884e50e2e0d645c242db8aaa022c1d882e905b6212a1d8c8fb0762204447d8487077916b6135809e89f704fc3b744879146121c23488fb0caa0f4c04582db10962de400588f107ea0afc3f687370f8213ec44642db91f6002c16d448791fa228c0458295060e2fd404f41b984ea09f4121866d09aa04440dc42f985f2027a20bc487013d022e045884b10ee204400188a28117022c47d841713f5157e1f18bec882f105c32a89f711f9105e2aa8417013e228c32a830711f915562aa8810882f228c40881a7082e1554470891d11be087414b82fb111915561de88fa882f23f420b86550779115614b85f90f39099648f8184811723ec045826510210f666108c9884cb027c451826504d50ed65af84cf02861aa2132c9ff04ca23f21afc27b0ade22aa132c5eb123a10bc46f846903570f4c5bc408b91f6022c47e88a305f611142f582c1034e0a5c408842f0866087446f408b91f6022c238847706bd022e13288fb0abe15b42b788bb0fda228c39b82c1052e17e44bd879b0f4e0ed40aa86e30cea291c0d5819d104e325417781310266095c0a0808b064201dc37e426591f618943d08727076a099400488de876b23ec06483b184ca237a1d1c91d11bd0cae23b80c904490a6621583d884ff1b6c1d14265923a2042130c27b034e09820bcc179013d096e44481ad1931027e04f882c84a3096c2d6824f04a20ed20c2c2b7173e0f1c5b682990875027e0c28265013e09fa132c3bd0fe106162f584550bd6061442a87f0830b0ec441785e9030a09fc2a1881307ea206c222860b05f60b0414b87f106de0994195881705d2076c06e4265876220bc2f584250c0a0614409827f0b12167c28e833104de0cfc32480ff093a099430e88170dc6296213fc81b076220bc2f5827f104a061440987c7105215543f887bb103a10bc2de877b07a620c438b82fb088a0b0413d84050b5e0ba42c4832b102d155640d83b1105e1f1c414827f104a0d642f5818510261fc4217865312c61112169c64f05a50ec63f883b110522474436882487631f1c2aa883107621fc22b2c55f0ada1ef22aac7f1077a0f4c32a818510261f1c01c87bb0bd6109442a836f08d20f8c5bc8733093a206c39b85550582205c27dc5f90ac90bc64868552830b061440d426d93ca0eda0c2c7ef163e20a40c2881909f61cdc136856b0eba209433987570ec627ca136cb1f105213ec0c288191062184419482f10eba209439b856b04d913ee58f8185103213ec17d882e89f72c7c414800b104a09fe48e87f0835f0d1c2dc85f9085609fc654879b039a1acc0d7427f89fa10ac1a385b90b8e17e43eb88df190212ec1e984a30f361e8c5098b5f02aa1ea4387827f08da117431b8752897b159c3c3411982321a7426a444f85f60b0207ec0fd11e10dee04187f6821306540fb4037806e1d7c3888757039a0d641b7810908520f8c5cb842f06f612f445e44158192113a11ec00f055208f2195c32f13160caa1c7c4fb046e1562061c3e701861002164c36f07c6)) (q (ReplayFast.packedGroup 6 0x20220b4c2db087223b417d8885060e1744437880902d2111221cc2db10de11343ba830705f6221414b89530c56111424488ed07ea187c2f5800308710b6e2268775060e0bec44282db12a618ac24488ed04e30a5c5fa82bf17fa1fbc138849d06de26d216dc8ed060e0b6c2e8c3bd10110b6e15f88af0fbe0b6a226c8af0fbe0c1c2e885e310de113430488d711da0b6e3168bfd05b61fba316c29517e918263048ad4889b0c1c5c888d70bc621bc14a85d10c121114476862b089a09c43f7861f94b608722f1c6090bc60ce4226862a8bc717443048307088a0bec442862b0902235c40481698ca622bc3ef800302d2210a2e8c60908fa18aa2e4c48d067116f63d1850d8e1e0d7a283c71b05bd0a160bf805b07ca0cfc0728285095e18342cf85db0c211036197860e86cb10341b285e30f250c0e2cc85db0b0214da149c91d11b9092e28388f911ba0a4c0018849077a092c3298303185e1f1c47742938a0e1724001884911ba23e414987c714090a4e149821d0779141e48e88f8849717240ba84a70ba2000c125828f8c1e0cfc2ce828e8607092c47c891d11ba11ac18184ff8e8e16ea24bc32f067d01060028040892b24143ad8b74892712bc30641e181d207820f1c6e70eca078a241c3290c21109e4858aab0b49104e1ac841487e7016c1f2c333066202021ecc10701da020402481ed0a690ce61978610866f17742ed87d8861313e453e423b91b613ac44441f383e608ea180c1b312c10bfe21880d7082e104a006c00d113d0bf61c7852b0ac50a360d6866a84cb156c2b781c10a29065623d895c82e712ac19a860e8273035c20b8418821312ac19a808a820b162424e8640801b003444b891d0ff500360ca883907ca00e444787cd0ff60ef41e982ff1212247c3cb800d11421954234849712f60bf2006c3011136003427985cd0bd21434315849309050036316800d07ca065441c8039111e1f3417f89090f2e0c24180889b04ca219c0ca81050ff61f34447803910720f9417f89090f2e1b1c1b787af07c60f4c21683f5001a001c1468689034e042424e8b97147e1cd41a9835b0da61b545b18a310402149c2c4860f066a0ce443c84b7043210f4315855b0cb10426003861104e20cdc19c838d072e15e4084808107ba18ac24a817302720fcc34d8bbb0bb10bfe21683d8820b10b41f2800d032a20e401c888f0f9a041417f83d98e621c2c5cb829906a60ffa17fc8390db624244f18797122909961f281951072076c14a82e9020a1e4435e86db1255041600682ff10f213ac184400d832a20e41f2888f0f9a22842138ba9001a1954132400d832a20e42138ba910ce2284283891f052a0f940ca88390072223c3e683e306de10a4006858f0be6193c45489bd15222b6c53986ac801b0a5421483e312ea065441c83e50ff6057c0ed836f14d203a407380e10a0e242436d8039111e1f340068c670e721cd437786c10daa29ac1078a93076e0f6418f400d885e003427f84d7013a116408280bf0011141e1f281951072076c01c86e70eca1cc4535830f06de2e5c3598527093a119e2c4860c884f109c31642fd85fa21e2213c8a107ca065441c865507a610b445084690072223c3e683e30f5e0dbc3998a53093a0d4c1ff891f0c3e25ec2f8842710f10ffe1b7876507fd0996216836f07a611a4529835300720f8c399818504ca1d8c1ffc70b17b62a4c53d43e58f720c060ca8839111e1f340d6862d0c8622841ac85bd085a0f4c3858381009e014428387610ebe1b3c4918a0907ca0f8c1ff83090602119c2b586890cb221e2283c359035a224428385c7070a03241844643801618b231cc4f70b322112316c3bd0ff516de24e8610884f0cd4308426d8956184201bc429006e0dbc34e897d084e039c07481df07ae09b20cacb1f11361fec214886d114216dc1de87ef07a60dbc0ca898d084d0a6e18a829a84e3190413886108907120c45844978caa11a45bc413b8ca618e2093c127092d01ce093807280e3049c0384121824e048208fc127023d048e0938122813f04ec04f448b8916027a23fc47f013d04e609c809e81ab035404f4137826e027a0b9c173013d05d60ba809e86030c0404f40cf819e027a036c06d013d01be037809e8927124c04f411b8236027a19dc62d0675168631685a0897318b425c408b8c9a022a320c64501151846324808a8c1f191c045460d8c96022a257c4af011516662cc808a896b12d404543338666022a198c33101150cde19b808a86730ce4045459d8b3a022a194c32901150cbe197808a8bcb190404545e18c86022a19ac33501151776307808a8bb7183404544ab8c22022a164c5e105910d0e1a184aa8a9f17942a741e7958e079a013c5e1004d15062ee86e887d303242a0425d8366097216cc5e107d103ae2ed82d8807b00f407545b98c9e16e20cac429117d064e0c9819487df0fbc37f4499852e1262008c0070021116e2f08b3887cb0f9422d46b38bb629c234ec4290e751a3e309891a87330ba41cc46718bca233202ec00300b90b9e3038670831309540c4424b888a092a04cc09905cd19c62bc8a5e816f03dc58580b684cb1b6c132448d891a022a331c0c701821ef22c1c89f0192086c0d38889148e1b84491808b061a160c3e18bad001223b422c87250c550c36093830c82d311ac21680c904f6) (q (ReplayFast.packedGroup 6 0xbec183888902fe11141de80030326236c218843509ae12bc420826b07c9064e0d980c9148e0bc436f4137801a005409b82fb060e11140e48953067212bc206817f092e099c04080a1032610c421a84d283270ef40b841818b3a183a09bc015039206041de8605026d060600683e5010e0cbc187801505f60c1c2228193108e311c0c04193802a0ef40e441818062222442388b30fca219408e41718b06236a09bc00d02fe00541de813712a600c4423887304f615ac14a867700ea184430787ab095e12342ce87d901020f6c26984310636236a09bc015023f1114006410f832607d200ac01511f20ef440740b1830210c4135406d8bba11ec1f681950162047c22b401582e20054018800d00da04dc406817f067e0a1c087817384da0c32087c17f0fca00c417c8889021e236c218841709ad043e0d985f90aea043a0b8c00d065222241f28181002a07ec018806d026e086c406828d04d610c446d82a700620d641f1800d065222242fc87e50b5a15d417181b308c211cc2028bad15ee032c0628172826f04dc197817106721fbc306833f0bb6147209bc75d026e183430885f10bb61fbc1de85eb0a3a109419f8179100a11dc164413787ca07ac1708567026d0b860c0842f04d507ae194888907ca06043ae828d03d60a9c5d0880514061fda0f5c5ad093214f41b8844080db12bc00a800d00da21040bf84d10f9101b60188015001a12bc1d782e10aea123419483e50bca22242fc828d087201b440681378fee1d7440281eb0fdd01b60c080e5006207ec1358431085e12cc46d85a514aa0f8c1ac81eb05c611dc03681370fb2104c3bf4439801a005425783af07ca0a3419488890bf20b842f2848d006210e4406875d088310144024439830200c42ba80e503f609ac218842f0966236c2d28a5507c60d64171847700da04dc3ec877f081e104e27b80b6875f0cbc0b8884085c300c40068567095e0b842d6884102fe134440685ef0eba14f44028ba109ca289a170c73711120f940c085ad051a0a9c40687fd0f6e1d742098804854f09ac218842f11b622cc3f28412851b0604212826b101a1d742148804824f0a9c170411d8ad606a424a88c10dea1b2417682610462070a03ac5db0b32183a00ac28d002a23e403a800d101a0474439812182fe0cbc19f830d01a612ac1528997024e1724077812086830f94147411d806215d442381a902390cae2578160851b0054006880d02fe0a34439832f092e140425780f1075e0ce2146c075002a23e40188567108e26c408ec84700620dd436f890d16821b643728c390a0a2acc146819f09c6119442382e90fca00c42a380490e3214cc07385c2802b1d7403a801511f2236c42383fb006100561dc8075002a00c42ba81b30656172a00ac075001a00c408e884911ba06b40648015068104760068031023a172c1fdc1ad0ace0caa08ec83f023a0fea20dc4ab09050fee06484770e6e22242fc83b192ae1e84393875b0e9d01d603a800d076220341fbc41702f210c406b813909a600ac1d487d287631d7403ac335076223e446d8075108d0ec619a83b90b9601d41d843b9877a00ca03ac00d00620be444485f9052e09ec2ba81b300720d6444887570ec21d7c3ad841b0dc61b3c49187a11856110431180cb07ee0fec23086590d1a01d43a1438785f22222087cbad0852043c57b840501960314230847302e71c7c0b943358b5a003217ac1dd0f79022e2c4808a85c72bb431142b78e7217f439842b183660ee20f5c69d058e25f20b9c35907c600e45138b290a060ac430b8c1a815b0304056410f87c610a40874127895605cc19a850705e9043e2ba83590d622fca019c1c9101d00c640481eb113623b4087812711de00c448e8033070e235a0f5c8ed1012043c2448843024e23bc018847107a62de444d891d0e6e235c44280c90bf228ba0b8c32f000605c43ff81eb05c625b2113c335180d05363918b31004f127419c860d0b12009a07bc4af01ed00c60188227056d00f60a6803c856f049c4778439108623b4404891d0ade235c08785bd0745089e44d80031011043e2e888ec8063049c47784390062043c5fe889b00662022087c809089a0ada018c809044e21bc09388ef087200c45fe889b11da10bc17c85ef110a0a6c29e403182be089c437812711de226c17c8885056e035c2188417069e106407080310f62043c04f42b791360be444288d710de089c18a8295024e23bc21c88af0fbe15bc3278455137e268435081b103421e9c22381490dc60adc32e4227824e23bc21c822717fa226c476880900661742113c809089a235c437812711de10e411380bf121624143d08607091211a45bb4607877a23b2113c8d710de23b444d812711de10e411384690066296c2044227913605d421c8127085e0dc4086804b05f2181c05d821f07ca089a303c84314b62cac52c45e393461972244c1270caa23ba226c91d11d910e62d6889a824f049c44d42db87ca0cfa093c127101109c623a806906a60e7c1e78727074d049e16d88ed0fde049c48e83bd00060bec46b886f110a1ebc1b78953060e26d4138849d0aa2190216dc2db10110e362d7858908190b6e2228a5b11da24741de88d7060e0bec10e8297110905a63b48210824f05a43038397071a23b431583071012247409383bc82d305a446b88ed123a) (ReplayFast.packedGroup 6 0x1edc40686550ace18942f587a30f4a10941e9870f0e9a0f2426282531422133c0a18280821b04340ad8847123a20fa0adc00f001a0bdc14b815a8003159c61280c10ace30945598505018e00020adc0610bf200340078287002a11c4018856718321e943a687a30e1e1e6c0aa865502c624743eb83d302b62d920b1c0610bf200340078287002a11c4018856718321e943a687a30e1e1e6c0aa86550c2a1f9417183d302b7094c2d5858902b60cfc306816317b9056e18783e505de021c0888280821b043403040db89ee1664298406180c2036c099c8f9023b24744074061801e003400a8031015a036c46e880f019223e439b888900c221240d680df8c42291a030c29708d6032445b87e9050e000c504842d0e5e0e143968729009606640da81a50cea243411482210a7a07e4339855b0ad21574126882700c204ca06dc00d001e1112056c00d001e16b2017c83f000621aa007c0150062003c0ad81c9005e02b42b5827b101e19545bd40ad806206cc00a891d0ad602b423580c9162d02b631888dc805f003c06f802f05d20dea017c95302b6003c01881b3007200bc00a856b04f6125446086c904c209e4124824700ce068c444825b052e08bc118822d0db21b7c55f866f121a066c282803f0b8a063c08e882701b607940a586b5015a196a06fc1c912a600340ad800f005e0054018891d0bd210ac17d8889052e072c174830110d60cbc20683390a56037c16f84b704320e2c21941cb852e254c0d98039087e1b6437086df039a248c365890d1412229c3eb856b04f6063c06e850504f2067c123825501b61714252811c8393003c0ad81c911f20054018857504f619540f541c9901a00bc006895302b6003c0fd8031002a0724623832f067201d40c08101051e01ec17d8889052e0c0446d86dd0c560e2c25b41c9801e00c413d856b12a61f94459815b0366005424a877d0d9209e40d18889052e0474187860f0b1226720d1c2fb0019063e2b581b314b21b7c48685050b8a19bc0cd81d715d209ec56b86d9052a1254364824900ce098413c86f511820474413830f06261844151849d08be112a0adc00d070e00c400a800f05c2063c2b5827b02b6203a0c7c2e1001e00c4017800d002a063c48e82f9111215ac13d81a302b719542fc815a834709ec2b588dd080a10b45cd83d305d21df42d788750b120cbc125840d0c1a01ec164418f801a063c1c34109896e1c6c084418f85c223e40188575001e00542fc827b0caa056e1e98a12827b02a4225400f801e056c007813d005e1fbc01881b3005e005445987e511f216942ba8295127619543d387a10f461b8c3ad870f0576031c06081eb07a62acc28282750b5600062748000827b003c09e815b908e1fcc00a891d07a104f601787ef001e23e401885a5005e003400a813d07a619541c38295036615d462582bb0fca22cc2fc890316ca2af43cd87a104ea09f40aa875b0b2a2acc282835d0b2e13a43bb80cd0c4e045c18981be827b23e4086c0150017002c018400f805e003c3e5880d001f00341bb800d05c200bc00a8031052e068c08680030fde003c439410d908e2474180883e801f0afc14b80310ad600bc0068953036600543f788b30fca043446d83d3042e003c0c086fb0c22183c0808081093a162419f813d04e616bc3bc8785039a1b8c36786710576091c12480c7045e08b4032815a801f00bc006833307ca03940bd805b043e17ec007822103d214a453b80b70efd003e10f802f0396003c0c787890816072210fc00501b21e2210bc00d11b6254c136804907ca060403a86110202020436e833f02ba1adc08585d3042e087c29941a388560052086c0310602005201bc39d0ece2f6a017c031006e003400a802f021a281c3ad87a11276203a086c56b140e1d6c3d082f91112203c32a8902805f00dc00a803105c220342f584250106281c3af871118f61fdc01c84e5140e1d5c3b18be10ec21b8c0d982950576031c060836f05b2283c5ed802f05e900de00a8031006e07ec0868a0704f6150c3ad877d0bd20b8a086c031006e07ec006801512a62cec2b58a0704f61c041e9875b10e61df41c64037802a00c4503875f0eb6248c3d080371276043447c8a0905250436167800d006e00c4503875b0ebe1c443ab803900060bec4448865006a0e7406480c1021a0a9c2d2410d806213943b18be10062139400a842b06de0a6416c81a30e3100de0188a070eb61e842b5800d002a0b841468003006e169443a891d001621aa01bc175140e1d6c3be87a10ad600dc086891d11ba195439f890304e62224194833e821b281c3af87110eb61df40868c7b007213943ab876317c20942086c175084a043402d83e5067e09cc10f85ef05c71cfc47c40378072139450387570ec62f843ad87a10ad60e8c47c88b7006d0b86183800c859f2cec423425180720c1c47c82f90aea2e2420788890eae1d6c2fc87a11206188c26182508593177425b42a7923a21aa146c847109224741d1883e84db000c0bd826a821b05d4212810d017e00d41c342518ec6283c0e6815509ca0dbc017829d05b20b1c1618421084617041f584c105da21ec1ae82d683eb01a41e683a683d72dec47c41c989f217620a0c0d5019e1cf209fc29504a21aa40a0813f059d064e2e98844826f2e0438c4015801a04dc00a80310392)))) (q (q (ReplayFast.packedGroup 6 0x600080df114e22cc48e87fc8003037c007800d003e300c00f80df001e00c401f800b035a000432987d7001a01642f9847119021a9425e82250b8a139c2748737018e030444480d10e3e128c4138696801f007c0068445000201040188035035a016406f803f01fa194c2b38471001e13fa01ac05d006a00fa02ec001001a086c48e805d0fe5010606f804110d6000400f803f00160ba40188653001a1cdc12d88591111010606f8115001a007c0498041088a0472020c0410127000402c803f0ca2275c3cd87a901262a74444411f809e0df202ec1ef0a7a017402485330a6a13dc2d0411590d621cc48e87f681fb04cc46e40df803e01640648031007e0fd400581ad001a1cdc06f8888807f00fc07e8805007e03f41de88da81fb03f4019801f0002003401885f30ace16b40648477076103f61de800d003e12443f288b300620164049888906b210a420a4093803e023639b800c807f003400f85ad011a24740bf8431007e007c049849081a315cc09b4093800217cc00f8039123a1f9445989b10062193c5898567097612f4185879b0f42171c2748c4702aa1ea40b18737005a031c06088890136197c55d8637010e0eda046c75d1019018607386d6807f00fc030891d108d021606880ef069d01863f9803f807e0ef444f803f077a007c000803107ee00e42228c3f11661f942d288f9052a17cc32784bb0f361e840aa87a90eb6018444483150f1a2aec35083050226045412e8395026e1414063871e80c3007c39b403f803e00fc0068445101d00fe00f80010062159c327800d00c200e44068737058221943f789030b1e0c94620879b0f4600fc12781550f521c3c31b809280c31d7410d4059803e0cd2005c00100b219442f9801f001a00c42b3800b0fae0f4c2d689d708e22af45b287a50b2616143a68aa480b3007c0068059088a212202cc0350fde010647c801f023d00be069833e803f00040068041010a00bc01880590c9e17cc13d81a90ad625fc0308347137e2bcc4ec875d0f421af43ad85950aa60de43eb886b0416007c0e78802810b00bc02c80010c9e17cc619406185d2224a02cc0590772010202cc0590082018448e837b101d0186020802f04f600c40008653007206a42b583d3186216a43eb87790f0a1dec3be8783039a1ea436787590e9a058c48982490a0a16fc2e284a30b7626a45ac8c27011a04bc25286a880b300bc17480010ca600c40d4856b07a616a424a877c806b1ebc000402f8082000401880350be6193c017875d03662f4c0cf8800805f01040188001006a17cc0d9864f17a615ac017891d00b20f4c4bf8abd09c616243fb82130fe50166018856b0366000432789bf0f421d6c28487b7027900be01a80010c9e17cc006803100b2067c017880480b300c42b581b30002193c4df87a10eb614242f9819f0fae04f201ac03500b21d7402040598002010401a891d00620f4c4d587ca806b01040188059006a237442485530fde1d5c3b18060806b010401882e1077a2e8401a87ef056220fa01ac031001a00d41bb405980b20104000803105c20f4c4d587ef107e154c4b78a0880c300044f9803080b300c400083d3135603f4020c13b000200c4020827b05a607ec327897f178e138c2c484a0808306d409d88470b4a0004327803103361f94459800d0ad620340d982950862312c4df8bdf0f361e8405f81550f521d6c015834f0a160d441aa835d027210643c5806108f6121444487d9001a02ec04280590082208c39e85d7047205620dac13b0b4a1f94459813d87a6000432785f3006215ac0d9897f052a26fc6258b650b8a139c274879b0f422f7c13a827d0f521d6c381850b06aa0d7445c86290cb6117409e413b800200340cd88f9036a0c1c21a813b03f61f94459803302fe10c426b84b105f6127444481c910e60b4425c41c9806206a42b5800103460dd20dac0310ad60f4c09d827b0002194c2da877b0eb21de40fd85470352310c28284e30b7e1714251842b06d904ee0cd88f90fca22cc000800d006215ac2d2813b03660c1c4068435001a0a540bf843105f6134c26b8889093a068c15d80bf11a5068e18a85ff0bbe1b6436f81550f521b2c19684dd0c7a169c124413b800216943f288b3006215ac0d981a30276142c2828ab306aa0d742df85c509d2128c21581b508be1c7c33182b70ce106d62158001094600c40d985df0ad606942dd87450e92073424a82c5083d04ee2d280010bbe1f9445987570ebe1d6c3d4874d0efa10ac09d41a58ca60f844d441a385c223e20cdc19b0062236c00085f30c9e067e0d98af6833700c446d88f905620b820c7c82705dd058e4828c8c82b709bc2d0413788f20d546448622821b17fc3ee4061853a0c543c6806109bd02b616b878c80c3153433440158b2e16aa007c91f0eb2186a000c10d00620184007800d002a00e40d680010f6e19542b385ad08e21a9431282250e3a1d343d080c10eb62acc61c819f026d000601881ad00c2003c0068015015a11c42b3865507f618944f387a10ef61d6c5d88b5d0a0a16fc0ad891d0e6e1f5c44083d30001056e007800d0e6e056c4444001957a094c000415b8fca00c40308567035a005432a84710c4a1e843ad85050b7e2d745d8861503d60f4c13b80011579050e20682c90c1904360308015015a11c4018800f021a) (q (ReplayFast.packedGroup 6 0x23606c82d080f3096c1408251048101161408397072601e40f481330089022e04d8010808314cc184804080b3005401a80070432096c140816305f60c1c024824f0a6601cc29783dd04de13842cc83e501020abc25a8610808b16841338222806b227c2228014803b22240d38454802b003400a8013003a08641978035086200fc0bf8075067e072c09c81210432004c02c403591f2007400a808b006a086c0228888806b0cbc10c825b054a00d42558227132e03bc078810902b1022e47c8015003a0cbc10c873704b6222432a842b07a616b42388a350f461e94387874d098a127401882c50ab60b242d585dd011500c660782cc805b17e414b865508e228d413f879918fa1e6c3a38021033a03040aa83c9099e197c094816505e60bbc12b83b6802b005444f401f83da09da00ac01d005a007c10c8431002a05fc04d803111f221cc42388890ade311c52c85f90dbe241433787a10f22188c0e784590c72135c26981cb0fb212bc1ed8411010216740c9403184320c34018401f805a005400e800d003e096c10c8431012e12ac0bf832900ea18440c081cb095e07bc04084850a7d00b600a88f910e600b4444865507861e6c3d386e50dc6227c52c8847043200e414a801d019a04742ce8133054e040453b80490472073c10a810301c203b416a8081061e1bea016c01511f221cc00e8197003f12ac12d828102c6007c08e859902660d342ec854b055a072c1c4858701f9007e12d8806802b007400a889f014a0864218825b02fe026c16482c5003e02f40de811514ee09a200ac8f9003a023444f888910e622cc3f283f5005a211c62385ad07a6195414a803908e228d413f879918fa1e9c373870b0ef600840ce80c10dc627ac6108ae30cca1dc435a8707016a02e412583830742005205cc42b070102d601c89eb00a207fc32b409787da1a3c14e80970725029610c843104b60a040b181c1014a0adc17080bb07da1774246847b00da115c03d815307be1362052c25b0502058c0e082ab046a0b8434783488137123423d84d68083096c3f5402d8432096c140816303820a1c170822904460fb42ee805b03da07a42ec83e5010204041c980b9016a12d40b0401d913e029410c83f50fca22cc47c821b0be601040d381c5086202140bf802d08a61cf418783230306222414b864f0ade09ec350875512d202a4095801c80830864052825b046e10c4042817f005a303c04d873d00fa07c40de85630092010211bc8f9046e1e942d6874d05e108de4eb85ac814b22cc0524219845e20320f7c7db052507162f98651057e30cc2d241af84b60a040b183ed069a06cc1284197908e296428686de817b07140de81c104b623641a5821901fa072c2ed85990b02036a05dc43104b6035c17f84170c3a175c2e7834d03de0b8415882fc814b003447c880d04b621cc32780a5086205fc0cb8c47108e0a040b18265137e1e6c3d481af046e162426f8889023a04cc1538a77069a02f430e80bb05b202042cd87d8823b0a0412d825d0276154408e8586846f096c1408163126a1cf453b80bb07b106be0e081ae832f05fc218864f052a00e412d81970ade16e416f89bf108e06643cd87a70502097437286e30276242c08e80bf0b0e1dcc2a88276832f10c432782950b5a065c0cc81bd0c32116410541978c9e0a542f981af108e22a40cb80bf14ee242c0c186d9120a05543d08b6d078a1cdc44483150465065e21887e504b6187416482e101a2072c0cb845905c5065e12d820b16361e7c11b81970a560e3a0d7c25b05020a1c17082230c3a07a453b40a58c9e21cc2f9825b014a311c423828104ca26fc3cd87a9035e033612d8281100d029614a80a503320d8c16f85ac814b193c14a87e504b60fd4173856f0b720b7c4df8847034206c43d387a50502058c12e86e30e9a04ec485811d0b0e154449a873d014a0334178c4710b750b9e32787e50b5a11c4171c0a705ed0b8609d821703950b7e2f9864f0f39046e08d809e853b184c14e400186ca0002132c26500010b6624380008023004400042d385ce0002168c7810001004e009800080bf017c00041c5838a00020e0c1c100010b3e2bf80008593314c000400b80160dfa162c36700010ade28d800085631aac00041bd837a0002155c7d100010a9e64980008547123c000429d85560002149c57700010a3e2918000831b002c0c64007800e000203cc079000106de00581b6851b2f2c00042818a76000213bc8a50001097649e800084b713c4000425590160002128c7cf0001093e49b80008497002c653423990760002117c7c7000108964798000843315ec000405780ae000210bc76d0001084e59f8000841730ec00041f9986e00020f7c3ef000107ae1d9800083cb2d0c0004097812e00020e5cc6b0001072641e800083771a7c00041b5976a00020d9c725000106b61b4800083532c7c000419f801613ba0cdc00b0d4d058e4e78000827b15e4000413b8a2e000209bc50f000104ce0dd8000825f15f4000411d86c2000208ac511000103f6289800081bf145400040d18a320002049c4f500010176279800080b30b4428040418b4214da01fc5dd0b9100d61f6855480630004278853b139e0bfc1a6804903d220ea00fc00109e214644638c6b06060dcc31c400f800214ec0e0828704520fcc19f400b89fa) (ReplayFast.packedGroup 6 0xcaa009cc6314a1003e00f800f002a015c000825b002606cc3ec821305020162009c89f003e0054007847d091a203400386410b3a234426d83cb0b1218ac167855b0c2221cc0268329108e2224174827b077e278a007c89f002a007c00088db11f221cc406801308ee0324007884700fe1b844918008801f05fc007804902e60ca40bf830d001d004e4068015003e0004009801909160cdc3ec85990c7201d432083310092043a00cc013101a21cc14a80150002236c45987e50052211c17485ad0ade069c13d8a590dc21b7c33786cb0f22011c1088249039e075c02780510c721f641cd801900d61a0432f83e7018a038c34381470f2900a600f817f002a0a0402484db00520202024c28102fe096c2578049108217842974081802a007c32086110102136a009c01f101a05fc00a88730bba123423f864109b616241e580990026211c2d6856f04f60efc52c4013803e05fc00a848d08fe136c2ee861107ca027405082811336004c0a0811a80530cdc1d68028810316641f283db0fb100a6000825b04260ea407e401590e622cc3f2801f0002096c44f8029088a0c1c02b8295002a06cc3ec82fb042615244448281062a17fc42382e904f6069c49580dd0db21b7c0e981550cde1b2c177821104c2013c4134015803e227c0148445060e000446d80c910e60a5400388b30fca10f423e82fb0c5622242ad83e3085209c403c80150db21c8c15d840303320d4411282e9108d005618a85df02aa00540864079862a10a41f180c906d61e5436c86e101ce05544918aaf015900a647c85f30002236c43988b30fca0a54014884705d2020444483150c9e16e40c28a4d014e1b940aa818708c201e2040c8470002236c44f88730e6e2964370892305f211dc064800880f311cc4d68905028a1be2014c8f90be6227c439800111b622cc3f2864f010222244068079062a193c0fd82950be6177c014856f07862684350879b0f4e111c0a486e502aa1ea4371878d05420c141f482bb03621974055829f176e066c35c81888103193c2f9889f05f201e6000806d91b603246114059814a18e4296859901b606441694057800e04bc24d404d800e000412d8281049e0bec02c83e5009a084c09e82af08fa123402b839307e221a41474059800e184403a848d055d013609981ac808f074c0ce8208806b0d6c08f40298502000412d8287038203e40f5401f806a21cc00088db11660a5421683d3003e211c174804d08d6032444f8445034e09ec15c86bf159a1b9c35e874704221da40a78165098d007e44f80350002236c4398295009a011c00f828104b62034080843700b20874014819903d5018e183889e808f011c44485ff10e60c5400088db009a11ac0d2404d913e0c1c01a40158f1a0a841188014808f112401ac035113d010632a81aa806b00d4423800111b623e4234887305d201040d38408808323e401a884710e60ba400088db08d2195402640358002236c47c8047101a018c02087a10e4e1e5c47c80470002236c406806300821e943a6856f0f461c3c216865508d20f4c262849d00da01e40678035028101e6140828d003e04040008049086e08e4135810703d20204076873c80db09cc19e84670b61018e00f8101001d01362d680c9085a2e9a023c873052a0a0400088db11f2096c02389d701921e9c3d086e30e4e0aec0cc842d185a0d4409d404791f217cc32882950072000446d846911661f942d68a6f0f361e843d281550f521c9c3a6842d116a024402382f911120c5408c82a105de19741f4835b0362018c0264059800e02dc199815d0c2101160a7831309f62d6200fc59d003d01062b783a2806b07a40e44015833e10ea009c281051a13240e440018432247400a8007008202340d987d500820004009889e800300540208035000e012404681b307a610ac01c825b113e194c2518045111217fc02c845900021b744a681a501a216241878c87012d016600a8007008202340d9862a808b0bec00a4041802a086412d8041086201b410c8015008210d421881f9119e00d443988b30fca001c44f87d502fe0c1c00882fb0ab6135c0ca80491112127405f8045108e069c17481a31555010600a8007011201040d980590092029436e862a80b300540d98035000e096c14081af04ba095414782a703960ab42cc80790ab10106044801507a621cc01a800707da012402c88470082069c174827b17220fb400a80070432096c2ad813713a202fc53b82bd06121b7c29b870f17ad01660448059113d022600a83d3006a21cc45987e5113e194c05a8307017a211c13d80b90fc216d42c6857106ee128c17486530bfe0c5454e8089034a1ed40e9845f017502f600a889f03660c1c329829511661f9401a828104aa072c2a482fb094610ac44485ff062a2a740d287b50f6611bc378874d07aa070a05ac0150ca6227c1e9887311661f9401a843d094602d442382e904f602e43f085b50b1a15c418382fb11122a7404487b503a602ee3718663155502e613d82e9034e10ac25187790f0a1e0c37281cd0f521b043a6867102ee05a43c840b580920e5c11c815b0199025e2ac81f30a6d004e00a808d002600d40038339096e055c03d8340811b001c10c83ed09021f9c14782a9011a0e4a036c0110136123404b816f00da057a052c25b027a0c0a020c25b0081))) (q (ReplayFast.packedGroup 6 0xdbc21583d301021c245b1800b0cf6014a040c001039a0b2c0ef81dd058e0d0a02ec0c700b901fe000836f006e10ac1e987110e3a2d8c14c8a450036014c0c686790cfa15c4336807508a209d4116859103be1a5403bc7790b5d01be000836f0856117c23784bf08761c14005870900d707343b1841d084617145fb406380020bec444844500720dbc01b842b0b4a0c1c14b83d3008a018c37686f70f061b840008039006e0a5c45987e5084e0ad406380c10342197c32d81b900d6059c263849d093e183433185890ae216ba035c0010cda01d407d406380020bec444844506de10ac2d28307000e0f4c45987e50e222d8c14c801b00b2059c2db84c680b30004029867d0cda01d41db80fb04ea08b42c881df0d261baa022c00106de10ac45987e508be11bc21d870500161c4c3718391084e0684331402180021694423801d00920c1c17d8889052e1114406803911661f94022842b06de00841fa8797086e1ca4393892304da1c3c3a483e500c601ba010c00105f62224222836f006e10ac2d2821b108e0c1c1e988b30fca236c01087450e921d2c0e6870d0e1e29145b182990b66006c0c685710bda0162010c001088a0dbc01b842b07a600843c185b300c601bc187833307ca039402d817b043e01d403584c516220e6c1ee8073014501d6074815080c7001c031406f80020f4c3c185b3006e01bc2c4860d093a13145ac845f08de0594330406f80021e0c37b876b006e148429385ab0b7e0b0c2b881c280d7117c2378660808b10ac000801d060e0bec4448297088a00e411d83f506de00dc02287450ea21d240e686e30e1a291421382b5053202fc063819906a206344e881e507361f62022c0010b4a0a5c00383d3007222cc3f280210dda1e0c37080450b66109c15a80c70182068432f83b700c717b44c683c8804300041b7803707a61c4438e8b630532291400d818d08de23fc1e4816500a619e433e84510cda09d411685910b66077c12f8784803b0f4c02488f90caa0084238801d12762de4031401d800223e40108471003a19541e988b30fca01ac174842b0e6e222414b8a350bf21e6c3d387a30f4a0554371870f0e9a2dbc26783c902ca01dc1db86fd06420bbc08981291842291a035c02111f2195439b8889146a018e3cd87a10f461e943b1870d0e4e1c3c3a6842b000211c432a83d300721f9426784c5079205943cb836f16c60a6424f8bdb00360634029856d0cf2094c228402191f219541e985ad00422bcc17c8c828043000447c85ad0ade19541e980390b4a0be444483c30bf21e6c3d2802f142607343a685910b1609f4215800111661f941da845d08da1984588836f01d2108a00ec8f907a622cc3f2801d08e200842d2842b008200b417b402191f20074238865507a622cc3f28063004224ec2b784090f361e9c3d28a110362068437286e30e9a09d413e84270182196c26a8165029e132a031c00111f219541e988b30fca076c13f86e70d7a1dec1cc8a6b041e2dbc0a5831f085600b2010c00108e200e445987e50e6e222451a879918fa1e6c01080c10ec606dc1b78344803b23e432a8063043616b417c801c80cf000418885911605018e439829511f219541e9803911661f942d6856f05f222241e185f908aa1e6c3d387a30f4a284c0d881a10dca0554371870f0e9a09f4121890b192a0bb4054813f028e178a02ec1b1148d016602986790cfa1144074854e809b127420d40498f5e0002023c001039a1d8c2f385c508b500c604981bd01bd00be2b78abc803f05b4017401582fe000c1978121007e125c39b828305121404079801480332f04000400f8b9a175402e81d4800308bc00040058aa2084a000c89f0032001400f800f0436000403188db019209ec0d3800711661f9417d888902e20a5c52386d90dbe055436580310c56156c0d9895504f210f403383bb06321332018c00f043600640d38001000a018c46d80c905f6222452386e1124600a622c8008803f227c007821b0032069c002800111b622cc3f2827b05f6222414b801f019211ac52386d90dc21b7c216815512461b2c3018a1d0186100420382610b8a0d6c16b8247048a0bcc2b080650222209c34281d10d21007e18380048033227c2228005913e007c47c8019001e086c0fd800111b6203400280c90242005e2f9864f1845001647c8019001e086c0d380390002236c3f28005061e0c8c253832f1112021c2f982970ade09ec3278b7315e625e43aa89690f360f3c2c980cb02aa1ea431b867e800b007c47c8019101a05fc007821b034e00e400081fb11b622cc3f28031000a005c06a8029007e125c17c807501a61f64092848b00de027a014c27b0ade10a42f9864f16e625a45798ac90f360f3c1eb85930b1a07343d4867f14f2299c0a5863a803f003c10d88f90032000446d84690081006644f801911f200e4000800f0436236c45987e5101a1cdc44482970bf216b40648477003e0c3c253832f010e193c4bd879b0f4e05543d486e304b218dc1778a47076e044c610401f801e1cdc44485f902fe000446d8031000a308c327833f007e140400ac1230029006644f880d0002236c21688f908d2003c10d88b30fca1cdc44485f900320cbc2d680310192005c32a8bc518fa2a2c6228a15040606743bd83e70aca22aa00cc8f900020a4446d401581e2) (q (ReplayFast.packedGroup 6 0x19542d682f905820f0c3d1870f06be002e005800280230d7c000842b107e0f4c2348206801f1fcc00e87f6800b000c0028049077900160018049000a00cc007800b83521fca002c049000a16b45d08033002e2012002c00300921d72001c00100161f944598039002220340bf8013057e086c1978003067e1514139800506de23e400a85ad05f200640d3856f1112236c01b84290046291c61286d908c211cc01740238bf2069c06580c500421b143cd8249048e188c1d2846105ad0086000842906de00e40e6818b14a200f45cb401380022034008803911661f940058873052a0084011802911b603241b783e3085200ac47c82fb111200dc01886d90e460aec02e8009073e06842318635104e1ef43a080e700261a0c398403180020dbc2148039006e00c41f180c9039a1d8c0468a51172e16242c880e9058e127430681e70a4a0f9439684ed010e1b8c02e806080630f8c064829500720dac51c86d908c611d4017c1cd1186004a015c00108520f8c1b7856f08ee010c1388a1716621cc42fa85f703c22942014c001004621cc0bf8431003a211c14280b1021602bc07b83aa8047008443982950072111447c802311b6032423b83e3085200244ba87230e4e1d8c04687a10e6e22242fc892d0b46285a011c00110e60a540bf83f50862026c164802303f6311c0ed85450062071c0da81cb042e066415a86d90dbe1b9433783990d320832011c17f108e02c414382da80430004439829502fe00e445987e5060e23e42d6856f0032236c1b783e308520074423828505f222242fc80370042285c23084730c6a1d0400987390e621cd437186ef12121ab436a870f148e100c0cc823f01ce1a0c08b8023039e077c28f82210cc209cc1e0402380020b54590830f0b12124c420401380262d3a010c00108520f8c1b78039017e032c062810301c2294436887310e6a13b448f86d31486188c33c83fd011d00764a38000803305fc0114011800222cc3f2800b101a006410d858f003a069c010830705f6222414b801111b6032452386d90dc224141b783e3085205543888923073a15040238035073e18bc3344011800e10c421a801104160fb41514021801e23e200ec001000615142c7821b0072111439b88f91112193c00e808506de008405f8a770062156c4818ac903fa1d52010c4310c3a00ac164805f00aa00c439e401d8002193c2f9858f043622cc3f288db06de0f8c2148a91137a15045b884ad0f362db41e38661062e076449f40198002002c40688730032251c000800b101a05fc43980210032007447c80570b1e00e442382fb111217fc18a802f11b6032401f804507be0eac24e863d0f5a134c4848028808b0a2c02282dc807f000406483150bfe163c14a803911661f94212836f07c603ac01b84a9007e013c36c872300ba291c1cf81a10cd21ef441386f501ce1a2a027c7630119011603e807b067500fe1f180c9052a28e423a8078805f015c0bf8431086a02c41ef84d2803b00042c787e50be6193c1fc856f005e1e6c56483d7079e1ea413a8a25063a05ac03680010fca193c2f983f90f361ea45128667063a00e42c786330f4e19d43d08295116610c400e8459090a11ec3ec85491572110c22386af026213b40638b3c80330004010887311661f9422288f90c9e0064623827f0eca0dbc3594019888a23e43278295007e236c23b8a6f0f361ea439b8019111100fe000884703820a1c22288f90c9e17cc2c788b308621cdc444831509be1ed43d686ef0de2247c3c68b6d16e631a41e2822b0ab607e4105824d030606ec119807103be2c8c0be4021800221cc18388f90b5a0a6c1c3400f918a0002002c00102fe125c01f800700ae0084206800f000a1472011c43101ae105c29c40218862022a00ec0010b1e17cc2b7802f16e60f2c3cd84d90f522ad2005c0490fca22cc1e9880d003a001c22282fb11120a5c183800b03f609ec0d3842b043a236c00d8873065e0ce4206801f093a12dc2c48609008e156c03b401b80020dbc0d3829705d2076c45680670f22275402780510d76062c030400b80020074024830705f6222414b880d0072211c2d2802108560dbc00583f517ea1e5c4da84370e461274136876307ca119c046400b80020bec444844500720dbc01b842b0b4a086c423830707a622cc3f288db004601bc005808702ce0f9400d84c700d61d1200dc00104fa00e41b78037052e0f4c24e849f0c1a162400d876b0dee1e0c37085210a4e16bc2df84ed058615c402e818e803700040b3806504fa0f4c3518711012a04d414c801b056606342b8824912ce16ba005c00100720f4c1b7803700de10ac03a807f00161dac3c186cd073601a42b883dd011201141ab805306660f94072805b02f6028c10f8072808b00042b882990e1a07d2011c00111b60bec444844500720dbc01b842b0b4a0c1c14b83d311661f94022809100c61d143a88749039a1b8c33a86cf0e1a29145b1829906a2008c02c818d04fa01940b3839b0ae2092409a8199017e07944e887d88123000401c842b06de01d414b830f07ca021c03f86ed0dc203ec0638c4c80eb0c4c03a4053800200e422883b70cf2014c5b18709039a02342c485a70c1a092424e81a10ce2197a046c00106de1e3c3004089800209d42c885ae8017000401c807f0dc20dbc01b805d0002) (ReplayFast.packedGroup 5 0x340018007077a00cc0008003000a002c2f584250022001c1de875d17420cbc01c836f100a11dc0a680088017000c00383bd0066000400181a9000e0ef400880390fe60dbc3fe87b70fee007417481db0e6e0b0400586d90dbe1b6c37287630cde078c1cc8525041e039c276866d0cbe3084609400b80020dbc14a82e900ce17e40ed801d0072242c64c8715018e03040ce8ae30016083c35d86bd02aa1d8c48f827f17b6149c29285a3025a182a005c00109aa19b4030811103c62aa437981be800f0044002800b0026003c00383270619003e0008005001e0cbc00181a9002a004c00f85eb0672103425b83970b3e1474137833f01fe0b92009c0010006004400a891d002617ac212800b088a1cdc46e82c10f2e0dbc14b84eb0e520874369820513c10056007800b0106203a009c00100060014007800b002206a4424800706de0ce424e89b5107e24743f9400f800200440018005001e004c48e842b002a069c00b886b06de08744da804d10c9005e00082e903b61e4435d86bd0dca1b1c36d855704c22aac063836f059500560018013123a10ac007800b0022111439b887511ba0b0417480c908d6157a009c00f0016000c40784450ffa1edc3fb83d30856006c227400f8002002c0088003000a06a401c8849106a001c1b7842b052a1fcc48e883f0f2e2fd44da8723020a013a005c0010022000c00284710caa003c19785eb084a004c00080030016247400780110caa00140d4883f06de03244da8c23093a17c419c400b8002000c002800f0bd6109419780110caa11c4005801387a6010439b82c1146a17e43cd80270c7d003e0018655002211c40d48039001e2474215801307a6010439b82c110ca28d42fc879b0f422afc3868727007600b4174879710d5004e000842b08e200e43df8835107e0f4c1b78295019202cc10e8a2f0f2e21fc5298747004a17d4391835307920202007c003002219540d480390fe6003c39b82c110ca28d42fc879b157e0f4c3db87f708560ba40164011800606a42d68011077a003c000800300220ef40bc85ad000a06a4197849701a60bac131823d03ee03d40934011800216b400180050352004400981a707a6005448e817508560be41608297002e0afc1978307003e1fa445b88dd0032278c15d80bf00421c245b1804b0402040c0708b210b12050a00cc00107c600e436c86e10db607340108923172e0e7c1ff401780060be4160842b00220f4c00985ad060e1fa445b801b10e900560088307101d004e00181a9156d00462d680030352195417c82c107861e8c3878013123a05d400840138006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h26 h32 h36 h43 h52 h56 h58 h60 h92 h94 h100 h107 h122 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3949 u12 12),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z978,(R Z2140 u58 58),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z328 71),Z4056,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1203 u32 32),Z2361,Z3375⟩,⟨Z581,(R u94 Z1536 94),Z2551,Z3620⟩,⟨Z804,(R (R u36 Z1844 36) u52 52),Z2798,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3969,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1017 u92 92),(R u43 Z2194 43),(R Z3182 u30 30)⟩,⟨⟨(R u71 Z370 71),(R Z4077 u32 32),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1253 57),Z2385,Z3449⟩,⟨(R Z647 u69 69),(R Z1578 u32 32),(R Z2615 u52 52),Z3674⟩,⟨(R u26 Z869 26),(R u37 Z1911 37),(R Z2856 u120 120),Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3992,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1076,(R u37 Z2285 37),Z3253⟩,⟨⟨(R u26 Z446 26),Z4115,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1344,Z2443,Z3515⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1666 1) 37),(R (R Z2694 u100 100) u120 120),Z3754⟩,⟨Z903,(R u37 (R u7 Z1974 7) 37),(R u57 Z2924 57),Z3900⟩⟩,⟨⟨⟨Z247,Z4015,Z247,Z247⟩,(R u71 Z1158 71),Z2335,Z3324⟩,⟨⟨Z493,Z4147,Z493,Z493⟩,(R (R Z1390 u92 92) u123 123),(R Z2487 u128 128),Z3569⟩,⟨Z754,Z1755,(R u56 Z2757 56),Z3783⟩,⟨Z938,Z2064,(R u57 (R u43 Z3013 43) 57),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3954 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z992 u52 52),Z2144,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z335 7),(R Z4062 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1222,Z2368,Z3386⟩,⟨(R Z596 u92 92),(R u94 Z1546 94),(R Z2566 u58 58),Z3652⟩,⟨(R u1 Z823 1),(R u101 Z1890 101),Z2806,Z3835⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3974,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1022 u92 92),(R u43 (R u36 Z2225 36) 43),(R u94 Z3194 94)⟩,⟨⟨(R u1 Z392 1),Z4086,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1277 121),(R u43 Z2394 43),Z3469⟩,⟨Z653,Z1583,Z2624,Z3712⟩,⟨Z877,(R u101 Z1932 101),(R u56 Z2874 56),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3997,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1102 u30 30),(R u37 Z2294 37),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u26 Z459 26),Z4123,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1355,Z2458,Z3530⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1692 65) 101),Z2700,Z3760⟩,⟨(R Z912 u90 90),(R u101 (R u71 Z2000 71) 101),(R u57 Z2928 57),Z3907⟩⟩,⟨⟨⟨Z267,Z4040,Z267,Z267⟩,(R u71 Z1167 71),Z2341,Z3331⟩,⟨⟨(R u43 Z512 43),Z4152,(R u43 Z512 43),(R u43 Z512 43)⟩,(R u26 Z1396 26),(R u57 Z2497 57),Z3575⟩,⟨(R (R Z779 u12 12) u32 32),(R Z1760 u100 100),(R u56 Z2765 56),Z3789⟩,⟨Z947,(R u57 (R u43 Z2076 43) 57),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3959 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z996 u52 52),(R Z2164 u122 122),(R u121 Z3144 121)⟩,⟨⟨(R u7 Z343 7),(R Z4066 u32 32),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1234 u120 120),Z2374,Z3401⟩,⟨Z602,Z1564,Z2583,Z3658⟩,⟨(R u65 Z849 65),(R u101 Z1896 101),(R u56 Z2813 56),Z3841⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3979,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1032,Z2262,Z3231⟩,⟨⟨(R u65 Z418 65),Z4092,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u26 Z1291 26),Z2411,Z3483⟩,⟨(R Z675 u30 30),Z1588,(R Z2642 u123 123),Z3718⟩,⟨(R u26 Z881 26),(R u101 Z1936 101),(R u56 Z2883 56),Z3884⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4002 u32 32),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u7 Z1137 7),(R u101 Z2316 101),Z3267⟩,⟨⟨Z470,Z4129,Z470,Z470⟩,Z1365,Z2466,Z3536⟩,⟨Z728,Z1712,(R u101 Z2729 101),Z3764⟩,⟨Z918,(R u56 Z2025 56),(R u121 Z2941 121),Z3914⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4045,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1175 71),Z2345,Z3336⟩,⟨⟨Z525,Z4157,Z525,Z525⟩,(R Z1471 u30 30),(R u121 Z2516 121),Z3589⟩,⟨Z794,(R (R Z1813 u100 100) u107 107),(R u56 Z2769 56),Z3821⟩,⟨Z958,(R u121 Z2109 121),Z3105,(R Z3939 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3964,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1003,(R Z2169 u122 122),Z3172⟩,⟨⟨(R u71 Z364 71),(R Z4072 u32 32),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2378,Z3412⟩,⟨(R Z621 u5 5),Z1569,(R Z2592 u122 122),Z3665⟩,⟨Z864,(R u101 (R Z1904 u69 69) 101),Z2843,Z3868⟩⟩,⟨⟨⟨Z87,(R Z3984 u32 32),Z87,Z87⟩,Z1067,(R (R Z2271 u100 100) u107 107),Z3235⟩,⟨⟨(R u65 Z430 65),Z4100,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R u26 Z1312 26) u58 58),(R Z2434 u107 107),Z3506⟩,⟨(R u94 Z698 94),Z1598,Z2675,Z3724⟩,⟨Z891,Z1958,(R u57 Z2920 57),(R Z3896 u12 12)⟩⟩,⟨⟨⟨Z181,Z4010,Z181,Z181⟩,(R u7 Z1145 7),Z2329,Z3318⟩,⟨⟨Z481,Z4135,Z481,Z481⟩,Z1379,Z2483,Z3563⟩,⟨(R u71 Z742 71),(R u36 Z1726 36),Z2748,Z3776⟩,⟨Z924,(R u56 Z2031 56),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3922⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4050 u32 32),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1194,Z2349,Z3351⟩,⟨⟨Z573,(R Z4165 u60 60),Z573,Z573⟩,(R u94 Z1529 94),(R u121 Z2529 121),Z3596⟩,⟨Z800,(R u36 Z1831 36),Z2784,Z3826⟩,⟨Z969,Z2126,(R u57 Z3112 57),(R Z3944 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3950 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,(R Z2141 u58 58),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z330 71),Z4058,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1210,Z2365,Z3382⟩,⟨(R Z593 u92 92),(R u94 Z1540 94),(R (R Z2562 u52 52) u58 58),Z3633⟩,⟨Z811,(R u37 Z1876 37),Z2799,Z3831⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3970,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1018 u92 92),(R u43 Z2195 43),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z386,(R Z4078 u32 32),Z386,Z386⟩,(R u57 Z1254 57),(R u43 Z2388 43),Z3456⟩,⟨(R Z650 u69 69),Z1580,(R Z2616 u52 52),Z3707⟩,⟨Z871,(R u37 Z1912 37),(R u56 Z2861 56),Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3993,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1077,(R u37 Z2287 37),Z3257⟩,⟨⟨Z447,Z4118,Z447,Z447⟩,Z1346,Z2447,Z3524⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1672 1) 37),(R (R Z2696 u100 100) u120 120),Z3756⟩,⟨Z906,(R u101 (R u71 Z1988 71) 101),(R u57 Z2925 57),Z3901⟩⟩,⟨⟨⟨Z259,Z4016,Z259,Z259⟩,(R u71 Z1161 71),Z2336,Z3325⟩,⟨⟨Z505,Z4148,Z505,Z505⟩,(R (R Z1391 u92 92) u123 123),Z2488,Z3570⟩,⟨Z758,Z1757,Z2758,Z3784⟩,⟨Z940,(R u57 (R u43 Z2067 43) 57),(R u57 Z3014 57),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3955 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z993 u52 52),Z2147,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z336 7),Z4063,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1225,Z2369,Z3388⟩,⟨(R Z597 u92 92),(R u94 (R Z1547 u90 90) 94),(R (R Z2567 u52 52) u58 58),Z3653⟩,⟨Z833,(R u101 Z1891 101),(R u56 Z2807 56),Z3837⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3975,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1023,(R u43 (R u36 Z2228 36) 43),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4089,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1279 121),(R u43 Z2395 43),Z3472⟩,⟨Z657,Z1584,Z2627,Z3713⟩,⟨(R u26 Z878 26),(R u101 Z1933 101),(R u56 (R Z2880 u52 52) 56),Z3881⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,(R u94 Z1122 94),Z2299,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u26 Z460 26),(R Z4126 u60 60),(R u26 Z460 26),(R u26 Z460 26)⟩,Z1362,Z2459,Z3531⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1698 65) 101),(R u37 Z2710 37),Z3761⟩,⟨(R Z915 u90 90),Z2011,(R (R u57 Z2929 57) u58 58),Z3908⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4041,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1171 71),Z2342,Z3333⟩,⟨⟨(R Z514 u12 12),Z4153,(R Z514 u12 12),(R Z514 u12 12)⟩,(R Z1468 u30 30),(R u57 Z2499 57),Z3577⟩,⟨(R (R Z783 u12 12) u32 32),(R Z1761 u100 100),(R u56 Z2766 56),Z3791⟩,⟨Z948,(R u57 (R u43 Z2080 43) 57),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3960,(R u65 Z33 65),(R u65 Z33 65)⟩,Z997,(R Z2166 u122 122),(R u121 Z3150 121)⟩,⟨⟨(R u7 Z344 7),(R Z4068 u32 32),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1235,Z2375,Z3403⟩,⟨Z605,Z1565,(R Z2588 u122 122),Z3660⟩,⟨(R u65 Z851 65),(R u101 Z1898 101),(R u56 Z2815 56),Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3980,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1046 u5 5),Z2265,Z3232⟩,⟨⟨(R u65 Z424 65),(R Z4097 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u26 Z1302 26),Z2418,Z3488⟩,⟨(R Z677 u30 30),Z1589,(R Z2644 u123 123),Z3719⟩,⟨(R u26 Z882 26),(R u101 Z1937 101),(R u56 (R Z2884 u52 52) 56),Z3885⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4003,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u7 Z1139 7),(R u101 Z2317 101),(R u56 Z3272 56)⟩,⟨⟨Z473,Z4131,Z473,Z473⟩,Z1366,Z2468,Z3540⟩,⟨(R u71 Z733 71),(R u36 Z1723 36),(R u101 Z2738 101),Z3769⟩,⟨Z919,(R u56 (R u36 Z2028 36) 56),(R u121 Z2942 121),Z3918⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4047 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1182,Z2346,Z3337⟩,⟨⟨Z531,(R Z4159 u60 60),Z531,Z531⟩,(R Z1472 u30 30),(R u121 Z2519 121),Z3591⟩,⟨Z795,(R Z1814 u100 100),Z2770,Z3823⟩,⟨Z961,(R Z2112 u107 107),(R u57 Z3106 57),(R Z3940 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3965 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1009,(R u43 Z2187 43),(R Z3179 u58 58)⟩,⟨⟨(R u71 Z366 71),(R Z4073 u32 32),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 (R u26 Z1245 26) 57),Z2381,Z3424⟩,⟨Z632,Z1571,(R Z2593 u122 122),Z3666⟩,⟨Z865,Z1905,Z2845,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3986,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1070 u69 69),(R (R Z2273 u100 100) u107 107),Z3236⟩,⟨⟨(R u65 Z431 65),Z4101,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2435,Z3508⟩,⟨Z700,Z1605,Z2677,Z3733⟩,⟨Z894,(R u37 (R u7 Z1962 7) 37),(R u57 Z2921 57),Z3897⟩⟩,⟨⟨⟨Z184,Z4011,Z184,Z184⟩,(R u7 Z1148 7),Z2330,Z3319⟩,⟨⟨Z484,(R Z4137 u60 60),Z484,Z484⟩,Z1381,(R Z2484 u128 128),Z3564⟩,⟨(R u71 Z748 71),(R u36 Z1727 36),Z2753,Z3778⟩,⟨Z926,Z2052,(R u57 Z3010 57),Z3925⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4051,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u56 Z1195 56),Z2356,Z3352⟩,⟨⟨Z576,(R Z4166 u60 60),Z576,Z576⟩,(R u94 Z1530 94),(R u121 Z2532 121),Z3610⟩,⟨Z801,(R (R u36 Z1839 36) u52 52),Z2786,Z3827⟩,⟨Z970,Z2130,(R u57 Z3116 57),(R (R Z3945 u12 12) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3951 u12 12),(R u65 Z21 65),(R u65 Z21 65)⟩,Z984,(R Z2142 u58 58),(R u121 Z3132 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4059,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1213,Z2366,Z3384⟩,⟨Z594,(R u94 Z1541 94),(R (R Z2563 u52 52) u58 58),Z3635⟩,⟨(R u1 Z814 1),(R u37 (R Z1888 u5 5) 37),(R Z2802 u120 120),Z3832⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3971,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1020 u92 92),Z2223,(R (R Z3184 u30 30) u58 58)⟩,⟨⟨Z387,Z4082,Z387,Z387⟩,(R u121 Z1274 121),(R u43 Z2389 43),Z3458⟩,⟨(R Z651 u69 69),Z1581,(R Z2618 u52 52),Z3708⟩,⟨(R u26 Z873 26),(R u37 Z1914 37),(R u56 Z2867 56),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3994,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1097 u30 30),(R u37 Z2290 37),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u26 Z450 26),Z4119,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1347,Z2456,Z3527⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1677 1) 37),(R (R Z2698 u100 100) u120 120),Z3758⟩,⟨Z909,(R u101 (R u71 Z1997 71) 101),(R u57 Z2926 57),Z3905⟩⟩,⟨⟨⟨Z261,Z4034,Z261,Z261⟩,(R u71 Z1163 71),Z2339,Z3327⟩,⟨⟨(R u43 Z506 43),(R Z4150 u60 60),(R u43 Z506 43),(R u43 Z506 43)⟩,(R (R Z1392 u92 92) u123 123),(R u57 Z2490 57),Z3572⟩,⟨Z762,Z1758,Z2760,Z3786⟩,⟨Z943,(R u57 Z2070 57),(R u57 (R u43 Z3015 43) 57),(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3957 u12 12) u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z994 u52 52),Z2148,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z338 7),Z4064,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1230 u120 120),Z2370,Z3390⟩,⟨(R Z598 u92 92),(R u94 (R Z1551 u90 90) 94),Z2568,Z3654⟩,⟨(R u65 Z840 65),(R u101 Z1892 101),(R u56 Z2808 56),Z3839⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3977 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1025,(R u36 Z2234 36),Z3211⟩,⟨⟨Z410,Z4090,Z410,Z410⟩,(R u121 Z1280 121),(R u43 Z2401 43),Z3477⟩,⟨Z659,Z1585,Z2630,Z3715⟩,⟨(R u26 Z879 26),(R u101 Z1934 101),(R u56 (R Z2881 u52 52) 56),Z3882⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4000,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1125,(R u101 Z2304 101),(R Z3263 u123 123)⟩,⟨⟨(R Z462 u12 12),(R Z4127 u60 60),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1363,Z2460,Z3533⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1703 65) 101),(R u37 Z2716 37),Z3762⟩,⟨(R Z916 u90 90),(R u36 Z2022 36),(R u121 Z2939 121),(R Z3909 u32 32)⟩⟩,⟨⟨⟨Z288,Z4043,Z288,Z288⟩,(R u71 Z1172 71),Z2343,Z3334⟩,⟨⟨Z520,(R Z4155 u60 60),Z520,Z520⟩,(R Z1469 u30 30),(R u57 Z2503 57),Z3578⟩,⟨Z790,Z1765,(R u56 Z2767 56),Z3792⟩,⟨Z950,(R u121 Z2096 121),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3961,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z999,(R Z2167 u122 122),Z3158⟩,⟨⟨Z360,(R Z4069 u32 32),Z360,Z360⟩,(R u57 (R u26 Z1239 26) 57),Z2376,Z3405⟩,⟨Z609,Z1566,(R Z2589 u122 122),Z3661⟩,⟨(R u65 Z853 65),(R u101 Z1899 101),Z2824,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3982,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1054,Z2268,Z3233⟩,⟨⟨(R u65 Z427 65),(R Z4098 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R u26 Z1310 26) u30 30) u58 58),Z2424,Z3500⟩,⟨(R Z678 u30 30),Z1592,(R Z2645 u123 123),Z3721⟩,⟨(R u26 Z884 26),(R u101 Z1938 101),(R u56 (R Z2885 u52 52) 56),Z3886⟩⟩,⟨⟨⟨Z178,Z4007,Z178,Z178⟩,(R u7 Z1141 7),(R u101 Z2320 101),(R u56 Z3278 56)⟩,⟨⟨Z477,Z4133,Z477,Z477⟩,Z1367,Z2472,Z3543⟩,⟨(R u71 Z739 71),(R u36 Z1724 36),(R u101 Z2740 101),Z3774⟩,⟨Z921,(R u36 Z2029 36),(R u121 Z2943 121),Z3920⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4048,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u56 Z1186 56),Z2347,Z3339⟩,⟨⟨(R Z541 u107 107),Z4160,(R Z541 u107 107),(R Z541 u107 107)⟩,Z1499,(R u121 Z2523 121),Z3593⟩,⟨Z796,(R u36 Z1819 36),Z2771,Z3824⟩,⟨Z964,Z2117,(R u57 Z3110 57),(R Z3941 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3966,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1012,(R u43 Z2191 43),(R (R Z3180 u30 30) u58 58)⟩,⟨⟨(R u71 Z367 71),(R Z4074 u32 32),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1248 57),Z2382,Z3443⟩,⟨Z637,Z1572,Z2594,Z3668⟩,⟨(R u26 Z866 26),(R u37 Z1908 37),Z2850,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3989,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1072 u69 69),Z2276,Z3237⟩,⟨⟨Z436,Z4102,Z436,Z436⟩,(R (R (R u26 Z1314 26) u30 30) u58 58),Z2437,Z3509⟩,⟨Z705,(R u94 Z1634 94),Z2682,Z3739⟩,⟨Z897,(R u37 (R u7 Z1971 7) 37),(R u57 Z2922 57),Z3898⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4012,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u7 Z1149 7),Z2332,Z3321⟩,⟨⟨(R Z487 u90 90),Z4138,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1384,(R Z2485 u128 128),Z3566⟩,⟨(R u71 Z749 71),(R u36 Z1728 36),(R u56 Z2754 56),Z3780⟩,⟨Z932,(R (R Z2058 u100 100) u120 120),(R u57 (R u43 Z3011 43) 57),Z3926⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4054,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u56 Z1198 56),Z2358,Z3353⟩,⟨⟨Z577,Z4167,Z577,Z577⟩,(R u94 Z1534 94),Z2541,Z3611⟩,⟨Z802,(R (R u36 Z1842 36) u52 52),Z2796,Z3828⟩,⟨Z971,Z2135,(R u57 Z3117 57),(R Z3946 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3953 u12 12),(R u65 Z22 65),(R u65 Z22 65)⟩,Z987,(R Z2143 u58 58),(R u121 Z3136 121)⟩,⟨⟨Z334,Z4060,Z334,Z334⟩,Z1219,Z2367,Z3385⟩,⟨(R Z595 u92 92),(R u94 Z1542 94),(R (R Z2565 u52 52) u58 58),Z3641⟩,⟨(R u1 Z817 1),(R u101 Z1889 101),(R Z2803 u120 120),Z3833⟩⟩,⟨⟨⟨Z61,Z3973,Z61,Z61⟩,(R Z1021 u92 92),(R u43 Z2224 43),(R u94 Z3193 94)⟩,⟨⟨(R u1 Z389 1),Z4085,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1276 121),Z2392,Z3463⟩,⟨Z652,Z1582,(R Z2619 u52 52),Z3710⟩,⟨(R u26 Z875 26),Z1931,(R u56 Z2868 56),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3996 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1098 u30 30),(R u37 Z2291 37),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u26 Z457 26),Z4121,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1349,Z2457,Z3528⟩,⟨(R u7 Z719 7),(R u37 (R u1 Z1678 1) 37),(R (R Z2699 u100 100) u120 120),Z3759⟩,⟨(R Z911 u90 90),(R u101 (R u71 Z1999 71) 101),(R u57 Z2927 57),Z3906⟩⟩,⟨⟨⟨Z264,(R Z4035 u32 32),Z264,Z264⟩,(R u71 Z1165 71),Z2340,Z3328⟩,⟨⟨(R u43 Z509 43),Z4151,(R u43 Z509 43),(R u43 Z509 43)⟩,(R Z1393 u123 123),(R u57 Z2493 57),Z3574⟩,⟨Z773,(R Z1759 u100 100),(R u56 Z2764 56),Z3787⟩,⟨Z945,(R u57 Z2074 57),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3958 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z995 u52 52),Z2150,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z341 7),(R Z4065 u32 32),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1231 u120 120),Z2372,Z3397⟩,⟨Z599,Z1553,Z2579,Z3656⟩,⟨(R u65 Z845 65),(R u101 Z1895 101),(R u56 Z2811 56),Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3978,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1028,Z2261,Z3221⟩,⟨⟨(R u65 Z415 65),Z4091,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1282 u90 90),Z2406,Z3479⟩,⟨Z670,Z1586,(R Z2641 u123 123),Z3716⟩,⟨Z880,(R u101 Z1935 101),(R u56 (R Z2882 u52 52) 56),Z3883⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4001,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u7 Z1135 7),(R u101 Z2310 101),(R u56 Z3266 56)⟩,⟨⟨Z467,Z4128,Z467,Z467⟩,Z1364,Z2461,Z3534⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1704 65) 101),Z2722,Z3763⟩,⟨Z917,(R u56 (R u36 Z2023 36) 56),(R u121 Z2940 121),(R Z3910 u32 32)⟩⟩,⟨⟨⟨Z291,Z4044,Z291,Z291⟩,(R u71 Z1174 71),Z2344,Z3335⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,(R Z1470 u30 30),Z2511,Z3579⟩,⟨Z791,(R u43 (R u36 Z1773 36) 43),(R u56 Z2768 56),Z3805⟩,⟨Z952,(R u121 Z2100 121),(R (R (R Z3104 u92 92) u122 122) u128 128),Z3938⟩⟩⟩,⟨⟨⟨⟨Z35,Z3963,Z35,Z35⟩,Z1002,(R Z2168 u122 122),Z3161⟩,⟨⟨(R u71 Z363 71),(R Z4070 u32 32),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 (R u26 Z1242 26) 57),Z2377,Z3408⟩,⟨Z611,Z1568,(R Z2591 u122 122),Z3663⟩,⟨Z859,(R u101 Z1901 101),Z2832,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1056,(R (R Z2270 u100 100) u107 107),Z3234⟩,⟨⟨(R u65 Z428 65),Z4099,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R u26 Z1311 26) u30 30) u58 58),(R Z2430 u107 107),Z3501⟩,⟨(R u94 Z695 94),Z1597,(R Z2646 u123 123),Z3722⟩,⟨Z887,(R u101 Z1941 101),(R u57 Z2919 57),(R Z3895 u12 12)⟩⟩,⟨⟨⟨Z179,Z4008,Z179,Z179⟩,(R u7 Z1143 7),Z2325,Z3317⟩,⟨⟨Z479,Z4134,Z479,Z479⟩,Z1378,(R Z2482 u128 128),Z3545⟩,⟨(R u71 Z740 71),(R u36 Z1725 36),(R u101 Z2742 101),Z3775⟩,⟨Z922,(R u56 (R u36 Z2030 36) 56),(R u121 Z2944 121),Z3921⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4049,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u56 Z1189 56),Z2348,Z3341⟩,⟨⟨(R Z545 u107 107),Z4161,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u94 Z1528 94),(R u121 Z2525 121),Z3595⟩,⟨Z797,(R u36 Z1827 36),Z2772,Z3825⟩,⟨Z966,Z2124,(R u57 Z3111 57),(R Z3943 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3967,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1015,(R u43 Z2193 43),(R (R Z3181 u30 30) u58 58)⟩,⟨⟨(R u71 Z368 71),(R (R Z4076 u32 32) u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1251 57),(R u43 Z2383 43),Z3445⟩,⟨(R Z646 u69 69),(R Z1577 u32 32),Z2607,Z3670⟩,⟨Z868,(R u37 Z1910 37),(R Z2855 u120 120),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3990,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1073 u69 69),(R u37 Z2278 37),Z3251⟩,⟨⟨Z440,Z4114,Z440,Z440⟩,Z1341,Z2438,Z3512⟩,⟨(R u7 Z710 7),(R (R Z1657 u92 92) u128 128),Z2688,Z3752⟩,⟨Z902,(R u37 (R u7 Z1973 7) 37),(R u57 Z2923 57),Z3899⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4014 u60 60),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1151,Z2333,Z3322⟩,⟨⟨(R Z491 u90 90),Z4139,(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R Z1389 u92 92) u123 123),(R Z2486 u128 128),Z3568⟩,⟨(R u71 Z751 71),Z1737,(R u56 Z2755 56),Z3782⟩,⟨Z935,(R (R Z2060 u100 100) u120 120),(R u57 Z3012 57),Z3927⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4055,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u56 Z1201 56),Z2359,Z3372⟩,⟨Z579,(R u94 Z1535 94),Z2548,Z3613⟩,⟨Z803,(R (R u36 Z1843 36) u52 52),Z2797,Z3829⟩,⟨Z973,(R Z2138 u58 58),(R u57 Z3118 57),(R Z3947 u12 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
