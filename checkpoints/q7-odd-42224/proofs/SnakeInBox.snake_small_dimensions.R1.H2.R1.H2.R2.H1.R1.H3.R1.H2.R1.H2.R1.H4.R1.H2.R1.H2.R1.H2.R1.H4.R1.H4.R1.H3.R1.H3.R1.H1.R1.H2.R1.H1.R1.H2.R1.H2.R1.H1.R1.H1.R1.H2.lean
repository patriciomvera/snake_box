import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2470949 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (lf 15235063971) (lf 141300197695649) (lf 1062977070778040516)) (node (node (lf 112711552868493) (lf 100066027552796) (lf 112711552868493) (lf 112711552868493)) (lf 468396903785332744) (lf 8560262142083443769480) (lf 1639370194860933196)) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 35737416572945) (lf 14698569875) (lf 8523800679)) (node (node (lf 2214846487) (lf 16913317990) (lf 2214846487) (lf 2214846487)) (lf 101717107875993) (lf 53332690034719) (lf 3285391))) (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (lf 95119098552483) (lf 1859779) (lf 135805726957799)) (node (node (lf 1302663) (lf 105564391079976) (lf 1302663) (lf 1302663)) (lf 8560118009301034107016) (lf 1925327) (lf 8523735143)) (node (node (lf 1253401) (lf 647235) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 135804653084887) (lf 1702429936633856090)) (node (lf 12819095703) (lf 137450900242586) (lf 9371954918371161129118) (lf 3227925))) (node (node (node (lf 1368199) (lf 12886007872) (lf 1368199) (lf 1368199)) (lf 8412490009117514285188) (lf 15369543813) (lf 7047274569)) (node (node (lf 10805715081) (lf 1597612) (lf 10805715081) (lf 10805715081)) (lf 95119232770189) (lf 1062963875027648652) (lf 7315529777)) (node (node (lf 828750302635278472) (lf 13422420040) (lf 828750302635278472) (lf 828750302635278472)) (lf 29140413874196) (lf 53332287234073) (lf 2089087)) (node (lf 35736342700049) (lf 11732696719070564040734) (lf 1153045214564909264) (lf 3162411))) (node (node (node (lf 110510650499205) (lf 100065759117336) (lf 110510650499205) (lf 110510650499205)) (lf 100616656707747) (lf 44535120437257) (lf 128108541542600)) (node (node (lf 29138736029715) (lf 13893009460) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 5436416017) (lf 2056439)) (node (node (lf 981871590655615122) (lf 2064463) (lf 981871590655615122) (lf 981871590655615122)) (lf 531458844581478422) (lf 8255152219) (lf 9445881521099197104318)) (node (lf 106113677893777) (lf 140200551833759) (lf 15772475619) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3178845) (lf 548883) (lf 548883)) (lf 8338730055520019054755) (lf 1153027620231119008) (lf 1062977070777794724)) (node (node (lf 918820095555379332) (lf 109961632350236) (lf 918820095555379332) (lf 918820095555379332)) (lf 92919941079177) (lf 876621) (lf 139104127590605)) (node (node (lf 87421443301523) (lf 13087801408) (lf 87421443301523) (lf 87421443301523)) (lf 11215908654132681310224) (lf 1720516) (lf 7986798647)) (node (lf 6375596059) (lf 106115288604825) (lf 69825364451415) (lf 3178761))) (node (node (node (lf 1409392645) (lf 3342703) (lf 1409392645) (lf 1409392645)) (lf 125905692565667) (lf 55530236715013) (lf 8781695141208057757862)) (node (node (lf 1695919) (lf 11274936360) (lf 1695919) (lf 1695919)) (lf 11745468587) (lf 1053962173398220994) (lf 69826438291503)) (node (node (lf 18143619751945) (lf 14362001475) (lf 18143619751945) (lf 18143619751945)) (lf 1482931) (lf 9076798002144061571222) (lf 2072827)) (node (lf 18144022470681) (lf 173726931255324) (lf 53332689952801) (lf 3277079))) (node (node (node (lf 22541666164741) (lf 1105999) (lf 22541666164741) (lf 22541666164741)) (lf 30239321546787) (lf 12027664488512367419458) (lf 7047258185)) (node (node (lf 14027071633) (lf 14362706006) (lf 14027071633) (lf 14027071633)) (lf 792728653582860428) (lf 778319) (lf 60480119504944)) (node (node (lf 7969822190145161576584) (lf 125357748158536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167217918116) (lf 14564384969) (lf 572024230805094494)) (node (lf 87045020344130017658339344) (lf 17114341567) (lf 9445746397715736690848) (lf 3326257))) (node (node (node (lf 92919001391241) (lf 109961363914776) (lf 92919001391241) (lf 92919001391241)) (lf 127005875314855) (lf 3837283095438648967176) (lf 7449976939)) (node (node (lf 29138736029701) (lf 126455917625396) (lf 29138736029701) (lf 29138736029701)) (lf 16040468655) (lf 123709085524113) (lf 2056419)) (node (node (lf 51129505521685) (lf 123159664394326) (lf 51129505521685) (lf 51129505521685)) (lf 105015642742935) (lf 14967070931) (lf 141304359002305)) (node (lf 123705863905425) (lf 35738356260897) (lf 1876069) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3342685) (lf 1335429) (lf 1335429)) (lf 55528894275619) (lf 1597507) (lf 61029808365639)) (node (node (lf 647185) (lf 123155772080156) (lf 647185) (lf 647185)) (lf 97318121808009) (lf 876611) (lf 1135037413930598604)) (node (node (lf 118209782161559) (lf 117660629778496) (lf 118209782161559) (lf 118209782161559)) (lf 106114751766697) (lf 52232641470487) (lf 17114783927)) (node (lf 3468267126628559306774) (lf 864792845495894168) (lf 123710025195735) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (lf 125905692598437) (lf 125907840344261) (lf 1908841)) (node (node (lf 3288473609) (lf 125355600674856) (lf 3288473609) (lf 3288473609)) (lf 11745452195) (lf 7315529805) (lf 140203773485231)) (node (node (lf 396334361072549896) (lf 15301640259) (lf 396334361072549896) (lf 396334361072549896)) (lf 12282388643) (lf 1777753) (lf 2056427)) (node (lf 53328528793625) (lf 35738356211743) (lf 436900846807679008) (lf 3277089))) (node (node (node (lf 40133852274697) (lf 15301927012) (lf 40133852274697) (lf 40133852274697)) (lf 56628540153895) (lf 7896134315035445444742) (lf 860233)) (node (node (lf 1543675923) (lf 2064556) (lf 1543675923) (lf 1543675923)) (lf 1062944631225090188) (lf 1827023) (lf 974899)) (node (node (lf 10671595675) (lf 14362001487) (lf 10671595675) (lf 10671595675)) (lf 34638307680295) (lf 15101272265) (lf 572022031244836926)) (node (lf 106113677910173) (lf 140200686117039) (lf 7181475939) (lf 3277117))) (node (node (node (lf 6198790635083801870468) (lf 123155503644696) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486285992611741450374) (lf 114912455614661) (lf 15906726115)) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 6107619411) (lf 1859763)) (node (node (lf 88521223397517) (lf 139652339056726) (lf 88521223397517) (lf 88521223397517)) (lf 9076626847213796245654) (lf 16846119067) (lf 141304291655872)) (node (lf 8265006124671624773776) (lf 35738289143840) (lf 468429893160960036) (lf 3162443)))) (node (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (lf 55528894275589) (lf 811075) (lf 4353927054535982596134)) (node (node (lf 1187975) (lf 139648446742556) (lf 1187975) (lf 1187975)) (lf 8560118009301034123428) (lf 1679555) (lf 1957999)) (node (node (lf 6715326495144419672198) (lf 16913006656) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 864788446912512144) (lf 4353854988144777773078) (lf 1144050110474928310)) (node (lf 14966595743) (lf 104465551409306) (lf 140202699612375) (lf 3260687))) (node (node (node (lf 13221798021) (lf 11275395112) (lf 13221798021) (lf 13221798021)) (lf 99517413499013) (lf 125907571875973) (lf 57731273498665)) (node (node (lf 5436219409) (lf 12081004596) (lf 5436219409) (lf 5436219409)) (lf 1053937981860438178) (lf 14027432133) (lf 7449976913)) (node (node (lf 119307280507017) (lf 2064451) (lf 119307280507017) (lf 119307280507017)) (lf 1482805) (lf 5973401673) (lf 140754468946156)) (node (lf 53328528777241) (lf 69823216672815) (lf 141302345490593) (lf 3211559))) (node (node (node (lf 9740205143287027277828) (lf 85772107743256) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10846928735012546469922) (lf 44535120453701) (lf 128108608659657)) (node (node (lf 10403111059) (lf 12080144436) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 5436448841) (lf 811091)) (node (node (lf 14698127515) (lf 15301640271) (lf 14698127515) (lf 14698127515)) (lf 279253416822489110) (lf 1008925627905540248) (lf 140204578824415)) (node (lf 123708011454623) (lf 17114325175) (lf 106993846205060452603936802) (lf 3277119))) (node (node (node (lf 86321394720901) (lf 139648178307096) (lf 86321394720901) (lf 86321394720901)) (lf 22542605918217) (lf 8560262142083443769540) (lf 9224444023324234498218)) (node (node (lf 47830836387863) (lf 13893025846) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 1794259) (lf 1040503)) (node (node (lf 87971467575436) (lf 139653010145376) (lf 87971467575436) (lf 87971467575436)) (lf 101717107974313) (lf 1567303803656044572) (lf 3195139)) (node (lf 3422855203) (lf 141300197744825) (lf 125909316706469) (lf 3293515))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (lf 11476983971) (lf 141300197630113) (lf 1062977070778040484)) (node (node (lf 95118293049477) (lf 105563585773596) (lf 95118293049477) (lf 95118293049477)) (lf 468400752277372936) (lf 647245) (lf 139104127639781)) (node (node (lf 10256632915856673923090) (lf 16912924726) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 4362477609) (lf 14497235140) (lf 8523800663)) (node (node (lf 4228128799) (lf 139653412798566) (lf 4228128799) (lf 4228128799)) (lf 106115288703145) (lf 69825498701911) (lf 3293443))) (node (node (node (lf 1409359877) (lf 3211631) (lf 1409359877) (lf 1409359877)) (lf 99517145063587) (lf 1613893) (lf 131407143526567)) (node (node (lf 1433735) (lf 11274838056) (lf 1433735) (lf 1433735)) (lf 1400875) (lf 1794243) (lf 7449927727)) (node (node (lf 18143619768341) (lf 1695811) (lf 18143619768341) (lf 18143619768341)) (lf 3691405347) (lf 122610110881943) (lf 17114833147)) (node (lf 14966579351) (lf 1126004372394033306) (lf 1843297) (lf 3277077))) (node (node (node (lf 1630343) (lf 1105987) (lf 1630343) (lf 1630343)) (lf 8412526037914533249156) (lf 8412634141899923931268) (lf 7047274537)) (node (node (lf 11879456905) (lf 13423181896) (lf 11879456905) (lf 11879456905)) (lf 130303739125925) (lf 1695823) (lf 60480388137040)) (node (node (lf 972865490711134344) (lf 13893173320) (lf 972865490711134344) (lf 972865490711134344)) (lf 32988905898004) (lf 6510288921) (lf 69827243663455)) (node (lf 53328528744465) (lf 12953575607) (lf 1013431976446263456) (lf 3195179))) (node (node (node (lf 92919001325701) (lf 105563317338136) (lf 92919001325701) (lf 92919001325701)) (lf 127004935774371) (lf 48933703852041) (lf 128108541313192)) (node (node (lf 29139004465171) (lf 117659824472116) (lf 29139004465171) (lf 29139004465171)) (lf 7449600047) (lf 6510223377) (lf 2023651)) (node (node (lf 1286173) (lf 2064591) (lf 1286173) (lf 1286173)) (lf 135802505339063) (lf 8255168603) (lf 9445881518900173848766)) (node (lf 123705863938193) (lf 9371810785588483047582) (lf 15504007331) (lf 3293509)))) (node (node (node (node (lf 1161964990027153412) (lf 3195229) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 1351717) (lf 1153027620231053472) (lf 1892455)) (node (node (lf 918828891648401540) (lf 10469629980) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318121824393) (lf 745551) (lf 139104127590573)) (node (node (lf 100615582834835) (lf 109964048269376) (lf 100615582834835) (lf 100615582834835)) (lf 97318524526761) (lf 1769668) (lf 7986667575)) (node (lf 4228112407) (lf 864792845495992488) (lf 69825364451359) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (lf 125906229436579) (lf 11953832472922519257092) (lf 9076843046387410583718)) (node (node (lf 927837191354318982) (lf 13892911144) (lf 927837191354318982) (lf 927837191354318982)) (lf 11611234467) (lf 1679437) (lf 110621361574202983892762670)) (node (node (lf 144128933447761928) (lf 14362894422) (lf 144128933447761928) (lf 144128933447761928)) (lf 12148170915) (lf 9076770979996205891734) (lf 17114816747)) (node (lf 35736342749213) (lf 1423172670715232284) (lf 53332555735073) (lf 3326231))) (node (node (node (lf 40133852209157) (lf 1695879) (lf 40133852209157) (lf 40133852209157)) (lf 56627600613411) (lf 12027736546106405347394) (lf 7047258153)) (node (node (lf 14027202705) (lf 15033794656) (lf 14027202705) (lf 14027202705)) (lf 1062946280693907620) (lf 909391) (lf 59380607877168)) (node (node (lf 972878685320454280) (lf 126457259802696) (lf 972878685320454280) (lf 972878685320454280)) (lf 12148162724) (lf 14564384921) (lf 572024230805094462)) (node (lf 87046200935750735069642768) (lf 106115691372719) (lf 1153045214162190496) (lf 3178813))) (node (node (node (lf 110511187435657) (lf 10201194520) (lf 110511187435657) (lf 110511187435657)) (lf 127005875298467) (lf 3837319124235667931144) (lf 7449960547)) (node (node (lf 29139004465157) (lf 16912908340) (lf 29139004465157) (lf 29139004465157)) (lf 11745452199) (lf 1008921229322191048) (lf 2056403)) (node (node (lf 51131384569877) (lf 125358687682646) (lf 51131384569877) (lf 51131384569877)) (lf 7010591510958326464662) (lf 16846151899) (lf 141304358772929)) (node (lf 123708011454617) (lf 35738356162593) (lf 59930162274341) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3244383) (lf 1597573) (lf 1597573)) (lf 29139809902597) (lf 565315) (lf 56631493189671)) (node (node (lf 647199) (lf 125354795368476) (lf 647199) (lf 647199)) (lf 128104984289445) (lf 876635) (lf 1135037413930598572)) (node (node (lf 100615985488019) (lf 123158187999296) (lf 100615985488019) (lf 100615985488019)) (lf 97318390276241) (lf 47834326425623) (lf 16577781975)) (node (lf 10805829787) (lf 864792845361676440) (lf 140202833862875) (lf 3162383))) (node (node (node (lf 13221568645) (lf 3309947) (lf 13221568645) (lf 13221568645)) (lf 99517145063557) (lf 112713432342661) (lf 7047274597)) (node (node (lf 5435957257) (lf 126455112319016) (lf 5435957257) (lf 5435957257)) (lf 129204361715875) (lf 6241755205) (lf 140203773452463)) (node (node (lf 396334361072533512) (lf 15302418532) (lf 396334361072533512) (lf 396334361072533512)) (lf 12282388627) (lf 53332287348809) (lf 2056411)) (node (lf 53330676293663) (lf 69823350956087) (lf 436899747296051232) (lf 3178789))) (node (node (node (lf 40134926016521) (lf 15436144742) (lf 40134926016521) (lf 40134926016521)) (lf 30239724199971) (lf 8486430125394151096454) (lf 860201)) (node (node (lf 3422724115) (lf 17047060606) (lf 3422724115) (lf 3422724115)) (lf 1062946280693858444) (lf 1958095) (lf 1007715)) (node (node (lf 120407194837147) (lf 14362992726) (lf 120407194837147) (lf 120407194837147)) (lf 34638307680279) (lf 15101272217) (lf 141304358953151)) (node (lf 123705863954589) (lf 140200686117023) (lf 6778806307) (lf 3309885))) (node (node (node (lf 7379382255801213173892) (lf 125354526933016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8486322024707295297670) (lf 128107668906183) (lf 15906726059)) (node (node (lf 30238247673875) (lf 13087719478) (lf 30238247673875) (lf 30238247673875)) (lf 16040452263) (lf 5839151123) (lf 1728691)) (node (node (lf 87971467575436) (lf 125359358771296) (lf 87971467575436) (lf 87971467575436)) (lf 9076653869361651826838) (lf 1126021967331868826) (lf 141304157438144)) (node (lf 8265006124671624741008) (lf 35738289045536) (lf 486444291670442020) (lf 3195211)))) (node (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (lf 10773132748219717271556) (lf 1614019) (lf 4353900032388126785574)) (node (node (lf 1302673) (lf 11544100904) (lf 1302673) (lf 1302673)) (lf 8560081976655523119240) (lf 1794253) (lf 7449960551)) (node (node (lf 7895918115861830975622) (lf 139650862661696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1466419) (lf 4353827965996922093590) (lf 2056315)) (node (lf 10671579287) (lf 137451705614506) (lf 122610245099679) (lf 3293455))) (node (node (node (lf 882795696314450053) (lf 1409159) (lf 882795696314450053) (lf 882795696314450053)) (lf 125906229502117) (lf 15369609413) (lf 860263)) (node (node (lf 9731940489) (lf 12215222326) (lf 9731940489) (lf 9731940489)) (lf 97318390292645) (lf 15906480325) (lf 7449976881)) (node (node (lf 119309428007063) (lf 2064579) (lf 119309428007063) (lf 119309428007063)) (lf 33538661720085) (lf 48934106505241) (lf 17181942010)) (node (lf 35736342732817) (lf 69823216672799) (lf 141302345441489) (lf 3227943))) (node (node (node (lf 9740205152083120300036) (lf 92369177608216) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 10847144907794660253730) (lf 40136939708425) (lf 128108608659625)) (node (node (lf 12013723795) (lf 13087703092) (lf 12013723795) (lf 12013723795)) (lf 7449485359) (lf 6510223437) (lf 811059)) (node (node (lf 10671579283) (lf 15302516836) (lf 10671579283) (lf 10671579283)) (lf 531458844581576742) (lf 1794139) (lf 9445881521099734106334)) (node (lf 88521223381137) (lf 17114325167) (lf 15504023779) (lf 3350935))) (node (node (node (lf 95117487743109) (lf 92369446043676) (lf 95117487743109) (lf 95117487743109)) (lf 26940786663433) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 47832447000599) (lf 117659958689846) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622121) (lf 1728659) (lf 974951)) (node (node (lf 10537353356) (lf 126459138850916) (lf 10537353356) (lf 10537353356)) (lf 101717107974297) (lf 1826911) (lf 3227907)) (node (lf 3615787041520735256611) (lf 141300197744817) (lf 130307766132933) (lf 3342667))))) (node (node (node (node (node (lf 548869) (lf 3227987) (lf 548869) (lf 548869)) (lf 12013854883) (lf 869299194036617376) (lf 1044961022799544484)) (node (node (lf 112710479093893) (lf 10469531676) (lf 112710479093893) (lf 112710479093893)) (lf 468400752277356552) (lf 630851) (lf 130307900350637)) (node (node (lf 10256777031044749778962) (lf 139650191573046) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3288670225) (lf 1769682) (lf 8523800631)) (node (node (lf 6375612447) (lf 17047715966) (lf 6375612447) (lf 6375612447)) (lf 106115288703129) (lf 53332690001951) (lf 3326211))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (lf 125905424130211) (lf 55530505183301) (lf 9076870068535266394310)) (node (node (lf 1433759) (lf 13087604776) (lf 1433759) (lf 1433759)) (lf 163834346455083) (lf 1925315) (lf 8523735087)) (node (node (lf 13745439023113) (lf 1597519) (lf 13745439023113) (lf 13745439023113)) (lf 3691405331) (lf 9076798002144061571270) (lf 16980599019)) (node (lf 14966841503) (lf 35738221977629) (lf 53332690051153) (lf 3211543))) (node (node (node (lf 1122313) (lf 1597575) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 1630279) (lf 57731273269289)) (node (node (lf 14026940553) (lf 1409103) (lf 14026940553) (lf 14026940553)) (lf 130303739125901) (lf 663631) (lf 60480388137008)) (node (node (lf 972878685320454294) (lf 117661166649416) (lf 972878685320454294) (lf 972878685320454294)) (lf 101167217918116) (lf 5973286937) (lf 69827243663423)) (node (lf 53330676293657) (lf 12953575599) (lf 1153045214564909216) (lf 3178801))) (node (node (node (lf 110511187370117) (lf 10201096216) (lf 110511187370117) (lf 110511187370117)) (lf 100617059377319) (lf 3837319128084159971396) (lf 128108407095464)) (node (node (lf 15944596496389) (lf 123157382692916) (lf 15944596496389) (lf 15944596496389)) (lf 11879702699) (lf 101553310987325458780586000) (lf 2023635)) (node (node (lf 33537051025429) (lf 17046683727) (lf 33537051025429) (lf 33537051025429)) (lf 105015642841255) (lf 6376087579) (lf 9408965512754617893054)) (node (lf 123708011454621) (lf 1581121) (lf 15772442787) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3244381) (lf 1106053) (lf 1106053)) (lf 29139809902627) (lf 9445602264933327044768) (lf 61029942616135)) (node (node (lf 253969) (lf 13892812828) (lf 253969) (lf 253969)) (lf 128104984289447) (lf 876623) (lf 130307497500845)) (node (node (lf 118207768879251) (lf 12885549120) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783085) (lf 1761367) (lf 17114783975)) (node (lf 6375596055) (lf 864792845495992472) (lf 69825364418591) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (lf 99517413531813) (lf 11953940561512599404548) (lf 9076870068535266164902)) (node (node (lf 1187857) (lf 117659019165736) (lf 1187857) (lf 1187857)) (lf 129204227498147) (lf 5436448837) (lf 140203773485287)) (node (node (lf 396334361072549908) (lf 15033172035) (lf 396334361072549908) (lf 396334361072549908)) (lf 12148170899) (lf 9076798002144061472918) (lf 17114816731)) (node (lf 53328528793629) (lf 1564735) (lf 436900847076180048) (lf 3178785))) (node (node (node (lf 40134925950981) (lf 14362402902) (lf 40134925950981) (lf 40134925950981)) (lf 30239724216359) (lf 12027736550504854511682) (lf 7047258185)) (node (node (lf 7674638256168252833928) (lf 15302230116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707655931444491223180) (lf 1712335) (lf 1007735)) (node (node (lf 1269787) (lf 16913072200) (lf 1269787) (lf 1269787)) (lf 12349513892) (lf 123709622509721) (lf 572024230804963390)) (node (lf 87046201075363972919820304) (lf 106115691372703) (lf 1859683) (lf 3195197))) (node (node (node (lf 110512261177481) (lf 13892780056) (lf 110512261177481) (lf 110512261177481)) (lf 127005875364007) (lf 3837319128084159971336) (lf 8255299691)) (node (node (lf 10182728842672787832836) (lf 139650057355316) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12819226795) (lf 1008921229322190992) (lf 2056371)) (node (node (lf 3394471143134332141588) (lf 126458199326806) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 9076653869361651925158) (lf 14967070875) (lf 141304224555201)) (node (lf 123708011454609) (lf 35738221944865) (lf 486445941139456068) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 581699) (lf 61029808136231)) (node (node (lf 647215) (lf 126454307012636) (lf 647215) (lf 647215)) (lf 128104984289417) (lf 12175328519692063703106) (lf 1067481769849749676)) (node (node (lf 118209782145171) (lf 125357211287616) (lf 118209782145171) (lf 118209782145171)) (lf 106114751766673) (lf 52232641372183) (lf 16577781943)) (node (lf 10805829783) (lf 12819259547) (lf 140202833862871) (lf 3211535))) (node (node (node (lf 11074117765) (lf 10201653272) (lf 11074117765) (lf 11074117765)) (lf 125906229469349) (lf 15369576645) (lf 7047274597)) (node (node (lf 3288604689) (lf 16912810024) (lf 3288604689) (lf 3288604689)) (lf 15772016811) (lf 7315497029) (lf 1076488969238724782)) (node (node (lf 88520954929289) (lf 15435874371) (lf 88520954929289) (lf 88520954929289)) (lf 1466531) (lf 6510288983) (lf 141304224768237)) (node (lf 18143888220177) (lf 69823350956079) (lf 141302345490649) (lf 3227941))) (node (node (node (lf 40134926082057) (lf 2064519) (lf 40134926082057) (lf 40134926082057)) (lf 56628540137507) (lf 8486466157489704943750) (lf 7047028777)) (node (node (lf 5570207763) (lf 100067638165556) (lf 5570207763) (lf 5570207763)) (lf 1433647) (lf 1712209) (lf 1007699)) (node (node (lf 10537361555) (lf 15033172047) (lf 10537361555) (lf 10537361555)) (lf 30239992635415) (lf 14564270233) (lf 141304358887647)) (node (lf 106113677910169) (lf 12819292335) (lf 7181492323) (lf 3326269))) (node (node (node (lf 7379454317793297612932) (lf 126454038577176) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1384489) (lf 128107668906181) (lf 16040943787)) (node (node (lf 47830433718291) (lf 109963377180726) (lf 47830433718291) (lf 47830433718291)) (lf 16040583343) (lf 12470404365078690807826) (lf 1126035161941164210)) (node (node (lf 87971467575436) (lf 126458870415456) (lf 87971467575436) (lf 87971467575436)) (lf 9076653868811560468630) (lf 53332555816989) (lf 3162371)) (node (lf 1335331) (lf 35738154827808) (lf 486445941139210276) (lf 3244363)))) (node (node (node (node (lf 1597603) (lf 3195245) (lf 1597603) (lf 1597603)) (lf 10773348921001831055364) (lf 1630403) (lf 4353927054535982366758)) (node (node (lf 1433745) (lf 98967321215016) (lf 1433745) (lf 1433745)) (lf 8560118005452542083208) (lf 1925325) (lf 8523735147)) (node (node (lf 7896026205551489900678) (lf 13422362691) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3691421747) (lf 4353854988144777674774) (lf 8523833451)) (node (lf 12819095707) (lf 137451705614490) (lf 140202699612319) (lf 3326223))) (node (node (node (lf 1122439) (lf 12080701492) (lf 1122439) (lf 1122439)) (lf 125905692565637) (lf 13758931077) (lf 7047274569)) (node (node (lf 10805715085) (lf 12886310976) (lf 10805715085) (lf 10805715085)) (lf 97318390292621) (lf 13758931085) (lf 7449944145)) (node (node (lf 119307817394313) (lf 17046683715) (lf 119307817394313) (lf 119307817394313)) (lf 32988906012708) (lf 5973401625) (lf 16980590828)) (node (lf 53328528777233) (lf 11732417495893667069982) (lf 141302345441441) (lf 3309863))) (node (node (node (lf 84122371432581) (lf 11543969816) (lf 84122371432581) (lf 84122371432581)) (lf 10847144912193109418018) (lf 57729796874311) (lf 128108608430249)) (node (node (lf 945853788618670227) (lf 109963242962996) (lf 945853788618670227) (lf 945853788618670227)) (lf 4228243499) (lf 6510223433) (lf 679987)) (node (node (lf 14698143899) (lf 15435874383) (lf 14698143899) (lf 14698143899)) (lf 531458844581576726) (lf 6376104027) (lf 9445881521099734106302)) (node (lf 106113677893785) (lf 17114325151) (lf 15772459235) (lf 3178821))) (node (node (node (lf 95118293082253) (lf 11544002588) (lf 95118293082253) (lf 95118293082253)) (lf 26940786647049) (lf 8560226109437932765320) (lf 7315742821)) (node (node (lf 30238650327059) (lf 123157516910646) (lf 30238650327059) (lf 30238650327059)) (lf 3288719401) (lf 14698602707) (lf 974935)) (node (node (lf 10738704524) (lf 16913301604) (lf 10738704524) (lf 10738704524)) (lf 106115288719529) (lf 53332690034775) (lf 3252619)) (node (lf 11208532131) (lf 141300197744801) (lf 130307766132901) (lf 3178833))))) (node (node (node (node (node (lf 286739) (lf 3277139) (lf 286739) (lf 286739)) (lf 15235113123) (lf 1153027620231119024) (lf 1062975421309026468)) (node (node (lf 112711552966797) (lf 13087506460) (lf 112711552966797) (lf 112711552966797)) (lf 97318121824421) (lf 745549) (lf 139104127639725)) (node (node (lf 10256777044239291965458) (lf 12885450816) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 4362477585) (lf 14497235140) (lf 7986798679)) (node (lf 2080595991) (lf 101716973658265) (lf 69825498701855) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (lf 99517413499043) (lf 42336097181701) (lf 9076870068535266394278)) (node (node (lf 1695903) (lf 109962437656616) (lf 1695903) (lf 1695903)) (lf 96218878664867) (lf 1925339) (lf 69826438324327)) (node (node (lf 18143619768329) (lf 1695939) (lf 18143619768329) (lf 18143619768329)) (lf 12282405043) (lf 8191327264458147414166) (lf 16980599003)) (node (lf 1318945) (lf 173727132655644) (lf 53332690051105) (lf 3227927))) (node (node (node (lf 22541129293829) (lf 13422878792) (lf 22541129293829) (lf 22541129293829)) (lf 25841275035683) (lf 56630687899719) (lf 860261)) (node (node (lf 11879587985) (lf 1695916) (lf 11879587985) (lf 11879587985)) (lf 130303739076749) (lf 647239) (lf 60480387940400)) (node (node (lf 972878684850667656) (lf 123158724870216) (lf 972878684850667656) (lf 972878684850667656)) (lf 12349513906) (lf 15101272279) (lf 69826438225983)) (node (lf 53330676293649) (lf 12953575583) (lf 1153045214564843680) (lf 3244337))) (node (node (node (lf 110512261111941) (lf 13087473688) (lf 110512261111941) (lf 110512261111941)) (lf 127005338443943) (lf 3246987285079943315464) (lf 1925227)) (node (node (lf 29139004497941) (lf 125356405981236) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 123709085556937) (lf 2023603)) (node (node (lf 33537319477269) (lf 17047347326) (lf 33537319477269) (lf 33537319477269)) (lf 100617327796375) (lf 4501428942933745877018) (lf 141304359002337)) (node (lf 106113677861009) (lf 35738356260913) (lf 8634112179769926238370) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (lf 55528088969251) (lf 1153027619828400288) (lf 57731273252903)) (node (node (lf 385041) (lf 117658213859356) (lf 385041) (lf 385041)) (lf 101716168335497) (lf 745539) (lf 139104127393965)) (node (node (lf 100615985504407) (lf 13893107776) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783081) (lf 52232641470535) (lf 17114783959)) (node (lf 6375858207) (lf 833265998702641304) (lf 105785658223678075989245982) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3195259) (lf 4630814725) (lf 4630814725)) (lf 95119098552453) (lf 13758963909) (lf 9076870067985174806694)) (node (node (lf 2214731785) (lf 123156577386536) (lf 2214731785) (lf 2214731785)) (lf 15772000427) (lf 6241787981) (lf 131407411994799)) (node (node (lf 396330512580509704) (lf 15033983072) (lf 396330512580509704) (lf 396330512580509704)) (lf 1499315) (lf 9076798001593970114710) (lf 2089211)) (node (lf 35736342749209) (lf 35738356211759) (lf 436900847076180000) (lf 3244321))) (node (node (node (lf 22541666230281) (lf 15033491552) (lf 22541666230281) (lf 22541666230281)) (lf 56628003282983) (lf 127008023060679) (lf 7047258153)) (node (node (lf 1204243) (lf 15436447846) (lf 1204243) (lf 1204243)) (lf 1062946280693907596) (lf 1695943) (lf 974947)) (node (node (lf 87421711769747) (lf 139651399532616) (lf 87421711769747) (lf 87421711769747)) (lf 1499191) (lf 119311441666201) (lf 572024230268092478)) (node (lf 88521357631641) (lf 140200686117047) (lf 6913040483) (lf 3244349))) (node (node (node (lf 110512261243017) (lf 117657945423896) (lf 110512261243017) (lf 110512261243017)) (lf 6715398561535624495238) (lf 3837319128084159954952) (lf 16040960235)) (node (node (lf 10182836931262867980292) (lf 105565330604086) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16040452267) (lf 1728595) (lf 1859795)) (node (node (lf 3394471143134332141580) (lf 16913186902) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 9076653869361651925142) (lf 14698569883) (lf 141304291885280)) (node (lf 8264866511433774596240) (lf 35738289143856) (lf 486445941139456036) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (lf 55528088969221) (lf 680003) (lf 4353927054535982596166)) (node (node (lf 1216014783430770704) (lf 16912711708) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 6789194545579406164104) (lf 1695949) (lf 1135037413527748780)) (node (node (lf 118209782210711) (lf 126456722931776) (lf 118209782210711) (lf 118209782210711)) (lf 106114751733905) (lf 4353854988144777773126) (lf 16577650871)) (node (lf 12819112095) (lf 12013887643) (lf 140202833862815) (lf 3244303))) (node (node (node (lf 13221601413) (lf 10470088732) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 13490495621) (lf 57731273498697)) (node (node (lf 5436088337) (lf 139649252048936) (lf 5436088337) (lf 5436088337)) (lf 15771984035) (lf 7315628109) (lf 1144045712696787118)) (node (node (lf 119307817394327) (lf 15436636262) (lf 119307817394327) (lf 119307817394327)) (lf 1466515) (lf 53332287348761) (lf 140754468946156)) (node (lf 35736342732825) (lf 69823350956063) (lf 123710025179297) (lf 3309861))) (node (node (node (lf 9740061028098951421956) (lf 17046757502) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 56628540203047) (lf 1646665) (lf 7047028777)) (node (node (lf 3422740499) (lf 105565196386356) (lf 3422740499) (lf 3422740499)) (lf 3288719399) (lf 53331750395977) (lf 1007667)) (node (node (lf 120407060603027) (lf 15034081376) (lf 120407060603027) (lf 120407060603027)) (lf 34638307581975) (lf 123709622395033) (lf 141304358756543)) (node (lf 123705863954585) (lf 12819292319) (lf 6913024035) (lf 3244351))) (node (node (node (lf 1207006482650996740) (lf 16912678936) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 26940786663461) (lf 128107668906121) (lf 15772442795)) (node (node (lf 30238650343447) (lf 12214460470) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715651750) (lf 1761491) (lf 2023543)) (node (node (lf 10738704538) (lf 16913268832) (lf 10738704538) (lf 10738704538)) (lf 106115288719541) (lf 53332555702301) (lf 3187075)) (node (lf 2617548835) (lf 106115691389089) (lf 130307497681093) (lf 3260747)))) (node (node (node (node (lf 873787397950718084) (lf 3342701) (lf 873787397950718084) (lf 873787397950718084)) (lf 10773348927598900822020) (lf 1728707) (lf 131407277777123)) (node (node (lf 1695889) (lf 100066832859176) (lf 1695889) (lf 1695889)) (lf 8560118009301034123400) (lf 1794255) (lf 7449960495)) (node (node (lf 7896026205551422750854) (lf 13423370312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3557187619) (lf 4353854987594686316566) (lf 8523833435)) (node (lf 14966579355) (lf 137451705548954) (lf 8265145767599913156766) (lf 3178773))) (node (node (node (lf 1237127) (lf 12214919222) (lf 1237127) (lf 1237127)) (lf 125906229436549) (lf 125907840311429) (lf 7047274537)) (node (node (lf 11879456909) (lf 1409091) (lf 11879456909) (lf 11879456909)) (lf 130304007577771) (lf 15906480269) (lf 7449747505)) (node (node (lf 119309428072601) (lf 17047249022) (lf 119309428072601) (lf 119309428072601)) (lf 32988906012692) (lf 6510288969) (lf 17181941996)) (node (lf 53330676293661) (lf 11732696719620923834398) (lf 141302345375905) (lf 3326247))) (node (node (node (lf 92918464454789) (lf 98966247473176) (lf 92918464454789) (lf 92918464454789)) (lf 96218610196643) (lf 44535120453641) (lf 128108474212521)) (node (node (lf 15944596496403) (lf 12080242740) (lf 15944596496403) (lf 15944596496403)) (lf 4228243495) (lf 53331750363153) (lf 549504032302579762)) (node (node (lf 14698111123) (lf 15436734566) (lf 14698111123) (lf 14698111123)) (lf 531454995955236886) (lf 6241869907) (lf 9445881521099733975230)) (node (lf 123705863938201) (lf 140200551833775) (lf 15369789603) (lf 3195205))) (node (node (node (lf 112710479126669) (lf 98966515908636) (lf 112710479126669) (lf 112710479126669)) (lf 468400752277372964) (lf 8560262138234951729288) (lf 7315693645)) (node (node (lf 47832446984211) (lf 125356540198966) (lf 47832446984211) (lf 47832446984211)) (lf 4362477615) (lf 14430134419) (lf 974903)) (node (node (lf 1302559) (lf 139653278580836) (lf 1302559) (lf 1302559)) (lf 106115288719513) (lf 69825498701915) (lf 3260675)) (node (lf 11476967587) (lf 141300197695665) (lf 130307497435301) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p2470949 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1be456a4b63842a23325b0c31d13692d7e37e86ff11f52d7618e835a96b70f242054b59863a26ba5abc5db0c052d5610a834096a708c42ed860494830dbc1b6810f14812d4631d865112952d3e34c874a95931be45644b4d81e214621e5c3cd079602aa5a5c4d309a223e4455895f0ec20eb44da49c19382195c32088b2938327044534b499072195c4234a01862e28021f0c3df07c202aa5a3c11102911d8e03480cc8ec31d8c3708760851b0a342024b4589ba1b2a5a1c6d1067d2d06078857b0a512cfe33a82b8967b088415582c896770aac1044b3989e215f428b4b3780fa076c0be4b35905a1dd400547e190561f82599c2d70d892cc607d812e965f01bc14f4b2d89ba1b223c6c82b0f192cae38685e30de9283e1be8a0e965314ac29684fd0b412c9e1888406964b142428584f70ab12c8e1c1834c8ff71fec24a4b2189ee141a58fc0e7067d2c7610a864b05092c6e33d873c96330c741af4b178dca140a58ac4f7162715242824b1189be11b2504c37106de0bc45044b0f86520d2a586c5070de60d2a585c6ef0c5d2c26193834a960f0d243798506960b082c14b4b038dc20db2580c5d50bae268a57ac04515e92bfe07b80f30ef92bf610a89a495f713742374af98cf6181a57bc57b0a5d2bd6122828295e703ec385835c95e307841e34aef888e186a576c315061a02aa3e2c3090f8a025a566c54115992bae07d812c8f2b1e5404b4ae9888e172e2e7861689731bac2e584b90a052b9e04382d08ffb025c3fe882d0f252b963478abe95c709a41b64ae1837e0fd256fc23507060d1256ec23b06952b6e26e85b295b308b44694ad7822a0dc256ac6ff12091fd63fa849495a7173c2f64ad1808a0a12567c3ad06d92b360dc8acb80aa04ca564c6fb13052b1e17c8404958b12fc0be4ac3826a0a5a560c26106d91fde21d86068f0312543c087f6957f021c1694abd885e15242814abb80aa15140974ab981e204b255bc2af05a1270e0eb89c2956b1954559c4dd08d92ac62ed8713089e196431549b58e1226d2557c63904a209fa556c2510c8a0a02555c32f07860e721e0c09707821f663cc88250fb12aa606380aa8f3f002c0768775105a1e7a553c43b0a052a9627c85089547176c21a86590c092a863288888953f08dc2208604953b1c8c35683c90eb92a6e08780aa95330ecc1f74a9789f2140a54ac065086e11fa3f8c0c705d202aa3bbc7770fe21252549c6a10b061d3a548c5cf0bdd2a3e1ae835b01fe095c12a877c951b20c43bc4a8b860e138c3654a8988aa19742284a87873a15b43b24a858cde1adc17a82ef0735267638283b30d4218fc4ce4a83816202bc1f94a818cd219ac2f64751833e15b42d0474f8ea21b343a74a7f8da21b5c3a64a7d8da617c20f8c19503e128860f58a2094f729b40558a7982a20f5c1ce4a6d855229b253bc4350c0129d635086c294e71ba439e4a718ed22782537c15513e51fce3f9849494db0f541cd4a6b846a0d22534c22d138926861ed89a094cf1654387875e94cb0aac1d04a63875a0ecc52e839c94c313dc2824a5f83be050a52ec7290e5e261252dc32f02a20f5c51343c7878a0f1a52cc5830e99295e0c98a3f873a0e840cb8a3e94ab0f641b74a5384ca0f541b54a518aaa050a527c6ef0a09293644888971132292e3b38a289493160c2d84a4787a20f4c0554a45853e07f41504a4387860dba520c265015528fe17680aa947b089414e4a3b89ee1c3c2954a398bb6180251bc227069528d611d8a338d16180a518c227068928be375873c945b09a414e4a2b89f60cdc06e45bf889e1c4c29541f18b7e07c2514c7230e75289e1b78a258dc20e72511c22d068928863b6840e943f10d43024a1d84c20cc41b84a1b8e520e7250cc3cf0e221d7250bc5cf0c6a17c250ac01f0836107423f4a13864e0d12508c2c9059612fc04443c7878e02aa507c265140f281c1e583738dce0dca506c26106620daa505c2e71413065c0554a0787960daa502c30f04ca0a7a501c4cd099e1202500c30f015527fe111834493fb0f241ce49fb89f214124fcc70f0a5127de34587388f8720c43e149f58dde140a4f9c4fb01b927c63b3891293df15540a349ed870a0e1c45049eb833e05824f4c6e7068d279e351869b13cb025c24a879510621fca4f1c4230a0d2786391873893bf13dc29549dd865a0d1a4edc7290de927662ed865b0c4d275e0cd80d9023127560db83f493a713dc29449d189f21bd24e7c67b0e7127361288618939714f44a249c989ee14924e3c4fb0a0927161948344938707a405549c18c86252a4dfc045026126f604b805b0f2620b43c449bb8e12186436d835e8f3b1fbc3c3c0970f0e1e724dcc20304e526de0ec81ed015526d6128835a936713dc29749b18e1226724d7c215067926b60e283f0935706fc1f845018a021bd24d4c00f003209023bec00b012e1de441887948ef7002c3be877a934f0c7419f49a5863a0d024d1c00b092a1dec41587f493430f7405547c58f2620b43e2499f83c6074c05544a5894a007a4cec2510c321b6c1ad499b8e1603ec29b851a9333095c3518618932f04042c283b1132b146436e835c9327136c2bb85b2932315d42be85ae931f263c29a853f1289263e4b48539128d263629a854310dd262e29885350a7e25144c4c4350a05261e323863b12f5) (ReplayFast.packedGroup 6 0x4c41949098e761c9c39f868f0d0e243c611801d121130a61958886984f136c4f24c258af611142934c238e761cfc39287270d1e004a610c01b003a206a60fc30307e5307600e801b10cd306e00e801b1055306602a8541156930561268c14982f15ec3af4c1584922bfa609c4c70f3a1132608c70d0d5a1892607c8a911461df2606c19b01b2047a605c07d059130263758504980f25cc1088c05925a25543be428f848a0d7c0788143051e0512601c6ad0bc219e2208c4110fb61df2600c32f0556088413082090dc60dc41b6810f07aa02ac0348313052d2ffe08581090282294c03480aa97fb0f0c1bf8bfb080a0c34576810f17ed2fee188838908092fe622080390d220b4a5fbc32f06d60dbc370871507360aac1384bf585562e5c00e4bf3866e2e1400d4bf192ae150c4364be997d2255a5f7c9430a7e255a5f6c8790a8625e25f5c7330ae52fa629a895297cf21e42a2894e93972f9c4e5886897cf14e42a2886e97cb2f8c4388545128d2f8e2a1853f10d12f8629385290e26114a5efc5dd0de92f7619b833509452f6e21784e709812f6616282c300752f5e0ac873315552f5618f83210ef52f4e399815d15552f465e682cf179f12f42844bcd897614225e5c733125e0e725e4c32f07b22f1e397839a978b017c06649fd8e5e27f252bc30d062a295a5e1c5d10dbd28963738a24951315fc2c187fb0f021e5c3c285d30dbd042619b84fb0212056c06e4a57878e02ac0a8839893730cd41d0493f829605042a5811e92771bcc284493790f608544494933863a0d72314c6290dc618b2497c15f094524ae3798335124f106c284492585520aac40580aa923f00dc0444909803620ca479c53f15b522960508a56803f213c00f488790aa2292433c83510cd20de41f8886906721044194831907a20c2417c84d105d20b6429882c905720dc415482590a22092410c8571041207641c881c903720ec40d4817908e205a46dc727178523062678a888953212c25447db90921f6a20ec043083910464218410908b01044dc4455899e1152228c4cf08a1114e26784529017212c405444d898e1132225c4c7089511262638448889b1054226444b882a112a224c415089112a642284a8803b00742544013802612a200dc01b0951007e497801e914b24ec00f486790ce007a443c8f3003d20ce484801e9063236c00f482f9256007a416c937003d20ae443801e904b24cc00f4821927e007a40ec8a5003d206e460801e902f247c00f480b924e007a3edc925003d128e251801e883b107400f44118822007a20fc41f003d126624c801e8837106c00f44218842007a3c2c7db0f091f563ed87d48f931f6c3e447bf8fb61efa3d5c7db0f551e3e3ed878e892b205c24a4097902e025a005c81700151f8e40b87e28fdb205c3f6477f904a1dfa27ac82b09e91eee41587ba8f6b20ac3da47a790561e9a3d0c82b0f411fae41587ea8f3720c43cd47f390621fca3bcc8310ef1201e418881c900b20c440547df90621f7a3e6c8310f991e4641887908f2720b43c947f9905a20823e0c82d0f811f9e41687e68e4320cc390479b905e1c822ecc81b0bb113d640284f48f2f201c27a44958ff2125204bc79b012d1e4e3c980968f071e5c04b400b8f06002a3bfc77f00151e163c2800a951f1c1c5474b6586062d92520c38114812a763868a9c94f70cbc53d49978e16265a580c41916012a162698a84950f1ccc5434a57814e295a513c32f144d26663848998978713e42b94a958aaa2a5255bc687156d2a4631a8a90951310745444a6d865e29b2529c32f14a507c606481f097830cac51b4a0586fa281227ac41709e9176620c85d88d57132c355458f8992163a216c413085910ae209842a89cb13142724bbb87b22eea3f8c4d30fe128c61958a3080e300f40384073807a01ca276c4cd09d913ae26684ea823700fc08d411f807e047a08cc03f0231047601f811c93730bac4dc4271808209c235ac4d30d6909be020826e84e7010413945a189a21682221c41b08851ade26986b68bcf10842f3459f89a2167a22ac41d08a9114620e845088a710742294075807a01d259fc2ef167d1d46268875093af00fc4eb4bad89a213345d64bbf8d422ef62e78618873f0e7c04b4a8d80162a343d24bbb8e222ee639787648f330c8418f82130ef50ef63cc83bc976f03ec1af4bb584ce0bda3bcc77900152ece36286c3176302e43e24baf80be0a5a5d6c5c312ad2eae350874a975309441404ba788321b7a5d2c6c30d961a7418289e4974715ec3b24a0b818e282a5d0c6db0bdd2e7e08a836e8eeb002c10e8775105a1eca5cec5ef0db60d025cdc24506bd2e66155839a972f1cc41cd42ad855a08225cac717022e0dba5c9c6ed0ebd2e4601f804110ae1c441ba4b8f8222149a568c33b15a2052a5c6c32f007e01041b54b8b80de052a5c4c6ef0dd619e25c3c32f170b1cc4157839a9707216c10a88729703018c0a04b7f8dce0e6a5bec16107392db65b6835c96f716342c489e496f31a643614b7396e6025a5bbc70f0ec92dd604b81c916e71e4c41687ac96e3134426685c88a5b0944350861c8a4f149c372852c96df0b4c33982c896db03c40a24b6b8eee1f725b4c0f1008a050a5b3c6590c012d9617e83050fb30efc3ccc7d9012d0e7e412879887330e7c376839895ab)) (q (ReplayFast.packedGroup 6 0x2c6c2f74b35966a1f742154de18d660f443ae4ab995720dd2516c3811459377e05883c09bbb0e0408781489bb7052c0ca81469bb31eec3c14dd785b60b5c30c49f986e21bcc4fc4dd588de11a429c844c9ba71b6c4d74dcb842208645ea8dca9ba3038c19f4dcf867a1b6c2f84dcd84221dea6e5c33f01c61de26e2c1e11b893726144847c9b8f1b5428c4dc583a202aa6e1c0b101661b2a5c9c3cf0e2210242038b930fe13706013842c9b7f02cc05785b09b7b339428b4dbb82a615ca58fc31d163d36e622385169b6f0c7419e4db583ee0cf26d9c31d15e536c604e80729b5f084419e4dad888e14726d5c1c3026136a612682490ef9369e13c812e9b471c2407d853b088e368a6d2cd030f29368e1af8da18dba146a6cfcd0306bd36761d9870516b9366e18081c707e936662c2857d13c9365e3ca87830ef22f54070833e9b2b2e8419e4b93832a06645c94d93819211ea6c8c2150be9363e1818d8d8c96085413f4d8b886a142a6c4c3b51b0f0edc4f24d85884614226bac63f1ae9360e352869d13c91e661a18799067d36060198039053935fe26e863d14e935f6122861c9af713dc4c44d7980a613846b84d778c7a35d635186c89ae703440814d718c7a111c2364d6f8c661c0435085ca977f18cc5df4ae98e061a845744d6d80aa0c743848251155a0d7c109820d15fd35ae016879e9ad3160c2c283c09acf108c2f64b9397260dba6b2c3310e2a09ac1ba4d638e7a1ba43014d6189ba16c26afc3a507e135765d586d30c2d2ca61f9874f14b206cc0e386a50d3a1c7c4f28c3f184e12dc2d641a58a4e14ac59486f3034a2e526adc4470c39355638e8d549ab30ed417f83f298c719f46314d578d422eac3a7871d1869355638f89e49aa710942324d5181e2149a6a7c6d90c2d35362f086f49a97141c01981469a931c7c3a44d47886e141a613c4e3184d351607d853715e61b7428c4d4381ce2b326a0c4450a3934fe22386169a7b137432a86c89a771c9c39d4d398b0616b269bc1c507e534d636a8cf89a671aec2f74d3198f60e9a697c99915fd34b61818c309a5708a411e84a49a53176c31545658de614120b7c235164505b628485ff0e7901de2aa8506805315940b7816d005201da693c3b11a4b06cc1f84d238ef234863f484489a330bac68c4d1f84320d0268ecd1b110e2e6619a8b989a370cdc0aa839c9a2f1c1468b4d1984060ae268bc31d07660d72521c32f1485345622487eb0fe91e7630c8617049e1e742244d1381b6047a102c6e70de21894317865d040a09ba688c04901ca04ca687c6d70e952a6e1bf83cb06da0dbc1368a9a9a1b0c9c1bd83709a1713c427989a29a130adc1044d0786620ccc20d4d0581f203d43be4d0386460c943bc4d0188561f7c3c54cff81f60d8267ec43513ea181267dc3b30e0a1d3267cc7030b061d22626c7030a2e31343a44cf785e609ba67ac23f103533ce08a84ff0b7d33c618189d499df19ac36f49e78d961b1427184db13cd33b6045817c99d711342364ce985c20b6c13f4ce78ba217b2672c6d90c35087e59a821e99c71fd42e9877a98d31fcc6508c6913c9338617d83b507dd337e3fa87eb13ca16342244cdd810605f266dc20d0ef13366083813099af0c0466ac1c107e9334e0d880f70261334634e874a999f01542364ccd824a0a02665c4c509961b0a64ec5d3193933264ac893113c9331e1d683f0998b13f437a4cc38e521cea660c35b182a0d7265fcb35050a087e3d9821e997b07043c14cbb8bbe181a65cc049042e0a1265bc1af07e132d614281f7050532ce0dc812c8ffb1b1436582e10ffa1392658c963003a004c00d8886983b1c9c392886d00263072657c04f036a04ca656c6650c49242648488bc99570c0c654c1c507e9329e45c868f0d0e30aa652c6ff11a9328e18188bc99430eec1dc8794993f08545ce4c9d841e17ba64dc32706ee0d1264cc1b1192f062c0964c1d90da1c943938c1c992b082c13f4c3f8d9630fc2718794992709fc012828299231de43bd87950d3e1fd2647c055050132362eb861a99170cb41a54c89864e0ddc1a345818b0216ba643c34b069a0c9c1c84c858ed21db44bc49f193e2246a641c4c509961b22640c1c518f131fe20f84210de931f617e82df05c609fc2f586c498f7002c3e94c79898a13242d84c7792ca1da44864c758a2a185a639c8ed0ed2235a638c8d312fe31be345873c98db2a340834185830606143a641cd96e60732635c4cb09921d225d3c417174d30fe36586c509b630fa634c6a50e9529ce539860698c322ac6304c678e4a1cf2632c2390699318e33f87f498c3004c00e801b1039317e3f7844c98bb1a84380874898b719f42e885ee98b31b242d4874e96cf1a7433e86c4886310c45b34c578e4a3156341873c98a7103c20483cd15d9314612280f106e9308e4878c22989f18bc4af4c1b8026306a626c4450d321892625c3b5076e1e0a615c8e11855312633786b4988f23e400e8013003620da622c23b0689310e21185f098830ba435a4c3f8d3a1fca61ec44508c929663818a5897571c045d54c3b8f061fac2254c398e12094431c85cf0c3530de10086f4986b15fc2c389e49867013c0e181329863015432a828496172c2c2974c2f80920a02610c013184130b60278305050930ae00e801b002620c2611c01d0036) (ReplayFast.packedGroup 6 0x24cc14280d102463a0a76fc4f70de92cf600b8b3d0fe12fd65788edd05ea3b5c7698335146e005c0088a6505563b5412281fd05920be44758d8d12f91fc617a8017002229941558b9917ea1bac3f881fd179a0b423f8c0170022299415582f51daa2bc42f18bf517321bac76e8bd1073205440be86e10dd61fc43138c090a1211d433242f5802e0044532808705ea2fd276ec26316753b6e1d683ee9daf3b4c45a4af185562bc45cc86e9002e00445328bf50fee3b4c76b4ed9859e0b2433d820b0bdd3b5e04386eb179a14241688423041625f450b898095e30bd47698af0967b0bd4505817c95e305f400b8a0b167a2bc40d383ad116a307c48c4ed58452302c1684ecf860622723fbc2290d1a1fda6fdc303115d302e3428ece937303ec75242f58556005c0088a65066a021c03e801d078e26842f289b90e62067453d83e31bf60bd41638678967b0aac00b801114ca0cd41108b3d1816021c00e85e5137237ec0ce80aa9da7005c0088a650e521cf4768c68f0d0e0072767c68d00392c460298b109d9b05dc0bd80bd01153b2e19483469d9303ac5ea4ec78e4e1cf2532c1590e662f745324ec5860a0bf461a4ec38e52315c39e8689188d3b06329805518620a0454885f5193a0bf42148ebf8ef21ee412e4bc787922f1a75ec3c507313aee220893a9d7300dc49d4eb782b205e275ac08305a53ace3a682e30e913ac6374875e93731cc44dc4eaf85520b22756c7331d5705641ce4b978ce62e5a754c1e100f205f2753c0d102613a9602a81309d47084c106877a9d431e3c3f74e9f86fe0dba5b9cb7303953a765d18d609d37089c11c888696770cd42f1822116753a6618e870904a20d7a74bc15902f53a560ac8bea9d27191c3644e918e521cda747c38900d20502544cba7151131a63828c689c9f013c6d54cdf882a337a5fcc43d17f138460288e4e97ff00545ff4d15882a3452600c01718012f2e00a8bca9a1313dc7084c838bca3422635c041008618a234bc4cf09a618a2349c693093a1a5a544c4c915112ca62c18b2898d331ac6344ba599962e923fecc830ff9279e64189e699bf132466f4c9189963242746c3a515c131f63258c7c97f300dc5fc4e4f8a822c42726c4131c9d386e3818e4c9ad313246b44d838996360a613c4c5184d36662648d98932b1c2c4ca4d458e16351267fc70b19fd2dee2648b7a9933150c64c4bff87022ffa61ac4c91869353e3838d4e9a2b132468a4e05802a386a59ac4131669342e20b8d0a98030e046004bf5866a2fd2504ce43141135d632d8e0495d30bf46ba46338c662ba2495c33712552a763b48a9c97971ccc5e54baf86262eba1b3c6e706cd10e632f84389c67197c7194d09866a3422218c5db0861229604d88a49cab154c73a4ad78e2e2b5a642c7171ca927c664289f098071cac6014c118bc23042610c8c7184137f63988dfc923f12f448f48c18086230222ac04308a9114e02184529d1705f40bb808302aa208273bc967002639da744c20304e1369602780491b493a1e11983489d0b0abc1d04e8380461e7a038c0c500e114de07d853719653a0626e863d08c939fe26e846499b70cfc19e80eb19b539f6120834a9cf709446d14e79885208642f84e7792ce007400d88209ceb1b942824e7391ba396c4714e718d0e1cfa715c07b00720b0c2604bcb82be0cdc00c800f094e2f2c71583a09cdf18f42238d4e8d8f02dc05a86c69a9f353c28d4e6d84d21c546944e19862e3862735c3c31cd30cbc1b64baf845e2eba733c67b1acd399638b819a9a2b160c2bf8d149cc7197c3004d298cb634a21b3c6f306ce14ba72ec3c30e523972228c04308a13986197826507aa0db272fc5831ac139761978aab03360dba72dc63d0d42380272cc5e304c6189a72bc4430a11395627f81150a5d394e26f85b095df05540bd46378c6e173c5774e5189be11ba727c4250852268a726c58314b21b5428b4e4b86e206841b64e498e5e0f643ae4e4780660a5a722c2230466107a515c155145538ee2208e3a9c8700fc02083709c830a64018829e9c7f0c4c02f8e3d845e0a82560c331158138ee54f8e398dde142271bc4fb0a113396672851a8873019c21c847c833703640cd4e358e020ed4354874a9c67019c11b82a093ff0cac4ff4e31967e1d92717c7291c0538b6227847e9c570bb415c4e298786101a713c70519421e54712c5870e99388e3808bbe9c370ccc1e58e1b0155388626984d10eb5387e69a85189c3b173c31986189c37044c1b74e1980da0a8270bc1c51bfd066e0cd811a88e7189c239862e9c2b15542854e1381d2012c0994e118a8e1412707c5930e5a1d7a706c33104d60dc2705c3310839382600780190485030e14c80c30539381e1d2891895af0ccc56b4e058bb608dc112841d0c55380e194839c9837223460d437386060fba1b5c37306d5380622387030b06185c36987489553064c554462d8e261974227862c9bff01542a081329bfb1ca43998cb09bf70bb41788208998b1cb43878cc49bf30cb46fbc385068d37d621b8b0c9b4f369c1af4df3842a0c8407083409be315d42bf85ae8f2f1fd43cb871d0dbd37be12282969bdb13742d64ce38ba2338a6f5c10b13dd37a608887170a96277a6f0c70d1bc128861c483111441379e0b3816b0b6537962ba857f0b592a6e38a8a9a9bc7))) (q (q (ReplayFast.packedGroup 6 0x199410287fd07f210041ce8a5115a326d47848c0c8ffb2b441d683fd0ff92b4624f80a7080a0e740ee816101b227ba3f8c9b511f2194c2fe890f12c6134c2688ee512ce256c57e821516b23b543948275099e02a417c83fb08060ffc6c68b1d155e0914022895f0d2e1994102839d1dd621b456887f102813bae57e8b1d0046363418e86ff1246130c7978df3009e0eec6d44ed59986258a764ced512b526d64da88c69ccb0db4732836a9bb30dfc0ee8404936b17f44878963191223841e18729065e0e6c1ce884b093e029c04f89b502c224940108083146e21b4656c1dd02f928de0b185fd12c6194c491873d18de19ec4ad8c9d042a37cc3bd85ef0f9e0e9c6e949b58bfa243c4b186531912238419783c30e520e7413a849f0152128424b80d902aa2fdc60d837f10da039c39e8c6f0cf6327c4ad45fd92c617f447c8a370ca60c0c4da83ad195a04841978729073a37644708729065e0e6c1ce8a9912ce02a42508e210e7a066c33d86c50d42257c6b282b905862c3a6ecc12107ca09d405483390726231c5fb8e21033534de26784d3040e080c3174cad875a26d413a886d195a1ca4197839b073a127c05480a70942125c4638d37183605841d280d911c20dec5fb4d378e52212c053809f03be346c66e8924995b0eb454c89670e520cbc1cd839d136a168c181865307ea32b405b8b1b0d9532b643684a1093e0edc1da83ad04ea248c26180a9014e312c1cf87950f62072c0b181610032033c06c82b917ee0dec4708ea319b632567648342946f258c2fe88f9136a0c0c26684d109a61ca45dd8967146e21b460f81a7035e07042e186530986154439e89430cf601543628283196a1a843528c4f9bb2097251bc9b5183e154c0d384cd09a2170a4dac3030ca62e3c4da8c4f12ae0f9413a8923099e130c26884d30e522eec46389670ee228dc59486a112a6257c08887170a4e14bc39c854f0dde1a2c65649b5875a26d454cc4d109a62a62627c95706061344269886d1a6e0eb44da8a998e461c443b249b587ca2ee22fec3e512c62a6447089b512ce17f45dcc771198517f61d9834f06060f9413a84cd09a226741f9895f034e170c2a985510a8e21b41c889430bfa254c62783448bfb0c0c3298275041609fc1228f150d2e1cf42fe8664936b2a6447083030ca626d45dc86e70e1a32524dac9630dfe2a6452589571dd60c0c261835d06b626d412689530202307c0df81c7073e1f441d483ee9dd70c0c3298923099e130c26986db064a3bac105827f050a0914128835112be0fcc541870d036618bc6d485db004e17c44ad4eeb95323baa5a5c7670e752a661a7896304ea0c7479c89571532259c3b3872316952a661a7830307ca127c05480a70942125c3a083b31b3a2a641f183f31e2a0e940d388c718362e6468d8cdd10153ce64b18ee10dfe0c0c49184c3042a2bf46c68b1d155e008c4af8f3b12ce1c345dc8c1f1e7224ca79dcafd06062c740118d8d1246130c1d98d1707e63ce654180d1036636a279bc6d518b93cd6115823f1cf713ec20f4c4f8dce09d426780a909a61bc4193832b11f209bc73d8c4e9e67174c0fd4f31840609ba797c9b515e6254a796c0f10a393cae26784d10a6227245f44bb989a2134c5dc4f2982160dc24d5c3a513553c9e05c89e49e4b1ca439e4efb80b21e343c14b8f971e2fc2710c4cf09a2151c77d4daf97aa36bc3bd4b4b9c422d2a791c23b161d3b6e17c8eda9e4315544f14f1f85820e8264ac95f0696094464a4f1d84a20d6278dc3291e330dec1a34eb5845e3ad278bc38313ba2c8c4ff823310153c5637086e9099e134c1228251189d3c4e26784d30dd21b843174e279246130c1af83591c9e0ee41dd8e271b4a340c140802b025d3c461c28eca9e1f03c4786c54b0a4d144e289861a9e1739e43cf4f09899e13443898f078a9627224dac4cf09a2134c4da835b06ba257c12280f116153c1616b82809e070dfc38b811114852e3e26784d10a622e3a4dcc4cd09a217042e385470aa614c40d38953137221b2780c20b161d3bfe02a816b02652e3e5c78be896e307ac5b84efd842a0a0277dc71713913be6194822d06953bde1bc8a689deb03441af4a0380de280a5dcc3ad17713bce21a84789de32eec47c4eef864a03cc1af4eed81e2133c26684d10b86149c0ef895301f621b2775c8e106360d2a710c70d1c412c2e3898b0a9dd32ec44af4ee78eda07942e34ee587923b8e3b4876097632ec4770c95b0e523b5e39e8ed58d16231a5d8cbb1118d3a0e1c189fe9763173c31d86fb121e130c3948335055608845cc8311178e0eb41e182cb12ce23e433d86a11782238418e835d13321d3c36286c3031a2ec262cc22504421a525face4b1cc202aa5a0c1a707e50d864bd821511d10d661b086d106b12cf617c83ee95e31c0c4714a8d8db61b3c1ad4a6596821d3251bcc5907e51ff60a080f112651fc62a78c0c85eb2a346b940fd802e004453282ab05ea3b5419a81f502c628dc7698af10bc63b7476b87f1075a2fd4104820b167a0b3c33d8961127223ac4be864f1d06261437c8ed91b221b6c3698dd306821d2c01686a50ffa24641d383c3078e1f3c3e88903015a1dec1cf80fd12651ff63a6830307e6363414286cb016e061423084ad0b521ff2741c64f12722f1c5e4891912060c0c37f89a507e6) (ReplayFast.packedGroup 6 0x22ac06d86e70dca1b8408c80a910da0d9c3b6880b12a60a54470827311f21c6407d831d06be091434b865d1cb909ce08c896711560df438a827312bd0a564b182950e79202e06d811912ce1c4c4af863b12c60d9c3b689570dc21b9439e867b14ea137458989428fe31f541d343678dc23cba14ac8ab0942125c1c18adf14461a52054c11912ce036c4b188ab071202a438b871512a6257c1398a21118d09ce350863b12ae2e3c2c18cf90da61b5430c8519048a03c41b5411992c613442698ee28153036c45583890dc21b9c1f28963040a127c05480a709420e6c1ce81191a320ae400c816103ba3ba420286970e260a5408f8140823322ac1c48963093e029c5fd8a21034e07744ab816101b204644a98be90b0635844a1806f13dd046626784d11e19036e26780a90942134424b84d306ce23e413987f11bfa259c06d811910160e741cc86f10de60cd4317852f0572257c5d88952901722ac1c484971bfa127c0538b2d07360cd419b8161101607745c04b2d92c622ac05484a1165a254c70f86970cba34dc4a182b90a722fec51081a71cbe255a70fc96307ca22ac10280a90942257c5d88ee905712ec635089631156248c5fd8a21034e07744ab8f2b111a2a4c2c18cf91be20eec1dc85b10e3a309a596c96307ca22ac10284cf093e02a405384a109a214bc56884ff12be05845d881dd17f60ae208cc8ab0712258c24b8dfd07ca081424f80a9014e128426684d10232303406c81611dce07744ab8bfb080a0be4596839b057234dc7744b2d899e134426986f10de618bc292895f0a9e18ec3508b2d1285046624b8dfd1156133c05480a7094213441ce83990de60cd46898525057204dc5fd40db892e37f41b380a71c3e275c08c80db0739387e4b184971bfa09cc45584cf09a6387c4af8ad10d2e18bc32e86ef1cba1db439d4e5d8ab2141270fc3670fe2259c784886d0d4239744a9853d1e76255c2c18e1e9e77258c76ac76d1da93cbe39d89629e1321b447c80fb1cba254a779c7850fdd3b7e0ee8bfa851b08cc1a6427386ce3b7c139884511f23c44470824516ba3c247794273892e37f44558389099e127c05480a709a60e641cd86f1066a0cdc13981610c4a07741464ef392a6258c26984d11dca259c47c83b907760f9445582051246130c25088451a323bcc5fd8a2112b6069c0ee895717d2191c44685831be216c42718c270f8a2d9a76fc24511f222ac250849710da37f472e895301f60d7c18d831d0736238468c83831445397672e84cf014e134424b8dfd073a1bcc19b81190a5d397626784d113ae26ca5b8c6eb07350d9e4b1872912c62a644b388ab06fa3cbc4af86a10c76133c2688f3b048a186430e85cd0da631745b88e5d06ce3b7a72ec8ab06fa39744b14b7191560df4797895f12c62a644b38f3d12a6160c223895712861db42ab8b709e7b133c268811106ce3a7a79dc8ab1e730df47354f2f9156133c269826906da1bc43174f1781c203a43c24ef39156133c2698ef29e2b154c5d64ef38bb6196c3124ef19156133c266865f1de53bae78b88aa988b0ca46224ee1875a28926e4c8ab0cb61a5c26784cd086a372455147b786fa0daa005c00b0f6e086a713c8e1118e3be4455c205115534ce10288ab04d21a5a535c37914d52fc6057846e977f00ac49184c307e224cc5ae80d103021df60fb877c946f020c0bd49b58416249621185f48fe31344269872f07921d922fec4d109a61be437f8ef112cd081613a80a909a2134c4b185fd121e26d447c86ff040a238449289571dca1ca419489671daa1fc4788886d1e5e1b5c5d58a5912be254c51b89d715a209bc79881fd07360fe44e24a3786520e741fc83468fe3081447083290bfa243c3f88df710d91fc60548275136a0814470832912c61ca41d6839b1e620e742fe890f09a61344772896711f2194c37f812113ae28dc3f8835f177e03ec369874512a61864568895e8fe326d410288e10652258c39483ad073a04844eb80a904ea0e6c79888f90bfa243c26984d11dca259c1dc83bb0fe2194c49289570dfe248c261825106ae257c7278ad10f06254c3f585830a32147422584f309ba015455d8dd5005a36a25dfc9b5040a238419489630e520eb41ce812113ae02a413a839b1e6223e42fe890f09a6134477289670fe2194c49289570dfe389c07d895315a2257c3fe8ee096171ca46374ad1899e13442698b0a946f17f4487896309a613447728967040a23843f889b511f2194c49289570dfe1b5c1a883531c4d26e63948962924b258c2fe890f0eda26d447c84cd09a217042a889b912851fc626684d10a621fc44ab876d0b811fc62d18f2b17e21b9c6fb420592c61ca476b88c7136a23e44b184a1093e125c4ad8afd0e52081443680e701d228dc60d420592b626d447c86ff0bfa243c4b184d309a23b944b386530ffa257c10a8ed50eda255c3f882051e120eb44a98a590b061b4c699874e8ffb09445df4205815226d413a89630942127c24b8729173209bc4ad88f90bfa243c26984d11dca259c57e8b591daa1db44ab84cf0d2e1994102839d07362b44784855512a62fa42c187fd1836212e0b581670b5d1ff642580a7013e077468d814300ca24923f8c7f1136a23e42fe890f12c6134c4ad82151daa1ca437f8275099e02a46c68b1d155e0914022895f0d2e)) (q (ReplayFast.packedGroup 6 0x1bec48d81210dee25e45f681c515a62bb44a7865700aa385c09880e701c203c4592842308de11ac26b8445089a26cc3f487ef0af620143d585af0af2041c2ad817f0b412bb637c86fd0a9225c2569c6f90dfa29844b84ad1807e010c2954aa99726286254dc66f09512a6634388d294f7062c0984a57831e3582523c2d91b2d29061228a3f875a0daa137c1fd04dd28be5b1889a9447305c6b04a21866e007a40cc8190b1d282e2d9855d0b1d282633d860294070c0c1fa44a189ee128204fc09f17e9280604f8a0093ab027c76949cf813e3b424e1c09f181503f604f80fc9373027c55449b7813e38120d2c09f0349268604f8dc4933f027c54d4967813e314a009c09f0025006e04f801a92c7027c5f9495f813e2ffa4adc09f15d9255e04f8c0092a7027c52b401d813e00724a1c09f17f90f2e04f83ca9247027c50543e1813e0f82487c09f134123e604f8a4691c3027c52048c7813e2822455c09f1385223604f89b690db027c51f4735813e29ea1e3c09f078d02ae04f80aa8867027c4cf406780ce10cc71646978d0e39da21fc68d087d192e21e850a887f08f421f86088bfb381c44b456b813e2e1c5f9801318fd134e211850a89a3108c59244cf818a032c14f44cd963617b2261c2ef0d6d12be2b586f4894315244c4449f8da22d5224bc0f1148511de32585ee86cf078c0be420592d61a2c46441f98b5e12bc2d840a7865e0dc204fc5fd1c4e029c0fc89b912c6027c39e41f98c76191c4af8dc912b5027e33d81f912ae029c22b836712c6027c4878a8b040a1b1436582e309b63b2433d890f13720eb44b184c309a2134c39d877115321d9447c870d0762257c3ca8a910b9e1f7c10c842b0bd9081648789b9075a258c49184c309a2134c1f382ff118e1a2c39d895b0ee22a643b288f90dca36dc1d882190422365c282855510d907e60538367013e243c4b182050986133426885511de217044ad87670c8e259c1d983b511f2273c4af8a910d42084470e86c504b20c1c3dd8c4a814f26e44b180a71dae256a053c9b912c62c6c05381f9111a11dc46341f99286258c0fc8a2f0a09029e2f4894306ce0eb44b1849f014e128426684d1092e1a5423b888d03f2133c2e085050e6a1bcc27d8b7c899f027c48783a5128619441b383ad12c6248c26184d109a6255c5f784ce83f3027c48783a50ca20d9c1d689631246130c26884d30a6207e44ab84cf8e5206fc5458ae109ba264c4798d6105fe1b0c2ba818f0e8e27944b3869b0eca1c344af41f98a620e9449184c30a8e154c4a9886d01ce06dc4ea833f068604b4709830705fe07e46824477928619441b383ad013e243c4b184d109a611dc34b84cf12ce1d9c3b046978a62258c4a18367075a027c26884d312ae1ca439d87710d2e1d944a986e50e1a14244af84230b8f111c740447792c617a44a1865106ce0eb404f890f1246130c23b886d0a8a171c4ab8729038a2a2c26e873b1ac2384c3658771031e0f9c17f8a991b2e23e41088db68b8f258c26684d10b821d9c4b384cf8766171c47c447792c6134424b84d318121414285873b0dca110c3b280830ee2077c0be436792c6027c4878497118e238444684771bfa330c39e8c6f0cf6256c3238a2111f20c741ae80f1099e254c07d810110da0d9c4a185391446255c2a98eec86cf22ac2aa8e151406108c32e83669447191c54584c309ba1b2c1f682ff11e635843ca857d0a2a201423284250af1133e26784d10a4e13dc2a3852f0e1e1dc2510c963013e243c46384971bfa31bc4ad86470e7a19ec66184cd09a2134c5dd89670ee2171c22b85510b86069c1f98d59060e273c4af8bab0d4235bc2e7871d0e3e1d3c36185ed095a337a4e7c8ab0cba34ca2e3ce2112a6134c2688bbb12ce258c24b8dfd18de256c39e867b1156133c4a1863312be09a438a862f0b9a1bbc6c285ec88ef258c04f890f118e22ac26684d107de0fc423b830705fe069c47c89cf10da06bc0e28957175a38842a885c712a6250c3b3865112ce288438d8bab12be09a47894a2192c622ac49184cf0986134c39e8c6f0cf6256c319895f04d21c5431785cd0bde39e41088d96939f11dc47c809f121e0fc40d3896311c2223446388ab09a2134c1c0817d0106273c2a987290e762eec3b849cf92c622ac24b814b1812142c0378c6f088523861d283f1034e06dc0df886d1e2a255a405c30719a91a5e26884d316ed11de04f890f07de0bfc1838db7177e269a1b3cad312bd0a5618383f284e702cc36440db838e02a618383f4813f258c26884d3013e3b944b3409f8152036c4a98eeb11c20eb44b184cf099a134424b8dfd078623e44998b5d01e20914568852712be18ec3508bab04ae09543a786d30ac61c740c68273052a027c10589a506ce21b4073888d1dce13dc2a48b2502da00e4221436792a613442678f0e813f03c4568895f0d42134426785270a6222ac14b829908ee152c4a180451246130c04f886d00e603cc0108d2f0f0a13843fd86c3096a11ba14ac963092e37f41f2820509860fe439c867b176509ce4b182f907f6273c362411987063b2a06dc9631daa143405483ad12c622ac4ab8be914b2160c549871b0da61b5438e871f12be0f0c28c88f901fe03ec4368f1111c22d7412286970c62196c32e895b12862c6c26185ef0bda084472640a992c6) (q (ReplayFast.packedGroup 6 0x248e031838104d20dac1b88ad11246050256ac063028d2aa63938bfc8e6f2cdc39a40718e6e01c456486fb1496260239bc73700e234245af4a9d8c5e230431347378e6e2a74533c6fd12dd1cde55483d90dfa01c43b387230dee299c3ae8e0f0d5a300439b868f11912aa637c86fd12e22a76684807094471da43918aa893ab1a3c15c44d18e6a0564117831315ca004a08bc0f1184901c608b86fb09a21bfc4808ad5130201c41be83cf0ed22c9c46747598df61bf44b6411789a21bfc08b88fd00e21bdc3ac41178dfe134456a81170972240a08bc6f700e22b5426889d50dfe288c2a1850d0c161b4413483cf00ce0df41b58ac115ae0db4078803f022e280466f8a9d15b624e4443894d12fa008426e833f01c20cf41058211052e1e1402287ef19d52b6e1be8269079e0dac1b686ed09ee1da43af85238a461412568c6f104d218ac720888c953b337c2a186cf080e10143b481a712fa04b419d8c431275288e27b865b0bb62a7c5118903107e1da43918a9d17de1bd45ee8c46944709a41e7837d19aa0db24eac4d100e21bdc5af875984d23ce22b5c72b17bd019e13484f70a9233cc227865d0c5a2b44292862b182216643ac86f10bc631fc033801289a313440388ad51232244c37b86fb122e1bfc47786fd12221c8c134856b12161374328873d0cf61b0c34c88bd0d1e1a1c6118599177515ae39184f70a92113c31685250eaa1cea268c6fb15aa01c413a86f90242303c268856b130225d439181c5162a2d445a183f501d2038451188ce8ad713dc37f8ad500e2048436786f70ad623f44bb82690e4627544a38651164a108c55884cd12e52ac6134865b0bb634a471d888d0de915ae37f8ad500e209d437c81210da207142b589030e462c5447a8651067e0fd407480e11176288e5928c6f08462ac41f8456b838a1b442b58a23067e0fd407480e107e2337c03882750df20484592842315630b640e2854318f21bfc37e83071562063c1cf88150f52163c083855d02622ae656d89bc95631b3c6b085b112921b042f64a2380e209a437b89d58a92113c32e8a4f0c5515ae038826915aa048437b865b0bb62ac454f862719aa1ab46628bfe89a3303c27b86ff0df62b5437c86f7074a305c2b584d112ee2934465872307b20cbc39e839d170e1a3c0ac8b928ad7260444a88cf0e4627541ec847918de2e1c2f344d195aa303c58a81c50a861bfc1d28c1709ee01c437c81210dee2ddc55c833b0dee13443b9894d14ba0f6451144d199be1b3c37b84d10e4623344a488931dba358459283d9065e15ec39e84bb17223a542b54c1789ee240c44088bb0e461cf43478687182e311a55cc1c50a8609a455c4d3387b20cbc1ba4ab987b20cbc55c4cdf8ca2191c4a44b778cb6176c5bb8a9f0e461bd466a883f17ba3b0a66ac269111a34a2607c6fd0df62b5403881210dee2d7c4b6896f04d21c8c1ec832f181e0e72629c2650155305e2cc8e94981f066c1ba4ad580e21bdc56a8ac904d23ce46074abd89ee2af2607c6f918172ee44c24b8f8ee21cea589c73317f922361998e0a893f1bdc5c7407180e2127c37c88b7116a12e63b48a2880ff02ac03f817c80e301c424f86f716261dac37d86fd0dfe292c481898112de21541e7859514ce383c3b0872b0d6632c4446854709712c4e58980709803004c00d801d105d2e4e00d8013003a007a038c0710e5e2e4a5ffcb2517fb110421d84a917e7006c00e841a972701c45c98bf312fa193c10a86fd12de13dc3678be894e319ec5384bf580360074009882c972701c437f86fd0df61bdc5f9890313022e4c4b74bf397da127a5f7c68913c12fb63b4873a80e31bf437c81210d9e25e45f6897109ee01c44bf82150c9e2fa66c285f080e31be437e897109ee2b240908071129e015432b84dd177f36142374bb385862f225d8c7230ece2ec252ac32f14a92ec61ec8a66936726bc4b5449f893e26cc52586fd1a1225ba5d6c2451b1d127e24f88b5093e246424f89771366048419c83930a8607145d686ff0dee240c4a68055065e0f641b780f102612eb637e8b1512dd2bb657688869727176c5c7c4f708f31cbc5c7407189ee10d432c8549089e11fc23c8d4700e12e0600e881696fb304c2354b77920629745c74b2d88761422576c4370a15127e4d981210e462bb424f88a1115e229c37e8be5115a13dc59688b1038a384c6b0857b16fa0e945bb887a96fb071436883f5067e0fc419e80db05fe03840c78211181d2dde39e889b0d1e1a1c74a8c60965b1bf445684f70dfe227c37d88b30dee176c5c7449f95da127c5bb86fb122e2cb44ba4b77893e2bb44d987230df6270448b8b7712e9127e57689b316fa127c4b98913128e08546fd8c30893f26cc5768b7d0e462cb448a890b042a241c37f849f01c22c6c7604b2d838a2cb409086530d9e252410a84d189a217c25bec1210dfe1bf439186f70bb62e0447e896909ee1bd4198833316fa007a5c0c5db0dfe1bf439186f71702244447784f7171f0cbc37a4b818e46194c5bb4b7d88822c925bbc30316ab1cf4637867b168a230a596c30318620fd419d8e1695db2bb437e8b1511592bb64d98b150e461b3c37d86fd12da2bb44b582150c9e378a576c5e90cb2176c1028a7693671be445b86f915da26ca589c6f915db1bf4684897093671be437e89710dfe) (ReplayFast.packedGroup 6 0x80c5674d99912a336e2238888998f238c4a88929111e06fc1d28c9515c20fc46928dd0968735cc66d4b3b807a2d0a582c3030ca62ca2101c37504060e6a569c8b9074a21f2567c37507360bac13844d19e361342533c01f0472232a268c53115a60e04268891b1226152c488858304d21c545a644d195a609a438a84d111ca25544968a671122331c1c0832f014e0db409c83ad07e20fbc17c82ff052e363c1058b5e94cf1344569884f070209a438a832f1366027c4658b3b175e007a268cad309a2299c476887f037e0e0413487150a62029c08888e30b0615546b088dc94cf0e0413487150a62331c5338acf08a234a46e3893d113225c44a7897f037e19341fa83f11326358406d82ff05f20eb46cc8e1f18b604e45824dc78e2a09a41c08dc71c5b06fc1f883ad1cd1331e1c082690e2a0e9443e832f014e2cec721809f02162ebc4154b4d9c1e1b545a680a694cf04445338e1f0366331a6e3cc2514ce371a70bc0d10f3d383e2c182690e2a29643a483ad0d320db43788a9c9b8f1c541348acf08a234a41c0853102420cbc053836d02720eb466f83ef17620be414b820b067a0d0c36b86db063e0c8452c89451e1625aa567c38104d21c54037865d145a0a7c10582f9067a0fbc18d8ace94cf14c41c082690c161434088854f15ae387c53783ad07de0fc40d381c7028201140318a67102d13465dc84d095a71c54298834f0242383c46b890d120e246c450891315a6371c4418c95123234942a585551222242c2c186571ae6336c0d68df103f216c43fa832f0e521c7467c8a590316146428e84ef08b21bd454085db1229336e64a8d2519b63acc3c14d73837a394a66dcc950dae1b5419f8cdb0a321e946b94dc795a6383c489891b1142235c2988907121a1c541a7812102c6152c2aa84511222242c2c18dc70b5e07e42d884df1c421464716818b1c2e2962716c0d70f4a1ea4402839f1d661c7c2bc4e218dba13cc19f833d042608343cf4e178e362e3c48c4dc78cae160c483890d1c2e38840c08dc7030938867108b749c2f02d470b86991a7938860478eb303921b5c36a87af067e0cf428c80d11d452b4e70788d715a62ee42fe4e17816a014c1428283042a091448a85db0c5d383e5d68c3a9c1b363c1fa83f11ba30c046254d8f835606ec3c14d259d462d7a64ac3211ba130ee5dc89768fdb1fb43de4c25876e349206bcd730206035c19f4be5898e30ea5d8c4151c3624a25d6cad3177223ac2fe88b515e32bc444b4b5f992a0cf25aac20f0ef52bc60df8a0295a72ee4563c8d1136603f459b88550e6a1bac39887330a12106c21e801289a30cbc38a88d1136603f44438083166e05f409b84d094df1c547064085810a05f2533c65109ba0bfc70b49f989f23a524d9c32f021629ba491c88d14f202aa446c71504da0f541ba44d1827e231a24fc7251a9901c60338af111d9019e033875900e21bec6e2887480cf127c37f8b5f00e22184033854d14c1127e033888d0dee127c13484d10b2a248c08883810a9a27e2491c07110ee019c2688bb111191b3e0aa80dc80cf1bfc367806712051b3e24f84d1124604443678e1e9247019c0388876893f134424f80711b8a216a268c88d07b201c437e84d110dd019e03380710dfe248c43046cf87b22232033c0671b8a019c44683d909a31bf424f88ad04d20e0444686f71c3e2e34560810b021e20bc6128baf1191019e446849f00e2216c03388630ed20f3c1be8b2710b9019e44683d900e21be4446849f10b6134443886fd10de1c8c37d86cf0dee13dc0338ab117ca21a466f887309ba036c73c8d8508ca11bc2268ea100ad134639183a510b221741978edd170e382c5c8839d09a2219a24fca67093e248e6e28b5e893f299c24f888d079e0dfc5c689b302220dac49182450ca605040228ac7050526ce37e89b312dd299e03888771367223425c849e8eb7004c00e8d8e893f26cc3ad8ad313661d6c37f807114ce176c24f89b295a7152c0388bac94cf152c43049b38dfa25bc37e888d0da2299c4d9888d0dfa1c8c7104a678e4601c437e886f12222d7c37c83a5111e23241ec832f17221cda3adc75b14c2299a455c72b0e5a00723adcad316aa22343b387230dfe1bdc70785950eb61acc5d8883f11561712707c7670dfa1bdc5af88c91ce20f6439f8e0f0d1e30025aacb550dfa38b25aaca6116aa2b4c37e896b042a2d7c44686fd0df21b4419e83a5111e23241ec832f17222ffa5aac6fd16aa38b6530891096ab29845aa4e2786063a325aac6fd12de194c18186fd12d222343918d8b16a9388663788c8975b21cc03886ff10c209d419c839310c6223437b83d9065e2eb41b649f78ece27da569c0710dfa2984437449f893e2232503c22f11a5248e1bf8dc904da281a446c6f90dfa25c403888790a962b4a1b8c38104d2248c694888d06e1387e1c0826906d5385e609846c9c171cbc68d4e05888208f43034dc983ce07540554a33846228ca6e2c54b14c1363e00d88669a6f0ebc17f83ee99d7076c0554cd58026006c00e882498070abc6014cc591961a1c5c94c2584d20e045ef80ab0de2305e3598a9c981f1cb45fe4bff8e5e1cda5efce4307c2238251ec261147901e611b807900752dde1d686990af61d825a8c05d02952b6e0358ada968701ac0554adb83b6052a568c3031a79))))) (q (q (q (ReplayFast.packedGroup 6 0x2ef2795c2d705b63c9e687835a9e3f324c02c4cf5845633d2533c2510c6d28d632c85db146905ce78f8c3a82772394533813f02762c3c07e8329047205ca78fced101ae2ee445a89031e32152c29883b3176225845824f198a9625ba78acbfd0a113c4e7878aa50a12006c00e84a90026107a787c0370885299e1a689dd068e0cac5334ef39de6112a0b9c173003d3c3625b85f499ef18ac31281fd19ed3c2605b8b729ddb0ca4775834b0b9a082c2f84eeb8652276a5b5c0b516d53a863dd825a82e7055406e81730dd63c7a716c2390695383e34c82450c51366636f87450c3135ae30a874e95bb2b744674b4d847e08ac40e4ad78d422b424c7c02b03ee1e7a463c31f06421e7a39bc33d06860c7c1908d6a81af035c6054139930a1ca463840d782721cdc06b83270702263c77588c6931f018c01e8349044639ec28248c7828e0d24743803f0446391420d85068d7f18643698c5c81af035c61d41a59e6e146206bcbb912322ee439b83810272035c38a8eed15ae2d3438a8381118e03c408781a5131e2b6c75041a59c1e25ba06bcbb90e6e04e40d28e2d1dae25bc2c186bf00de035c0788d988d7f25bc2c188eb0bfa0e0478480f10a321b5467c814b034e0fd435f85b09c5b04e473a8737070204e477688c7021e38b40348ea09c5b231c08783810296076c75048c78702051c0a28ec100c6231c3798d070a0d069639b838102721c5c0d289ef08a5383e2c185190daa383a516c2690e2a196c6ba8a2c969b38b429a8b4c9c5b09a438a8381180a38b44474b4d8b0604e439b83810e2a2b5c1348b4c95af09a438a83810222069456b8a1d15aa1072785c06f086a197c23f4f098702051a778c03d028d27be1c0806f022227ba776c03f0082029a775c10b028d2906320844714813ba672d881694833cb452041a582220692773c72916362e72772c18b0a313b8e6df82829c830f9c14249799c4e23aa427c1511c811cde4bc8913115e0cbc39b8f1911c91cde49689551b8e22444658977109e1cda692cc951a492eb60fc899113c925e67688bad177222d41978347158e25e44754ed78a6a25ba5d6cbad1da32ee448c4dd7896a2cd25d6c37b17592dae05c85b095e331bc43e4ad98b06296e28c8a0789de14124e0c673180125e62fe8af092d310dc70a44d186021e0a101c32f04050bd66fe886c827325a44e08381027223b41938ad9069104e64b4891b12f213444e0854b12e2260c2988555129e0bd429889830aaa253c2238b390c82215c1c080f10216043c09c851d0a36353c2c286d90c36091452d8a071bad296e4c1894f088e19044b2893d052e0a7417c866109ba279c740869b0bd235c425a8b6b1b810bd62238641127a0e041a7812114b622640df83a5192a0fc41d6836b048a186c36d86d90bae0cfc28b851b01d6161417a4a5b90ae296a71ac4f301a2146a6ebc82111a63096110829706160c4c0554c0591c60e944474a1384ca0a5a4b4cc25138225a41c08a13045a232a4b4cc25122613444ba89c111ca301407881110aaa25a429889470c82111c3508d4e980b25d42a5855512d214c44968955070209d41a789470c82111c7688891074a325452085890b1a38d476b83f107de069c0dd8141008a11b423584ad005e2c0430d8dd703ee301276bc3ad0e8e35f41b54ed587ae283271ac3a5192a0d0c19e80eb0dae1b6c18f8e350c363b4e3bc87b904b13b464278a5a984b30944e08dad87023882612cc251b5a160c2a589109b5b309426889170a623b440788111122215546d6890a9da33094268891713820e04298854b122215544858641088e290628b86d50db21d34520861a9b0f018c7608141039e02aa52dc3811d82294c52d83d7015530962688531177215546c380f1022230946ccc98112de1474223894c9b0f2ee44e084d10a62152c06b8c258b0625ba06bced31b3226041c08a53069e04846c38ed10bfa309406b87a707023b241d68a0d171a249c0318141034e31e42d883f50172312a769c3811d82294c52d83d710aa02aa52dc3811d82296c6294d999b32252c44a81bf1ac136666c38e691da6146428e86d509e2131c6cc874d0e9238d40df83a5076e1a9c1fa85b103f23c9a769c945111e06fc1d28d73184a0fc41da8ed29da339a400a895f0212069c0558c79015a07e476883b7076a355462e4ed383f231e44478d550f0e37c43a486a70ff53b461f883a51526223a6c3c8d911be237443f88e3088e19040df8e010d4e1aa470d8b391ae607e46c34ec98d421d3a761c44708d5249e20f89269d8301a40ed814099d7073c6754ea19cc202aa745c9571191314e5c68c5306d53a2636987430c313886193834693833c6c4e04cc7865e0e6c1b682eb1d1127065dc8919177227044bb4b438ea205da4e0cbb909a20d3c71088eb0bfa261445a85310aaa27042a58e690242331c5a184cb1d1625725a1cc250b06225c5a1894c9c432ee44758bb9116a2ee44c284d11772152c2aa89c11c42132c4ae89511d1738044a04e218a6213442aa898102c604847104e719b7e0a12710ce6912de25342c184471c02386c59c851716221a9c35483b71c4227941f481f89cd3105420b89290b06145a729c7a9020539060e781728e6f1ca439b4e3b8b0a1472706c8d31ba303f47454dc7874a32546928ce11c192b3e0578b728407) (ReplayFast.packedGroup 6 0x147257bcaf71ac13fc637285089fdf1054209891d1d0224d26e6c3db05720e826ddc2191b9916762ce8dba9fdb1c4413283df06e93fae0bd80bd02ed3fa61a58e45845a391400a800d002e206a7e0c4fd0b323f026d0c70b1b413f9e1ec836c9c870c9c721837910713f9631d86189fc71d743b3859e9f370e4c1b74ba38d9216c434c8ba2946b18ec32986510c8e22cc45388b1146a226a562cac50e7919d670d8c9685df19d417786b4992f12a400d8f9a93d73a6c1a644338306325a15bc56d13d501fe15882b7003a10cc03f4fc79d963f1c1a54fe18d322eea7efc71117762a1c4f54fdd847e0d2a7edc6751a313f661528f329faf088c5874fd599c617c27e9c25f04113a163988e8485eb05ec0bb808700fa0bd27e8c0fd11753f3e003825a9f9b0e944754867802a00344334fcb874a06ec5af4fc986b60d7412b825515fd3f1e11683909f8b160c6a24fc38dd613ec1018a7902353f0629789d70ae53efe2ad8bfc9f7b1ccc37a4fbb8baa185a31ec63d0c7e229a6d0c0fb1b413ee61228e229f6f277474dce9b11a136866d08af29f6b0bfc65e4fb3885211aa707c0fb1a1e383c1ac42cd9e1e110c25d82cc9f63197c67e4faf8882142a7d6c6a10c7a185a7d5c0390835394e3bf8e528efb01343be4fa98a1613e45fe4fa7865e2e1c756875a939f273c39e4fa58e2a09a41ba4fa38826106449886470be1081e33b82070bcd343e3828d0f15e53e6e009801d18fd3c9e0c081850dae0d720c4c6a5049a3c9a0c3c189030e29fc1ae4f6d9eda22e2519c65b14653db6318863b0c8e3e6a5a6c9ff169902d619d80b497e30e945f84d518e1235421b8c71506e1027e197809e8c731c2431c4bdf8e222f7a268c3a509a12eb663c8bac9e773d4c79d4f2d8dfa3db2532c06714c92e3e3838b8e92470cbc4914f09898a3c2235fc7010d7d022624e8088931f1c044c74ce38832338a558c71515610dc632d8370813f390c04f4e6f8e0e39ba534c38714d1361e0068d869d131b3474446398c723cb2533c70b14cd309600b8c2497bf0e045ef407980be01e23fec7010ff92c660338b1882270ccc0894a79865e29e27d0c5551a8d3e7e383863688f31c4423c4b538cb62d4a747c1e71d1d1fde2ef87f69267019c4994b5d80ce2d72446c32f111934ce3888d3294ab1c4452a4f0f897a3c3a798c2eb1e613e7600d841a9f37239c4748a338bb628ca7ccc069052d3e5e1bd8f7513893e567a38f5711993e4e57888929f230c8419f4f8f8ca60a0a7c6c6c50d9212c427241bb860e06ec1fa4d5f836e357a7c5cd0306b93dde07881429a2f345c1f889a71eee36da5abc65b16ad0a560e0829498a331440984f898ce2179a7b3c1af1ecd2fc61f783f1060e0bfc5f84f878f76096273ec6950ce60ca479b800f003239f27c2c68918412e0600d801317013e0e392872718353e06347873e9eff08e45874aef95de021c7974cbd835e32f27bec413083217b27bdc05505053de66fe8eab19610c6615483189e5f3cbc398801a9eef060405a41138226053c06e4f7593ba088a7b9c4d916f53dc6034814a9edf08042104f6d8c5e111428d4f6b816211b2534ca6911993da620a84190c2d2d3643d823310552b8e11a8b4c903b1c545714223903a08b411182331035207644d8239044e20727b3c1c10f293d96481837911693d8e1268da49ec30ca41cd446788ce11bc320844c8fab1c7438f83a90faa1fea7afc3791d953d76111823310cd307660e868f10b93d6e16f86189eb31a3c6114f578d121cf2401c78f1005358e3458d629e6b36fc09844f597aa13d436f4f15848a3c36022829a9daf1a1c15782ca9da317743014e1b8d1e1cf26e5c7790f16016a6cec0b1004a365a6aec71f0afe1d32605c4b31e19035e06b8c0a99f71bac39987311e2902d6015893301a202d261dc43518762a8a586c435161a30ee79a85068efb014c6d440b587de0fc45ae80b505ae1df2268c3f51a4a134206bc0d718752fc60d58b5e931f1a846ae43ed8442098c14d428d870e0a3206bc0d71da105ce5f885b081131a1c1578ab705960c4c04440d782e636f45dc80d719f623ac481812107da3b5c4c743ed9dae0fb267dc0d717722984475854b0a620484481898f07db0fb44b74bb19b7a238a594c8fb1cb623d24c7c3b3063a0cfc5d88d9d1a2e26ac6db80d1131d0fb62c183b3176236747a98cfb132e386c3a781c707da18541708be50ca22ca25afc7950f06372c5af42f185e20e6a51bc159146d172e31a85ca9eab07dc12d428d93fe277414688329ea7132c264874e9ea308bc14d4f4f845e088441b4f4d9b7a2352757c30b1d5d36f61c38eca82e705cc61d4b8f8a6619142238dbc960b160c2998dec94cb29944994173960a05cc48c85050dd62e3a7a5c0fd0de61bac27c84fb083e0e6c32582af00253d2639486f309f213ec79b82af0e7a1a3c60d4f3787363cdc1d04f479842315c4664f458d0e12a27a1c4bb0d293d062f18f3f866a276a79ec9c7106d33ee29a8583076633ec36b871d0e3e0d6c4cb874f0b620b846134b0581ae3cf45dc88b512060ecc49c896112de14d45824f3d82e6298235fc6a10d7d3cee6c18d550e953ce63a7874d0e3e360a79bc19d02c1140619b85009c2f092470b4f2f866e0554742801a9aa30944321861d137611146a84f2d84a2)) (q (ReplayFast.packedGroup 6 0xfac3e2494b8e82168c17288e900ce24d44a58b1512da160c52c8ef3075a21d476f80d6920305a444a88530956260458488cf0e7a1a1c5f98bf486c31e0c82a89e482d32cb44bd898713020b94474895d02d221d42a180e7037204b44c98c990e52245c58d8b9d0e761cf41b082190ed2233c45989830d0e1a3c4808df117ea338c6b3cd67154905a6596898713020b94474806712ba24d46e2896d0a6a05a41d28f81119e245c3b48f2513061a1c34781ad17ea252c82dc55513f505a66e2896d20b615540b4894a835b13746f28b050b0615dc2d88d73035a360c77886c882d324d44ae82e511d22cb44bd80670a6a417448b84dd130212e44c18b050b0616c46b98169035a2d7c19f86d71d65417629a81bf1d1a036c6b082ff0b0a2d7a82dc981181227ec46790598e7a1a1c3478bf4965b2cb44c050339b9204dc5074f0b8aaa3c2a596d0330dd62cb45845039a0720564766505780de0e2415050559b76316a829c25b16b92d1e2a78b46a0a3103c2048315078d3ec62aa8fb0a07f0cd41e1903f1555326617288e9074a06e44ae893507ea357c6ce833f10160bfc64c831d0781240607880f501e625b4480871706fa290a50dc3c70156054450d504f871240ba826c9a11d7a0aa40b882cea08f14d482344f580ce13d267ec55519f9291e19f831f06860714096813307e20fd40c580b1004a291a416c49b1d2e056401a8ecc85cb2604792872905ca20b419488cf16161a3c3438bf506963f1c8158aa50472155422142e585ca41344c083f9119e0ca4394839b1e4a0b0c1a5418987720622826ccc313013e067c088cea097112c5f287e9049a367a824c0f7035204b2823ca6112d93ac63718eb0a08b0b5c609504192ea1db47c0cf810e762c26393872517e90b964ee8b0885770aec17282b8905b32244164add881e10241e68a00905b20b41938adc905b410427d800f105a25d4282855113023c942848bcd0885249633d8924a0830c9c820482d905a2602820d041119d20b641690438b461d045dc482d905a260a584d043069920b64c08b090e22233c11d882d09f63bac1038bc8a08720b44674f9987020cc41308f9917bd41061a5882d8472089c416503f86fa0984732503d9d7a05e281dc4351c2940e662b8441154a004a81bcbe50a3940d629984df0b59270e4e18cba959f0fbc13f828503060b7c567503398de233a6efd03312ba24d407381b71b3a357c19f83f508660c7416c8ddf026536760db80e71abe0cfc1fa83b7076a0c7c1a18d9d026540ce29e854512da12844a54fb598960fc47da83ee9de7146428b80f51de52dde37d8641088e2dda818c1c3009e16cc05c82849f2310bc70a455f81c23e42295c55f0dbd13fe17e8305073d043627f810d0a5540be207840703ce0f1a5f9c15902f60bd40418bdc820b0d7c1ad818b02092d2e21b842f17e52a663948b4b0e521cf42a885050de6142c394842f153240aa7accf59117940b6254801d0026006c20d841f0a0540ae4fd85051eab1b9464b470384f23d520d2c703034940a6351824f0c39409e0299025860a0a0a6d5c0511b55408e07385369eb31a1c7ac502181f614f437f864f042a2bf407080e906be092412887790fd2112c28d86d90bde407e6eb85f09ef719147bd501d833e0e7278ec2511e3a18e41af82e31b492dde07d8da11a9e2ddc28e501b875a2d72589c731162520063f08800a0331cbc1cd82ef0eb9405e39886f49e7f13dc79f501588462a5a73dc5db1546262454f82251cf5404e2c1851c9a2f0ecc68b50119cca28927f3c7111fcd3c2636286cb0d463c2223ec47d09aa1b227ddc69b1f75403e1e38b96a01b0abc4a982ce9d7b26841548ebca0171a243ad4a6b864e29aa804c4f913113fde346868500353f7635d8aae9f870b0c39e4f9d8cf63c927b7c5190a2e04045f24ef18e921d3c16c8d54984b098461240d3825a04c401180ef01aa034c36f4ec39eea326a6e6c72f1a3605546e64c7f8e1a31fa743c03f1de131fe332862a982f099c60b4c0f919a285c4674b918e461cf203fc32700fe0d1a0bac19b02e9090611f824085830d2c7ab8c571fee05b203fc2c100fd22ae284856b181e1bd21b3c0551d850b06193874107b21cbc5878d1b05823f745c882418456107a03fc37b06f21c441938741048234241ec872f161e0e6c1ce8d1b14f23ab41608b911f8601fc0cd8927124600d41b34241848213dc160459d80720d2a160c509064e1d041ec872f161e11e468d8b9100723dba120c37b06f21c441938c7f0a1214142ac8437085e0b0458788ab04810b061938bc1069616740be82c1179131fe38883270dd613ec27c8b091d0e2f047168c7f007e01046994e878e220c9c1ec839b14f207fc2cf8e309cbb0c9c1bc8e86986f20b431a8824915722ac61b4677832a046a2cec327068e0dec72e832706960d1c1bd8c890a1200e4217859d0e5a1cac2548f9c8b3b00e438883270dea167433b8bc88b3b325c2ce81f301323fac0ab841a9a9b1cac6a65007831a24ca802c1e91b92035a801c6fd088e190430d5001842a0a1253dc18314f5109e025842708dd3ffe25985ec996f0ec465b4ffd929a2a8c4c04417882a105c28d4ffb84d22074378862a9ff335844a64b6f810600ec5b78bf89fef13e464b4ed18d0a3b425cfc333173d3fd60788ff38af6) (q (ReplayFast.packedGroup 6 0x212416f80ee8c1f0d9c37f84cd0dba2bcc07d835f05be13c427986d9002e003400a801f0ea2208422b851d0f7e183c128825510722a6c55c841115b204bc09880e9005600b45674ad986ce13340118025004e04b44d28acf8be2071441e885102de210255cc843086629ec0118dca9537070c79a4a5b952200bc2f647bf85be115c2668017001a005400f80430082210c424885308961c343f787eb0f7e296c41c825b1a5207dc428864718c617ba52dc7eb0fde0b7c1b388431092393c12487830f0a012453d47d798d611d4284475188ae0d9c07d85831f8a404c28c83b907761b7436a835f19f2185434c885317ca31ac727865d1071149e1b380fb00821ba4370871b0e5e215c67c858320261a6428c84730dba05a430a835e81af302406b40ef838a1f6206bc0ef099a005c06b8867001a005400f8043007e1d4442685270af616bc0d381b910561f5c3878b428faf010c01f89de8ea303bc1b386ff099a005c06b8867001a005400f8843109203ec3a881c5132e04b409885b3004602cc3eb883d14b60d647c583f305ae1e5252dc3ad065221544fd893515351f5e1b380fb038a04b40988023132e1bfc4218849063a36cc070835f075e36a455c43bf908621243ec83bf03861f5c096813100461dea467c0e91a3d1d46420801701ae219c1b380fb0dfe13340068015003e12fc56c8856897f2fb442a40ef899a005c06b8867001a005400f8751109a296c60484bf002e003400a801f109a0d9c07d80a110862bcc6a28fc51b660c8c19285a7104220f409880230efe1e8c07789fb02c605ac0b0885507e238bc1e48840897f27ec1d68017001a005400f80d710ce13343a8884d14b602644678855153605f439e84bf09521a1c0454a9b8142005c0068015105605840738e2f1079233e1b386ff002e035c43384cd0ea2028442680fb0132069c0f98131109a005c0068015003e0d9c42a84b910ae160c80983bb077236fc0d28d6117c91d46021803f0a4e15ec4ef870f0ea23b844674a5b86ce1bfc07d812d0b4e296a54cc0f7036204b233ac6310846110c2f6865d0b9e05a206bc3670dfe19d406b803d007e215474381430802330a41fcf250d0e20fa33ac017001a005442a850513f61c8c40d86f30dca19d24eac841130712e442a44cd899a21524c0c1610ade1412266c4cd1302211c29c8d0910992606266853113aa21444c0898293ab14c4021803d086a262423d84f909ce315c2544983899a14c44c188531e4a19ec4ea8423085e17b42e685050086010437284f9153618ba4eac043008200f458b850308f61bbc26a8b790c5d260e2988a99008600f42e78f250cf617b4211847b09aa29d2266c5310086005c006803f002a007c29a853f109a211c27b89df0b7e1b840b48b210942108c4288c370b9e13324c0c631008600f423f84350c8e21424aec3871d0d20fe34784a88b731bb439d4367907e0d9c01f8041002e0054006832f06ea0f0c41983ad12ba219c2dc882b1abe06dc41e8c1f1c8516e642a832f007e01041ba83c31a662ee442a8729002e0054006832f0e7a330c40d867509f2056474a83a10b720b1475b495d807e01046998857002e0054006832f06ea0f0c41986f9014e00f4421884901ae34341c0883d1072154c6e38a5f105523a61058c4286cf20fc01f80411a661c541b383ad07860d8c42a8857002e005400681690dee1b8437288e910561cf4350874f0af6206c74a8e1b1e8923a600b8015001a20cc0b488e901ae219c6af883d138a082c4ae885112f72c6c548495d988a20ea474c169002e005447488671abe06dc41e89c51e4a082c33d8a9110a2307c57148e98aa63a1a1b3c8e9107e0d9c48bc8550eda330a1b3c717109a245c29e8b8d0e2a05a437086e5007e01046998857065e25741bc88390c8614142a88509108e108c1b3495d802e005400688330a7a210c424883d12ba20ac4bac3a51b39257642a89358146005c39e839b1d5a2e5c4ea84a8922f395441a48e9907e2e3437b803f008234cc474883506fe035a474c83f002e003400a801f007e01046998b8d11d22ee442a48e9907e1c540b483e506fa20e4321883f0e2e213401f80411a66215c2c185350e2a05a437b88431092069435f8a9311d203e416f871d0e3e0ef461381c30b6123a60218041007e31743a6874910a60eb434c87150c5e1bc41ba48cf8e261c3c0b48ec910ad017e02f8f50912b0e248178409062e0f1a43acacf07e90b96397875d0ebe0b9459f839b07320cdc15b42e580320cd415b839c82d3260446782e502d225d42a98f250d0e1a3c4fd8bf485cb0b9444a8b4713010b964c082e51f96245c7c0816912ea1d9c4c1887511d2257449a83a5036e377c1f88d59193225ea7e5cfcb13012d1e5a388ce9f97233c0b4904099330edc7e54b479e4a1a3c3438bf510a62fca596c06f02222d1c5078dc895eb0dfc20282f912b6043c0a08af506d52c26394894314da37224b6c393071e252e1e1832f0735240627183eb860a1b2a0b4c1690a62411a0b4c169112a214c4c083eb13061c8c4678bf320b10fae4808b2d130e05a444a897b1f3a0fac2118aa51276142437286eb119e19d633a88b38d0e1cf21f5c2e511d2019c4ae89351b2217d467385ed1166086410886d30db2233c4a584dd08de1b2c36180b105b630d46b0874d030a) (ReplayFast.packedGroup 6 0x99c0b4426384c605a2135c26b02d1113e22781688c531acc0b446278d5a05a2312c6af02d1178e2f1816884d309a40b446238e1a05a2310c71302d1187e32d81688c1f19740b445e78e2a05a22f0c65902d1176e305884484e3182c13844cd8c161ad223ec62f02d11156314816888a7189c0b444118c5605a21f1c62502d10d9e305898681df18840b440d38c3e05a2051c62302d1028630585e6813317840b440438bb605a2020c60b08a900fe3058660807b182c22940178c16198a00ac60b0e3100361b380990dfe03bc069803d007e20f400b800d002a215440d8b0b10a2292c39483e506ce0c741a780a30142010c02088431092005c42b83e30d6e0ecc208893510ce1bc437388cf052a18bc7e48168807f005c00680150e622154459881a807b03bc1b386ff013220f418e80d3007a210c4248017001a00fc00a882b074a0cfc68b80e7104220d42a98143034e0fc41d6847d0e5e15941ce44bf88161024188838e8823154c20844a983020fc2208c03d007e297a04cc099014602842088835002a005c00680d30aa625741b380ef007a00fc0a181df10363c8c4288b0f041611f41948e8507ca0d3c02180410a16293c4fd8c090846247c79b84a9073a285c1618bdb07c631fc429447d814200544c0441181de0d9c194812107ca0d3c30740ef81a6245c42040d784fe02c414040d390aa035c06985551076003441f849b154a2c2c22140d381ae005c0068015003e1334021803f10ce034c42680ef10421c3c27b85490a5e211c42a857b002e003400a84b9106607146b040ef86ce03bc18e883d064a0c8c36b80d3109a1bfc266801710ce035c0068015003e1d44759874d07760d4c54d84110f7e008c0168549161e211c25f847d16f91efe097804b0a92211a3a8c0d3109a035c2a48847008615ec01f84f70a5e1c4c0b4801706ce03bc18e883d0636219c592842308fa0d2a077c0d3109a035c2a4884709ee03bc2668017001a005400f88550ea2034c42680d70a92211c27b84cd002e003400a801f008600fc6b0857b0e7a1b8429747518cf6010c01f8d610af614bc389870f02d235fc42b460f9f8e20ea23ec4bf04160d9c00a8527142e11f2293c05517511486016846a897f005432b864d08fb2b8c42843bf80aa30c45569045050103be00b8867097e049c23e883d01de005c433800d002a007c0e2884101a604645a48839108e2c3c1058c3105020b5c1df447d86ce1bfc266801710ce12fc09189a5024e003400a801f037220ac0e288410386069c069884d01ae010c4218849007e13dc2a4884708fa14bc389870f02d2215c3208521075a0ee46b68527107114860e18367108621245ae8fc9005e11bc23585a91ad511f6069884d01ae152442383670dfe133400b8867097e048c4d2820b024e03cc0068015003e06e441581c5108206c40e181a7008200f4290847d16ba183c41c875105360c4441d475186ce2d740fb8843109218c43a888511a3e3f243c287ef089a2aca3a8c63106ce010c0208843109234a40b48fc90c2700bc57d460f86ce210c4248213182911f61b380171082003400a847d0772260c410447d88fa2d0a25fc00d002a005c00f8867037207140d881c301a60d9c37f884906ba0d7c16f839f0fa203bc1df883d097e04a41d389a68a4f005c00680150dce1b8449a881b06221dbc205447d909211f225fc4cd002e003400a801f10ce0d9c37f835d06be03bc06982df077e20f442684f7037220ac0e281b10386069c0218849007e04bc07480e10822095442987130a5e2d0c23ec7410fb10efe423800d002a005c00f81c5108206c40e18367023220e41288c13183103be069884d0a92035a069c017001a00541b386ff099a007c43380d70a1a15643a8882101f6034c09881c513a9034e00b800d002a007c1b386ff099a219c07d80d70a1a156407785190afa16144cd85270ea2208422b80d315e60d6436d8323064a11f441c83bf0c1e18ec56c8411150612fc420460f88961fb412d43bf88ae0d9c170825710a6112c38687e90fd61f7c1df447d86ce210c4248f6281a7005c0068015003e0d9c37f84cd10ce03ec06b850d0ab203bc28c857d0b0a15ec4cd85270ea2208422b8843075a034c429844b0e1a1fa43f587650fbe1a641df88391c9e012482543bf88ae010c020884310921974694862b10a217343238c6315b217b436184ad0855034e00b800d002a007c1b386ff099a219c07d80d70a1a156407785190b0a266c3a88843109218ec23e88511e3a173c41c8ad90c1e0d7c4dd86d7063a0c8c1928d0305c610443bf83bf1ece02c405987a307ea04b42d9816b01a5183e22b884905be18544de80b104e511f600b886706ce1bfc26680fb01ae14342ac800d002a007c3a880ef133618ec28c85850af6149c22b8043007a212421a860f05be1854309825110722b6432f89bd016211f2307c435075a005c006801510420d9c4dd86991fe21d92077c3670dfe133400b800d002a007c3a8882108ae03ec27786dd09e62bcc1af860f0b0a143c0778e4f038620e40968131004602c405985b30f7e05a412a87d7186e10d428447d78db213bc4248d4f0a12108c21a8851150217b425b8d0a8f7f035c02180410e1a1f5c69486991d262142077c2df06ce133442188490f261e24077812d0262008c6d4805a81df)))) (q (q (ReplayFast.packedGroup 6 0x2952489c3331e5123f621a865f1c721812168c2af0d0a0b42400c383068d1396256842b10021392472c1e71ee123860f388e08cc3079c33048cb8dda3a7a457c4351e162c8402048918bbe10823b1c389165d0af602186f48277254c4ad82bd02a22c3200fc9770e52007c489813b0ec623944bb8a73068e0fe41a5839b1f86232a09dc73b12ed007e5d98b930ec623944658bf311fa37ec4578bb9128e195c4968955065238b45878bc10416007c06784fb0a0a04ec142827f11221df41d881ab07e52ee661b8bb38ec62394194897711960f945878fc717722ecc7924c378ec6239419488cb0aaa38b45e089c7003d04ee3b1813a980f113c0864bf38ec63c6c4724be187223b2a5c9c76311ca3be44654b9185fe0ebc1f94aa98a9216fa539c763065223923b1c7631195274624d903892e70df43948e2907862aac204830f137122ce034814890db0f2c436487194de05223b1c9d112ee21c4394891317e622bc459873d18de1a3c5c984f90ec608bc110801f138e155472b476389f231bc4b9873d0d1e19ec5f988af06222a945398fa1006e13ac757876294e719d482b844290e325dc4e888b312262fcc4578871186e29cc4b98aa90e7627c45c8889117c2301c47e4aa98e5225da539c68b14e62aa46374c0786fa1ca419783c3155620747dc8e6497c321c40738067125a255418e8c070c761a844d28b0b1e4a25cc33d821916661b1436180b917c1301e18e887101ce22bc033892d12aa211c4b98647134a08641088f250cf61a3c5c98b33180e30ec8248dc315fe1e0c750835e96670ee43528b3316b930ee099812f036a2bfa61bc97717e622bc105823112e6191c61b8b91112130de0738ee691671c944594c1793de00f46f44bf39e4a194c33d868b0d0e1a3c4b98b931443303c6c849d192ee27444658bf3074a3c9444886870d1e28825f9c8af1196305c5f9833c982f1b6c7928b0b0cf625cc5f9847698231c447244c078a6227ea4e8c97713a222444658b9192ee1ca439e8e1b0d0e28865678b9293a330441f28cc30ee2274424e84a7198a2e424e8cf250c461ca41d2892d12aa19ec0dd8c1713a225cc5f888cb075a1a3c3898cc509f228840108d95192a301c47e832f08f22a1c15fc0d3057d301e69b83b1180d0afe31186f5150e0e741cd80a30c52057415f805f01552886510892f0739274639486890c3e010c54f8b931442274260bc6310ca2191c4a389730c561a2c3448043153e31645c98c159796249a0b4c55502d130466088e9118220f945c887709823232c33d863b0d161a3c4b98cc50b9e359a607c4231549300e5e4820708f12ffe1e3839c93c31a0c4f04bf5848a11f23ffc7ff1f192fce10a8b0b12e52f867e483bb0f892f76078893287f70e241fd8a0117b7043c1b54bb58d4218ec2238d7d1335288619a8a20975310141ce815114012e362f38e6a96fb0e0440e4b799b0e12a608780aa816b12a405a4aaf84a20c74033835f16c2062c5578efd05b202c477d4aa396862a8c0ea895a96af0cd41588fd296a7006415580fd1e6d2d2e2f38374969313dc31086f495b324ec7548ad88ec729bc3b183c717f52b761e380ab114a1012006c00d15b922560068894965b00345964af5801a2bd2584c00d16112d1e0069032968700348284a1b801a286a595c00d209d2c96006904c961b003481e4afb801a4012571c00d201905a60068168848300341204ad9801a403a567c00d17e52b260068ebc957300345a54ab3801a33aa558c00d1f552a8e006902e85eb003417a4a9d801a3d2a422c00d10892a0e0068b0c908300344204a23801a288a540c00d17fd29be0068dc886e300341b84a01801a28024dcc00d1371268600689a094bf00346834a4b801a34aa330c00d0cc1259e0068966925f00344974a3f801a2f724adc00d12b524ae006892a8837003420d4421801a1082251c00d094528560068a14894b0034252441f801a107a4a9c00d12a512660068498928700345f0490f801a250a1e5c00d07950f8600683e091f3003448748e1801a23e2436c00d11c11cd6006886c8d27003439a43c7801a0f1a055c00d015500ce0068441007200cc349895b16dd28e62248c8c84c7098c22a4a33887a1302516cfd1110106162c381850b5d27662a4852493ab039c659499f8a621412493c00d124d266e22386410d4239bc0788a3f131d109e26c8426930f0bbc1cd460b8c163102103c60b040d0bbe30582ee82d339ec0b44983982e05a24c0cb5702d125763059018926b31fc0b449239a9a05a248fc60b181d245e3058c48911b182c7f748679ff605a242bce0f02d121567d2816890a739640b448519e5a05a2426c60b1f11207640e8168909339b40b44847946605a2422cc3b02d10fb61f6816890873d040b44841924605a241fc60b198d20f651681688407182c101483b99ee05a241cc88d02d120d65378168893f127c0b447598c161d623f6c9d902d11f5e60181688fa3182c56447bf9c3e05a23a8cab102d11c665a9816886e30dc40b44715953a05a2389cedd02d118b6316816888e711cc0b4470d9a5205a235acd7502d11ace6f081688d5f28e40b446ad9aca05a2331cc4d02d119864cf81688cbb33cc0b44431886205a232dcc1102d119665da81688c5f2cac0b4462b954605a22dfc5bf02d109b6136816884cf) (ReplayFast.packedGroup 6 0x318a5afc0351de1268e01a89a2960300d47ea4aff806a33da547c03517e129de01a8d888efb00d43be4a71806a3d9a503c035197927de01a8b5e8fab00d43ea44d1806a13424f2c0351aa9276601a8dc6937b00d467143bd806a0ef24b2c03516e9258601a8d8e92b300d45b94951806a36923e2c0350f891e5e01a8796928300d47264921806a355a486c0351b5123de01a8d9691bf00d468547d9806a1f62454c0351a09222e01a8d2e8f3b00d43ce486d806a30fa0e6c035039921ae01a8cc08ff700d462547f5806a32823f9c03513c9125601a84948eef00d43bb4781806a1e023f6c0350fe51f6e01a87fa8f0f00d43c3439f806a0e7a3cac0350f29025e01a80968f2700d43c94783806a1fd2366c0350f05196e01a8b648ae300d4580456f806a2bfa1e0c035078115a601a8a8e8a4300d44de427183fa09c228fc2690fd9132e3b6873e89931b84376886c898f006c00e8013124d131633d8d7e86ab1b6c1aa861a895f008c290448d8ad212ba245c56f0ae21bd200fc4e903da007a241c4f7133d00d601a8960886317840218a76812b113c4ec4035806a02541bdc4f702df151c28240918eda330a01ac09113ee237c0b78035121a0e0c741837b13ba1f6a1bdc09113ee237c01a890d02de08ce1198b22806b0dec0b7809113ee237c63c8c45034e06fc435888b070e27740be89ff069a00d43ed437b812a150c6e2886a82df22a40b78bf3012105be48688a906f605bc04884c90996131462e86c314e225921bdc643012105be36986cd1772024204ac0910c7605bc4a88535012a02420b7c95106f624343b6816e86f705bc048876712ca18ec1bd853101290dee04889f711be025429e886b0a0a1b941bd416f81221c1c490873a812b1c1c26484c71891024e37c87488123024462689408123024421888de8123024448684cb098a0254049860f0bc205ba04ac091121a188c2f38c7f12c9024e04a848b12a202444868093090621ac4fd837b0a0e2ae4194849e86f71be426484c70de613bc28f8c431ea603c447b83ad06f60dba241c6f90992131c29e848289170244486809314c105be45483031d26256204ac9650122243404989fb012a254437e848b0a6a05ba04ac44f09ee196c04a448b8122243404984c9098e120e503851682df1d9c46240959572141a049c55519021542048ccc30862237c1f28c770df2024433d89210e790246246848b0906025404980911996194c32388a902de332267bc7091f9129063808a4099e71c045da4ceb8e163dba5bbc53b16ed333e1ec8fde998f060c7934c378e0e30da4e8cb0b13a1149e322852683131c140c441878e0a061a513c389144d22be2aa88ae998b15442824cb38e0e36e2646c63f2051195632a90268a8315046d54c078e023eb2596c3771d8525de0cb897691cb0e24472454f8a9e301a57dc37f165900361be800c8ee71544604476f813a2bea2d1c5a30edd07be2d181ee83e7168c0f945598b4615623b8c5a30ee117262d1877289db168c27644eb8b4613aa2d0c5a30b41167e2d1859e803f172400f45c38b86007a2e2c5c5003d17062e0801e83d307a400f41ed83da007a0e9c1d3003d075e0eb801e83b3076400f45918b22007a0f5c1eb003d16de2db801e8a8f151c00f45bd8b7a007a2a6c54d003d155e2ab801e8b7716ec00f44e989d2007a2cbc597003d164e2c9801e8b2b165400f44e789ce007a0efc1df003d078e0f1801e8b6b16d400f45538aa6007a3b3c767003d1dae3b5801e83cb079400f476d8eda007a2a8c551003d231600f85510d13302439d4431989a25044fb868912b2010c2f08cc508611a26344890d118a22a426584c506063a4a344cc4d128227dc03386890bc23232344cc4d128227dc6598725013233143448958998b1a0c53b4cb380ce10c4646c9590d12248626484cb0e361c8c3a489648d131cec46288a90c9e0f94490848b0906025404984c518ee2c6c5d24431989a25044fb8431086a2a9465944318d1210c20b4c60f02d123164fb8c8d108e2312659c01d0036004c3ed4c999f3a1b0a646c72912b2132c262864716361b0a640cc4510d531fe62188f6989b1944665867b1e4a25824c0c2311301310632b8c409893145c36c8bb893ef132426384c500ce312436c89f7003e31344a08641186e14fc4a88465084631ae27b8508989b31344b28c490b9e25642e684cb098e131403384350c761874361867b1cc6181c4548251118a23dc11e82290fb613ec23c49f7989a259462485cf12b223144b0872f13ed31664d3833d00560872626cc490da6132426580670e913126033863b177131162a18c8098870ecc7a94c418a8a333a61bc5391b712fce32184cb098a0c0c3644bb9898e132c30b4bb380b629ea3ebc6870fad1a5e39e8e1b0d2d2a7654e85049727157c2a1806713aa039c0dc833f02660d0c4d386d7063e00945c98c6d0b0629646df8eb307792e4e2198e2496e31bac6fe843d0a11116e22d8a16955b27d4303445b955a116c61c44d389a6285a019c13b19ba07444d08b2500660aa449d8b710a112cbe18e821500ce37cc6188779060a32846604b0d8a7635c2561c38518c9254e4a982c894e70c4c18580aa944f29bc1328ac3141d25de0ca8193144d25567f5873502ed251e1c0892c816b0c740338db7067e02d41ae492d8216)) (q (ReplayFast.packedGroup 6 0x233235ecd891ada05a4436820b0a1a0a9433187410e5218c402188470c0a35d43418cfd153e2ff42288bcb147e128c54282628cc7082c31886510c8e229c67e88b088bb191c48a884711790a9642d864710e6211c42e41bd93da218c1c1885a82d321b46c4800307720eec1d985830a6a143437f8e6902d233e436a871f0e3a145c0de8d8f0ca2112c3f487ed03f212dc36341bd97ca279422e8d9882d31bfc29a858300061434734886d1b120ee41dd83b30ca205a45f28b391b3905a637f85350b06000c1d983b91b1221b46b683530e8a18c434c8d4106be1a7435e85b1037a02b432380ff075a198c1518729054a1f041cd87cb06520e9c19e81688cc71ca437f85350b06000c6c486311a820d4c2868e691ada21b41d687411f26330c68d877114361bc43738329066a0f8c331841d0db200840fd879f134a05a250dc72907363ab450d82a91f29363e6c785ae9b4b2694425833c9adb194c6b64d41848a0d5c6a084549aeb010c3014d6d8dfe14d42868e6910da362400183b907760ecc2c18d351ada0c1427183570d9216b436585190cd212dc2788781101e35f269ac5830a1a39a46ba8be519d62ce469a8d9d8d3a360c6138d9983f216b42bb89649aeb160c2868e69035a35d26bec5ad0b6206f42bc4b058b0614d46b58e7090db362400183b90776160c29a850d0dfe03ec73483530a32147454d835f0daa13c42228be5048a33e434c84550c6221b402a8d7c90db160c07d86ff0a6a1474222800306a60d7c1228d890a321b5467c869908aa18c41dc83bb15362f94278850d1cd20ecc5828d83096e1f144364d9784a2190c308851306a71b741a985188a27144c1af46118b061b6430885168a27144c6cc46118da6184467c4d898006160c29a81a50c760d5c35f4c498e521ef63b8873a897b01bc2aa814a801f13ec00781dd0a0a32b428481770aaa12f40ab8c49088505a6473885f113a05a432888dc80073f142c185350a1a1bfc734899514b21d3c53f810101fe1b5438f871d0d320d6c28b824505c2111430a8455184e18c42d68d890f26025c67589e50f121ef4259846f0efa015c001825a9b13160c37f853514b21c7c2868e690e9e1c744ca810114fe0d6c17086d50a2e185461385ad0b62091434c844508aa18c46c48dbf037a11bc25988089b1f02dc2d64d89811a160c29a850d1cd229646b586d50e3e1c7428b8c27089616b43f487ed096e1b2a6bbc5830a6a1bfc44286571aee29644ca874f14fe1c7c38e810101fe0d6c17082490efa309c2d6846f096627944d1802f008d35de29a88850cae160c37f83bb1aee146436e86d509e613c41af8cf904921df46c484df1ad640d42378285096600bc34e89a29b1322143be8d7d89ba37b46c184b308dd35de1d983b9077614d432b858301f60d5c6b68d7592ca35826b6c5831dc635ae2c18b6a9acb0ecc05a4d4d946235326abc5530a0935567ce86ca83db0df43b6800d03da07645008406902b1e0440a4d4d93ba31944154d458eee1e22697c2ff1aed2e361be826917192c96469803311312b8e10980e9134928e607d80f70d9a15bc3f58a3895b3340c7c5835b01e609243bc4ac9926603c474749538032003c1e18b8712a61b84512892f1cee386c4c2495392a63224476495387862e1c19b8019001e0ce44c28a5d16162aac536892f02b603640558e7712b60dbc040868f06fa382416943c5921a0a02019c0fd006612742538f2f10420abc041895315c62ac456c4033827603f46e88ac9164a26840aa8159078a208473b868f006530be10b8c2e9a57013c8124b69863a3bf45b4835e85432614661898514ba1cf429880e70372342c4bf89850c8e04b4078899302661dc449e867b193e370c5ce88b70416086410888d30d0e1a3c1888e770ab60a844829023209203cc4b889a31922152467386c308c2253a150c045065e0f0c1be88550542173c01f85ed08ae30ea694c3c31556376473244af9a0e23b40338275127a0d3c2f387170c8225c429c8447067a1b6c18f83431996186c17084af1da5347e32f8a1e9a17342c4c24d17801e1414686c5090aa2110a685c72918de234a684c4fb02aa2f3a683cef911a534163b780aa9a0300bc016834299ef349c6cd86cd05f60ebc1f74ce38bea13943654047860a011c142483d9b76281c05486cc86e30dc4085883c9997190469f4cc983c602aa660c3c7073527fe0568afe914b14e42c18a4085770e0c19484070812280445281930e620e644e289ff057532f636282e3078107b61e581ed0019328622883e28a4b16542924c4b8bde2a442e68c4a9903094432180fb137531fe0ec81ed015520262bc8777101131e63b3873a98ef07942054c63a03a1d9262ecb43080e07b41e3451f8bce147a627c0c101552556399815912a931362b685a098970c9c2f386f4979f3b345e7817a98931ca462b8f570035025631084f7012931162158c438fc21e0a61fc55512d23cf261dcd0100b52fce07c81908fbf1f7c2154bef942e188a4f0c72917de278464b404b888e13746b8851b0a3a012c27985850ef61b325f8c69907c52e4e3b881de806b00d45c94b2f806a2cba05ac03501692ee601a8c3a955f00d45574975806a25d25bac0351f6906b601a81ac86c300d41b04875806a21d2523c035148d2dce01a8c4e89ff00d427f4b65806a) (q (ReplayFast.packedGroup 6 0x24f41c0834f04ea00840318871140a03c40a04a058df633946a7851b05c22812438c3a50a72325422386fb127a0d3c13a81a707ea0fc41d682d910e203c4672851b140b3b4c36e8db490e31bec3b7838106d6314c12281d71a162d32264c381113213244b881110e2e28744108e611b0d213e1708ed28c17294c273c3d70155132629c844711320e0446989571042018c117808300760a4c4278423156602ac539846509aa2f121e6c38102160f3417743fba0063e7c2eb877485df0ccc52982ef015603741eb86e506dd0f3637d806902160e044a383698ede0502144c6fb05120e041b4892d129d0da6199810b13e60e043a0895f0ede0bbe0ad8a5301550a4e1858a1285230bbc5dd42898522253c1b4828905250da60318069102e0c5e1988bde85270a444a783810526098440b8317065e2f7a18bc317088200ec03d88c2862f00fc71f88c285270a444a783810526205c14ec3311fcd0a4e1c0829d007e0a5c148894f0e22110401d80bf013d0a4631d86fb07021d043508c17128a0a4440b806305261dbc18b809f0dc6283c14b829d05f200fc362844115f10c5e122826519fa21b2149c141029603c42988ceb0aa50a464ab88c28517044452a42899a82283c40b41fd80c638f209ac28b03fa0a441c08289026a0da2143c22f117107f614981fd05162e341c08c1709ce0a1c1178a2701e2043c500829f048a23245a388c283fb0a2c1c081fd148a28041e68bda850f21c42a984e71ad62e3460b828b094a20bc5028317050e182c26483fb143234d2502c4e707020a7c1228d6b171a305c4178817168e03c4513487189ce35ac5c68c17140a29bc1c088711bba03c45008a45053e205c4178245168d139e5c68c17008235ac5028a6f0702155454a8ddd142a28045224293971a0a2c1c082931aea2bec02089690aaa37ac6bb847b09ce36241e181e7158936261e584ed09322c5c56044e7971a2bec020855508f60e046f584e909ce0f2c58b8ac1094a128c8164871870221c26bbc3811bd60a2c5588a5f03fe35dc0f384c907960e6a6bbc381097935d65c6828b1ad635d46bb803f0462206a6bbc28b171a089401f4d75971a0a2c11b803e9adb13c428d4d6b8216289a6a0c2211185283e11788c290e3283c4384a278702283c537814085130a2c1c0828900d20f2c1b5428b8516289c0064d359dd2208267ec5830d7d289e3318a26968f14e4223864115931bec672436980d233f2145cb4715920994537838106d20524034828b19fb0f2c2024369959209945378381021e0da4500840495930e041fd829700d20f2c5644ceb8b0606925dfc0691bdd2d1e5a38381177e28041fd810f051605025dfcb47070210141e58069052e0da40a04b8b92e2388c4b54b4d9f3e22944bf4af19292388c4a74ae78dea1d9427c859e9593289c2024ac58702101255fc0990cde2d2438a4a9b8dde114a519c727154a1cec22185bd19b9286e2a384f70e1e14924f7c1e910db075c055437180de27bc785804106e1107e27d841e86332b1464b42d187b23ab2062c441010600ec74b82d100261a345198ae7157e031418c48578a0a142c27d8437083d1fc61d28b1e8f9709140788b1880cb01940a147c18fe21f6a09dc13b112d1e0e2a8850a8117225c00187290116220c213c76d0e75022e045885901f614f444286ff076636846878359132a111430a82e10b1a162442b8631052a1e546c18be5084e3e2a335c553138d17f62ab8b8a8117022c43f800310fa154c7bf8bc1138e20aa045c8850006022c43d866b0f06220c2fe8d648f0707ac43e8bfb075a2b241e3466b8006154c43e8f490a09022e001808b11262d6433585530d13225c3b686888cd70ce444185fd15a63d246ab413b8e522bc2045c87d0006154c6048faf138e27ec4958b53124d000e045816900060ecc48c845d024214d449c83b90776160c0d381dd0b5e07e42d888970aea160c2718d9d13ca33e2045c16900060ecc48c845d02760c7437f853512720eb42c187411b12022c44b8da50416168c2048389116a0854329897d035a3ff2045c45d0a6a160c00183b30dfe04840b1817d02d224641d68783015a36fc045894d09be19ac1ab851909de1b5467c86991a8218c45df466b8e8219aa045c5551f2225a46048d1d01151e0e2c183b307760ee43c187f512ca20140fc857909e2358467547839b1e25942d7466b8caa168c45a838908111846308844b19f21fa438e87ec8c231d1436f86110cd5117637f853502d2000c2c1850d10ee03ec28c84ef0daa33e422e84570ab21412335c66b0896144e3f5878288bb160c07d8a9b0a26147209dc6bd027605a400183b907760ecc2c185350dfe24641948347070a0e0c43b88b501f6117454d90368c1b3c4443b45138b060d4c1dc83bb17ca184430686150a2504ee765813b02d2000c1d9853512320e141c18877116a03ec0dc8ea48d8f27745a689c482771d040b485a300060ecc1d6813b110635dc15d887a827714d42c18d61034e05a400183b3075a2464205813b11a11af60b488ea8cc70c3c537445d8006160c29a86ff1b2d0a96021861f153e098c251416980060ecc29a86ff02d20eec1dc8d8910da34d42718d6b1aa905a6001886d1ada0ecc0b48d89054a198c22e8d8902d221b46b682a50cc618c432886470d7a082c4a490570622) (ReplayFast.packedGroup 6 0x1ae1c3806b03b626a408f8a50859b18fc29642a781c2243214ec1a30b410a463418f84851709dc36242878c9e190c42288cc84e32dac3e241f1880a101c2d18c7e83d3199c4d141d7865e4044735419d8072391a0ccc0990cf1065e24585728293155421b8d9316a100a62ba80290b5d04de2a9866b02272ac4285411186d60dbc13885e6817f026c5a38288817b082c6f7407180e2154c1c080bd00d202fc055810f03ae051205fc0bd00c601bc0388553017e22e408889c7106104460528a7304ca0cc411082a704120b344fa40bd80e2154c1c081471bb6042c05e8287070201c42a98ddb029607a40558293117102fe03880bf0aa63eba05fc0bf013614341c0837108a22374424853919e502fe47680bf04c2251c41840bf870223b43888913022501c604d850d070201c4078810b02220dc422888dd10922d1c1228e7311da02fc089c29d106102fe1c08063088208dc0a48297017e24ec5ef41118136044447685830a6a1bf403880f10a321b5467c874d065e0eb43508b7c822301c4087810b07021c44089811101560f845ef826515821bcc4188d810a1104460898071026e09a4088413791ce026c038810b0a1a010409b88dd1f3e0914088c111117104de03483810aaa2a54240883104c2133a089c8e7013601c4087810b0a1a0e04460811300de15543078197026e2d4405ec0bd1061065e388838107c22f7c56086f31f4220c209bc55500de031c064847b084610dc50b883104163e62089c09b0e2201c4087850d007e22e4134811101562f7c37889828223043c085838100d22ebc6128830817b309445c4071870201c4506836b04ca044404d80710f7e1c1c1c08a0d017a20c4199836f0e220bbc0348368817b06fc04d80710f7e1c1c1c0836b048a018c0a081470a62155446e864102261c441b786ed026e314c05e81490c6e239a0a4c441046e00ea09bc7110c82026c223870703321d9434c861c8227026c4c887bf0e0e23641c088ed0ede160c7008c5303f235cc35486a702fe1fca088c38110fe04dc6c380ab106213ec08940718702295404d807104d21c1c1b282650222026c03882690e0e098413283811062018c1eb8d05028101c61ea807107020524418833312261bdc388811193e60674088414981360e0450e88350dee1c4447683d7015601a43b781490aaa229446e411181561dbc4af4071870204441c08063013614340388141032e1dbc1ea80aa82230f845d788b88137026c1c087170222029c60b8268826f3b0443f409b826e04d4488809b04ea23247cb8a811809026e7458137070224b4464809b026e0e0418b8ab1083607c414b8baf14e60f845ed41f1919204dc18b809b07020a4c305826903e2223c5598871029638fc23a803e83e304dc134816303571cbc1ec832f07360e7415b82908137232409b87110702026c134891303561bc41988983105e2ebc1f080ab021e1efa0d5c13707021c44489831717be392c5d78c25105d026e04d8ef711c5026e0d5860b013600fc03788c1026e0e042ab847b09d22f7c18d833d0416376c20b41ab8136182c01f85550136182c01f806f11820e0423d81ab111e3e4456d84ec835704d409b838102c625bc52a8a2903e212f204dc137070206ac5ef809b00d20a2c4648c251c7e0f34417428b826e2f7c034838110d906ae1c08333066220bc1458333066220bc19388e308fe114409b8711026a24441c083e110ce23240fe830b10e206aa23fc13708fe26cc5ef447f80de0e0423f886d84d221b414f447f80de01042aa847e93671bcc19983311f4220ba438c38116f121b618988c8835706ac447460b826e1c4409a891107020cbc1ec894717be2df45608041105e3974471860b111e06ac21cce33019610e2305c137128e1c441c083d9158220bc1978bdf095f110403c428b9c7e232209bc1370516223c46484af136603f4087882f14e6020c325822f1d6a0b2474b89c0826f0a2c44784af136604dc46480fd19ba20ba145c28b1e36238a145c1350516154c624896e851704d41458910895f0e0452984af0aa6051c0a2806910d912be09a89110c16223c1c084af1d96238a305c38114a626cc7608d8701563b5441744af870226ac1d68a0d095e257c0a08063124d12be1c08a5512e21be43b7897718a50a2e1c0828b0216257c0a380c105dd0a2e03383a507020a2c0878e8b105e018c0a581a70ede0fd405582f904ca398414b8ab1162d0a2e1c0828b141a0eb41f881a7029201a4305428b95aa20ba0d5c38105161d041e682890c760e04257887103562952257c3cd05120e9419e820b0e820e941c0834f065e29545ef810f015a12bc570853f037e26ac16c8a57078121c618b89290df60e0418d86db17aa2f7c7f382450c321cbc1ec871107021a643b28c1110e21a8c4b048718af613240f485b50295132629f8d60895f0c5c2a98416862f018c0348317105d105e1c0814b03d202ac14988c8835709d41a783a501e2105c0d58381004220bc19882611fcd105e37d84470a72105c28d86dd09e60cfc0758a0483571bec1a78275127a13241d28c1712e2111c29c8c9510e220840d580f10a36281436e80eb067d06ae13081f5074a14e464a8447127a0e04090834f04ea283450e83ad095e0fc41f7820b03560be414b804508d634047298a0490e30e9429c8c95088e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae416a826111a22b4c7ab81591e8d029605f889b0ea20cbc05288bd00f201fc35080a710ba0cbc44d88bf0dc61c5c68f88c91186272c737897501e21b3c43e40bf917a01e403f889b014e217445f8225046e249c05f8717119214f44ba8d1b10f902fe44d8225046e249c19780a587363464052837480f3029c44d88d3018601e411b892709f602fc23c407991a61cbc1ec8711065e042c2b580790736346469980a581b20e7203cc89b11a61cbc05387510e220cbc2b580c307b2206c22089871776029415c83a3033e0adc03c80aa814b02947f68523023509862af8ed3063e36d2085c89b014e234c061832f00fe019c37784ef09f613dc68f881b1192230c4e58451088221243038447186e15ec28d8bbb01e23fb448b40c38032177c1128261190611e468f8b571a6613dc228811b1092068c2668bba817f17e471b40a78186091444d809b0a1a029c466822b008201fc033863b0216234c35086bf0c3a145478580be8217226c0618261048a026c28680a7119a08ac0208381065e24b45ef8a55103603c421c80be8187226c05388cd0456026c1c0832f1fce234c061865f118614e44cd40c3814e233444d838101861b8c54f829d05ca043c08580ab103608945ab42e594a6139c1b5429d91360e0405388cd01861b8c54f832f1fce01fc03380690ede28f44af881a81870e04489809f00d2030c51e8237103508ae1c085e70c3e09a4489809f0d6a030a053c89b07020cbc45e80a7118601bc115829d04d2183c5be8edb053d0a76115889b014e230c0378381117a01fc1a78635053a234c7dc8e230d420b041058211052e0be41fa83ef1d2602dc1da8f870ff50b0619e8dcf1b2a0c7c1908d011bad0a7644d809b0a1a010405388c300de0e041978711125a0f645ef8ac10292206a115c0a71186226c04d850d07020cbc03f8339117a2344569872914f208ac3888bc907b23f9c1688fdb1fc62eea115c339117a2b4c4688cc3172612f2053c89b01360e0419788bd00fe0ce405388d115a608ac2e78f9f088e09147f38c0711a508ae3948381065e179c1348e6115661cf455f89550631029e03f80671136026c29c864d07020cbc1a788bf053a1b6c36e831f064239e43bd82c10bce09a411580a71fce082c07888d31b2a14642c48b6485833e7c4278cca853b01fc033889b013614e41a788bf067e0cf4015820b042208ac2e78f9f088e332c71a884e8457226c1c0832f117a179c1348b7d013e0eb40348b3d052d01fe03f88d083ff01ac587407f8e5201fc46188b9064e22f40ff822b11363c6c42e834b04df082c696422b89f60c9c1bc82019c8a0d220ffc8b900fe230c0ff85e70e2e19044648539088e3c6c42e8f5f113601546c2846a83ff22e411588b9064e1bd403f88c3024207fc1008a6b02da321a100c8b9064e09bc100834a84df213439e41ff864e07fa115cf1b10b907fe15e88cd0a1219342118eec80ff22e446883271c4209bc08e807f0e220d8c1cd81ff0539047637587250e4e2ae4284407f917223447af889b04de01fc11588cd03fe082c5e4864f0e7a19ec2fa8c4908461e0a03fc8b9117a04744688f5f10ba01fc14ecc490aa2215a03fc89b064e01fc391887d036e307c1d68bc905ca38bc59f8a871776333c3b3819f0b3e03642a4865d07b2080a143c74b0e9e1b4c63a426f917204747af8c86847f14c429e823594c22322111c5df1a3d047678d88b88227113c2df829d139101ae035822b047e342440d406b905a0ca410588cd00d613dc0898621023a30845e68f2511a1047604c90168227361450b406b80d6230c46681130a623b2c19488c904460474469807f117608d45338447113636841c3885c846b1cbc31189230c5e37345588508823b230c466864d1192082c284842300723c3c08e8a170be22f3c0be85530db605440cd81e310ba02ac57988391175088e0358451119a0ca410586ef0dca1bac27d8e450446234439e867b1522199454283e2844713ec1118e450dd61bbc22888c9119a230c194807f1176299c11a4113822608ac11f89c71035044e03588c31d960ca410588cd0a0a1bbc37584fb09ee391411184510226234c03f88bb08b608d649a8f3105e209ba089c8c91186233432682870a16108c787811d02fa077c0f281e30cee21041c8406b841601ac0898a83162e2334211891f17de188446983171191044e0358ecb0aaa044c4698711058208d4115823f0722206c1e48e0a858301ac08988d30c461b8410588cd1522047e33d873d11a1044e2a488c900d61b9410583170a12108c21a891e80d73b2c19c8163117e044c29885510aaa152442e88c900d611742c182ee80d715242a8882d0652234c397811f11a2330c160806a8227044c1058a83050f134c46641138226234c18b88c90a920a1a18bcecb0672058c45f82870a6215442aa80030b062174177c8bb06ee22f40e28a59135a07e43ea4287905a082c42288cd0a0a142c27d842315622ae411181ff050e1be42fa85f10cf61b4c5a78b88823b29f452c41138226330c4684113865220b408e807f1d96044c2a88555023e0fe403582350721047e397839d073605440ff859f1c61044e194882d023a21140358e0b0225047627b8abd12463082089c72f065201ac1cd81ff022501ae03f8ecb07f20f7447c806b0722047413a8a2b0445) (ReplayFast.packedGroup 6 0x177c1b843738e5a108c03c83630186115c2ac870f1f8211143288e7e86e324ac455436984820d2a1b2c4dd0d860b6c2368dc304fa015c3c48793020238ea1b1c8d106330c6446683630e521cf4552829086c70c6446687290ca2115c6e284511192030c03c88bb084610ec7a3873d0692000c26e88d308ca111c31183308693154c4fd43318cf617ec2fb8bf10d850c6618c88d30e4619446e288c90242030c03c88bb0dfe22fc39d873d0ece1da433d84dd117a265c5458b450d86328c17f86cd0f2a025c3c688270642108c21485091a06015c2778d710d5619b45e143218bda339c2e786aa863317a432884571b8a11444648079117605a42a9863306321db445e83b300f222ec6048a4f0a1627ec282873d084612ec372867b0bda3084546866f17e90c662a9873b0e7e1bac3928f430a050c5e2ce844285e315ec61b40c38a72030a177c0791176151c2a988c916ee2172175c2df04b50b96011802b05010b461928ef485733c0414040bf8d8a02fc361429d841608fa13bc7a5060a09dc3ca810502020d7a142c6ff0c862732130c7f510d508fe32b8c8e814b252c197840313420bac694407980f2029464488b8814b02941e18078839719ec6ca411389ee1524089410b896a12c423740a5814a2342081c5510a8e03563328ca0817f02e43e240a5814a234c06a80bf02061b942f38717119201e445f86a10c761cf439d867b0eda29d4362898b0b062a4c67c80b909b60b640d2818b13c9040e05f8079020621f41978aab07361cf439d8c5705221db468c848b06da0dd4527837f01e214c44ea885c820717a403c8bd71f29035605288d3017e233406a8a2f020601e432380bf065e2aac1cd873d0cf62e5c54885ef1a3217341b6837516920dfc0cd410392f6179a06ac079119a191c033813506fa217406a85e70e2e1a8446480a70a7a0dac07881a50b0607b206ac07906fa233405bc32f103a3ee41b6407f8e5e01fa052c72f00f201fe5f688d080f301fc03c810b119a0cbc4688339117a2b4c3948f57014a255461040af89f227e42da850480f301fc45e80791946194c45f8a0306e6060c0578283050a32d416f8213016e335c47b40b78216233442e80b72076230a05bc07f00f222f46518653015e0a14109820b06e60a0c16f8cb51406060c08588cd04ea0d3c45f845701aa1de43bd87b90f2a258412e81c7016e3c2400b86c90cf61854304842308d1035642e88bd00fe01e41b98ca30ca602bc14182df048a32d45018183069e0c8419f80e301aa234c388810316e6256429f8ab50c2a2b42081c457038e02dc2a986c91b8a293c34c88c908a211f429c8d7081ab115c12280d5038e02dc2a986c91b8a141452786990d421144372847c81ab2dcc56b8958815f22f403f806700f20dcc50181831946194c08588bf015e040c4ec8ce10ff61e4c04b878d0f421e643d680230252072c5ea80ed00b2001c06a8ad1168a19a435087450bb21b7a081c07900fe22f450180af06e6060c6518653069e22fc1e082df05c609fc649820d0206157c65580550ef21ffa081c8bd00f2328c3298373140602bc0c1834f07820b8c362867b05be09fc105810b119a217408188c30aaa10d4556410390ba01fc03c88bd00ce328c3298373140602bc0c1834f07820b7c13f820d05c61b2464988bf0216234c4668ad108c6117c30e823f0f5e072c64a87790f4a040c021872f065e11e45a484ef0a36232211fc067117e1e647518e351b8a2322085c07900fe193c65188d12002042c42e811b8e52193c39e867b1b221b2c21184611c2a230a085c8bd00f209d403f833902420e4c327832f042a328c69688d12002363465c8729009e09147f3873d0f7a19ec671407980f22342053c245177a09a203cc0a710ba01e446688bd0236230c326810b065e226c394873d198619ec11f88d30ee22a1413085cf0d4235bc2f684590d8509862f38269157e1a5425d82590e2a1bbc5e642598a8e2c8211fc72918f207146b084dd0af63f84361411b821601e446680a710ba0cbc03f88bd069e23443948237047e1cf453c825911a60f6470582d117922e5c6108d19157a046c699425980fe2344053834f117a217403c88cd021608dc11f8cc311361ca439e8647117e115c33d81af04b20a5419787410ee22a142a882610b9e1a842f68a5b09ca1b0a130c5e704d2183c54d850484b319ec53c832f075a0f9c7568b971a360e6c3628c211a322af408d88551a661a8446941af8c8e157c6ca880b107a086410881af0ef20fc43c58bb2847f0ce445f887d15a6039c0db8c951abe0cfc1a1812d026610cc1fa831f043231b405888a8846f1ca417f873d0cf6191c36286a505c6234c1f981c518f1087617182db07dd042e053823f10b9030e24188c880f301e437584f911a20a4439e407980f2315c46840a598aa234203cc8bd00f21d042f480a710ba226c03f8339014a0eb41eb83d50d6e02ac28f80ad0c761a84468872917561d3c36b8e890af6030c5698e951f29030e5ba833d067e1ed40fb80e90439029605280bf8e522342052c8bd00f2029c42e832f113601fc033834f117e1d4431d86a1017e02940618d1f0dea230c38b8545119239bc665844701ea0a1c2eb861d076a096476987bb140e384a061c0670d4218ec2e685df0c32206c010839d073617a445e8339117e)) (q (ReplayFast.packedGroup 6 0x30c03f8029117a0dc426781b91dfe0f320f4c235082d005643e88d1046a230c061807f005222f403c88bb0a3e22e418e8729084e13746f3834106c608d446180c300f222ec01488bd11a21ca421388bf03720f3400a89d51326384c2ba88cd01e60dc410881e887ab204c0dc831d0dfe264c1e68d610aea0f542c74015846a0054461451f8052046445e4519921a0d7a273cb2b0cc62252272cd8d05a20b94182818687c7194c35083e2822f18ec35086ff17561b5c4c7835d022e1d3a1f1c25107c50b3637f82cc89a7099c3b1403783620eec01b43cd837223ca03fc4d300fe22e411a88c311a200a445e807911760f3425c872511a61cf4001867b0ce2232427b8d7f0c423baa269c23511860f3401488bd11a2133e3b684c38e4a1cea25dc72506e10d4e67f835306bd12ae27b8cc485df193c37f82510c7230e477784490fd22b643bc8d0305c6083c1af80d7147108d603c88bb05de234c11a85510a92000c464423585de12ac46980791176000c11a44ab805222f423a88d085df0bbc46842918ada067c2cf407f805222f4148807f11a5120649d8441125511e621183198a1631ac2ac42ef80520bba148c8d106320a4432888c2852318c431d82910c8e2332089c54913f6044a148c079117610d4357829107d2000c25088c882271884089431988f20c6223fc6a1050911e64688079117600a445e8b151192000c23ac76d11890c6646888c30632319c1b843198cf601e445d831d11860cf423a88cd04222d8c4d3802b11a200a445e88bf06320dc442e872501c236bc78b873b0f8e1fbc599876d000613746bf86cb089a384418444759186005446842618ef20982234c5510a05118e4f785c286c70d8c42e40298052234221cc5511b150fa62a89008872b19b46774237815a0c1c0e384e311f22e8a0ffc99904ae0ebc546419187620d720c3c31d16322d740c587950d9a1f0c3bc8dbb1fb105b678f8f8e806f03dc0c38587032100a601b802911720ca4394834b19ea13ec0b6402980f222ec45f81ff074a02d466181ff046e21741d2807911760c7445f83b307620ebc4698767037e0e541fa8a03060e226c3ca833d13261e4410580291f621fcc461866706e10e563b38531018614d44618d7b119108de1d28079163e22ea0ffc5e90e5221f44e88f94806f330c03c88bb117e23343238f250cf600dc34a83710976230c0ff88b9063a116443e8abd1c2a232442e8af301f614f421c8237119e0ecc1d881af11a60fa43b38131151614820ffcf25006e0dc4461869509760f9403c8329069638547658509072213ec722411b885600b40138132806f3c9403c88bb119a1ca445f849d094e00dc08d887d1cfa116445c411b806e226c1818f250ce619ec03c88bb119a191c3948395075a0fcc0ff88b915fa2c7408d812910b90e561cd832911723644211893a806f3c943378cc300f222ec466872907ca22fc23188b908b221f423486e70de60cd419b8505103614c449d8437006e230c0be817b034e16f41ca8e9d0ee111a645f8079117623341f28cc31e4a118c45c831d0ce219ec3238729172e0eb44998b5d048a11a44ed8abf09ee173c52d88c90bda2bcc080842310ba15a42858a8b0aa511a61d68cc307ca1b943a987710a0a01e445d85530a8e21746d988c888c709d4338849d06522e5c23089db0ea61dc468b8fd688c313ec7f44459874a2a3c0dd8d37076227da21cc8c30bd209d4517807911760c7445f8121204223242a484f70a16108c2178437142e3b344eb85be823f01e445d8657023e21745718055117e1da44698015119a3bf41248b2e802b315c00a411f88b20e1445c8389113610e41b1850b1812230c2118435119a2d8c327811f0be911660ee843906c6142c4618437085e2b6c67644398aaa105e1b188c287cf2f740a043e38d7e15ec6a843e1833e31321a8c6c305b61f12035c87d00f222ec18d831d117220041a5889b041601ac02a835105010f5e0d8858087ab26f43cb42a580f222ec1b1885d0c9a030c2a08e5101f6108c15243cd86e223421bcc0510add0dce38187bb0d990dc61b18015119a030c3948cc30e7a0dc445c869509760de43b3825911a60dcc464437989760d8c33d864d08ae1374361869906f213dc5e643a3838a2a2c2b7812c86f3217403c88bb1192156422e8db3162e140c46983ad0dde1bcc6318ae686e30d8c00a8cc30e521cf4061845706e223241b988d30ece1a542ac84bb0a150dce03c88bb10ba03ec37f88bf08ba1db445e869507660a5425589951a1e0d642c4858d05c23cea1b8c329002a1ca439e845709ee0c5e2848bcd062d0da63b38cc285df330c3b488bc802b0bbc00a850911a61cbc27c8c211eae2342177c01500f222ec1b1885d01861bfc1778259119203ec67d893b0a1213bc28d844709f61b9427786ef00f222ec46480fb0e820da445c8db316320eb4122839b09862142177c0791176005400182a598d6232200acbfd11a20dc437086e705de234c1b1885d08ae01e445d873d19862f2c33d85fb0bfe2a1400a862106e62324228831d08ba0a9445c876d0722271200ac4f908ae00546bf85470b22236c4eb894286e701e445d86ff0c42232422880fb173611521b8c44109f228fc58986f50bbe3052177c44113f60dcc1b8862305de1d9c46843718e5a13e42c98573125e) (q (ReplayFast.packedGroup 6 0x3bbc1af80fb057a1bfc12886db06be03dc07d8a8d075a175c3b6893105f20bf418286cd0ade1fac0f4840b0892224c0d385451a210af67bd8c931a4506960d28876855f0b94168879e834b18e430b40a5855e0052029c0a50e521cf402988730d06402a052c2bf10c21ca410384b900a621e443980a509fa0ca47758adf057a173423f885a80a70afc25c8879034a014a143c711057d069622b8647040e18dc37c886308aa1a842e78429069e0afc38b886f131a160c0d282870316160411a83bc88ab1154230c5e7057d11563a0820710c2044c052442990c21ff4323820710c205a41f288650393173c35087051ade266415284490fde1fac3e48b650d861b14271830880a7081c434805302e73e746bf4053840e218438288690a7e137432381690bd20f94432817304ea062433280530b0e331c2d8405389ba072402984890cfa2e92029c4dd0ce21374588830500a61b2a0e4c48709260a940e4869916221954222824508a905ce10388610a7e1374323816907ca219423083bb077205cc24384930afe07245b58d5482e7137434a869d0e8e10a40b98d9c88c3081c43087050a7e1374323816910ca357434586d30e3a1a543a1842908ca17b4230844c8853109421487ed0f021fa43c5880f089a35f402b846c8d2b1b0c3648b650fd61e34226846508da10a405880568d17218438282071aba14fc26e864702d221943a6874b0b0e1a74352868b08ca11bc2268c1308c2370a345c20710c21c143a68d5d10b6219421284290fda1ee4345885f063a2d747e78a888d170e0c4ee8f5d164519be31b886280b31e2c02c87951e0a2c7215fc66f10b60afc431861510e61ca44a583c3065e2aac00a8b871e4a386c33d82c30eb6326c245885f0b9a2e0c23b44c5898a1cf20e4c4dd073e30d43f987b11ac237940e4467198261e1c6a987da8cdf0afc03c8862857f081c31b88790e4619c442f83d9065e185400a839d170e2e643378f251c3621643ad8e2709f22a1c497848b10b6300c15f46878cf62d12338cf5f0c6e21e41f28bc9002a321c1618f248cdf386c7d3466d8796101a331c3710e7d081e33187670eda21e410388628ccf019c5da46638e7e307439d463f8d0e005211cc239002918de43b82070c631d04317c3e51891081e103887686e31a3c00a42078e520dc4103887286e3005439e86871c36131c33d873b06e221a42a889fa86e313e428284570ab6005432388650b6a16f41b885bb11b6057431786d30ba218dc36286cb0d4a18c231bc4f90bd20be4181885b154a3434787822f1d5e2f1405546318df213642708b7b14ee1d32317c6471acd186651880148c2f21cc30acb0b0029184600a873d1c3619ec34384c7202a17b2305cef9002918264238014844713dc27d841f08a21ad411142a18aa2155443c82a111310b6e36582db0d85172e37d85ca80e301c446a45fb8c7e1a8426e84e309b60a942fd86bf0e9e1d2412786d30daa1c744f286170fda164469045fb8c7e1a8426e84e309b6160c2c3879d0baa30d468a8c8c8a9b153453045f988da37042324053889a304c3f4805302161fb22fbc23b0029178e11480148bb30074009801b0839170620f85048b7f178c2104231846200522cfc26d015516763288b448b231614772458f91ce193446e458d970a00522c0c4e316d63a4a28bc58319f20a943a786d70daa184428b41838cfe19f432986f909ba015423785eb18621aec76283051ac21d3c0c18b5e88e32c8438785950ece272423885c0890714f424188e28ad72e1c00a45699d66363c3ca456392ce00522aec70507761fd44868d9e8aaf094438489cd1376175c2b7404b888e38443838da301f6095412b804a8a5b0f6c1cd452387b61d7434c86390c51147e3f586cc89e323cc4a244cf84ea1b1a188c769071200541888b2711c2103a25dc311002911863f58b6480f31ca403c820798de005203cc01512e604d41be83c3065e1ca45558e65048a288c5c6836703da252c10384bb1716099403c903f0622101456e81a712ee33f423044bb86fa0f0c1978729155625cc03c8717172a2e7c245816088c33bdc13a80ad06fa04d41e181d7048a2e343e888ed10f224f444c897f12a6150c073882102c2008471f855b007e3874099899308ae1a6c6a2805a88bb104c621842c882f13c436f856319650eae2a389c886e3151c4374363813637a4456406b80d6217a0e3c1c70b650a962bf8d48838f15742d841b38366071c3ca42718f0e206211ac2e31eb5074e0e98cc8844b292c00a411f8d160052061c2250445029643c845d10dd01fe4718c730d7a235203cc37d014a0f0c1978ba880d7142449d8460805313843654015805222f411a88c311a2005425d8426802b00a4468801502c601fc08f83ab0f9a22e40618235118622f403c88bb09720dc428f88d3093a129c44d806b1e8e015415287f4823f08d446180c30a8a234400a8029117a01e445d84b906e2234c24e84a70e4a00dc7a3873d0e7601ac32684dd0cf6047c1dc86c30d961d1c13841e98eda31da061c1e910b901ae468801502c608d44618029117a01e445d86ff09720dc4469849d094e1c9462b80031e8e1cf4464864d09ba19ec3378671006e01ac36186cb1afe0d6c1708621048a114c23e8665088a09d470887c4802b21f44688015113607a442e82351186) (ReplayFast.packedGroup 6 0xfb61f680148e0b1c4c00a47039612005225fc4bf00291bde66e80148dab2d0c00a46cf95ea0052363cae500291afe56780148d7b3fdc00a46b5939e0052156c2ad00291abe7e380148d2b2dbc00a46939d5e0052347ced100290bd617a80148d1b3a1400a468b9e9e0052342ce1b00291a0e76b80148d0328dc00a46759e920052338cf2f002903f607e8014887f10fc00a465b9db2005231ccb990029185e71580148c271fdc00a45e59a3a00522eacbd9002916064b180148aaf2fec00a454d92b60052293cbf70029147e4ab80148a2b2fe400a451197a20052287cb370029136655b8014892729b400a44879782005223fc693002901ee03d8014858b0b1400a430d861a0052185c30b00290b1e163801488cf1a1400a42c385860052041c08300290aae1558014859f0b3c00a4087810e0052040c0810029117e346801485970b2c00a42d385a60052110c2210029089e1138014847b08f400a43138626005218ac315002911260f58403921e00521cac72907350ace1e1883e83ab0eb44ff83c682830e2414b8a0103aa0502116c22d00290ab62f282ac80fb01f400a42b19dbe005212fc5e504be0acc10441e789ce1db40f3853f0a6a37144a241e783ce29bc27383fd080607740d3876d06220f9418e806705aa1ca4158893d1132253c4c9865109ba35840e383e30e7a371433d89710d8611241ca850f0a2211b44998dc30fb1112636187ed0fe6208c6e18d710d550bde6e2888e8563000c394873d0cf637144a284dd0ca235fc36182670d320bdc154c2a90029079e53781e70562139c0ee81a70eda0c4409a88f11e9a24144408067059a112461f88f50ca206b453088fa88ab161c61342b18e520cd41588cc088930b342a5855511f6397c47a442987122d7458c83ad01e23b7c5fd81e715aa2842117c3890bd2005411782e30852091480d8406845f082c1178221142e107c4f144298ed20e2404d85e905c609142ed8b1917162bc416580f109ee415c33d868f1a9619d428142e3852e0a64037803e85c30b841718b5c87c7063c803410584a2041457e42cd92060b3429a88fb0a7e23d429883e28113082c044801487c7128459088ff084618d42e783019f3a17b2172cb1702190b3629a88fb09ee14fc47a854310c23e842a188610a6a23ec29f88f50c42153c41b85bf1e7e240a164c2c900290af61178014850b1c5c15f428391de026c45042418d4200ba11dc71d19a108a654e8014826f00545e08137069505b600a838518ca2f046fc88868167216407d888e805f02cc017854d016618e4321825102da0a0c181827704820bf41828281045200bc37f8f691376062c07f86cd1d460a1446b890b122a154c541416d816600bc09082510c861bfc15e861d04761b2422f816d10063e3215ec63906060054142891916162452142c02f016607ac31c830304ee0be411483ad04a2190c20584050eda1dac1c2898511d60b3474c85150d7d09de4b78911040a132a139c76d0e71090612886430dfe356a11dc30504e507a67918014820b08541728aae816702cc29882510c861bfc14286390c3a26ec369844501e204146a8857b0e9207a451d897e83d30a1436986ff016614c40828d510af61d241288643137614fc30e80f1088a277c38784a1129d042e4e18014820b094432189bb016614d414286db0dfe00bc090853f0c3a11243f787ab020a034406782290316173431c81e90a6225ac4888945086a08ec47189a50416042a11dc385160e090428342298c8626c20f4c6431362094432186ff0c3a02cc29f853508921fbc1d883af0f0e0c04059853504a2190c017812103d1087e6e2896a8427282c2d840b382d20a1436d8643136209444dd818b0dfe00bc09080150166082c11d8229047a09fc27f87a90426041406780d1134a20c2109c18b0006196a059c169050a175c2e68643136209444dd818b0dfe187431c8f69005e0484085800301fe196c13f8c930166087a085c64304ea07a416c83050f0e1fbc224845709ba005c50486c281670a142ea8643136209444dd818b0dfe187431c802f024202cc07f81e905b20c1413e87870fde207c22484dd0d86042c34041e99a7a1b2422484e30fde1e3c0b640b384260a142ea85d70db6190c4d882510dfe18e47b4802f02421de437f80b305b209da0d2ccdb111d05a631c897d02d21d0431c86431362094414285d51376062c01781210cb602ce69e82830d8a1b2405984b102da1a04403878a82d318e414286d30dfe00bc4bf81690e9225ac2bd854b1aa100be0d28c8103d2150c32186ff1ed200ba0f4c1a503d2151415e41e987c624e4017c643034a094469581e904ea0af414289bb08ae01547bd85270b9a175407b801705fa082c36680150aae1fac017846709b218147688fbf0fe50f8e0d283e303d10af632182511a561bfc7778f69050a18744dd85d7057a112407b82fd0a3d0f8e21483e3086a0fa42a8898909422c5c379845512e21d9c4f04455933a11d448843e3807a251450d854707c6253a214c27508ae149c00b820b1ac600520f4c1a504a2190c37f81e90a863bbc4dd8f69050a187469580fb01ee175c15e82fd0d9a155c3f580490892184c14041e98c861bfc0f4830304a207fc7b48d2b1926155a0f4c63912fa245414282510c861bfc30e85d70db624c412886430dfe)))) (q (q (ReplayFast.packedGroup 6 0x1d043c7823706ee0e1443d888110b21ff40458189111e225c0f880370a86044c4448c1909ba060c1f58c1283e30224213876d0cc63e0a059c13b1126191c0598937112e19d40b741c187fe1a0a0c8c4b9011102ce04480b310b204d41c48881032212ec3a781ab0aae07ac53785a305521cbc5e383990c721b9c19b82b710561d9403182bd05e60a5a0d5c3ad07920f1c1fe89330b4603c40e04191811202cc42c813511020c4417b40b3811204ec44980b3119e0c744408079112d02ce044888501660eb41e483c303562264440808b063a075444782c309ee151c532871b074502ce0c880b28357022409d827500ce224c32383e5110a0eb41e483c3078e226444080ad011600dc11d8d5d063a07545ae8933111e03c407984f71552222426e83310cfe1fcc12989a28167022425d8399144a0aa405282ab035622040f886ed066e20ac16e84270912145444c808b01650b761cc82ab03e20cdc41580a505521bcc090850505ba15641cbc43712750b7637985050a861bb404484bb0a92222416e8c1b09d615cc2cd857b0156358403d81a717890b7621e893a83e30e74394889683570e6415484bb065e0df403c89fd03e10646090808903222e34197837d00f2399425d826503e2295406c81aa832302240c88335066e20ac1cb84bb057a3ae416441919102022413a81910dc20b741f088970e763c943b4867b113204ec449864701120f94442808b1afe07221f0c0890747109c44b419191020e8c04481911132022c44785470d110646044876b12ba06421d1c089074622643978bed112d0ea617086c505ae0b645ae40978f8a1e4c04b80bf0d961f7441384db0cb10e8e09089d71102022409d82751126191c1f28741011600dc1f0888f09ee14bc29484450a92222426e8e11066219ec792889686632ccc3e286ca85ef0bdc44c4237846e0222138c291073908de1c184ce8383154c1c488b2834b108c61e833083231dac39786b3091104de65d82ab066a2c4c6608315059503fe2d985af095a15f46224089826e0222059c50b0a8e223a044c8970112330c3948c790349022643f80891102225c09d80ff0cea330c60187708113225c33a8cc30e52069463c808910b2150c42c8897046e115c07f813b112618d444181ff110a09c4059819103822c6409684e31516071c12a8f170cfe19f43ed408981fe04ec44986350cea330c39481a518f208dc22b812100ee15547d08105084610bc4fd887b142e022460d4191910603fc37d831d111e064409d8893110a21640599021038a233c290813084e3225c58a82378e8203fc09d88930c6a220c442872903fe0c742e788891cf214fc1d1888f0e1e08dc1388dc510b109c626e81c515fe35840e383b104e10e8e444853f01fe36142e341a58276224c07f85cf0c6a22643b886111ade151c2a881a4855f269c12882ae82b7137429f846e81030cdc1cd839d0552057c0ad80ab0b021c6404082d281ff04ec44980ff112e19d4323816f9e4a249428440ff841603fc0b788930c562a820b7c64701ff225c24f80ff065e220207fc13710fe0ea443d860911260864108849f0de61bb418d86f111061f3419d80ff1132022c4478cc30ee205ba07fc8850c12224c16180670ea631e479286850a0a19ec60d85311516156c1d188591b8a15544478889032203fc26e82450d861a6438a43a3838a2e441d1449f875221ec34f8893093e0b0e2f382c28f9b0844033888506360cbc19f8881016a34dc1d883b3149a036c36687bb1b76096c168449f912e19d4394849f13b6173479286850cf6359c60d469f8c12225a1d4c13710fe09d409d893684130aac10442c385ba220209bc1370c1621ea09bc883161e0ca41818897026e0fbc0d9c3ad072a0b0c792413791060c0c329833907521f4c3e688970e521d0c1948f250d0a19ec31f8c1b0d961b142ad81b3026e0fcc1d68e2f0c7224ba0d9c8850d3e1a9424a84db149904de0d98a71026e216232cc42b0641139627b8aa889130f24397876b18fe1d7c5ad85970a990d86154865885bb188c31088990116223a0fdc215063a174c1248b5d03f60b742724187982630644b2405f82ba24bc38c805f015503fe5ae8b19075e03fc1b08489030d20661b884ca900f09142ed8b5d075a0e52401c20d063e0cf2152c02f1fba2a4213dc6350df61a8471185fb054a093c7498a75060a09ec33e867f124229ec3f94801841a15ba3ffcd2b0add0bde04582f68cc3100c19786608ff735742bf8eb307791ea63d485068217178c08547f7964a246a177c64f05de094461740f581ea037c09647d78aa21f56282856505d91f4607389a70f8f01e448247c38ad63ab426347bf8fc21b320c8c10103211ef604d88fa8c8b191469f4469886e11a23d8c4871e221d0c41945f78bee08b445847af92760bb428447ad894e1c9435a47ab847237d23d4c239044e107a176c48705da0d2a3cec32d0472249a176c239083d0b9e17682e705911e6611c88248f2f25543b74429844e2ac200ac429002907f60fe801485270a4c00a4033806600523c8cc5d00291e3e6a680148f13254c00a47839c0a00523c0ca3300291dbe5778014818b031400a47538fae00523a7caa300291d1656180148e873dfc00a473996a6005234bc69700291c6653980148e27260400a47098e32005202fc05f0029) (ReplayFast.packedGroup 6 0xaf428588b50a9213f6696894c89cf0cdc3cb44cf8eda34ea265c5d71fc912e6311844f0a4912ce154852c89630d0c463833c8953063c42584328943202c2af83c1107a36da054c0a916ea157c6dd8342893f1ca4244c63f0e790666052819888bb12b425885f4887b13f4158442f865e08a201cc0fd00721cbc70589270dee074c2de85b705522dfc3af4427927225f447588b5120625bc3278215063a0cf48108af300aa39021f5c595001d08ce26e853f0d8609d41f2803704661a741988dc3038639444798e13096611721c1c6ed160508ce473823311ce0e0c74189dd10490bb637982ec8017192400585f518b625021f3c17d011105de0bb808887c30e1430c43d588ce1e0a1d1c11509ee122c06e43139e6219e2188cbd701110c2e58a896a85d310a43d442b7810e022215ac4f905630cbc7de415982b20222150c54302420dec4e54263855231fc25f420193ba141437982008343262425081a10dde13ec3c1882e82eb19dc0ba42298bce21547cd420d90a6098c3108450827b0cdc19a8927010604f40be41df8e320af4164413d9566083409e81df0dda1a04342801283bf077c0ee80c5847a03120efc1dd03be2acc0d38228845f019c652413d956604f4106c08303f504f60ee820d15660ad437686f1027a19e40ef81a708ce08a619789030b9224644be86ed0dce22d4181852307e60ecc007422396b222d2106cab3056a1bb4378813d0c7e19e20fdc2bd0d2504f655982e90d62077c0ee877119861bcc19b83350a0a24ec09e8ab10d2907b62238ce4834310d41f4810a82df019c1f18cc71ac104e60ef8088820f253472d896e815f30341d083990342344a01cc0fd0452141420f80830dee142c0e9803905cd00ce31f84c6801f261400788790066041c0b788ed198627c43f880890e5202bc34b40338066194c323863b0ca222dc4bf894f012f08c4315403382de23b4083800f10f200cc4c28139127a025c044872918e2079e18e83410a8606e4099802513aa03cc8118a99042236ec3bc877f10260f543c5821309c6016a04bc9850c5e025a0a5c521025d025e0b788ed020e0c7400788790a8600cc4c28341041604e445b891b09761b1c0a58a990c2a1cf44bf867b119e0ea404b81918386370c0994097812e1f145a24033930a05bc476800f10f2039c019808882971c943938e768273003c43c810702de23b42a1831d127a2b8c05e814b0ef61f3c09c80e703220cf44c28cc30ee20f941d3419182de23b4007887901ce041c19d8cf70fed04e6083816f11da2bf409c414b863a019c07080f31b4e0d0205ec20d049226946668b188067330c0198770801f02f445b8d0b12fe041c0b788ed16b205bc4768985001e0f941d28c490321003e05e88b71a1625fc4c28cc3123627c40a58089001e077465686f71042021c3d68e77154a27ec2aa8f0e8297193c0b788ed042a041c62d82a5134a019c49e816b02ce03ac07181fb11e61e144a787ef162a112c4b885351672264c4d140bd930a18544bf80bd020e05bc476893d029611640c8414b817a246c4f884e6828f01a41f340bd817a04e20a0cd270d9902f64c28c49164a26140a08c4909760e24083816f11da051c4a781e70a7e13742028de7075a0f1c4d28b5d00d202f20a3c16f11da05044c28c490c8e12ec1c485e9020e0c7449e84570aaa051c117814b05c6082c1a08c5b142e05ac07581670a6a03fa0a5c147020e05bc476834f100e0cdc19a89691041051e03784bb0712183c3b1826714de052a0a0c98518920e24083816f11da0c7449e84bb067e0cf41058219042207b40a082a100de051c3e58296828324f40b788ed020e0c744c2833f067a086410881ed011212ec4a78c950ef21ee40a083ad03ce155a0a0c31d067a08441058647071217a413a893316ba03c4122814105c6011412d815b0bd60ea20f6c12102c60ac43cf83ad01a224ca083c98503da312408341ed856e1f1c45b41139092187c13480430bce1d4454f8222820f261430a8107062221e2083c97f020e05bc47689850c8e044c7ce8d94822705bc47682b7130a22dc48281ed12360e94044872908fe1a5c0f1807d1d6d041e15b8985116e24140b788ed020e07b448d83a501121ca423f830b00da078c274831300fa0332083c121020e14f45f38b1512e1041e0b788ed12fe086410882b7130a22dc083808902260c2a083c93d02de23b42af87790f4a0adc4c288b701ce1f4448d81b71016357c1fa812d08660b6445481068617082c1d180870d8e05f40bd830b13710e8e1d186970e4a39da1d1c78113f506460c880888623241415b88b70702154c17b8e751cc10bde4f7814b028a01a425442b7920a0adc0448985065e2554394869680b31de402c42dd8e6e373a161c5330b8d0ade482898502de23b415b83a512361c0c1e1878914ba21e431c8821004231c40b788ed01ce194c49e82151be60d0436d831f0bde17c43c2867b0cfe1f942658d430a8606e408d42b782de23b432989851a1625fc10a8d9504a7297458d416f83d205ba11bc20b190d05be4c283290696082c68388b712fe193c176816e83e33c0469641e58aa61f520c8c1df1c1904ee0f28088822715443b9873d0d0a18fc4fd8e76816715543ea408b87ca0e244f6889c8113225c044819111310226059887f0276224c3238089110a)) (q (ReplayFast.packedGroup 6 0x1f603e80888107020c04441e183c202220edc1db011107760ee808882a7054c044415182a202220a7c14f011105c60b8808882af055c044415582aa0222250c7410ee1126e3a085a288ff1d042d044718e821ada007c765001d10ce3af800e884f1d7400744178ec2003a1fdc597001d0fa63b5800e87bf189c00743db87b6003a1eec3dd001d0f4e1e9800e87a30f4400743d987be003a1eac599001d0f3e314800e87930f2400743c1879e003a1dfc757001d0e963aa800e87470f6400743938ed2003a1c5c623001d0da6396800e86cf1cac00743558e1e003a1a9c711001d0d0e2a489d2839b1c8c0074187830e073207fc41301fd0bde0c28568830715140c142f5863a3692173c31d18b10b9632b83be850f1c042fd42238b9e296a10ec539148102c638580b0840b0ccc1d141f387723caa0f6c707082d00d601c803483bf1c1c0f641d78e0e332a0e9c543153106be604902a83431c1c322415b8ca2056a09bc5e3026d06661c082f68293104c622406180c205220c9c3c303ad05f60138c3a82eb1b441aa41418a8a2b2a09ec7330a01044e398819882230cd439c40fd8a960b92032c55500c903262ee83d4818318842a740b18a7a03ec1a94087806236da042cd37028100e60188087007233c404480851405021e0188d5f07e20224042c1a701fa1bdc2738926807300e40db8089034e0eb404281af0dee33ec2f24039835e22d40608085010e06bc49c83ad0072003c4ba83b30112240c2f284af08fd00e601880c907ea0bfc1d680b110161d0401c83c10fe20222064c3ad0162021c1db8433001e039c01c8088818300c40438085046206bc1fa82ff0162202c37486e11a3e253470980c1076e2972060c94d1272157c03386cd11ee2f541bd833d12de11440fb8bb707f6240c134870c8163021c018880b010a071465489ad19560bfc0588a47134e04cc2198415000a104c47888a312721ca42908e81022502c60188087135a0eb465482ff038a32ac405808507ca039c06086150b9222d411880b111fa253432884dd1ac2071c2bd818f0ec21e5434c88050d8612dc2bc40b18b5e23cc2bd894d1d62347a054c593001d021e04285310a8614f40ba82a0810b02a404480c9010e021407e84e702222092042c0c90162021c0548089006207144d683f5075a0be407e8e0b027a209404282bd195622c2042c08305920b4c3398cd5010a05ec0c98522827b1cb407e8e0b1d563a5c75c8824810f0324054813d038a00c41fa83f105b20eb417c80b112721d0404383b1094104f606480b10152022407e86bf0ede221c088c6f703a60f6c01c40c98152022409e80c1006206bc07e84e7110e020c37b8b7103a6124c0fd8223120503060078031038a0fd417c83f1075a0ecc0d78087811204841f2890301fa0cbc3e182f509ce021c0a8888702fa07cc5b880c9018204441cd413d835e25f2054c0e7015224c409e800f12ea150c29e82a1035e068209ec0a912fa02c60908723023d02a60db803107ea02c42a181b701ce06bc09e80a9001d06be0908729023d02c60db80e7024200c419c83e51abe0cfc1d682d906361b6c18e8343026610cc0968215043202c44fb80f10a420f0420a88f1180e08a20d0c1b7015212ac4b540a9806224e4054417587d2077c0d0413d854214f4298813d034214c42a2853d054205d4018893912de13dc50d84b9088a18d40d785cb0abe0b0410e86bb1b76281c1fa41af8b9e18d449c803100ce0814548413d854214f4298803100ce19ec09e81df035e24e44b784f7143612e41b384451522173c102c215042208642e5861b0abe08747698cb7107906be150813d035e077e22f8467098d06be29e817586f625aa09ec49b094e0fa4348411f82ea3c940ef81af023e14c42a1853d054211c4102411f83be31e40ba81df027a3c9401881af023e24c452380e7018d06be1438f250cf600c4323855f1b2a3df410a83f107ea0bfc41e818f18f2150c6b081ae850f07141b441df82ea3c9433d8031001e077c3238d951efa00c42af8dbb16ea023c046883c83bf003c09e81751e4a1afc08f893109f202244cf897482eb04f431b800f10ca0a1c4308f25023e21cc22c80c6827b00cc39e4031874a022401887291e4a1afc019c6850065031e35f8088813b1d9c0074031874a022404e813d006203144818175018e143c17a80fd02aa054444380ab01060aa40ef4175827a0eb41d98f79001e297404384b3156605f2063c8b5060600c41d28089013a04f44aa8cb1010e2d040be40c5958e0222018c3a5011202742878339074a02241f280fd093a129c3388887014a027409e868d02a2020c0ef88b5060616341d68731015611fc173803107160fcc0d3893e813b14541d2808901fa139c443887706721bdc06280c10192031c04e811181fa139c44380831d2e029465886170d2902761d2808901fa139c44386f7067221dc28a80c5018e020c04e82c8818b03f42738887010605ec37b819316e20f9405581fb018a149204ec3a501120f9407e84e715620ce444382bd116a08f449d86f7034e020c28a817510ee02741c98427183e0eb4088452588fe109a291c0830a4514561d2808907ca03f42738887010621dc37b817b03260dec0f980c701fa139c443808302f61bdc0c985150a470b2434a82a9189d1456443820b1562) (q (ReplayFast.packedGroup 6 0x307c194815914c510be4be800b039a069c0df848707ce1cf404182c719162092206c3df02250ece28780aa870705441ce436b8a6a34e211ac6fd0dfe026c481410d916a043443b80390819043631a86fb0b9e08d422b803d0a7e17a400588b5075a24e4090810d1f3e111c12285cb0d320dac48183b106ae0954217860b0a3623ac27980871cf2269c6dd879f0d9a2b8426f8f6a86d70d4c1c0838306d63fd4007410d801625bc1aa88b50136152c783810d0af613240d381bf0766120e0fe8886885f00c4206c60b11d50ece48183ad0766297431c43f3865a30a2177c8b512720bbc172820b042a2c3c47542e580aa03cc07b80fb05020b947d9890c85df03ec4b784f701e224e44a682ef15510ae645a864f1c9e013c15c83af81f603c449c835704a22b643f4896f09ca1134588894c86430fac219421b8dda1cf4643867b0c7e09d42f685f519ce3df426385d30436156c3d987f90eee136c16d83210d8508be194822e868710ac673422f80720cbc46a8343045e0ec41d983af06ba0e340db86ed0d0a120c46c873d1986185433d863f013a239c00989930c8e156c54583ef8fe6303c673438d8dda1a14041873d02f618fc0ac801286bb0cdc19a8830868700e447542598aa214a2117c039066a0cdc418831b15e6238c1f2822f001611048218258845f00e419a833710620d3c18d8af311c608bc1ae80f106b609141f28121071a0d0c0e283f305f23b3c0ce893a879b01540ad429587160f7c1b3831308f907fe1e083e9081907f604183e6835723ac4a684dd0a7e06ac14a82dd1232381c01c80db037e2b844d588770b620bfc0c783cc835723ac4a68097120606ac48c8e070072036c0df81ff1a4e0f3443b41ab91d6240c4a68275012e24e41f281fd035621da1e6c93913ee1e1c3f2842e83fb019c29f83cd0372039c4ea81d30aee15d4709813301e615c4028899911161f143f98255099619a44f341ab920623ac1c483ef0bd200fc25d874f03fa126c0d58a5d0c7210144438a6f066e1206154839a87df0fbc4be442f89ba14fc04b89930bf23714223896e87df0e2425d874f093629741e4840514de0aa4240839a85bb04d41be8877092e275214ac3530e2e041a04bc651129a18ec32988b50c8e025c4be426989a629ba10ec32f04ca40447304209875a0f0c6d98902835f01f404183c70c72221c19b815517fd05362a8813b18120f9c0bb856509ce020c0aa8886816f103c20381e1078d02ce38b837d078602da04fc1e10809002e059800b127225f44758031007221dc3238d65120606bc45a809b0702143404f814d0b9e0104030821d0e8e075a030c381129a0b042aa806f041637ac149851f110e376c03080aa813f23ac01c8877006224e43238d65120606bc45a838101360fc40d3809f0c6612f44a641af807200c410a8dd313b212c473c82c0813f179c01883ef05f200e41c08269013e01a414b820b151e0b720a6c3ad0766240c1978b7c801702cc104800b07ca1ca439d84a10299057e294850a829b1ca439e873b006613e40ac85050b6a236a005c3e50df206bc2c788dd11b2239c66184a10e523c9424f86850cf6131c2ad84f90a0a14c42a985470b6a18dc4718573036e03d4319814d0336057c6ac842f07e608ec14a8c1f1d9e1c1441880210016174c2f684250fe62dec5f9442f87ca0eb41d9842f11a906be31883e5007219bc2a981af0e52166a234c5530b361bac6ab41af87ca00e4337866b0aa6249c3258565093e06ba104c0b307ca18c42a88773041200e4337866b12d2166c493420987ca1dcc2a886f911ce191c792849f0d0a19ec26384f9152e11a42118a3f0bda17d42e686db0b9e082c2a28b4911aa238c1d9835b15e60914337866b041220c22cdc9fb0d69123627b8fa1095e02540608621147e16fc2464593806235921dbc0f109c90ac61a38509027e14a2137c3170e7902ce05987430e521a1413784430f5d09be3eb8631016709bc4a680b304de164c305897d10ee253445a82b10fad0ed62a887730e8618e42e042b19272150c0e2859b0562160c2d881f9076e0ed42a186f904f60c0c2718b6717ca2ce453b42b18766240c2a1894d127225bc2a484f70e2e351c13d865d095e16fc158459b838a307a137c60b116a166c43b83e504de321a2cdc1e51e3616664818597800637144b745959ebe240a2c9c97d0c9e182c45a458d914627dc45843ab87d60d541d5450186a614022bec0130bb2007400d842108f915a61c58426805f22d401789028abf0f4c1e880aa8ab30d4c1e08432834715240d144af89ca12bc04a454f8712077420745458bce0ac21a1c4f70a8e0d541f5834312850efe661873d077e236c7ac453b80fa0222297cf0f02f514b648c89f1121114a678783e68a4b14d44884515874615aa0e5c6531232145430a8f2503962452011c02d0046056a291c9fb18123d6439e45219b8a244228ac2150c2a2452287c07d07cd14061d1842689d30e8c4c384b689cf0aac0888159074112e629d8b30896f29741d1800e89671ad420f41a389ca02540d189fb08fd12be0d1847e89571a6421344a794ba10ca1b2c3a316f9078e0ed80aa80db078c03684e900fa03320f7c2b705a505e6385836482c7058c0f7416182c60582044c179011105ee0bd808883c7078c04441cf839e02220e8c1d10111) (ReplayFast.packedGroup 6 0xe6e52e839117d10ac643b8939009e00944758067006208543278dd3058214fc73c89af1b9e12c436e8423037e3a344d582fb09a2164478c850a827f121c17687d50a12155478782b107ce1e7409f834c85631f542aa82ed05610e462e685cf07161bd219fc1db076907661e78568809f07640e6804f07d21cea190c64700490aee1f4833e84c70d5419041d987b6013c1b2842d07b6013c1f4833f07d20aec219838914ba0fa413184bf07360764373839107d510ce1f484bb08850fae1f48a5d04c60e6c1cc833702c10f6e02783e907d6133402783e907d60f041fd854d07b50fae219804f07d20fac1e484170d3200bc25343eb920604842bd83fb07d615344b7853d01f626541d684aa899b29742ac44a78716129a255c3e9081631fc52e850f0f22098c4b643db94ba124c1ed410f86a60f041bf81eb021d110e09d840a8867013c1f4820703d60f242a9840b0a9a0fec2e2442787160d9c1ef8426885b0f2402743ff8792102c2a683fb094d07fe52e8f60821f07fc2a683fb021e232c2ac43db98fe102a1c3c3c909e508ce1b384cc84030fa409cc3c9097d02761bf8442809f08cc296809d009e00e409c859511d506667af86ae827314b4027812100db0d3c11780390d5e23aa027c877013a01b402789030702154c0cc8565050501b62a9809d070e0802027c52d004a24e447584590a5a00c449c8553013a04e42b280b5075a01b402743d9806202d2036ca5d07060ed438c806c878b36b47e643b587b610b2141c35305050e460548432850709941ec421f8dfa1bfc14141f193da0d3204ec09d07fd079631f8c60813b0f140f282070a5a087c1c8809d07460ed40f8894c878b14b40f2821f040e08bc35743b391d214221c8c52d03ca087c1c88353064e29741d183b30e860bb4701856b036e18e449386f501b213340518b4a87232f8410fc207007208cc47541e583ca0094296821f04660c0c47589391f9a2a3c6928d8d07ea0b7c4b04347874618e214ac8ef1222242c2288a6701320a5210fc3c51142087c42d8039113a08bc1a38391069e08cc7b2442d836e02aa1e2c025043e14b411983c5040e23ac3ea8c870aa2082c27e4207840e21da1e2c64f0062085401c83c4843f087c1ffc2331169087e1ff855318121f5410f88ea87ff0094296864f024200c410a83c5860621d21d9ca5d0a010ec652e833487270f6c0db83b286df0eb4255436d86fa04d41e18057043a31fa1b2c3e906fa0cfe25d8790858b0f3c0074025804a25f20efc353065e0e8c1b7836d01e209140ef4239865e0d920a3c3ad028e157a0fbc1e103a202ac52e8639055206dc1cc833702e224ec55882c880af12ec1be8404809f154c0af4025809e239c012891503ee08e471388b10016073401c887300ae23fc1a9809b065e0e8c286839d16fa0a442744057804a2454027823911ce00e443981f700ae155400581cd0d0a06fc018808707ea082c17c89fb0d06335202bc04f11ce0c7471381bf006200e4498894915c223cc05a833f060e0bfc2bb83b101d61b343f0878d085a015c0ad4239804a24540058233839a087e04e873a83ef009448a800b039a013c473803910e61a1439e863f19aa05a64fd8aa50aaa05642974025878a013c11c876d0726239c0338931043e150c0dc80e713aa04cc078816904ea01e447f8003134a03cc4b580250eea07dc11984e50d42132a119c23907261db410f83c502d201e447f8f250cf606e42a18df11292337c119416984721db41e2821f0372013c47380e70a860e4c099804513aa03c46f889930e5222c4329814112921a140b488ff12960f0c24980a50a4e33541ff840109f22f4c792850501560b142a480cd12d613545244169809e239c07380bd02d1087e439823907261db438188ff0006087a0c3c54318661e1c3f28abb079a37fc454842d030e12d46bf44c980fa07841f34335866a139a1e2c7291e4a1a1431f8cd502b20c2c0f08735071a28fa0f7c37103dd0c2e0ac853b01120f1c162839884733a4431f83711a763352113c4bb0a9d06ce0548558809f25f40d98915009e1db426784c310323352027c487009e089c3a18825036624544be872902aa1cec1fc8e02844f0d341a3832d0f31013e0d98915009e322447f404f8a3e21cc2a1897d0a5228d44588b0f044e08e441280cf041606e4688833912621bfc1858545031200dc02784c9078915164be81b3122a14de1c98cc28617147c4398529116206e40a0853706162522027c125009d14a60d98119122905a62a181b91a2224c40a08c33025a14dc0e9894901e203cc4b58c9102d2139228fc1b31e22245228dc7ab0b810c5e19483168a331fcc4d180f31c9d143e19481b684b304ec3ea82590f5d13ce19481b707b6153426fc0ab03c2102a269c2b707cd013e02789510a3113266958305049232fa250cbff02a202aa240c6ff176d110e2b181d103c21534336442f83c202aa1eec40708120c3463f436f86a60e8c1b743d987b20db21edca5d07ba0e0a0dbca5d07b612020d9c42f12fa110c43981b7045e0d2c2fb81b3183d110e4be800b039a1a14221849f19a9110e4be800b039a1a1455289fb0aaa1d0c221442f92fa002c0e6873d12fa0dc431f8cd5085e21cc1178aa5069610a4163849782ae05ea217c97d0016073439d809d085e29a478d88b111fe))))) (q (q (q (ReplayFast.packedGroup 6 0xb610a8c5b024203c4068810102861e7c022802d008e2c746c889650f2a19fc36081c70fd902861c58095089e0e941ea847d013232c204ec025037623ac01d8147116a027408f81dd09a6109c2058cb1014215320dfc3ad07a60f444998b3b1eed027604e8903042a193c090810588b604120a3c1dd026a0e242ab8147120506ee29b803a833b240c1a982dc83330f242ab8a6f079e0d820bccdf3193e0d046888d430db60c7c80f414b875a27fc2af411f879200ea086c0f101f613944b740d38c1e12f4537830f04d1027e0e8842e80e3157c0e8840880d7101c20781e10abd01861e48a5d06a60df47308aab065e05442508a01013d017e3ec8f8b0f2901761f281f08083150c0e9814a8077010401d805d009e0094030806b00e2017c7af822d10c208bc1a540a382fa17b202fc071039a047c46a81cd052a08bc34283530746145431c8493073a131c2b6848b096e13a406980a300bd01c66de8071006206fc1fa830705fe0fc40e686470e7a371433d87bd1b2a14d410c8211192a264c4c88f7d0f0a35a44d187e51ac20d0a067caa512763d5428440618082013c035803b00ba0094030860b039a1a14086864710be08bc0674061821a191c0e681210d0a36f403085cf033230ac39e84f90cf62a4411185ed0846140c298854b0aaa2ec446e8b45088e05e20ccc1cd091101866de81cd0d0a04340308b1b0c8e2a2c7be81bf172230ac2ad8dc5176214d44cb899307dd04360df8b910dfe00c418e81bb1a4e11643ca848f09221e6c5d3406b808200ec0e6805d004a01ac0908039045e06643428f6d019f1cf433d863f098e13e41c88d668197020c15e84d880d700ec020804f039a017401286850c8e032c14a811f045a0664035832d0656108c20d80210435032e0e6873d0c7e1a14037c06f0562004c49540a182a605da037c159056205ec0418a3e808300ec0e6804f019e01044778353068e14540378685098e028421e4041833a00940278041120e032c02e40cf809e01042a1812100ba00940ce80cf11de3d7c46b810d13a9067601d81cd0e7a3d640ac83bf073a0e34495410d81e20cbc1d18228819f241c065c27500da026e30588d680db039c0f3404180760174027802510c601b4286809b008223bc037c353039a0cbc1d1827109d10106323828d11ae14340208275043e241c0e68685019e242c2aa806f1f3a173c54885ed0416108c23d8a9709da032c3418c22819f0c742e785350c8e07b416181d7200639e4212869b04aa125446f87210dbd026e4318647039a09d4030868518461cf455289fb0cf6108c2aa8ce7121613740ad82db0d961b0c6e186ab06121f24414406d8a42218a031c1db039e02aa030c63f081900ee01d8919007223ac02e827500c23d9476540618076048403689188077246402e804f004a21dc323803b1206026c2868063078a36b447582390082067403040639206026c29a83810c8e36f447580310472018c4a682c10aaa01bc25e820b1bb60a4c0f1406383be240a01dc877127200ec22c8dbd11d500ee43b8235127209d46de88eb0062021c4d383d91a6e349c06d820b04320844366879f07621eec06782d1110e096c0418063021a00ec21b894c833b13746978533037e00c449c8a8f01b635a42d8416986a21b2a08dc083057a067401d405d8236017414881cd004a0c8439e88a10072227411781210d5e073433d813f09f208dc625405d82362284012885b05220734323816900ba22741768329161e0e441058de280bb013c0df80250c8e228c0e6803108b20fc41fa889f075a0bfc183858d02fe15ac1978493068e1a14630839d072a02ac27c892f00ba1cf41c88e670ba905a642d873d02d204fe1b881e48237072c0278543024200943278291039a0afc11781c5183e0c0c1fa813f132612a408d86af069e1cf433d8a8b1979046e0e68685075a0c0c0e2822f007206dc1ca839d014a30ac27c815d0e7a0e44055867b0bda02b45a28c7d0f7e046a09fc29103960afc0e6804f038a1a1460f83ad045e00e409f873d0c7e0ecc61542bf839600940908291039a193c39e867b1eb2094c46b87af136a321a129c64f1441072e14881cb04a62f841a982be84a7073439e82ed0faa155418b413f8d0a04fc3d7873d190e18fc1638429092e131a0e5c2910396073414a804f004a1a1439e867b0c7e094a14ac11f10bd094e181864f168a1b1434c8253042a30ac82d88dc84a7193c548827f0bea0e2c1228423154a15f20e5c33f10c60a440e5804f0522009478d81cd090e0bb434282531636108c32785f50bda0e44196841b1f42242c26e815b04fa1b2a129caa500ee141c7ac8c230a960a520e5c025009e235c0e588ef04a6085432781cd0d0a14541978c2309f20e442f741cb84a6193c46b8215152226941c581cb02ce038c075816b11e632746c8890b166a0e4c2928992872713dc7d082151522210c0608832867f218c1488025027e193c0e688d70e7a19ec5108f5885630cfc1c94291916a0ac448c803911d608bc09086af007223ac1178290885b0154628823e85230d4c0278a5d0e860bb41d185150dea0e7431c842101420364587837504160914051823f096e2534272829087d7193c02a82e502610f6e0ac817a85630ac445a43b382b20e72158c919056200943278a5d06520bb458783910765) (ReplayFast.packedGroup 6 0x170a092d0491772014407b4123834e31fc099812d05aa0de201fc939002a0094323803f1c4609142e780e7054225344818e7904ae09544d28bb904163c3208fc8eb0eda34ec653873e8237005438e87c0820b1cec393813f0e7d04060f083fd01ff02ac154839881ef1e5436687790f76096c77740d9834623ea060c2f308e100d648380350cdd028637c831d017a2b8c130408d895e02542b6817680e30f940de805d0232216a02ecf7500b901b61e0835309762974521832f171a2aac202819509d215b406c816080d71fcc3ca87df19cd013e0d881c30b5605a2025c17107310106035831500e2153201dc2150c9e0412011c3c903ed005601d804f004a00540dd80230082012c4ee89ea8097150c327827506ee240c37f804b0372344403380df05da0ae4177813114ba0f240ff8329161e01541c882a3041617c42f784b5166a09241918f3280cf150c327827518660bbc096404b8c9e0e1c20082ed090e120c196834b04160e6a020c03b002a06ec3064023802a06ec01d81191169005601d804f004a06ec4758023002a193c10a80410a8606e40738178808309d4475887714ba0f2431c804112060d4c1bf82b30cc1010610a864f18b626945ac82a501d6038c0b5816711e62534020896f0a6a264407f811f1601010627b80c11f42221a00ac1bb116a008c01288eb127200ec02780150a8601b40ce4015807606ec45a88770082082c00a84bb033100560dd88eb009e00ec09a8903071212ec01182e3035609142ed8555002901060dd88eb007622d409a8903063a0e240118025009e269419e816b02ce0f244798557129a29bc06981b7142e1bcc7904023804a06ec47580670076013c0118877008209d410a8df30096240c1a983c1011a233c1a080f70246028422b823f079a306433282450846111471c841081430854327806718b60d0446789031be6150c49c894d0236393c050827f050204a408f81010ba632742f886c1038e052208fc4db181616ca080c21518b62cd44d18d910d82071a050c94d1272091409282470ef6047c24e8101014225ba092cc5b1d7e174c64e85f10cfe052421587dd0f260f5c2b0852a8237085408d412392060f041a98543084e048c11f8c3105f20b5c205805f03a2078421680ab0dda0762091c9030782109c3278543129a046c7278c5b024604942e98c9d0be219fc21181490856142c3ee85490fce25bc2258d6c824b193c49c87790ef61ee408f825d0f2a09fc0bf82f909bd048e1a9826d079e076437484731811047e49c82fd19d21b2436284d50cf62d942ad8ab919620adc260411b81e204943568281048a2d2c1998397110d03de475887700ce02344678df3042a193c2a189391522285c25a8c5b01ee2cd43bc89a3047e30c426e824f060a071c0d8879481ef092c26586bb04fd023618d84c90769012e47588771be6193c49c83e516b22b8c05e8d30808306ec0118877009e150c01d88b509760104481835307820df45608057034e07440f080ab18a60a0c13280f1066604c444380450235010601281bb11d6013c01188770a86047c01d832112720c74467804b0082137409380e1024608443bc87b9011a2c641758932811b03dc04641239272137409380e10a86019c18e88cf18b6048c58c89330a82091416f83ad025e23cc6b081c718160f8c3f9412f836204a402f878708da040462f412389ba150c07b80fb024a048c0ad81c70426109440a41278a860c7446789a503a602340978b191266150416f8372811b084407d80f31b761de440987e904261134093846c808322d42a1894d0c1e043458c8933048a0b7c04c808d025a070c020408d8976038402f8131008a0a7c14d83ed08020af444384d302ee055c00d405f9272069c0e181b109a60f9c0bb87951962020c0ab877903ea221a025c1bb11d600940118877009e150c033831d119e00ec19088b5097624e41f285cf1332023422b804b007e25bc27b8139041608440a3833b0296150402f88f707c635820a3c09d038615bc0978f15163104e61aa8457007a13742e7854300ce266418e88cf142e269462d80e101a22c6412a894100be071a068c0f102462bda046c5cf0a86019c4cc831d119e04e4108814701c21de43c5814b00be0344098808d00b5017e0e181b100bd052e07b812301a1051e2a1809d038615bc0204139863a233c6db8a91142e19fc1d3842b0fc61f4a08fc03b037622d425d802310ee013c2a1802500d60df408f838b0272069c0e881e107ee02ac0ec83cf04ce1ba420b87150af618b47fc411f91d612ec035837d12060c7443b8939119e052c0fb84be81a30c74467854304220274070833b1e2e1dec47b881109c6071c2d98b651ffe15e204ec12d01e615bc3bd819109c6071c5b2402d81c22cd2011c03b037623ac01281dd028e22d4327802312060f043674023837600ec4758147116a009404e82150c9e077426981211272013c4d282a5071600b4332894d004606fc1d680d11632091404c8cb107ce05dc0a98369023d02661c5809907be114a068c35701a2062c13f80ed09fe1e8a0dfcb5d1c2e24ca016c147116a019c10a82a50716193c4d281dd09a624e41f2855516d206fc1228249049a02844b78535005a04046588c0907ce05dc0a9811f80fa15b416280aa82030e2c1b3809907be11f400784451fe5)) (q (ReplayFast.packedGroup 6 0x302c6f985430af2202440685d10e3a1e9c2f78669012633e42c385a7000213d202fc025002a006402280d5191223ac03882150c9e302c6f985430df21c7c2bf8d5d1d660eb42b5804b0cf6327464f8d9101d22cd402f8d608097023c02583e68093005400c85430af6160c2d380d700921fa402a81411d4e1de206bc015003215ec2c185a5089a3104024c8e3012a2372000c0010092336206ac0450032005401286f90a86240c06a88eb063a233c038864f042a37cc0508e4f075e035a038c025116a01c42e7863509760094047865b0552027c0914071916a023c091817b03a207840aa807101550356243808f0e86221c0aa817a818f00944de8b350bd901c638281fb124d012e0e881e10a9a0f1c05582a900960b3a022c045025e0354022c045018e0474022c877008a0054380801903ba04fc0388127000604a418e88b512de0e242ab854b075a2db2093c019024e005209fc045004a240c0b6803b11d504e61c289dd0f6101160228661025f0f0c2b5808d03a207842a680ab09260aa437587330a221d6a022c045023a031e39486850e7a18fc063875a823b07741f381fd023a3c3c55285090dd612ca08ec555023a166c42b412b8032137429f802508da056c22684250a250236269808d02ed049e093889e8253371447141278936089a022c04510ed02360ac875a808b011400c801503ba25bc2a5808d02bd04162aa854b1289011600c8015000621840ee817703fa055402240cb82323b2c0828fd707f2055471740898e5212ec0448083057a032c0f783db1855022619a883106ba0222080c1ef0e521a0c62381590e763c9418581d10201049619781030e521324250408982aa2ffc03e8088823f01e442d40d583ba100a029c019002a0094430885f00061ff4029862110dd02260f080888183005433280d508a20302047c2b7011d040e394849281d70e2425d8557075a0f1c5df8b5c817307ac09a837f116a1db42b14059804a084400a8dbb0ef2268c5b2869d04762d9c36180b90fe900b600a80250b9e1a844cc80be803300b400c801500162464075805911ad03ae00c801500162464016802504ea127c3ea85470aa61544488890b0cca18cc5f083270bce03ac37486ef04dd03ae2a8854708a200b413a801502060306060841080b30094792867b04a63d6200cc059003207ac2a9803e81c70e146fc82e906990166092847508ae005401680250c9e1be400c81eb0aa6048408f8939042a112416089030482269407580e302ca05ac5b482490f0a1dec3bc87e5024e10ac33f84ad0bde1b2c369830500b21fd41f1874c824f009400a82151272193c6c885f116ca1b4c36c85670af6162404a896e824b0064092811f823e05b46fb876d0b71049600c802d04ea199400a80250c9e1be40f58553042a112404889031272253412089a516b203ac071816502d62da412282490f0a1dec3f78125084627d458b841116421142092c0150482009410a864f1b2217c45b286d30db2159c2c5890d0efa13846ea411782760f9c0bb807d02a20e3c1e3854d08090436604849281cb1cc4088409b804a193c00a86a115220a2c711407b9696053c2cf4029860a00a2019cc8910bd007e1af8359064a157200cc033023e0964644807b0aa21eac23a8773003e006428d401f87e63a6c4438345055618e40888cc107420fe42b6801e80f7081c019811f0542009401680150652024449c894d1206062403d80df01ca0d2c1058c31047e0c1448681a907d501ee3278caf1576412417280f30d9a085c5aa404792722534481805503122ee2019c207006601ec1a7804708ea0532023c457004a00b400a8df3042a193c37c83e501ce0d0436b86db063e11dc2f8867f166a011c65c82fd0d761d2c3a4818f077901ee0198025005a081c23a890315fa039c0a64033840e00cc1a781270542009401682151f4637cc0738341195e1b6c18f807b0122253203dc2150c9e30c455d81411cf20bf4454818118d900ce1038033027601ec0914045945a20da019c02d004a039c57e8091120500b600a802d0066002c450403f98120cd401f4033805a22d43b68104805b00cc0168015008a002c48c866b12d211a4419404583d60e242fe402d806600b400a800b12321544291403f87ce142c0bb808302aa106a016c36d040e0094323801507ca00cc2a8845708ea046449c890311d60c74467803f0b9e1a84711899903aa095402283bb017e19ec33f809b0416285c01689a4813711d425d855105960aac604808115d901166d9811712dd00fe00a8025006611d408c88eb12721be425d860f021a24cc1dd83b9007e04ec091403f9632091418e88cf01ce26941058211053603dc02281b5025500ce019803f002a154c0058523123100fe019855303d6155c47283c680670054005803f013600fc48c8033040d01ee24f83e709a63c4a019c90b120e005437c80250c8e0a8466187291e4a19ec019837b09f2244428286330b7616f42da870517d60564497815d01ce008438c8b9d042204944778493015601ec5e2412581ce0ea4092403f807e046408f403f840e00fc093c13b0122048e1f384d3011f37f40d7403f81ce005437c80250c8e0a841b684bb012224e44a68903063a269482488cf042200fc0918125011e1a940f983a907723a4c33f8db31e7213544b7857b0a8e) (q (ReplayFast.packedGroup 6 0x25342aa8403021a29ba016c01f0cc200860168033003e006401a8021059a012400a86f90032009400082150c9e160c0d68b050582212c1a086d70dba29fc7598591077900860008033006a005400c8025042a09d419c801f0242000c01d89a516b2059c0b58045020a302401089fb0d0a044402884f1180218fc2618113014a18940578a6f00ca051412181c080a3005400c8003020a2982010c0150032000c4b7802112990116000816b02ce23cc00c4035803e006400a8025006a227c25d8389008a388c6b78245088a0b8c105868b142e13ec211807701fa2ca2022c019002a1be416683210002011447a81ad0093371447d40458712034a01ac01f006a006400a80250006011431a81730391011600a80190006007c0198035008a37144564045803e005400c83211b8a0e24001800101a6251429f84dd02de37947ce8044806b240c00a8597003100ce00f8019002a017c00f8033006a04e400a80250ffa235201ac275006a0f841c2874501c627744f485bf0aaa152c25280c0806b005400c88d5000604a2019c01f00320054045805d11aa22740018dc51761008600c848d0029007e00f8001003200540198021006a410c7034021803201240108543050a2632010c0490e521a14010805108c23e7404d40518002009432780e71f3a327a010c0490e52047c0128019002a00040dc80e71be204cc1e1807902062aac2b5863918c20c840ae892f132601440558021163602b402d817d0f16339c3f64049803201242a1887680930064012800110ee06e40738049116a193c10a81788093000400a8019078621dc01286f913aa06e41be80b3171a015c0c9896f0c6a25dc0b180a70b0603e405686a70d522eb2019c01f00320054012804910c2000c4378321006614fc43481a300760722019c019003e00540128049064221840008033042a2bf45ac818905ea316c6f3857f08a900ce00c801f002a009402480330e520c84430800300b213140e440598032007c00a804900661ca41908861000621bc00081a310d213740b78de51636011600c84dd002a000c36180450661012600f80330002006400a80250a86039c3948049159a09ec03340498002006419085430372039c09980251326014458d80490322173c0514051803200040dc80150a86264c6f884dd1ac201442c38d831931012600c80010372150c4c9832101ce04cc0128b1b03222e74044817d04220864673809c806721dc00c80150df2009400081b90a86039c481831d068204b46f888cf01e6191c4c98058803f007c016c0531231007e016801f0066018c64480190a86009400a8001037234443278df1132609ec0358c9d00e2358402488f280e3006400081b911ba031c06f80f5025a0edc471406b804a005400c80010372150c13d89930df219ec0c188dd00d6160c28b86b90b6101ae00c801511c63b1c2574063803e00b45968079113900b600f88eb06ee3edc64d401f805a007c029c01520860062016c01f005a014c00a8019004a00b42a1827b0032150c00a86f9004a00040dc8df10c9e019c02a81ad03061374031812a80cf00642a180150df2009400081b91be2344403388f51326068c47d85830a2e03d42d8869d137a268c35c8149041e17ca033c0190a8600540128001037237c4688864f006e06244c980670cfa240403540678fe614641248d2a80c71a74361402d80c6007c00c8015004a01fc038803700ce18d47ce802c80cf005400c80710006150c00081b91be20c844c9809309ba019a049c019002a046445381a3115901fe00c8015003e235401b807f02e6009431a80150032000c0e4407f802a006446a800311c6150c00081b91be2068c19088dd09ba264c033c0670d86360c022c69d0089019e00c80150006009433d867d0e7a04ac38d805118d1007e00c80150df2009400088771232240c47581b90a86046445a80370c9e344403380df05722434177801e80e3046444f406390b6046442f40018002006400a90430002012a01fcc09007e124c031405f91de000c290404b802a002c48c400180021064209802500960c84180404b92720002022cdc302550006000812500960114012805f0c9e0f9403f821500e101fe1f280011986012c02280250032017c32787291e4a1a1431f80cf08460f342fa820b161e30ac46e807f0a9227ea02fc00100be012c00a86f9004a011400c864707ca01c404a820b042208640e181b101260ea401680f6813b00642a180150df223d406c858303f2237c7794095802a009402280190002191c1f280710416024c01b802d0111024e44f84bb0201022601282190422005437c80190a86191c01b83a9013a03dc05f80e109c61de42d887b90e8e414a038c025174236545ce85ef119e0e9c07085d318f5017e00080cb01122272025cf9d0003011400c8015004a150c038827b00320094038864f008a035464488eb0a86005410a800120621be41a783e500be012c38f83d70ff5017e012864f0032150c00a845d0b5a0dac2bd896f012a253402a842508dd012e01280710c9e011406a8c8911d6085400083e50126017c2e885ef0cf6012a049c0250dae046c4d7405f8fda0064012864f0a86005481886f9030a0bdc3f9857b0b0633a44b7874b012a0b64618894c8003035464488eb00e201141a7805f004a005400c82150c9e) (ReplayFast.packedGroup 6 0x46001801d097603d44a68d7f0cf6004200ec0d70039011e224802e808b0fa452e83c904c625bc43b836d0402240c0d38aea803b0054016801c8087000c1e0835314ba20fa019c0d9013500760018b150eb2007443b898d0086322400188b512de240c017800301f6094401981b9127202c41af858502621a8c4a840438232007658a803310ee25bc475898d0372039c00e88b50086275407883c3008a000c1a98a5d0405011600189390b060a1c2d8401d91d600cc811801d1205010e00189030a8624e445a802f1d320b844d28ae318662002020c3e90782110c186854d07f615641198416801b0f0c030837d043a027c24d800c807f062c3ec403980060a1c53a403780062aac0cd82028067012c01980d9014e002404d40338096007a014c6e90de2014464b401f8a121b94284893b0dde1bac27c841f01be03240328c96803b0df40618049097603d403b829900f2386421082650dc626da009c07f0025004604782d28013056418581e103a20f1c07f400381ae0024001838b00860cbc15a8a5d0dea007406480df00ca004a004c01f000600440048553071627ec01b8919007e01940358cb08023000c4818939003e0e2c52e8039116a00a44a680111232172401880b506de2b42008c38b0052253426e853f12060c7402180330082379c008834080830c741c58043067a0046105801114ba0f2431c84f9027a1bd406084a2807f010c004855313f6037c206808900ae029c105841f010e04046234039808602fc03880f501aa1c14002813d083500de0f5803587d20ffa019c00903ba134c037806b081900a60048555016602a40798036800700a40018009003e24e448c80330aa6034c45a89d9007d00ce01480090006246400f80d3116a389c06240298006198400440039272000a00ec4f9083e01ec13580d9055a0072004c0d710ee007c01480090bce010c019806500d60ad46584033807224645c688b50bce010c067894d006a039c55d80f1065e0ad41e1856b06ea0224122829d00ad00a643b801f00722464082894d00122e3401988b480430ccc27b8021022a321402280dc804b017418c4021840a128a004c00901ae24e2004c0d7004a007c0048877007224641f483391206008410580f5134a0e3c0738040804321dc01c891907d20ce4010800b871e0f241ee400990ee00940148105129a007c481831d0716025c26e8047116a2b8c60c805519a6002400580fb090212e42a082a6804b035c01240218716010c05f8071000a28fc010404781c603e406a403781ee036407a838b008620ec20e809d00b602241b383df06260262014c98d162a2f8a001c01f0006240c2c98918804b007c001866f003700e448c40038006240c2cb81eb0aa6010c01280d901ee221c20f833702120404283834918122d242a6801b00be160405283c7015e0b3c05d8142804b165c021834900230044658808902050046021800500d6032402b80e5110e01ac19b8024800b019c04a80888007007c4818877012e000c10580f5134a22d40708c2d0141000e481801f10ee025c05482a1000a000c0738011116a02f457180468023010c05f807101c60354443809d01460cdc09e892f16922894104896e800b02a44a6801f012e21dc0fa8011116a062457180fd0cf600a4050856f01c22aea001c87701520a844a6801f012e240c1f2833900e622d40c480bd15c6045c0018037183200144b78445182613dc31080d11c9d01ce0548043017e01c403988868023004405f84bb012a02fc10683ed1b6211c2039c0d5017e025404484bb008601c40ab817703a2078403980ab04ce0a6a082c0a901b203dc08240b7893602da082c41f00961422081c06500ad00064488000800b00140c34101954e0002064c0c9000103f609b800081f3069400040f7847a000207ac231000103ce804800081df001413b40e9844a0002071c7130001037e3c1800081b3178c00040d78c2a000206ac7090001034e11580008187030c00040cf88620002065c8af0001031e00282e681833aec00040bf8c3e0002021c043000102ce2f08000815318ac00040a782160002051cb130001027635e8000813732ec00040958d1e0002049cfaf0001022e7d4800081132ff4000407f887e000203dc613000101e650f800080ef38cc0004071953e0002035c4670001019e302800080cb117c00040638876000202fc5ff00010176220800080b7180400040598c06000202bc6070001014e2ef800080a31774000404b886a0002024c65f000101160cf847e80770fa41b481b2806b0dec09d817707ce066c041807d07961ab4493833300f500ce23c83cc805b40ec00040258002010c3c1813702262c4c20f80ef0de900861b480a909f2065a00fc8eb003307a4000401588720002005c44d18261fac0e188130425002612682fd1f1d00162f480018016007c483800119122364012893900f2228c10a8fa28003002c00f88f10002219400a80190006371449440018016007c00a801911e2000c4948413082a00940008543000a23644ea80f1064235bc2728e7f1239001600a80190016007c0018929000a2c5448e40058016007c00c8543120e123c24284130012001420a80250c9a11ac580805504162c8c451400b8016005200fc01f00a6012a00fc021003e00b43818f0306fe006400a896f114a)))) (q (q (ReplayFast.packedGroup 5 0x406b8918801700cc00f40098002006c475400180320004004800b001a0fa4087400d80060004004801d007a003c00883ab001900460048537120500361f4801d0a6e000c4a6802f116a25bc34c82510019003e000800900160e2415d400d8006190437d84470a722b240ba835b20060eb436c82f1082d002e0048001040e002c006836506a6007429b8013129a003c45a400d800200ec4758729194e09ca005c0110002081c00e8009001a0fa429b88eb01ce011400540138082000a008c00102760024100400f81ce05040d38034801b000c01e83ab139500260008009001a000c35082750122011a006c0090002000c00e82070542190c37d8091129a003400180550d423da42238b0d004235e47dd8c8d1ee500361f2837b01dd0026000800903d6024400688ea8013000404888b500060074004850d13961bec00080910c761a84103894d088e39bc4c7861d01e203ec1d682450f6e240a006c0b9116a240c07a80ea8013000400483e501dd00261bd8001802214dc000801100120094004801d0096000c00e8009002e0004008800306a60f0400e8a5d065e0c4410184930ad618e401b8383076a004c08a809f0a9a01f403a849909d60332004c00100220df40368001026a0032000c0110a6e00441f288eb0002003c0048003120600bc45a86a30046000a007c01d00a200a2000c8eb002200741f28be30002002426e800f0006218442d8ae90047094474c8b610caa00fa007c0030c7600744468001120600bc45a86a304a23a6457180bd0ffd002600e894c8003007402884bb01ea00e4004800f05a6000403e855e801f12ec03580230119000652e80008013000c26e84bb01ea09d431d801d07ca00242af80ad03c201f4169867b00ca1b2c16d804309d61f1406681b1031a26fa004c00f14ba0004032806b0012311a007c00309ba09d431d83e514ba000433d859d07521b0c34c80430af60f8c00787c50dce02b41da40438006137431d8d61009e16b2000c639097603d416980810106000420d805680730f2425d801d14ba00e4032806b00122e0201cc63901ea0b4c0408083102d00a600184bb01ea0e240ee85570abe01a403e82970bb60b22012c37f008500860018cb30db20682008c0d7009200a4008804900061c04350801d0c7a3da45f18017020e22d401c867b004a0082014c003003a0dfc01e8de9129a22944b74021803a0082012c05301b20162010c0030e2e13dc01e80250632249c0318a5f0042045464280290ada0372028c1ab0005012606b85990022012400e804b91d6253443b8d43116901261c780b7061a027c24d86d480230044001801d0355) (ReplayFast.packedGroup 3 0x1a1c4a6400b80060024007803d000e190c37d80d711d624e44a680310a7e200c00689031bd225bc00d801d0846002a00ec003001e111c232846b0b5201345c782790961006e001800f088e1bec01886430a7e200c0068d9b07ea0fc417d801b09ae00746b485ae803b2ce42d285790a3a203c0c5839e8037003c232846d004e09f4258400781ae00240018007116a032c0d540078012000c31d800101ae23ac45a80cb007a253429f800712060d8c1c0866703bd001e007803101b6021c4d3808500561e843da80ed000e031a009c00900060a2447a4011805a0022007c1210013006406b800910ed003615780028003)) (q (ReplayFast.packedGroup 2 0x1ef4211808909de088429c844708ca30dc12f84d50af6118a000c00111d6021c105800300120c7400383490df6154c4e380930a161594493808904be27bc14782ac800b154c6ab801501161bbc27d801701d20012005c49f0111001e00c800b000e000406b89788017000c00380010606190c06b80110016) (q (ReplayFast.packedGroup 1 0x2400383490aa60004005850a800300040048003000e0d240024001800618ec00080030012032c00980070692154c4e3809306f6142c2828565124e) (ReplayFast.packedGroup 0 0x32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470949 : (runProg 6 (evenMask 217) (s2470949,get4 s2470949 0) p2470949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  intro h3 h22 h28 h56 h58 h60 h62 h64 h74 h93 h94 h106 h110 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470949 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z847 65),Z1651,(R Z2588 u122 122)⟩,⟨⟨Z289,Z3963,Z289,Z289⟩,(R (R Z994 u28 28) u148 148),Z1869,(R (R Z2778 u22 22) u62 62)⟩,⟨⟨Z512,Z4045,Z512,Z512⟩,Z1199,(R u121 Z2109 121),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z710 7),(R Z4160 u62 62),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1428,Z2386,Z3324⟩⟩,⟨⟨⟨Z35,Z3818,Z35,Z35⟩,Z891,(R u101 (R u65 Z1704 65) 101),Z2625⟩,⟨⟨(R u71 Z327 71),Z3984,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1022,(R u101 Z1896 101),(R u56 Z2811 56)⟩,⟨⟨Z546,Z4081,Z546,Z546⟩,(R u57 Z1245 57),Z2202,(R (R Z3129 u29 29) u62 62)⟩,⟨(R u71 Z748 71),(R (R u93 Z1498 93) u94 94),Z2432,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3910,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z913,(R u106 Z1758 106),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z365 71),(R Z4004 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1108,(R Z1957 u110 110),(R u56 Z2875 56)⟩,⟨⟨(R Z593 u74 74),Z4103,(R Z593 u74 74),(R Z593 u74 74)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2241,Z3211⟩,⟨Z775,(R Z1579 u29 29),(R Z2482 u110 110),Z3517⟩⟩,⟨⟨⟨Z180,Z3943,Z180,Z180⟩,Z945,Z1831,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z443,Z4024,Z443,Z443⟩,(R u7 Z1148 7),(R u56 Z2030 56),(R u121 Z2935 121)⟩,⟨⟨(R Z647 u69 69),(R Z4128 u62 62),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1366 u28 28) u155 155),(R u37 Z2284 37),Z3261⟩,⟨Z798,Z1598,(R u121 Z2525 121),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3742,(R u1 Z16 1),(R u1 Z16 1)⟩,Z859,(R Z1655 u94 94),(R Z2593 u122 122)⟩,⟨⟨(R Z295 u69 69),Z3968,(R Z295 u69 69),(R Z295 u69 69)⟩,Z999,(R u37 Z1876 37),Z2796⟩,⟨⟨Z520,Z4066,Z520,Z520⟩,(R Z1203 u22 22),(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),(R u57 Z3014 57)⟩,⟨(R u7 Z720 7),Z1437,Z2394,Z3351⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R u1 Z40 1),(R u1 Z40 1)⟩,Z897,Z1728,Z2643⟩,⟨⟨(R u71 Z332 71),Z3988,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u93 Z1051 93),(R u101 (R Z1904 u69 69) 101),Z2824⟩,⟨⟨Z557,Z4087,Z557,Z557⟩,(R u121 (R u93 Z1268 93) 121),Z2219,(R u121 (R u93 Z3138 93) 121)⟩,⟨Z759,(R (R (R Z1525 u22 22) u29 29) u62 62),Z2444,Z3427⟩⟩,⟨⟨⟨Z155,Z3919,Z155,Z155⟩,Z919,(R Z1787 u3 3),(R u56 Z2659 56)⟩,⟨⟨(R u71 Z369 71),(R Z4009 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1123 u94 94),(R u37 (R u7 Z1973 7) 37),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z597,Z4108,Z597,Z597⟩,(R (R Z1338 u74 74) u122 122),(R u106 Z2251 106),(R (R Z3232 u64 64) u191 191)⟩,⟨Z779,(R u93 Z1583 93),Z2486,Z3551⟩⟩,⟨⟨⟨Z184,Z3948,Z184,Z184⟩,Z952,(R Z1841 u164 164),(R u37 Z2703 37)⟩,⟨⟨Z454,Z4029,Z454,Z454⟩,(R u71 Z1165 71),Z2055,(R u121 Z2939 121)⟩,⟨⟨Z665,Z4140,Z665,Z665⟩,Z1384,(R u101 Z2313 101),Z3294⟩,⟨Z802,Z1609,Z2541,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3749,(R u65 Z22 65),(R u65 Z22 65)⟩,Z873,Z1659,Z2606⟩,⟨⟨(R u7 Z306 7),Z3973,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1008,(R u37 Z1883 37),(R Z2800 u120 120)⟩,⟨⟨Z529,Z4071,Z529,Z529⟩,Z1219,Z2183,(R u121 Z3038 121)⟩,⟨(R Z728 u143 143),(R Z1445 u124 124),Z2409,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,Z903,Z1750,Z2647⟩,⟨⟨(R u7 Z340 7),Z3993,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u93 Z1060 93),(R u37 Z1908 37),Z2847⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4091,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R u121 Z1276 121),Z2223,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z765,Z1559,(R (R Z2460 u64 64) u176 176),Z3472⟩⟩,⟨⟨⟨Z159,Z3928,Z159,Z159⟩,Z926,Z1813,(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨(R u1 Z389 1),(R (R Z4015 u22 22) u62 62),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1127 u94 94),(R u101 (R u71 Z1999 71) 101),(R u57 Z2922 57)⟩,⟨⟨(R u93 Z628 93),Z4116,(R u93 Z628 93),(R u93 Z628 93)⟩,Z1352,(R u106 Z2260 106),(R (R Z3236 u64 64) u191 191)⟩,⟨Z787,Z1588,(R u57 Z2493 57),Z3602⟩⟩,⟨⟨⟨Z188,Z3953,Z188,Z188⟩,Z966,Z1845,(R u101 Z2732 101)⟩,⟨⟨Z493,Z4036,Z493,Z493⟩,(R u71 Z1172 71),(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨⟨Z680,Z4146,Z680,Z680⟩,Z1391,(R u101 Z2322 101),(R (R Z3315 u120 120) u124 124)⟩,⟨Z808,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,Z884,(R u37 (R u1 Z1678 1) 37),(R Z2616 u179 179)⟩,⟨⟨(R u71 Z319 71),Z3979,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1018,(R u101 Z1890 101),Z2806⟩,⟨⟨Z540,(R Z4077 u62 62),Z540,Z540⟩,(R Z1233 u120 120),(R Z2193 u171 171),(R Z3050 u124 124)⟩,⟨(R u71 Z740 71),(R (R u93 Z1494 93) u94 94),Z2420,Z3386⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3900,(R u65 Z71 65),(R u65 Z71 65)⟩,Z907,Z1754,Z2651⟩,⟨⟨(R u7 Z344 7),(R Z3999 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1072 u69 69),(R u101 Z1932 101),(R u56 Z2862 56)⟩,⟨⟨Z581,(R Z4099 u62 62),Z581,Z581⟩,Z1288,(R u60 Z2231 60),(R (R Z3206 u94 94) u122 122)⟩,⟨Z771,Z1571,Z2471,Z3500⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3939,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z938 u3 3),Z1819,Z2676⟩,⟨⟨(R u65 Z424 65),Z4020,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1137 7),(R u56 Z2023 56),(R u57 Z2926 57)⟩,⟨⟨(R u93 Z635 93),Z4120,(R u93 Z635 93),(R u93 Z635 93)⟩,(R (R Z1362 u28 28) u155 155),(R Z2274 u124 124),Z3251⟩,⟨Z794,(R u93 Z1592 93),Z2511,Z3610⟩⟩,⟨⟨⟨Z284,Z3959,Z284,Z284⟩,Z973,Z1865,Z2748⟩,⟨⟨Z500,Z4040,Z500,Z500⟩,Z1182,(R u121 (R u106 Z2096 106) 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4152,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1422,(R (R Z2354 u42 42) u62 62),Z3319⟩,⟨(R u1 Z819 1),Z1639,Z2577,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z849 65),Z1652,(R Z2589 u122 122)⟩,⟨⟨Z290,Z3965,Z290,Z290⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1873 37),Z2784⟩,⟨⟨(R Z514 u3 3),(R Z4048 u62 62),(R Z514 u3 3),(R Z514 u3 3)⟩,(R u56 Z1200 56),(R (R (R u106 Z2164 106) u110 110) u122 122),(R u57 Z3011 57)⟩,⟨⟨(R u7 Z713 7),Z4161,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1431,Z2388,Z3325⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3820,(R u1 Z37 1),(R u1 Z37 1)⟩,Z892,Z1712,Z2633⟩,⟨⟨(R u71 Z328 71),Z3985,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1023,(R u101 Z1898 101),(R u56 Z2813 56)⟩,⟨⟨Z547,Z4082,Z547,Z547⟩,(R u57 Z1250 57),Z2203,(R u121 Z3132 121)⟩,⟨(R u71 Z749 71),(R u93 Z1499 93),Z2435,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3913,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z914,Z1761,(R u60 Z2656 60)⟩,⟨⟨(R u71 Z366 71),(R Z4005 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1109,Z1958,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R Z594 u74 74),Z4104,(R Z594 u74 74),(R Z594 u74 74)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u60 Z2242 60),Z3225⟩,⟨Z776,(R u93 Z1580 93),(R Z2483 u110 110),Z3519⟩⟩,⟨⟨⟨Z181,Z3945,Z181,Z181⟩,Z947,Z1836,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z446,Z4026,Z446,Z446⟩,(R u7 Z1149 7),(R u56 Z2031 56),(R u121 Z2936 121)⟩,⟨⟨Z652,(R Z4129 u62 62),Z652,Z652⟩,Z1374,(R u37 Z2290 37),Z3262⟩,⟨Z799,Z1604,(R u121 Z2529 121),Z3639⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3743,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z864,(R Z1656 u94 94),Z2594⟩,⟨⟨(R Z296 u69 69),Z3969,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1002,(R u37 Z1879 37),Z2797⟩,⟨⟨Z522,Z4067,Z522,Z522⟩,Z1209,(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),(R u57 Z3015 57)⟩,⟨(R u7 Z722 7),(R Z1442 u124 124),Z2398,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,Z899,(R Z1734 u42 42),Z2644⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3989,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u93 Z1054 93),Z1905,Z2832⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4088,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,(R u121 Z1270 121),Z2220,(R u121 Z3142 121)⟩,⟨Z761,(R (R Z1526 u22 22) u62 62),Z2450,Z3430⟩⟩,⟨⟨⟨Z156,Z3920,Z156,Z156⟩,Z921,(R Z1788 u3 3),(R u56 Z2660 56)⟩,⟨⟨(R u71 Z370 71),(R Z4010 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1124 u94 94),(R u37 (R u7 Z1974 7) 37),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R Z598 u74 74),Z4109,(R Z598 u74 74),(R Z598 u74 74)⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),(R u106 Z2253 106),(R (R Z3233 u64 64) u191 191)⟩,⟨Z780,Z1584,(R Z2487 u110 110),Z3598⟩⟩,⟨⟨⟨Z185,Z3949,Z185,Z185⟩,Z958,(R Z1842 u164 164),(R u37 Z2712 37)⟩,⟨⟨Z457,(R Z4032 u62 62),Z457,Z457⟩,(R u71 Z1167 71),(R Z2058 u120 120),(R u121 Z2940 121)⟩,⟨⟨Z671,Z4141,Z671,Z671⟩,Z1388,(R u101 Z2316 101),Z3300⟩,⟨Z803,Z1614,Z2560,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3753,(R u65 Z23 65),(R u65 Z23 65)⟩,Z878,(R u37 (R u1 Z1666 1) 37),Z2610⟩,⟨⟨(R u7 Z315 7),Z3974,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1009,(R u37 Z1885 37),(R Z2801 u120 120)⟩,⟨⟨Z531,Z4072,Z531,Z531⟩,Z1220,Z2185,(R u121 Z3039 121)⟩,⟨(R u71 Z733 71),(R Z1446 u124 124),Z2411,Z3382⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3871,(R u65 Z65 65),(R u65 Z65 65)⟩,Z904,Z1751,(R u56 Z2648 56)⟩,⟨⟨(R u7 Z341 7),Z3994,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1062,(R u37 Z1910 37),Z2850⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4092,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R u121 Z1277 121),Z2228,(R u121 (R u93 Z3150 93) 121)⟩,⟨Z768,Z1560,(R (R Z2461 u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨Z160,Z3930,Z160,Z160⟩,Z928,Z1814,(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨(R u1 Z395 1),(R Z4016 u22 22),(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1128 u94 94),(R u101 (R u71 Z2000 71) 101),(R u57 Z2923 57)⟩,⟨⟨Z629,Z4117,Z629,Z629⟩,Z1353,(R u106 Z2262 106),Z3244⟩,⟨Z788,Z1589,(R u57 Z2497 57),Z3603⟩⟩,⟨⟨⟨Z189,Z3954,Z189,Z189⟩,Z969,Z1852,(R u101 Z2736 101)⟩,⟨⟨Z496,Z4037,Z496,Z496⟩,(R u71 Z1174 71),(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4147,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,Z1392,(R Z2325 u110 110),(R (R Z3316 u120 120) u124 124)⟩,⟨Z809,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z885 u22 22),(R u101 (R u65 Z1692 65) 101),(R Z2618 u179 179)⟩,⟨⟨(R u71 Z320 71),(R Z3980 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1019,(R u101 Z1891 101),(R u56 Z2807 56)⟩,⟨⟨Z541,Z4078,Z541,Z541⟩,Z1235,(R Z2194 u171 171),Z3105⟩,⟨(R u71 Z742 71),(R (R u93 Z1495 93) u94 94),Z2421,Z3388⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z3902 u22 22),(R Z87 u74 74),(R Z87 u74 74)⟩,Z908,(R u106 Z1755 106),(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨(R u71 Z361 71),(R Z4000 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1103,(R u101 Z1937 101),(R u56 Z2863 56)⟩,⟨⟨Z582,(R Z4100 u62 62),Z582,Z582⟩,Z1305,Z2232,(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨Z772,Z1572,Z2478,Z3501⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3940,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z940 u3 3),Z1822,Z2677⟩,⟨⟨(R u65 Z427 65),Z4021,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1139 7),(R u56 Z2025 56),(R u57 Z2927 57)⟩,⟨⟨(R u93 Z637 93),Z4121,(R u93 Z637 93),(R u93 Z637 93)⟩,(R (R Z1363 u28 28) u155 155),Z2276,Z3258⟩,⟨Z795,(R u93 Z1594 93),(R u121 Z2516 121),Z3613⟩⟩,⟨⟨⟨Z285,Z3960,Z285,Z285⟩,Z976,Z1866,Z2753⟩,⟨⟨Z503,Z4042,Z503,Z503⟩,Z1187,(R u121 (R u106 Z2100 106) 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4153,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,Z1423,Z2382,Z3321⟩,⟨(R Z833 u145 145),Z1641,Z2579,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3701,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u65 Z851 65),(R Z1653 u94 94),(R Z2591 u122 122)⟩,⟨⟨Z291,Z3966,Z291,Z291⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1874 37),Z2786⟩,⟨⟨(R Z515 u3 3),Z4049,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u56 Z1201 56),(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),(R u57 Z3012 57)⟩,⟨⟨(R u7 Z714 7),(R Z4167 u62 62),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1432,Z2389,Z3327⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,Z894,Z1724,Z2641⟩,⟨⟨(R u71 Z330 71),Z3986,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u101 Z1899 101),(R u56 Z2815 56)⟩,⟨⟨Z548,Z4083,Z548,Z548⟩,(R u57 Z1251 57),Z2217,(R u121 Z3136 121)⟩,⟨(R u71 Z751 71),Z1512,Z2437,Z3424⟩⟩,⟨⟨⟨Z141,Z3914,Z141,Z141⟩,Z917,Z1765,Z2657⟩,⟨⟨(R u71 Z367 71),(R Z4006 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1112,(R u37 (R u7 Z1962 7) 37),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R Z595 u74 74),Z4106,(R Z595 u74 74),(R Z595 u74 74)⟩,(R (R Z1336 u94 94) u122 122),(R u60 Z2243 60),Z3226⟩,⟨Z777,(R u93 Z1581 93),(R Z2484 u110 110),Z3545⟩⟩,⟨⟨⟨Z182,Z3946,Z182,Z182⟩,Z948,(R Z1839 u164 164),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z451,Z4027,Z451,Z451⟩,(R u71 Z1158 71),Z2033,(R u121 Z2937 121)⟩,⟨⟨Z658,Z4130,Z658,Z658⟩,Z1378,(R u37 Z2291 37),Z3263⟩,⟨Z800,Z1606,(R u121 Z2532 121),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3745,(R u65 Z19 65),(R u65 Z19 65)⟩,Z866,Z1657,Z2600⟩,⟨⟨(R u7 Z304 7),Z3970,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1003,(R u37 Z1880 37),Z2798⟩,⟨⟨Z523,Z4068,Z523,Z523⟩,Z1210,Z2170,(R u121 Z3036 121)⟩,⟨(R u7 Z723 7),(R Z1443 u124 124),Z2401,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,Z901,(R Z1737 u42 42),Z2645⟩,⟨⟨Z334,Z3991,Z334,Z334⟩,Z1056,(R u37 Z1906 37),Z2843⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4089,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R u121 Z1271 121),Z2221,(R u121 Z3143 121)⟩,⟨Z762,Z1553,(R (R Z2456 u64 64) u176 176),Z3469⟩⟩,⟨⟨⟨Z157,Z3924,Z157,Z157⟩,Z922,(R Z1791 u3 3),(R u60 Z2661 60)⟩,⟨⟨Z386,(R Z4011 u22 22),Z386,Z386⟩,Z1125,(R u101 (R u71 Z1988 71) 101),(R u57 Z2919 57)⟩,⟨⟨Z599,(R Z4112 u62 62),Z599,Z599⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2256,(R (R Z3234 u64 64) u191 191)⟩,⟨Z782,Z1585,Z2488,Z3599⟩⟩,⟨⟨⟨Z186,Z3950,Z186,Z186⟩,Z961,(R Z1843 u164 164),(R u37 Z2714 37)⟩,⟨⟨(R Z462 u42 42),Z4033,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u71 Z1169 71),(R Z2061 u120 120),(R u121 Z2941 121)⟩,⟨⟨(R Z675 u142 142),Z4142,(R Z675 u142 142),(R Z675 u142 142)⟩,Z1389,(R u101 Z2317 101),Z3306⟩,⟨Z804,Z1620,(R (R Z2562 u58 58) u178 178),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,Z879,(R u37 (R u1 Z1672 1) 37),Z2613⟩,⟨⟨(R u7 Z316 7),Z3975,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1015,(R u37 (R Z1888 u5 5) 37),(R Z2802 u120 120)⟩,⟨⟨Z535,Z4073,Z535,Z535⟩,Z1222,Z2188,(R u121 Z3040 121)⟩,⟨(R u71 Z736 71),(R u93 Z1485 93),Z2414,Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3896,(R u65 Z67 65),(R u65 Z67 65)⟩,Z905,(R u106 Z1752 106),(R u60 Z2649 60)⟩,⟨⟨(R u7 Z342 7),(R Z3997 u62 62),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u93 Z1064 93),(R u37 Z1911 37),(R Z2855 u120 120)⟩,⟨⟨Z577,Z4093,Z577,Z577⟩,(R u121 (R u93 Z1279 93) 121),(R u60 Z2229 60),Z3186⟩,⟨Z769,Z1562,Z2467,Z3491⟩⟩,⟨⟨⟨Z161,(R Z3936 u62 62),Z161,Z161⟩,Z932,Z1817,(R u56 Z2666 56)⟩,⟨⟨(R u1 Z396 1),Z4017,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1129,Z2011,(R u57 Z2924 57)⟩,⟨⟨(R u93 Z631 93),Z4118,(R u93 Z631 93),(R u93 Z631 93)⟩,Z1355,(R u106 Z2264 106),Z3245⟩,⟨Z790,(R u93 Z1590 93),(R u57 Z2499 57),Z3604⟩⟩,⟨⟨⟨Z191,Z3955,Z191,Z191⟩,Z970,Z1858,(R u101 Z2742 101)⟩,⟨⟨Z497,Z4038,Z497,Z497⟩,(R u71 Z1175 71),(R Z2086 u42 42),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R Z700 u74 74) u110 110),Z4148,(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,Z1393,Z2333,Z3317⟩,⟨Z811,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3811,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z887 u22 22),(R u101 (R u65 Z1698 65) 101),(R Z2619 u179 179)⟩,⟨⟨(R u71 Z321 71),Z3981,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1020,(R u101 Z1892 101),(R u56 Z2808 56)⟩,⟨⟨Z544,Z4079,Z544,Z544⟩,(R u57 Z1239 57),(R Z2195 u171 171),(R u57 Z3116 57)⟩,⟨(R u71 Z745 71),(R (R u93 Z1496 93) u94 94),Z2424,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3904,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z909,(R u106 Z1756 106),(R u56 Z2653 56)⟩,⟨⟨(R u71 Z362 71),(R Z4002 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1105,(R u101 Z1938 101),(R u56 Z2865 56)⟩,⟨⟨Z590,Z4101,Z590,Z590⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u60 Z2233 60),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨Z773,(R Z1574 u29 29),Z2480,Z3505⟩⟩,⟨⟨⟨Z178,(R Z3941 u22 22),Z178,Z178⟩,(R Z943 u3 3),Z1824,Z2683⟩,⟨⟨(R Z436 u74 74),Z4022,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u7 Z1143 7),(R u56 Z2028 56),(R u57 Z2928 57)⟩,⟨⟨(R u93 Z641 93),Z4122,(R u93 Z641 93),(R u93 Z641 93)⟩,(R (R Z1364 u28 28) u155 155),(R u37 Z2278 37),Z3259⟩,⟨Z796,(R u93 Z1595 93),(R u121 Z2519 121),Z3632⟩⟩,⟨⟨⟨Z287,(R Z3961 u22 22),Z287,Z287⟩,Z982,Z1867,(R u56 Z2754 56)⟩,⟨⟨Z505,Z4043,Z505,Z505⟩,(R u56 Z1189 56),(R u121 Z2102 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z4156 u62 62),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,Z1425,Z2383,Z3322⟩,⟨(R u65 Z840 65),Z1642,Z2580,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3703,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z856 65),(R Z1654 u94 94),(R Z2592 u122 122)⟩,⟨⟨Z293,Z3967,Z293,Z293⟩,Z997,(R u37 Z1875 37),Z2788⟩,⟨⟨(R Z519 u3 3),Z4065,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u56 Z1202 56),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u57 Z3013 57)⟩,⟨(R u7 Z716 7),Z1434,Z2392,Z3328⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,Z895,Z1725,Z2642⟩,⟨⟨(R u71 Z331 71),Z3987,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1050,(R u101 Z1901 101),Z2817⟩,⟨⟨Z551,Z4084,Z551,Z551⟩,(R u121 Z1265 121),Z2218,(R u121 Z3137 121)⟩,⟨Z758,(R (R (R Z1524 u22 22) u29 29) u62 62),Z2439,Z3425⟩⟩,⟨⟨⟨Z153,Z3916,Z153,Z153⟩,Z918,Z1773,(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨(R u71 Z368 71),(R Z4007 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1121,(R u37 (R u7 Z1971 7) 37),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨(R Z596 u74 74),Z4107,(R Z596 u74 74),(R Z596 u74 74)⟩,(R (R (R Z1337 u74 74) u94 94) u122 122),(R u106 Z2250 106),Z3231⟩,⟨Z778,(R u93 Z1582 93),(R Z2485 u110 110),Z3547⟩⟩,⟨⟨⟨Z183,Z3947,Z183,Z183⟩,Z950,(R Z1840 u164 164),Z2700⟩,⟨⟨Z452,Z4028,Z452,Z452⟩,(R u71 Z1163 71),Z2048,(R u121 Z2938 121)⟩,⟨⟨Z664,Z4131,Z664,Z664⟩,Z1381,(R Z2299 u173 173),Z3293⟩,⟨Z801,Z1608,Z2537,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,Z868,(R Z1658 u94 94),Z2604⟩,⟨⟨(R u7 Z305 7),Z3972,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1004,(R u37 Z1882 37),Z2799⟩,⟨⟨Z525,Z4069,Z525,Z525⟩,Z1213,Z2181,(R u121 Z3037 121)⟩,⟨(R u7 Z725 7),(R Z1444 u124 124),Z2408,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3867,(R u1 Z45 1),(R u1 Z45 1)⟩,Z902,(R u106 Z1749 106),Z2646⟩,⟨⟨(R u7 Z339 7),Z3992,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u93 Z1058 93),(R u37 Z1907 37),Z2845⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4090,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R u121 (R u93 Z1274 93) 121),Z2222,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z764,Z1558,(R (R Z2458 u64 64) u176 176),Z3471⟩⟩,⟨⟨⟨Z158,Z3926,Z158,Z158⟩,Z924,Z1799,(R u60 Z2662 60)⟩,⟨⟨Z387,(R Z4012 u22 22),Z387,Z387⟩,(R Z1126 u94 94),(R u101 (R u71 Z1997 71) 101),(R u57 Z2920 57)⟩,⟨⟨Z626,Z4113,Z626,Z626⟩,Z1341,Z2258,(R (R Z3235 u64 64) u191 191)⟩,⟨Z785,Z1586,(R u57 Z2490 57),Z3601⟩⟩,⟨⟨⟨Z187,Z3952,Z187,Z187⟩,Z964,(R Z1844 u164 164),(R u101 Z2729 101)⟩,⟨⟨(R Z465 u42 42),Z4035,(R Z465 u42 42),(R Z465 u42 42)⟩,(R u71 Z1171 71),Z2064,(R u121 Z2942 121)⟩,⟨⟨(R Z676 u142 142),(R Z4145 u62 62),(R Z676 u142 142),(R Z676 u142 142)⟩,Z1390,(R u101 Z2320 101),(R (R Z3311 u120 120) u124 124)⟩,⟨Z806,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,Z880,(R u37 (R u1 Z1677 1) 37),(R Z2615 u179 179)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z3978 u62 62),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1017,(R u101 Z1889 101),(R Z2805 u120 120)⟩,⟨⟨Z538,Z4074,Z538,Z538⟩,Z1225,(R Z2191 u171 171),(R u121 Z3041 121)⟩,⟨(R u71 Z739 71),(R u93 Z1490 93),Z2418,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3898,(R u65 Z68 65),(R u65 Z68 65)⟩,Z906,(R u106 Z1753 106),Z2650⟩,⟨⟨(R u7 Z343 7),Z3998,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u93 Z1067 93),(R u37 Z1913 37),(R Z2856 u120 120)⟩,⟨⟨Z579,Z4094,Z579,Z579⟩,(R u121 (R u93 Z1280 93) 121),Z2230,(R (R Z3205 u110 110) u122 122)⟩,⟨Z770,Z1563,Z2468,Z3495⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3938,(R Z162 u3 3),(R Z162 u3 3)⟩,Z935,Z1818,(R u60 Z2667 60)⟩,⟨⟨(R u1 Z401 1),Z4019,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1135 7),Z2022,(R u57 Z2925 57)⟩,⟨⟨Z632,Z4119,Z632,Z632⟩,Z1358,Z2267,Z3247⟩,⟨Z791,(R u93 Z1591 93),(R u57 Z2503 57),Z3609⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R Z3958 u62 62),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z971,Z1864,(R u101 Z2745 101)⟩,⟨⟨Z499,Z4039,Z499,Z499⟩,Z1177,(R u121 (R u106 Z2093 106) 121),Z2999⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z4151 u62 62),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,Z1421,Z2344,Z3318⟩,⟨(R u1 Z814 1),Z1638,Z2573,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3817,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z889 u22 22),(R u101 (R u65 Z1703 65) 101),Z2621⟩,⟨⟨(R u71 Z322 71),Z3982,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1021,(R u101 Z1895 101),(R u56 Z2810 56)⟩,⟨⟨Z545,Z4080,Z545,Z545⟩,(R u57 Z1244 57),(R Z2196 u171 171),(R u57 Z3117 57)⟩,⟨(R u71 Z746 71),(R (R u93 Z1497 93) u94 94),Z2430,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3906,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z910,Z1757,(R u56 Z2654 56)⟩,⟨⟨(R u71 Z363 71),(R Z4003 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1106,(R u101 Z1941 101),(R u56 Z2869 56)⟩,⟨⟨Z591,Z4102,Z591,Z591⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u60 Z2240 60),(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨Z774,(R Z1577 u29 29),Z2481,Z3506⟩⟩,⟨⟨⟨Z179,Z3942,Z179,Z179⟩,Z944,Z1825,Z2689⟩,⟨⟨Z441,Z4023,Z441,Z441⟩,(R u7 Z1146 7),Z2029,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u93 Z644 93),Z4123,(R u93 Z644 93),(R u93 Z644 93)⟩,(R (R Z1365 u28 28) u155 155),(R u37 Z2281 37),Z3260⟩,⟨Z797,Z1597,(R u121 Z2523 121),Z3633⟩⟩,⟨⟨⟨Z288,Z3962,Z288,Z288⟩,(R (R Z992 u28 28) u148 148),Z1868,(R u56 Z2765 56)⟩,⟨⟨Z509,Z4044,Z509,Z509⟩,(R u56 Z1191 56),(R u121 Z2106 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z705,Z4157,Z705,Z705⟩,Z1426,Z2385,Z3323⟩,⟨(R u65 Z843 65),Z1650,Z2586,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470949 ok2470949)
