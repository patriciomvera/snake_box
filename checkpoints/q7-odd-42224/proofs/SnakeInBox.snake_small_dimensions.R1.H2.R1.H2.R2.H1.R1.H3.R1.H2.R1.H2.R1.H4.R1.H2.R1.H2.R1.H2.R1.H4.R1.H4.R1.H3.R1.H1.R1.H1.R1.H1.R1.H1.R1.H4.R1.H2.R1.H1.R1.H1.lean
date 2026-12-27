import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3506547) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10625612834976808796176) (lf 106115691405471) (lf 196819561267238)) (node (node (lf 9887797121270329483268) (lf 94568469331996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8412526037914533249156) (lf 99135754527523827993837576) (lf 2023603)) (node (node (lf 29139004465157) (lf 116560447045686) (lf 29139004465157) (lf 29139004465157)) (lf 792728653582860428) (lf 6107586579) (lf 3227913)) (node (node (lf 1269787) (lf 16913301604) (lf 1269787) (lf 1269787)) (lf 11363464594523139899412) (lf 123709890928845) (lf 3506497))) (node (node (node (lf 2483200005) (lf 10469212167) (lf 2483200005) (lf 2483200005)) (lf 123708011454609) (lf 1441187619047604256) (lf 136355080077512)) (node (node (lf 1433745) (lf 98967321215016) (lf 1433745) (lf 1433745)) (lf 10920688686960707141640) (lf 1794253) (lf 140754200363224)) (node (node (lf 99516339626117) (lf 13087801408) (lf 99516339626117) (lf 99516339626117)) (lf 1450033) (lf 119311307415701) (lf 3473689)) (node (lf 981886983952621714) (lf 135802505322647) (lf 6376087583) (lf 3211601))) (node (node (node (lf 319495) (lf 13422878792) (lf 319495) (lf 319495)) (lf 24741763391523) (lf 1613893) (lf 7315693613)) (node (node (lf 9731940489) (lf 102266124582956) (lf 9731940489) (lf 9731940489)) (lf 1044931881915957384) (lf 14027432133) (lf 140754468946140)) (node (node (lf 84022336846697872777953286) (lf 1835203) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 97318390276241) (lf 5973286937) (lf 3457321)) (node (lf 121506572230797) (lf 1126004372998078618) (lf 9445746397716005191840) (lf 3244381))) (node (node (node (lf 84122371432581) (lf 94568200896536) (lf 84122371432581) (lf 84122371432581)) (lf 125905424130211) (lf 125908377182341) (lf 202317388120144)) (node (node (lf 10403111059) (lf 13087703092) (lf 10403111059) (lf 10403111059)) (lf 129205167055019) (lf 1827023) (lf 3195139)) (node (node (lf 10330573015638421438472) (lf 1835087) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12282405043) (lf 6376087579) (lf 3359031)) (node (lf 12819112095) (lf 35738356244527) (lf 13134568226422340206628) (lf 3359083)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 106113677910169) (lf 105015911309471) (lf 7047258153)) (node (node (lf 95118293049477) (lf 105563585773596) (lf 95118293049477) (lf 95118293049477)) (lf 30239724216359) (lf 8560262142083443769540) (lf 1859795)) (node (node (lf 86321931657363) (lf 16912924726) (lf 86321931657363) (lf 86321931657363)) (lf 1062946280693858444) (lf 981901281160872082) (lf 3162383)) (node (lf 50031738707987) (lf 12148162708) (lf 123709890863261) (lf 3408201))) (node (node (node (lf 10000343173) (lf 11543085063) (lf 10000343173) (lf 10000343173)) (lf 1335331) (lf 140750441922736) (lf 1925227)) (node (node (lf 1433759) (lf 11274838056) (lf 1433759) (lf 1433759)) (lf 10920940892388331929608) (lf 1794243) (lf 1007675)) (node (node (lf 6641530511650192507012) (lf 116561118134336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 26941055115281) (lf 990909030104334484) (lf 3244315)) (node (lf 51129505521691) (lf 1107986125593821334) (lf 123710025212065) (lf 3424597))) (node (node (node (lf 1368199) (lf 14227767303) (lf 1368199) (lf 1368199)) (lf 29140078370853) (lf 46734143692805) (lf 139104127639781)) (node (node (lf 14026940553) (lf 109962706092076) (lf 14026940553) (lf 14026940553)) (lf 32438613270563) (lf 15906480325) (lf 25636585566)) (node (node (lf 711652314142883974) (lf 2031811) (lf 711652314142883974) (lf 711652314142883974)) (lf 864788446912544912) (lf 123709622493337) (lf 3309867)) (node (lf 990879889489084556) (lf 35738222026805) (lf 1859683) (lf 3375461))) (node (node (node (lf 92919001391241) (lf 105563317338136) (lf 92919001391241) (lf 92919001391241)) (lf 99517413531813) (lf 8412670170696942895236) (lf 202317119488048)) (node (node (lf 1220629) (lf 116560312827956) (lf 1220629) (lf 1220629)) (lf 1417261) (lf 5436416017) (lf 3293443)) (node (node (lf 88520954929289) (lf 2031695) (lf 88520954929289) (lf 88520954929289)) (lf 12550856883) (lf 14967070875) (lf 3506487)) (node (lf 14966579355) (lf 4362592311) (lf 128108474425541) (lf 3178861)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (lf 106113677893785) (lf 1581121) (lf 7047258185)) (node (node (lf 918828891648401540) (lf 10469629980) (lf 918828891648401540) (lf 918828891648401540)) (lf 3691372583) (lf 8560262142083443769480) (lf 16712130743)) (node (node (lf 117108525670547) (lf 12482895930) (lf 117108525670547) (lf 117108525670547)) (lf 11879702699) (lf 12544182333624451366932) (lf 3490065)) (node (lf 102815008792731) (lf 1499191) (lf 139103053717661) (lf 3539273))) (node (node (node (lf 11074117765) (lf 12214255623) (lf 11074117765) (lf 11074117765)) (lf 87650737709102135901454371) (lf 140750441808032) (lf 15906726059)) (node (node (lf 1187857) (lf 13892911144) (lf 1187857) (lf 1187857)) (lf 128104447402149) (lf 1679437) (lf 16980599003)) (node (node (lf 1237015) (lf 16913006656) (lf 1237015) (lf 1237015)) (lf 35737416572945) (lf 6375923735) (lf 3522845)) (node (lf 85835946946058649289785356) (lf 34638576050203) (lf 141302345474257) (lf 3359063))) (node (node (node (lf 40133852209157) (lf 15301640199) (lf 40133852209157) (lf 40133852209157)) (lf 55528894308389) (lf 117111747322053) (lf 139104127590573)) (node (node (lf 7674638256168252833928) (lf 15033794604) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10994736881380318601250) (lf 15906480269) (lf 210014908956734)) (node (node (lf 18143619768329) (lf 13893173320) (lf 18143619768329) (lf 18143619768329)) (lf 3959857203) (lf 136904298930377) (lf 3457325)) (node (lf 4228128799) (lf 33539064504349) (lf 811043) (lf 3506533))) (node (node (node (lf 6198790635083801870468) (lf 10201194520) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 125906229469349) (lf 113263053914246) (lf 1007667)) (node (node (lf 29139004465171) (lf 16912908340) (lf 29139004465171) (lf 29139004465171)) (lf 90673421238059478307651596) (lf 941365585509941392) (lf 3449251)) (node (node (lf 119307280490633) (lf 15034122324) (lf 119307280490633) (lf 119307280490633)) (lf 12550824083) (lf 51133398294557) (lf 3440955)) (node (lf 1318945) (lf 34638576148511) (lf 1062977070778040484) (lf 3441009)))) (node (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (lf 123708011454621) (lf 11806208975238779502624) (lf 136904835899593)) (node (node (lf 647215) (lf 125354795368476) (lf 647215) (lf 647215)) (lf 783718705347707014) (lf 876623) (lf 1153058410315186392)) (node (node (lf 117108525703317) (lf 125356808634426) (lf 117108525703317) (lf 117108525703317)) (lf 11745452199) (lf 121510330785989) (lf 3326231)) (node (lf 102815008776339) (lf 1396149973036613654) (lf 9298154428528259072156) (lf 3260747))) (node (node (node (lf 13221798021) (lf 12885426183) (lf 13221798021) (lf 13221798021)) (lf 11476983971) (lf 1614019) (lf 1941613)) (node (node (lf 5435957257) (lf 16644374568) (lf 5435957257) (lf 5435957257)) (lf 128104447385737) (lf 6241755205) (lf 141304224768237)) (node (node (lf 2080579607) (lf 1695939) (lf 2080579607) (lf 2080579607)) (lf 97318524526761) (lf 1540282755513368598) (lf 3227943)) (node (lf 88521223397525) (lf 105015911211163) (lf 141302345441441) (lf 3490135))) (node (node (node (lf 40134926016521) (lf 2064391) (lf 40134926016521) (lf 40134926016521)) (lf 55528357404677) (lf 117111478853765) (lf 1067481769849749676)) (node (node (lf 82814444134824463330082835) (lf 100067638165556) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102815948431523) (lf 647239) (lf 141303956119745)) (node (node (lf 84628054144109948558278664) (lf 16644636744) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3691405347) (lf 1008925627771322520) (lf 3424565)) (node (lf 4228112407) (lf 35738221912093) (lf 1053967672365564066) (lf 3424615))) (node (node (node (lf 24740957921293) (lf 125354526933016) (lf 24740957921293) (lf 24740957921293)) (lf 125905692565637) (lf 44535120453641) (lf 1666398938913718322)) (node (node (lf 46731190542357) (lf 13087719478) (lf 46731190542357) (lf 46731190542357)) (lf 130303739125925) (lf 6107603027) (lf 3522821)) (node (node (lf 972865490711134356) (lf 15302656100) (lf 972865490711134356) (lf 972865490711134356)) (lf 11363464594523139899412) (lf 139103322218715) (lf 3375425)) (node (lf 35736342732825) (lf 4228309039) (lf 6644359207) (lf 3359091))))) (node (node (node (node (node (lf 1106053) (lf 3539315) (lf 1106053) (lf 1106053)) (lf 88521357631641) (lf 106115691372719) (lf 1908841)) (node (node (lf 86321394720901) (lf 98966515908636) (lf 86321394720901) (lf 86321394720901)) (lf 1368103) (lf 99135754527527676485877768) (lf 2056419)) (node (node (lf 46731190509573) (lf 15033876534) (lf 46731190509573) (lf 46731190509573)) (lf 1062946280693907620) (lf 14698586323) (lf 3326217)) (node (node (lf 32437673631771) (lf 2064632) (lf 32437673631771) (lf 32437673631771)) (lf 1387141674136010772) (lf 139103322218709) (lf 3522881))) (node (node (node (lf 4630814725) (lf 10470088732) (lf 4630814725) (lf 4630814725)) (lf 7084274890716363292816) (lf 1441187618913386528) (lf 136355080077480)) (node (node (lf 1695889) (lf 100066832859176) (lf 1695889) (lf 1695889)) (lf 10920940892388331929636) (lf 1925325) (lf 2056315)) (node (node (lf 117108525670533) (lf 109964048269376) (lf 117108525670533) (lf 117108525670533)) (lf 35737416622121) (lf 990910679573217476) (lf 3490073)) (node (lf 1286173) (lf 855784546461073558) (lf 778271) (lf 3342673))) (node (node (node (lf 581639) (lf 1695751) (lf 581639) (lf 581639)) (lf 29139809902627) (lf 46734412161093) (lf 7315497005)) (node (node (lf 10805715085) (lf 105564659515436) (lf 10805715085) (lf 10805715085)) (lf 1044931881915941000) (lf 14832771277) (lf 139105000063196)) (node (node (lf 87421443301523) (lf 15301640259) (lf 87421443301523) (lf 87421443301523)) (lf 106114751766673) (lf 48933972287513) (lf 3506473)) (node (lf 121506840682645) (lf 1126004372998013082) (lf 9445746397716005126304) (lf 3277149))) (node (node (node (lf 92918464454789) (lf 98966247473176) (lf 92918464454789) (lf 92918464454789)) (lf 99517413499043) (lf 8412670172896167502018) (lf 202317388120112)) (node (node (lf 12013723795) (lf 109963242962996) (lf 12013723795) (lf 12013723795)) (lf 129205167022243) (lf 1958095) (lf 3227907)) (node (node (lf 88520954929301) (lf 1835215) (lf 88520954929301) (lf 88520954929301)) (lf 12550840499) (lf 104576584825608357357961242) (lf 3408183)) (node (lf 14966595743) (lf 35738356244511) (lf 13134550210374361710628) (lf 3391851)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 123705863954585) (lf 864796144299262110) (lf 860233)) (node (node (lf 112710479093893) (lf 10469531676) (lf 112710479093893) (lf 112710479093893)) (lf 3154452519) (lf 7969930299079227113608) (lf 1859763)) (node (node (lf 99516071190675) (lf 105565599039546) (lf 99516071190675) (lf 99516071190675)) (lf 3288719399) (lf 1744981) (lf 3211535)) (node (lf 10404368998033204142098) (lf 99517749035156) (lf 139103322218653) (lf 3424585))) (node (node (node (lf 11074084997) (lf 11543830572) (lf 11074084997) (lf 11074084997)) (lf 2617548835) (lf 140750441922720) (lf 7315742763)) (node (node (lf 1695903) (lf 13087604776) (lf 1695903) (lf 1695903)) (lf 10920940892388331913224) (lf 1925315) (lf 8255266875)) (node (node (lf 7822122132367603810436) (lf 15033958464) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288703017) (lf 990910679573102740) (lf 3391773)) (node (lf 33537319477269) (lf 1107989974220062870) (lf 141302345490649) (lf 3473749))) (node (node (node (lf 1630343) (lf 14228185172) (lf 1630343) (lf 1630343)) (lf 24741763391493) (lf 55530236715013) (lf 130307900350637)) (node (node (lf 11879587985) (lf 11543371820) (lf 11879587985) (lf 11879587985)) (lf 58827831877675) (lf 13758931085) (lf 25636585534)) (node (node (lf 819742003734659206) (lf 2064451) (lf 819742003734659206) (lf 819742003734659206)) (lf 864788446912512144) (lf 136903762026697) (lf 3375405)) (node (lf 990878240020267148) (lf 35738222026797) (lf 827491) (lf 3391845))) (node (node (node (lf 110511187435657) (lf 10201096216) (lf 110511187435657) (lf 110511187435657)) (lf 95119098552453) (lf 8412670172895966150788) (lf 1657384043480219696)) (node (node (lf 15944596496403) (lf 15033860148) (lf 15944596496403) (lf 15944596496403)) (lf 26941055131685) (lf 12396576851988690042896) (lf 3326211)) (node (node (lf 119307817394327) (lf 2031823) (lf 119307817394327) (lf 119307817394327)) (lf 12282388643) (lf 14698569883) (lf 3522871)) (node (lf 12819095703) (lf 4362592303) (lf 130307766132933) (lf 3195245)))) (node (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (lf 123705863938201) (lf 35738356260913) (lf 7047258153)) (node (node (lf 253969) (lf 13892812828) (lf 253969) (lf 253969)) (lf 88858040197222780681601030) (lf 647245) (lf 141303956300009)) (node (node (lf 117110136283283) (lf 13893058618) (lf 117110136283283) (lf 117110136283283)) (lf 11879702695) (lf 12544200348022960848916) (lf 3358995)) (node (lf 102814874558611) (lf 1396149973036711974) (lf 139103053652125) (lf 3162443))) (node (node (node (lf 13221601413) (lf 12214919222) (lf 13221601413) (lf 13221601413)) (lf 11208532131) (lf 565315) (lf 16040943787)) (node (node (lf 5435957261) (lf 116559507521576) (lf 5435957261) (lf 5435957261)) (lf 128104984289447) (lf 5436448837) (lf 16980598971)) (node (node (lf 30238247673875) (lf 13422362691) (lf 30238247673875) (lf 30238247673875)) (lf 4362477609) (lf 1540282755513466950) (lf 3178785)) (node (lf 85837127663781805736280084) (lf 94905178124558541550665770) (lf 123709890896033) (lf 3408215))) (node (node (node (lf 40134925950981) (lf 15301927012) (lf 40134925950981) (lf 40134925950981)) (lf 55528088969221) (lf 125907840344261) (lf 130307497500845)) (node (node (lf 1204243) (lf 125355869110316) (lf 1204243) (lf 1204243)) (lf 96218878664867) (lf 8707854109071898083468) (lf 141304224751841)) (node (node (lf 48930482233367) (lf 116561655005256) (lf 48930482233367) (lf 48930482233367)) (lf 3557187619) (lf 123709622395033) (lf 3522861)) (node (lf 6375612447) (lf 33539064438813) (lf 15772459235) (lf 3539301))) (node (node (node (lf 7379382255801213173892) (lf 13892780056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 125905424130181) (lf 1646665) (lf 811091)) (node (node (lf 46732801122323) (lf 102266795671606) (lf 46732801122323) (lf 46732801122323)) (lf 90673421238059478307602444) (lf 1008921229322190992) (lf 3457285)) (node (node (lf 119307817394313) (lf 125358553464916) (lf 119307817394313) (lf 119307817394313)) (lf 1482805) (lf 51132995575837) (lf 3473723)) (node (lf 35736342749213) (lf 4228341815) (lf 1044961022799544484) (lf 3457393)))) (node (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (lf 106113677861009) (lf 1441187619047702576) (lf 136904835899561)) (node (node (lf 9961593105864873607174) (lf 16644276252) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 819750800901554310) (lf 12175328519692063703106) (lf 140754200477928)) (node (node (lf 99516071190661) (lf 16644522042) (lf 99516071190661) (lf 99516071190661)) (lf 12819226795) (lf 117112149942421) (lf 3375385)) (node (lf 120409073901723) (lf 11437260579116744491030) (lf 9298167940976408625308) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 12886007872) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15235113123) (lf 1630403) (lf 7315742821)) (node (node (lf 3288604689) (lf 16912810024) (lf 3288604689) (lf 3288604689)) (lf 792726454291169416) (lf 7315497029) (lf 139105067180253)) (node (node (lf 3691192343) (lf 14227767363) (lf 3691192343) (lf 3691192343)) (lf 106114751783085) (lf 1777753) (lf 3375401)) (node (lf 121506840682651) (lf 138001528610971) (lf 141302345375905) (lf 3539287))) (node (node (node (lf 40134926082057) (lf 2064519) (lf 40134926082057) (lf 40134926082057)) (lf 55528894275589) (lf 125907571875973) (lf 1135037413930401964)) (node (node (lf 10134659219) (lf 102266661453876) (lf 10134659219) (lf 10134659219)) (lf 129204227498147) (lf 778319) (lf 141304157438144)) (node (node (lf 10330573015638421454868) (lf 16913072200) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3691405331) (lf 1117015867454554264) (lf 3473717)) (node (lf 6375596055) (lf 33538661785629) (lf 1876069) (lf 3457383))) (node (node (node (lf 24740957888517) (lf 16644243480) (lf 24740957888517) (lf 24740957888517)) (lf 125906229436549) (lf 48933703852101) (lf 2056439)) (node (node (lf 29138736029701) (lf 109963377180726) (lf 29138736029701) (lf 29138736029701)) (lf 130303739125901) (lf 5704933395) (lf 3547567)) (node (node (lf 972861642219094152) (lf 2031840) (lf 972861642219094152) (lf 972861642219094152)) (lf 1387141674136125476) (lf 123709890977949) (lf 3408193)) (node (lf 35736342732817) (lf 4228309023) (lf 196819561496646) (lf 3391859))))) (node (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (lf 106113677910173) (lf 106115691372703) (lf 860261)) (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (lf 30239321546787) (lf 119310502109321) (lf 2056403)) (node (node (lf 46732801187861) (lf 125356540198966) (lf 46732801187861) (lf 46732801187861)) (lf 1062946280693907596) (lf 14295916691) (lf 3178765)) (node (lf 32437539397651) (lf 99517816152213) (lf 123709890928797) (lf 3547567))) (node (node (node (lf 78582687194285503361908741) (lf 11274616839) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8265006124671624773776) (lf 141300197744801) (lf 128108407095464)) (node (node (lf 1302663) (lf 102265856147496) (lf 1302663) (lf 1302663)) (lf 89464347790445215167578120) (lf 1794255) (lf 1007723)) (node (node (lf 117110136348821) (lf 12885549120) (lf 117110136348821) (lf 117110136348821)) (lf 4362477615) (lf 990910679573217428) (lf 3522841)) (node (lf 18143888236565) (lf 1107989974220161190) (lf 123710025195679) (lf 3375445))) (node (node (node (lf 1122439) (lf 1105999) (lf 1122439) (lf 1122439)) (lf 29140078338083) (lf 55530505183301) (lf 59930162339885)) (node (node (lf 10805715081) (lf 11543273516) (lf 10805715081) (lf 10805715081)) (lf 1400875) (lf 15906513101) (lf 140754468831452)) (node (node (lf 100615582834835) (lf 15302418532) (lf 100615582834835) (lf 100615582834835)) (lf 106114751733905) (lf 123709622493385) (lf 3522857)) (node (lf 720662262378037388) (lf 1126002723126591642) (lf 9445746397715736690848) (lf 3318163))) (node (node (node (lf 92919001325701) (lf 100065759117336) (lf 92919001325701) (lf 92919001325701)) (lf 125905692565667) (lf 7822338331541218279556) (lf 1657384043480219696)) (node (node (lf 12013756563) (lf 12080242740) (lf 12013756563) (lf 12013756563)) (lf 1053937981860438178) (lf 1712209) (lf 3252619)) (node (node (lf 84122774184073) (lf 15301640271) (lf 84122774184073) (lf 84122774184073)) (lf 12148170915) (lf 14832853147) (lf 3424567)) (node (lf 10671579287) (lf 4362592315) (lf 13134568226422339960868) (lf 3441003)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (lf 123708011454623) (lf 864796144030826654) (lf 860201)) (node (node (lf 112711552966797) (lf 13087506460) (lf 112711552966797) (lf 112711552966797)) (lf 3691323431) (lf 8560226109437932765320) (lf 1728691)) (node (node (lf 117108257235091) (lf 13087752250) (lf 117108257235091) (lf 117108257235091)) (lf 4228259887) (lf 12544200349672429731908) (lf 3244303)) (node (lf 10404369013426501148690) (lf 99517749035156) (lf 139103053717709) (lf 3457353))) (node (node (node (lf 13221568645) (lf 12080021511) (lf 13221568645) (lf 13221568645)) (lf 2885984291) (lf 1153027620231053472) (lf 13355992207901063921706)) (node (node (lf 1695919) (lf 109962437656616) (lf 1695919) (lf 1695919)) (lf 97318121824421) (lf 1925339) (lf 8255135803)) (node (node (lf 7822230218758660702340) (lf 125357211287616) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4362477613) (lf 6376071239) (lf 3440925)) (node (lf 51129505521677) (lf 9076653868811560468630) (lf 141302345490593) (lf 3490133))) (node (node (node (lf 1122313) (lf 1835015) (lf 1122313) (lf 1122313)) (lf 55528357437477) (lf 55531042086981) (lf 139104127639725)) (node (node (lf 14027071633) (lf 13892943916) (lf 14027071633) (lf 14027071633)) (lf 58827831861283) (lf 15906611405) (lf 210014908956734)) (node (node (lf 1253401) (lf 2064579) (lf 1253401) (lf 1253401)) (lf 1466419) (lf 119311307448473) (lf 3391789)) (node (lf 990879889489035404) (lf 35738222026781) (lf 7181475939) (lf 3424613))) (node (node (node (lf 110512261177481) (lf 13087473688) (lf 110512261177481) (lf 110512261177481)) (lf 125905692598437) (lf 1630279) (lf 1007715)) (node (node (lf 29138736029715) (lf 125356405981236) (lf 29138736029715) (lf 29138736029715)) (lf 90671650296583557193433100) (lf 123709085556937) (lf 3350935)) (node (node (lf 119307280507017) (lf 2064463) (lf 119307280507017) (lf 119307280507017)) (lf 12282388627) (lf 9224371956933029675162) (lf 3359035)) (node (lf 14966579351) (lf 4362592287) (lf 130307766132901) (lf 3375473)))) (node (node (node (node (lf 873787397950718084) (lf 3441023) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677893777) (lf 35738356260897) (lf 57731139051561)) (node (node (lf 647185) (lf 116558702215196) (lf 647185) (lf 647185)) (lf 100616656707747) (lf 876621) (lf 136905775456473)) (node (node (lf 86321931657349) (lf 116560715481146) (lf 86321931657349) (lf 86321931657349)) (lf 12819243183) (lf 12544200349672429617172) (lf 3522835)) (node (lf 120407060603027) (lf 1396149973036711958) (lf 8265136760400524181660) (lf 3195211))) (node (node (node (lf 11074183301) (lf 12482723847) (lf 11074183301) (lf 11074183301)) (lf 11476967587) (lf 680003) (lf 15772442795)) (node (node (lf 2214731785) (lf 15033761832) (lf 2214731785) (lf 2214731785)) (lf 128104447402121) (lf 7315529805) (lf 16846250171)) (node (node (lf 1677910035) (lf 13423370312) (lf 1677910035) (lf 1677910035)) (lf 3288670225) (lf 1540282755513466902) (lf 3359011)) (node (lf 85837127663780156267462668) (lf 94905178124558541550665754) (lf 141302345474209) (lf 3424599))) (node (node (node (lf 22541666230281) (lf 2031623) (lf 22541666230281) (lf 22541666230281)) (lf 29140078338053) (lf 112713432342661) (lf 139104127393965)) (node (node (lf 1543675923) (lf 16644407340) (lf 1543675923) (lf 1543675923)) (lf 102816082665643) (lf 1695823) (lf 141304224751809)) (node (node (lf 48930482233353) (lf 15034024008) (lf 48930482233353) (lf 48930482233353)) (lf 3557187603) (lf 136904298930329) (lf 3375413)) (node (lf 2080595991) (lf 35738221977645) (lf 15369789603) (lf 3359079))) (node (node (node (lf 7379454313395251101828) (lf 116558433779736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 99517413499013) (lf 48933166964805) (lf 811059)) (node (node (lf 15944596496389) (lf 105565330604086) (lf 15944596496389) (lf 15944596496389)) (lf 97318390292645) (lf 1728595) (lf 3482023)) (node (node (lf 720660063086346376) (lf 16644735060) (lf 720660063086346376) (lf 720660063086346376)) (lf 33538661834789) (lf 1567303803656044572) (lf 3522875)) (node (lf 35736342749209) (lf 4228341807) (lf 1062975421309026468) (lf 3482023)))) (node (node (node (node (lf 4630585349) (lf 10200743943) (lf 4630585349) (lf 4630585349)) (lf 123705863905425) (lf 1441187619047702560) (lf 128108474212521)) (node (node (lf 1187975) (lf 16912711708) (lf 1187975) (lf 1187975)) (lf 1384489) (lf 1695949) (lf 140754200477912)) (node (node (lf 117108257235077) (lf 16912957498) (lf 117108257235077) (lf 117108257235077)) (lf 12819226791) (lf 121510599237829) (lf 3408153)) (node (lf 120409073868947) (lf 105015642841255) (lf 1826911) (lf 3440973))) (node (node (node (lf 73735) (lf 1597575) (lf 73735) (lf 73735)) (lf 8338730055520019054755) (lf 1728707) (lf 7315742765)) (node (node (lf 5436088337) (lf 98967589650476) (lf 5436088337) (lf 5436088337)) (lf 1044931881915957412) (lf 5167947789) (lf 1153060609606910172)) (node (node (lf 3691175955) (lf 14228676692) (lf 3691175955) (lf 3691175955)) (lf 106114751783081) (lf 5973385289) (lf 3408169)) (node (lf 86322065875085) (lf 855786745484361882) (lf 9445746397716005191888) (lf 3359067))) (node (node (node (lf 79791760533807327459983364) (lf 85772107743256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 95119098552483) (lf 125908377247941) (lf 16040935630)) (node (node (lf 10403094675) (lf 105565196386356) (lf 10403094675) (lf 10403094675)) (lf 129205167038635) (lf 1712335) (lf 141303889002688)) (node (node (lf 10330573011789929414664) (lf 14227767375) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3959840803) (lf 1794139) (lf 3506485)) (node (lf 10805829787) (lf 1564735) (lf 59930162274341) (lf 3506535))) (node (node (node (lf 42334217805837) (lf 16912678936) (lf 42334217805837) (lf 42334217805837)) (lf 6641602578041397330052) (lf 44535120437257) (lf 2023651)) (node (node (lf 46730922074117) (lf 12214460470) (lf 46730922074117) (lf 46730922074117)) (lf 130304007577765) (lf 745555) (lf 3383707)) (node (node (lf 972865490711134344) (lf 2064608) (lf 972865490711134344) (lf 972865490711134344)) (lf 1387141674136125460) (lf 139103053766869) (lf 3440961)) (node (lf 35736342700049) (lf 106115691405495) (lf 196819561496614) (lf 3424627))))) (node (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (lf 123705863954589) (lf 105015911309487) (lf 7047258185)) (node (node (lf 112710479126669) (lf 102265050841116) (lf 112710479126669) (lf 112710479126669)) (lf 2751782947) (lf 128107132035209) (lf 2056371)) (node (node (lf 46732801122309) (lf 16644489270) (lf 46732801122309) (lf 46732801122309)) (lf 1062944631225090188) (lf 14698569875) (lf 3195149)) (node (lf 50031738724379) (lf 12148162724) (lf 139103322218701) (lf 3375433))) (node (node (node (lf 9463472261) (lf 11275395112) (lf 9463472261) (lf 9463472261)) (lf 8265006124671624741008) (lf 106115624206496) (lf 136355079848104)) (node (node (lf 1433735) (lf 105564391079976) (lf 1433735) (lf 1433735)) (lf 10920940888539839889416) (lf 1925327) (lf 1007707)) (node (node (lf 117110136283269) (lf 13893107776) (lf 117110136283269) (lf 117110136283269)) (lf 35737416605737) (lf 972894631594852500) (lf 3195163)) (node (lf 33537319477275) (lf 1107989974220161174) (lf 122610177917086) (lf 3391829))) (node (node (node (lf 1237127) (lf 1695879) (lf 1237127) (lf 1237127)) (lf 55528894275619) (lf 55531042054213) (lf 13429720636300764741676)) (node (node (lf 11879456905) (lf 13087637548) (lf 11879456905) (lf 11879456905)) (lf 32438747504683) (lf 14832738501) (lf 8255168575)) (node (node (lf 100615985504407) (lf 2031683) (lf 100615985504407) (lf 100615985504407)) (lf 797232803100295312) (lf 136904298930389) (lf 3195179)) (node (lf 990879889489084564) (lf 9224227823600260169882) (lf 9445746396616225063072) (lf 3514795))) (node (node (node (lf 110512261111941) (lf 102264782405656) (lf 110512261111941) (lf 110512261111941)) (lf 125906229436579) (lf 8412634141899923931268) (lf 202317387923504)) (node (node (lf 7748434236364146507923) (lf 13893009460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1053944579064422562) (lf 5436448841) (lf 3285391)) (node (node (lf 119307280507029) (lf 15302516836) (lf 119307280507029) (lf 119307280507029)) (lf 12148170899) (lf 16846151899) (lf 3473719)) (node (lf 12819095707) (lf 35738356211759) (lf 130307766132963) (lf 3539307)))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (lf 88521223381137) (lf 860289795624386718) (lf 7047028777)) (node (node (lf 918820095555379332) (lf 109961632350236) (lf 918820095555379332) (lf 918820095555379332)) (lf 3691307043) (lf 8560262138234951729288) (lf 1126035161941164210)) (node (node (lf 99516339626131) (lf 109963645616186) (lf 99516339626131) (lf 99516339626131)) (lf 4228243495) (lf 12544200349672429731860) (lf 3326223)) (node (lf 87421711769747) (lf 12148048020) (lf 121510330736797) (lf 3490121))) (node (node (node (lf 10000375941) (lf 12080701492) (lf 10000375941) (lf 10000375941)) (lf 6644097059) (lf 1153027620231053472) (lf 15906726115)) (node (node (lf 927837191354318982) (lf 11274936360) (lf 927837191354318982) (lf 927837191354318982)) (lf 92919941079177) (lf 1053962173398220994) (lf 16980599019)) (node (node (lf 7822230220957683957892) (lf 16644571200) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288702993) (lf 6376071191) (lf 3490077)) (node (lf 51131384602653) (lf 1531963) (lf 123709890961569) (lf 3539285))) (node (node (node (lf 22541666164741) (lf 1835143) (lf 22541666164741) (lf 22541666164741)) (lf 29139809902597) (lf 55531042021381) (lf 139104127590605)) (node (node (lf 14027202705) (lf 116559775957036) (lf 14027202705) (lf 14027202705)) (lf 10994736874783114616866) (lf 14832738445) (lf 25636356158)) (node (node (lf 13745439023113) (lf 13422420040) (lf 13745439023113) (lf 13745439023113)) (lf 3691421747) (lf 136903762026649) (lf 3440941)) (node (lf 2214846491) (lf 33539064504365) (lf 876643) (lf 3457381))) (node (node (node (lf 110512261243017) (lf 109961363914776) (lf 110512261243017) (lf 110512261243017)) (lf 99517145063557) (lf 598087) (lf 1007699)) (node (node (lf 46730922074131) (lf 16644472884) (lf 46730922074131) (lf 46730922074131)) (lf 90673421238059478307651620) (lf 123709085524113) (lf 3416479)) (node (node (lf 88520954912905) (lf 2064591) (lf 88520954912905) (lf 88520954912905)) (lf 12550824099) (lf 1810525) (lf 3391803)) (node (lf 14966841503) (lf 34638576148527) (lf 1062977070778040516) (lf 3408241)))) (node (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (lf 123705863938193) (lf 35738356162593) (lf 7047028777)) (node (node (lf 647199) (lf 15033663516) (lf 647199) (lf 647199)) (lf 100617059377319) (lf 745551) (lf 141303956185305)) (node (node (lf 99516339658901) (lf 15033909306) (lf 99516339658901) (lf 99516339658901)) (lf 16040468655) (lf 121510599237843) (lf 3211543)) (node (lf 120409073885339) (lf 1396146124410372118) (lf 9298167940976811344028) (lf 3244363))) (node (node (node (lf 13221666949) (lf 12483354682) (lf 13221666949) (lf 13221666949)) (lf 15235063971) (lf 811075) (lf 9224444023324234498218)) (node (node (lf 3288473609) (lf 125355600674856) (lf 3288473609) (lf 3288473609)) (lf 128104984289445) (lf 5436448781) (lf 16846119099)) (node (node (lf 30238650343447) (lf 1597519) (lf 30238650343447) (lf 30238650343447)) (lf 4362477585) (lf 1540279456575832086) (lf 3211559)) (node (lf 85837127663781805736230924) (lf 105015911276715) (lf 141302345441489) (lf 3473751))) (node (node (node (lf 40133852274697) (lf 2031751) (lf 40133852274697) (lf 40133852274697)) (lf 55528894341157) (lf 125908377215173) (lf 1135037413930598604)) (node (node (lf 1812127763) (lf 16912842796) (lf 1812127763) (lf 1812127763)) (lf 129204361732267) (lf 663631) (lf 141304224555201)) (node (node (lf 10330320810210796666888) (lf 125357748158536) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3959873587) (lf 136903761928345) (lf 3391797)) (node (lf 6375596059) (lf 35738221977629) (lf 15772442787) (lf 3408231))) (node (node (node (lf 1155085) (lf 15033630744) (lf 1155085) (lf 1155085)) (lf 125906229502117) (lf 40136939708425) (lf 679987)) (node (node (lf 29139004497941) (lf 12214362166) (lf 29139004497941) (lf 29139004497941)) (lf 130304007577771) (lf 696403) (lf 3514795)) (node (node (lf 7969714099905612644488) (lf 16913170516) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661720085) (lf 123709890978005) (lf 3350935)) (node (lf 18143888220177) (lf 4228341791) (lf 1062977070777794724) (lf 3539313)))) (node (node (node (node (lf 2483134469) (lf 10201653272) (lf 2483134469) (lf 2483134469)) (lf 123708011454617) (lf 11806208975238779502624) (lf 136904835670185)) (node (node (lf 1302673) (lf 94569274638376) (lf 1302673) (lf 1302673)) (lf 22542605918217) (lf 1679555) (lf 136905708339416)) (node (node (lf 117110136316053) (lf 12885450816) (lf 117110136316053) (lf 117110136316053)) (lf 16040583343) (lf 121510599237781) (lf 3424537)) (node (lf 981871590655615122) (lf 105015642742935) (lf 778331) (lf 3178833))) (node (node (node (lf 188423) (lf 13422362631) (lf 188423) (lf 188423)) (lf 1351717) (lf 1859779) (lf 7315693645)) (node (node (lf 82209907429036952849055752) (lf 100067101294636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1044928033423917192) (lf 100344827939109294114897932) (lf 140754468946156)) (node (node (lf 3691241495) (lf 1835075) (lf 3691241495) (lf 3691241495)) (lf 106114751766697) (lf 5973385241) (lf 3424553)) (node (lf 121506572230805) (lf 1126004372998078634) (lf 8302034753247350751392) (lf 3490139))) (node (node (node (lf 79791760605864921497911300) (lf 92369177608216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 99517145063587) (lf 117111747289221) (lf 16040706222)) (node (node (lf 14161191059) (lf 12080144436) (lf 14161191059) (lf 14161191059)) (lf 102816082649251) (lf 1695943) (lf 3187075)) (node (node (lf 10330573015638421454856) (lf 14228774996) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3959840787) (lf 6376104027) (lf 3522869)) (node (lf 10805829783) (lf 35738356244535) (lf 13134568226422340206660) (lf 3539303))) (node (node (node (lf 9887797112474236461060) (lf 92369446043676) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8412490009117514285188) (lf 99135754527527676485877828) (lf 2023635)) (node (node (lf 46732801155093) (lf 13893025846) (lf 46732801155093) (lf 46732801155093)) (lf 130303739076749) (lf 679955) (lf 3178761)) (node (node (lf 972865490711117960) (lf 16644866148) (lf 972865490711117960) (lf 972865490711117960)) (lf 1387137825643986964) (lf 139103053766813) (lf 3473729)) (node (lf 10625473221738958618640) (lf 106115691405487) (lf 1612345847780524070) (lf 3473779))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a2259fc27707192cf61558421134f269c39f4b3b879a2cea3cbc79709352cee0fc841c96730ccc02d82ab02c21c863a087f50e4128de3e5873c8ff3172c27b8511146e1e9440887f8966f155c34f4b35888e18442f24b3385060a8a585c0e116152cc62e586410bc12cbe2f186730a212cb6223875896570f741d24b298aa22c9e30c8698964b150c02d81609647155434e4b218daa1b1258fc0ff0a21021e04381c8963b08443628b1b89a2073258cc59d0b852c5e0b482ba962b193c2f84b1388ba17d2588c24b05551e661e5841a8dcf126c3738798961f02341844b0d863208e41734b0b83ca0682391c7c70e45266634185d313321af2584c9a70e3d2c161e78b04960f0b741834b0586a22722580cadd04e62c02581c36107512c0615f85f10be61324016846493a3082c4e84aff851a0e4a57ec60315f7172c2ef4af981420d0c207842e95ef00fc020839695eb182414682a295e319c451149b1869e0f544d843c78d1e0f1c2818af095e70efc1de86b715e307940cf4aef851a183c1534aed8b06151c2954aeb81fe0e0a3d8c8110f612ba61b483fd07812b9e06e8ae58aca067a36fc21b068a10ba05ec0bd05460aac187809b0e121b7c399879f03fe016c2754ae38c362b8613982be95bf032c0574add84e611842f94adb87d2106a56cc5d30bdd2b5e08e852695ab114429147938dbe1e4c24d4ad386a20f241bd4ad18b961782567c80b0dc12b361f4860d131902e624080b908fd2b2e07f854306fa19dc2884ac98b9617f2563c6a907652b1633886cc9587268c1bd4ac191de09444bf47a9900e1ea253ec1df14f92afe1f98394957b1cbc0578abb832210241e0472f85aa1cba55cc4570bdd2ade34186c28f2b1e5424d472f880e0efa37bc6f70e5d2ad62a5869e95670d841c446ef8dde1e9c2884ab191e60f3c45f4aaf8ebe0e0253dc2d907891c661b48191081229ea376c71909361bb43cd472d8e5a06c2534c3ff14d12a660ee83c1078a078454c4aad867202ba555c297080e0e8a554c61f14711cb6378872c954f0f541e488c094270b0411982c28fab284c3ea4aa587fa0e9a551c61f15392a8614b80ae953f27542884a9d8d221a7a54dc3d511ad2a6618d80ae952f098415f44719486108a025c04b08e12a56131838c952709dc548c6510be11cae406872a951f108c546ca4307052a2e26484c70d792a261388386950f15545184a858a761d62541c9b50bc52a06340838694ff19f42f84a7d8b76089253dc3a714f319ec1e04a7788ae17ca53ac29506d60ea2539c7d30ebe0dfa538c6b3078129be10f855502f929b621c843b091d29ae4d185e294d3100405747cf8f9e1fd43d54a61852e29842018a678d020eaa4f5c29506d60e8a4c2c841126a0dcc4f5898494cb0c54531c1e1015d298620183a294bf1bd43ad4a5d89ba137c2484a5b8aae28ba398c6fb0e611d463fa8750930b238c42089351309296619e80ae8f9720343e54a5784be0e1a52ac365070d294e1b28263070d29462818524949f124424784c108d528ae34485d51456149a3acc4f70a211c9e40587268e9b20343a6474f8eb2201c3a74a4d86ce292e0858388937726ec3e54a49867e09a415d4a478d66291632886be948726443bd4a41821a05ea3a3c80b0e8d16962d2856c947f1a1c3614a3d93761caa51dc363070d28e62ab86a0927b24f400a4a3789ee19e251ac551146128ce2ab855312f528c636986a0945f1b543504a2d9096257c0574a2b821a00523e6c8070f9924364868837002928a627b8512944f2374512c8f10daa23ba511c9f908352886348869c943f186c3504a1d901e107a50dc67b0d39286632785f5098e1b1250bc9ad0e75285608f86810711284e40887ec94230fcc366476182b61d84408871a941f026c24d870b10161e52506c3a5075207ac0a44a0b8d020e2a504c7790839281e2c285249403151c5004a058d66280e2c886c09403160c29249b187d226c420d49ff8a9e1a7a4fec9f50fd927ee1b38113071127e640786ca93b31084407c9d9101d1f6640387d88ed71bec3b549f78c3617c24fac811101d27ce093838e93e31f64403881493df0d841d349ed8d661a3a4f5c36706ca00524f4c1f90845279e2ce86c893cb20543b2c8070ec9278e29a89e1902a1ed640387b493bf140c34749dd8c72139433249db8c721afa4ecc8110ef11d7e37d875e93af05743abc757101a1c724eac7ad0eb9274e08685050a49274610e80ae8dff1fe433c405f8136017c38488090dfd273e092838c939b17f433a83968e1f026c376870e9397021405749c984920dea4e3c25706f5271611c829a9387110428849c181d20e224dfc25106f51eb637b87ac937b13dc28749bb901a1dea4dcc54f0d3926de2e5824d051a17842fe89b58f9226ce40887d493630e4c4d7c779135b20443b049ab802a0a6406d83a893530014007827e934f201c3be49a58002026c370880b0e151b9600086e38dca1b8a4d1c75b13431fd43e7499f869e0df23c1c6fb0f0526763bd899b901a1e9a4ccc5790b0e12ba4cbc00109361b8c4028796932b160c35e46f18de21d624c9c761072926464068756931f09a41c34207842e081c05744ab895600524c6c28d0bfa19d41c9498b88ae148a4c4c91b11aa0f2c1ef8987865a106a4c2c3870712042c08d825f0029) (ReplayFast.packedGroup 6 0xdf449bc9910ec524d635b856c9243174c34744a986e20dbc25448f986a60d5437248e1899a132429448118d6e20441e045a5832210241de419b8a061adc0cd85770b49231e19d8343118d06663408a7882870dc428281430332039a463ca69015e06441de4823904622ae1b783c4911b1a14293486d8d1a14a2425c87f04a22262423c34f072920f61a7839290471adc254881106e20f12408c19d095120360088802901710e4294480980221fca05ec1d10179201e00589aa900b0294536404b89be012a00ac84f00291ffe42d87fe8ffb207c3fe47fb90ae1fea3fac8330fe91fce41d87f28fd720bc3f54803909624f23f3c8230fcd1f9642987e48fc7209c3f147e190561f823e3c8410f8d20063588b06895f211c2574777908a1dda32ec0490cb91f1642387c4895f20f42574013802612ba004c009095d004600884ae802b250400a47ff929a00523fec86d00291fee4a480148feb23e400a47f3924200523f5c8e100291f9e44680148fcb251400a47e3915600523f0c8c700291f1e49a80148f8b24e400a4777926e0052254c4a9002910f621e8014893f127c00a44398872005221fc43f00291bae3bb86ea8e071ddc38140018f8a000239cc8050e711e5640587948dc3202c370478590161faa383c80b0e0d026e404809a81b31e1406c40258f0a00923a2c7850e891d4e3c287528e6b201c39a478b900e1e2a38ac80d0e291c36406870c8edf20343b747098f8e1c2205fc7c7017d1ee63e387b88f1f1f1c3c746e98fea1ba23edc7f50fe51efe3fa87da8f1b1fd43c6471390221c4a2b1c8110ac508c640882308df3204437c46798ffe19e23dec8010cf11e7640186788e6b1ff433c47158ff619e2316c7e50c591c4e3f0862c8e231f9c316470d8fc618b22b1c7bd0ac51c263df8562897f1e7425f42318e6a08c206cc71501b11be638980d8817f1c4405f409b8e12026a379c70d0135009637c80248dd31bcc01240018dd20002375c6eb00012dfe2218b88817b135c05e49ab802226aa5adc03f16fd2ce630b8b38960300245804af9813e2be255ec36915792a6621b8b8694db02ac54c4a2b887e28aa527ca6d149d26de30489b680bf00f402f45358a7e14d258ec58116b5266621f89988877164c58e404b8876012a583c50317252afe3268b068e5f0da43974aab86d22aaa53ec0cd14f92a561b28a9493df0d5c55f429380820a4a0a0c03f0281017601e805c89d7135c27543c389ba0f0a4e2c69113dd119621c846480eb011403a4071808a01c2039c04500e513c626e84f089e713742794149808e05220a5c0470295197618c89c48533012414c429b80920a6a284c43d0a11118e21c846288cf10e42334469887211a2271c4e30cb9197e271865e8bb310fc2ec45a789c2169a573c045175905be022816e959f06fc573453589ee04ec29a471780022b3c38b4bff86aa0d4c12786e48dc31b840004bfd80c60aea5fdc76f101a204a5fcc0e9038d2fde29d85be85b70b6c18147758f0a1dd25fac3b517e71d543b6c8110ed929960658a6497e319d42f04bef8bc22fb633a837e8dff204437f4beb85b20efa371c6b5077d062e0c580010dc61ca25f4c4ef0b7d2f9e1dc830097cb001c0974b7596ea0df25f1c4cd099e0c125ddc91317752f86037817e97bf0da45eec6b505ba0efa5edc85f04a221e25ecc5a30b3e283a399c09b0e1220243994bd784da17da5eac0a1013e103a5e9c4e109ba17125e8c28d0c010f0e26184f2877b0f0c34383bc979f09444694bcd869e2bfa5e5c085038911ae21c846a97930dfc3a082a295430e9c1d2814715412f0e2368bc28b2f084410f8596978f00d40974bc5880a100c0574bc3888212225e0c257049222da5dfc34f13912ef61a28a5895c303a41be459b89ee14da2cbc59b0942165a033c06715c12eee41b80ae9773097416c8300976f064c0e34bb5810a083c0e64bb3827605725d8c1310a6d1c06402870082df0314014816f00e12ebe19f8428975b0314014816f00e52eae4d9873a93ab0df43cdc9d50a1d126e3cd849a97530d8c1c64ba78db61a725d2c2510c260aaa5d1c15f17432c242114a378b96182457a8a370bc12e7e0b08b9d8eae0df25cdc35107920df25ccc34f072d2e5e33f8522972b16442924b938afa15b25c8c5850a8a14aa531c3a9074e0c745314b8f8d1a0e325c6c4f70a7a111c28887cf0bbd2e2e2ab861f00de123a5c4c60b089217ec5c3c5cf0ba2265a5c2c3df06ae10644d7c9af16dd2e0e2a886a0970319bc2874b7f826e04cc4d24b7d84a22dee1a7837e8f4f1e9c240880d0f112de614183a895f7111c57d4b7786fe2dd633b850e96e71ec439d4a5f95d61d0652f874096e30a545064b6f82760e525b6c61b0be52dae23785fe96d30d0c19d80ae8e4b19ec2a386d90d391c7e403871e8df71bec392470b8e16026a5b3c75702c12d962378b638b9617ea5b0c11f0711268e4d1838096bf04941c44b5d81ba06825adc6850b8e1304291499383d2068237ec6fd0276264a5acc77d0eca2bfa5abc08d060d2d562a8869c96a7155c34e46f58dea1d025a8c09b0f3e20243844b0f8caa2c3a5a7c67b169b1b5434d4b4b846628324d5c6870cf6003c06d89ab07520c741d34b49898a130c3624b4787ba10aa5a2c687070d2d0e4d382aa8e7f201c39f4b418d0e)) (q (ReplayFast.packedGroup 6 0xd3c354833315b61de43bd876d13220ed41be818117f107560ea891d11e2092c46b8b8910f9024e4f78133012515863208b34812715840498c0284970f7c1ab887d0496306c44e424b98c603940878a530ffd03960e3838901ca0d943ff41d583aa092c6118913189e31366038c4c9847308c4318c5b18c7022409081cc98b7294c61287fc98a7301c6294c3191d6294c00a8c2586ce043c1c44c2387be30661ab8c0b96de1d9440a83df18131aa436547498d821b1435186af0d6218e432a86511812301c3a44c0989c213742e189628e930f7c00880130fca0ccc3098c5d0ece1d943ed88150cd61b34272859d0b860052125c1d50496244c6188c4f180d092e0ea824b10e630c462a8c068497092c3698c1d112d0b3e59d86a913f100060008749059d092e0ea824b0a76302427084dd12be224c2e18c0a849707541258c099862301e36086c50d5e1ac432a800884972f4c4b141d583aa092c6048c0711b530266048c0710c530265c488bd180f04842adc1cd00620e3a125cc110496221c460891510ce301c60c424b982230241ef83571712306c44041d58ab6075424e80a3015612944738091039a072408781a083ab075446d8c4f0d821b1435786b1187e131426881cd0392043c0d081e90b86245a0eacc2310c221ac40e8c5507be1e643bc89f50eda26b41e5835703461b0436286a30c7230944f78c5b01ae07541258560935f26bc3cc4c2387be308c3698c6298470f7c36086c50d461abc3588c23135a1d943bc88150f321b342ce8c65098a170c62f4c658022004c3f04c6398be1de4630c9ad1845317e3cc88d098bb0d5c5b74c5b864e0f2c612841b03021dec0e4874d00ee0bca612c3270796106c1da876f0ef51e66193879898470d5c1f48b6e983f27d43654b8986ae0f2c1ef83271845156e1c88b890ab6307c4398c251199316636086c50d5e1ac432a8c4898af2bfc50b82a298070fcc1ab8c0313dd302e1ef835703f22cec3bc877d135a1c7c6054c31986221ec48d8c1d113530c6618887d18a63156369887698a71b0436286af0d621954628c01300221ff2618cc31123a3134627c6d3122d313636086c50d5e1ac432a8c3f802600444864c31983a22746188c358da6225a618c6c10d8a1abc35886551843004c00887e6981703e40b0815b009e015449f8961180730cc1c94bad8d821b1435786b10caa2036009880c8ab7156c45288a310fe22ec45c8c21180a229a2adcbad1712156c46a88d710c222fc6018c051185300e440853b1822302c2a888d08ab72eb45c4855b120e242443288f3110a300c60288f498070f4c07c853b064e07e4211877d0e3e058402d88fb0aa2240a2adcbad0ab621f4433885d10f6300c602886898070f7c1ab83d3064e2d622adcb891862300c49789831236312c2ad4c33851230fa2adc3570d821b1435786b107e63124262855b16de170c3b4859d0f7214d2601cc33185e300a619cc3d113a30d42a8897c980730f46018c350aa230ca601cc03111130f64858c05123930d662280f90a76300c09d892300b630b25c3c3ef170d30ce601892a986330441938c251236226c5c2c1f917093096608853b184a154460c8896984b0c9c608853b18163094443456186ae1aa456383b50d9a0b240c5c56103152eb65c48c1f186a30cc61e8c31120e24245d688f4986314fc6184c49802600443fd4c3d914e22ec5d688b89867235446b8bad118530c66198c30986b21f44348bad10f530ce619891b07a6226a619cc3307a630d2618cc31187a24bc4c1891b113603e46248c4b8dae25ea624c35712d221544a386c10d460fcc09d8c2d13de013c02a87630ed21dbc39183b5158e056c0e781850592311e16389a4987b30f4622cc2f188724c4620c6d912f930fe1428b5a987b286c3508619130230ee32089b69873093451b4c319862246c44d80f912b2016c61bc13b185930c66188c32986b22245d6889c9867242c5d6891c986330c44ad835707e62bfc23784f702761da43dc85369863286c617c6d50da624aa616c15d0e3626b44f74c298e7e1fc260fcb891822307c45f89071212228c43288f3110a0c9c0fc84230ef227d461583e5185130ae369890298531aa4366859d0b82240a613c24d1661307e6088c1f180e14fc42f4c07980e14fc4304c07864e14fc60388669823304444083cb110d307e60f8881110e217443f8327184b0d5c1ef8c23935e106a60fcc1f114a308660e885e983f302460c88c1183b0d5c1ef8c1b935e2cea60cc1f901f20c9c211877d0e3e305e09d815a982b17cc2f88c1389921192608c3cd07b22302607c2c9158d302e07c81f918160f7c460890f064e016c2118c0d96120582605c41d0ef21df44d6871f02b60584027805b00aa24cc4a7890f170e0d5c5ad8285072530264308867064e301e1ab83df16b32d6420d4b89922a21d4459897712ea240444a88cf171224a4602c6d5180710ac600c431062a103c5eec09f068d2eb636a8a1b94361b025c9c24d05552e261e981f9064e2e125c3c35705120e4a583c1e501c2052a53cc085060129b63428524935725e4123894d927e258442689a492930da416c825d052a08f433e83a9074a051c20380af00d20d0415d4143821a05140a18175155601a4057494585b21b8c009494186e22f74008493d89de034249cc34f108e) (ReplayFast.packedGroup 6 0x180c662890f198f1be439f87f1197d33161a88c7519871d6c3ed8cbe99830f746044cbf8d8a32f631c866299730a0c09883ac98e731cc3604cb7917e32be348869a98e719ec34d4c6b924e31aa610ccb301fe308436288090d82092c32686550d460d44639825106fe10ac3aa83dd183d325e5a786c0984319443624bcf973626443bd83e508392bf60048c20906b09245e740bd996603fc1998cb90c0632dc65781f9192e20d448c825104962a9c4608aeb0c821d6c4c886f50ea226843ed877b05e62bf4335841b097a02f265dc03f007a057265bc6030666186464b890f00b632da65cc3331966325c47989170d221a642a8890f00b6185c65bc24b154e23041248aeb196b1d041554c97866603fc64b4caf996a092c6574cb597360f242384cb3985e1b4c07f8333192e245a658c4210ef227d43674caf954e2304656c249151d32ae1f583ed0de5325e5cd83c9191d31a62e586090bc12d2e3d589a10bc520de3e985e2901f203c04988371696325c46e8c690d8210c421586b1062a0d1c20280cf0b4e170c4754ca98f962b4264bc8371696318e6318c048f171e2c64b86688f1711bc3f687f10f621e2c2998c8509051e4623784f70f221eec3ef8483090214cc29b85fb09ce11242cf8135153130c63a286fb18bd3016348869b06c21b143608c5507121abc35885ed006a196413f84d1001e08cc09583a9161607225a5c8d911ea2c666318c04906f2c6447988db0d221a6c1b0883704962d2a58cc2c918622c62653c64f0c9231b64738c6c994b09342f04c5f86c20aac154823f05060e2c1d480e902620572618c3330d8a1b0431c86a307ca30c462f88bd0f321de43bf89f50fb61b34475859d0b82170c2a884e511c6185c3354c318d821a1c36286910666315434e869b071208fc2f68603006a30c43be873f05460a0c651c3a5075207ac650c0db029130c6360868707120f9435786c50c720ccc618879916761544650805b05561cf43e58b3511a619546394ca19192223c529810f0f8d319e0fc889698bf239c36086b10d5e1b14603865518cd30c659d8c5f1862225a58cc6c50d821a8c35786b1193e0f9432a8b49117e1e643bc89f50d9a2c644814c9f91fe004c00480110fe9203e369880f122d30ae1198298901f024c4078c2e93b32764604480f8592203c6154c9d863a0a6264dc23f18a932660078007025532364fa8c08901f1aa41f286cb101e1b4c62f8b3b11d6225c1b08c3102420e2262ac361070d2d1e13b8386935f11042f142c990ce219462a8c8d168e21e45ed84f706a221c440e886b0c2626bc43083cf065619042e585e10f921f4c3e586ff0ea61d7c3f786ab0d5a0bcc17783810cd612dc16480f3020e265a648c3c9066632425a3c691191621a44d788610d3a1a6c195853b0c061864437855908de13dc3548b47192f13942e1859d192b1b244f0c9e10a652d1e35486690fda27d45a386ca9927111c2f14c9195a6323e4c8877b07ca106a511c6a907ca288a646c6d510d2322e1e48c898d520f94640c333144531564328691103e219c431836118aa1a6c6408c6316970e243628387006a17b413f800f16953206348869d10ee154443784f70d36180c29d8c8108de1aa41f286cb1032205c3dc8c878fb614cc3348c858b3a13942e14c838f961fbc3314c8186560ccc63188608127024c43e8c61123931e609d83570eaa26b41468396987b1e2c3f8455b8b9617fa072c0e901f222742ad80e48a030fcc62e409381260e44280890b12361b541258c3c987f002461f4501812614041f98c4b18f131fe35886c098f321ec4bd86a912d60d5c36086c50d5e1ac462484c50b86167463c4c498012312263ec93706fd31664b58c5898f725ac46a8c59980e3162625cc4b125d31e63668c4d90361c3e3b58b6e8df3016c30b82aa8a03024c6308c4c87630fc41f7870f0de60d5c17982ef00fa01ec1d882c90596126c3728b5b0a021be2118c2c90ba208c263bc4fb02661be2194c32900f20bca374c4490dd12eb64af8c07175931d607f8b0506fe233412886c50d82234c35786b10c9e31960048c6498e71b043588967180e004c00887e498e304ec49c4c6f89f6143a636c013002200243f54c6b8026004400487f298c30fcc6304c6991ba289c4738b210d82301c32686550d62319e00980110fd5318e36286c10d0e202421882fd070d202636086b10d8a19543268927180e004c4044c4f8d52313a630c3570d52314e5b78c4f93ca1b2a626c39110d21b544d78c0497f31b1436086a30d5e1ac41da8181038e072401784d1002204b24d7c87318a5024e049897510f6246c1ef89af01fe0f245fc8b9a935f024c48d83df06ae21ec62689af11a93136049898311de246c1ef835710f6300c60d889a9807294c0ea8389071e073434382ff0d850756090810f0ff5024e0ea834f012625dc43e891d01fe0f7c3a48b9a81270d3c049891510ce313c1258aa71182308c193837993221dec56d424b92263132049c34f07920f7c1258c611806308c424893b12ba233c3cc82490ef20de44d6876d13ea03dc07d809298c30f24430879918b71dec4c889c8984703fc1be4c0387be1d2637e87548497092c3a486d312e20f241a780ff06fa31843aa424b87be0f241a7887504962174082837d17f326443bd8b898666106a125c3df0792))) (q (q (ReplayFast.packedGroup 6 0x26f267ccbc5085533de3d487cd0bca177c11f8673071e03a42884c4f86ae0fcc6278afe87c702140e641cf87c6073c20e4cf58242043c4014cf389d619a20e7c1cf07690fc61ab813707e133c633985fe86470c8c1f5841a965f1f2c4cd844f04a62cba677c33103fa108a676c897021e048400a4ceb86ce1fd2674c965128621445074ce7998e1ac43278b1899cb0cb444f4ce38d622c62588c05702c1013e0278b1098670e4c619839499c307f43794cdf8baa17d265cc04f04a60aaa115c2ab04560aa22e6ccb905510fc61f8839483d317340f4863f0f29337631f863b0bba126c37584fb01de14425a8cb5109d5336e4b78013001200443ff4cd987ca0ccc1e4841a901b257c4064c518d621abc439800918a1335e35786b118d533560988b7899a71abc3588c6c901320244614cd182620e9a667c351184533361958333118533261fd83f90e15314643986af0d62314255bcab70a1e1b9e25c86e69987135c3344cc1887a10fc34747c38546177433144b98a1e12e428846e78dce1f0c2ba473780461b8439b456389f2061c2b88ab70ac5310e21a84330a212fe60fa83e308390f8619183e108352fce32886c2956f13e42af850e886f03fc5cd42018e660802175c435086e1bfa0f4c5cd0bca11343ca4093956e17d2043c087114a22ec45c809305d6228c05e885f03d21b1436086af0d622c6432a889f07960f7a0f4c1f9116a21fc36286c10d5e1ac458c8b4909a2170c0e481e90b4d2c664588c4285d7229404988a3017a229c58c83f3116602f41ab885f114203fc175887f07a231c2175c85f1166228407f88b10d8a1b0435786b117e60f3c44f8c070caa0baa5f9c37d17e62fe265fc6af0d8532a640b87bf0bf5326e2e58827191f1cd440a4c8793f22cea631c89f14a6318c1b387e3024231d613a838e98c70e1c1c4827518e90f7e1ef841d180b1de45e7c9f5104d270607f80e587922f3a049c8a50126228442f80bd18c6301443f81f90126228464386910d3a14ec45983611382039445684f70d520f9464788b7088e144460f87a4980b0d844588c050712294c6038c7481cb1a44072869c991f0f94413881b0f06107c1968b47113d321e1b083cb079a31541c4889f10fe00d40878a530fc531d608787e2812722cc049885e98870024175c01300221f8a049c093114e1a44175482787ca3022175c0ff017a2e6c3ae87ad0eaa1ec41a88825115e1a7429d80e5115a13dc28785110886112423785330a6e157c09a8a9905931aa437f40e58aa222d205ec6d31169024e41388b10daa0eac44f80930d221a7429d8caf0c060d4407f80bd115a22d435480e5064210bc1ee86cb10361dd43af8ac705d60e02072c4f708de308c3aa875b0f62321a05ec6030daa03fc30c8bc107021e2c66140939162209c1e7842b08620b2444f40878126021c4c18909123a02f4072893118963222072c977188621f4072878b864210c2072c6a901ca1a4434e853b0d36180c63a89810c32256c02d897d09ee11bc3c54c758d5214ec30183610d22326c4be855112b6016c22384f70a221e943d789f50e8a0a9414183a518e70f743654c4398e60ccc6214c73988224c45118c4b86c20f2c1e68c550712235c44e880f84ea098c08787fe817b242448e887d12ee23c407f880f017a21f4601875513ea312c1908cc1085d312e601875b0dea1d7c348896d10b225f46258981195e1a7430186190a76256c02d879098971a4412886f916aa256a601c85b12de2c141d588d6901f21f44bb88f101fe247462080bd901e24c2043c093017a246c0438c0310f625d462588ef0d8a0d444b586c118b21abc3588c7518921d6c32787db12fe184c65f4c4b865631ea601c97510f623bc07f880f1895173631d85cd0bc12c2e31d866295a3184c568837e901f0f241998c8f1735021e48d880f0d821abc4b586b1189219ec48383610d8a316431c864f11aa25fc585892f07120e1c01a827f010e003c0954b0b8c260cac664480f901e312a043c36110ae25ac0ea8233074a0ea45e28b0b010d203e483891b101e25fc3098c0311aa31cc320824d19521dea601c3331236300c44d83cd1445332e2ce86cc997b32f4361434b8152027c1a54cc987ca331660489fd93fa198a407c41106c2246c4078cc511a9331e35786490d8533161998b5d8796288a407c96b04ee19441c686c30d061abc35885f5189200dc265830706120c44173834b001e027c0d081c9025502f604980bd122a21d44808b5d11d20d444078caf175a233c1e788e9175a233c1248603198a25cc320837b15a31d6c4d08ad0998b2eb4467832b0492180c30c8cc712a532ce521837a98e70f943cc480d80122032610c3e516752d764078bad1809203e3698970817b024c05e880e9563178c3e987d10ebe1eb41bf8677163d0eae218842b059310145b440bd859202f46598c2107560c84195843111850eae16480ff196602f461083ab106a2ac43ad87db16ba31ca598c8bf166224125aec603197d2ac61c1837f15620d4436286c11216230435786b107b61964215888709a210140e68b5d03910eae6598c2107560c8419588c311820d4463a842f0eaa0f7464643ab98e6186430180ff198a092446088bf11920d44348805b0a8631d43aa875d0eb627d439186f502ba0aa4098828319820eaa662cc730c32) (ReplayFast.packedGroup 6 0x23e4076837c9af708541028bc51af5367e3488d9d8c361a6a6cdc44715613666309825105452a7e54f8382992b03a41c144fd89fa167c64a4ab58c3e2ad26cbc38317fe0df26cac41d1612057a6c9c029006a0afa6c8c02d00720afa6c7c61b04da0af26c6c6050bc1297e52f8d349b1708fc69a4c3d80b213a46c28c3d0cd136261f5828b0d9627c43004d8781aa05026c2c60b08de120a5b1c60516c5360e3028ac898e731cc2144d818c32154434f4d7f8d22350a6bec4410bbd243e487891c9af72da42144d7988ca193c2638d778d861a0c2f847618ec2211a6bac6cb149719b42fd49e3874a0ea41ee813113c61b3a382c11f156501fe04d870500fd24361c3827514a6292c4864d7382fa05fc06d814a9ae31a2c1d34b79869a2de26b4c6a51ad135be27b853288ff11fc2fd8d6d93661e1a6b5c3eb064a10826b4c6a7141d359e08b83889acb14cc6abc6730bf5355608e8527005a05ea6a9c57d0a4931a61288c6886f30ccc1bc89bf869e26fa6a6c6b10afa1b02125c24b118135166a2838e99f312b432c46618f9a1fc43304a599a9633e45e2820514b210a26a5c215068a10c26a4c6af0d7d34be27b850f1a5e14ca487c90f122d34be4cd87b2921f35344878a2f0aa2352a487c6d31a9224646a989151a5e15444874d2f8da634bc6aa88c11a92246451088f31a96187c61d88a49aab244c12585870af2355435f4d4b9a9224646a989150da6243e4878d570c72352a6b1c28d179135863dc875c9a5f244c35886af187e1b4c2c386c51a5e246431c867b1aa6245434e85511aae243a6afc75b0dea0cac1554d4f86561be26a6c6d31a9a353c48a85470d4135763d687689a9f1b4c6a786391aba15444878d571a5e24626abc6071aad35766a68a309ab703fc49c4d4d9a9e18e448586d31226180c6a989151a5e24646ab890f0aa2353434e867b0d82161c2c585791aaa30426abc5cb09ee14f46ab84470ade177c6acc7cf0a191d063a086f89aaf14f423784f70b96111c5c685df0f921f443d8878f0a6e14cc23f84810b3a13940a785bd0aaa219a6a9cd4f0da6151c2c18d530d8135563268c3e9aa7244c34286b10d5e148c2648c3e96671bd45994ab181fe2ac26a8c6ff0ea9353e3698d4a9a9b187c2a888a50d3a0ccc34888f307d22bc45ac4d4b92261afc36286b10d5e161c61f4d498da634ba5acc33307d22d62683c1f1010d2e8619981f91742341a6a3c6190bdd351608d810b1219350e2a3869c992b11bc64a4d418c1a0a341cb8d170bf934fe1b28b709a7b1ee43ee4d3b84e2186c1c586810d3534be4898d3b0d621abc6978c3f0b0e1b1269dc6c10d7e15e46974d398b061b4c3604d378daa1a0434e4d3586661be2699cc4b084534c61328279095534be48986490c9e30fa4d3c9a705512d0e5a184229a5b187c34f4c4b8fb61dfa606cc4b079223c207dc0fb151e108c00d8c0c9a4f0c646934d2581f634940b0871d1322266c1bf8023163d34ae12d837e9a4b006c00e8d2497d70dbc5f54d2986e2064c1e04d0396de340c29a4d21820a3482693c23905c91a4e30180f90d2622ec30f861b12b632144c04d2187ae0fa449c4d0d869e0fa41ca4c85888e172c23787591a121e92601c26914752b361348c54954b1de43be877f13661c7c3ed85fb02c211e4334478b9322266c565469392fa03e4301878b0d261b6449881f906662a944ad861913022b34478825107ae2a3a566c1f90666172c601890901f22b3464281310a7e056a601c28d07d2300a642c361138a0ea41ee8283180710842fe87bf0efd2b36199871b0e3e26b44d9877d159a17f4210890905060f745aac36107492a9619981f901f2150c6838b390e3e08fc3be89e908420f5c1f48d2711e11e2e4be860316aa260430c895b0f161c8c3c787ad0f72016c07c8b2503e2150c27b846f137a120c299856f19091e2e5aa89810c32256c02d854301f2180c3c0875d0f1634844988d0d164a05740f88131027624243488c03123a0da45524d0d92da216438e899b0e361ec437d854301f213dc23789bd0eb212e42cd8571089204d454c8d0c8f171d0c5aa89810c32256c02d854301f2180c478878b126207e41998b39055208fc1468d2798aa24223c5c8f116aa260430c895b00b6150c301896d10b21e2c37d87908f171d0c5aa89810c32256c02d854301f2180c3c5815d0d2204ec484478b80b6150c592815d03e21e2c09d8c5f12112ac61288ab10cea19cc692ca9f06fd2d562ed829d12fa03e430185cb0c4a15445aa8909051a17f43ef87d70fba1bec4cd87b90a7e04ec4de853502b615bc2ce81f10b812d563488b549a470a0c5954ab184a22ac2690c3d713d1305e3d786fb182d347e4cd89bc9a3b187c2ac4d1b8b0a04642924d198c02345e3df87669a2b148c2928d13806e119a071c0e30295223644684c714d9168633886ca8a7314dc29c84ff0dca1682688c2e3047916863cb85a10de504e609c813513490d661ac835b0dc1343e22b85f30d12149a686c46f0fbe17ea685c7db0cc534264d985fa85430d840af8161026203a41d48cfd050608fc1504d0781f207e45924b838c322e0a682c6190aa22a72681c7b90ed1340644281210fe91d6629f875899ff043c1c64cfd86c20e2a661c4d709b2330c61e848293d30ccc4f44cfb86ce0d943fd49bd8a7e)) (q (ReplayFast.packedGroup 6 0x1540af4e958aaa1a82749c75d0f5a26f25bbc99b16ed22ae35a88aa9d23043c13187f49d1f1adc0cb83c08dc718c43714bb78216084c5db4e8d87d22412745cc0d144535fe36c8d7e8e67093c12186e483ff1ccc0ff4e8984661ffa743c6530be936fe199805b0a8610843be871f1b7d3a161f489089cbf309452b8e190ffd38ee13182750ffd2e4e30a8b929b5b09442e5834f051a0e5c3b187670f961bd43df8dad0bc5374e3b587d2926b065c49a4d798d1217ba3c8c60b0f212ade6218ab6987b0cd461e4d3f8cf635e20a1c00b028525260068d3e86b700344a440ef81de0d6a256c00b095934462eb8d1087630f4c1d84aa58c162a92150c69105411e4629e8790956f136c55b4b7f88662dfa6d6c60f1b5930f630b8c3c9af31a0472f44699af211a25ecc0411ba504e601f81388d5b136c5ec45638d5a158a718c5411c7537163028e3096cf0f5c5b344fd8d4e13f269fc00f1a7d32163058c8496030a74043494586de2512531ce2b14c5019e0338b008fab00343ea4c139b3e304a5b2c60516c931de29e8dc484630d74118435b86b631da403c005100d0b6e32582da895b1adc2564bfd86822ff257dc60715f534461b78d10900b027c4024d1b8a92346a67ac12519e931964668c64987f244c61f4c4992d631226f9c6b51be50b6e13282da927b021449e4e8384720a62740c60d06660a8a63ec34f01fe31f41cb479d96de1dac3ce4e1b9336386a6acc4470cf61afc36086390ade356457d4da59b4a144273fc06f149d39f629e846f09ee172c30384470bc61f243e887b10f1e1eb429b84810a2239ee098804d01d205ea73cc67d182939de3ef874505451e6e3cd83809ceb01947208ae29ce71bfc3e44e71949e39be08d826f071539b672e87c89aab01946aa8de1029539ae16e83c494fb01bc0bf849114fa05ea734c64d0d7d37262b781b299e30e5c6e487670a6e1efc6784b099612056a6e7c27f071935f66be8522934b0a346e7405380b2014c4d24e67829605f25cec541173a056a68dc67f1a3539962a384649abb35745b74e638efa1082730c4c109e1382e2e586070bc1204632686c487ff0ffc1e2823505c912b60ce8371001e001425688111c160f1272fc199078a0ffc1724e5d8c1611bc6abc7b11366355c29b4e5b86da1fea72cc6510611395e09187fa9cab03fc22385109ca70ff41b483a497fb09ac5fe40678c3a019a56cc4570c3a2b62673c6c519ce1b02728c6af0c921afa4e1c5c90ce6270c2f94bad975a233a66ec24719b9392e1fe86b31c9528367158a0c9bf737ec03982be9c9f0da414b84070749393635986c2806700cc0e64e4b86d22ba4724c0e1074d391e2c986c49c8b095c3208d8c94b31b5452c4d3b885210ac19e8dda9827186c50f8d9d04e234ec33e8e430be617c42908c129c87001c0148d931c830b0c189829a9baf18446eb8c089c7f0e1c1b1890e8ab7181c2ad47d5801e1f52649c6070b96324a71ec19303952dae30385cb16d538ee2e58607088e371471a85e29c730ea40f583a48f7b26d42fd462d8f721ef22cac2cb0c59128e25185949c6f14243474e358f721f42719c64104ae268c6c64e3181f232125c7c505171e38be12f826f087938b62938525098e119a715c04700920ea267fc36719fd34f615e8dfb06912dc669e85368fab0dac5b840638682018c13582c283cb1f5433140e181c20792714c3a513660a0c6c14e2787d61b2a712c4c509e5387e30f8e1e9c47309470c801514af0d9452b4e1982423862710c5950cb1387e2a88dd48b2b12b42ca4e1d847e09c46c689789c3711043ac4afd8d662bf270cc26f071d385e4428c25070e0e2412f8d009c2b1a045444e13925a0cb44694e1192521b544bb4e0f8a4a148c08984389c1b30bc4be4e0b86360b92704c3fd0851381e31882e49b1b172c6c64e0594260a6a701c69f1c061a6a647cc8f0d95380e2a886da87370d5c1f9839a9c0321dc29f897083cb07940a44dff80ea05f26fec179005205f25f8cbf10701366e2a186151b3537ee15e80c7057d37e608280f710e937de1eb893095fb0d8c1e04a6791262bf21d1ca67074537d63ec88150fba1ee4299866f0d91332e4b586490c9e312256fc1dd15bd15b627a866f199615b26f9c6b30d6e336a6f8c31b063a08f26f7c0ab015a103a52ac26714a937b61e983b49bd7141c06e856c9bd3004400481289bcf22fc12488a2853f0a7c1cb4de58ce6177a66ec5dd19ba13e42884bed8a46149422080e917da178a6f1c14702f937860bf81df02f5377e123825b11f21b84078c0f106f9377612885e49bb708546ed491b921e246a6edc205015d376636c82190861275e29f813b069e03fc4eb8c229baf27c45b24dd58db21a826e9c289050a269214fc29f02b93746220804d091d373e3078dca9b9b11242884dcb827615042378dc90a6e19dc33983971a2e17fa6e4c7bb0f6e1dac3df83970cea17fa6e3c6770a6d371609d8dc388de166a6e0c125140d36fe09d815e9b7b0aa450b83989b7705746dcc0ef01fa1b826dbc125171e281a4fec9fd0d9536d608c852a9b67186c34f4db18cfe149a6d7c7d7133614326d6c28d15de11dc2ff4dab8892110c54c4b5987d22d641998af09b5319fc4dc4da78f7e18026d2c7bf0f552d9e07b81f916ce0e0a6d1c6911371368638586f30dc2) (ReplayFast.packedGroup 6 0xdbc006865b0d06175411d8981078a06444a289cb1261196e4b781bd06de27dc4c082610c3617c42f984c90cb60b8c37188ab1a2237c40c88295081a25bc00689f71302098430d85f1037a17cc264865b05c622ac0c889cb977a272a4fbc9f7162624c24fbca5711e225bc0de88d71c8a1f4c3af825708220f5444689090d2224c419689f7000e2d5c4c082610c3636746d985f10be6380c36d84c91cc92d5e722860519052cae130861b1a792c4e4b7800d18822ab66a58a691a7527de31c8641130209844fb49cb9bb225f24a2ce450f9a1fc449ec605118f19041968662911b0d3c1bd47579c72393c057474383b2056a390cc831b191c5e4b980ff10f11b76521899e8a37285c57a44cb8f5a1d0a254c05b0a860aa4390815c862f1d5c0ad41c19852198a0dec1b9001a001c25482d90382223418385a512ee26044c181bd17720c0445d823304c623c418b8425121218e42658211084e0f745f68c688997242443e80ff16fa1d6c4d08c68884b1a447294317801a001c25483070b4a0b640e081bd0602098c4788bb9117622344c0863912620ccc17ec613190631a20dec007001a12a416c81c1111a0c1c2d2863906de0bf418b88bb037a06441de83c514ca37cc26681c8862f0c844c0831711e20dbc1c343178c260b641b78251062e320c21243178e7a1f2c6344307801a001c25482d9038222341b78307060a08fc119826304ba0c84463851b1302260c47888bb12620c5c26589090d222cac006800709520b640e08307046e24f411f8305064222344c0825d1176172c30986dd0f921fb42f1866908821c5a49ec0131be618da38bc4e509a616244be46dd83820b64183823f060a0c840068007095222344c0826311e2097445d88c71262132c484894b10b208dc4d989f51b061b2c367828b0d461a9455e86370162004c25886ac89970fa42654317862e197a28dc6b30d860b6400681c1060a231c359830706de0efc18a83c503ce08dc0dc80070952003c2c586bf081a1b743488e3689972bd450b8bcc884b0a8c2f082830b9208f21ddc7171b0d0b6e3d084ea8383003400384a9011a36b44a241bd801a2ee41a08aac83770c141808639047e17820dcc9cb13060b6c1dd854b0d3a0b6c1dd800d06de2d5c4e582d90a9606f434283bf1b5a2ad458983c503ce146c182893d084a06ec0dc852b0882001c254888d1d5a18e411f83dd0db6084c26581c0927b0eec2a5800d000e12a41b789cb037a1a1416c83bf078a079c6d6888d05b62ad4589823f0a360c1449e8eb30b4e25f42c285be9d670324759493d8776152c0de836f05b21a141df8dad001a0f140f3851b060a2c4c11f82db156a001c254888d13963acc49e897c9d6718e45348abd1d6624c228dc54b14ca0c5428d448b8096122a589c3bb0a9606f4344836f05b21a141df8dad078a079c00683011be2299428dc0af018e033c025848b0a3614640e643bb85b20dbc0068b130a8e0eec3448685077e0f146d681e71d6e09745dc83411be202ba75bc00d000e12a416c836f1626151c1dd8685077e36b444682db1d6d2236132888d060d3ade2a38eb09d673acc19988ba9d6b0ccc4504eb39176242451b89809d63189434f4b13939625f2329c2650ca62c4a757c33311693aa67558611116d2236325888c9ba70d3c5b74dad85b2003400384a906de0234042801314d2175c45586b503ce2af42068df1063e0bfc31b49cb801a001c25486b30b221b0c2d2c6550c9a004a265c2d906de003400785a5141a101c1198a79015d0b6e1b78b5705b2003400384a90cfe19ec34881bd077e0f142a3854f0a961a540f389cb05b636b426588b49b5b001c5098bb9018201ca5abc263139d0b6e13282db14fe2236329801289973aac348895512f221dc4758903027636b20dec2d9001a001c254836f07763aa400989450bae22ac35a83dd03ce1a3c34884cb139606f45ab8305047e098c3268bb9037a0c1431c888d08821a4475681c19ba622ea0dec1c1037a14924e5c31513953ab63068605116d374e4788981121217945f6c34f1ba62bfa5abc2d906de00346f883011397231c206488d8a4606fc29344cb88ae132a1ddc2d9001a001c254836f111a0eec13285d51be2132c22e80130c9622ac18381e71395132e2ea82650a4617d42c7864b00250eee44682d9001a001c2548e2d0776148c2c781bf1156004a1ddc2d906de003400384670992131c2658b57060a08dc5328315118e07241dd81e70d1e1a44206488d85b2003400384a917d625141de86b3111a163c04681910232049429184c908ba2d5c182823f04ba2da449888bb10fa256c47889811d5634d439e89910f962fb2755c6130c2e255a754c4510b1e148a753c0f703f22a3a752c34f19662b6a750c41b148626fa748c6bf099a1b0251fca3f0719385e1f983929a570d8c1c44d01820223e20bbc07502ed29ee32886b10d8512a60cb86b7095229ea66ec54b13152cc607f8d2b19ba0dfa597c0ff0a1d03f607e8b2e870b068c61283850712340452a89051c2e228c3098ea102423a4445f8641065608fc6418b309d4713d42874385834630947508363070a33ac13a803104de240c10c81cd038a15ec0d080a9013e079c1a384269d430e3c1c383651a013a7e12a88f89d3b0b8c4554e9b98fe327a74cc197039133ae1b28cea9d2f)))) (q (q (q (ReplayFast.packedGroup 6 0x2d944b187d71a861f2c1db402792de1b540a480ab094e12746f982b31cca1b0447f8def11ce0d3c013823b01461d8c4c887cb0a2e01cc33f8bb90c36194444988cd1a7e0f6c5678963150e28044398c2312bd028e013823b12de0524159849d1be639946f780ad094e12143e480730c36194417283bf07ba028c4398169950e258a051c8ff1ba6239a039c0a3029225bc36a849d1be6399428b8bb9094a0014047867f004e0acc14d8639094e259c32c86050b96363419f8baf047e0af421882bb0376187c5738073077205a407344a5829225bc36a849d1be6399428b8bb90cfe009c11d82b3053618e425280ab094e1f140cf83c51a7e0be417b8a45057a10c415d89670c3e1a54573802d12a2149c1db4517804e08ec4b7849d1be6399431c86d50d8205242538d9d0d3a2d344b385d90c3e1a3c4a88517076f2bec4af402792de1b540a482b3053612746f98e65094e1a041b783711b3a1f1432c833f175e09ac15d83b7004e0c02242c23b13660acc47f896f093a37cc7328def11ce0d3c32e83bf07ba12144b18a8716de21ca242c1490c36121232ec96f0daa0524159829b093a37cc73280ad094e0b9417c82f7148a0af4242c9670c3e2d944a8423b92de1b540a482b3053612746f986c11cca129405584a7001e001c11c8b2b033e0f1416c823b0cb2186c2f98a2f057e14742428468853712746f98149094a02b4055829b0cba003c11c836f033e0f12732c6d50d7d1096369869c85671a444b781490daa10941fe8b4d056610a26f7c3630292129c24e8c03070e09c432c4dd987aa261a6dfc3370845119e01c84669a970f6c4cf4d3b9512263c32c4d1184de0562680cb65136a2bea458c13b1ab505260a488b0988311bc2994c2b864a36820a4c14912d5305e04481ca97a72f641cb43ff87fe0f0259cc28d1b05287607083a2899734041c14223943a30220ccc505087905260a4896f0da6258a0acc11b071d052625280ad0156129c24e814911ce056449384cb14ce2ce447f840d04461a0433d8b59189e0f6448d88cd12de06641df86c10d7e2b3c5abc2f90719088e4b18159124e2ce447f83e9093a129425384cb14ce02ac0518b2310e6088c0fc8bd30aa2151c4a88dbf12bd2ce60a488e716721a441b0829d015a02ac62a8389194230ac1d44b398d222c8c4b144cb8996258a3b4c1171565132e0ac89270292239c26e84e10996084c439876912a2154434e85bd0d02070c1c447698a821da40f88387071208fc0748b389087129c24e86c10d0e19ec61286c5070e1a6c2f68d4b0cb1132e0a488e702b2249c26e84e117a6170c2a885470aaa25444af88730ed215bc1c38389047e03a469a84cb13791da61b089a511fd05660a488e7053a129405680a3094e12740ac89630ed2299c10c8dd9184a10ac1a38d4b147637ba3b4c4df10e6056447f89a509be21cc3b4895f01f2258c29f815911fe137427089510aa217142de81f10ade305c4de476992c6137427085470b7a160c4b741598ed205644b144d5846628320acc14911ce288414e855112a2016c6bf895f06c232bc4a885411086135405680a30c4a1e445a386fb068e10c40f88d7f12be0d8434884a5015a129c24e821914ce03e40ac81310752297652a829882932d5c49381490ed321cc26fcd3b12c5052626f814911fe258c2a88d10829305343b483dd053a02b40558a5d06d60db40a482990745297614e814d0d2202b405583a718820e9226fca21029a0a7426f80a309ba23fc1a789a5027625446a085cb12ce18642448a5d08b601c23b4c96316ae249c25284a709ba138424e8d3b10e6399475988ff16de04ec3b1876913221c8c75b89510aa217140f8821914ce03dc5be815712ce013430c8a5c9d6f2d5c4938d3b10e6150402d815f02ba07c407f8bd30a8e257a759cb57124e34ec7328873053a129425384dd09c212743488d7f12be03fc29f84f71d66244c4b785d71442299c2a883d112a2275402d856f1a0e2e7a759ce4b12dd399614e80ad01560d341a8834f123623fc21283fd0d220e9c620c149001e0a625abc4a5094e1274620896f1cca0f241eb8b57123539961998e17119a25bc24e8a230836246c3bd8df30f96399270bc3d515e2316c20d4c419c2e23fc348829d015a0f741f2891b06d225bc6208e830749399635f86390ca231a44b3465b87aa190c32d4e538d5a1b22625cc4b0cd1385e25284a7093a2d6462783d7123625bc5abcdf316ae299a69dc5551a75269e14189a697ff2ffc5754e0384920e0a6f8c58b0d891c0602e87010de536b6135802f0611361e1ab8e169a97098c13a87c49a7b160c2de4d3b843e2f4a688c9a512a1320e3e58afa98830da435983be985309441534bed80de2972561c34f07d20e4a3a7c74f05dd196e193824905dd175e36b82190b16170a11cc65b04721acc589800d177224ac36a8aac847308e432d42e38afe24d211cc4110d662c4c1b78ac30d86164c4b182390bae0b8c31b831f077d2b0e3598b1315862ee63598b579626258a595c26104ba1962589c6d30b161b0218fc31f0cbd2b0e2088b13047219240de8ac2962706f43598e910b261b4c361864f1587295c4bc89f791d625144684239837a1acc1b78013032e15fc1e286c304720b7c595865893970f541a788ab9c8a095c561465b94ae23c44b781bd11ae) (ReplayFast.packedGroup 6 0x80c35483510c3625064bc86798b960e765b282278f7e19e2101c1751e362504101839d044d2aae6ce861b0586032c36d8a9106911c6678d836915561c642048e2b015d3c9e12f826f00293c96085811b00293c8e08a8f229e3b3c6c78e4f2382120052790c25f04de200a78ec203015d1c6678d8719044d202e21e880a9e3701a41078174844f34f411383a2873b0da41ce840b062a0b0254fc66d0bf9059e54f897b0d223154559810b0236059c00a823316052a7e49588eb153e25f2647c5cf191d2a7e4bd8a9f12360f247578a22953f22d42ab89550c1e11bc2a7897109ee14ec78d8f1d112e041454f89791e3f3c7444b81050d6613dc45a869116e623445f98e831d5e15bc1ee8af113a93c7634886b31d060f7445a8b7311a206f478c81311712355c3bc4f1b8d660da445a855712aa183c237854f12e21a44427853b07ae0f5444b88d11de206f447f8f19010a04c40a28167038a166c0cb87b70a121efc34785c90bf53c661b481bb193a0e9a5b9c369064e092478c8f0b07ba0e9c1d281310506166c5b982a29e331de43be87b10e7e166c1518131050606ea5bac99113362dd2741c369077e0e9418cc3191d053c5e16e86369e2b0cc40ff4f13816a07fa1f0c6a906a20f240a483e1039e07fc1f280bb08353c46237888e80d701140354bcb8016064c5e580ae99bf194466f4eb79d6e236a787c3d911053c362bf81c69e170f54193841a9e13046c3f94f0784ea0052782c3611c561acc559810b02363302781c1a507693c061988caa9dff07cc0fd86f29dfb1ccc265c4cb06f53bae54d88f0954f2a9c46d83cb1179022e04581cc9d773aec4784d3f9a7e2282060c4090d6602bc03080c11dd6330277dcef707113be65b089749def042c08d87fa9deb1acc35f4a9f84a2111c54f4ef394862b4a778c16b12813bbe08481150ffd3bb619984229dd7064c0e24cad864e32b2774c1cd0076164c2314941841e2502773c25f04de1fea772c38b04de38b276dca5707123b6c1c34ee38226049c6604ee18b1a3b3a76fc579193d3b7601b85f29d9f00240098ece908712bc4214ad788c22b5a76dc0350ff53b6613c85f49daf086c10480ae9dab1b14769c65518a1115622a8c489da309cc13087fa952309b45484ecf80221ff21f3c3e7064a106a766c0090022004c3f24bc590fe2f1444f4ecb841e05d4764c11502121fea6dac5911b693b1e2c08c489d8b19442fa4ebf90ae0f541e488d51d7e246a54bc295152d01ae03580ae9d870f9448d4ec18232164475fcbb511fd395e0888e569d7b19346244ebb9d7624c275bceb707ae0f244434ebb8792247275cc9290792245275bc90b07a22222759c57f0b26312272dc6551891395632485f49bef16346f74227852e02ba0efc1c70396077c06182269bdf00440048013002937a6004827c88bb118422e8ddb895e0044009843888bf163c22f4daf88b214aa6bdc0130f8d35e61b58e5a9a7f0f2445243b787ae0acc1db4d3d808e01241d1499993320eaa691cafb0f9e2caa689c971165625e2625cafb12f1301e4b8858b11292fb64ad8a4511912f162bf8bbd8c9a2c625dcc13105060f741d14b698492297a595c5431ca92c7658e8b1895bf160c28b4abd84a225e2556cbc1106a227a28cc6890a3217d2550c52b0bd717ac35e4a6988ae35e466e4027804e2ab23abc0270ead29960138bbc8b4b009c2d24307804e0c1a0dec027037906e601381b894c7009c56f4a59804e29624e8c0271bd126660138d7a92df009c6ed43ab804e0eaa004c02700110046013801092d7009c6034143804e050a4b3c02716d10d6e013835a8027009c0094963804e2f124afc02714c925460138aa09283009c5314927804e2662489c02713a123fe0138abc91cf009c53440af804e02ba103c027040d233654d893088bf048c22f852a912737dc44e48738d823a4435f8b130af2299c32688809087009c5ef8941001233023e2c59105360b744404725879e0e02330c0290a55197629180370a49175e2be858d1891145e29185251516344a238c3d5065a11c461144e18ebe308a26fc54312a9137606480cf0581129e35786b11891129662c85870af231243578e68893b0ed448d448588b610e2207cd2317110ede1e483d51236235415ec6b317e50ace4ba889b0b22260a14dc5910afa1634533423b8c8e198a0a4c3e5029106ee1b483a882930f2420e4027804e25aa056c3611511009e4b784dd09c2258c369802712be151c69e402792c60524056887312de1b4c01389270d3628d4348895111fe11bc30583e902d331dc3dd87b70ed61efc5b786750bf50526056887312de1b4c0a4861b0c3e259c4a88dc5190a224c07f858b1086239a056c96f0da6052426e84e10aaa02b454385bd12a2186c2b7858308de259c4af8b63088e14f427b8dae815b052430f855717d9028e3308afa80e7312c2104027804e25bc36a84df12de1b540a484dd09c221cc051896700e6187c4a889630bae224c6e2895f0e4a2652039c96f0daa01ca055c7cb1c89028e0a4896f0daa186c039cb4f0d7d009e013891312de1b540a484a7093a01cc5d788cd0cb2186c6ce8d9f145e1a0447f8a8907e6239c1e780a310e622c44af854712c5028e4b781490c3605a2039c639004e25bc36a8149015a02ac2078691195e367c30f896712a2)) (q (ReplayFast.packedGroup 6 0x1b6a22ac06f037a07143fd826b01122afc7598c17032e045422a803a88c73c742318339161d3c8e26d86ce9e1b09cc7864de180ca04546f0814b02f53c7e6d9861b0ca209b453f4f0d84c21fd2783ca95071e27ec78349c987aa2722785c92b116a0304780c903131b0fa44c64db5912e33b46128f07071d2b263aa860913662b220dcc1b90d1a1a142818505087a0efc22f82dd00111f16359868d0a0614140f387c505ba1b0c32a8a6683cf0efc0f383c4954336d435985910d86132455085031e0219342574f0589921962780caa10dda06e40e28503087a195432680089573186455c4efd81421032779c363070e08fc6c64ef19ad21b2a637c0f318dd079e0f3819e996308d43fa4c75866632c25ecc11b18e926365ec898d0ce22bfa4c6c60d0d962f644f8898c978713945e14ee98d52361c4f286cc97b31d9440a87670f7e0a343068a9f953e1b2a0e2c6b302120dc40c98d29078a0b7416a8bd9038a071c046857f002139ae1b881931cd60042760c6b317e615fc2c9808904f22afc0044e178666385a564c28d15913ade1468d869c5f0f5c0828e278dba1072527ca4f0072123a1ddc253077537de47788d5069e2ff260bc115182d369e2be8df69b4b09342b089bb1ae10cc619881fb084135c619383d9083535b6082899e98b7046c52987e697fb0f5462d8f0a97b307842064a418c1e25624fbc1971e1927b62f686be91e70d8c4f647899b4e1eda3abc64d002200243e34091839a1b0c26880908ddf0e4c1ca813d17b11b6e0448ee88777113c2f142b584f6099c3f1414187d20f9447940c384f6099c3fd40c182820304061836101aa25ec3488d2d1b662a744bc898f12e2255446882030c821f5c3e58c4a81ab0d840cc80d5044906660378065008a047c1c5825f04e206647164225823e05ec1c58e6f008e097c71784390a4d083e4d989f50bfa19b436440d5821605140bd40c392560504060897b0d22102c6d98391127e2134475897901860134034806f12aa03544b889ff056a080c3ec8815104e245c1b4875681ab11bc303814d09ee14f42238e7d0902091c12d87870f121ec44cd859b0a6614440ed80d50775030e0a080c112f623ac3488db312f2102c1078da313fe2ad430189550db6080c4fb87d9102a209c48b835b044a030c00a81451481030e08e8de1018508963598ec0841f1a444b8820f1a5a2552107c6910a7a1a7c10186ef0fbe03a43c1820f020a225a061c5cb023a09ac0bf82250196030c5fe803b050611046c187d70f96177c31c8308841f213c6f0817f03e2083c0a480af1c9e245a5f2c1bf07892e9e4a288d4972b01bc5b5c4570c3a123a242c85712fe18742478a9709092a8608c8b9488cb04743fd440b808e012405280a71a7a06ec205441f94da2a821f0c00908c908de56987550de21db43be83e0818303044bd869102822e9a060c92b116a25ec34881410d3e03043b48705112e25c411b8917079a0f9435483330c0621344b0882713fa206c40c88170f061ee43df87db083e19a40fd81f3096a2dac239861909d625e43cf8d830516026a5b5c84d127e255427b853d08de14cc6c48abb8bf6173c35640c1916a24ac4bd869102820ccc34f88eb16d6186406089791912094448b86b315752dae49588eb12f605044aa88b50d220ccc34f86030c4a11bc0608c89122e0da45b5897117ca234468ac2491c2e0f741d282831d0232ce5d5860097cb1acc3288bf30e5e15f42c6865f1bde18de16e85d30c6d2dae237853d16d503061eb80c1112d2dae45a8c891e3e245a060c3c907aa245c46880c1037a3c8a284c23f1cf908de1b086911e0a1acc0078c55046e1422581c5031a2901861b488ff00c23302571c25119212aee74183dd15e232cc5c446ed82321bb22b5c00f17c903061b486b3037a2aec3978e2b1d0602bc10780c102fd142611a868f078a15ac2844a838f061d7c5414aab87aa09245468f0a95070f5c53a80f19dfa0d540784a7586463bfc20e8f0108451c661e68eb68ddb164453686c2831f3bcc0a4416d9ada12020b3c25d05760ce41a080ae8283059c4bd86910aae153c495895512e205b453a814116060a0c0c78f2519f9063e11f827112f2172c303844715062daa0a0c16712f61a44495816d14ea153c4b884f70aae2554237893f12c214ec1c8814d11d6063c07481711e461bbc30584fd142625e43768141025d1bb66c98035006e0a0c16185f70c020c8431c81e4831f25ec2a7897102ce1a44495816d14ea13dc2ab895508de213c49f89610a760e440a6818f112e0414377860b09fa284c4bc8719002a0506069836d07520e9c14183dd0c021f5c3ee87d91bea266c3dc88150b4612e42cd86cb02821a94376471980ca1c640ba4a1389ee111c6d28b648e331a445718273052e0b0c555895f1ae11bbe27b861b040625e43eb84470ddd05b62ab895508de153c4b8884d127e14ec098814502da166c3db87b50f7e1f6c40a82030e320c8430585fb0cd219b42e784e909ce389c729471994260b041618015050609cc5b589788407186c5b28978831f25ec2a7897109ee155c4aa884f0d22059c78d8203000a0db477883a9074e05d41418297056a0abc0578409031e245c07386a906a21a2460a89790b96089c5b5420382ce25ec3488a750a9e25c427b855712aa005438c8065122e) (ReplayFast.packedGroup 6 0x1a3c2b78ea28abb308c74f8aea826f03fc4c88b7515d615bc12b86c312f219243278dee82670f5c1ea88970cb62342062c03b10ee25ec06281370266245c0a9c437191a1d5209bcc67083a1de43bd89f513221684611413381fe04cc29d854312aa1574468856d0eb61bc437a877d083a04dc0a98d5b120515b63598de101fe267c5758903047e2a8c55f88b50afe29ec55e455d9556376445a877b154626444cf89028267068c359856d11a237842ae877b0ec61f5c38e8813026515760d180ff109a24fc4c8899b16ea308c575867706a60d5411f8b1f09722afc011855d0dca1f042ba456d865a3764171c77b13222bc461140c5807621dc4bd83d707aa0f24468890f018a1dec3b187d70e3a204c7008132826f14ec3598de1037a213c47f8aa3010a3132099c8970d66378442782e312060d3c6868133026e15b40f881fd135615fc0cb855f10461b0a4d5c6b3037a213c49f89611bde39ac6aa84ab116a005c619456d869e1acc07f884d127e25846b584211d5e0cdc6aa857f032e15b47788bf3097234944d587af1aeb1d7c5bd4d558d6606f44278def1cd62afc13584aa85c7225c3598de101fe213c1b488ff010a0b8c0f8855f1bde2afc314823f0d9e0bb43ae87ad1aaa2ada062c03b1c02031255fc6b3037a213c6f78e6b157e02242554d138c9a0b741814c4d916a3abc21081f102aa157c5d28def1cd625e476084aa818b25ec1ea88d107ae0f24487803b10ee0314481834f189a03fc4cd88970d663784427813b0ec207c46ba856f0d8619346f781970abe208e04482fb104503164bd83d511a20f5c44b83c9121e1acc6f0803b10ee03fc427836911fe0214062881b102e1e0c37d87bf05c607c42af8def0c9a2afc726823f0ade2dda2afc57f1d310b8e348842102b60c84757813107520a0c6c1897904da3962062c3d511a20f5c44b884f0792243c35988ff010a196c4cd89911bc203fc171856f0d862fcc32689791bde157c0cb823f04a215b40e488b51a26257c0628e0512a90b8e4cd8b770a1e08fc27a866f157e1b346f7859d05c53ca638687969c931acc4e4c36907821a4472448439a4e0e9232dc6b31bc206f4348836917be0f040cb884285db16841bf407f84920cb41f583ed195623e44e4875b0ea20bb432d807e9e3f2e043654f1b932216841be4ee597120ccc7174e7595e20df2717c77b13222bc41bd4e058c3e0b0a6f0c5931bbf19543614bef8666184c210877b13221f2c5f74b7793222dda6bacb2f1aab19bc3654d118d9e2fd633786a5156d157e44b8437122e03fc427884d127e25845bd837f120619c433b88ff09722c7c058844f11f21f0465585750abe1b3221ac435086624ec58f886a9587046c515c27b071d26c608e8a2a92830a34740451b8a362bfa26ec68b071505ce003817282d72fec563403b92fa3c2c060803b09ba23ac4bd854f009605ac0cc884f023e2e3c1b383651aaa005226ec03b1256030448183e9109a24fc4b08f0b12f6153c025816b12aa182c23781710eaa1de46ec88d11e3e25e45b284dd0fb2225c40a8aa1104e245a26ec3d7083610741f380bb035307cc3794171936627d46ba403b9e1605c40608f0b007625ec02584dd12e224ac48183e9109a25840a6834f0352245c234c6a90792209c511881b066e0c943c1875f0eea10741be81cf1c0906a64aa80c1120624ac1a789711e1600ec4bd83e9109a24fc4b084690352225c0828e2f06fa07ec0f987550eba1bc44fa87ad0efa1b2c1f3866f1ad214f425c41a988d224ac48182390352234419689cb1d4a25e411f861b1b6605cc73c446992560f5c1ea889711a206a611c81c51bc2005201dcf0b007605c6475813f94ae3444526801480770304481892b069e25c44bd855712aa3c2c29d83e90076245c6ef813f01d205c41be87550eba1bc44d687ad0efa2b0c596841b050625e4190861b058100ee481834f12e213dc29d83e90d520f2401d8897020a38bc4ea837d03522fd201dc6a912060d3c4b884f70aae255418588d10076250430d865104da11a201dc557000e00ec135817286170f24117c32d144505ce30d8e74827f0304481892b069e25c44bd84f70aae255429d83e9109a24fc4b08f0b1bbe05cc44b81051a4238bc4ea837d027a04fc0fd85730eaa1d7437889ad0f5a1df4561851108360c2c224894d1ad208bc37f417381823c2c4bd85571bbe1acc4b8892b120605cc0e281bd1e5200ec00a417389ee14ec1f488d11dca1b0434b8dd9065a1de43bd89b1135a26441418847111a04c411f8f1b057e05cc03280909dcb15bc2bf85931bde37643bd899113362234286823f04ae11044bc8e558ba639526efc92b07ae0f546ef8897038a2342702c10503fd377e1eb83d50792225c4688917037a0054760803a9aa7140c6a9422584de1ffa0ccc11f0332089428287f5871609c4772416b8a9e01bc30f8b8b092211440b546f38e161bcc6ef84ca8db7295c6888a4d0fe913ce4778269071e045c44d44dd80de187c5c58491098205ae27980a1019e381426e403b822a1b6c0b5803a9e571de46ec4f298c3619441368ec108d311a42fb403b822a00ea78ec5d30c9217c236dc06504d61b6a759ca57149a200c7908158982f23bc587ca571dee0e3c1c483671dcd118e08b8c251dce0e3a01dc26b00ca022401d800308c6))) (q (q (ReplayFast.packedGroup 6 0x16c1a581a3081e235c0de8f19026212a40ae82830e361c741d289f513360f7468886ca881f0f54599434b882222744498ba0860f0ccc745890f06d205342088691081626044a282fd081e235c31c8893060e2eac1418e39074a101c1038bcb14190c1e34883071e32036c3ff802f006a0c241a58ca084c725b442c860d029a1a442858263157e2604682895b0a86016c618879084c70da434888d7101e3154559803504c604ac06d8f1880c3018445d427986a20f9423440619b3220dc20886910816077c43e8859129625b447885550666183434f8e8b0c32243c4ad84190a7a11bc5b988d70ad62a0c44e8213037a05e40bf814500c21ffc3418df304f200b4743432386660c8c5c4842307da07fa2b5c46f0c1a1eec3ef87f71496362220cc36911e203a420c8eef037a2a6c59988d6883323c44b6894b10b2142c44e8a830f7610642b58f18883304c420c4e418b120732599c327155609241ee8383074a2ccc3ad4d99917620dc20886910816077c43e88f11302155412883331922243c1b48a5d1cfa256c0358407074a0a0c5d5cd831756366252ec369128a235c20880e9081e224c0de8eee881f09441c187550de226cc3be840f1b0520de55981df106e2974682895a94bb22ec756887d14ba260241bc1df08e620dc43e811b021629543ff48378d223ac42aa887c804b01ec12c8051004a20da111c3e5079a088a6c9cd931bf5370e6e183a49bcb37942894d919c823642721c61f1a5a01bc340804b1ce138562aa8e151b650d262778348930b155472186811cde142c02589850c3e39fa721c4251a5a256a5bcc2710c3636cc5bc8e4314153876463864119061fba5bcc2710c36387224ec06902fd06ee3368d0881af1b2c40d8819102e1dd43dc87bf0b3617ec30081310cea2a6414180d7037612722adc9b30b96156c5bc86fe9e531b4c5914f1d84ea098c3fd406b8aa6244c0bc817f028e01aa780c6910aaa36ca77dc9a10ac13b9e51d8a4d05693b064bf8abf8c122afa751ca531df53626199853d08de36d42d18d891d3d36d627b853d188129761998abf11ae31545268e3a91e7190468040df91e628ec69580df006a10f24f1c1df0da61a44212855110de11bc27b8caf0c0614ec42f836110e221ac40e833302e218943f68a5d0752278c09885a31b6a166c14587b70f7e3a7a52ec2830f1204c44e2831d14b93a7e237860b09fa19a433185fb096a13a42e78a0e9c3b39e46d94dc382620a0c6dac60b0f1134f64c18ef70d6608d41df47898a7a11bc3c4859a957f093455f4c9d9dce22e2137c87f04de1f9a15ac2710569106629e8dc2859f34f44a88069043a05fa12fc2cf04d2097c13787e0859f227c13a82630fc5077e0ef88b50822142c06288eb059e25f420c823f12f60ba47118a3b182208bc48742cf8822142c06288eb03be22d44688269007621dc52b8c0318aa36d40a082ce970b07f438541df83be104428580c511d608fc62a8f008a0f0f345c241df8822142c20c897c81cf064c0ef8e3d01ce023434285071cd5323662a8691138a2acc1d2803501b608cc00a4b819812246a5bac89d19fe0e3c52b8917922e22720eac8d503aa226a407c387101e0e220eac1bd03a9245e09087fe883300ec5ba8c8d12f62e0474c8c9d059e0cb40fc841912060f640fc841d0ef61d3470e8b85122d387635983631a560e1c793827101ba25e41e28641058a0bba167c8d118060b3c48b4419959a23441ec832d08321dec3e58c5504e2387432089789d330f741f483e51206398e4878cc186c21acc57e8cc1077d327664e890301f207e47578e011cb304ec5844c9d83460d843488ab318aa00d4095800f01b6271464e83a89703323444b8e23191a25ec01d8b811e0222d23d1c5930f452e0644b869106c22acc62a8c2509aa33b2584cb0908411b9e3738b809c0b294c6da4cc1956603743488c55081600d411a8cc08e1b1c7c73142cd859a1c326adca57071e0e24137826906ce1f82619c3591865355657e83611a56037476d4a3d87b2108c51e81b284971b04359824a9a4b1b0435186ca99a309c44bf4c8d818a23aa5ebc61b0ca22f5a411c26d10453136359890e983f097c13787fc96eb00ec43b4abf8c821c824d5c98d10c925361ee83e907ca219443383690d662bf435f86c11d2215943718ece909f195463548439d260dfa3d1c64f0d851c0e38187a2818b031449548238c3619446bb47c18c363c7231ac6b30d8115d63bc877b13ea2644562837e818b03144be4137983e1d52062c0c512e104ce21b83e50de21df46ec40c5807621dc4bd80c507ba0fa41f28903121e0da435983c1077e06041628133026e196c44b8c671c021a4407f884d127e25842b6871d19a2056a2b6c0ff0e5626445ba81b118462bac2b785710ae6007c338867506a60d5436186e50c723ca209bc3dd07d2240c1f2890f02661acc1b483c103020fac1f680ff11a20cb409b889718ce3a9c2388423048a09541aa877b129a1cac03c81b0826f234419683dd07d2240c1f2890f02661acc1b483bf058a03fc426893f12c2068c09b853b0a86255455188b5049232b41c181fd0eb601fc37a860d009d04de1f2890f0d660f741f4890306d20f040cb88d102660efc34880ff109a24fc4b081370ef6108c0fe8cab0aba1d743d688430d660efc37186351c9a) (ReplayFast.packedGroup 6 0x1a7c451880f10fe05dc450834f020a0df4378877d0476376444f423b8d663bd4525864d0d8215e458c41778da6203c3598a3b149a1b0435f8e9104be15e417488368087077c03086d302ee2e0c0ef806105b621cc533806105b61c0c756833303be1b4c4398b5900862e844a189650476241216dc06103be1b4c381814d1d5a142c16d890f0d520f9464483cd1666162c3628639066627f24f1c69108490b6e36986b3101e1b0435f8e910af20b6c3f48363106e1934008800903ce04ac5ab470380c2077c369817717061c0a3ccc8d913c62d62381c06103be05dc3cc890f0da6299c1e6870316652a9e6698655154d1e663698b6910e61e645d0cef5066618e417e47998da621e434f8b5912091c0e2a88b130cf6109202ec24d064e0f9430986410f321dec3be877f0e9a1cfc3ed832905e60aac335807b096e017438184ea96d31b4c359880f0d821afc748857905b61fa41b188370c9a00440f382f9147520de32c8631001d0b6e31c82e9064e1964318800f11da09343098720801f0d8c1e281e7000a003c06e8dce82ef077c030817705b621cc41b894f126620fc1998b59144623ec487823b8d220da411d484b921e203c447483782ee077c03082db10e61b4c41b884b14cd297e2c580869097203c5238ba116d2220241bc14d0a16297c5d082491096162c31a824b010e07c44e042db82ee077c03086d305b613ec4718eb5106e23dc5538a4b19a6291241bc6d314462e8441b890e89f71b4c2858b7309f62d641998a2311f6243c65787a18d661e825b9c6d30eae25344878c110796162c5898cc70d8a1ac45a8c64f18c92536359880f129913ee36984fb14cf322448747578ca209dc5258a45124e17d435786b107c113ee359880f0d7e1b0474886490af22e84533447b802200246bd42db83be0184369847b05b613ec48783cd0796223c464858b1626292c4b586c510221ac42d280110f8d13ee359880f0d821afc748888f0af20f6446485a50ead0b6e19989571d5605dc0ef80610da62d4447d83e915b61de43bd877d0efe26b4395873f0fb632e427d8333107e24cc4a786b3101e1b0435f888f0ade18e40fc80f90cd606dc05984b718660b6a5a8c1df00c21b4c3128cae966730445258a8f0d822ccc35f4a8f8d5e1ac45334a4b8b0e195436249e78caa327a4f2c3dd02821acc1b18afd077e1b0435f8e910aca18c464f48f7901e3c3c3f4447b82ee016c2a18eab03be01843698625134a0b8c657890485c7111c0b6cb6508de05b20bbc1df00c21b4c171887302ee11ec2aa869f11ee2d6447d48f783be21cc30b8b5903be21cc36988fd106223dc13c890f101e22140828a47117e2aac12483ed07d60ccc0ef8a83020a1fdc40d8a8f0cc619a40f881fb0c8613946b489e70b8911ee0ef886f13561a44438881d0da609e4487836908f6193c3248ecf0af218d223dc6b30c2e0ccc438886b103a142c4938df10d7a1a3c42e856f09ea37e454187af0fee143c289847b0cd105de43986d314961a7c0bb88fb06f2255a439c3c9189a21ca0bbca4b1d561b4c34f8555066627941f4834f15b63a845fe87790ef6234c4d689911a1a22344cf813101d20414425858b04262ed44b5817693cb23f441888f7120a0944223879519221f4c4f2890e90e71b4c1eb83d510e52cce326857914cd292e75586d3103a21ac438886f10f22f6c648890f14961f4c5418a9b901e2172525c44713cb377448bc6391de91e5619987830e8a2a0c191805917490b8e0ef80610f2a0b8c4d5891713c71b4c591867b162629144a6c6bf0d823a44324857914ce0f646324917931a155436988d919122c8c48786a10cf61e864f68a3a85c7077c03087a105c51fa645e83af0d663bd41258e910c9a1fa241bc883101f162c31a47e98af231b23d0c625150d0b8e0ef86d310c621bc43c894d0f42219c17183cd07962174430858b1daa2c4a3d0c6d30d661afc3608e91162615e442e8ecf1b4a1934430479583be0184369869f10c625344f1479391461e161f488b08d3f1a44591464793ca27ba2e6c745064e013c3c186fb0e8a33bc115870b027236ea0e9c1d303fd0bb612880ff0e761cf44fa899105d916260fa8ce08af713bc2768df311fd15ae5c48a4315d513ee62e890e88d32274087891686eb1c7c39f8c5e85c71aa464041db8326103c0e3407387aa03fc306833305c61a8c33686a50d4e23fc3c9879501621e7c3f4837505161c2c0fa8c7500e6076c275854316110dd63068bab0bfa191c0f242e387aa183419986cb13fa206c40b87830e8a1f6c210866903ea07f42348251049e090c1ba82e30f421c2c275828b0833016c15442e38f0a1b8432384fb191d08ee199823b05c6106a11dc0ff0c1a0ccc1ee83eb07da055c65584190eb61f6c3318669096a35a411d441997fe308a0abc1fd19de01543be871f0e7e17340ab423b8666183407f83eb07da1064121824f04a20924655870b0f0a1ccc47c8da109f61d543ad86ff0fb6173c11d44198706264420c44a9804623e2234c60d06663a04155828b00aa016c5a844198e7a1fbc37c82ab0cd201545a84043808600f40208cb30551103e2bd85891cd61ad4008406180c20d2e45d8307931a2422030c0611175098e0fe805717450186030869103be0ccc3068e8b121e0da413188f101fe0c1c6c0895b0a86)) (q (ReplayFast.packedGroup 6 0x6ec14181768377186c1388dfb1b26137403341778c16372c484416d8086008c05688f081af010c01181df014721f470a88f080c3010c01181df1e0221f2011c06103be05dc3698043014623b44398023120a3a3406b8957155222c443c40d780c2028c4768023120a3a340ef817710e622c4305806100463a3448281df02ee028c476887312ca21443698279121e203c44c846f020a05c43aa899e8047077c0bb8061014623b4439850b12ca214436980430d22267434f84250d36255c43c87170a76180c27e84f708de05a40b887550f4a308c5758acb097219c401180d682d31a441ee83e5121e0da46e183a6814701840ef81770da6010c4c2895708de182c051887902da2414746816882db10443488caf159a05b44698e1316ba243a051c98512ae182c369846f08221a7c59189051d1a1a040b8898f1ace1de44698e1311320f6456d406182ee018405181df008606ec23c85cb10e61b4c52f861f0aa21a6433d86dd121e1aa41a882db199d1b760ef8785128a22fc77a864d0caa3b7c360447990e61b4c4358aa911f6253c41f893307d209e4381884a8377172c0ef88730da6010c348899d0d3e21bc27b81bb121e1aa44e041bb926620fc4a781df06d2203c36e8703111d028e0ef817700c221cc22389870f161ecc0dd8c77088e21cc3c588130e3a1f5c3698827121e203c07f85430c0e22145b181f902c23bd423c8639014506ee0308177130e03fc2a186070d2211bc0dd8b2c930f181c0ef86d3130e21ac2aa842509ee14f46ac486b90e61b4c40e886b10e2219413c83e9121e1c0c54d49878da61a4434f869d103a21c429d82791426243c0828a9a8db7203c3f48883065a156e0fc80f9161105b61b08a3b07120ac4651406182ee018402181df0ab605b427b85cb0da61b6c46c860507d228d433886a916de243c4d688f70fd21de44c34a3587d21b4c365879d102e0d5c3ed890f118e1fa236dc5cb130a23ec1f48605146a19c43548b6f121e1d9c60186da94cf18bc2ec4a3587d21e74365834d102e263c36dc7db118e23220b6c6070a8605b22adc1df0da6010c348899d0d36180c36d88e3159a156c464832d0c821c844fe823f0d5238fa36dc1df0da61a4434e853b0d36180c0b6c46f09ee111c0b68b651426053c5b8455b86c21a441ee83e5074a243c1588a3a80c3077c0218177130a1b6c0ef804300c21b4c303846f0ab60fa441b81710d461f2435f863915f5261630f8a348db721bc4c288e28ab7219436d88d880c31b4c4ce869f10de218c566806110c106ee2ad81bb0f49297e3c288fa93830d446a88cce8ab713dc59687a508de1ec45d8855a8f270d3c1f48a5e8dbb0f741f583ed074a0a0c6c187df0f061d7c3c9417782ee104436e8ebb1382243a525c137199d27064e088f1199e27c65e78754938321644b6827911e11b760bb89810dba23c44e0804303be27c4484834f1496297e681834f01fe14fc09d8b6f1a421d8c4cd8bf494970d3c62949f181fe2674642895a938325b44a588590086077c1ee83e912121a441b483a50506360c3ef87d70ebe266c3e5899d12b6150c5958afb0cee2cc24cec551154507d60fa8b8490230d3c611479395d6308c12d82470b1323e46d085891b7d1b7602181df082221644a5896d10fa23c42aa8605128a235c36e875711261c0c44e4757837a3bbc109817f00ca076c3ff4703820a06a43d7881b0d9619c433786a50d4e0df4378877d0836107419b832503e6283c22685730a2506a63c1875f0836107419b832503511b7602181df0aaa0f741f489090d220da455183a7074a256c09882830f110f7e29e8b2c82ef0f7c02181df02ee2604021890f104e181440d88170f061f6c61088c711ae09a45ba41779806397c0bb861f0aa22a7446b889d12120cb429f81f901f20fa472c43df8086077c1ef890f0086077c28589810dba256c35483e5106d0f7e28583df0dbb1544721887c87bf300c0bbc95b1302235c030c60b1c39010e0bb804300c2077c28583df11421b740a68703121e27040f881f910211c0e021850b03be01840bb83df11421b7407f88730da6203c523887f113e07e41968471084619d43c98691165222b42a18aa48dbb142c1ef88a110e622bc41286d310be1a7c45183e904f2243c4078a4710fe227c08284378dba37621efc6d3086e217c381890f07ca0f7c6828c1911450f7e36983df0e071acc67386bf1d2215e43248b18886f1b4c5c18ee707bf2dcc4878a23065a1d5c44f41778086077c030817707be228421b86f10efa21cc0a686d30a161c0c48789c1184207c4408ca5f10fd1c0e407823b10fe227c556832d1d4d10de43986d3086e2bac487823b15590f7e02181df00c21b4c381890f07be0f341e5887f113e162c5898a4b1022338a1efc1df00c21b4c0218703121e0f940bb850b133a278c45183571836053443f83df0b16341a4cec6d30e06243c1f2814d116e142c29d8551115a111c754899d10fe162c04386c503e218e420e8cf70ef9267607c8b3b133a2a1241bc6cb13e22d92381c6b3101e08ec35f86c11d2215e441b41778086077c03086d310be15540bb887311421a7452686811ace0e1c43f83d904bd0b6e3aa84f70dfd05de02181df00c21b4c42f869f11460fa445b8177121e010c0ef80610da61a7c45183570d5213dc64d41778da6) (q (ReplayFast.packedGroup 6 0x1fc64041a9883a106c05d81d281eb0f5c0d4402581ea009236ec32b157d1b6e2088e988b2b18f42ca458988221622132c26519bd12a67918ef0886710cc254402588960092353c6050e411a9629e8a128cbf291c4a646538aae390a323c3f31dd118de1ea8cac8bfb0f5c75345958d5616522fbc3611919059e0068166899b13345e245bb84a228da2c4c1a30e31154e30c8a6889d715fc53d44cb8baa194a25dc4111d7512d62c18da6890b1acc732441788e63aa21aac6d91d290d261b08cea83fb067c296807f0046077c0fe80f285871da45598a4d18b507f635988b91136162c3b488ef036a385c46a41b590ae06f447f8ec91769067e1b4802301e606d4296807f01e6067c01181fd03bd0afe339851283fb1acc4a3885512d22c3c477810503f62354397865f0e0625fc5f986510b0e15e431b8c4883f73764196877b132239d20cfc3690046067c0dac3d707b2235475188ee833f008c0cf836911722354199841b0ef6264475188ef020a39d20cfc023065a067c5268a3b1172030c760419f804622e44778105155503ce011887a81e303cc1aa837c8137026c3cf8e9f0cc619a425a84ea80ff0fa41f283dd0a5a008c0ef887b1236241c35983690b1223bc03f88b901e2226c2c583c1032e067c46a894512fe06b666586c2833f0da4099835b1d9103c601188b907ba0f9448d83e9120e012c296858911de21544a3885707d6077c20881a307ae041407887790ef626cc4fa899113360e0c1be823f0ce21b240fe86030c1625642a9806f033e0afc24882c3052e0d22078c02307ca246c1f489070b1223bc1eb83dd03be06b4078833703f6108a0d6c3d70346012c42b853b0a7a2564037819f11aa0cb44a28423090a07c40a2817c833f01bc1b486b30e5e0f04489806b1bc603740cf80af15ca15a45f440f1804621544b48cab020a0f5c27b894707da0fac1f280f1082e06b43388d690ae627520d6c85512d21c2c393810509ee246c3598947035a1e943d789f50ebe1cc436484cb0de60df42cf897f06aa23e40c6801f04aa17dc0da41ad820a1acc4b48855128e12e428785110ade15c40d68a0f0b9e12a43aa875b0dfe1d4447c84bb089e23545f9897e897718f412a82f28953132c254837c81e321544b48cab020a0f5c1f2891b07d2241c1b486b3128e0fb41f583dd08460cb446a83c1077e060416283230f5e137407843238ebe1cc4265837d0362007c47c40f1820a25a442a89470972143c2b7857117e6283c4bf85cf0de618ec389875480ff008c43d83e512360fa4483858911de0da4359896910aa251c42b83dd03be03c444d858b0782084c0c98191032e0efc162808b015e02c465582e106461dec4c88d9701d2041c5da807f11a90b861ea8ebf11aa2fac764408b85be0b8476487fb01163122078c02310f60f9448d83e9120e162447783690d6625a442a894707d60f741eb810509761dec395899101e20e0c77f8249158223541e08bf30302372225dc02310f60f9448d83e9120e1624477885512d2251c19983d7084607ec54187f70f5e04141f683eb09ee16ec6b485730a26183425d86628b77008c42a8969066621ec1f2891b07d2241c2c488ef07ae108c0fd8947150618342dd45f78ade17da2ddc02312d221541f683eb01361e7c3fb83330cc616ec25a86688bef2fcc46a44dd8cde13722ddc7f70fbe1eec199802312d221544a3860d1b1233ca2c4c36907ba2acc69e83868a5b008c4c144dd897235a2238c1f901f2056a22dc6cf02e219c42988394886f0d4c2c441fd89ee0df41c1867506a60d542fd85fd0a5a0a4c39b851082d307f419b8420826706f442b8e8f077e34a416a82dd0ff6081c62480891c8104be35286a70cde1b9a01ec03d1e25028e0e6806181121fea021c98d120d008e05180430046186c0ef80610da621cc6cf8a87025e1e140ef80430046186c03086d3086a028c6cf8a87025e03fc43988bf02660cb40b4890f14be203c59488850cfa07e47538423047e1dec70d85f2886b19444938a9082d3077c01180a300c2010c3698d9f0c362a1c097853f01fe21cc099832d121e203c44281f908e2108c33a8aa4825f21cc369850b103a21c4432827907d2243c4078a4710ba21846fc843680c304bc03080a30086008c30d81df009603fc4ad8551154624241f486dd0f261b2a097c06103be010c01180a306e6186c025850b10b225b443e895b04f21554554806f1716243c248845b0b7605f40bf80db0ffe08e4097406180c205a42a180a301fe053402180230c36142c30584f708de05c438d87790f4a1fb465d8dd9163e10d425c844112da235c13685f7138618e42fd86630fb237d419b8325102a168c778406182d201841c881df0046010c30d84730146142c305887d08de15540b887791bb2137446b406180c224220b4c3e902d2242226ecdb304da05ce0b98e788147010c01181df01461b4c6cf80d70a7e05b446c83e902761b6c48782db8c8e209a0b6c6d3130a304a06bc6d30c3626146098a8710c5028e0ef80430046035c0b680a305b6137447846dd90361bec09d853f08f237440ae44dd8086008c138861b03be24244ad8d810cfa282c2f980e9088211e436586711aba1d6223cc81313361d6216dc16d07d2236447d8271150236020b6c99d12b5035e06b814d08e6008c021816d11e2) (ReplayFast.packedGroup 6 0x15c40c6401d806e02041eb807f03f2007420e4081804623ba00ec07f03f235ac01b802311de0f5c211802310aa25a403f803711de0f5c4a381f90a5a1acc1f4890706d20f741e08181077e0b1429f856d0e3a0cdc655807f01f20f5c0fc83230f5e0fb43858707065a058407c84f70eb212e4219801d01021cb20a0c8eb0da61fa2083c56f137900de0838023120e01fc09d804b006e04be16d891a806f14b40838023120e077c03f813b0a7e0fa408b871b08e2226c2c587c9006e22e41b186b30d8618e4097838d047e09c46c6897e825f14b40838023120e077c03f813b0a7e0fa408b871b08e2226c2c586b30d8618e43f687a512d2251c07481d5025e057419686cb13fa013433384790c06182c2728441091a256208bc9ad13ea16845b7410780460d8401b88b9022e041c44d4117984a3b6a083c07f0a7e14b401180371172028c56688d5065a07e42ad84210ef226cc4fa8c090d9e246c2988a3b16c63342051c3dd07ca355448d409188220f741f28e6280870f741f4814115fa0d8c3598a3b1a560efc01a80dd196100de01180430146077c011807f066614b40a6850b006e246c4138a2310360f343c1889b0842162c0f88b00806f14b435980230c1a25a44a388570146077c199807f0a7e00dc2048407015e024444d858b040e1b0c0838639157e27f4331897f0fde332c4cd89f701d204ba083c89b11aa07541f1409180fe14fc306833303f203e42108b0918ea1de42988170806f012c296802303be0d84199829d15fa06040838623012200da051c3e512360f74296836115fa06040ef80230146041e29686b300fe0ccc30680f3113607e408380f90d8615bc2c38579147a31245ef88d4820f0ccc31c86510cc623543fb83d90f0627a2079c6b30b163a3c3d18cc71891028e051829d0096008c311852d07ba077c0118333006f0d8435983bf15fa25fc4ac8abf11aa2fac2528bdf006e2ea478e82f9033a1b0c2c38c48806f03743fd8037005212342db848e81470f7414e852d06c21acc1df831900fe053457e80e1075a19f401184730c4e02445498855014502ee76e8c14814701fc2a186170666016c66183eb07da251c46a8791187a173437d87450e1610541158db91649024603f85430c2e016c01182e312fd022e78e8ba880ff01fc0d3808b0122028c3bc877b0eda27d44c88023123621ec44d88b908c623bc1e481068147024404581a701e601fc01189071236062c1e4814908360f9c05d81ce8123022c0d380f300fe14b401181df0822241c43d889b0426162c0c580a311aa37643bd899107aa0d3c359888d06fa095c074897f13ee06b2045c1ab0116069c03f852d0046077c48d887b11361aa4109858b13f2246c4c48cd911de045c0e681c7152a02340488cff032a0bfc65f8c488117069c07981df00fe14b401181ab082221ec44d82130b16022c6fb80a3838a06f4048cec90145022e2c582130d660d8c5db811701220efc36189f7071a04cc04582351c0d06ae0798023120d02463598363022e1b0c0e6838d038e00c417f81911dfa02420d3c1a7123630140e981a712360f34011807f083610740d5818a83a7074c0d3c1a70ef626440798023120e075c08283d7133d075e01180f3120e26340c541af892a190c03e82d105e1069e03f81a707ae106c20e81ab83e60c9419b83d7020a03cc03f8023120e21544a389691a42267c3aa875d13ea1eb436786cb0a5e13720cfc9f5033d069e0eb83d9034603cc0ef807f0a5a008c483887b10aa251c4b488ef11aa062c19983310842069c0d581af03ce25fc30981e91036204c40c88170ed61d144cd87cb0fb62c2c11681fd05120e4c15186630cee177428941fd83e607f46b48a0f09f21c22116c44d0c7e37920fec59f03fa283a0f4c02303be14b40d1887b03ce25fc309833301e6241c03f81e905121b2c338866f07261d8c3b3899b0dea1f6c3e1851283d3008c0ef852d034621ec0f3897f0c2607cc0798907128e215403f81e90ec6266c25481fd889a28a20f3c3630d662cfc5f9810b1dee15e416c81e683d31b3c4b4894710aa167c38584a9089a18fc27b85130f5626840f485df04a619d437741d780fe008c20d83330315067e4d6845b0d95062e45c8c1710f503ce03f80f3033e08dc0eb87790ef61db44fa899103fa13cc083c0f10046246c42a89470d520d445cd8ad30d9a0ecc1da8107045a062a0fec02311361da447741d7846e075c0fe84f38792246a0fec07f03ae08dc0cf802308360cdc19281cf883a246c42a8969039d075e11b80f3033e008c0eb81fd11dd075e0eb819f01e601fc011841b065a13cc46a423781e6067c03f852d004608dc0ef42c3893a02ba13cc0e913ed08de359889b0ed2084c2c588ef036a23541ea81fb065a3764074877b0efe27dc4c887cb0fb6391465e8af112fe180c1bd8ccb047e35da0ffc41b083a2e2419b8325115e209445281cf83fe06a435483510d9a2fec0e741fd8ed20b0c60841d783fa067c079807f0046246c45c8855128e25a444d86a90ed223bc1e48cd9046e0d443bc877b0486093c3b689f513220ed436680f10317075c0c5419f833e09e43bc89f5104e246a13cc0f3033e162403f841b065a1b9c011891b10aa25a446a8acd04f223ba2c4c1a3079a30442c4836112191b9e01188b9033e074e48d86a9079a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182c2fd4039807210e201ec3eb07da1e0c3a28a83007a108a03fc06500d700744ba406580ba104403f813301e20194035861b1b66012c01d8a871a362e5420888f11126186c54e890912b60fa4305846f02e21de46ec8adb11ae0c846c782831a3220f2035c05d00fe03c4032806b082200ec099815510e61b4c6d181a90323064445188ad07d2182c23781710ef210746ec81f1113e19444ca86af0d622c720d4c5830da62ca433f8cdc83230ccc4c6860d1912246c52386b31bce265431c864f0c92198c64f87f71aa61d7c64a415580ba01fc078806500d6104409988bb060e216c208803b0d2236044ff895b0c060ccc745846f12360da468a88d702aa15dc2c08df319b6248432585051a6214620aac9d306d205540d481a709c60c7c3198191074d06a64e9836902aa069c34481a90c963c5a0d4c50308ba14ac08e843d0996004a0d3c5230bd21a3a0aac6850d6a1adc0a8c45d0a4501ae208803b114223c43698da30f310196078841100fe04cc01d8065130201ac0a188b680d7017403f80f102a20194208803b13021b4c6d1890510e62d62032c05d00fe03c40a88411007604cc035814300ca24241a783e9082200ec42c894b12da272c46b81a7113a03d43ef81a9112605520d4caa916ca256a0d3cd1b02321d5c5038ab5123613d44ad86a90cf1055620883e910b2252c4b6889d01ea1f7c40d8b630d9e11b45b2853112b624e430f80e914f9050e3698583130a05542124065882200ec348899d08163ca44ad8b65128a1f6446b8815104e246c727835b1226050c03287fe833b160c3698d5315da29b45458bbd132906666ec8a431119065636985830c69064e19982511c5e106a035c05d082201fc078815100d600ec4a28193115e209445488bb1146227c43986d307d208ec48d882710361e0c07a81fe83270944199898d19221a9c484891b0c721b4c77a406b882200ec09986911b46102c3698eb1117609441998c9117562474141836914ba0e94203806a80cb019408e817e83231a2434281b9078d05462088133007623c4369858302a226144dc81558cfe19ec28b415182a223c20a9c8f70d8a2a9c3604151882200ec3698da31142263446c40f1882201fc0a8803b004603c4480815312ee055430d8a8682ab2634459415380461044078890107d224ec4ae8849007625cc4bb887306f222cc4c2895316ca1f7c3ec878301ea20541f381a90d9d03c6011841101e1054602e801d11d104ce2aa803a80ff04cc43e8877004621d4369858300fd04ce01188750a8e21da06bcf1d07190306309824d0c8235c44dd85e480ff1b04362868518a21324291405d803a104403f80c101ae25d442b8907023e00ec2a489830102160c695889b13a6149448d868d171e0e2c75188b9018623544bf8327079a184c56d813300b9035e060841101ae054401d854f023e04b442d88bb171e054c6d982711415054e292815302fe16d45918aa90d0206620a9c06f00ca38b20a8c0c101ae01fc208829d1e16047c096830682671904126877b0efa1dfc3e5873f0fb61794155847d0cd504b6794867f1401010e0218e8481af0074060807f01aa3acc45940d5931a2402060c07f06e6007443a887b10ca0fa44d5885f10fa030443386a910ee035c4c28879106e21ba060ca3b1a56044c60f4081824a1644292868d071101fe00e8411010201fc0968975117203542a480c0825b01fc00e84110e0a03c634889771e520302040c361003a01fc77c807f053a104434880811e523c2a040c01d00fe0d845b0897680ff007443a887b10fa21dc039c54713c500f601e82aa803b0204039801d00fe054c48d4081806e0202039cec3003b03c400e80370a5a01fc0a6850b0822077c01188ef113603fc039812d11aa0f540fd412d8b16215c35981bd025a05243fd808902660d0419c80af040e06440e4414990ae0dc40c98d29078a0c6c16e8207081a07240ed81ef011a37ac624413390ae09ac0448d1306020c2416a8655040e157c624412d8b16215c35988ff0266085c0428341039207340c983b9025a00d453c40738a5a077c00e80231136162c03f803711de03fc42b80f10d6622e41998aab11aa2fcc4bf8ac11b362564039842117de1dec2ba863b1322266c2ce8b7b06fe241c33b88ff0af62adc10b8bf680e7008c45c803711de0ccc29681df003a226c2c586b300fe03fc0788aab11aa2fcc4bf82ed174a05440398907108e24dc5be4073804614b40ef801d1136162c359807f006e23bc07f80f111722aac46a8bf312fe184c1998855128e25a41768ba502aa2ac42268ac10ad6215c03940f187d20f7400e852d0d6600dc03f814d03be008c477889b120e03fc1b483bf078203cc162897f01e2063409988d507aa095c320874f070504ce1b48e8f0d6634a442b88ff037a04cc5ef8341029106361b48e8f0d6634a4190832d11aa06f40998bdf02931fec72d8dac81e30fa448383dd0632287200fc9f513660a0c54f401d80fe03e401b808107ae00743bc877b13ea26441be86710d9600dc040807f01f20f5c00e877b13220df41a986750ce20d340788aeb0e561e0c0118969128e21540fc852d0d660ebc1ee814911aa0efc1e082c5030206c40d9801f0ade15cc2b886eb17e6126c4bf863b0e2105261f683d701e203e40fc855d0e5232ac03c81b1036e) (ReplayFast.packedGroup 6 0x22740b187491119058e2c2885b119a06940de81630a0a1ffc091826b011206a40e641e987d20f5c0e741df8a8e10443488369128a235c0428893113a03dc0e7838307ba38a43aa41b3808626044ad807f036625f20aac1550a4906ce2a3803d00b6094442d854116ce22742c281df03ce06cc0428909069e2dbc3b386f51a6906ce12881b2810b161442d81a5037a10242038163040e02bc28280850ffe048c0e641e787ba0f940d2891a83bf1854128837311ae3bac1938b930e7a26443e5838306f603a433a89af0a55075e07b81611a121c6a0eac3eb027232ac47c8b9c83731c7c47c877d14e906960dc81a483a704440918014839f07e407b8a8d0839071e1ec8c5513f638ec46b404392b62604478803d038e242402181ce836b295c0da41cf88de2d8c41b87df0ce21c3a0afc70d02bd072e02d86151b7a0a2420d8d9504c61de43be81f5135a1cfc65c8c32838f23c403f803d029a1a441b08389070e27ec0938e89194507161938b42836b27ec09387fe835f371c5b741a98396257c5f341a5837a058a0cfc65d1c1d058e2c28a0702ab148c32e8111087104ce3d88538819f0e3c1c3836519e901fe011897680cb15dc763405d821a119201ec05d00ca23bc43d807f019e06a401e8411007615242c181c713a61fec0b188b910ae08fc0aa897f0266095c46a890707d2067c48d83c912d221544a388271446206c19b83250f0603d40e7419f882200ec2a48583038e274c3fd896910aa251c22a8e4d113618e42d285cb0c0a03d428187d31af9058e4778ac10492115c13288d482ab115c30e8a771362343a067c06510f601744778411007601fc2a4850b033e06a42c183b702aa06bc2ea81b51172033c48d816307ca1aa41a88907038a194437688271136206c3c1875f0eea10741da81a5133d0716032805d00fe142c477819f03520edc067891b045e2352067c065033e21ec03f8411007615240d48583035e0af41b788d5065a033c2c186b312b2182c23781710fda32f2067c065036a22e40cf887b00fe01744778411007615240d48583035e175428583b712b200f411f83e9120e0a5411e846f0c16033a0dac06510f601fc02e88ef082200ec0cf81a90b0600f412488d5057a322c48d416380ba0194477891b06a20f9401e823f1af20a5411e82c502c506be0aa89d30ff5067e01e806510f601744778411007601fc2a4897f04ae23540d48583023a393448d83e512361aa40ccc83712b1047632a864d1606312201ec05d00ca23bc0b58065007a25fc302811c83270f540cc403d80ba0194477803d120e0d3c1f4887b00fe104401d81a90b06152428583b70326235432882bd0dda246c413889b0d52206c3c1875f0eea10747818382832701940d4805d11de01fc28583b7007a241c1968ea482d7246c0b3c9f115a5047601e807f0352019443d805d11de104401d854902ce0f5408e416780ba0194477803d120e0fa4446819f0ea904761eb88d51542226a01ec06510f601fc208803b0352160c2a489d3007a04740e3806f0ff604cc4bf861d152d04ce032887b00de01fc02e88ef082200ec2c1854913a6071c3fd82950266059c5d341338416378a08ec03d00ca21ec03f805d11de104401d81a90b0615244e9850b12b204741db81551af21fec14a82610baa11bc11e82c50c16033c099891b06a2058e0b588268267019401e81a900ba23bc208887b0076047403f85830a92274c0aa87fb04c22564237860b0a160edc6bc82950baa08f406781710fda1acc1ad88d5065a32f2067c2950452019443d829d072201fc208803b0b06152442b896910aa251c1ee83e507da0fac09989eb123604640a3816502c60d6c16f889b057623540578321019e02c42df8cab0e16167439c87470526180410787d90e9620540d78d690d9104760d4803d032601944bf8959023a06b66eb891a823b019443d803d00fe104401d81a90b06152442b8369023a04cc204840712260b0a08ec06512fe06a401e805d11de21ec03f8411007615242c189d30239064e032897f10f601fc02e88ef082200ec2c1854913a60f741f2891b06d204cc08ec11d128a1fec1ad88d4807b019443d807f082200ec0d485830a92064c01e898b0d0a06ae28181ac807b00f402e806511de064c45c807f082221ec01d81a90b06324448d86b3036a019445c833310f601fc208803b0a922e243c181aa807b06a41f2891b0d660f7402e806511de25fc0c988b900fe104443d803b0b0615244b48855128e0ccc30981ab1506071401e41c7823a36ba0d5c7f70fbe1f4c45c897f0c26188c2e58b630cd22f0c2f141938356019403f805d11de06a40c9850b076e3b9445c41ab80ca22e402e88ef035201fc0c9833314820fac28583b712b206ac3ef87f71036071a0aac46102a9071e30b8855128e11bc33480f109ce13a433685cf1ca5064e032805d117223bc0c981b39922246a0c9c1a9036601944bf807f00ba23bc208887b0076160c3598193036b0f541eb88d5036a226a0c9c065117201740c988ee8367017403288ef12fe256445c807f082221ec01d858312d221544a383dd07ca246c35981b30f2a2a0c0e2c2e1113506ce4ac81b18fbe2d920d5c3eb07da017403288b911de25a442a89470f062a0c01e8f151dd906a6032898282ab047429541338a920b3c33f852481e3)) (q (ReplayFast.packedGroup 6 0x23a45718972825f04bc0e588ad042f0ccc4aa807303fa23ec283888e8397072c45a81cb03d204bc02d8eab0426049455980cf047e0ccc155873b120626b462e40cf8a16033a109c05b18ce0ccc210815f0efa1c7c39f82a10276240a0e5c12f03fa01cc07081cb03fd083e4d2888483ff21fc60e88a283fb151c58986851b81072e03985410d523aac02d86d30666330c06681f9113220844458b33110a04ec0e540cd8b06151c36984210ef21df44fa871f0d9a05842ce80e90b8216f457684c1019a13c2097c12f02d5069e011897082d7008c4a9412f8d52008c41b897281c303840b5819503d2255435988b5082e0ccc02d812f0b221b0c31c88eb12f207045d2412f80b60ccc20b8c6708422cf43be871f02c223ac1bb812e82d71acc0708d3912aa1acc0708d39082205341b181418282240c0f488b51d5e016c09d815f16be319a0abc1b9116905063488c551566102c65182331dc5038620880e1004622cc4748953018a1b4c0a040e1829a10440708023116624044a985410276016c4b888b30d662c4c44a81f90666057a070c3630d22330462a8ab30812328c65082331e310246021803d07ba0f941f4891b01c2055c0488411004605ac0c881a711f6240c35986d310e6203c4ca8a47110a18e445f81f90c160cb46998662834f05347244191920203143698d9e82af00f402183e512360fa40ab8903007a010c1f2891b0122055c1f480e103ea069c369854710e606420abc3dd07d2038404881f5034e1acc0a6869106d2082c0fe83690d2222d463381e907d60f7419981a903fe253c499888f07ae03dc2fe89e901f6055c121877d02721c7c0ad41ff866607a402d8cc30666319c426893f112e0f5c07b85fd187a03ec12181d483fb1b4c2a38583132a1a6432786490bce107c4ef89d0834f1acc46c869106d223ac36985470b06265434c8ca70a06069a0fac023082222cc47480c50da6203c5238895119e07e407b8636838f0cb412b85fc81c31acc1f483dd029a03844e488fa82d7071c47440e187ba0fa4070816b03ae1acc0a689c91205075e2a38142838f236434888eb0da6350a0b5c09100460fa420888e9120225cc424895d1276150406286910da621cc407869b112a180c2e5846f038e07e40eb412f882e0ccc02d8c67157a2d0a070c12f01c105064b98251082222cc062805b0a82203c5b38894825f0fa41ee8091029a008c0978411028221cc06281ff082221cc06283d703f905060a68141025f0f541ec88d911d2082c44140e187d20f740a68091004604bc07088ad11c6254c4ab88fb04a2082c44783330bf90386359814d01c207d40b58b1303ff082c481416b8a8207fc0b581fc84171a4432d820a83ff22d444f86d3047505ae02d816a83fb1acc44088970f8a1b4c2a38ade82d72d9c1288851128625940b541f58a8207d2070c6b3029a236445088ed117a1a441b4805b0c2a196c1e088831d6a03844f489a7075904be04886b307d204bc48288a311f6236412b805b0a822d9c4428b13120504be174809100460f740a68691025e22b44718953064e20d410585fd111d04be0a683dd05d21a44048854103ea082c0fe81ff12f222d430a805b18ce04ba105c3690d66164453886c3077e03843718d27075907fe048854103ea1a4435986d30a8e160c40789950d32145c301850303fe226443f805b025e07c42e085c70b4e131404f84f083ff2f0419685fc83fb228447688eb0c2a016c369812f101e07e444141f58046104445988e91092257449d805b02d6031444a86d3101d02461f4809113ca1b4c36d41a58a8211bc0d240438086260a0edc12702261fea0e3c0f703f211bc028805703aa0d4c2e8837d0eaa26cc07841778f4e1442030c1bd039a076c030414982ee06f42c7808d08be05220e2c361035f27ec76d417786d22f7c7478c4882931fec0888e3c825f09340e2409b881e0522021c97d0086026c01189770a8e186c54e8909007a04ec097802312ee151c30d8a9d12b6150448483e908de06943bc814d02ee0a0c0dd88f11bb2022446b409b807a22ec04d8909117603b64d2895a813700f4076891b0136256a076cc0d1911026e2a0802312ee151c30b805b035e23c404d86170666104423781711c2e1de446b841b010a224a04dc5410c2e0ccc02d8859129625b41f683eb187a32ac04d8d350456093c399813901da397438d815c81371cec39f89b30fe2026a0d7c3330d2206bc1ba889d0efa071c4f441f38c362a741388cfd0a42049c089843f0be507a62a08954837325544d289028367173c2fd41af86d22d7a0d4c60b0c1a22b20d2c13b135a1ec40d7416b83f203dc5b38b9f02c2093c0dc4163804622ca021c97d036622ec021898106e601fc01e816b04b6091c0b1891b09761aa41f28859129625b4365881b0f061d7c511816917f230aa0b1c043130201fc0d988bb02d6095c46b8547007a06940d4890901130d3c42d841103be22742c28163037a055428287ff024602245b781cd135a07c450441df83f203dc1eb8e268353151c42c894b12da10440428893113a07e407b80f5083a206c78d877a834b05ac12b88d704b6151c42c894b12da216c01e841107ba0fa41f683eb03ce2424449889d0d220da407b83a50506360c3ef87830ebe10dc1be416b807a05ac2a3841103be24241f4834f03d2) (ReplayFast.packedGroup 6 0x33e0d3803380ae007c2a886d3017e058c5108032817f15442c18d390d0a1abc35880918cba148c2288dda811b08fc0e7405780ae25f2042c54b0c32012c038c457091e12240648071005600a46874057869622ec00f803d029a01fc02b88f10d22154404289810c32115c594804b01190216199801f0aa200f41288c910bfa246c44e8085128a235a046c48f0912032403885b10cc1020e08b877880af00f40a6834b00871a4462a83611566328c119803785321a441b08ca301520c7465089c48067008c06a401f803e010c01e803300ae246c4bd801d006e25d404188d50b06226c32884a509d6331c5f98c4908ba054404685b709a5020e35483e5190d00de02b891b003e00dc18588ee806f007c4bd80430066007c01b89750b06020c46a865104ee2fcc51f80930a420542041c01f006e25d402b891b07ca256401e83cb065a106c3bc877d0e7e020c44d81250122069407a40919172362c1c7408380ae246c1e5805712360f94354803d03f227e420e4057803e25ec00f80430d6600cc04188ef003a25d41db8583057a1b0436188d51996140c02b80911bb2226c3bc877b126a27d44c8859d0b562b145708d5280af007c0218033003a25d42c182bd11aa020c47783b712b225a442a8947007a0f741f4890706d203cc02b889a8123007c477803d01ee07ec46a405781ee07e42a0832d0bfa108c07d82450f02075402b84e900f202fa041c01f00861acc019803712ea160c15e86c3199612b40618a3a8067007c4bd801f12fe00cc477803d12d221544a3808312360f9435489f907921aa41f2816917f2106c192816704b6091c09b8da08107007c01988ef007a010c359801d12ea160c36086c30106241c1f4834f03be2dbc44d89ad0ef2376446a811d037a16e472b80608107007c4ac897f008600cc477801d12ea1acc2c186c30d8225a442a89470106251446a811d0c9a19542d58c491002065c0a0889a8107007c4ac897f0086033c01988ef003a25d430886b30b061b0c31c896910aa251c1ee83ed07d62d9404887df031a0cdc209875f0de6226a019c01f12f6010c041858301ce246c1f280cf003e00f40e2890706ae2dbc4d687791676262444d8269094a04946db89cf0b7233ec019886c81eb06bc1b0890681cf033c00f8363006e06bc4ba40cf803e25ec067891b0d520f9400f819912fd033e02186b3003e020c2c1897f12b222e430a86c30c720ccc048c1e516c9020e00f806a80e7240c0ef8896803f033c09780730122010c01e801f0106039c48d88eb01ea0d44605890281eb186c54e80f511a22f5c28e882281cf039c47581e9120603d409d88d1031e09b415e87c10535039e30d8a9d11d6039c46880f59bb21de44aa846f0c1605c2073cbd70a3a0af2041c01f025e057c021401f819e04bc0398091008600f40a9801f12361aa40b58954803f25e400f890312aa04ec475884700c7345c5b2401f8d66053420886911c9e0da420587d500c6180c07388970b22082c50286c308121a5c53380af02aa277c282843d141a048c22f8083039a00240f8864d11a20cb4210801f0ef1039e4aa8979109a24fc4b0814111d5018e4aa8691029a1f54208840b12f20da43598411109a24fc4b088eb128a2d9446887df01ea225c2c888ff03a6018c073880a82a704bc03981d70085033e0218073025e054c048803d029a05840dd82710506012451d80cf123605b44818d87135a1de459d889682db1a444a481f282c3010c039812f02a602440b0891b12aa054c354816b906e25e20b0c153147627ec793415382da075a097c12f02d601cc0488043007a1044011815311d21b4c0b0861b032210d41a78b6f119e26b4795418f83f203dc3b041618822008c0a988e90da625cc0b08895101e06b20b0c93b12ba21240a0c0f5036104be0398043025e05b40a0412f825e05020abce19184a295c4014141806e25c2097c0730122010c369816b004625cc0d686b306c628ec69586c11d221afc790857901ba0044066c631078901ce0488043007a0334097891b0282008c459812f116a1b4c2a3858300e6054469f8995144619446724073804622cc03981fd03fd05060a08157191623aa0abc141025e055c0afc5470b0634e40a8c6850d5e1ac40a84157804610444748eb9191105060a081a7042e05040d381e90426049455981568283050403981fd02be263447d415f841e0ccc0fc822282832dcc644412f825e22d40118195116504be09781f5028225540a086b311d6057c0f88c670b221e8c15e8cc711a237bc13c8aaa82bf0ccc30b805b03d21acc59e815f084208fc124813b0efa1c7c0b080f712061a441b488d10ca20af428c89210535050635986d3101e265432f8a470282238c447818f1191050631c8140831f09240e741418c2e0ccc20d8d0b0efd04be3598363025e2554097814d082205040d3412f8da634e427d86c11d221afc2bc80e18c922032066c091008600f4070891b025e033445688e315c6255a0a9c0c511d1033609780cd116a016c475833319b21df439f8ba512f1033609780230d521b4c06688a11166151c2c1815303e217042ce86cd10361e0c3af8dd91736227c074819c82a7151c072818f01d2067455640cd825e016c0e585410b06151c36986a9066603340f885c10b3a1b3440d878319b2054c20d41cb8046))) (q (q (ReplayFast.packedGroup 6 0xaa20c7c92b0b061b4c0a8818e835b092415141a7834e1f7a0d5c64d109d069e1a7875f0ed61d145bd83971cf60a9a0d2c35707e22f4a09ec60f0831014e237860f051a0d3c1bd87550eb626b44d986f515fe0e5c2ff8aef07f60fe409e85d100a506862e586090f7a31a20cecb4b07bd05ee6b08c7682a729ac1c0412d934a23d2085c931021624a408f812d0075042e01d893102a6042c7944153926205ec2858653114e24b401d8f2902a61f5c3e580c11186294c0ce8a4d1e1105ee496892302f600ec2aa89311e521a04284838a833b294c526838f04ea1fca0bdc0e90d4a24b2085c50b0d2223d43408555033a248c5bc81a9114e0a343c4813102f6042c08d8a550fe505ee1c5817902f609ec10e8074833b2e0c0cdcc2f126106662be8ee0832f0d4412b83cf06f5065647386e283270c7415d40c58da603120c8c619166d00de1b08691006e328a0c7c6c10d7e3a442be864918d5063636286c10d6216920c0c6d30075045e1c183f3022e1d520b6ce4502d726d45b241698702059e3ad8163934239120b0c69111ea057e09d811c82ab19ec794803a82a71a4459c88f48293128467c414187a61cec39e89ad0e9a2e1c1f8832905e61c2c1d8807b186504de3e783de825f19fc2c1852281370cac04d41258a8e160c4ca86850a45048e61786be823b26cc4d6860d051a273207dc00f11aa1b5446140f58d661ac40d0402d805a3642079c7bb0fbe3592073c6551d79039612b8e0a81af04ec3b040d58ace169a068c7870901033e4bc89551b3622d2066c257166903063068c26817f0d444ea40a384ae09244bc8d9f1169026e309824d0545024e1208287046102360e88742811703fc408853f02760c5a044c7550f6214d2041c4d91add02064bd85f7120501fe71188b480d70d7460740658d62004202bc6b5019900f6008812a803f002c00187fc801f00f400f80330106015c285800f120e0fa4035897f08ae020446a806511de0edc03f85d70566023472a408180ae007c019806b12fe115c007890707d200f4285808300fe15f42eb85830b220acc6658e5515b2319c1ec823f117210743be873f128101fe02b801f006601ac4bf808312f6151404481ab131501ae02b8033010601ac2c1897a80e70e4c1ca8291051e2d6a035c03312f600cc007890707d200f40418057003e10442a280890d8601ac47781df113601cc46a864d0caa01fc624891b1aa60f240748c7080e7095c0c9406b8106015c00f80330a8a01ac040889b07b20f3403988d480d7020c02b801f00660224361854510ae01ac46a864d0caa31242818a53033d01ae019800f120e0cb456d877f0fb624f2032c65104ee39542eb8092801f00cc01e814d003e020c02b800f12f6115c2c1854500ca262c295868d0cfe14142818ccb0bea00d43fd80618466328a007c03312f6020c02b850b0066003c159889b10ae007c2a2808900d623bc361808b11aa079c0308de10c9a246c62486a907920d446a980e917361d543b689f5076a1b340c0859d1001022e019897f00d62514477406b803e00cc041805701121514285800f0566226c4bf8361024a37040e289cf0d862e4428288b9047e18e422080d70c26179446a87cd0fe2231a007c00f00d501b646a8c590b1a175c2538e6880d700cc4bd400f803e00cc0418057011215142c1803d03f2068c4bf8857029a003c47783d701ee071c07288d512360da4726872f094a193432a8c490a06354c0cd865d025202bc6f580dd09de16b41e083c507ba0bec17b81cf01a22b0403688b8801f00cc0078333065a22e456688d4801f00cc4bf806b003e020c02b80890b0600f40fc84210efe1f6c00788d5159a1b0c45c86390c26198a007c03d03f200cc4bf806b08421dec3a6801f0106015c04485450b06003c045891a801f25fc32083d905d2068c0e288b9049a03041778441058a148c281800e811700f40fc806b13b102262a285830d0a2b54253406b86c2015c0418033007a0f741f2806b0146246c46a88b90d660f641968641049a27a41df877b058a1d3417740838066260a039c073123501962a286890ba601944c5407f8b0a151442b81bd1cae2e445368459013610e2030c58510ae05240de84071cae081c030407386c627ec78e838680d70d8400f854500660f741f2891b17be01940358beb0d0a1adc2918451189101ae42b819f0cfe1a142828ee30115015e0358033803e00cc30f804b00fe152c04180bf00ae115c5b5848900da0f0c712855280af022400f807f010602fc02b803d120623ac09d83e9108e1d9440a801f017e240c1f489790a9600cc01e807318121b2c4e5859112361a8c4688e4d0472378432681d31aa637ba044c01f00fe020c05f854b006627ec69686811e4e0e1a041c97d003e01fc2a5804b0066187c041845709122ad433f8cdd0b621a82041c05700fe3a1402b89811212020c00f854b006600f4478813b1a1a272c3b288d7102a02245c04083803e152c0198a5713f634b43408225070d01fe03f81a7003e261401940718d220d846128a0c80af007c0198691156a01fc4c281a6806700cc00f8057019e00f4041814d009601c445a803d1d5e23ac4bc82fd04a218e464885fd1236225c2c88e4c8107007c067854b00ae020401e814d008600cc02b8c670db63abc4818083084101c62a5861900e1) (ReplayFast.packedGroup 6 0x1acc2428a471d2219244688def0afe159444b8ae9020a0f6c481834f00b221dc05189550c32296a051c97109ee11cc29e81730f35016648183db020a3a4c6b6400b92e204cc49581e9037221dc0f481330ade002c3588a4511a20164051819680b303fc1a88e930701002e00586bf1d2219246f7400b925607a40d884df01fe25541a881330ade1a0c33d86af0d7636746f788b50962164c263805b112e17d45cf8059047e07c4468800b03fe240a0f4c3cf07a2234444b8651148a391c27586af1bdd06e64b881e909ee1aa41a8856f109a25840d889550a7a06e428783810f4a08fc0b986ff11a217243288a450bea1ac435784c71bdd07a60748105112e10ec2bf8e511bdd06e629e84f70d520d443aa875d0f621bfc3d68db50a1a31bc2cf8daa82e708fc12480a3116a367430d8172826704cc36041b18c32296c6578877032f240c0c6c3f3116104ce49581e7121e1a0c33d86b10d5e37bc02984b10c9e391c468889700b202ae2298d4680b30d441e78d9d116a092408283810eba1e3c3aa89b30f62213449f89550d3a183c237853b1b6a06cc0d886ad00b213a46c2402592fa003c4958e0d004a12d402988d10156054c43b818d1b3a22d40428955032e1ac46f7864f1c8e04ca0cbc05b0492280c44b80f70656185c65a801e831b003c4958025096a02ac0a9887700a623440f3890f06a2213449f89610cfe19ec3488cdd1406240c4aa81e9112e0fcc09d846f01ee182c6e980d719e230b43b181f7051e01443b7804482a7153c4dc81df02a217ac5cb40ab92f2003c4958025096a014c46881e70156243a099c23d112d02ae0b3819680a706344b58b210d82005432a8064804b1abc02980250d7a19244bc89551cd205b44684053801e24ac3578e6911a2152c510890300a625e461d88b50c3e28ba029c6490ba62ae2012c6af1cd22344501889707b6213449f896112aa090433e86911206009443b81df015622d412480528157003c4958243040602ac4bc402592aa11bc481834f07b618a4007892b109a24fc4b080f7037207a409d88b5173a07dc121897904ae181c2e589c71272372c01281530eaa0fe414784450265090e324861b0bde147451742418d5e39a44688a03112e26e443b823d81ee0f6c11e824112f102ae05587d68483095c0b38382847b03dc6ce88b50477092400f805b0c1e357a11ccaeb10ed07661c7838706ca33b20e2c6a907ea071205bc28d069e0e5c5e681d915ea30a418680b70e0108de146813b18f908c60f981cb0412069a105c20b0391056e2a686268007000c0ad41fb800607ea0f9c00303e508be0018998832b000c0ca4039800600e20e5c0030395067e001819e81bf000c06f422d80062e3a115c0031dad009e0018026844b000c53242238006298a10bc00314b1082e001896e83ff000c1d541a78006259a0c1c003087102be00184aa814f000c24f40a58006258a04ec00312a1012600188e6808f000c057404587a6060a00fc3db1c05003612881a680172bbc5bb873c80070034001800b002a215c00680030016007c2a885550f8e1ff402282250fc5011642b800d0016000c00f85550ffa027405380a50a8e28b400787f30db215443e384f70a7607fc42280490fd603fc00d8b2b0fca367430d8c771cf21eec11f8d74803f0034001800b0416011442b800d0006002c6ea861b003e050c3ff4045801a002c0018857008e011410b8a6f0ffa1f8c11182250f8d088e10b8003001a002c3f1822b04461f92115c857042e1b645c1422383fe0a34006800b0006088c59c86390fbe1f5c3b587cb1b0e31a448d8ef30fd50126007883b03fe04ec4208857009201146098a4910a620ac32082299cda2bea00fc00d0016000c401885703fe0114023800f107629bc70f8dd5003e210430d8853190a38c407480ff047e0e3c4174225934a07fa111c1ff051a360c3ef876b10ae029c052809d1b0e2eec242885a84270f446b642078bf21bfa0ffc83303fe081c10b8213105e216c4198049001a000c023800b04460f3c1e887e10fce0ea434382251bc21b04734857f095d089636a88568447215c111821710660034001800b1afe0052111c2170446207c42b8047008a0034001800b14de0052111c833008e0124109882f040e0034005800310060e8c1ee86a91495085e006800b0006082a109c83300060d2471542079066029c052809d00920034001804700162eec1b48207075a0ff4105c00f0fe5081e41981ff8d22215a0fec01305cd037606e805e83f7072c215834511cd07e61fe8369077d00ee52d803a83eb09b476241f3886210ac1a188e683cf1acc36a86c083cb0ebc046824a83bf153c350404f8656013a0ebc6a9142103be0c280ee83ab07dc74b40bb871e0e1c34580ba826f04dc2b0405786c634ac51d8401159e015c1ff41d38d3a1a6c2ab862483a3027c0638e668303143477d87aa82bb0bd418882e482b710c4215840514c9023636a818080bf15a44c9401b827603fc1a787a50f5e26b43d8875f0df6374c1cb859b06fe05740ad808d061e0a7c00d80b508de017a0e7c3510591072e21884290436239a0e2c1c50da219cc4f041838d520ed45638183030a311a0e3cdfd1bfd071665486d0835706ac46141bd895e004c0048011087210f429141bb8c8a0bcc25e85e483630a2c30041af866a)) (q (ReplayFast.packedGroup 6 0x2a105c21f0015080e2d9800a83fb13bc00541e98b52002a0ecc58700150756276800a8383162c00541b98a92002a0d8c583001506b62aa800a834b1b6400541a18a8e002a0cbc219001505ce36b800a82831514005412f80260044004877681231a1435786b1012104962a8800a823f1a6c041c6d30015008e56489be801b008c006894f01061504438408392d2002c0418355023d020e005800d129e008c29d896d010614f44ae408392d21b4c2c189b90cfe19ec09785eb0a2d0036005896912da020c01d88af004614ec26c86d30d3e23f414681250c061864300800d12c904964b48a5b023f003c4924083804614ec4b4896d10e2002c51889690da61364301861f0c3222bc4b285cb0342094408f86390fbe1f5c3af87cb1dea178c488844106a204941bf80ff12b9008e4b4896d0282257401188af0106003c492813f9c3e002a01dc61f150e00ea041c96d0282257401188af12d2136c4a7818112ca186c0b98871001e249436a8d9d195e28bc33e88fd0ab22a44041834f11961eec09f84e08303136426b85cb0c0e111c23f417392d225b40a0895d004622bc30d8a870015008e4b484db09b2020c3db87bf0046253c30781430c0221c414688fd0d223ca4005402389b6020c3db87bf0f66266c3dd875f09ee25a401189250daa05cc43880ff165e15bc0f3891106a22c141bf88cb04a21b14328896482e71b5426c8a5b0aae180c5108601051a23f20a1c4db09b2135c02d860f09061e1c3d889b30a6619cc08f414192da002c2c189690a8e136c007892503ce35fc48888fd0c8e0a344578a2f0c36050a09fc3cf07b625b4488880f1121047e26c85fa81bf15046c240c184560a5c58b8a608103086c24e407f8b9639cc70540538382016200aca4d023e153c1c4838f0d1a0d9401c85268017002c007892a801725ec4be86d5001623ac0408015027e074c0408015001623ac4bd897d0daa014c03f86810cf628541c486bf1d22128c0cb8a530cb10206029807f001623ac4bd897d0daa21dc0408a210d3a1a84340867b070e1afc748823f0c7217b44bc80c1116a295c4c781731c410306481813b023a1f246c6408190ee014c03f800b11d625ec4be86d50102128c0a08181116a030430c860d195e2d3c5a68903148a1a0409d828d11a20e1c08e832b047e1cec15140c192fa002c475897b00a601fc43b8081094605040c088b5112e25c407c853b0ade24fc4b08979137a1e943d787ab0df626840d686030d2a172c1dd80c111a2294c2ec80df121e06944818037156506964d6813b01de07540d241ad80a615bc03f889701f226f43d289b312f625f436a8caf1672240a0c0c6d50c3e2d3c5a686bf1d221a0469d414190ee02042ac40f583de10aa040c053001623ac4bd851f0a962acc0c08f071a560e3c4aa8903116a2344487823f02760cac37c8a1713dd014e03f8897001623ac4bd897d0daa213449f896103ce1b04362890f0d0e19ec3578b4f0c720e241c3869d00a617b4074823f11a225e4040890301ea21dc0d689fb0a963c9c4aa88b500b60cac0a08b92835b00d436a869d025634744d440f592fa002c475897b0daa1b143608687070e2d3c2f689790d5e014c468823f071203a433d869d0a9e155c4b8813712a902064be800b11d625ec36a86c50d821a1c1c38b4f0bda19ec040813f03a502064be800b11d625ec36a86c50d821a1c1c38b4f0bda1abc029867b0d3a020452b861f02e61562040c387071200d44d484d504fd01fe00588eb12f625f436a81a300fe30940ec8e0511a206b436086c50d0e19ec35886af169e0e246f785ed19da13444bc82331876240c0408e39080603d410541ad801623ac4bd897d03463814468807f0daa164c2bf8def0d5e1afc31c864912f206b44db8902835b25f42c9857f1bde25ec36a800b11d61abc35f862f0b22309434883611c6d005600588eb149a295400a8a2b032f002c79288ea8303002c4758389071e0d9c793417393f6005479389f28017002c4bd41338d6638241fe8ae908560cf41114091896a024206bc06b0089033e1a883d106f5016619581ac804b051c023400b92fa00944b8800b004630ba005c02512e2008c012897d12e2002c495805910ee033c4aa80ff12f2258406b8e0109ee05cc481801b026626f445a856f0c3e325a0b9c6911c96243c2e581cf0f923912099c0ff16fa006c63c89bd123615bc0f340d792e2002c495805910ee033c4aa897910ee234406b88b504a225c407f89611c0204cc4818b7d003631e44de856f049504ce27b8691045e392c44b890f0b960f440e787550471035e4b8887701fe187c19f8baf195e380421883dd120607c406b40cf81fe25e44958473088e150c06785cb0c0e04cc2b785150f56268462585e30c7208fc12b848511a20cfc5d7812306120c0c35886af099e0c6c0fe413383ce243c1a886c50d8218e43578afb00a61f4c468875f04ae1c9202cc97900b204cc4aa86c10d621abc6f7805311a2095c09b80e9020a10ec44b41338aae286a02cc4f712f215bc02c88d10462243c1a886a9026625542ab8aa9144222d448185cb044e2ce2099c9790ade01644688231121e13dc223853d0a1a1e942e581ce81470f441c0405989ee095c02c8955088e14f40c040598aae2aa451088b51876240a005c92b12e204cc2b7800b1236) (q (ReplayFast.packedGroup 6 0x3c494897712ea055c44a89730c0a07844678641109224ec11f8259070e0d3434086870d3a1a6c360861f12a6099c10c83dd086211bc1908b630fbe26cc3ba87ed001a13a433241dd83c225dc3598ef500ae1b020aec363085210ac112880503ba1ad41de8a3b14ae057213bc0a50442000a0c3c185030e098a133c4290856083411241e184ce2454007892903c20cfc0d388b3041a07fc627890083c3003c494897504ee10c44bb86c50d7e19ec10c869c83a307840e8427792ee1954326880d0d6209ae10f86c084cf003c49482670802069c00781431251099e0078929147607cc21482f5034e07741de423b841a08840234201801e24a20e8c31b008d060e0d686a1006706940198928828707cc21482210091045e10f8116816b032400540ab81ee08ea048c64d13cd022e1a8837d0eaa26b41f88b6f0116275c1f780b50401007633d8183003a186c08f401d830600cc00e86b10d5e02444538095163102460c180330286074413380ab0122248c30b8277199a09ec3f986b3121e08fc343815111ea201c1c4426588de19ec34389b31cba335430040918286074413d8183003a024435886af0cf61a1c36a83890d3a1b1404a8011038206b409541d1830600cc048826503a224a2132c1830066099446e81830122031400e86c50d5e1ac408bc1d9022d02ae0c1801d02861ac435786830c3202ac2f78011007109961328183003a2c840a1823f04d6060636a867b03b20602135c6b3121e0d442b780ff108509960c1801d1642076466940ab8306007434180aa8307060c06bc00f125d003600680d6816f003405b401b801a006a022c00d0089098e006899680e700340394139801a04e2100c00d0401096e0068cc884a70034507424f801a1c2a123c00d0f2d09060068a9883eb00345bf4183894e007404ac173012905de62184f709721ab20adc221014905461ab83f3051a315a00ec6af0d62050c2f6864f002200240098091101a00743f98151194e2d3c0614151828619ec35886af0c9e002400986510d720dcc13e8d9d1995050e04886b10d5e1acc33d8683123605441a8815b02ee07d406282410c9e194400880130012050c58c8c650306092419585f30c321f1c121818183023142121c0ff0e820e02120c09102a205dc06286b10d5e1a0c2fa85f10d8a186426383e0818b1b5406241f582ee003c04886b10d5e1a0c4068e11143105de0ad86b10d06332c25385f50be2114c313415b8d6219ec341815b02ee332c25385f5098e078e0b986c482ef1b546ce415b801e1ac4357868302ed0546007867b0d0e0544544815a82ef24bc635861b1629056e5138d9d11dd054600780910d621abc33d8683168a289c4748ca718da23bc4508e470bea17c4441844108a6180c471869d0a7606b4431805b01f213dc237817682871ac435786b30d0600440098009187e060c1e785f50ca23192097c0a917b9024635886af0d0e1a0c22e8091028617d4327800f18d604bc1c38ca682871abc358845d0d0a050c0f1858d0a5205440ad82670226029a0adc09111de003c097892e82a3078c2c6815102b617b434b86c483c71abc358845d0286056c2f680910cf61a1c0088013001e1fcc0978c6d03c61b142eb83890a3e1a720f1c6d5094d056e35786b108ba19ec34185ef0d721a6c66541438d621abc3428035001216342944117801e31aa048c6af0d6211743428683022e17bc2f98add0c9e1aec13880110a52329c0a180908253068c09441178d5e1ac422e86850d06045c2fa864f0d760044004852902862d0465380918252068c04841178c361abc358845d0d0607d41398261056209c408b85d70285045e35785d7047e1abc358845d0d0a14a407486b30cf61a1c477891b10f61fec46a809101b60f4c1d48117120d050e0dc8150825f02440f1812e81231abc358845d0d06056c12182470d5e1ac422e8685053614a408c83730482050c048815b01d21acc11f85ed0d8a246c45c887b1cae099407d83cf06561d041c142418482091e0ad889a84831abc358845d0d0a0a6c294868302b60904121cccb0be909061308e56825f0dcc285812e83c7068c1b9814d0d5e1ac422e8685036205cc29489d10c9e1b12048c15b012225620adc1b102b5074635886af101a193c4ba81d91641066636a8181835a1a72097c6af0cf604bc36a89b90332056e0d08150825f1abc358845d025e050e35886af0d0617bc2f9864f0ca2004c6f4412f8d5e175c35886af0cf604bc32786b9101a31440a889b902b504be36286d50c4e25d40a8854d10f503d600788c281330834023409783fa0884005400d801a25b204ac1d90d8900364b4800f124a05cc00688e5012a21c40d68a4d0416288434e86a1086210ac340867b03a20c541c38123025e0adc3268346812b24940b9800d11ca126424b84930132025c04a80f50a7604940d0894f12ba050c0c088af182633a207ac00d11ca24940b984db09b21a74340867b07121b04074856f0362257429f8d2e81ab07a436080d503c603d20f4c21f03d203d42d3412f8d823a4410f812e847b02440a9c1b10d81035e1e980d682831b540a940cd8c820332048c141012108e60d88c0680171714005422f8b86002a113c5c10015088e2e3800a843b087400542218442002a106c20d0015087e2bc800a843715dc00542198b5e) (ReplayFast.packedGroup 6 0x6660b9815281fb18345e840f5851a2e6203cc01d13da315202ac1a10d39000e46a88d701ea1044001812311ae03d400186af0d620254632400391aa015409288c908de068446788d70c72000c00e88d315f626d45b140038c72235402a81a1119e13dc09288c901ea069400180fd117e32dc301819911a6172c03c8b8c8333235407a88d7034a066207ec63911aa01540d088cf024a232429d88d701ea0694001813b04520664469405591aa235c07a81a5000623144148a21117e070c33d813b03a618e40ed88d30b960874467853f0452232451782890c06227c59c828d023a1f7c3eb8d410e761dac07e835900aa096c1cc421d91ae235407a81e1834a054a0edc0f511aa235c0d281c30cf6074c0ccc26b0331074e46b88d51cca03d20e1c0f5049a23520ccc64916a1064609d822880f3348c0748ab31179000e03c886111aa06b446b8191119e000c44f800f1186082c51086a1117e180c146819911a61864464846f0f121804089c1310fba071c0be87b90192044c6da419990c2082c2ed862501aa10c421581e103850646430807911ae23544dc80fb8cf6054a03cc0fb11ad000e46a80790c36234c30f88c9001e230c10581a50322233c00188bf0b9607ec46083570d5213dc1ce4191834a06b44dc867f0cf6235c03dc1b10a2d01e646a81ad0d42069407a404580f601e41ab804482f322e44fd8a57193a076c1c7416585961c443ba8ac6828b22e40a280d6813305cc0b28099085d05961108173085d051e23786d11032205c3dc87bf0a6619cc07840d18a82182c23780cb01a105160b889828227167400540a38c9e1924008409d83b201be10f801080bb0d4410e402b841606e40bf40258daa256a001c0250d22066401280030056256a01cc6d50d39000e348800300de187c55a81910aae012c5274025805625640128211007204640894039804a0a74001809d193a23bc768897f0b9625d427b80391d92097446a8e450f9201741fe81cf1235017601280391d9205144f54039804a084401581d312b1009614e8003013a32744778ed112fe172c11f889b004a246c01c897509ee041403481cf0ea900e614e8003013a327447783511da225fc285803901d2017412e821d11a900e601589590416044a012c09d0056256400180a300721fec0a380350a9a00946d88e4e828f000c04e83fd053a3274015895900de2f1c0a28a61045605d20a2c20b0471028e1b483fd0006027411a8af313d502760158959028a298411580c080d30d44051402b813a000c015823f02f204c429d81451da225fc03481b912e902760d6802a80d311bc2cd8e35192500ae015820b028d00ae0bc814508e6000c11f802b00d20ae40b280a5153a35e43fd809d04c219fc4bf8e2d1cfa25d20a3c17f02f2051c1128239073e0e841608003006a05e40a28473046609360d2869c84671fec130862082f32984115817902fa000c530822b04660e8c1568426846706b40dc897509ee000c530822b02f205d442a89470a7603a411f83dd014a0ff4058891b0d4a25fc138826d04c223bc46a8ecb06a20f3c44d83810eaa1d743b687ad1b9a00320bcc003055e01a405283a2808b01ac02240c180de28cc0be40038182020400140c183760302040c1a5046500961158081004a05e211cc147044a109a119c1731305017602e8974843b0f3c71941fd8a563984064817e83c308740fe800a83bb1acc11c86c082b3293443f8a570fce09bc0ac41d394662f820ddc33d045506be51d88a510ce295c6a2411380de15340bf40a78226049c053417182e6000c13b820d044a10a20afc8d9070a22120a1c1a50285040e081844f057e0eea0abc20d0442069c024804705aa2f8c1de85650b31015602a81ae82a306c435e40cb9366355c0b88bb90c0101c60388151019621d45268ac31005032e0ab88b30c1a032c480828d03c2233c19581bb122a28ec11f82a302be1cea0ddc0cb1202055c459828d03c2233c19581bb12a604f439d89ad1d6d06ee4ba80710c3209e20abc97500e20a24609415194aa01c2065c975144206b40388d9f1566295401b40b3843e07644064071816607844ba8151070e26a41c48035019604ac13f8233119e22cc19589730c8201c461c8900819707844ba800f125225dc0598157019605441c48387135200d40e9867b0d2206ec60041c3862a0d1a0a8c0cb07ba02cc4598973069a0d8448081e1119e0cac126851a8197055c48a8973016622cc30981e1119e0cac32086a901960d8448083f313f9032e4bb800f125210a40f080b30856032c1a3831302ae24544b988b30c26233c195824d070e0e244d48035037619ec5aa8151120106ee36081c3041604aa0abc00f125225dc4ba81e106c6121435981dd1d221b8c32c40b3801e24a4059891503ba0572059c00f12523acc4ba897304b202cc190842907ba0784467832f02ae22543028641109224ec13b890106ae06ec3e485e50512254c2258b65001a1dd43ef41bb8dfa21d2059c6a903c2233c0ab889507a6181432080b30cca1fb43fb87ef13ea1d4c3e582ef05e606ec16582c700f209f2059c60503c2233c32080b30fee198a144c61f04f3049435040b38d5207844678157112a0f4c320875305de0bcc16582c7096e02cc13c89f504fb212449d826707ba1ab436842798c0a19043f6866284b3))))) (q (q (q (ReplayFast.packedGroup 6 0xff47414049839605741a2804881b30d7c0c280eb09fe03643dd853683ff06b40058227098613c2079c0f3000506ee0dd81ca83f70c0400141f5827621720bfc90b0c6a394408b40db82fa036c0bf4019851a2ce412887df0ebe1dac3a2801916f902de03888e88033006405b41f38f7e2ce20e2c62d0a6502960528428830321ec0c0800f10d10606041818103e621e20c0c083030207140018b211da61b020e2c181038a068443a812510de020c360868718a207d44318389070e03a411f813683eb095c09b80e9020a21747238197163506060e281a110ea0494437844709ee14ec041856f030214344ed8208838b020c0e286c10cf600e20e2c08303e621e45108865038206c40e2818110ba21d473489db000607d443180390d020e244db80e910be1a94144886e83eb0d3c6fc82571c8a0f6c4d141f3838639440e241d1836214920e2c21f03b23b3a0caca53000506264c0861b1175025e519809682ef183414382a482df087c7664157801e24b20a0c21f03b23122098c61712a5030e52a8a4d1dee030c1c741278656092407e828d1ced046e0b6895a81e70074522405392b603cc03386030daa0a344ad801d189e246c77a8bed0c720cac02940f38daa007403c87a10d7e295447d890f0bda0e1c1c783670f8e046c630886e81e309b400140d3821621a203fc1a50ade03c407980710b2e065c0ab80d3041a088411d82030432243c0d3869d08521a0418d8387168e0e243548be3047e09a413a80e902de11ac047848b060a18e4093886510f221bc27b835700fd049e48485011a3e1d8a079c0f1032e03c4079842913f6294c09881270a3e029c057869d04421a040e8808f168e195c182413187121a0402a40f3841a069a078c1ff01e207cc4848c61121d03c62158431034e07bc19f81f315f2064406f886503e6064457c8431067e10ac0d381ef01be243c627885e81bf06b40be81c70016121c35040d3834a288410c81fe8173173c2ca40b580ce23ba058c35707e62b1a033c19500ce07ec4764067816a218c0ca800f11ba069403388e90342288446c8a1f04b5019e47880b510c606542a1860b001e237446f882d08de13dc03388a100b6269446c86911c96236c35480b9188203cc0a381c50f6e0fdc3c687bf01be120430080f1036612cc2748449050e02c433a8253049e1b846dc818901b102e60ca80b510c6019c45089a511b21a4400788dd1c96236c02d846f0a86182c46f882d0b3e168c05c80b10c021f5c3ee87bf0f1e037c24084b309d2110422487d901a6205c60440d3816a218c09a882d048204c4354869111be0f741fa83a704a6034c345836d06d6165431c87eb1db2000a09cc1ff0005034e12982cd027102c609888df05060a1c14583a907460db41b580a50fd602c400b81388173016c23785430c16355c2cd87890f0e1edc14580df09021efc25984e91575019e0ca846f016a218c2a1860b001e23740d2847311be20b46cf861b1b3a236433e8c7702761ecc3db87b50f12266c3c687bf102a0a0c1478291047203c40d980671bf6236c336826107e61fac36880d30b3e05dc0fa80b8816b0654305800f11ba06942398259035a082c3508a210c36236423788a1051a03f43ee88f10f72050447487891b6a04c42ce817d016a071a0a0c1b10281096e4d288a08473003c46e81a5032a3bd40f3821f0382329c44188ed01f20f7a0cac8e3024a06520fdc23903f509660d68258847323c412d81ad0342218c474823903823714441423984b6068447481ad10c608e44788c8501d203e44418197039a1b0436284d119a5096e2ed825884131eac4d08afa83db027c10481ed038d09664788239032a003c46e80390cfe19ec476847313b62d9403d87d7190623a211cc00f144d06560ca81fb801e23720bbc5a30a7e05dc6dc824e832b28940fd88d911c623c411c86a9032a246a11cc6a10c3e228430c88ed11e22ce43ec88150fbe1dac146819511b60fcc280839b0da2218c098859d041605f4243800a832b1a7433d86811dea079c74880d5043e31b404b8194842f198c365832107ba10a20fdc691007223c20c8c42b08622f540f58315008d061e105817308550466480811900221bb46a9809082b3069402a40e181c2056444e4111853a295c088415991360a7436a8a57022201c40ac86c50d7e07645474159853a056442e86d5113218e41448171111e2214099c5430321038644d88991106227409983510d52172c36a8b650fae1f2c38a8e4509ee000c44a80e102c719ec02a41338daa0a24447411193f609bc4f987e681c31b04734829a80d70a7409986d50289017e1e986a91bda01ac0c340278ebe1f2c5f840118022000c01388b3125225d4708805f000625cc07088e902c61d6c582890f0382079a070c0710daa25d2013c9751252384410b8071004e24044748915069e0f3c455897300bf00740e187a30d7e15fc0704013828a241a008c0110026017c50140138b220074009805f810624ba009c021034224ba008c591034605cc0cb819903ba1a1435786b100be004c00881bd001206843fd405f8b221b145a488e109a208bc088805f039106ee0dd81fa846705cc0d886af0d8108960b9823c843b070436041db8a522384233838c8043054c36286850d5e3c1429140198032008415341d38892098a0e1c01d0d81) (ReplayFast.packedGroup 6 0xee105842b0862035418a812f012e011a015c28f022605bc360400b834a082c34881ff0016027c0648d72800b00ac0078083000a055c01bc01d024500160158083002a082c51080050376287c48d8957120a1aa41f9853d028e16740ff8bd50dbd00161058a2f0106189407980370076052c06d8005014602840638bd5013100ee05481eb025e026201bc20b038e05f406384308057005400789311302256c30581a5041628843508a1f12120624237828d0109005601d801500a611cc01d854f006e0a74007808d005624c2046c0b70bb6014c239803b021a02344dc410d8cf6043205bc05308e600ec2a78037053a00ac08c40538076153c01b80b70232014c4ad89810c32069435040538a9e1b5451780391b46180c33d81310c32014c47d4131920a049c14786c11d2215f47664127851a047c02c873d13222efa08cc00f1262063c0ab40e3960e0f141de81eb01c502de007814d006e00ec05b8119126223d40418da2823300dc01d854f023224240d28a20823309442a7800f0daa00e46d1867f0cf604644ed802d1b1a1f4c3af8127123601a407481d0824f1b7411840b78b960d3c6a0803f003100ee01b800f029a21244bb8e11125202dc01d847314b6155c30c8a2112e60064480403b801e38444bb80370262254c05b829d08de06b40c18a210c4a240409380f2806f003c01b89771c2224a4459803b12a606b41058a1f12e62d943eb87cb0286055612d8430806f003c2a780371262229c0c7803b02aa04362a780831b5201ea01bc015006e22ec0868151834a096c1058430806f153c01b803882370f6c455410d834a22ec0ef8aa90236062200ac01500cd01d6554895a805706944dc867f1b461a84105862515ae00ac086807502fa052c04f81ed03fd01d603a809f0192088c005821b0b4d00ae105802b0a4a01d410d809f0192169c0054143816e287c7228972823f0f541ed8011802200b206ec0dd045d04760cb802c8227076414f40fd803a3a42072c87d18ba2472067c91b04a2033a016c02d1135026e0b9815080f304e4115840304d610a2016c00f1112039444e802d112a015401bc67b033100b644e800f111200b443f860d01ca00dc0d6820b007228bc510867b110a0a3403c88990c32223c78880858f12044c07e4079851a360c4ed87d7136e1f2c0018c6900cd00de44e800f111200b443f80790d22221401b81f5051a0494042811d145e019c39d86190006026c44c407990ba2274007888901ca00b443f869b0d3a04944478625006e03cc03c8e4b0656019c4878249079e04461a8824281cb30d444e40e1835a0932042c89d005a21fc146800f1112217436a80e111320214079889503ea092463e40e18daa11cc016887f03de08f444a402d823e00b444c80e1110e022c32081a50512223c5b287d70f96039457d806702222252045c25b028500b6045811f000f186c0d282891b3a32bc50f867d03422db460a80070059022e045811f801e2222045c27100ce03c430d88210822098448783cf113a28bc08f8691110a06b40d0885d01162252130c26104e61f9c078800f11122274051c4850526028a044c08910210a1e01e88ba82f705ec408425f8f6231da045c0ff011508de10c86c0841f000c0334005800a01d406d40198c1200620f7c6090326207400c419f835a39f20c9c251046d048e3608e911ca2087c63540ed80061fea032cd8d0d4e1f2419089f518e500960128922807b2424076887c806f223c107885c80070a840c980370722019434e8681070e0614001803d041608c42158191086209fc0d381ef01bd000e15080650d3a19ec33f8193032a0664001819e807b01940c982a10d3a1a041c48387006a19ec350819500e200f443e869308d100f614786c11d22057410f803c813b13dc3ce4065834206b4092803704be048c1508037024a06b412f819512b60a3c03287c7050e087c0ec800880cb0a840c9828f035a0684612809d00c9097e0ca838f0712080c1b3825f0ffa26943e34037854200dc34e8a210cf6242436082959d220a3c10f8c9e806f068409281ad006e23ec0918389071e080c1a4403795660a5401b41938542003c0c941238542003c0918193854a24c2091c2a10246064c14c88ba83270614133825b086208ec573819285330a841478c6300ca087c0ec8b18851f1abc14c4065850e2c84360812b047209a40324123824606760c0887c82470a7401b853b054201c4074800f06e6016c0ce86810d0e0d8c34d891b186e057c34986c10246087c048419d854201c4074828f070e08fc30789a5120a172c223819c806f065401b42a59012045c357826902450a860078c4480ff10c45ea831504a5000e03f800280430ba4010414985d20522008c2e9002102460488002853f377c00141438286000a097c2e9025d08c6118800285372f64001405785d2015a14cce6900050a5e17489a881cf039c0014295959a000a149c2e909590a464c78002851f2d1c001428b85d23332143c96b0005069e0d3800285072f7c001427f95f2000a13ec72f000509de524800284eb0b5c001426f85a6000a136c2f7000509ae19d800284d31934001425d85d2196212dc33f00050966174827e84a70ba41a3424f860a000a11cc65500050876181800284130c24001420384ea000a0c2c269000505760b9821c81d7)) (q (ReplayFast.packedGroup 6 0x1d742b88573039e1eb412084490eb1006e4bf802b00de21e40478411006a23b404e811f001601ac2b7890501fe006a047c8b7005625fc195806f10f200d44768bc1011e02844828a210d2206840928e4b12e6255c0888918814322dc015897f065601bc01a88ed1782034c01a88ed069e22dc38b8ead1ac501661468058811f25fc0478411006a23b4015809d023e05241ed800b0d66142c2b780a11d9a18c40fc80e3120a02a443c87170037006c4de40a98166072c215831504a6031c0ba80bd0152030474e80ae8057023c14782391d9a1ac401540a581aa1b12047cd49011e0254766408f8d621afa02bc6b30c6a015c77a40398272056c01c4035806a25fa043c139019202dc0d380a4807310a4215826b047500d64c0808f125a1b54001800501a600d405d811d01aa1b0431a8687169e021c15b8386806b023c49686d50006034c038800510f214fc07c80db07ba00e401a828902e2255c4828c770f661ed44cd88151a4a15bc78f4039811e24b406d83dd0daa1a043438363169a00e436086bf1232180c10c863908620c8466240db80061b54069800504ce10ac01a86810d0e08dc01c40d383620684010408f8822055a018c24f043a00c404740d192fe18444ac4037834200da065c00513050316343868503b502ee08e8430813b246c1e780b4806b0e1c1c48297006a0362041c0a10d89002e0f3800a809b087c31a404b801624c201bc21b14a1007e2a08bb28017002c100808301f6002c100808300a9002e00580371259002e026809d114e012c46e825101fe002c498850b018a245c485835106fe1d743d6864101fe02ec4de400b8096237404e88a704a2142c49880c518d203fc3e9875f06fe0d4448586350016007c06a409d809a00dc496809d1246012c46e80ff190902ee2b78808813b049401b892d009623740028aa310d223d407f834f013a02ec1d7804b11ba03fc065801b137a15bc12589308197012c46e850b018a24c205dc04b11ba095c0b3837e813b172c485804b11ba0d3c35483f3013900de4988083006d01360028868809702ec02588a703360a22025c19b0c1a000c14580bb024a034c51088f5051a30ec4968619164e012c0b0873b0fda0a8c154823f009a29fc4ee8490810b190457d87d10f1e111c305854308de3214042814f090102ee49180d30006034447a80bb125a190409940bb8196142c30d8271017503460658923000623cc056892c8197229c06d892308de034c02d80030516182c2a1891f107213f406880cb0882111c22184490e761fb449686630c7218f4498801d01061af40bf811701aa395404c823f02ee098a06dc923025a034a042c641010903660d1812a811f068c047402d839200b206ac1c100590326102802c818306fc01640bd822a00b205bc215005902ce108802c8153042401640a7821e00b2050c593005901161e98044813f1aac0b2402183860082015c1730055026609a80d8803714fc00d4097845a1fd2046c50b03b9021629e822880f31acc0a94041843e010203ac0a711c101060b98c7e807f00fc0208b99106101be002897e802303dc07f801080cb03dc00f4053839a00b2024c3570e69011e14d8a4d032a03b2017cd87126e084a014c2031ab600a4017827704b62c340fd403b82762402011c0f90ac500660d880b2802f24242dd88ba801b22e400a88bb0daa003452a88b706ca0e1c11f803b12361aa4001801900c90036002885f1176003436a80231166000c0238259002e00d407c8389005a1a1c0ae4047856a339c72880fd00dd005e11f80231166000c45b8259026e00d44568389024a34da006c8bb070e31541c7834d0d020d9c4518b4d0fc6005c090802d0076246c001860307e61b543548019104a22a4023800d0ee61dbc3ed8813042d011e3018003065e27f201dc0031a5628ec01a803b0fc6096405188ba807728ec6958363000a008c64c8235007622ec31a86b317c900ee36a88ba804722ec00788a70daa058c00781e1114d006631c8641117622dc00e80bd0d7d005600788a6801720240ec821f19ae06ac35f40058032003c0a681ad010600ec00280670006034c07081871442082c21880d503220c545ea800b0182094a002c03b1236006404181ad000a00540238049038200b408283d10046082c03c843103d209fc0c8825b01bd012600a8005003200ec48d80470106003c02488088047003c34e86910d4a23d449180231552229a024c083035a082c06a8226808f172c72287c909ee073a01dc01901060014007814d075e245c02380530f921f4c3e889b30ebe1eb45b18635000a01240338257010606b400a800f0ade0704016810507b60e0433b834f0d3a143c289869108ea23d447d81bb007501263598083035a003c0a680d301c21b04024803b03d2002a029c6050b96363411f8257194a06bc03340478106079477a821f046206aa00cc015000a011c033800f035a014c49881a50d4201d445d820b10b2176c0a6862508e6006409c890880eb003c498805302a10006315800080a7003c49881ad034a001400a804700ce095c320869d0d2224244db819f00ea22ea023c00f029a000c0698641035a06945108909136e22ec5548d0112b500160d68005008e055c00780150a1624c430c810b11ba031451c4047800a069451c82890c3226045a9867b0056) (ReplayFast.packedGroup 6 0x6435f40558b3a37aa029c01d1d2101361ed8d6c809305cc00e80d50d8100c60b980308027004c1c74039803a0662003c2491a9d00060038000806b028c000403381e20002018c0f3000100be06180008057287c00040299ca2000200ec01d0001009e056800080433c34000401b94aa000200ccccb0001005e6cf8000802b1924000401384f60002007c2710001002e30c8001802e00540078035000225d40d28977175a0a3c00c400180160014000400b802e003c01a898302e6002c14781408017003c01a8173002e31ea000c017001e00d4000819d0016004c0d280870166035405286c10d620242009c017001e00d400180ff0036004c4c1802704a205cc052891b0c720d44568400b833a005c00780350006000408e801b001606940aa8193004222ea005c017001e00d4000898302e6035463d4001801e00d400b80010052009c0d2802b1212002c35982948057069401c40279306241c0b986b3004e0ff40fc823b085a0a0c136814103c500a600d819d002e003c01a80030002064c0078035002e00a4015808b117601bc10f800a8057005c00780351306039c0b9804c8053003c01a80170052022c24288ba8053003c01a898302e63bd2000c91b0052006c0078035002e067400180cf0eaa1d743ad86f70f5a26846348017001e00d4001801b1b360f441b980f9053a18e4015817303c60254306856f043e040c000802f02720a3c64f402f801e00d400b81f1041a08ec11081b7034e00c403b826f04ea0824004828080030d4435482eb0eda26b41e88017005e2bdc0778b8701620a14000402b801e00d44c1895b034a1a4c13c4003816a000c4c18173051e050463d40298036003c01a8017033a03e401483d1199e1d743d68033020e005c007802b006900ce07c88bb130604fc1ef895a80570f440c681e304d208e40b980391d3500a605a8003130605cc1478028804f1acc13e40158096012400b8033041e005c0198025004e067400a802b0035009e48481b1120e24240d28b211a9a024200ac027002a009c00b88bb02e606c46a6806f0d89012600280170065009e0258027002e04fc019c0491305009e013800501ae009c00280170416260c0b98154804f003c00b8035004e00cc024c173033219ec02a806c8067005c019891b0036256c48483f300c60392019c08b130600b60b98078804f0514012c69102b1008614780530d6201bc0418b18803f00944ac4017818e0084006800f006a007c00b81a5004e068402a86810cfe19ec04b807b0369009e00d801f004200140ce8033010a007c0108033003600340078035034a172c002819d002e256c41f8933004e02bc27b80db01f205c41ee805711f6246c354835700921fe43b880b900bd008605a801f001e00d401081a501a6006c12b80170c8201744ad4021802e02d400d8021005a25dc02d895a805b003c01a80170036009c016816d003501760b58d8c805b22b44a988fb020a01ac02e891a8043006c05a8257003e005c3208021005a25dc02dc0cd0f9226cc5b2801a805b006c1a7811b004f007c0078035034a047406a80a503ce1b04357802d04b900861a7895b12a600140c08d8d01fe29ca00fc09f002e256400780351306007c0b981b1004e08cc03c86c10d8a008412e891b0d0e1a1433d80c50a7606e403a80e910f6016c61b890700c23152013c00f006a027c4c1808d036205cc00f829d002e02dc0ce81b90041007e04f89830a16005c4ac80d1001e00d400d86411172004c0bc80b504ae047c1a7808d018221ec07b837b004e1d743ad8723134217942f086730a8204ec00f84770a6d03060d8800f006a05cc1a7850b023e082c0dc81bb0446089c48d859d01820e0407481fc81831d544fa81d6811b05cc285811d014a030404684a7005b2d24016407f82e601fc02b8186813f006c00b895911e625d200bc0c7013e005c0078035027e089445d4017818e005a019c03300e1005e04f8017001e00d400d81a5027e049400688b3016a288412b83db1c8a041445187d3069e2aba03fc173041601fc0c3409f818e027c0bc8013016a005c1ed834f1156006a04fc8b91306003c01a897501920dcc0c5817304ce0f7402b891b002e0f4c00983570d5203e442a8947003619042e5809f09ee14fc02487f90ee2017e227844d00bd03264ba8013002e006c05a825707b60d3c0828168802f003c01a801b0192069409f812501ba22ec00b8a211876057a00bc125001e00d409f801b11760cac0078035034a1904510801681bb04940d2811d01aa029411186c103aa1abc12e40c9801e00d408e898302e6035405286c10c6a129c0ea802d89a200b2063c6dd003500a6001800d030a0a4451d802919f500ae01581f30ecd030615986c0817b02e43ec81b2817721bc47d80f71a9501be11c806e80a71afc26686c0805b035402980dd005902de45c80b501562562059c087121102be29f854112a5009e3dd80270f65023e10f8b1880df09a458c404b801e00d6025892e805704ec07a401b9302055c00d86d512fd006e00d802b00de21e4047897f006a23b4144895701a625cc0bd8171120901f62b9807d088612e427387a9097d02a627b8d2f038a15c42b9824080471504237809909ee1d543ae86f1039e1eb405c85d100461d6425c81d281431504237809906a213dc61189d50eaa))) (q (q (ReplayFast.packedGroup 4 0x1241ed84110022000411f83830eaa097c016c03b00bd0056027806100ce00c4003804901560694029801d034206c404d802d0056005448788a3037a1aa41f980370a061974094854100aa051a003c60b00c20694033800b00660a74003873b0e7a264401e8691004a28844bb853b00c60994075403380c20694033800b1176000400b802b047e242429d81a112ee04ec07f805d0eaa2dea018c19d00c200cc03280690062069400589770d2622ec657803c806700cc000406580c2069408e8155010e0192034c061034a0684015802500cb00c402cc00b050d013e03081a500ce002c4378933107e01a4035895301fe01643488caf002e288430188ad0a760cac124895b09ee012472583db00ca243c3aa875b0de20d4404980b9017e073c37a8bc90ae215cc2fc804f0132098a02cc06100ce002c437806900d6254c0d288fb12b601241ed80bb0eaa1d6c37a806d03520164456406d8f6226b40308067069e00ac29d813b1162022427b859b17321b1c103406b80c2002c0d280670a1600940d088fb005606a4456812712b501a6005803112b5018e033890f013a333a030c0191305017e72e895280bb39744ad405b83ee2c42021c10104aa01a2005c00b0032260c005c00b034a09e2013c0270085015e1b380a7071100660b9801d0082) (ReplayFast.packedGroup 3 0x6003800d001e00040304007800e00140304007833a00c4027860b00c206940338411000e012400883db015600540128017144222cc41288a9005614ec487846f09ee0d443548023013202f41c08043048a02a4372859f048e190c03e4015802a013c03080670062001c02480ab0822004401088b3114620944548543009a0d3c3aa875d0eb626b43b6872300b600ac48783f300e6011412a80510dd100ae0d2805303ce00a40474021802a01840338031009e001c02483db082200440d2800b000200ac11f853b07061d544d6803f005a00cc01080350142243a019c00b002a01840278031000e0694015853b00ce)) (q (ReplayFast.packedGroup 2 0x4a000c00101960004001829d000e01fc0234003829a001c1b9800503150006000890712121b5400e80291d22010464f4001800e0dcc000829d051a0674001832b001604f439d89ad0a02246c1b18059003a0064024817300a606640208035071200a400480d88017002c208895b003e014c020802908f5) (q (ReplayFast.packedGroup 1 0x1c0008005005d00060ce8001000e002404080710006009c00c40038102000400189830d2632ba004c001004a00e44c14003800e006c02b87ff08d2) (ReplayFast.packedGroup 0 0x96)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h43 h48 h51 h56 h58 h60 h62 h63 h64 h92 h94 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3840,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z782 u48 48),Z1582,(R (R (R u51 Z2619 51) u55 55) u59 59)⟩,⟨⟨(R Z270 u5 5),Z3961,(R Z270 u5 5),(R Z270 u5 5)⟩,Z914,Z1842,(R u121 Z2938 121)⟩,⟨⟨Z457,Z4041,Z457,Z457⟩,(R Z1123 u94 94),(R u57 Z2083 57),Z3353⟩,⟨⟨Z599,(R Z4156 u62 62),Z599,Z599⟩,(R Z1313 u58 58),Z2366,Z3618⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3897,(R u1 Z43 1),(R u1 Z43 1)⟩,Z804,(R (R Z1631 u28 28) u64 64),(R (R Z2694 u115 115) u120 120)⟩,⟨⟨(R u71 Z321 71),Z3981,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z991 u28 28),(R u101 Z1891 101),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z483,Z4066,Z483,Z483⟩,Z1182,Z2158,Z3436⟩,⟨(R Z651 u69 69),Z1386,(R u43 Z2395 43),Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3916,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z865,Z1712,(R u56 Z2766 56)⟩,⟨⟨(R u71 Z361 71),Z4001,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1021 u92 92),(R u101 Z1932 101),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z514,(R Z4090 u48 48),Z514,Z514⟩,Z1220,(R u43 Z2232 43),Z3512⟩,⟨Z687,(R Z1496 u94 94),Z2484,Z3745⟩⟩,⟨⟨⟨Z178,Z3941,Z178,Z178⟩,Z894,Z1758,(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4021,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1064,(R u101 (R u71 Z1999 71) 101),Z3319⟩,⟨⟨(R Z572 u28 28),(R Z4118 u48 48),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u121 Z1265 121),(R u37 Z2291 37),Z3572⟩,⟨(R u71 Z739 71),Z1555,(R Z2563 u58 58),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,Z790,Z1591,(R u51 Z2651 51)⟩,⟨⟨Z290,Z3965,Z290,Z290⟩,Z922,Z1865,(R u121 Z2942 121)⟩,⟨⟨Z467,(R Z4048 u62 62),Z467,Z467⟩,(R Z1128 u94 94),(R Z2112 u107 107),Z3382⟩,⟨Z618,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2370,Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3901,(R u65 Z63 65),(R u65 Z63 65)⟩,Z811,(R (R Z1654 u92 92) u94 94),Z2700⟩,⟨⟨(R u71 Z330 71),Z3985,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z995 u28 28),(R u101 Z1898 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z487,Z4070,Z487,Z487⟩,Z1194,(R Z2168 u122 122),Z3445⟩,⟨Z656,(R Z1391 u92 92),Z2465,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3921,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z875,Z1727,Z2784⟩,⟨⟨(R u71 Z367 71),Z4005,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1028,(R u101 Z1937 101),(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64)⟩,⟨⟨(R Z541 u107 107),(R Z4098 u60 60),(R Z541 u107 107),(R Z541 u107 107)⟩,(R Z1232 u120 120),Z2262,Z3524⟩,⟨(R Z702 u94 94),Z1501,Z2488,Z3775⟩⟩,⟨⟨⟨Z184,Z3945,Z184,Z184⟩,Z901,Z1762,(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨Z440,Z4025,Z440,Z440⟩,Z1076,(R u56 Z2030 56),Z3325⟩,⟨⟨Z577,(R Z4126 u60 60),Z577,Z577⟩,(R u121 Z1274 121),(R u101 Z2317 101),Z3578⟩,⟨(R u71 Z746 71),(R u63 Z1560 63),Z2570,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,Z796,Z1606,(R u56 Z2659 56)⟩,⟨⟨(R Z296 u69 69),Z3969,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u51 Z935 51),Z1869,(R u121 Z3029 121)⟩,⟨⟨Z473,Z4054,Z473,Z473⟩,(R u71 Z1158 71),(R Z2141 u58 58),Z3397⟩,⟨Z628,Z1341,Z2374,Z3660⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3905,(R u65 Z67 65),(R u65 Z67 65)⟩,Z833,(R (R Z1658 u92 92) u94 94),(R u101 Z2736 101)⟩,⟨⟨Z334,Z3989,Z334,Z334⟩,Z1000,Z1905,(R u121 Z3137 121)⟩,⟨⟨Z493,(R Z4077 u62 62),Z493,Z493⟩,Z1199,(R u43 Z2188 43),Z3458⟩,⟨Z673,Z1461,Z2475,Z3716⟩⟩,⟨⟨⟨Z156,Z3927,Z156,Z156⟩,Z879,Z1749,Z2797⟩,⟨⟨Z386,(R Z4010 u48 48),Z386,Z386⟩,(R Z1049 u5 5),(R u101 Z1941 101),(R u63 (R (R Z3237 u55 55) u59 59) 63)⟩,⟨⟨Z551,Z4104,Z551,Z551⟩,(R u57 Z1242 57),Z2266,Z3531⟩,⟨(R u7 Z713 7),Z1506,(R u57 (R u51 Z2503 51) 57),Z3782⟩⟩,⟨⟨⟨Z188,Z3949,Z188,Z188⟩,Z905,(R (R Z1817 u107 107) u115 115),(R u57 Z2925 57)⟩,⟨⟨Z446,(R Z4032 u62 62),Z446,Z446⟩,Z1100,(R Z2060 u120 120),Z3333⟩,⟨⟨Z587,(R Z4133 u48 48),Z587,Z587⟩,(R u121 Z1280 121),Z2336,Z3593⟩,⟨Z758,Z1565,(R Z2589 u122 122),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,Z800,(R Z1627 u28 28),Z2687⟩,⟨⟨(R u7 Z316 7),Z3974,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z966 u115 115),(R u37 Z1880 37),(R Z3099 u122 122)⟩,⟨⟨Z479,Z4059,Z479,Z479⟩,(R u71 Z1167 71),Z2148,Z3430⟩,⟨Z637,(R (R Z1366 u28 28) u59 59),Z2380,Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3909,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z849 65),(R u101 (R u65 Z1692 65) 101),Z2753⟩,⟨⟨(R u7 Z341 7),(R Z3996 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1012,(R u37 Z1910 37),Z3186⟩,⟨⟨(R u43 Z500 43),Z4084,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1209,(R (R u43 Z2195 43) u59 59),Z3501⟩,⟨Z679,Z1487,Z2480,Z3722⟩⟩,⟨⟨⟨Z160,(R Z3935 u62 62),Z160,Z160⟩,Z883,Z1753,(R Z2802 u120 120)⟩,⟨⟨Z410,Z4017,Z410,Z410⟩,Z1054,(R u37 (R u7 Z1971 7) 37),Z3309⟩,⟨⟨Z568,(R Z4111 u60 60),Z568,Z568⟩,(R u57 Z1250 57),(R Z2271 u107 107),Z3566⟩,⟨(R u7 Z722 7),Z1514,(R Z2537 u115 115),Z3787⟩⟩,⟨⟨⟨Z261,Z3954,Z261,Z261⟩,Z909,Z1825,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z453,Z4037,Z453,Z453⟩,Z1109,(R u57 Z2070 57),Z3338⟩,⟨⟨(R Z595 u92 92),(R Z4147 u48 48),(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1309 u28 28),Z2358,Z3614⟩,⟨Z770,(R u63 Z1571 63),(R u51 Z2610 51),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3841,(R u65 Z19 65),(R u65 Z19 65)⟩,Z785,Z1584,Z2647⟩,⟨⟨Z284,Z3962,Z284,Z284⟩,Z917,Z1843,(R u121 Z2939 121)⟩,⟨⟨Z458,(R Z4043 u48 48),Z458,Z458⟩,(R Z1124 u94 94),(R u121 Z2096 121),Z3359⟩,⟨⟨Z602,(R (R Z4165 u60 60) u62 62),Z602,Z602⟩,(R (R Z1314 u28 28) u58 58),Z2367,Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3898,(R u1 Z45 1),(R u1 Z45 1)⟩,Z805,(R (R Z1632 u28 28) u64 64),(R (R Z2695 u115 115) u120 120)⟩,⟨⟨(R u71 Z322 71),Z3982,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z992 u28 28),(R u101 Z1892 101),Z3105⟩,⟨⟨Z484,Z4067,Z484,Z484⟩,Z1187,(R Z2164 u122 122),Z3437⟩,⟨Z652,(R Z1388 u92 92),(R u63 (R u43 Z2401 43) 63),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3918,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z866,Z1723,(R u56 Z2769 56)⟩,⟨⟨(R u71 Z362 71),Z4002,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1022 u92 92),(R u101 Z1933 101),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z520,Z4091,Z520,Z520⟩,Z1222,Z2238,Z3514⟩,⟨Z691,(R Z1497 u94 94),Z2485,Z3746⟩⟩,⟨⟨⟨Z179,Z3942,Z179,Z179⟩,Z895,Z1759,(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4022,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1067,(R u101 (R u71 Z2000 71) 101),Z3321⟩,⟨⟨Z573,(R Z4119 u48 48),Z573,Z573⟩,(R u121 Z1268 121),Z2299,Z3574⟩,⟨(R u71 Z740 71),Z1556,(R Z2565 u58 58),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,Z791,(R Z1603 u127 127),(R u56 (R u51 Z2653 51) 56)⟩,⟨⟨Z291,Z3966,Z291,Z291⟩,(R u51 Z924 51),Z1866,(R u121 Z2943 121)⟩,⟨⟨Z469,Z4050,Z469,Z469⟩,(R u7 Z1135 7),Z2117,Z3384⟩,⟨(R Z621 u5 5),(R (R Z1338 u92 92) u122 122),Z2371,Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3902,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z814 1),(R (R Z1655 u92 92) u94 94),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z331 71),Z3986,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z996 u28 28),(R u101 Z1899 101),(R u57 Z3123 57)⟩,⟨⟨Z488,(R Z4072 u48 48),Z488,Z488⟩,(R u56 Z1195 56),(R Z2169 u122 122),Z3452⟩,⟨Z664,(R Z1392 u92 92),Z2467,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3922,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z876,Z1728,Z2786⟩,⟨⟨(R u71 Z368 71),Z4006,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1032,(R u101 Z1938 101),(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64)⟩,⟨⟨(R Z545 u107 107),(R Z4099 u62 62),(R Z545 u107 107),(R Z545 u107 107)⟩,(R Z1233 u120 120),Z2263,Z3527⟩,⟨(R Z703 u94 94),Z1502,(R u57 (R u51 Z2490 51) 57),Z3776⟩⟩,⟨⟨⟨Z185,Z3946,Z185,Z185⟩,Z902,Z1763,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z441,(R Z4027 u48 48),Z441,Z441⟩,Z1077,(R Z2033 u48 48),Z3327⟩,⟨⟨Z579,(R Z4127 u60 60),Z579,Z579⟩,(R u121 Z1276 121),(R u101 Z2320 101),Z3579⟩,⟨(R u71 Z748 71),(R u63 Z1562 63),Z2579,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,Z797,Z1608,(R u56 Z2660 56)⟩,⟨⟨(R u7 Z304 7),Z3970,(R u7 Z304 7),(R u7 Z304 7)⟩,Z938,(R u37 Z1873 37),Z3083⟩,⟨⟨Z476,Z4055,Z476,Z476⟩,(R u71 Z1161 71),(R Z2142 u58 58),Z3401⟩,⟨Z631,(R (R Z1363 u28 28) u59 59),Z2375,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3906,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z840 65),(R u37 (R u1 Z1666 1) 37),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z338 7),Z3990,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1003,(R u37 Z1906 37),(R u121 Z3138 121)⟩,⟨⟨Z496,Z4079,Z496,Z496⟩,(R u56 Z1200 56),(R (R u43 Z2191 43) u59 59),Z3469⟩,⟨Z675,Z1469,Z2476,Z3718⟩⟩,⟨⟨⟨Z157,Z3928,Z157,Z157⟩,Z880,Z1750,Z2798⟩,⟨⟨Z387,Z4011,Z387,Z387⟩,Z1050,Z1957,Z3302⟩,⟨⟨Z553,Z4105,Z553,Z553⟩,(R u57 Z1244 57),Z2267,Z3534⟩,⟨(R u7 Z714 7),Z1508,(R u121 Z2519 121),Z3783⟩⟩,⟨⟨⟨Z189,Z3950,Z189,Z189⟩,Z906,Z1818,(R u57 Z2926 57)⟩,⟨⟨Z450,Z4034,Z450,Z450⟩,Z1102,(R Z2061 u120 120),Z3334⟩,⟨⟨Z590,Z4134,Z590,Z590⟩,Z1288,Z2347,Z3594⟩,⟨Z761,(R u63 Z1566 63),(R Z2591 u122 122),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,Z801,(R (R Z1628 u28 28) u64 64),Z2688⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3977 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z969 u115 115),(R u37 (R Z1888 u5 5) 37),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z480,(R Z4062 u60 60),Z480,Z480⟩,(R u71 Z1169 71),Z2152,Z3432⟩,⟨Z641,(R Z1367 u59 59),Z2381,Z3670⟩⟩,⟨⟨⟨Z87,Z3910,Z87,Z87⟩,(R u65 Z856 65),(R u101 (R u65 Z1698 65) 101),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z342 7),(R Z3997 u62 62),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1017 u92 92),(R u37 Z1911 37),Z3192⟩,⟨⟨(R u43 Z503 43),Z4085,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1210,Z2223,Z3508⟩,⟨Z682,Z1489,Z2481,Z3724⟩⟩,⟨⟨⟨Z161,(R Z3936 u62 62),Z161,Z161⟩,Z884,Z1754,(R Z2803 u120 120)⟩,⟨⟨(R u65 Z415 65),Z4018,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1056,(R u37 (R u7 Z1973 7) 37),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R Z569 u28 28),(R Z4112 u62 62),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u57 Z1251 57),(R Z2272 u107 107),Z3568⟩,⟨(R u7 Z723 7),Z1517,Z2541,Z3789⟩⟩,⟨⟨⟨Z264,(R Z3957 u60 60),Z264,Z264⟩,Z910,Z1829,(R u121 Z2935 121)⟩,⟨⟨Z454,Z4038,Z454,Z454⟩,Z1112,(R u57 Z2074 57),Z3339⟩,⟨⟨(R Z596 u92 92),(R (R Z4150 u48 48) u60 60),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1310 u28 28) u58 58),Z2359,Z3615⟩,⟨Z772,(R u63 Z1572 63),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,Z787,Z1585,(R u56 (R u51 Z2648 51) 56)⟩,⟨⟨Z287,Z3963,Z287,Z287⟩,Z919,Z1859,(R u121 Z2940 121)⟩,⟨⟨Z459,Z4044,Z459,Z459⟩,(R Z1126 u94 94),(R u121 Z2100 121),Z3372⟩,⟨Z605,Z1322,Z2368,Z3620⟩⟩,⟨⟨⟨Z61,Z3899,Z61,Z61⟩,Z808,Z1642,(R (R Z2696 u115 115) u120 120)⟩,⟨⟨(R u71 Z327 71),Z3983,(R u71 Z327 71),(R u71 Z327 71)⟩,Z993,(R u101 Z1895 101),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z485,Z4068,Z485,Z485⟩,(R u56 Z1191 56),(R Z2166 u122 122),Z3439⟩,⟨Z653,(R Z1389 u92 92),Z2412,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3919,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z869,Z1724,Z2772⟩,⟨⟨(R u71 Z365 71),Z4003,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1023,(R u101 Z1934 101),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z522,Z4092,Z522,Z522⟩,Z1225,Z2260,Z3515⟩,⟨(R Z699 u94 94),(R Z1498 u94 94),Z2486,Z3756⟩⟩,⟨⟨⟨Z181,Z3943,Z181,Z181⟩,Z897,Z1760,(R u56 (R Z2882 u55 55) 56)⟩,⟨⟨(R u65 Z430 65),Z4023,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1072 u69 69),Z2011,Z3322⟩,⟨⟨Z574,Z4120,Z574,Z574⟩,(R u121 Z1270 121),(R u101 Z2311 101),Z3575⟩,⟨(R u71 Z742 71),(R u63 Z1557 63),(R Z2567 u58 58),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,Z794,(R Z1604 u127 127),(R u56 (R u51 Z2654 51) 56)⟩,⟨⟨Z293,Z3967,Z293,Z293⟩,(R u51 Z926 51),Z1867,(R u121 Z2944 121)⟩,⟨⟨Z470,Z4052,Z470,Z470⟩,(R u7 Z1137 7),(R Z2138 u58 58),Z3385⟩,⟨(R Z625 u5 5),(R (R Z1339 u94 94) u122 122),Z2372,Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3903,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z817 1),(R Z1656 u94 94),(R Z2722 u55 55)⟩,⟨⟨(R u71 Z332 71),Z3987,(R u71 Z332 71),(R u71 Z332 71)⟩,Z997,(R u101 Z1901 101),(R u57 Z3124 57)⟩,⟨⟨Z490,Z4073,Z490,Z490⟩,(R u56 Z1197 56),(R u43 Z2175 43),Z3454⟩,⟨Z667,Z1393,Z2471,Z3713⟩⟩,⟨⟨⟨Z141,(R Z3925 u48 48),Z141,Z141⟩,Z877,Z1729,Z2788⟩,⟨⟨(R u71 Z369 71),Z4007,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1041,(R u101 Z1939 101),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z546,(R Z4100 u62 62),Z546,Z546⟩,Z1235,Z2264,Z3528⟩,⟨(R Z704 u94 94),Z1503,(R u57 Z2493 57),Z3778⟩⟩,⟨⟨⟨Z186,Z3947,Z186,Z186⟩,Z903,Z1765,(R u57 Z2923 57)⟩,⟨⟨Z443,Z4028,Z443,Z443⟩,Z1097,Z2048,Z3328⟩,⟨⟨Z581,(R Z4128 u62 62),Z581,Z581⟩,(R u121 Z1277 121),Z2325,Z3589⟩,⟨(R u71 Z749 71),(R u63 Z1563 63),Z2580,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3883,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z798,Z1609,Z2663⟩,⟨⟨(R u7 Z306 7),Z3971,(R u7 Z306 7),(R u7 Z306 7)⟩,Z945,(R u37 Z1876 37),Z3086⟩,⟨⟨Z477,Z4056,Z477,Z477⟩,(R u71 Z1163 71),(R Z2143 u58 58),Z3410⟩,⟨Z632,(R (R Z1364 u28 28) u59 59),Z2377,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3907,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z843 65),(R u37 (R u1 Z1677 1) 37),(R u101 Z2745 101)⟩,⟨⟨(R u7 Z339 7),(R Z3992 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1006,(R u37 Z1908 37),(R u121 Z3149 121)⟩,⟨⟨(R u43 Z497 43),Z4080,(R u43 Z497 43),(R u43 Z497 43)⟩,(R u56 Z1201 56),(R (R u43 Z2193 43) u59 59),Z3477⟩,⟨Z677,Z1470,Z2477,Z3719⟩⟩,⟨⟨⟨Z158,(R Z3933 u60 60),Z158,Z158⟩,Z881,Z1751,Z2799⟩,⟨⟨(R u1 Z389 1),(R Z4014 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1051,Z1958,Z3303⟩,⟨⟨Z564,(R Z4107 u48 48),Z564,Z564⟩,(R u57 Z1245 57),Z2268,Z3563⟩,⟨(R u7 Z716 7),Z1511,(R u121 Z2523 121),Z3784⟩⟩,⟨⟨⟨Z190,Z3951,Z190,Z190⟩,Z907,Z1820,(R u57 Z2927 57)⟩,⟨⟨Z451,Z4035,Z451,Z451⟩,Z1103,Z2064,Z3335⟩,⟨⟨(R Z593 u92 92),(R Z4137 u60 60),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1293,(R (R Z2353 u48 48) u62 62),Z3596⟩,⟨Z764,(R u63 Z1568 63),(R Z2592 u122 122),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3895,(R u1 Z39 1),(R u1 Z39 1)⟩,Z802,(R (R Z1629 u28 28) u64 64),Z2689⟩,⟨⟨(R u71 Z319 71),(R Z3978 u62 62),(R u71 Z319 71),(R u71 Z319 71)⟩,Z970,(R u101 Z1889 101),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z481,(R Z4063 u62 62),Z481,Z481⟩,(R u71 Z1172 71),Z2154,Z3433⟩,⟨Z644,Z1378,Z2382,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3914,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z859,(R u101 (R u65 Z1703 65) 101),(R u56 Z2757 56)⟩,⟨⟨(R u7 Z343 7),Z3999,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1018 u92 92),(R u37 Z1912 37),(R Z3205 u122 122)⟩,⟨⟨(R u43 Z509 43),Z4086,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1213,(R u43 Z2225 43),Z3509⟩,⟨Z683,(R Z1494 u94 94),Z2482,Z3733⟩⟩,⟨⟨⟨Z163,Z3939,Z163,Z163⟩,Z891,Z1755,(R (R (R Z2853 u115 115) u120 120) u127 127)⟩,⟨⟨(R u65 Z418 65),Z4019,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1058,(R u101 (R u71 Z1988 71) 101),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R Z570 u28 28),Z4114,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u57 Z1253 57),Z2276,Z3569⟩,⟨(R u71 Z733 71),Z1553,Z2560,Z3791⟩⟩,⟨⟨⟨Z267,(R Z3958 u62 62),Z267,Z267⟩,Z911,Z1831,(R u121 Z2936 121)⟩,⟨⟨Z455,Z4039,Z455,Z455⟩,Z1115,(R u57 (R u43 Z2076 43) 57),Z3341⟩,⟨⟨(R Z597 u92 92),(R (R Z4151 u48 48) u62 62),(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1311 u28 28) u58 58),Z2361,Z3616⟩,⟨Z775,Z1580,(R (R (R u51 Z2616 51) u55 55) u59 59),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,Z788,Z1590,(R u51 Z2650 51)⟩,⟨⟨Z288,Z3964,Z288,Z288⟩,(R u51 Z921 51),Z1863,(R u121 Z2941 121)⟩,⟨⟨Z460,(R Z4047 u60 60),Z460,Z460⟩,(R Z1127 u94 94),(R u121 Z2109 121),Z3373⟩,⟨Z609,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2369,Z3652⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3900,(R u65 Z62 65),(R u65 Z62 65)⟩,Z809,(R (R Z1653 u92 92) u94 94),(R (R Z2698 u115 115) u120 120)⟩,⟨⟨(R u71 Z328 71),Z3984,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z994 u28 28),(R u101 Z1896 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z486,Z4069,Z486,Z486⟩,Z1193,(R Z2167 u122 122),Z3443⟩,⟨Z655,(R Z1390 u92 92),(R (R Z2434 u107 107) u127 127),Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3920,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z873,Z1726,(R Z2778 u62 62)⟩,⟨⟨(R u71 Z366 71),Z4004,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1025,(R u101 Z1936 101),(R u63 Z3227 63)⟩,⟨⟨Z525,(R Z4097 u60 60),Z525,Z525⟩,(R Z1231 u120 120),Z2261,Z3519⟩,⟨(R Z701 u94 94),Z1499,Z2487,Z3763⟩⟩,⟨⟨⟨Z183,Z3944,Z183,Z183⟩,Z899,Z1761,(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨Z436,Z4024,Z436,Z436⟩,(R Z1075 u69 69),(R u56 Z2023 56),Z3324⟩,⟨⟨Z576,Z4121,Z576,Z576⟩,(R u121 Z1271 121),(R u101 Z2316 101),Z3577⟩,⟨(R u71 Z745 71),Z1558,Z2568,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,Z795,(R Z1605 u127 127),(R u51 Z2657 51)⟩,⟨⟨(R Z295 u69 69),Z3968,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u51 Z932 51),Z1868,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z472,Z4053,Z472,Z472⟩,(R u7 Z1146 7),(R Z2140 u58 58),Z3390⟩,⟨Z626,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2373,Z3658⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3904,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z827 1),(R Z1657 u92 92),(R u101 Z2732 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3988,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z999,(R u101 (R Z1904 u69 69) 101),(R u121 Z3136 121)⟩,⟨⟨Z491,(R Z4076 u60 60),Z491,Z491⟩,(R u56 Z1198 56),(R u43 Z2177 43),Z3456⟩,⟨Z668,Z1447,Z2474,Z3715⟩⟩,⟨⟨⟨Z155,(R Z3926 u48 48),Z155,Z155⟩,Z878,Z1732,Z2796⟩,⟨⟨(R u71 Z370 71),Z4008,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1046 u5 5),(R u101 Z1940 101),(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z548,Z4103,Z548,Z548⟩,(R u57 Z1239 57),Z2265,Z3530⟩,⟨(R u7 Z707 7),Z1505,(R u57 (R u51 Z2499 51) 57),Z3780⟩⟩,⟨⟨⟨Z187,Z3948,Z187,Z187⟩,Z904,(R u51 (R u43 Z1773 43) 51),(R u57 Z2924 57)⟩,⟨⟨Z444,(R Z4031 u60 60),Z444,Z444⟩,Z1098,Z2055,Z3331⟩,⟨⟨Z583,(R Z4129 u62 62),Z583,Z583⟩,(R u121 Z1279 121),Z2329,Z3591⟩,⟨(R u71 Z751 71),Z1564,(R Z2588 u122 122),Z3827⟩⟩⟩,⟨⟨⟨⟨Z35,Z3884,Z35,Z35⟩,Z799,Z1614,(R u56 Z2666 56)⟩,⟨⟨(R u7 Z315 7),(R Z3973 u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,Z948,(R u37 Z1879 37),Z3095⟩,⟨⟨Z478,(R Z4058 u48 48),Z478,Z478⟩,(R u71 Z1165 71),Z2144,Z3424⟩,⟨Z635,(R (R Z1365 u28 28) u59 59),Z2378,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3908,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z847 65),(R u37 (R u1 Z1678 1) 37),Z2748⟩,⟨⟨(R u7 Z340 7),Z3993,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1009,(R u37 Z1909 37),(R u121 Z3150 121)⟩,⟨⟨Z499,Z4083,Z499,Z499⟩,(R u56 Z1202 56),(R (R u43 Z2194 43) u59 59),Z3500⟩,⟨Z678,Z1484,Z2478,Z3721⟩⟩,⟨⟨⟨Z159,(R Z3934 u60 60),Z159,Z159⟩,Z882,Z1752,(R Z2800 u120 120)⟩,⟨⟨(R u1 Z398 1),(R Z4015 u62 62),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1053,(R u37 (R u7 Z1962 7) 37),Z3306⟩,⟨⟨(R Z567 u28 28),Z4108,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 Z1248 57),Z2269,Z3564⟩,⟨(R u7 Z720 7),Z1512,(R u121 Z2532 121),Z3786⟩⟩,⟨⟨⟨Z247,(R Z3953 u48 48),Z247,Z247⟩,Z908,Z1822,(R u57 Z2928 57)⟩,⟨⟨Z452,Z4036,Z452,Z452⟩,Z1106,(R u57 (R u43 Z2067 43) 57),Z3337⟩,⟨⟨Z594,(R Z4138 u62 62),Z594,Z594⟩,Z1305,Z2356,Z3613⟩,⟨Z769,(R u63 Z1569 63),(R Z2593 u122 122),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3896,(R u1 Z41 1),(R u1 Z41 1)⟩,Z803,(R Z1630 u64 64),Z2693⟩,⟨⟨(R u71 Z320 71),Z3980,(R u71 Z320 71),(R u71 Z320 71)⟩,Z973,(R u101 Z1890 101),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z482,Z4065,Z482,Z482⟩,(R u71 Z1175 71),Z2156,Z3434⟩,⟨(R Z647 u69 69),Z1384,(R u63 (R u43 Z2394 43) 63),Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3915,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z864,(R u101 (R u65 Z1704 65) 101),(R u56 Z2765 56)⟩,⟨⟨Z360,Z4000,Z360,Z360⟩,(R Z1020 u92 92),Z1931,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u43 Z512 43),(R Z4089 u48 48),(R u43 Z512 43),(R u43 Z512 43)⟩,Z1219,(R u43 Z2227 43),Z3510⟩,⟨Z685,(R Z1495 u94 94),Z2483,Z3739⟩⟩,⟨⟨⟨Z164,Z3940,Z164,Z164⟩,Z892,Z1756,(R (R (R Z2857 u115 115) u120 120) u127 127)⟩,⟨⟨(R u65 Z422 65),Z4020,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1060,(R u101 (R u71 Z1997 71) 101),Z3318⟩,⟨⟨(R Z571 u28 28),Z4115,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u57 Z1254 57),(R u37 Z2278 37),Z3570⟩,⟨(R u71 Z736 71),Z1554,(R Z2562 u58 58),Z3792⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3960,(R Z269 u5 5),(R Z269 u5 5)⟩,Z913,Z1839,(R u121 Z2937 121)⟩,⟨⟨Z456,Z4040,Z456,Z456⟩,Z1121,(R u57 (R u43 Z2080 43) 57),Z3351⟩,⟨⟨(R Z598 u92 92),(R Z4155 u60 60),(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1312 u28 28) u58 58),Z2365,Z3617⟩,⟨(R Z780 u48 48),Z1581,(R (R u51 Z2618 51) u59 59),Z3839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
