import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478301 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17047175226) (lf 286725) (lf 286725)) (lf 12819308695) (lf 6376104027) (lf 140754200232120)) (node (node (lf 1728661) (lf 17047404630) (lf 1728661) (lf 1728661)) (lf 106115691389089) (lf 9371954918371161129118) (lf 9482770506747171569856)) (node (lf 4228112407) (lf 745539) (lf 127008828350631) (lf 3162443)) (node (lf 2751774728) (lf 14698586323) (lf 139104396091597) (lf 136349643374616))) (node (node (node (lf 40133852209157) (lf 14227767363) (lf 40133852209157) (lf 40133852209157)) (lf 34638710399027) (lf 16846119067) (lf 16846119099)) (node (node (lf 14295441557) (lf 138555109113976) (lf 14295441557) (lf 14295441557)) (lf 1613893) (lf 9445746397716005191888) (lf 3326221)) (node (lf 53330676293657) (lf 6241755205) (lf 136905372803273) (lf 3211615)) (node (lf 33538124849165) (lf 121510330671253) (lf 140203907735787) (lf 16107405424))) (node (node (node (lf 385041) (lf 14227767375) (lf 385041) (lf 385041)) (lf 35738222026797) (lf 123709890977949) (lf 140754468831452)) (node (lf 17593863946260) (lf 125358554316997) (lf 15772475619) (lf 3326235)) (node (lf 8265006124671624773784) (lf 647239) (lf 16040943843) (lf 3219847)) (node (lf 4228243499) (lf 999917878962176198) (lf 7584186448) (lf 16107044904))) (node (node (node (lf 5435957261) (lf 2080847) (lf 5435957261) (lf 5435957261)) (lf 17114341567) (lf 9298167940976811344028) (lf 141304358969569)) (node (lf 12550660251) (lf 43985364631560) (lf 128108474179749) (lf 3195197)) (node (lf 55528357437477) (lf 101553901350691461298487312) (lf 62129722466349) (lf 2080775)) (node (lf 132504104607919) (lf 136904298930389) (lf 1007699) (lf 136350985551916)))) (node (node (node (node (lf 1409359877) (lf 13893107776) (lf 1409359877) (lf 1409359877)) (lf 12349390998) (lf 6376087635) (lf 8389615707)) (node (node (lf 115459056910484) (lf 138553498501216) (lf 115459056910484) (lf 115459056910484)) (lf 141300197695649) (lf 53332555735073) (lf 3187075)) (node (lf 12819112095) (lf 1695949) (lf 1044962122311188646) (lf 3293515)) (node (lf 32438613270563) (lf 1794259) (lf 139104127590573) (lf 11544002604))) (node (node (node (lf 40134926082057) (lf 16107044931) (lf 40134926082057) (lf 40134926082057)) (lf 4501284810151336230954) (lf 68725987057755) (lf 68727731888189)) (node (lf 1252047977422446598) (lf 55531042086981) (lf 9445746397715736690848) (lf 3260687)) (node (lf 106113677910173) (lf 14027432133) (lf 1925227) (lf 3228003)) (node (lf 486413501586505740) (lf 990909030104334484) (lf 140203907735727) (lf 11543085096))) (node (node (node (lf 647199) (lf 15033172047) (lf 647199) (lf 647199)) (lf 1423172670715281452) (lf 123709890928845) (lf 140204578693311)) (node (lf 88520954929301) (lf 98531217785703672605851654) (lf 55531981545509) (lf 3326241)) (node (lf 2885984291) (lf 1695943) (lf 1941613) (lf 11543085063)) (node (lf 7449600047) (lf 999917328870719638) (lf 141303419314353) (lf 102266124582956))) (node (node (node (lf 360305563516633096) (lf 125358553464916) (lf 360305563516633096) (lf 360305563516633096)) (lf 12819325087) (lf 53332690034719) (lf 141304358772929)) (node (lf 121506840682651) (lf 128107668906181) (lf 1044961022799544484) (lf 3211583)) (node (lf 15369347237) (lf 132505178579089) (lf 110016382146554406048989228) (lf 102264782405656)) (node (lf 132504104607889) (lf 136903762026649) (lf 549504032302579762) (lf 12482797626)))) (node (node (node (node (lf 4630683653) (lf 125357211287616) (lf 4630683653) (lf 4630683653)) (lf 2039993) (lf 14967087323) (lf 17114833147)) (node (node (lf 151738241949700) (lf 138553766936676) (lf 151738241949700) (lf 151738241949700)) (lf 1153027620231119008) (lf 53332488618016) (lf 3260675)) (node (lf 14966579351) (lf 1925327) (lf 136904835916005) (lf 3244369)) (node (lf 10994736874783114616866) (lf 51132995510293) (lf 9298240007368015970476) (lf 13423050824))) (node (node (node (lf 1155085) (lf 13422420040) (lf 1155085) (lf 1155085)) (lf 4501284809600976371738) (lf 68725987057741) (lf 68727664771132)) (node (lf 1302679) (lf 97926681115943859833552900) (lf 7181475939) (lf 3227925)) (node (lf 106113677893777) (lf 15906480325) (lf 7449960547) (lf 3162479)) (node (lf 95119232770189) (lf 423386199232135190) (lf 8855513644349823500462) (lf 13422362664))) (node (node (node (lf 1433745) (lf 15435874383) (lf 1433745) (lf 1433745)) (lf 35738356244527) (lf 123709890863261) (lf 1153061709118423230)) (node (lf 155035032076315) (lf 126457663258823) (lf 55531914428452) (lf 3211559)) (node (lf 6644097059) (lf 62128917192781) (lf 68726792478821) (lf 1695751)) (node (lf 11745452199) (lf 119311441764505) (lf 9445818464107209818288) (lf 11543371820))) (node (node (node (lf 11879456905) (lf 138552693194836) (lf 11879456905) (lf 11879456905)) (lf 17114325167) (lf 12913148743045081579550) (lf 141304224686305)) (node (lf 990879889489084556) (lf 8560262138234951729288) (lf 61029808136231) (lf 3326271)) (node (lf 56627600613411) (lf 8855378520966094717072) (lf 139104396091627) (lf 10201194520)) (node (lf 168229171781666) (lf 136903761928345) (lf 16779067602) (lf 116560715481146)))) (node (node (node (node (lf 319495) (lf 138551351017536) (lf 319495) (lf 319495)) (lf 12953526425) (lf 14967070931) (lf 17114816747)) (node (node (lf 14295474325) (lf 17047535718) (lf 14295474325) (lf 14295474325)) (lf 565315) (lf 123709890961569) (lf 3350935)) (node (lf 53328528793625) (lf 5436448837) (lf 136904835915977) (lf 3178845)) (node (lf 129205167038635) (lf 414377900465750036) (lf 62129856897071) (lf 14362574934))) (node (node (node (lf 112711552966797) (lf 125357748158536) (lf 112711552966797) (lf 112711552966797)) (lf 137451705688234) (lf 12839492372788973043788) (lf 1153060609606910172)) (node (lf 18143619768341) (lf 125908377247941) (lf 7181459491) (lf 3277079)) (node (lf 123708011454617) (lf 15906480269) (lf 16040960235) (lf 3309935)) (node (lf 1062946280693907620) (lf 122610110881943) (lf 62129789829200) (lf 14362001448))) (node (node (node (lf 113261375897744) (lf 16643981391) (lf 113261375897744) (lf 113261375897744)) (lf 12953575611) (lf 139103053717661) (lf 141304359002353)) (node (lf 120407194837147) (lf 40136939708425) (lf 130307497681093) (lf 3244331)) (node (lf 24741763391523) (lf 62127843385361) (lf 62129722662989) (lf 15301640199)) (node (lf 16040452263) (lf 136903762043081) (lf 974947) (lf 123156845821996))) (node (node (node (lf 14027202705) (lf 126458199326806) (lf 14027202705) (lf 14027202705)) (lf 4362584124) (lf 140202699612375) (lf 141303956250817)) (node (lf 2214846487) (lf 745549) (lf 531485236082032678) (lf 3227973)) (node (lf 15503581351) (lf 6107603027) (lf 139104127639725) (lf 123155503644696)) (node (lf 1507476) (lf 9150562459341049888920) (lf 2039929) (lf 126456320278586))))) (node (node (node (node (node (lf 548869) (lf 12885450816) (lf 548869) (lf 548869)) (lf 12819161239) (lf 6241869907) (lf 136904768684216)) (node (node (lf 1269911) (lf 125359358771296) (lf 1269911) (lf 1269911)) (lf 141300197744825) (lf 1843297) (lf 9482770504547611443392)) (node (lf 6375596055) (lf 876611) (lf 131407143297191) (lf 3195211)) (node (lf 2751758344) (lf 1745107) (lf 139104396091565) (lf 138548666662936))) (node (node (node (lf 40134925950981) (lf 14362001475) (lf 40134925950981) (lf 40134925950981)) (lf 34638710399019) (lf 9224371956933029675162) (lf 2072701)) (node (node (lf 14295474325) (lf 17047683192) (lf 14295474325) (lf 14295474325)) (lf 55530505183301) (lf 8302034753247350751392) (lf 3162383)) (node (lf 53330676293649) (lf 7315497029) (lf 1117024664621465828) (lf 3277151)) (node (lf 59927477723173) (lf 990910679573217476) (lf 132507192090799) (lf 16644276344))) (node (node (node (lf 647185) (lf 14228774996) (lf 647185) (lf 647185)) (lf 68723839311931) (lf 139103053766869) (lf 141304358985967)) (node (lf 13745371906056) (lf 1630279) (lf 128658297356515) (lf 3178785)) (node (lf 8265006124671624741008) (lf 778319) (lf 16040943787) (lf 10200743943)) (node (lf 7449468971) (lf 999917878962176150) (lf 132507192074449) (lf 16643981352))) (node (node (node (lf 2214731785) (lf 2080975) (lf 2214731785) (lf 2214731785)) (lf 140200686117039) (lf 9298167940976408625308) (lf 141304358969537)) (node (lf 14698373275) (lf 43985364615176) (lf 130307497435301) (lf 3244349)) (node (lf 55528088969221) (lf 132505178579145) (lf 68726792429645) (lf 10470227992)) (node (lf 106114751766673) (lf 123709622493337) (lf 1007667) (lf 138550008840236)))) (node (node (node (node (lf 2483101701) (lf 116561118134336) (lf 2483101701) (lf 2483101701)) (lf 12752044182) (lf 8255168603) (lf 8389615675)) (node (node (lf 1220629) (lf 17047486560) (lf 1220629) (lf 1220629)) (lf 141300197630113) (lf 53332622934096) (lf 3195139)) (node (lf 14966595743) (lf 1794253) (lf 1071984270166769830) (lf 3342667)) (node (lf 58827831877675) (lf 1744981) (lf 130307497500845) (lf 12483526714))) (node (node (node (lf 79791760533807327459983364) (lf 16643981379) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4501284810151336230938) (lf 68725718605909) (lf 68726792364093)) (node (lf 1253527) (lf 55531042021381) (lf 9445746396616225063072) (lf 3293455)) (node (lf 123705863954589) (lf 14832771277) (lf 7449976939) (lf 3178861)) (node (lf 486421748125089804) (lf 990910679573102740) (lf 140203773485287) (lf 12482723880))) (node (node (node (lf 647215) (lf 15034081376) (lf 647215) (lf 647215)) (lf 1423205656064114732) (lf 139103322218709) (lf 140203773386943)) (node (lf 6789122479188201341064) (lf 98531217821735768159698950) (lf 59930162274341) (lf 3178789)) (node (lf 6644080675) (lf 1827023) (lf 62129722712165) (lf 12482723847)) (node (lf 11879702695) (lf 123709622509781) (lf 9445818464107210014928) (lf 105564659515436))) (node (node (node (lf 10805715085) (lf 126458065109076) (lf 10805715085) (lf 10805715085)) (lf 17114325179) (lf 53332690001951) (lf 141304224751857)) (node (lf 121506572230797) (lf 8560262142083443769540) (lf 1062975421309026468) (lf 3244351)) (node (lf 15302230181) (lf 132506252353737) (lf 110016824881924623630434348) (lf 105563317338136)) (node (lf 864788446912544912) (lf 136904298930377) (lf 2056419) (lf 109963645616186)))) (node (node (node (node (lf 4630814725) (lf 126456722931776) (lf 4630814725) (lf 4630814725)) (lf 12953526425) (lf 14832853203) (lf 16980599019)) (node (node (lf 1253525) (lf 17047519332) (lf 1253525) (lf 1253525)) (lf 1153027620231053472) (lf 141302345490653) (lf 3285391)) (node (lf 14966841503) (lf 1925339) (lf 128108608659657) (lf 3342673)) (node (lf 10994736881380318601250) (lf 50583239802948) (lf 1957999) (lf 1278031))) (node (node (node (lf 1207006482650996740) (lf 13893173320) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 105015911211163) (lf 68725718556749) (lf 563017030879117372)) (node (lf 1761431) (lf 117111747322053) (lf 6778806307) (lf 3277077)) (node (lf 123705863938193) (lf 13758931085) (lf 7449960491) (lf 3211631)) (node (lf 130303739125925) (lf 531476438915366934) (lf 9372026984762365821102) (lf 647208))) (node (node (node (lf 1695889) (lf 15436734566) (lf 1695889) (lf 1695889)) (lf 35738356244511) (lf 139103322218653) (lf 1153061708313116862)) (node (lf 155037179559963) (lf 126458200178887) (lf 59380406452260) (lf 3227943)) (node (lf 6644129827) (lf 62127843418129) (lf 59930565189677) (lf 14227767303)) (node (lf 12819226795) (lf 123709622509769) (lf 9445818464106941382832) (lf 13892943916))) (node (node (node (lf 14026940553) (lf 17047388244) (lf 14026940553) (lf 14026940553)) (lf 17114325151) (lf 140202833862875) (lf 141304224686273)) (node (lf 990878240020267148) (lf 8560262142083443769480) (lf 531485236082262086) (lf 3350935)) (node (lf 56628003282983) (lf 8855446076609906966672) (lf 132507057873069) (lf 13892780056)) (node (lf 12416491669) (lf 9150593986187843240136) (lf 8121147495) (lf 117660227125306)))) (node (node (node (node (lf 581639) (lf 17047224384) (lf 581639) (lf 581639)) (lf 16711688377) (lf 16846151899) (lf 17114816731)) (node (node (lf 1745045) (lf 136355548954736) (lf 1745045) (lf 1745045)) (lf 581699) (lf 141302345474209) (lf 3178761)) (node (lf 53330676293663) (lf 6241787981) (lf 136905372803301) (lf 3195229)) (node (lf 128654538801323) (lf 50583239688212) (lf 13503521126143666798638) (lf 15033663584))) (node (node (node (lf 112161729937549) (lf 136352864600136) (lf 112161729937549) (lf 112161729937549)) (lf 137451705688218) (lf 12839492374438441812044) (lf 140754468946156)) (node (lf 13745439023113) (lf 116561924391109) (lf 106993846205060452603936802) (lf 3326231)) (node (lf 123708011454609) (lf 8707854109071898083468) (lf 15906726115) (lf 3342703)) (node (lf 1062946280693907596) (lf 119311441649815) (lf 7584202860) (lf 15033172008))) (node (node (node (lf 1187857) (lf 16644694136) (lf 1187857) (lf 1187857)) (lf 140200686117051) (lf 139103053652125) (lf 141304359002337)) (node (lf 12550643867) (lf 44535120437257) (lf 130307497681061) (lf 3309867)) (node (lf 55528088969251) (lf 62128917192721) (lf 62129722662957) (lf 16107044871)) (node (lf 16040583343) (lf 119311441666201) (lf 974931) (lf 125355869110316))) (node (node (node (lf 7674638256168252833928) (lf 131955757547606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738289143840) (lf 140202699612319) (lf 141303956119745)) (node (lf 4228128799) (lf 876621) (lf 131407277777063) (lf 3211591)) (node (lf 15436464295) (lf 6107619411) (lf 139104396091621) (lf 125354526933016)) (node (lf 12349374612) (lf 9150593986187843141784) (lf 141303956185305) (lf 131953878499386))))) (node (node (node (node (node (lf 1161964990027055108) (lf 109964048269376) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 12752191654) (lf 8255152219) (lf 2056315)) (node (node (lf 1728663) (lf 131956428636256) (lf 1728663) (lf 1728663)) (lf 141300197744801) (lf 53332690051153) (lf 9482761497348356702400)) (node (lf 6375858207) (lf 876635) (lf 1071984270166999238) (lf 3244363)) (node (lf 1400875) (lf 14698602707) (lf 132507057627309) (lf 17046896664))) (node (node (node (lf 22541666230281) (lf 15033172035) (lf 22541666230281) (lf 22541666230281)) (lf 67624193466427) (lf 1810525) (lf 68727732019293)) (node (node (lf 1237015) (lf 17047715964) (lf 1237015) (lf 1237015)) (lf 55531042054213) (lf 9445746397716005191840) (lf 3211535)) (node (lf 10625756950164884619280) (lf 7315628109) (lf 1080992019110461640) (lf 3318163)) (node (lf 270240719472721932) (lf 990910679573217428) (lf 140203907735783) (lf 16912711804))) (node (node (node (lf 253959) (lf 14362001487) (lf 253959) (lf 253959)) (lf 68723570860077) (lf 121510733455517) (lf 141304358985919)) (node (lf 17593863946248) (lf 56630687899719) (lf 1876069) (lf 3211553)) (node (lf 8265006124671490523280) (lf 909391) (lf 15772442795) (lf 1277959)) (node (lf 4228243495) (lf 972895731106496662) (lf 132507192074417) (lf 16912449576))) (node (node (node (lf 5435957257) (lf 117661971955796) (lf 5435957257) (lf 5435957257)) (lf 140200686117023) (lf 1826911) (lf 141304358904033)) (node (lf 981886983952629915) (lf 114912455614661) (lf 1062977070778040516) (lf 3309885)) (node (lf 55528357404677) (lf 132506252353741) (lf 68726792429613) (lf 10200875032)) (node (lf 132504104607917) (lf 136903762026697) (lf 811091) (lf 17047060524)))) (node (node (node (node (lf 4630585349) (lf 117660629778496) (lf 4630585349) (lf 4630585349)) (lf 1581241) (lf 6376087579) (lf 8255266875)) (node (node (lf 46730922074117) (lf 131956697071716) (lf 46730922074117) (lf 46730922074117)) (lf 869299194036617376) (lf 53332622934048) (lf 3227907)) (node (lf 12819095707) (lf 1925325) (lf 1071983720075411622) (lf 3178833)) (node (lf 32438747488291) (lf 51132995625029) (lf 139104127393965) (lf 12886179904))) (node (node (node (lf 79791760605864921497911300) (lf 16912449603) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4501284810151336165402) (lf 53332555767885) (lf 68727664902236)) (node (lf 10671562903) (lf 97926090784102505085681668) (lf 1859683) (lf 3326223)) (node (lf 123708011454623) (lf 15906513101) (lf 7315742819) (lf 3195245)) (node (lf 486421748125040652) (lf 1761367) (lf 140203773485231) (lf 12885426216))) (node (node (node (lf 9961593105864873607174) (lf 15301640271) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1423205656265465900) (lf 123709890928797) (lf 1153061709118554334)) (node (lf 7969822190145161560200) (lf 127008023060679) (lf 59380406698052) (lf 3227941)) (node (lf 2886000675) (lf 1958095) (lf 68727060930667) (lf 12885426183)) (node (lf 12819243183) (lf 119311441764553) (lf 9445818464107210014896) (lf 11543273516))) (node (node (node (lf 11879456909) (lf 131955623329876) (lf 11879456909) (lf 11879456909)) (lf 140200551866543) (lf 105784551419033653416149022) (lf 141304224751841)) (node (lf 720662262378037388) (lf 7969930299079227113608) (lf 1892455) (lf 3277119)) (node (lf 1368103) (lf 132505178546321) (lf 110016824868412175078228012) (lf 10201096216)) (node (lf 1080961229026328720) (lf 123709622395033) (lf 2056403) (lf 12482895930)))) (node (node (node (node (lf 73735) (lf 131954281152576) (lf 73735) (lf 73735)) (lf 16711688377) (lf 16846135515) (lf 16980599003)) (node (node (lf 14295441557) (lf 136354877866086) (lf 14295441557) (lf 14295441557)) (lf 9445602264933327044768) (lf 123710025179297) (lf 3293443)) (node (lf 1318945) (lf 128657491869900) (lf 136905372803303) (lf 3195219)) (node (lf 102816082665643) (lf 50583239802900) (lf 62129856929895) (lf 1695900))) (node (node (node (lf 95118293082253) (lf 116561655005256) (lf 95118293082253) (lf 95118293082253)) (lf 138001260044443) (lf 12839366271999406669900) (lf 68726725247036)) (node (lf 14429708439) (lf 125907840344261) (lf 7181492323) (lf 3211543)) (node (lf 123708011454621) (lf 15906611405) (lf 7181459499) (lf 3244399)) (node (lf 97318390243469) (lf 531472590289027094) (lf 1974385) (lf 1695784))) (node (node (node (lf 1433759) (lf 16107044943) (lf 1433759) (lf 1433759)) (lf 1432179870104141854) (lf 139103053717709) (lf 1148555359906676926)) (node (lf 10671595675) (lf 1646665) (lf 130307766132963) (lf 3309863)) (node (lf 3615787041520735256611) (lf 62128917192777) (lf 68726792478765) (lf 14362001415)) (node (lf 16040452267) (lf 136904298930391) (lf 9445818463007429755056) (lf 116559775957036))) (node (node (node (lf 11879587985) (lf 123159664394326) (lf 11879587985) (lf 11879587985)) (lf 1581121) (lf 140202833862871) (lf 141304224555201)) (node (lf 990879889489035404) (lf 647245) (lf 531485236082262054) (lf 3178821)) (node (lf 10846892702916925472774) (lf 1728595) (lf 139104127639781) (lf 116558433779736)) (node (lf 12349374612) (lf 8265118743802991411352) (lf 8121147479) (lf 123157785346106)))) (node (node (node (node (lf 1122313) (lf 13422362691) (lf 1122313) (lf 1122313)) (lf 16711622809) (lf 14967070875) (lf 17114816699)) (node (node (lf 10537345173) (lf 138554572243056) (lf 10537345173) (lf 10537345173)) (lf 680003) (lf 123709622460577) (lf 3227913)) (node (lf 35736342700049) (lf 7315529805) (lf 132506789388489) (lf 3244381)) (node (lf 128655344124075) (lf 121510599237843) (lf 13503516619794991923246) (lf 15302099044))) (node (node (node (lf 139271) (lf 138551887888456) (lf 139271) (lf 139271)) (lf 137451504222362) (lf 123709890978005) (lf 140754468946140)) (node (lf 18143619768329) (lf 125358017413317) (lf 15504023779) (lf 3195163)) (node (lf 7084274890716363292816) (lf 1695823) (lf 16846266603) (lf 3252619)) (node (lf 1062946280693858444) (lf 118211661586583) (lf 62129789829200) (lf 15301640232))) (node (node (node (lf 1140957193) (lf 16912449615) (lf 1140957193) (lf 1140957193)) (lf 12953575599) (lf 9298167940976811344076) (lf 141304359002305)) (node (lf 14698127515) (lf 43985364631620) (lf 125909316706469) (lf 3326251)) (node (lf 55528357404707) (lf 101553310987325458780586000) (lf 68727060930637) (lf 16643981319)) (node (lf 106114751783085) (lf 136903762043033) (lf 974899) (lf 126455380754476))) (node (node (node (lf 1237141) (lf 136353804124246) (lf 1237141) (lf 1237141)) (lf 4362584096) (lf 140202699579551) (lf 141303419248833)) (node (lf 2080595991) (lf 745551) (lf 131407143526599) (lf 3227975)) (node (lf 2751774756) (lf 12470404365078758056002) (lf 132507057823949) (lf 126454038577176)) (node (lf 1343636) (lf 9150593986187708924056) (lf 140754200363224) (lf 136351925076026))))) (node (node (node (node (node (lf 872488965) (lf 12885549120) (lf 872488965) (lf 872488965)) (lf 12752191638) (lf 6241869851) (lf 8389615723)) (node (node (lf 1728667) (lf 136354475212896) (lf 1728667) (lf 1728667)) (lf 141300197695665) (lf 53332690051105) (lf 3162371)) (node (lf 10805829783) (lf 12175328519692063703106) (lf 1071984270166999206) (lf 3260747)) (node (lf 32438747504683) (lf 1761491) (lf 139104127590605) (lf 1277992))) (node (node (node (lf 40134926016521) (lf 15301640259) (lf 40134926016521) (lf 40134926016521)) (lf 2287666513556575436826) (lf 53332555817045) (lf 68727732019261)) (node (lf 47830836387863) (lf 55530236715013) (lf 9445746397716005126304) (lf 3244303)) (node (lf 10625756967207516225552) (lf 7315496973) (lf 1117020816129425608) (lf 3342687)) (node (lf 486421748125089828) (lf 972894631594852500) (lf 132507192058031) (lf 2080924))) (node (node (node (lf 385055) (lf 14362992726) (lf 385055) (lf 385055)) (lf 68723839311917) (lf 139103053766813) (lf 140204578824415)) (node (lf 17593863929864) (lf 98530627489893313900199942) (lf 59930162520133) (lf 3277089)) (node (lf 2617548835) (lf 1712335) (lf 9224444023324234498218) (lf 327687)) (node (lf 7449468967) (lf 999917878962077846) (lf 141303419347177) (lf 2080808))) (node (node (node (lf 5436088337) (lf 123159530176596) (lf 5436088337) (lf 5436088337)) (lf 12819325103) (lf 53332690034775) (lf 141304358904001)) (node (lf 88521223397525) (lf 119310502125765) (lf 1062977070778040484) (lf 3326269)) (node (lf 10773348923200854310916) (lf 123709085556881) (lf 68726792233005) (lf 94568200896536)) (node (lf 132503030833297) (lf 119311307448473) (lf 679987) (lf 105565599039546)))) (node (node (node (node (lf 2483134469) (lf 123158187999296) (lf 2483134469) (lf 2483134469)) (lf 1515673) (lf 4501428942933745877018) (lf 8255135803)) (node (node (lf 151734215417860) (lf 136354743648356) (lf 151734215417860) (lf 151734215417860)) (lf 1153027620231119024) (lf 53332622835744) (lf 3252619)) (node (lf 14966579355) (lf 1794255) (lf 132506789404901) (lf 3211601)) (node (lf 58827831861283) (lf 46734814781461) (lf 8855504637150434525356) (lf 1278019))) (node (node (node (lf 110511187435657) (lf 2080835) (lf 110511187435657) (lf 110511187435657)) (lf 4501275802401721630746) (lf 68725987057749) (lf 68727664902204)) (node (lf 14429659287) (lf 97926681079912863791333380) (lf 6913040483) (lf 3178773)) (node (lf 88521223381137) (lf 14832738501) (lf 7315742763) (lf 3309933)) (node (lf 97318390292645) (lf 531476438915366982) (lf 140203773452463) (lf 548904))) (node (node (node (lf 1302673) (lf 15302516836) (lf 1302673) (lf 1302673)) (lf 1564735) (lf 139103322218701) (lf 1153061709118554302)) (node (lf 1269787) (lf 117661570236615) (lf 59380406698020) (lf 3309861)) (node (lf 3422871587) (lf 1712209) (lf 62129722712109) (lf 13422362631)) (node (lf 16040468655) (lf 136903762043093) (lf 8892402629997261095088) (lf 109962706092076))) (node (node (node (lf 10805715081) (lf 136353669906516) (lf 10805715081) (lf 10805715081)) (lf 140200551866527) (lf 12913153249393756454942) (lf 141304224751809)) (node (lf 990879889489084564) (lf 8560226109437932765320) (lf 61029808365639) (lf 3309887)) (node (lf 25841275035683) (lf 132506252353681) (lf 132507057873125) (lf 109961363914776)) (node (lf 3959840803) (lf 136904298930329) (lf 1859795) (lf 13893058618)))) (node (node (node (node (lf 188423) (lf 136352327729216) (lf 188423) (lf 188423)) (lf 16711622809) (lf 14832853147) (lf 16980598971)) (node (node (lf 1286293) (lf 138553901154406) (lf 1286293) (lf 1286293)) (lf 1153027619828400288) (lf 141302345490593) (lf 3326211)) (node (lf 35736342749209) (lf 1679437) (lf 132506789404873) (lf 3293523)) (node (lf 129204361732267) (lf 46734747664404) (lf 62129856929839) (lf 14228357204))) (node (node (node (lf 112710479126669) (lf 117661166649416) (lf 112710479126669) (lf 112710479126669)) (lf 104466155389082) (lf 12839492374438441861196) (lf 141304224653533)) (node (lf 1253401) (lf 125908377215173) (lf 6913024035) (lf 3227927)) (node (lf 106113677861009) (lf 14832738445) (lf 4501501009324950700074) (lf 3285391)) (node (lf 130303739076749) (lf 531476438915268630) (lf 62129856946257) (lf 14227767336))) (node (node (node (lf 1695919) (lf 16107823216) (lf 1695919) (lf 1695919)) (lf 1432179320012783646) (lf 121510330736797) (lf 141304359002361)) (node (lf 102815008792731) (lf 44535120453701) (lf 128108474425509) (lf 3326247)) (node (lf 1351717) (lf 53331750363153) (lf 68727060930661) (lf 15033171975)) (node (lf 12819226791) (lf 123709622509721) (lf 1007735) (lf 117659287601196))) (node (node (node (lf 14027071633) (lf 125358687682646) (lf 14027071633) (lf 14027071633)) (lf 35738356260897) (lf 140202833862815) (lf 141303956250849)) (node (lf 2214846491) (lf 630851) (lf 531481387455791142) (lf 3195205)) (node (lf 10847144907794593103878) (lf 5839167571) (lf 130307900350637) (lf 117657945423896)) (node (lf 1507492) (lf 9150593986187843240088) (lf 7986798679) (lf 125356808634426)))) (node (node (node (node (lf 22541666164741) (lf 1695811) (lf 22541666164741) (lf 22541666164741)) (lf 1531963) (lf 14698569883) (lf 16846250171)) (node (node (lf 117108525703317) (lf 17047617648) (lf 117108525703317) (lf 117108525703317)) (lf 811075) (lf 141302345441441) (lf 3178765)) (node (lf 53328528744465) (lf 5436448781) (lf 136904835899593) (lf 3277149)) (node (lf 1417261) (lf 121510599237829) (lf 132507192090855) (lf 15436316774))) (node (node (node (lf 253969) (lf 17047289928) (lf 253969) (lf 253969)) (lf 1126004372998013082) (lf 139103322218715) (lf 139105000063196)) (node (lf 18143619751945) (lf 125358554284229) (lf 15772459235) (lf 3277083)) (node (lf 8264866511433774596240) (lf 663631) (lf 15906726059) (lf 3187075)) (node (lf 1433647) (lf 122609976533143) (lf 7584202832) (lf 15435874344))) (node (node (node (lf 2214731789) (lf 16913129596) (lf 2214731789) (lf 2214731789)) (lf 12953575583) (lf 8265136760400524181660) (lf 141304358969585)) (node (lf 120409073885339) (lf 40136872591368) (lf 130307766132901) (lf 3309875)) (node (lf 24741763391493) (lf 101553901283135817486237712) (lf 68727060930605) (lf 16912449543)) (node (lf 132503030849709) (lf 123709622493385) (lf 1007715) (lf 131952938975276))) (node (node (node (lf 1269909) (lf 138552827412566) (lf 1269909) (lf 1269909)) (lf 4362567712) (lf 8265145767599913156766) (lf 9482770506747171700960)) (node (lf 4228112411) (lf 876623) (lf 131407143526567) (lf 3342663)) (node (lf 22542538801160) (lf 14430150867) (lf 132507057823917) (lf 131951596797976)) (node (lf 12819308711) (lf 1794139) (lf 140754200363192) (lf 138550948364346))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc52453c2b70745 0xe4a454c44708b6 0x1fdc3f888ab854a 0x4ac02c48ad8fd6) (w 0x182c31748af8266 0x1a3439e87049163 0xaa4459c005060e 0x22de04581fc916b)) (q (w 0x22e622184550629 0xf2245dc2110bfd 0x1a3c34648bd870a 0x1d04352468d800a) (w 0x1a3e002804d0d16 0x5ec45fc07d0411 0x230e26185f09183 0x129a462c0ab0411))) (q (q (w 0xfa430048c786de 0x48413d48c9842e 0x23360ce81ba9197 0x233e2bf816909cd) (w 0x1ab203dc03500f5 0x1bfc34cc04d0d32 0x6f601a81bc8d5b 0x1a6a468c0a303f9)) (q (w 0x13401686a30e7e 0x1a6e1c183a4805b 0xdfc1e04095812a 0x2356123880491a7) (w 0x235e22884410629 0xc5246cc3810be1 0x116431f48db8b0e 0x237e04d81fc91bb)))) (q (q (q (w 0x81a470c3830be1 0x5a40fb48e38156 0x137626e85f091cb 0xf12473c09b03f1) (w 0xfa430148e986fe 0x13841d348eb843a 0x14442ff48ed8bf6 0x23c628d85fe91df)) (q (w 0x18f2479c6110c75 0x15e445c48f588b2 0x17f245cc63b0c7a 0x11341d248f78a36) (w 0x1a943a0870291f3 0x180247dc04d060e 0x8440fc48fd879e 0x240604085f091ff))) (q (q (w 0x24c0fd490383f6 0x81c0eb817a920b 0x84430049078412 0x236e2ba88da9213) (w 0x219c439866110dd 0x1e0c32d87789217 0x243e32d880e921b 0x7e2488c3830111)) (q (w 0x26c48849138126 0x1af63a086bc922b 0x180a48bc377072d 0xe041d2491987e2) (w 0x247612d823a9237 0x73448fc10900b1 0x2486130864e839b 0x22e2491c4af09a1))))) (q (q (q (q (w 0x182c31848b98c22 0x249e1c183a6924b 0xf12494c5650c5d 0x187411f492b859a) (w 0x24b62d2864e847f 0x162497c6110c71 0x9cc10349318b52 0x5a42c484e69267)) (q (w 0x24de25e84e4926b 0x17f20e9c1d300b1 0x96410349398cae 0x24f621784909277) (w 0x996131826500b1 0x1e9c3c4865b1171 0xc5245cc79b0f4a 0x2506309893f8c2a))) (q (q (w 0x81a4a1c5210bf9 0x4240e9494584d6 0x22920e9c23b047a 0xe924a3c6170c3a) (w 0x27c4a4c45906fe 0x252e2f683c2813f 0x196c4a6c4750ca1 0x14d629a8230929f)) (q (w 0x18f24a8c2410ffd 0x1c0c18349538cae 0x255616683c88e07 0x1392479c65d11e5) (w 0x10941d44957856e 0x35c134823a92b3 0x257610781f892b7 0x257e16f806505b9)))) (q (q (q (w 0x13324b0c3770765 0x5124b1c52b0a62 0x24fa0a0c141009e 0x190431e85710b02) (w 0x8ec20e8654828b 0x25961ad85c0927f 0x133a4b3c7410d15 0x1c041834969895e)) (q (w 0x73c02c46898d12 0x160418a470180ea 0x1624b6c57112d7 0x24b24b7c1e903c2) (w 0x17ac327492d8c22 0x25ce130850512e3 0x25d62b784bf09c9 0x13a24bbc0ad00b1))) (q (q (w 0x12f415b84e98a26 0x25ee1c083a892f3 0xe8a4bec09b0751 0x155c317497f8572) (w 0x1aa439b86ec9303 0x25ea376c04d04ae 0x19e42ff497b8886 0x177c31749838a36)) (q (w 0x144c2844985899e 0xb824c3c4bd059a 0x93c105498986aa 0x133a4c6c2791317) (w 0x30a4c7c6330bbe 0x7440ce49918052 0xc1c3498706833b 0x9e2383c71f0d27)))))) (q (q (q (q (q (w 0x57c0c149938482 0x265e01c80f4932b 0x18024ccc029018d 0x2bc10343dd87ba) (w 0x2676152839a9337 0xe5a4cfc2a5122d 0x133a4d0c4d10bca 0x3024d1c4af0ab6)) (q (w 0x5b40be49a58242 0x26a615284d2934f 0x7da4d5c4af0999 0xddc1c949ad82ae) (w 0x26c60148182935f 0x1242382c705060d 0xa944d049b386aa 0x26de10881f6936b))) (q (q (w 0x32a4dcc50f09cd 0x5a40fe40cb8156 0x26f610c89129377 0xe524dfc07d03f1) (w 0x25c3d349c186ee 0x18444e2c1f91387 0x7da4e4c20d138f 0x75c10349cb841a)) (q (w 0x230603e88c10412 0x273e2ff89cd8a32 0x134386873f0d45 0x93c0b6820493a3) (w 0x87448949d382fa 0x7e44e6860293ab 0x275e30887a6939b 0x7e24ecc24f1335)))) (q (q (q (w 0x269c4c649db812e 0x272440d80ef0106 0x218c45481570f8e 0x7cc4eb86110c26) (w 0x45413f498d938e 0x272440d898d13bb 0x269c105498d8c22 0x20c0ab87c7049e)) (q (w 0x9043f2803901e6 0x272440d8801131a 0x22a44e381f31282 0x275c308861310c6) (w 0x3d408a827d0c2e 0x263412087e50072 0x206c4a086171002 0x184c43188a91392))) (q (q (w 0x271c0f989d70c22 0x7cc4e181fc83e7 0x14642fe41f38c22 0x3c403f80f49283) (w 0x270e05181f8931b 0x81a4e3c4af09e5 0x1a9402649c98422 0x275e04d83a48d4b)) (q (w 0x1624efc0a30f4d 0x13da0eec1e303ba 0xf5430049e1858a 0xa41aa82e293c7) (w 0x26ae15289aa93cb 0xe524f3c16d0411 0x12dc45949e98bc2 0x90c45849eb896a))))) (q (q (q (q (w 0x27be121863093db 0x82410381d7123d 0x27c62a4863e923f 0xc1a4f9c16d0415) (w 0xdfc1fd470b8e16 0x14124fac3a90756 0x9ac32749f78b4a 0x1a7639e869c93f3)) (q (w 0x1be24fdc0a50769 0x1a1c00246f98e7a 0x119c1d746878e7e 0x150c0cd49fd86f6) (w 0x29423283c293ff 0x280e25e89f69403 0x1186231830b08c1 0x5fa231c51d09c9))) (q (q (w 0xd542e04a05803a 0x28261bb83b4940f 0x18c4505c5e10725 0xd341a385d2941b) (w 0x9c41398058941f 0x97c12e80589423 0xcbc19582ea9427 0x285e05283b2942b)) (q (w 0x175419a85390629 0xe3c2684a198ba6 0x252c328438f8bca 0xbca4a5c47507a6) (w 0x15cc2e842f3803a 0x16942e94a1b8b42 0x235c3c54a1d8a2e 0xa4e12d829291af)))) (q (q (q (w 0x1ea50fc5850ba1 0xc3c22e407b86da 0x105c11d436d8612 0x25c44fb4417882a) (w 0x1cdc3544a218b4a 0x1f744c387da8d53 0x289634486f49447 0xd3c513c5930b7d)) (q (w 0x28ae2d5864e9453 0x134351873f0d85 0x28be1c78392945b 0x28c630f85390c9d) (w 0x8e2519c5a10c9d 0x16251ac61f0332 0x2bc1e34a378fde 0xcd419b81ba9473))) (q (q (w 0x10542088650866f 0x28f605a82069477 0x1ea51fc2a10725 0x187c11c407b805e) (w 0x290e069822e9483 0x29160f381df00b1 0x732523c0b3040d 0x10bc31641cd80ea)) (q (w 0x292e23286549493 0x12526c2a505bd 0x187432a468b8d16 0x144b386b4949f) (w 0x1aa6354804c92cf 0xb342824a518d72 0x29564f4863094a7 0x129a52bc3c9108d))))))) (q (q (q (q (q (q (w 0x27fa514c6531452 0xd2c23f49ff83aa 0x16ce1a685b288ff 0x16c2240c34b0901) (w 0xd1c1b945b1869a 0xdc61a3837086e7 0x293a380c34d0e01 0x5c0544a4f84d6)) (q (w 0xd8619f83608153 0xb1a1aec33f06b9 0x6c16442c78036 0xb2e00d82ca8593) (w 0xab2015c0150055 0xa6415842ad8532 0x11be1a1846e8563 0x11c2236c34308d9))) (q (q (w 0xd142ce44718686 0xabe14c82ae8b3b 0x166a1afc33f06bd 0xa7c25d459b868a) (w 0xdf614e837c8977 0x5da0bac01902e9 0x1fbc46b41778032 0xb600a802c91af)) (q (w 0x27aa49fc621127d 0x283c50c49eb853e 0x286625e85f0941f 0x1234bc6970009) (w 0x1a5400246918d22 0x1a56353804c800b 0x132351c6a30099 0x1b7c0f8404d8d56)))) (q (q (q (w 0xc1e384830683e3 0xdf2353c71506f9 0x1ca425d437d8e2e 0x1aae39f87308977) (w 0x1b82351c73f0d45 0x1d0437b46df8e82 0x1bde3a0871a8dc3 0x1a2a384c7410e59)) (q (w 0x1d04381468b8e82 0x1a9e3a086a68e07 0x1ac237ec73d0df9 0x1cf435b46b18e7a) (w 0x1b3639e86cc8d6f 0x12ea369c73d0da5 0x1cdc34844bb8e7a 0x1639280048d23))) (q (q (w 0xc1a026c7250099 0x1c941be43078e4a 0x1a8637986a086fb 0x1b0235dc6f30d75) (w 0x1bcc36446c18de6 0x1b5e37986d68d93 0x1b9a36ec6f30db9 0x1bcc37846e78de6)) (q (w 0x1a5e37986968de3 0xb22163c29b058d 0xa6c16542c98536 0xb1e1a082c68597) (w 0xb2a164c3410591 0xd2416842cb8682 0xb3e1a482ce85a3 0x22e2169c34905a5))))) (q (q (q (q (w 0x66418a46f38f2a 0x155c3e047159086 0x12cc2f447178f7a 0x1c9630e891c8e37) (w 0x9ac394c61d0471 0x1884071823a8e5b 0xcd419883a88e63 0x6ec19983a88e6f)) (q (w 0x8fa19bc737066e 0x12fc2f8423f84d6 0x1cfe31084228e7b 0x1d062d584c10a8d) (w 0x209442487570d1d 0x24762f683a49173 0x29663d987af0d1d 0x5aa52dc5ab0a09))) (q (q (w 0x5840c14a5d89be 0x7b602781ec94bf 0x1e24530c2410f15 0x268e0b089a294c7) (w 0x29961a086ad0595 0x1232533c16112d1 0x163418a4a6988ca 0x18f432086130c2a)) (q (w 0x2626014898894d7 0x1702536c157116d 0xe442484a6f8a92 0xa41aa899905c6) (w 0x29ce28a85fe94e3 0x17f253ac0dd0629 0x202418a4a7787b2 0x29ee2c6857914f3)))) (q (q (q (w 0x29f633786571035 0x25ae3e9896b0fbd 0x552535c84314d5 0x3ba53fc189096e) (w 0x16342bc885b14ea 0x9408f80c69503 0x64406982309507 0x13435486db0d7e)) (q (w 0x2a1e25784f6950b 0x1bf634a86fd0591 0x17c2544c0970ec5 0x23040fc4a8b870e) (w 0x5ea546c21109da 0x195c3c24a8f89da 0x2a4e2a486409523 0x7cc31e4a958b82))) (q (q (w 0x1de41aa8a94952f 0x18041ec876f07aa 0x26b42684a958422 0x1df43bd82a5095e) (w 0x2a543bf85150a36 0x17fc30083d90ede 0x26b42674a958422 0x1df43bd84af1526)) (q (w 0x120c1fa85190a3e 0x26a254cc5ff0c02 0x240a4d6ca93135a 0x7cc31c84d509be) (w 0x1dbc2ff89ad0ef6 0x180454c877907d6 0x13565488a950422 0x240e2a485930b75)))))) (q (q (q (q (q (w 0x26b6213842d0e15 0x281a0e7c1cf0b61 0x7642d94a918ab6 0x24aa549c5050a12) (w 0x55c4db4a95870e 0x2a6e10889da9533 0x9f40908a9d8f36 0x2a6410889d30cda)) (q (w 0xa9417144d589aa 0x26fe4df89c893a7 0x29f254cc0b31391 0xd542df44d589aa) (w 0x8444ed87a0953f 0x2a8e090827c9543 0x16c2552c1210f35 0x5842674aa78a72))) (q (q (w 0x190452e89b69553 0x2a5a4dbc2110bfe 0x215c18a44d589aa 0x2aae2c1858d14bb) (w 0x1a5c389496b92d6 0xd7c344870c8e27 0x2abe01c898c955b 0x184c30a8ab1862a)) (q (w 0x5c00a80c29567 0x2ade052820a956b 0x97c0ee4ab982da 0x85455dc2970522) (w 0x2afe32b8872957b 0x135455f8a6b136d 0x228c32d888689ab 0x26de120827f0242)))) (q (q (q (w 0x29ae30985750c7d 0x2a024dbc9b70fc1 0x216c559863f012e 0x12b40b685069503) (w 0x1e8a559c4cf02fa 0x1e043fe89b71502 0x2a060b581fc936f 0x2afe10689db0f45)) (q (w 0x2b0615a851309c9 0x26de4db8abf102d 0x2afe106816b03ed 0x5124dbc9b7152d) (w 0xad4231414590b6 0x824141820a88c7 0xde421383948413 0x152c25884ce8507))) (q (q (w 0x135626a89b69587 0x1e924dbca9b0f49 0x48413f4ac5812e 0x97e12f896e958f) (w 0x2282564c2c505bd 0x1e1a26ac4d5136e 0x1342565c21113b6 0x184c31f4acd82ae)) (q (w 0x3740fe8315036e 0x1ed407780f50072 0x2b463da8314959f 0x135626a8acb0f85) (w 0x134c569c2a90e05 0x58c3454ad59586 0x2b4c4d04ad782b6 0x17a2569cad71586))))) (q (q (q (q (w 0x2b660ad84b3071e 0x2b6e35486b90151 0x1a256cc1ef15b1 0x17a256ec02506b6) (w 0x49a56fc29d053e 0x259c0544ae1945a 0x934117496786ee 0x2b8e0f781590292)) (q (w 0x2b4a56ec11f15b9 0x2b643454ae58506 0xe52572cae5011a 0x9f2573c3790802) (w 0x2ad43474ae9823a 0x162431f4aeb95be 0x2bbe3f2889315db 0x19ce32e8673113d))) (q (q (w 0x19cc40d86591029 0x2bc612882788ce7 0x7c579c0a90185 0x1bd435c82af15eb) (w 0x2bde55a86a30d52 0x2be6424867110a9 0x2bee08b825304f5 0xe5a57ec14d02f9)) (q (w 0x276a57fc29d0532 0x2c0e3d08b01841a 0x2a435a86bd01a5 0xc8421b4b058506) (w 0x11b41bb8917072a 0x1a8c35487190e46 0xc841cb446d95ce 0x14b42dd4ae7872a)))) (q (q (q (w 0x2b9c3818b078a62 0x2c261418aff0bd2 0x2c2e1a8842d0915 0x63c06982550461) (w 0x2ad41418aff0d16 0x2c2c3818af50d7a 0xa0c584837708e2 0x7c0c14af595fe)) (q (w 0xe5c3458b098026 0x2bfc57a85e703de 0x1c8c352804d0dde 0x2bd655a86a90d72) (w 0x17843068ae70e05 0xa0c57f86a515ea 0x19744034af5956a 0x13240be4b0d90c2))) (q (q (w 0x12ee2cc81c70976 0x16ec1aa84c7055d 0x1c1437a84bb0b7e 0x5f225dcb070d12) (w 0x52e25d816f0296 0x16ec1aa854b055d 0x1c1437a85970b7e 0x17a40f7868d0d0e)) (q (w 0xe5c5738b090296 0x52e55a828315fe 0x5bc0be80d315c5 0x1b041418aff0d2e) (w 0xa0c57f870b0dce 0x13264f885ba8977 0x7c25d4ae38b2e 0xddc2388af31616)))))))) (q (q (q (q (q (q (q (w 0x1ad455a82830296 0x2c1406044bb8e42 0x12142448227075e 0x132c0b085c1049a) (w 0x70c0e382c902fa 0x1b9c1ca81c90b32 0xe5c58482af0e16 0x2bfc57386890dea)) (q (w 0x71c2df44858506 0xa41aa81810d6b 0x6340b7815495e7 0x12142dd86970996) (w 0x1c2c34486f5055e 0x17841cb8ae71612 0x1bec25d85e30bbe 0x2bcc55a828315fe))) (q (q (w 0x1704191839a831b 0x1c0c242c351085a 0x19cc57a8ae3031a 0xa0c57f81f3161a) (w 0x17a40f7868c8977 0x2b9c38182af0962 0x2c1e1418aff072e 0x1c0a585c3770151)) (q (w 0x2c2c5738b070c1a 0x1aa434a86f50d72 0xa0c57f86a30d4a 0xcfc1a1848e960f) (w 0x269455a8b06961f 0x2c3c063801f1332 0x94413e4b118242 0x12ec0908b111627)))) (q (q (q (w 0x7bc38d82ae8977 0x1c2c34486970dea 0x14d629a85e89623 0x8b458ac5330b75) (w 0x2b0c2a58161049a 0x1a1c37186f5055e 0x2c4429a81ef0d1a 0x93229acaff072e)) (q (w 0x2c5e37386970312 0x63c12680050dc9 0x8ac58b870b0316 0x2bfc29a85e70462) (w 0x9340a682268a6b 0x56c267855b02fa 0x1b9c34b86f5055e 0x18341cb870b0d12))) (q (q (w 0x14d42f185df0bc2 0x10b413e8aff0ce6 0x40c07e801f091a 0x266406080c70202) (w 0x2ad425d80490232 0x132c0be42278506 0x12ee2df85c1038e 0x7240be84cb0b75)) (q (w 0x61c1264535838a 0x2c1429a82310456 0xabc25d84890182 0x1a9437386f515e6) (w 0x2bfc381870b0d12 0x1a2a126cab50506 0x2ad456185e382b6 0x2c144c482ae960b))))) (q (q (q (q (w 0x1a8c3528a650dea 0x7cc1268ae3156a 0x17743398b0915fe 0xe542f985f50bae) (w 0x89c2ed8ae7072e 0x133c2f186a4849b 0x26642a4825115ee 0x5c31f827d1612)) (q (w 0x17d42ec81f30182 0x2b8e238848e8bc7 0x1aa4386872306be 0x2664582cb130d46) (w 0x19643ad4b198242 0x4842f14b1b8ec2 0x2b9c1cb8aff049a 0x2c3a126c2270bb6))) (q (q (w 0x2c7658685e38242 0x2c7e129811904f9 0x1c2a590c01f018d 0x18fc58b8549162a) (w 0x8ac11880c7003e 0x19cc060810101fa 0x9340228119163e 0x17742eb85db15ce)) (q (w 0x7cc57f8283044e 0xd742e04227963a 0x18fc3868549049b 0x1aa42cb8692962b) (w 0x132626484370e3e 0x26c40c081470d15 0x1a8c3528b150052 0x59a58fcb0904a2)))) (q (q (q (w 0x26c42ce818102e2 0x2c5439c8029054a 0x7cc351804d0d96 0x1a1c58a4b239612) (w 0x8c40c081ef0052 0x16ec59181c3038e 0x2c7c4c9863f0a92 0x1324182860f080e)) (q (w 0x7cc1ca83971612 0x2c2c4c844c995fe 0x1a8c3548b150d72 0x1b040694b15956a) (w 0x165c0e1870b0462 0x94431f85490b76 0x179c2f08379162a 0x2ad457f81f30992))) (q (q (w 0x9445288b0a8387 0x132655a80c104fa 0x7c345814915f9 0x34c054822f0186) (w 0x1a9435486bd0d72 0x52655a825104ee 0x1ae618d83190735 0x18fc2a486c18b82)) (q (w 0x9f20e1c1f30386 0x16fa528c253022e 0x70c585c33f068a 0x196444241c394a2) (w 0x19c44454b158cb6 0x206a58fcb15113e 0x19d4445490f921e 0x70c48746758cba)))))) (q (q (q (q (q (w 0x70e1138b1f0cea 0x243c113c11d018d 0x70c0128a830cea 0x3d43ce41c389aa) (w 0x1f5a591c169036e 0x133c59187cf1446 0x15242ec85f50be6 0xdd450c47cf82ae)) (q (w 0x2c8c2f487db0fba 0x1a2c572815102e2 0x5b435287cf15be 0x7f40ab817d0032) (w 0x18fc538854912ca 0x94411282410442 0x484528827d04fe 0x2bbc32c87de82a3))) (q (q (w 0x2b7c3458ad91646 0x60c0b680290f9e 0x7f4352815702fa 0x94411282530c7e) (w 0x9fc13e82410442 0x2c6c0f9808d0116 0x1f761af84908f9f 0x2c740a881210f9d)) (q (w 0x546045808d03e6 0x60c3e7c15703f9 0x22c0a880251433 0x288e234848c82a3) (w 0x1c2c34684270d2a 0x6b42998b17029a 0x5f43e581c70352 0x3d40ab8031036e)))) (q (q (q (w 0x1d343c6880303fa 0x8340fc4a718a92 0x16ec1a88a7115df 0x7cc31f85490b82) (w 0x2fc50c4a718ce6 0x2340458a71162f 0x17041ad8151163a 0x544339863f0a92)) (q (w 0x54062415183e6 0x2a40624a71802e 0x2c76213848c9637 0x16720bfc02902fd) (w 0xbdc17d868b02e2 0x134386873906ba 0x71c00a86a50d46 0x26c40c1817d067e))) (q (q (w 0x15240ab85c10b76 0x1e9a591c63f03fa 0xea592c79b0cb6 0x2c8c0db833900b6) (w 0x2c9407a863f03fa 0x2c7c33a890f14a2 0x2fc0c1433983e6 0x2c8e0fe827d02ae)) (q (w 0x2c960c180bf04f9 0x2c9e3ec81691105 0x22c04681510671 0x9f20a8c4d50386) (w 0x1c120e1c2530236 0x1a2c34686a50b2e 0x1d9c0a681a88673 0x55c01881b702fa))))) (q (q (q (q (w 0x152404b81fd01ea 0x5f400581809653 0x1b4c2ca81768017 0x71c35286950e06) (w 0x16ec1a883390016 0x152459489650b82 0x1d0c3b682830c7e 0x1dac3b181c30ee2)) (q (w 0x1d9c12081ac8b2b 0x15240ab8031036e 0x1dac31f81fd01ea 0x1dfc3b185950116) (w 0x197432d86590ef2 0x5f22cac78503e6 0x1652594c16d02ae 0x404376415182a2))) (q (q (w 0x1b640c945958182 0x6a40a685330d1a 0x5f401881b70f92 0x7f43c5815701ea) (w 0x7242ca808b011a 0x18fc2a489650b76 0x7cc3f687e90e96 0x1fec3b4812104fa)) (q (w 0x200432d86590fea 0x64e0128226829b 0x27ca0d4c1571361 0x4040604227849e) (w 0x272a36cc1190b2b 0x56c26749f382ae 0x1f9c32e88009657 0x22c577414d829a)))) (q (q (q (w 0x5360a8814c965b 0x25820a8c0250305 0x161c52e4b2f8bea 0x71c0be4a5d8af6) (w 0x29e42c088149663 0x2cd62bd86389667 0xc520a6c14d152d 0x1194246843907fe)) (q (w 0xd442c986f70caa 0x25942e085bb0d4a 0x18fc2a4858d0af2 0x9f43ea824f04a2) (w 0x2b1c09081c30482 0x1964405886710da 0x1d4c308865d0cb6 0xc520e1c8411086))) (q (q (w 0x70c4394b379086 0x5343ba8a970fe2 0x70e04b81fc829b 0xce259cc85f0629) (w 0x2cee2dd85c10d72 0x1a241cd8719086d 0x2cec2ac854b0996 0x56c0fe808b0326)) (q (w 0x1a9259ec15702c6 0x2cfe2dd8ad5038e 0x1c3c352835d0d69 0x1ad659f85590e06) (w 0x26c40be8183004a 0xd7259ecb3d1586 0x17040e389d193a2 0x5c43464b3f8b76))))))) (q (q (q (q (q (q (w 0x13434a87390b3a 0x5bc3464b41838e 0xd74388870d0d46 0x7c0128b410b7e) (w 0xbe44d8817d0306 0x55c0e14b43860a 0x1d7c59e8b43168b 0x120c528885d105a)) (q (w 0x17e42da82750d0a 0x1e0c3ff88710f4a 0x22ca59ec14d09aa 0xd725a3c5590a96) (w 0xa40128b498e26 0x2d0c35a4b4b85f2 0x2d360b481c28d6b 0x1e9459e8b4f9122))) (q (q (w 0x9841034b3d829a 0xce25a9c20d16a3 0x1d7c2dd85c106a2 0x17041ad885d105a) (w 0x1d7c0b1815b168e 0x8125aac85d105a 0x5b45abc20d04c2 0x1c0a5aacb5502fa)) (q (w 0x2b565618ad50ab2 0x3025acc0a516a5 0x2d6e08c8b59165a 0x2b4c0468ad90d19) (w 0xa0a569c6950d4a 0x19a44448b55165a 0x22225aac819114a 0x2d6e452866916b6)))) (q (q (q (w 0x26225aac81916aa 0x2b9c1cb8af714ca 0x2bd42ed85f50be6 0x12f42744af59506) (w 0x17cc1cb88970542 0x6f402c44e98bb6 0x11e421180d903ba 0xdd41bb854910fe)) (q (w 0x18342cb814b0b76 0x186c0df885f10ba 0x1c0c0c641bd8f4a 0x225c0b984f4831b) (w 0x152415a84eb097a 0x52c2dd8b390bca 0x6343068597037a 0x2bcc41e84e9090a))) (q (q (w 0x2174416875f15ea 0x6320a5c8911032 0x52c41e852909d2 0xa0c57a8af3090a) (w 0x20b43af86691112 0x2294448881910ba 0x2d544488169116e 0x52e40c87ff16b6)) (q (w 0x52a0dec5f309e5 0x5343c18871167a 0x2b0c2ce414b89aa 0x156c0b085bb12d2) (w 0x6ac0af8032916f 0xbec2a7818b034e 0x1b062b086c08317 0x264459ecab90301))))) (q (q (q (q (w 0xe5c0af82af0052 0x1b0438583791686 0x1a644c9824f158e 0x13439c88b70dea) (w 0x2944351869f0316 0x90413f811d15e2 0x22de0458b168317 0x1d7c120827f0316)) (q (w 0x2c5e3c1885d105a 0xaa43528ae5167d 0x71c01285d90bbe 0x5f40c184cf09a6) (w 0x156c0b085bb1362 0x55c4d3898695cb 0x17cc274887f112e 0x165c2dd44e98bea))) (q (q (w 0x13a40c6854f16ab 0x2bd41418af3107a 0x224440c86691112 0x1d7c416885d15ca) (w 0x206459688a50d82 0x1f8c58b881916b6 0x1e0c43887ff0296 0xcea0a5c4d5029a)) (q (w 0x199c40c418d8072 0x17d457388a51632 0x227442e875f0bb6 0x7c58344e98506) (w 0x9f44cc80c704a2 0x153e5418121134a 0x1b0640c86671149 0x1d7c54184e90a9e)))) (q (q (q (w 0x2292274c89d10ba 0x13a457ac8890cca 0x82a583c89d09d3 0x2c660b68b178106) (w 0x6025adc15b02aa 0x1b440128b5d82ee 0x2d6c346868b0d2a 0x9f412782510446)) (q (w 0x199c40c812104fe 0x17742ec85f3114a 0x2d7e42e882d0ebe 0x183430782a90e15) (w 0x12cc0ad8ad909a2 0x2b6634c86950d1a 0x1b04589c1211625 0x2174416875f15b2))) (q (q (w 0x262c5744b61811a 0x262c10488189317 0x604062816d014a 0x2d7c5b08025023e) (w 0x1e0c3d280ef011a 0x1e0c5838af50116 0x2d343f14209913a 0x1e0a5afc7a5160f)) (q (w 0x1f8a274c89d09d2 0x7f413f81690482 0x20625b0c7830242 0x2bd40458b6115de) (w 0x2274104889109d2 0xa941c887dc8413 0x294410444e98552 0x52c44e86c10f06)))))) (q (q (q (q (q (w 0x13540a688710ffe 0x60c0a381808297 0x2692360c68d0413 0x64c5288b1315b6) (w 0x2bd63af885d0bea 0x14ac0148b410301 0xf4c2df85c1107a 0x11d425384a5069e)) (q (w 0x21fc5848af51112 0x1d7c2ed85f5072e 0x64c528885d105a 0x12e45754af5914a) (w 0x89400f85e90e16 0x31c26482210d32 0x2b1c589828304fa 0x64c52884850242))) (q (q (w 0x2b4c56b8b42890b 0x64c52886a5090a 0x183c573870a8993 0x1324306c5e10c1a) (w 0x13260c98a510d32 0x602569cb471675 0x12ec2658b3f1696 0x2b4c17c8379072e)) (q (w 0x1ad40be4ad382b6 0x64c5288ad31586 0x56c4b383968d6b 0x1ad44c889b1054a) (w 0x58c0c146b594a2 0x132435a8ad3803e 0x1d7c0c54485890a 0x2244583885d105a)))) (q (q (q (w 0x20b43af8af5090a 0x1ffc44e87a510ba 0x2d6c346418b8f06 0x2c4c13e82230d2a) (w 0x1d7c56e8121158e 0x1216528885d105a 0x129c25283d306e1 0x2844242888908ea)) (q (w 0x2b943f18039006a 0x217c42e882d0ebe 0xc444e87a514a2 0x21fc45285d90bba) (w 0x90413f43718bea 0x5a40c187e3017e 0x22c3c181fd02ae 0x2b745898ad8890b))) (q (q (w 0x43451444c9811a 0x2944c5410d88ee 0x4740c080c502da 0x1640df8ad9004a) (w 0x2174416875f021a 0x22943c1808d10be 0x1f8c01a84c91112 0x12144488ae506e2)) (q (w 0x23407780f50062 0x20b43af818b0116 0x22743d28a5110ba 0x2c12086c7830ffe) (w 0x11d444481210506 0xb3428285eb0c9a 0x21743af883d0a2e 0x169443f81930b6a))))) (q (q (q (q (w 0x2844329418b914a 0x22241b8c475118e 0x16940c589990242 0x2b9c452887f112e) (w 0x217c2ed85f50be6 0x12bc0f785e88317 0xddc1d782c90d1a 0x129c232847510fe)) (q (w 0x2b5c4da883d06d6 0x1a5435286ff0c1a 0x2174416875f0d32 0x16401a898c890b) (w 0xa44e944c988ee 0x1ad61a7836b107a 0x264c3d284c90fc5 0xaac24281bf04a2))) (q (q (w 0x129c23a887f122e 0x22940c9885f0d6a 0x1ffc0c5854f1112 0xca242c75f10ba) (w 0x6240d381a5064e 0x904347832782b2 0x20b43d28b4f0fc6 0x21743af86a30d3e)) (q (w 0x2a1235ac7830326 0xde421b814905f6 0x245c1cd815f0bce 0x1c645848183072e) (w 0x64c34c860d0d46 0x1ad400f80c70002 0x1e0c42e882d0ebe 0x264c5af414990e2)))) (q (q (q (w 0x1214448814904a2 0x62c42e875f0a9e 0x1e0c3ff814b021a 0x52626a814d10e2) (w 0x5220c5c475094d 0x5343c187ff14a2 0x186401c8b388293 0x193c07a87e308f2)) (q (w 0x9fc12782410ca6 0xdc4444812104fa 0x17cc43f88970b4a 0x1e94045885f0bea) (w 0x2cf406244378f06 0x224456c8025090b 0x2c4c13e824f16c2 0x2174416875f0242))) (q (q (w 0x153e3c1808d0116 0x2e40c0822704f9 0x21fc4b080a50176 0x1a5205dc46508ea) (w 0xa450c4227823a 0x129c1b5883d0d6b 0x22c2a788890176 0x294445284370f06)) (q (w 0x52c3ff810d0292 0x13540a6878310e2 0x98410682908177 0x5264528819021b) (w 0x265221bc20d03e9 0x97c148454f803e 0x52212fc20d052e 0x2ee0a5814d0176))))))))) (q (q (q (q (q (q (q (q (w 0x2b8a0a4c2610ca5 0xb435482db0e46 0x15244b28a51001a 0x176c2fa83970c7e) (w 0xa0c0f987470f66 0x52e5898121018e 0x1adc00689170151 0x25920a6c695005a)) (q (w 0x12e42f4471993e2 0x1c0c1bb8a5903de 0x26cc247842d08e2 0x18340a6802106aa) (w 0x1a9435486990e46 0xa0c3d787470f66 0x2c4c09080c7134a 0x1eec0a5871914a2))) (q (q (w 0x1f143e381f30cb6 0x62452c40218f82 0x9fc0d2811d030e 0xc40ab824114a2) (w 0x2b3c07a81fd0f52 0x84045808d0f0e 0x863b287c50e8e 0x843d68b010f0d)) (q (w 0x8432c87c68043 0x1f12010c7b70f8a 0x2ec3d58021152e 0x1d6447d402189aa) (w 0x23ea018c84d104e 0x52e3e887490f9a 0x53655a8aff11f5 0x51c34a86cd02cd)))) (q (q (q (w 0x2fc0c081830032 0x10ac585814d011a 0x18c42af855d0a9a 0x9fc08e8af10c5e) (w 0x90c305898114a2 0x61e5a687d4828f 0x21a43cb862f0abe 0x51c121860b1302)) (q (w 0x12f428984e6834b 0x139e5a485c089ab 0x2664063801f004a 0x1b142cb87028c1b) (w 0x1e32366c12715c2 0xaac5884719812e 0x26a426985d90bca 0x7f40ab84cf1586))) (q (q (w 0x18b421584330e32 0x201c30588110aae 0x1c4a463c74d1006 0x2644061835d003e) (w 0x16ec03386cd01f2 0x2d3446347138b82 0x231e12287cb0f1a 0x18324c5c4b31655)) (q (w 0x18364c58a7115fe 0xa7c4cac4b11165 0x18340468391099a 0x16e2306c98b14e2) (w 0x18344e9c33f068a 0x18b4217842b0866 0xd72306c60b0aae 0x27442e04a198e1a))))) (q (q (q (q (w 0x220c33488929453 0x182c316842f14a3 0xaba567c60d14b3 0x2664063839b003e) (w 0x1a2437a8b2d15af 0xe5256ec827109a 0x2b8e1bc8ae1965a 0x15742a6862b15ba)) (q (w 0x1c4a567c60d159e 0x2b764c58ab515fe 0x10ac21989d3165a 0x182c2ab862d085e) (w 0x2b9e03385c095cb 0xe6a575cb09055d 0xc45798aeb165a 0x1a2437a8119023e))) (q (q (w 0x2b8c5288827109a 0x29642ae854d0c56 0x139a413cacf15ca 0x9400f899914e2) (w 0x3f41184a59818e 0x14dc2cb8a290202 0x29640f784b9031e 0x94060899914e2)) (q (w 0x1c3c126418f818e 0x944cc818f0e06 0x289456b418f818e 0xe4a29bcaff0506) (w 0x26c2512c29d0532 0x1b2e34386cb02ce 0x1a2457986f515d5 0xd0c2454a2991f6)))) (q (q (q (w 0xa0c5144a59867e 0x29645128ab50736 0x5a404b87889453 0x2b3e1068aef03ee) (w 0x2b8e07d80f70461 0x1c4c366853303de 0x14ce4e98ab50b76 0x8245758b090d95)) (q (w 0x157431646cb804a 0x2b3c41346cd8866 0x28a2389c245118e 0x296454185370232) (w 0x7d40da828c8a6f 0x18b42158adc83eb 0x201c40885570c1a 0x63a413c60b0d9a))) (q (q (w 0x10ac4e98aff0d9a 0x13320c7c60b0c5a 0x20444c588c7932a 0x8224cac8030e9a) (w 0x29444084a29817e 0x2b965a6878c94a3 0x25c3cd4af38f96 0x40407e822a95eb)) (q (w 0xe5c48b85e70152 0x1a2435d86f5055e 0x2a600f8aff0e16 0x10bc5288acf15e5) (w 0x260431786310abe 0x30235dc60b0e26 0x12242e0471396b2 0x120c33f862d0e26)))))) (q (q (q (q (q (w 0x16d430585f90c46 0x10d233fc5571016 0x19a443947078e0e 0x19fe405867f10ce) (w 0x21a2389c02905bd 0x202c33f8a51959e 0x284c0fa467f848a 0x22c0fac035041a)) (q (w 0x3d442187d50f2e 0x9143cb867f0116 0x155c528467f9016 0x19fc305862f0abe) (w 0x840d286bb1016 0x220c33288928cff 0xd8417046bb911a 0x2bdc532870d0052))) (q (q (w 0x8a41cb82530d46 0x17742ed85f50be6 0x7f21b0c193156a 0x1f7a528cb2715ea) (w 0x299633287a1169a 0x29943f28b4d0f4d 0x15542a886bb14a2 0x215433288608d77)) (q (w 0x47413f4a659092 0x1d5c41288fa95e7 0x1d6c41488fa95eb 0x1d8441788fa8eb7) (w 0x2bd43ad866515ef 0x1aec57d8a6515e6 0x18c421783250856 0x182c1218af10c5e)))) (q (q (q (w 0xe444dd89948d77 0x1d6e403808b011a 0x206a4cacad30d19 0x10bc532c80f0cca) (w 0x2054305862d160b 0x122c08c8470960f 0x1c3c390835f0922 0x2704541899d0e06)) (q (w 0x2bf41184b138506 0x1774377815b04aa 0x1a9456c804d0d16 0xa4387835e84ab) (w 0x40c23480c50e06 0x95408c848d0922 0xe4a12acb13011a 0x132c3858ad986f2))) (q (q (w 0x9410481830d2e 0x35402c81bf04aa 0x3d40778035019e 0x201c589808b011a) (w 0x2994404874d1006 0x2d3440885510ac6 0x1f2c3c68b070c56 0x95640a860b048a)) (q (w 0x1a5a532cb4d1021 0x2c143184b0782be 0x182c35d881504aa 0x1aee333888a84ab) (w 0x2b3c4464b05910a 0x19f4334889e964f 0x7d407a4b05960a 0x215c3d087df03eb))))) (q (q (q (q (w 0x2cb62178b049657 0x224a59dc60b0c5a 0x2c9c3338b41959e 0x2d0e56787da964f) (w 0x2cec1228551164d 0x1cbc5898568964f 0xc8c5828a59060e 0x28941ca839b06f2)) (q (w 0x2cae0458b2a960b 0x218c3d381f50fc9 0x5400c8180968f 0x2cac3338b469693) (w 0x1cba595c08b048a 0x60a5a3c569060e 0x2cac5824b4b82ae 0x2cec122862b164e))) (q (q (w 0x1aee33e86ba960b 0x9545828b2d0c61 0x70c3cb42558c16 0x15443ea886902d2) (w 0x90c305862f0aaa 0x19944394b059016 0x2c14385842910ce 0x18bc3188699064a)) (q (w 0x90c5788afb15e6 0x20843a9860b1016 0x57c3464b059082 0x2c14333887282bf) (w 0x8433f825510da 0x1d9c5a6877a84ab 0x157c582c5570cff 0x90c30587630c5e)))) (q (q (q (w 0x19943c24b278ed6 0x10bc3bc8b270efe 0x1dac121860b0c62 0x2cae567877a964f) (w 0x1d9c3b9809703e9 0x2682596c2450ec6 0x2caa59dc2ab02c6 0x19f43bf85570abe)) (q (w 0x18bc318842f0ef2 0x1dda33ec60b165a 0x19f45934b2b8166 0x95601082550eea) (w 0x26641cb80f912cd 0x64c27382a51322 0x1c2a273c98b15a6 0x139c1c8869712c6))) (q (q (w 0x139e2dd8ad31316 0x139c33ecb4d0fed 0x120c3f687e90e96 0x1b3421587690fce) (w 0x17e42da86850c5a 0x91c3e4878b0c46 0xa415744e78fce 0x1a5c37c898b0412)) (q (w 0x4418c870b0e0a 0x181c3048393072a 0x1d2c27385e10c52 0x1da42e087ed0fd2) (w 0x45c0e488fa89cf 0x9e430386090866 0x2bcc317863504fe 0x1d2c2dd84e7164f))))))) (q (q (q (q (q (q (w 0x1f9c3b487ed0fd2 0x3bc01c8a7489cf 0x29d63f7809701ea 0x2cec45987c90a52) (w 0x262c3f687e90e96 0x2341c888c6965b 0x1fa43a5898b165a 0x18b421584330fda)) (q (w 0x22d2596c769118f 0x182426683950022 0x177c2f086290c0e 0x2d343fb898b165a) (w 0x1d2c123878b0f92 0x1fc43f387ed0fd2 0x1fd2596c2550042 0x2d3e400842f0cca))) (q (q (w 0x139c3fd8b2d0c6a 0x139e12a87f10042 0x2cb63e48b4d0f15 0x9f25acc7e7048e) (w 0x53408b80c10202 0x35401a8a37037e 0xde404b80f501de 0x1f243f68193072a)) (q (w 0x19540908a6896b7 0x199430c8a110fea 0x28dc2d188010fde 0xd43f38a7501aa) (w 0x2d6c04580f501de 0x155c2a885630ff6 0x1e2c3e48b590fee 0x1fc401082470c56)))) (q (q (q (w 0x139c12a87e70ed2 0x4842748b1294d3 0x199438187f50e1e 0x18c450688010c12) (w 0x15442b187fb169e 0x2bcc3f687e90aae 0x1fec2af8b2c89d3 0x2d3e56387f4965b)) (q (w 0x1fdc59688010cca 0x1fc40108a6909d2 0x139c12a87e70ed2 0x1fd4334880089cf) (w 0x178457044e9885e 0x13a62748a698c5a 0x272a570c6671001 0x157c3fb87c902d2))) (q (q (w 0x2b843fd4b2d8aae 0x8427384e9165a 0x209a12ac2550fe2 0x1d6c217878d169a) (w 0x10cc12287cb0856 0x182c31782430c5a 0x11cc5578a7889cf 0x29416183c889d3)) (q (w 0xa44c882e1070a 0xd941fc880514f2 0x129c252834f06d6 0x1322274c5f909d2) (w 0x77e2538a1b03be 0x20440b484bf09d5 0xa417182a1054a 0x77c1a7836b100a))))) (q (q (q (q (w 0x77e40484e90ae6 0x1d6c27388151036 0x10cc3e5878d101e 0x90c122842f0856) (w 0x182c12a862f0c5a 0x70c3c644e78042 0x155c572881089d3 0x51e0a3855f0f96)) (q (w 0x29423adc5e71485 0x10bc4248af50aa2 0x1a32413c4330856 0xe5c2f481ef1612) (w 0x1a5435486bf0eb6 0x8ba1b0cab506c2 0x1a340678a4383de 0x1e743ac80ef0d2a))) (q (q (w 0xd84045808d1376 0xc0c296852f0aa2 0x10bc315860b05fe 0x21123acc4330856) (w 0x20c42fa836b0316 0xe5c26382a50bd2 0x29462d283708317 0x13cc1d78851108a)) (q (w 0xe5c0c584c70bba 0xd0c19e83450682 0xe345a289a08317 0x2d34018418b8316) (w 0x53442a87930316 0x131e5a488fa8317 0x131c14f87cf09a1 0x1d143c788fa898f)))) (q (q (q (w 0x26ec26380308bbb 0x248c50e8850898f 0x20c40ab81b506d6 0x1e4c16e81fd01ea) (w 0x131c19f834110aa 0x22c1c889bb0062 0x51c30587590316 0x2bec41384330856)) (q (w 0x62e3158af315e2 0x23434680d31485 0x14bc2a886bf06c2 0x52c34a86a90a5a) (w 0x182c3e887490f9a 0x10cc215842f0c56 0x2bc457d818b01a7 0x62e315814715e6))) (q (q (w 0x6d638284b30d19 0x20440ab855109a2 0x2341c889bb03fa 0x203c3e581df0116) (w 0x200c3a688150f1a 0x51c12a818b100e 0x10cc215842f09ce 0x10ac57b418b8042)) (q (w 0x2bec5788af30866 0x2bc457d80d30eb2 0x21840a3862b15e6 0x84273818b1036) (w 0x55c58c817c81a7 0x1e4c04b80ef03fa 0x21420c5c8b7029a 0xd0425684bd037a)))))) (q (q (q (q (q (w 0x93c0c541bd868a 0x2bc457d899304fe 0x2664054418b95e6 0x1a32054c0c70182) (w 0x49c054808d064e 0x1c2c36486a10e0a 0x7c0c4869686c3 0x3ec07b80c3045a)) (q (w 0x131e38580a901f2 0x62411780ff0451 0x131c046868d03de 0x2c1c0c140ff8e0a) (w 0x3fc1b080250412 0x201c401874d0e16 0x34c2b285550316 0x18ac217842b0866))) (q (q (w 0x34e01084e70c16 0x206c58981df101d 0x62e40a8807144a 0x8c40b6824f162d) (w 0x56c2598afd02aa 0x3bc34680cf03de 0x1d34569818b0116 0x289440387050f96)) (q (w 0x168430c864c8317 0x103c232881b03bf 0x3bc01c80cf14f2 0xde41ca808b01ea) (w 0x15442b1818b07fe 0x1e343e58b4d1022 0x18c41218245102a 0x954273814701a6)))) (q (q (q (w 0x1332067c0210c16 0x18342588add0722 0x18b4219842b085e 0x14ca069c9d30c16) (w 0x10bc13a818f15ce 0x182c31684330856 0x213c0fa41478606 0x2b3c3ce418b959e)) (q (w 0x22c5a1818b03eb 0x9d406981470317 0x34e305862f048a 0x49c07c89910499) (w 0x1c0c57386c50e1e 0x10ac2178aff031e 0x274c305862d0866 0x134c0ab8436828f))) (q (q (w 0x51c04583910316 0x18bc122827501a6 0x227a069c60b0c5a 0x43414b87e503ca) (w 0x3e44cc4147841a 0x12c4266418f9322 0x91406981468453 0xaba069c60b0c5e)) (q (w 0x1b1437a8127031e 0x2bfc38186890152 0x936567884c8463 0x7c09380f90185) (w 0x1c0c36280a90462 0x3dc115423195fe 0x49c2f380fb0457 0x2a411886c5072e))))) (q (q (q (q (w 0xe5a054caff0e06 0x6440b3875b1612 0xfc01282090306 0x1b6c36786bf0082) (w 0x93418386930152 0x182c315842f0856 0x157c2ab854d04ea 0x64201fcaff0aba)) (q (w 0x63c57182af0002 0x1bd456b8127008e 0xc1c34486c50db6 0x13aa000c39b0e06) (w 0x21340de804782d2 0x1bd436541678fa2 0xa840b386890002 0xe541cd85e706f2))) (q (q (w 0x2ad457f803f0a6e 0x15342a482750c16 0x62ae855f0aae 0x42af85570315) (w 0xcf412f88548003 0x34c2b28146807f 0x1140938a7082cf 0x8240af8182808b)) (q (w 0x2ad438280a9004a 0x51c2aa803f15fe 0x18ac217842b0866 0x59c06982750c16) (w 0x18c41228146807f 0xfe305803f0153 0x1b1402280ff06c1 0x9436040458e06)))) (q (q (q (w 0xf63828045007a 0x116414881f04bd 0x118c2ea81e90075 0x3d4418851d06d6) (w 0x21340de884905ba 0xcfc1a088550f26 0x67c2aa8045007a 0x10ac2198391028e)) (q (w 0x9d4305862b085e 0xf6046808b0a92 0xfc01e860b0151 0x33c069800102ce) (w 0x21aa000c02104aa 0x17cc439886514a2 0x1c6a01ec8430bea 0xf44ca803f83de))) (q (q (w 0x23ec214840310ce 0xc94410860b0aa2 0xf63a988410d2a 0x1aa438f8ac70869) (w 0x21045798afb15e2 0xc942b483050ea6 0x2bcc578804d0e5e 0x202c57d87531082)) (q (w 0x153c193868a808b 0x1a94410803d008a 0x1a7c305862f0c62 0x21045798af10d46) (w 0x90c4368afb0ea6 0x8440581a51016 0x2aea01ec00104aa 0x2a63ea8045841a)))))))) (q (q (q (q (q (q (q (w 0x210c305862f048a 0x210c2af80a8819f 0x210c12f40a9819e 0x401e80a910da) (w 0x19fa000c2550042 0x90c30589810abe 0x19fa01ec7630ed6 0x9ea054c5510aaa)) (q (w 0x24c2067c2530456 0x2cbc3bb8371016a 0x5b43b9820b014a 0x93c0c0878508de) (w 0x16c13f827900c6 0x1de4578874311f6 0x1dc43b687030e42 0x64407b822c81a7))) (q (q (w 0x33c4c9827b03de 0x1c2c36e80d304a6 0x2a457887710eda 0x1d8c317803d0efe) (w 0x18c4219842b085e 0x1dd43b582430c16 0x3e4081848c807b 0x11602287668153)) (q (w 0x112067c773048a 0x1dcc305862f0abe 0x11412f877e808b 0x401e8773019e) (w 0x992000c02104aa 0xf6148829703c6 0x1162ab8b590fed 0x14a440084731561)))) (q (q (q (w 0x95c57440cf8fde 0x258416a80a706ba 0x1fcc1fc81bf0bea 0x17e440084750992) (w 0x1fd43b487f10fde 0x1c0c374870f08ca 0x1fd425384ab019e 0x1b34316842f0856)) (q (w 0x1fb43f482550042 0x1fc43f385c1069e 0x262c34b40cf8002 0xc644dd870b0fee) (w 0xe541c9808b011a 0x178431486070c12 0x1d2c02285c1019e 0x1da43f887ed0fd2))) (q (q (w 0x1f9c12387c90f16 0x1742022c0010042 0x35451b8a450b46 0x3d4077803514ea) (w 0x1fdc2a88b5b0116 0xd3c18e854916b2 0x48421784910c5a 0x1f243c587690fde)) (q (w 0x193a067c7e7048e 0x168430c80351422 0x1fbc04b8a7501ea 0x34e000878b04aa) (w 0x1f245a688c70fed 0x843b487f10f16 0xe3c45640f78002 0x6e42e8815706d6))))) (q (q (q (q (w 0x28dc52281970b46 0x3bc01a8a7501aa 0x18ac5ad808b01ea 0x3dc2a885630a92) (w 0x33c3fa8b4d0fee 0x1da43f887ef04aa 0x1f9c12387c90f16 0x402287fb0042)) (q (w 0x1fdc4c588b4808b 0xe4c045808d1376 0x181c3048627072a 0x1f2402285e10c52) (w 0x1d2c01087e7048e 0x1da43f887ed0fd2 0x43440040458002 0x3de2588aa8819f))) (q (q (w 0x412a80cf0089 0x1fec4c0867c808b 0x1143c5880101a6 0x1a5a07cc0010042) (w 0x23ec0e2817d02b2 0x9e42a7870b022e 0x3e43e4855504fe 0x2bcc3f687e90e96)) (q (w 0x10cc215862f0fce 0x843b480450c62 0x16ea07cc0010fe2 0x7040d540ff964e) (w 0x153c08b803311f6 0x34c3e4827f04f2 0x1a2434f80ff0ff6 0x1fa43a586350866)))) (q (q (q (w 0x1fc43f38af30fda 0x18243038769008a 0x401080f91002 0x1a5c514827e81a7) (w 0xe5419180110e16 0x1d2c0698625141a 0x1da43f887ed0fd2 0x178400087e7008a)) (q (w 0x8407c86090c0e 0x60008255019e 0x233a022c16909a9 0x10bc31840cf897a) (w 0x3e61c485f081a7 0x27ba07fc2430c5d 0x198c148410d8c16 0x2922093c21504c2))) (q (q (w 0x10bc08641478aae 0xd6c08f893c821b 0x59e10881fa82bf 0x1e220c5c0b31529) (w 0x10ac318418f93b6 0x13342f28392832f 0x2aa20dcc2a5034b 0x155c4f641bd8aca)) (q (w 0x12b42c984f283c7 0xa841a784e50b96 0xb142fb82df05c2 0x8c64ed878a8457) (w 0x1c2a126c21b0079 0x95631686070c12 0x187c332826b1465 0xc9e05081fc8607)))))) (q (q (q (q (q (w 0xd860f38369143d 0x22ca053c0a70d1d 0x154c07b437186f6 0x81c0bc897681ef) (w 0x84e1098a13040a 0x12321c7c6ad058d 0xe3a1cbc0c11402 0xe3e27a84f302e6)) (q (w 0x8ea21bc0b310fd 0x7440cd44c781b6 0x75c0ec864e8993 0x14be121823089cf) (w 0x2cd2299c11b04f5 0x1fbc46d453783e6 0xe9419782bc8ad3 0x183632b86008b47))) (q (q (w 0x19fe225866d0c79 0x17c2354c6570c9d 0x184c31d44138826 0x98e13185b08d5b) (w 0x16ea360c3e51281 0x148453b46c58ab6 0x1b2e0ab84ce8d93 0x17c2367c4430749)) (q (w 0x2740fc46dd8982 0xe8e1bf83a28dd3 0xca38dc377075d 0x139234fc6a30d3e) (w 0x844118472f8576 0x1d260ee828e8463 0x169433289710a19 0x1f3612382788eb3)))) (q (q (q (w 0x18023e7c9f3099d 0x177c31648278cc6 0x214610e89189053 0xeba456c4250c61) (w 0xb1417048b786ea 0x233e0138359118f 0x180a3e7c4af0f9d 0x26434d48db87ca)) (q (w 0x1534303862e8133 0x24c615083a89233 0x9e40e281170dd9 0x24f60c08af304fe) (w 0x1d224a0c8290999 0x4a609881291426 0x194a098c107040d 0x444499474983b2))) (q (q (w 0x9844b785c50ca6 0x24ce03e89c88b8b 0x239a4b8c09b15dd 0x119c47d49778422) (w 0xa9416e499588d6 0x2876091827e9403 0x1c1250fc5110c05 0x18c431783250852)) (q (w 0x10a430486309453 0x290e32f85fe9467 0x1332528c08d0d15 0x155c2dd4a758aae) (w 0x28c47c4a778fee 0x15440ad88b2952b 0x2ac6217848c955f 0xe0c47c4ab58242))))) (q (q (q (q (w 0x209e10d882691f3 0x11c2567c72108dd 0x18ba391c6930e46 0x180a56bc6070aaa) (w 0x3642114add879e 0xfb41ef800081b3 0x194031848e87db 0x11d4332864c95c3)) (q (w 0x280e2878a0295c7 0x1932572c00d0561 0x98e2088a3b04c6 0xa4414781310e01) (w 0x1942e0470184c2 0x22a63f788a895cf 0x2bd62cf84c114a5 0x2bde22d85810c7d))) (q (q (w 0x24da067c50f019d 0x19644964afd8a1e 0x2c1e3698694925b 0x2c4e34386f50559) (w 0x23a605783d111d1 0x13320dac4b10369 0x15443174b198bca 0x9841474b278c0e)) (q (w 0x27a43164b2d8cce 0x185c3108b389687 0x25b642d896c9693 0x14323cac7950629) (w 0x19425acc4c10b3e 0xbaa5adc4730c36 0xd2c3264b5f8582 0x155c4b44b61869a)))) (q (q (q (w 0x2d9632b85fe96c7 0x1e725b3c6170475 0x741774b69812e 0x2db603e820696d7) (w 0xe9a5b7c15703f5 0x80c1e445a38b46 0x18744fc42038caa 0xa8c15388b293f3)) (q (w 0x2dce5938a2896e3 0x3ca5bac4af13c1 0x48c2484b7781b6 0x2cc1e44b7986ae) (w 0x116c3204b7b870e 0x284c51e805896fb 0xc3429c872e947b 0x2a4e25e85051526))) (q (q (w 0x16f25bfc5750c75 0x66c11e45bd80ce 0xefc1dc82ec9703 0x2e0e4318314877f) (w 0x8f253eca7d0c79 0x48c34a4b858332 0x2e1e13c827f04a2 0x2d223fec2310ff9)) (q (w 0x216c18a4b498c3e 0x2e2e3f783149713 0x1d0252dc4c114b5 0x19d448747418c32) (w 0x243e2ba8a5c8ceb 0x2bf252ec5791555 0x145c57a4aab8af6 0x26de12189b695eb))))))) (q (q (q (q (q (w 0x2b02231c57d08c5 0x12f44dc4ac1897a 0x29fe0f78a7e9373 0x4c257ec609032d) (w 0x1e4c2ee413184e6 0x259e00b89668bbb 0x9321b8c29d06e1 0xa64589424d8cc6)) (q (w 0x29e00b80a69627 0x98a4cac3431329 0xa645b842638626 0x1d6e2f0875a96e3) (w 0xce22e2c5c90b89 0xd0c2364339868a 0x17265858b3e88db 0x2c42347caff0d1d))) (q (q (w 0xd342854aff8532 0x186c5c54b118692 0x259a59fc61d0c32 0x186c131429d853a) (w 0x1d6e1bc875a84c7 0x18e22e4c0190b91 0x13924b3c1f30886 0x37c39f4b8d8bde)) (q (w 0x15cc2cf85468e7f 0x15cc59c45478332 0x139c1054b8f8b0a 0x28b651681249723) (w 0x2e4e2b184310c69 0x18ea5cac38313ad 0x14fc5204b978ae2 0x2e6606f823a9483)))) (q (q (q (w 0x13439c4b9b8c42 0x2e7e0b488d0973b 0x17325d0c2d10791 0x6ea5d1c5d3065a) (w 0x114c54b4ba58072 0x1ca612d8728952f 0x18fa59dc08d1675 0xea5d3c5890c2a)) (q (w 0x2ea607780f300d6 0x228c44386651135 0x18ec19a863c9757 0x2ebe32b8611175b) (w 0x22825d8c55709a5 0x2ece447889b0aae 0x2ed600682db1625 0xa9450cc6891431))) (q (q (w 0x187c30e85b2976f 0x2ee60458b428b67 0x2eee0b182ab1761 0x9f25dec0bd0301) (w 0x16140dd4bbf822a 0x236c1674bc1948a 0x114c31e48db95ba 0x23443ca466d8cda)) (q (w 0x210c18783110612 0x36c0784add9492 0x2f1610d81f69787 0x10943ca8135094d) (w 0xd1c1a583090c5a 0x2d825e3c30f0622 0x218a5e4c6110cb2 0xd3413c824f0ca6))))) (q (q (q (q (w 0x232c3b94bcb8696 0x293c4314bcd9096 0xd343058b8b179f 0xc3c188834b0612) (w 0x2f4e0bd820a97a3 0xc441848b010f29 0xec5e14bd5861e 0x2f66333814897af)) (q (w 0x20241238bd10c5d 0x243c3e9885f17aa 0x152442b830f0afe 0x214c4d38b1097ab) (w 0x15243e9816112d2 0x19945b04bdb909e 0x2b74121884b167e 0x55c5e883090c5e))) (q (q (w 0x18ba56ec80912d2 0x7fc5e88a4f0a5e 0x27dc58885eb0caa 0x2e3c4318add10a6) (w 0xd2c1a68bdb14ba 0x152442b8349061e 0x1ed44048bd5109e 0x27cc4b4884e8a5f)) (q (w 0x141425684ce93ef 0x14bc4fb885313e6 0xd241a68bd5109e 0x10a45b8452f8a92) (w 0x133c269862d0962 0xcf442589f31316 0x2f1a4f9c8330ea2 0x27ce5e889f317a2)))) (q (q (q (w 0x5261a5834d0291 0x214a4f9c51713e5 0x152442f89f30f9e 0x215c29785c70f6a) (w 0x269c28647cf909e 0xd344d3caa9095a 0x299c42981610692 0xc3c18887cf12d6)) (q (w 0x1f3e42787b50a92 0xd344b489a710a5 0x214e42785490692 0x28c4b5c3830751) (w 0x181407f8b3e934f 0x2e3c431830916c2 0x171c2a4830f14ba 0x1f3c40488570a5e))) (q (q (w 0x1f4c0b088528f9f 0x1f3e3da884f0f9e 0x218a429c2471795 0x217c42988090292) (w 0x1f3c2bf890f0fa6 0x215c187852f0b8e 0x14be5bd88468293 0x2f622bfc0a315dd)) (w 0x215c431834b069a 0x5c79012 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336049359281397801),(2,1823994135250518020),(5,2751774725),(16,8117522257818525302908),(21,9740205143287027277828),(22,193140408490553001469529890820),(24,564532698138107373520033136656),(30,77380661222661497512370336),(31,4501537034272000925731),(34,1062976521022021805),(35,1062975421309026477),(38,14942214005766452543494),(61,596747853952022052270171693201),(74,120960776315033),(76,120960776315037),(79,9335025397028340605081),(83,1764762774112797123438590556241924),(84,53332488216599),(93,66498742336049359281422377),(101,828750302635262088),(103,132506655170733),(105,563017030140862524),(108,75566055071195379098968221),(123,58830650449961),(124,16779067611),(127,563017030878896187),(134,563003285440045115),(147,140204444229792),(148,77378853383190530279874717),(152,140200081891487),(160,1008911880453062808),(162,9445872512800632045688),(163,4612235519711112863829),(164,15906496624),(165,425883413369146834369548369936),(166,17614096571487847502423012084151386128),(168,22542404493329),(175,4612194978517299175441),(179,16711450772),(186,1324083581899038754),(187,1324114368627269666),(191,328785315336847385),(195,1031440873437167660),(197,127008090284233),(198,71334740861516989100040349),(199,12349440044),(201,292756517445337105),(203,563017029738209340),(206,128655344099495),(210,486444291267928132),(212,90714608574489),(218,250093812170447533426222350340),(220,486444291267928137),(222,563005485335552041),(225,1343645),(230,113262516904097),(231,1080995317913796785),(233,9224299881193157116048),(238,927847637990088862),(239,1153061708514549982),(241,563012082606809147),(246,1080961229026328735),(248,222105241542690),(249,2072827),(250,106113341882412),(257,631424986680919950936589779111),(260,2751750152),(265,1040444776573509776),(275,980472087565787576298069237766),(276,59380809375812),(277,5192893616968946859717265602453512),(280,16711630906),(287,140200283291802),(294,9408960987161737666720),(298,123315045773149945733939266),(303,1153054009584001184),(305,77380661375804228291485889),(306,1148531167630712976),(321,53332421550100),(329,9445881489759692783776),(334,3136320309993406652420),(342,11953868503918762827780),(343,11953940561512800755716),(344,11953940565911115702276),(355,179226167279687),(356,179227241021511),(357,179227241136199),(359,14362935495),(360,15436677319),(361,15436792007),(377,8560262142083443769353),(385,1148550411903049915),(387,14942340130748496445506),(403,14295531673),(411,64383048450324653810204820),(412,18777597010780121137247816918254010372),(430,12396644407632368042000),(431,12396716465226405969936),(432,9445818464105129156753),(438,1135030266232471759),(440,262469585527588075253608267780),(441,1080987069898653840),(446,1824007332880351315),(455,160631556160955848766570368327061680029702),(459,534855084482157975776111304724),(465,990910679707459780),(479,67405547480326508163293320),(494,1153058408234418329),(502,557139516605292182089581404201),(521,137454121885915),(523,121510733267131),(539,138548599554134),(560,1135030266232471708),(561,1085493419445952713),(566,2515256504055474295104290190131206),(567,1576312652513886238),(568,1576312102422495262),(575,1008928926708973726),(576,1144037465621479582),(578,855706471336452104),(605,4169419068205819093033),(611,137451705688221),(612,128654404575399),(618,1062976521022021796),(622,1126025815018479781),(627,1153061709118038183),(628,12886245440),(663,122059683840086),(665,436884902144081951),(666,4169419062158102487081),(667,1153060609002873052),(675,75566756115030772616224941),(679,24741763293189),(692,9335119980317432561722),(703,14295769245),(714,283744370790965268),(717,1648379043718709294),(718,1648378493627318318),(721,8412688192243150422164),(728,1080995317913796782),(729,1130535463905878190),(734,508967238280421393),(738,77077913380528113719902385),(739,13892452416),(740,279807093417742712423869300752),(750,47152018080079915230937104),(753,53331616079897),(774,1148557009912266936),(822,1139548161390157981),(825,141304223629376),(826,141304223498304),(830,837764648983625786),(831,1139548161390158037),(835,1751936541212590084),(836,14352044320389790793794),(837,1769950939722072068),(838,1787965338231554052),(839,1724197948860421944642633392504836),(840,1805979736741036036),(841,14794766178158820032578),(842,14610172612439680614406),(843,1842008533760000004),(844,15089787958356128956422),(845,120960776315028),(846,3252489),(847,193141617416327572405648146436),(848,3350797),(849,14351918195407746891782),(850,14462598659850004201478),(851,1769964137351905363),(852,9408979025753261588670),(853,3187055),(854,140754468831467),(856,3252501),(858,81368759738393),(859,3252503),(860,46734680629268),(861,141303418986592),(862,3219739),(864,1153058409308397769),(866,62129789771821),(868,1153058409979502793),(869,90716957876322),(870,563017031214604365),(871,9335038908376978964628),(873,3252519),(875,3350823),(876,436883800551792660),(878,137454725947602),(879,3219773),(880,3219781),(883,3350845),(884,12349317273),(886,23576378033472625478598662),(888,3350847),(889,959352490859167788),(891,3219805),(892,3252549),(894,252563344724350988826827685894),(896,1153061708379988152),(897,14499618272979467206722),(898,14610298737421724516418),(899,262472305979671137239970709570),(900,3219821),(901,15053020595190753755202),(905,328801260268757017),(906,65894279507321682803384404),(907,1080989263283986472),(908,12886122560),(909,531476438915391558),(913,262472003637517751443241058334),(914,140200686084250),(916,140200686084266),(918,17114292394),(919,71335183677961896250147016),(920,14698397883),(923,1067470223769706644),(926,137454725931218),(927,8191345281055680061597),(928,1148547663124029610),(932,9445881505702812704935),(940,77077913371531360161218726),(941,85232406603155645820911646),(970,128657491853468),(998,68723839320109),(1006,831929559901807477600748306448),(1022,12483231802),(1043,140204444418241),(1044,68726725304412),(1064,136904768561305),(1107,8449599696438547857609),(1108,9335106465118356217914),(1109,454914145604223049),(1110,121504424476732),(1111,1013423177534283933),(1112,68726724984891),(1113,262470492037476332791580901380),(1114,17614319690375003757726382732043403268),(1115,950324398870159430),(1116,67703387880465662587568132),(1117,17181909224),(1118,999919528229519510),(1119,12349390997),(1120,15436546197),(1121,1126028565139980498),(1122,12349391001),(1123,463918595744276488),(1124,140754200207513),(1125,436884902144081945),(1126,71335257271255916770336908),(1127,4169428079253632917521),(1128,14295531677),(1129,999917878962200774),(1130,7379562389336584855597),(1131,1053966022695403578),(1132,137454121869525),(1133,1121523864859893944),(1134,1139548160517644445),(1135,1745060),(1136,16779067605),(1137,12752191641),(1138,15369437357),(1139,1745080),(1140,118211795796121),(1141,136904768659609),(1142,636376444422170651739676778644),(1143,1153058409308528824),(1144,1153058409979617464),(1145,140204713017537),(1146,1153060609606721693),(1147,1153058409979617496),(1148,1013428677709635732),(1149,2150158270771006118235229424582662),(1150,1153058408234655928),(1151,2039956),(1152,16779067541),(1153,16040960113),(1154,12349374617),(1155,15436546198),(1156,17181909208),(1157,1157541660520611924),(1158,9482774955362895003672),(1160,117108324352148),(1161,1507481),(1162,14295449750),(1163,47834460618772),(1164,68727060914236),(1165,990912329042010260),(1166,1130524467246309524),(1167,927842689113833616),(1168,1153061709118554305),(1169,56631627382820),(1170,68725651243067),(1171,118761551593620),(1172,563017030409093165),(1173,8523368657784919367830),(1174,1148557009375518910),(1175,1153061709319864540),(1176,990909030103941189),(1177,16711663765),(1178,1139538264443338925),(1179,1062977070912282820),(1180,1148557009912398040),(1181,106115422945430),(1182,193138293386958580773552193542),(1183,1148548761561579707),(1184,563009333827960900),(1185,1153058409979510985),(1186,140200283406486),(1187,16845856892),(1188,9335025397028340605076),(1189,77380661308241986201305238),(1190,9445881521098324631742),(1191,9408979025751650787518),(1192,9297996750854388424749),(1193,1148557009979646172),(1194,8523395679382683590806),(1195,8707908163813708046537),(1196,959382182505381981),(1197,137451504132253),(1198,1253524),(1199,40136872591377),(1200,531476438915391510),(1201,61030076817476),(1202,62129655521297),(1203,1153060608667246805),(1204,59380540940324),(1205,120960574849172),(1206,9335169526511678734456),(1207,1085480772847411358),(1208,1745089),(1209,77380661366798129219289281),(1210,1085496718383685828),(1211,2040021),(1212,1040457422299799716),(1213,1139531116543770772),(1214,120960574963908),(1215,8449599696438547857613),(1216,563017031214735420),(1217,1121528813735911608),(1218,563009333827698724),(1219,1040457422434017446),(1220,4169401049959085973529),(1221,59380406231075),(1222,120957017759884),(1223,4612172462718655627300),(1224,328785314464317460),(1225,35738289135661),(1226,2150175607069896720337866078683142),(1227,8117490725474308169876),(1228,328785314934104084),(1229,118210252177561),(1230,454914145604149268),(1231,454911396825079828),(1232,454910296172298260),(1233,508963389520060457),(1234,436884899660742676),(1235,120960574849181),(1236,486444290798067748),(1237,486445391383535689),(1238,123314344747336099095494722),(1239,50583374045252),(1240,40134926172185),(1241,508960090381426720),(1242,454910296507842580),(1243,1135043999657599035),(1244,1085497268072390820),(1245,15369347220),(1246,1581209),(1247,16711663800),(1248,50583374045204),(1249,14295695517),(1250,2080952),(1251,531485236082286662),(1252,16711663766),(1253,1581220),(1254,136903694819512),(1255,1153058407294894229),(1256,1947311891813782304172406491709446),(1257,7584186447),(1258,2039961),(1259,120960776315090),(1260,118209849270335),(1261,1507485),(1262,10805059644),(1263,17047396501),(1264,4353895526038982172710),(1265,1153058408905760952),(1266,4169401049958951755801),(1267,12349259815),(1268,67626139820052),(1269,31133492715770148257054724),(1270,68726725025851),(1271,563017029805154363),(1272,139104999932013),(1274,614085967448973804700899147924),(1276,140754603065531),(1277,680108420758126662),(1278,531478088451285062),(1279,16040427691),(1280,454910296977907782),(1281,1148550411634647238),(1282,75319298277412),(1283,62129655521353),(1284,531472590490353686),(1285,67626139820100),(1286,563000536661000252),(1287,77380144830936419401334960),(1288,140201558532240),(1289,113262651236496),(1290,8560284664479895593158),(1291,680108421227929682),(1292,2150173129678439523142843855552528),(1293,77380661380310575825158317),(1294,53330676514833),(1295,1121523316177961144),(1296,77380661380308928101400766),(1297,436899747496984607),(1298,6174711875),(1299,16039944272),(1300,980486294547367123758996799548),(1301,9445881521098995851454),(1302,237708063293524588112805756934),(1303,3726656680788855390229),(1304,9445881513952169935035),(1305,68725987041340),(1306,129205368479917),(1307,837765198806908986),(1308,999917878962077849),(1309,1153061707172241598),(1310,7933027799333567053968),(1311,108308070047826),(1312,130307900031163),(1313,1148554810352271544),(1314,1085480771773636766),(1315,14429962424),(1316,563017030879158357),(1317,1148555359906414687),(1318,454910296508121096),(1319,140203706269883),(1320,118780098020886115820675078),(1321,8781695141208057897161),(1322,563000536660934676),(1323,8191300238461530980438),(1324,6510313551),(1325,1148547113166889158),(1326,1139541012483776624),(1327,55528357437448),(1328,837755296960454701),(1329,837764099160416317),(1330,864786246747848768),(1331,486445391383207977),(1332,869263454807752789),(1333,139103993372892),(1334,303125),(1335,15905726544),(1336,2147688455),(1337,1153058409979633848),(1338,563012082607079492),(1339,8412553035869307387962),(1340,1053962173263904832),(1341,9335119974268373672000),(1342,1139548161390116928),(1343,3800295016303744548899),(1344,15302230164),(1345,436871705521192977),(1346,11145132046658270196481835483415064154201546424326),(1347,531481387657117734),(1348,10201767960),(1349,16779067607),(1350,2039911),(1351,11678310503),(1352,508962289740226605),(1353,628946084066479765022702108870),(1354,1013428677710069917),(1355,140754468741277),(1356,16711868606),(1357,2039965),(1358,16711942240),(1359,62129789739081),(1360,16712073328),(1361,53330676531225),(1362,1008892082800304153),(1363,1080995318115123374),(1364,486444291670253609),(1365,1139543212379906244),(1366,2271892346101135253292025345753104),(1367,170159296240658023963203384199825284186116),(1368,563003286044188704),(1369,71939646596711531455782948),(1370,4612122919273994133529),(1371,12752044055),(1372,12751003671),(1373,9445660813377750278304),(1374,9445854475309156769952),(1375,15302402220),(1376,1062976521022054601),(1377,62129588445220),(1378,16912654460),(1379,53330676514841),(1380,463918595274473480),(1381,2039848),(1382,90716488089668),(1383,1765463836863447070),(1384,128657491853352),(1385,55528088870917),(1386,973055026759360682935169073188),(1387,68726657876013),(1388,50583642480708),(1389,25994783020972103023329286),(1391,67078128689202),(1392,53332622319625),(1393,9408965510005838848215),(1394,11953940565911115702281),(1395,62129654865929),(1396,35738288857105),(1397,97926681079912863791128601),(1398,1139548160047939757),(1399,1581204),(1400,35738154917935),(1401,35738154639377),(1402,1085496718316462281),(1403,1139548160853123229),(1404,1157564199972110415),(1405,292766965087592473),(1406,68725584339004),(1407,1360506088001651258648640794274103314287214596),(1408,1581213),(1409,16107708528),(1410,47455946793084685954416664),(1411,10883930309550351187974),(1412,37935902826501),(1413,925775),(1414,141304223359040),(1415,6510207008),(1417,25390246441303525124259844),(1418,1157565308946219104),(1419,12752044187),(1420,59380406575172),(1421,10256777032144664076296),(1422,436900847009046560),(1423,141304223629408),(1424,184665178586120197),(1425,5460529013881418489877),(1426,2398355975301543174165),(1427,68726658211900),(1428,11208532009),(1429,83573017853976),(1430,1148550409084141744),(1431,544987237797502998),(1432,61026049794084),(1433,76473302901278406085574720),(1434,9445872513900143747292),(1435,1053962173800874068),(1436,1135035763589218428),(1437,454910294360268805),(1438,104456356290568),(1439,140204578537530),(1440,139650929557548),(1441,563009333223923732),(1442,1286181),(1443,2271899778577775274351287710793772),(1444,138002401026172),(1445,11073298440),(1446,15369347229),(1447,8264979050290724945945),(1448,140200686059670),(1449,17114341526),(1450,62129655603247),(1451,17114341542),(1452,1085496718316322982),(1453,1153061707440677054),(1454,10847144907794727321608),(1455,574473094970082798742581878982),(1457,563012082741321764),(1458,1148557009912398008),(1459,139100973129882),(1460,15302041700),(1461,8560226109437932765193),(1462,12752191637),(1463,12349243429),(1465,980486294547344605760859947068),(1466,4353895527688249614374),(1467,990894732896010380),(1468,436899746289295377),(1469,14899929286),(1470,1153060608667132061),(1471,1153060609606901989),(1472,9224425981983596052634),(1473,139653681987788),(1474,1126029112009662618),(1475,980477830443131674941370646534),(1476,1117021365079736440),(1477,1053962173263855674),(1478,1062977070777917636),(1480,9445881521095975493782),(1481,563005485268705340),(1482,14765719765),(1483,1153060609606951147),(1484,1126020316118081693),(1485,120409275457693),(1486,13540261456164526620678),(1487,125908376985757),(1488,8486502191235264479382),(1489,9445818464106941358256),(1490,8707786537483153784989),(1491,1139536614571860141),(1492,8117486221324723634324),(1493,1157561451730042976),(1494,140754468946125),(1495,140204713124045),(1496,563012082606833700),(1497,9298276037813899034733),(1498,25390430926758660729282566),(1499,144296507025258869921660363936991644499984),(1500,671105071203450965),(1501,4612194980716322562053),(1502,184668477657915415),(1503,10805059646),(1504,72845381613672818887868556),(1505,990894733097410700),(1506,16711688356),(1508,140204713058511),(1510,8265073673711991111740),(1511,130856783569083),(1512,13892558971),(1513,126456589303958),(1515,66498447192654377162875024),(1516,1148550412104351937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8da374c20f0dd1 0x293c5c547cf81b6 0xa9450648478486 0x6c40764853885e) (w 0xc241a68846921f 0x27ce18783110696 0xe9427082e90579 0x48c34c42e98752)) (q (w 0x28c17488d089c3 0x210c31884250f2a 0xc3c188830901a6 0x14ba174c5ed17a2) (w 0x2844ae452f8bea 0x34c5e6884313ef 0x2f441748655049e 0xd34241886313e6))) (q (q (w 0x9e2174c5c70696 0x199432989f3849e 0x2b7642b834b069a 0x218a588c15711a1) (w 0x218a56ec84b15ba 0x126c0794b618cca 0x6bc0d885d101da 0x52442b8347069a)) (q (w 0x6c61008088835f 0x6bc11e82370bda 0x131a0d7c9db01b6 0x7f20d8c0db0362) (w 0x2e2c3ca8097035e 0x2b7412382430fa6 0x171c18783110612 0x1e520d7c2e91096)))) (q (q (q (w 0x2f24431423d8dd2 0x6bc42b885f05d3 0x126e30b863a835f 0x602174c2e910ad) (w 0x1fc0fe45c782e6 0x2dc6049895c95bb 0x215c0d78b610b95 0x2d861a683470292)) (q (w 0x15c029827503d5 0xdb45eb8000971f 0xa1c3da879511ce 0xc245c788090516) (w 0xa1e18780530622 0x20243408847158d 0xd2c184834d03ca 0x1dcc42f830f0622))) (q (q (w 0x216c5b082871096 0x215c0d785cb0b9e 0xba41a683470292 0x25c3ca414996e2) (w 0xc4418481f9035f 0x2941db4287861e 0xba616283ae8517 0x5220dec4af0379)) (q (w 0x820a4c2870422 0x12cc0aa4287822a 0xc4454d879482ab 0x1e521b6c309061e) (w 0x1a06184830f0622 0x23ac0fd838311d9 0x1952423c0a1043a 0x93c43188578c22))))) (q (q (q (q (w 0xd2c1a687731546 0xd3442b48eb9096 0x8f447548578696 0x8f618783110612) (w 0x1dcc05d8b111361 0x128c1f688330dd2 0x9f408a879508a6 0xc441a3834b0612)) (q (w 0x8f41b6885b061e 0x2c1c0bb423d90be 0xd345e7823c868f 0x215c431423d8696) (w 0x8f642f823d049e 0x1e5411e8b011011 0x8f618783110612 0x1a021a6c42513e1))) (q (q (w 0x157c31743ed81b6 0x90c5a988088947 0x182c04181491302 0x218c1f6823d0fde) (w 0x1dce4dd87d28d03 0x157c3b94833848a 0x182c0a488330c5e 0x1a044274773847a)) (q (w 0xfb43f7807f0ee6 0xd241a5852e87db 0x93c13c88088a5f 0x218c5c5823b0e4a) (w 0xc2431786050c16 0x8f41f6830f0622 0x1f4c0d789ba8d03 0x1a042ab855f109e)))) (q (q (q (w 0x52418783110612 0xc240d74681847a 0x134a0d7c30f0622 0xea43b9c1570542) (w 0x17a23f7c38311a2 0x12c4121838d03e2 0x4d438288090452 0x2eec42580050d1a)) (q (w 0x210c217842b0866 0x26ec427898b0fde 0x6bc3ca8ba901de 0xc2421286290c56) (w 0x1d4419e830f0622 0x52429783ed103e 0x1a0411e836d10b6 0x95415484cc800b))) (q (q (w 0x2eec31686970bbe 0x1d4419e85571316 0x6be0a4823d103e 0x8dc07682811011) (w 0x1f4c0cd803b048e 0x20cc4dd8b8b03f2 0x15c02983110612 0xee1f6823d061e)) (q (w 0x210c2ef86cb11a1 0x213c2ab81af0c5a 0x1a0411e81490076 0xc441848795000a) (w 0x270452b403b861e 0x1f404d80811086 0xd2c002803b0116 0x157431a40058692)))))) (q (q (q (q (q (w 0x1600287b48077 0x1e52029c6970dfd 0x15e22c844308aa 0x1e9422b84451671) (w 0xc6c247408190e2 0xa841784149891a 0x7c61c2873e835f 0x81a11bc3cd114d)) (q (w 0x151a11ec289050a 0x1e2212ac4c10c3e 0xa0622c80570332 0xa2622385791705) (w 0x162178c005115d 0x140e94059800a 0xc26002896e83a7 0x2912187c005123d))) (q (q (w 0x141324311800a 0xcf60028a1084cb 0x284a0e6c0050399 0x140ee4349800a) (w 0xc56002831483bb 0x97a1a5c0051575 0x14109425f800a 0x936002824c8427)) (q (w 0x2af201ec0050079 0x142e2436d800a 0x4a60028128871b 0x2f021f6c0051479) (w 0xdfc11b4005800a 0x14be3938470846f 0x28842d281ff0a15 0x1efc2fb87b883ff)))) (q (q (q (w 0x139425f83148a17 0x17dc3cf4547873e 0x186418a45c58f32 0x1a062d285068c53) (w 0x22f234bc5f710c9 0x195c43846cb88f2 0x20c11d473f90e6 0x1ed61278a4a8ea3)) (q (w 0x18f42bc8447166d 0x222c22987a68fa7 0x219c22987968fdf 0x207e0f988f49013) (w 0xfb2419c7011241 0xa3c03a82050396 0x5ea093c261024e 0x16a402c43ed89ce))) (q (q (w 0x210e32c8b3489cf 0x212e40a85711665 0x280a427c61d0be1 0x215e432886d059a) (w 0x172a42dc07503d5 0x227242fc5a50a2e 0x21aa431c65b0cca 0x74176485790ae)) (q (w 0x169428b8972915f 0x2482475c667059a 0x161c49748ed8b56 0x169449048f588aa) (w 0xae418a491f8cce 0x27c60bc8ab692df 0x2e0a476c61911d9 0x284e22a8a118886))))) (q (q (q (q (w 0x50a51ec4470c79 0x3bc079810700d6 0x115c2228314948b 0x15d42c3831494af) (w 0xe2c02b8080956f 0x2af6135820a9577 0x18f2583c32105b9 0xb9c1d44b118cb2)) (q (w 0x186439e42e7874a 0x2d4e2c989f89667 0x22525b0c24f0ca9 0x21e25c7c87d0bee) (w 0x2e3e5c785f30bea 0x2eee223845b1711 0x20ce32e86111065 0x18ec3d382890fc9))) (q (q (w 0x22aa144c63d175a 0x11fc32a48ab8bb6 0xbc09780cc9783 0x5e40568058819b) (w 0x2b619e8205040e 0x194a5e3c5291329 0x1cf44b74bc988ca 0xb3c172885e9797)) (q (w 0x2f36501857b1556 0x1e62e580790b99 0x1ee0f3812f00f5 0x34a2e6c6110d51) (w 0x15e418a46a98bae 0x6643a04bcf8fb2 0x27e1e8809e97a3 0x19320f8c47903e1)))) (q (q (q (w 0x2e221e8c61b08f2 0x2f563f085850ae6 0x19525ebc61d098d 0x18d25edc61b08f2) (w 0x18645154bdd8abe 0x15de2bb84ea9457 0xd1a5e6c6591799 0x109451f43478032)) (q (w 0x2f7e212848c947f 0x2221edc3db0315 0x28c4a44be181b6 0x2f8e30986dc9293) (w 0x99e0bc82670415 0x59a549c5111525 0xaec5554be582d6 0xa94517899c97cf))) (q (q (w 0x18fc2c18682945f 0x2f8c18a4be98c7a 0xe762218455073a 0x1d525f5c32f17cd) (w 0x2fb600b801b1412 0x1c0a37ec3410df9 0x5262468149084e 0x5ea5f7c0a5165d)) (q (w 0x82c11c81d183a2 0x5c00d83b697e3 0x2fd6162879097e7 0x18c5164bf78f3e) (w 0x1e8c1f4879697f3 0x2fee223831487d3 0x2ff65d688850ae2 0x83c055c0ab120d))))))) (q (q (q (q (q (q (w 0x1a2c3688174920f 0x3006399859a97ff 0x2aa02bc0570f2d 0xbaa055c20f09da) (w 0x249a601c2b70a3a 0xe1c5f04927856e 0x131c2f6808897c3 0xaac2684c0581b6)) (q (w 0x137e26f863a980f 0x26bc604c32509a5 0x1acc0474c0b8552 0x26740ad81630d22) (w 0x14c164408f945e 0xb264b783a880a7 0x24d2270c11b09c1 0xaa359c513097a))) (q (q (w 0x58c603400b8016 0x36c5c28314926b 0x301e2b88b36970b 0x23da606c21d0c01) (w 0x90c3e44c0f8cd6 0x248c40947c98fc6 0x304e2b883149823 0x304a367c3810d9d)) (q (w 0x187c1644c138b02 0x3022164c5ed0c42 0x163431f4c098642 0x2fea60bc45b182b) (w 0xd442484bfb88b6 0x105c22f4c19885a 0x2aaa20bc63d175a 0xab259acb3517d6)))) (q (q (q (w 0x2e6c59b4beb8df2 0x116c2238a789837 0x307e2c3863e983b 0x26fa610c1c509e9) (w 0x185c11c49bf8422 0x309626387a29847 0x23fa003c0070d3d 0x116c60f469f80fe)) (q (w 0x309e0ea88cc983f 0x18b2614c5630c59 0x2cc1e14c2b8aa2 0x2a6c3b14c2d870e) (w 0x30c64ed8762985f 0x2b6a590c08d1641 0x25c3d14017802e 0x17b41c48b8495b7))) (q (q (w 0x29145bb80890072 0x4743524a4581b6 0x30d62af87a09867 0x30de33b85151175) (w 0x69a61cc37705d1 0xb0c1da4c3b82c2 0x279e4f38a86987b 0x2221cccb190731)) (q (w 0xc52058c0b101aa 0x114406acb850c3e 0x188406a4b198882 0x3bc01c803503a6) (w 0x2c6606d8b1916ee 0x2746012802913a1 0x2ce258cc0971631 0x6025a4cb491732))))) (q (q (q (q (w 0x1ae44e84b858052 0x2d7235cc015017e 0x45c1134b5d8412 0x2fdc0148a4c844f) (w 0x352526c7910f3a 0x1e525cccb770072 0xc525fbc579087e 0x16343204c3f887e)) (q (w 0x18543ca4c41889e 0x2fdc31d4c438c26 0x31046218bf78c7a 0x185418a4a6394c6) (w 0x310e2c083149883 0x279a619c1171865 0x172a4f3c2c513f6 0xddc4f349fb8a92))) (q (q (w 0x311629d84c293cf 0x311e3bf86e90f41 0x30c24ecc20f13b1 0x93c26349139226) (w 0x1d463a88bf09863 0x1fea614c4331851 0x91c12187df1632 0x238e10788e29893)) (q (w 0x545fc4c4b849e 0x1d94374878697f3 0x2dde01c8b76989b 0x294255ccab90189) (w 0x31243d04c4f8412 0x2d2422889969893 0x265e3d28a35158a 0x1625a4cb710f01)))) (q (q (q (w 0xc741ae40b5816a 0x1d1a628c5bb0b7e 0x1d1e00a80190302 0x2bb63ce8aed0f11) (w 0x2e9a199c3330579 0x18445884ba7888e 0x2dd62fb8b749623 0x30e237ec01b0df9)) (q (w 0xa7c0da4c398bee 0x1e02e8006836b 0x52202ec01513a1 0x540034149961e) (w 0x5610a8126800f 0x8202ec33f00b9 0x15641cc4127977e 0xde4207429f8552))) (q (q (w 0x103e61787808733 0x2b724e8c0b317c1 0x26c256ec17d02ae 0x9437e4bbf82c2) (w 0x2f8650480c50052 0x30be24f84971859 0x130a629caa3110d 0x158c26644c38a8a)) (q (w 0x1b5e36b873a98ab 0x6e00d801909ed 0x315e12389bb0ecd 0x1e5a62cc6170c7d) (w 0x16140c64c5b9536 0x132c16f418d86ca 0x10041bd83ae98bb 0x23e605188f886f7)))))) (q (q (q (q (q (w 0x2dda62fc57d09c9 0x2dde5cd8b8908a2 0x2dda145c28b0415 0x1f843d18adb146a) (w 0x30e59e80c296ef 0x1cf259ec09b1375 0x2b1c4434c618c3e 0x159c2aa870a98c7)) (q (w 0x319e552827c98cb 0x184c59b845b0f2d 0x1cdc15e4c69882a 0x11945ef4c6b8752) (w 0x22fc0eb893297bf 0x5ee45f817b0422 0x27320ebc2b30629 0x249a499c3e50422))) (q (q (w 0x83c4cd49278136 0x27362158ad89337 0xc5256ccb710ee9 0x2a2462b4c6d856a) (w 0x25c3c54c578f06 0x2546123895098df 0x90c63747c98f92 0x31be3e489bb158a)) (q (w 0x3012638c3110375 0x2abc2664c05812e 0x27364e681b509a2 0x3102557c5710f29) (w 0x70c0db863f0c26 0x18ea620c0f30072 0xa1c13f4c738af6 0x6d60da84d0850f)))) (q (q (q (w 0x45463ac0010f55 0xee219803a98ef 0x2dde47f8b77110d 0xe66304842b0731) (w 0x18d263cc61d0f8d 0x253443e4c7b8ace 0x7242dd4c7d9756 0x32062a184c898ff)) (q (w 0xca641c9ff0c9d 0x3e0d581a7001e 0xce3d38a9b1145 0x272461241a78c3a) (w 0x93c0d3823b0106 0x309626387a68357 0x2e0c22880391785 0x188444587e50f4e))) (q (q (w 0x27225e1c61d0c3e 0x2ddc56d8c858106 0x10cc63d4adb8476 0x208c3aa88fa96ef) (w 0x1c2c350800e98f7 0x2bf456b8b770abe 0x1e644a686650f42 0x4746188aa50f1e)) (q (w 0x93c11c818504fe 0x30d2643c24f184a 0x1a840cd800f0606 0x131c552878f0e16) (w 0x2b5c57e819f023a 0x704612823916ee 0x17d45f686ed037e 0x87c1278c87075a))))) (q (q (q (q (w 0x6ac13f811d022e 0x118c5c2883e801f 0x157c2b2889f1126 0x1bb40e28c790c5e) (w 0x187c31087611706 0x3c2f586050c3a 0x9fc08e8117043e 0x7062638744801f)) (q (w 0x3142181cbc3098d 0x1e1c387893d0052 0x2bf448c803b0e06 0x1e644a686650f42) (w 0x87c1818aa50f1e 0x4845e181c1023a 0x13fc42746a1822a 0x2e405e80c2927b))) (q (q (w 0x293c2328b2f186b 0x2af40e88787127a 0x1a8404180870606 0x87c0e086ed0392) (w 0x8ec0d5811d022e 0x4840078bc30472 0x3094127827f022a 0x454090800f1786)) (q (w 0x1e72007c24f04fe 0x15242ab8791008a 0x1e1c24285bb0052 0x19942c985b10f42) (w 0x11623a894d149e 0x1e7437685351399 0xc5c4dd810100b6 0x1fc59780590f42)))) (q (q (q (w 0x119408786650f2a 0x24f4527864f127e 0x2af40e887871642 0x1143cc8083010e) (w 0x1e6c0cc819515b6 0x131c3c787450f12 0x8ec1238277043e 0x3094127800f0472)) (q (w 0x6543e74045849e 0x222c3f287a705e2 0x93c022861d1786 0x2fc2022c00f048e) (w 0x194434285a50106 0x1a7c5588465149e 0x120c13b862304ea 0x93c007823b008a))) (q (q (w 0xbb20d5c24f184a 0xfdc1bb85f5187a 0x26c44e8883f1102 0x1bc0d385f90f8e) (w 0xcac19781070286 0x29140768157014a 0x25c06d81c3180a 0x1f943d38b830072)) (q (w 0x6ac30e861f0c42 0x3c12380450906 0x93c1c58275016e 0x1162fa871a801f) (w 0x218430e84c70f25 0x2632007c00f049e 0x2e24037c451006e 0x16a42d082f100b2)))))))) (q (q (q (q (q (q (q (w 0xeb42518c7c834f 0xcea0d5c7e10906 0x6f4447857d056a 0xdc25583f90f86) (w 0x2e2402c836508a2 0x168423b889505e2 0x193c5ad85a50b52 0x120c5d5889b0ca2)) (q (w 0x2dc3f081ab0946 0xde30582430716 0x193c5ad8477034d 0x120c5d5889b0ca2) (w 0x64c0cb88fa834f 0x15742a689bb0116 0x1d7441586231766 0x18bc0c9c5b510b2))) (q (q (w 0x90c01b81a70f86 0x221a01bc7fd0c16 0x182c121803701a6 0x93c4df87a30ffa) (w 0x3c3fe825304a2 0x2bcc47d40378066 0x2bf448c803b032f 0x65e56b8196834f)) (q (w 0x1944327847709cd 0x19458d41ab8cca 0x11d432a85930b7e 0x2945c841c1875a) (w 0x119423b8b2f00b2 0x124c63a41d18ca2 0xaba176c38b092e 0x155c06389af011a)))) (q (q (q (w 0xd4c03283590c56 0x19542c985bf0b76 0x7043f981d105da 0x1adc0d587fb04fe) (w 0x16c08e86eb0df2 0xdc05b86ed04ae 0x3c3f6874b049e 0x22c4dd8a768383)) (q (w 0x164c13f87c90182 0x11d433286550ff6 0x41459787f3129a 0x188c12780fb0202) (w 0x9fa0e8c037001e 0x168446b82ed98ee 0xe2c05b86650c9e 0xd745c287aa8607))) (q (q (w 0xec2df87030e1e 0x1fa43f68afd1232 0xc0e24183030ff6 0x168446685851715) (w 0x193c5ad803503ce 0x19f2195c6650356 0x1fec2dd83538aae 0xc0c3e4878b0656)) (q (w 0x1040df81c9038a 0x3c31181d10382 0x3120e0c24f006e 0x82c37680a500ca) (w 0x12bc27a816d038a 0x31bc3fc87f70be6 0x195434285930b4a 0x2ad423281050ca2))))) (q (q (q (q (w 0x4842178ac70922 0x1d2c3f681c10fea 0x3c311824f04ea 0x2112032c0370bf2) (w 0x7461a081c18e36 0xa843d4818d15a1 0x2e414d8917032e 0x2bf43dc8b2f008a)) (q (w 0x9fc08a80010f0e 0x18c4212843303a2 0x16942d08b8f17da 0x19443278b5b08ca) (w 0xe2c05b8665129a 0x63630582430bf2 0x7f404587b30299 0x90c13f414d82d2))) (q (q (w 0x109400087c08607 0x532195c38b0c62 0x10942af814b0002 0x18bc48c803b0062) (w 0xcac4c08afd0c62 0x182c121838b016e 0xc0c08e8115031a 0x45400087ba8297)) (q (w 0x18c4212842f04fe 0x182c121838b016e 0x944129814b029b 0xdc007824f00ca) (w 0x45400087c680cb 0x18c4212838b04fe 0x2dc400860b0486 0x3c01b80650297)))) (q (q (q (w 0x17b44a58ba0806f 0x19844f1406588ea 0x2e1441d418d8422 0x82c1e1816d07a6) (w 0x1f82195c4750bda 0xcaa0c9c55f0326 0x93c0c687c30166 0x16c34c418d806e)) (q (w 0x72c3f0805918ca 0x11dc32385d10622 0xd9442c875d1056 0x152430d86191712) (w 0x129c2d482f08657 0xcac31743598ca6 0x1ff4121860515fa 0x2e3c16187588657))) (q (q (w 0x2941bb89610762 0xd64232832b0416 0x2eac1b287a308a2 0x186c5c4887d1136) (w 0x1ef2195c4830c32 0x23c428587bf13ce 0x1f043dc87b1186e 0x29343cc43b18422)) (q (w 0x125403e80ee8927 0xc541b2845106b2 0x186c61b88f10926 0xfac10889c90c32) (w 0xec455086611212 0x1984041890907d6 0x18ba195c32b1392 0x90c30287c30326)))))) (q (q (q (q (q (w 0x944129818d0656 0x93c00780370ffa 0x186430d8314831b 0x2a6c5c287908327) (w 0x24240b683eb1596 0x6341088661040a 0x434443418d849e 0xcac0868a9c8657)) (q (w 0x63600787fd031a 0x2e8c2e8857d0a4d 0x12ac17881cb02f2 0xcae228836507f2) (w 0xec62c283111749 0xd661b2845106b1 0x1742249c66508ea 0x124c3c544978622))) (q (q (w 0x27740004493967e 0xec43d587c909cf 0x2cbc052820b033a 0x235c1ac846508ee) (w 0x2cfc24987f30f16 0x1864311838b016e 0x2cc03244938cca 0x199423a86530b4a)) (q (w 0x1ea449487bc80cb 0x17442a4862e8a17 0x142c00082f10396 0x67419583b108c6) (w 0x142e22883650bf2 0x29459784e70f71 0x11dc323850b0416 0x2dc228835908ca)))) (q (q (q (w 0x186430285eb0716 0x142e24982430cca 0x199423b8647092d 0x118c1fc84a08a6b) (w 0x2c9c3c4879d0a6a 0x1e4c0cb84250a92 0x18bc2ee878f0e8a 0x142c5798afd0c62)) (q (w 0xe2c05b831706ca 0x19942fc86050bd6 0xc54249824300ca 0x3c249825104a6) (w 0x93c0c686190c36 0x11442734065806e 0x31243e0838b016e 0x45400041978f42))) (q (q (w 0x1940cb81928927 0x1960c68037001e 0x1a340be815b0fed 0x1fac38881c508c6) (w 0xa4082835f0dda 0x2c845588491004a 0x48421787ab090a 0x1fa459f87f5062e)) (q (w 0x3c127874b0fda 0x53403280370bd6 0x536032818d001e 0x1fec4428243158d) (w 0x1960078065029a 0x6341c580b705d9 0x20c1e1414d801e 0x1fcc079847507a6))))) (q (q (q (q (w 0x4140608b2f0116 0x1fac0df86ed0202 0x4012802905e2 0x1f2401c87ab090a) (w 0x1e2c46b814d04ee 0x2dc3a587ed167e 0x17b400786230716 0xdc127818d0c32)) (q (w 0x1ecc3d781a6829b 0x18c421284e70e8e 0x944129838b016e 0x3c0a681978486) (w 0x1940c680370c0a 0x2b040df85b0829b 0x4143fb86530dda 0x57c2a4855708ca))) (q (q (w 0x26cc3f5862d1562 0x2cfc3fa8121085e 0x3c127874b0fda 0x1a1401b86190c0a) (w 0x9d40c685f9029a 0x65c31180650b6a 0x1814007818d00ca 0x8444e24037806e)) (q (w 0x1940a588a280cb 0x31ea007c00f006e 0x4145974037908a 0x3ec2ca40658202) (w 0x184430e87fe8297 0x57e2d08314829b 0x19443278bad08f2 0x8e429f8c3e831b)))) (q (q (q (w 0x196c5d6863b0c7a 0x265c4ff419790fe 0x69e11c827f022a 0x253423a865b0caa) (w 0x3c0a6824f032e 0x3c5638888832f 0xbb61278bd6837f 0x1bb41e1c1c515b9)) (q (w 0x48442487570f76 0x2d9c13f8117023a 0x65e0cb824f037e 0x2d3a0dfcac710e9) (w 0x65c3ff87f3129e 0x65e007814d049e 0x5c0148c4f1321 0x1a8c38687c518a2))) (q (q (w 0x1d7c13f811d1866 0x2534431882d10ba 0x222423a86550b26 0x2b1c127800f10fe) (w 0x139e0cb825104a6 0x1e94285c4511111 0x45409080210a6b 0x2ce41c580b704fe)) (q (w 0x3c10f861b0c32 0x29fa273c19709ce 0x18f20acc15902e2 0x5840be453f884a) (w 0x2c540c688848a9b 0x28ec0af418d929e 0x196457b8b110c9e 0x187e32c87a08b2b))))))) (q (q (q (q (q (q (w 0x7cc13f81210319 0x234016418d849e 0x2fc1ca402d818a 0x1a2c0c482090eb6) (w 0xe520c4c6bd0a9e 0x82456a80bf06f2 0x2b4c345867d82b6 0x6243ec8b4d1106)) (q (w 0x30cc3dd8021084a 0x2a9441287571092 0x63413f81150242 0x87c007838b016e) (w 0x7cc4a7825304a2 0xb41414189849e 0x26cc2468471002e 0x139c0c48196805b))) (q (q (w 0x63632d8a968313 0x139c0c48799037e 0x3c54d88a08313 0x2f4a0cbc00f0f4a) (w 0x16940dfcb2f014a 0x144328864f08ca 0x139e44e81ab10c6 0x1f8c34fc54d1121)) (q (w 0x67419583b108c6 0x17e410587c502da 0x1194323847717de 0xeb41c5886306b2) (w 0x2ce430e85eb113a 0x9fa195c6190c36 0x82c3e2816d177a 0x69c3ff4359814a)))) (q (q (q (w 0x17a40a9822e834f 0x7bc237860f081a 0x1a642368a510e4e 0x54e00782510d4a) (w 0x54c0a681a70ca9 0x21743af824f1112 0x2bcc232800f105a 0x1941ac8b2f158e)) (q (w 0x3c12781970bea 0x2e220cbc18906ee 0x2d6c5d6863b0a72 0x26fc3278ac7110e) (w 0x2ea0d3c24f03e6 0x1234085895b084a 0x12320f7c46508fe 0x20ac2128bbb178e))) (q (q (w 0x196c631422f8eba 0x69e12789bf034e 0x35c23f89ff0ca5 0x18f42238b670472) (w 0x1fec2b888a886b3 0x18ec2238a5d06b2 0x305c18a43598c7a 0x150c0ea819b0763)) (q (w 0xc520cdc2391736 0x18ec22381d58a72 0x1036327863d175a 0x11b63dd8c3504fd) (w 0x11b20a4c9950291 0x1fd2236c24f158e 0x66c563834302a6 0x2824232829b0caa))))) (q (q (q (q (w 0x2fb4579846d165e 0xddc1d6818d00ca 0x93c0d385f503e6 0x2eb40ea863a82a7) (w 0x193c31e8a3b034f 0x24b42d481be83ab 0x194432784650f42 0x6fe0f9824f0c3e)) (q (w 0x11b60f9865b03a9 0x54c2368aa504fd 0xfb41054153849e 0x6240a9819687db) (w 0x70c594820a82a7 0x93c3e281898166 0x1e94007887f001e 0x321411d4197801e))) (q (q (w 0x93c4db87ff08db 0x112237c00f02a6 0x19542ce846509de 0x1cec62885930a62) (w 0x9435186990e1a 0x17a43e284850052 0x1ffc112822104a2 0x9dc12784e7098e)) (q (w 0x1941bb885d0ebe 0x120c00788a10bea 0x7ba273c00f0f4a 0x12bc44841ef8832) (w 0x1a142d28c6f112e 0x17c40f786510caa 0x8842f487c5095a 0x2dc26387ff044a)))) (q (q (q (w 0x9dc127838b04ea 0x139c44487a5075a 0x3c45085f506ee 0x11be0cb815308de) (w 0x14c42ce84af0ad9 0x16fc2e0872b0e76 0x9402e86a30d32 0x2dc241832b090a)) (q (w 0x94442e875f049e 0x2ce40a6831704a6 0x176007861b0c32 0x43c085842501e1) (w 0x42e232847f091a 0xfc25780a717c1 0x9441e84631122 0x217412784850052))) (q (q (w 0x17a41298251105a 0x2c841bb82210bea 0x3c3e289b71142 0x14b40a4432b84ee) (w 0x164c01285bb0d4a 0x22743428653090a 0x174444810b0656 0xe42fa87c50bd2)) (q (w 0x26dc18b87a51142 0x904110825104a6 0x18640a687c91672 0x17ac302861d0c36) (w 0x65c1d6837708de 0x9d43af885d105a 0x54c13b800f049e 0x253c54b879880bb)))))) (q (q (q (q (q (w 0x1bb2085c1f30cb6 0xd34248414d98fe 0xc520cbc35b12ca 0x66c5e0432b983e) (w 0x164c5ed85688337 0x15240da85bb0fee 0xe440fe863f02ae 0x12340458425084e)) (q (w 0x1fb412781050db2 0x5f21a6cc190e96 0xd3437681c5168a 0x1fec3d58b21032e) (w 0x1fcc3fa87ed0e96 0x7cc13b859505da 0x93c0a9805d0216 0x16540c487c0869b))) (q (q (w 0x5c40aa446f83e6 0x2d3444188b902b6 0x2f6c18a85290b3a 0x1c3439d8c510b26) (w 0x9401486a30d32 0x1f645908485182e 0x2c2c53881f30f76 0x16ec2c98bda82ab)) (q (w 0x18fc2948549062a 0xb460b8425135a 0x1c9c0f987af0f52 0x6245858a710d32) (w 0x7cc2378155032e 0x2145f18878805b 0xffc1058171062a 0x5f456a816d0d16)))) (q (q (q (w 0x7f44dd815710ee 0x2c840cb86a5012e 0x21ec3eb8c170f72 0x1d54422882310ea) (w 0x7cc1278595005a 0x904110825104a6 0x42c13b834d0446 0xb6127815300ba)) (q (w 0x7cc0ea86570f45 0x187c0ea4155849e 0x42c3cd418983e6 0x68c0be4223849e) (w 0xd360e481c50b76 0x195410584e3077d 0x6d44ff84c90f3a 0x7f431f81571482))) (q (q (w 0xd3c21284270722 0x1b64247848d0116 0x67c1a686ed020a 0x1d1460c8b0f0472) (w 0xa43c8801d1642 0x93c0f98787090a 0x93c1e18b66803b 0x2b34576434d8f0e)) (q (w 0xe444d684b903fa 0x1234346808b084a 0xd3437681050db2 0x7412586e30dce) (w 0x1e3c3c38b21032e 0x6240f9800f0e8a 0x9dc587824f00ba 0x174016822302a6))))) (q (q (q (q (w 0x1e7a00ec02d0f16 0x17cc1c380b312aa 0xc141bc856d007e 0x1c2439385bb08e2) (w 0x1a6434a868d0b26 0x1e4459086550d4a 0x12444d9846506b6 0x1e1c2128c19091a)) (q (w 0x1e4c3c7879b0f42 0x94412980210e8a 0x7410f82250482 0x2dc0a082770716) (w 0x7cc0ea865904ea 0xb40aa800f0216 0x76127815300ba 0x42e3a8893d0415))) (q (q (w 0x76016801d0f31 0x26b2016c65703a9 0x259437884910a96 0x9dc376825706b6) (w 0x6262c98a4a82ab 0x1942111c5bf091e 0xefe32c8b1117be 0x51431d844712d9)) (q (w 0xd6c24841458cb2 0x8be212822f0787 0x3ca237c98b014d 0x139e0fe81b701ba) (w 0x11be590846f1349 0x15e418a809709cd 0x305c60c822f0c7e 0x22c237422f83e6)))) (q (q (q (w 0x94411787e088df 0x226c17687fd0482 0x7413b8887028a 0x63412781f3005a) (w 0x10320a2c05d02a6 0x1a3a117c24f162a 0x14c42ce84b714a2 0x1a64386873b18a2)) (q (w 0x9401486a50d46 0x17a43dd8b21090a 0x1fd4112822104a2 0x2094424822f17ae) (w 0xddc0f98277049e 0x17d45f68065031a 0x2e6c0cd422f875a 0x19643fd819b92b6))) (q (q (w 0xeb40f9824f06b2 0x2145e942ed831a 0xd6618a85ab0b5a 0x3104446854908dd) (w 0xd642238ba70c7e 0x12140f780250caa 0x1f7c0438c170f82 0xe2c05b83bf0be2)) (q (w 0xeb40f9800f049e 0xbb41288b0f031a 0x8842f48adf095a 0x9dc17682250482) (w 0x7be11785f506ee 0x19542a083590be1 0x111c454848d08ca 0x152431f842508b6))))))))) (q (q (q (q (q (q (q (q (w 0x65c37681c90b76 0x9dc5878bed00ca 0xeb40c6819b0bea 0xc520cdc24f03e6) (w 0x1a9460b81490a52 0x5b40be81970f52 0x2140fe820b02ae 0x2c3c1d68bed012e)) (q (w 0x19520a4c5f51832 0x111c20c863f1206 0x17a425685f10292 0x904110825115be) (w 0xddc13b819b044a 0x7bc11785f500ca 0x7412781f3028a 0x1e8a0a2c15300ba))) (q (q (w 0x28c43ca4149837e 0x18ec5d6843f0f16 0x7cc3cd865b0c7a 0x6fe32d8a628337) (w 0x66e0cd821f0f36 0x12f43ce834d02a9 0x20c043884f17e2 0x1940f9878b16ce)) (q (w 0x1e8c3c78b0f14e2 0x93c13b819b0292 0x265425c8a5082ab 0x65c4e0848d0d4a) (w 0x9442f48021084a 0x55410f82250442 0x29c45878c190f1e 0x5043d185f500ca)))) (q (q (q (w 0x5140a4819b0906 0xe2c13a80b7005a 0x54c13b800f049e 0x17400e837703e6) (w 0x1762c08794803b 0x2eb431d8a411705 0x5065b3841701be 0x3c4528a970f4d)) (q (w 0x2b1c4454145803a 0x54e00e81450293 0x20040a982410511 0xe2c12781450282) (w 0x7400788a503e6 0x5163f7863e8283 0x7400788a503e6 0x2d344494153958e))) (q (q (w 0x2a0c00b41558f4e 0x5c444c40178182 0x55c57a868d02fa 0x940fe883f0d2a) (w 0x5c242808b0052 0x9043f281551676 0x30c4400825104a6 0x1e9c57b84471706)) (q (w 0x9dc41788610ec2 0x120c3e382750d06 0x3c45281f30282 0x18fc00e824f1102) (w 0x22940f98153028a 0x93c54c801d001e 0x53200bc01d1102 0x4840108b1f043e))))) (q (q (q (q (w 0x9fc08a8117023a 0x21843b0838b016e 0x50400b86370a92 0x9600e800f114a) (w 0xf4c16688af0305 0x2efc533883f1132 0x224c3f2868302c2 0x16342c0832d0662)) (q (w 0x2e6c5208b83183e 0x15240f9824f04ea 0x22040a0800f114a 0x30bc5f4414d803a) (w 0x200401082410fca 0x9d405b87c7029a 0x18dc44081f30716 0x744528141002e))) (q (q (w 0x743d38025001e 0x52200bc24f137e 0x3c00e88a5152e 0x224c61d87e4804b) (w 0x2e0c60f858d0f8e 0x8e45208b9b030a 0x54c31b82870a92 0xe2c05b87a7004a)) (q (w 0x3c45281f3049e 0x10944e04025803a 0x30c43d341498c7e 0xa942948afe829b) (w 0x2e0c18c84671126 0x124424689bb135e 0x5140458425088e 0x21843b081490c7e)))) (q (q (q (w 0x1e9c60b85f506ee 0x27c45f0414983e6 0x224c17884af1132 0x18dc2c4800117d2) (w 0x8842f487e50292 0x200412882250482 0x2dc3e38b21029a 0x7cc127838b04ea)) (q (w 0x9dc1bb800f114a 0x5c01285f500ca 0x743d388a30282 0x9e4007c24f137e) (w 0x7613584c6802f 0x22b400040258c3a 0x110450d8b3880cb 0x15f428e85ca8283))) (q (q (w 0x53613582048293 0x2fda0a9c5211485 0x55632d8789175e 0x1a3445984690d29) (w 0x6162dd898b0b32 0x6aa0cbc26b03a9 0x31142f8419b867a 0x187400e87a28357)) (q (w 0x11b20f7c2430ffa 0x1ff430e81ef04d6 0x25120f7c0170486 0x84447f87fd00fa) (w 0x5c0f788a1136e 0x3c0c68c5283df 0x65a110c7a303de 0x7bc0f982210cae)))))) (q (q (q (q (q (w 0x11fc0d3864c832f 0x9045518bce834f 0x2ebc00781970ffa 0x18f4223866d0c76) (w 0x8840f980170cae 0x554633422583de 0x88400787fd0482 0x8940f781f3002e)) (q (w 0x1ac0774155832e 0x4cc000406b81e6 0x16a413988d7146e 0x11d4571894d03be) (w 0x3c13e41978cca 0xe4c45a87f683df 0x178430489bb0412 0x18b4045808d017e))) (q (q (w 0x1fb43f4874b1686 0x270405c8b2e8443 0x65c0ef87f308ca 0x8841a987fb0cca) (w 0x421288d70a52 0xe2c05b81ef022a 0x740aa87c90f56 0x1fd205cc0170486)) (q (w 0x3c12180b91546 0x50205cc017003a 0x79c1b780bb00de 0x2274431819b0266) (w 0x2f4104829c80df 0x5cc0b88a84817b 0xb0c166889709ee 0x264441e83d30782)))) (q (q (q (w 0x17941bc8b09017a 0x27a41ba85e70bb6 0x1d7c42e83950736 0x31441658c5c817b) (w 0x1a940e381730b76 0x224452886fb0e1e 0x2c944dd82090302 0x11d405e808b017e)) (q (w 0x20b442e819f10fe 0x47408b84830ebe 0x172205ec00f04fa 0x224426582a9054a) (w 0x2fc59289bb0302 0x2f44e089af0116 0x11442208b390a52 0x45c08e80bb084a))) (q (q (w 0x1f14037827d022a 0x3c1c580b70906 0x2e43ff80170f92 0xe440da401d803a) (w 0x2222037c42d084e 0x2e4007801d1546 0x193c2d28750803b 0xe6a05cc26b0cca)) (q (w 0x18ac2ab855d15d6 0x30cc35c86e10b82 0x26ea05ec117002e 0x10ac50c414180fe) (w 0x2d0c5aa85c10866 0x2f40a0879d0aae 0x1d143c780c31322 0x9f461a8ae90f26))))) (q (q (q (q (w 0x1e243c3800f0f42 0x2f600b826b048e 0x155c35281c70b75 0x604104879d14a2) (w 0x2f404580bf1376 0x2e43d0827d022e 0x1e4c3a2878f0906 0x9ac11d878715d2)) (q (w 0x3c00b82470f12 0x743d2800f18ce 0x2f6121878a8173 0x5c00e80b90f4a) (w 0x422887f4803b 0x1eac0f781150242 0x2dc12180bd167e 0x7430e81550716))) (q (q (w 0x142c05d40b9802e 0x1f1413e81150242 0x186405c8b390f4a 0x2dc00e861d0c36) (w 0x18ea00ec00f0716 0x2e658a863d17fa 0x196c0f78bd71549 0x740f9826b03aa)) (q (w 0x30cc33e88b88187 0x2124412811d022e 0x50656981210eae 0xa7c1bc8bb70975) (w 0x2c8a0aac3950736 0x220c0a081550116 0x1f6418a8b4d0a52 0x904212845b088e)))) (q (q (q (w 0x1fd441288490176 0x47409087bb0172 0x2dc0c681ef022a 0x188c00b800f0716) (w 0x2e6061801d03e6 0x16205dc47b01b1 0x7ba06cc8cd006a 0x2e400e81bf154a)) (q (w 0x222a00ec0170186 0x1f9458c80b99546 0x7400b800f048e 0x60c59886b88187) (w 0x16ec04b81fd02ae 0x152413e81170b82 0x120c54b8145163e 0x1f1c4a38861001e))) (q (q (w 0x2e400e80c3114a 0x743d3801d001e 0x2dc22981268187 0x22943d3800f0716) (w 0x5c06188010486 0x7400780b9003a 0x5e1368b80801f 0x1c1a00ec6111085)) (q (w 0x182451440b98636 0x259c2a340c38e0a 0x45e47a857b003a 0xb4221826f034d) (w 0x195c308867f0c7a 0x4764b78c5e805b 0x49e0528465076d 0x18ea0a0c00f0f6d))))))) (q (q (q (q (q (q (w 0x8fa0a2cc170fa6 0x166a0aac61d1906 0x8120c6c345173a 0x17d44f04197841a) (w 0x59c10783fa8337 0x137415e41a783f6 0x230a0dfc30b0c36 0x75623f841b0626)) (q (w 0x19520f7c61b0845 0x80430c85f10a82 0x20a20fdc911062a 0x2ec426782a112b2) (w 0x55c05187c10e2e 0x1b72110c7bd11a2 0x37403542258c32 0x2ee18a80bb0286))) (q (q (w 0x2cfc53c83031671 0xea415980bb0c36 0x15fc52b8225022a 0x8944e1820f0146) (w 0x8fe1fd85a2845f 0x116431f87370175 0x89411f822f0c22 0x84410780a30afe)) (q (w 0x6ac31f422f9386 0x1fda0d5c61108b2 0x2042143c7f91246 0xa1c18182899822) (w 0x22444918896853b 0x2ec2a2872d053a 0xa840ab81150be2 0x15fc1d482b30326)))) (q (q (q (w 0x23444e1820f0146 0x7ea05dc22f0356 0x8bc051804f03aa 0x2ec22b844501d2) (w 0x41c5e940bb9386 0x50a0d5c05504e6 0x83c2bf81ab0176 0x83c11f822f1386)) (q (w 0x2ee05189c30422 0x28c4fa80e91221 0xbc4100820f0422 0x23340b540e984e2) (w 0xaf41868331039a 0x9c413580e90666 0x115c0af868481d3 0x57e32a865108b2))) (q (q (w 0x7ec0b580eb18e1 0x14ec05189db11a2 0xe0c30c85f10a8a 0x6ae22b8445062a) (w 0xf9423f864d0d0a 0x11641d3857f079a 0x18642f88541089a 0xea422b8445062a)) (q (w 0xfea0eac0a30706 0x113405188ff12ba 0x1eb44d8876a83f7 0xa43b4422f900a) (w 0x88412181830fd6 0x93c468815704f2 0x23440ab822f04d6 0x4844d942218afe))))) (q (q (q (q (w 0x222441e8783113a 0x6ec0f3822f0442 0x3ac468815702d6 0x7ec47480b31222) (w 0x14ec2a281d505a2 0xc5430c82250be2 0x1164226844508ae 0xcf41d483a7084a)) (q (w 0x9cc2bf80a30706 0x1114226815e83ab 0x1a142a0864c82bf 0x15fc1c181ab0be2) (w 0x28c47f844d08b2 0x11fc22b8445062a 0x1cf20d5c445089a 0x115c18a81ab0706))) (q (q (w 0x111431441ab888a 0x44448841e788ae 0x6ac139815f021e 0x28c47f857f03ce) (w 0xa1c121889082bf 0x20520d5c27909a2 0x2064408881316c6 0x93c0ea82a10356)) (q (w 0x6ec18886850c9e 0x12b429d85410a8a 0x24442f8816b01d6 0x2cc30c82250e7a) (w 0xdfc4e880b1062a 0x23fc468815702be 0x113422c857f0146 0x1f6a075c457088a)))) (q (q (q (w 0x1f9a0afcb2715ae 0x1f2440c87cb048a 0x150419e86548357 0x17c406e847f062a) (w 0x3bc07a80350326 0x3ac05180bb0162 0xe941fd82b31502 0x3ac05183a90422)) (q (w 0x36205dc20f0706 0x5ac0a1805100ea 0x3ac2bf80a301ea 0xc3439b81fd041e) (w 0xf3419982bd0162 0x3ac05183a9074a 0x2ee05d837f004a 0x82a06cc3df11f1))) (q (q (w 0x127c24a80590e92 0x3d4041813301d2 0x2a5419980b101e6 0x3ac05183830752) (w 0x2ee05d88d101b2 0x7bc0598473034d 0x25bc0df80dd1222 0xea41d28b33056e)) (q (w 0x2ec07580a30706 0x18fa05dc0a303f2 0x15944c240d98c22 0x131c06d801681d3) (w 0x2404840178c3a 0x163a004c0c1018a 0xb3a075c30b0626 0x7cc53e4143879e)))))) (q (q (q (q (q (w 0x69e339881e8327 0x6fe439800f0f09 0x21420bdc21102f5 0x121c13f41d58a3e) (w 0x7be37c871083cf 0x1e320fdc6071855 0x15c460e42219536 0x1c4177422f8f1a)) (q (w 0x28bc03789b480e3 0x45c47b423f9676 0x299c40841178a36 0x1f2a143c7ad1026) (w 0x18444a9429d94f6 0x14542d28972853f 0x9844cd42cb8cf2 0x2ddc57e870485db))) (q (q (w 0x88440b42ef95ae 0xcb641484ce85e3 0x206a1a6cb5309e5 0xa944e643538176) (w 0x2fc3ee43599852 0x22cc34682830e22 0x5440be818302de 0xa0c4e087228723)) (q (w 0xe562458491017e 0xe521c8c42f0721 0x288a1cac4910232 0x1c3414186a3017e) (w 0x60c1ca835f155a 0x273426581510722 0x200c3b58a65085e 0x202c40c874d100e)))) (q (q (q (w 0xcf4471439186a6 0x206c1c8807b80f6 0x26821c8c815100a 0x1ec155876b011a) (w 0x1ee1a9880b02c6 0x154403d85630721 0x206c40c881514ca 0x155c532407b900a)) (q (w 0x23a03dc81900f6 0xd62047c42f016e 0x1dac4298b3b0c4e 0x1ec5a68811011e) (w 0x202c3a688071006 0x26c203dc81906a6 0x943f3408f8346 0x18c440d83598c16))) (q (q (w 0x202c217876b011e 0x206403d87cb06a6 0x44157408f8dd2 0x1a2450686f514aa) (w 0xe4621786270c12 0x13945c685eb0361 0x274440689af0542 0x34c0d589db012e)) (q (w 0x23c402851d0722 0x157c2b38811102a 0x1ec3e585650aaa 0x10bc40388030a92) (w 0x1ee40c83531016 0x202c40d83591491 0x1ee03d881906a6 0x2612029c053075d))))) (q (q (q (q (w 0x2fe2047c56502c2 0x5f40c180fb038a 0x122405c435384f2 0x18bc31a85c10c12) (w 0x238a05cc55f1232 0x241c3be435984d6 0x1e7a1c8c813001e 0x21aa1cac8990176)) (q (w 0x32a1c8c3950722 0x83452340cb8126 0x2bbc10688c0872b 0x2db457743918722) (w 0xede1ec86008737 0x17021dfc2450945 0x10a431643cf8abe 0x196449743d98c12))) (q (q (w 0x105e05c827e881b 0x106618580df1751 0x249220dc65d1241 0x18c1704427885e) (w 0x98432e865080c7 0x182c1df442d8c22 0x193c4ff8238877f 0xd4c13f446d8c3a)) (q (w 0x11be36b859c86a7 0x133223dc5570b71 0x15da009c9690026 0x172a242c169097e) (w 0x1874327449f8ade 0x23bc1c844a384b6 0x12e628a8390896f 0xb4225dc50f0721)))) (q (q (q (w 0x13b429142d189da 0xb4e27682d2897f 0xe4225ec4bd0721 0x13fc1c844c18982) (w 0x13762808390898f 0xe42273c5a50721 0x14241c844ef8a0a 0x1406283839089ff)) (q (w 0x16c2282c50d0721 0x145c1c8450789da 0x142e28983908a13 0x149a286c5190721) (w 0x14441c8450f89da 0x144e27685248a23 0xe4227ec4fd0721 0x16ac1c845158b3e))) (q (q (w 0x14662d783908a2f 0xe4227dc4fb0721 0xb341c845238b4e 0x140e2818390859b) (w 0xe420bcc1790721 0x261c1c845259256 0x14c64bc83908a4f 0xe422a1c4ed1181)) (q (w 0x1d041c8454594b6 0x157655983908a8f 0xe4226ac4d50721 0x62c1c845699582) (w 0x84e10983908317 0xe422b6ca030721 0x2aac1c84577943e 0x167e49683908b2b)))))))) (q (q (q (q (q (q (q (w 0xe422d1c6c10721 0x2bd41c845a59372 0x16ae49b83908b4f 0xe422d6ca210721) (w 0x13b413145af94a6 0x33e067839084c7 0xe422d8cb590721 0x7fc1c8425584aa)) (q (w 0x172648f839083ff 0xe422edc8eb0721 0x217c1c845e7979a 0x187e47683908c1f) (w 0x1712313ca2b0721 0x2f441c845c589da 0xf6e1ed83908c53 0xe42056c0ad0721))) (q (q (w 0x99c1c8466d97c6 0x19f65f3839084cf 0xe4233fca930721 0xe741c8468f8d66) (w 0x1a8659a8390873b 0xfb2359c4ed1889 0x13b455343ed89da 0x1a0634083908d6f)) (q (w 0xa22112c2250721 0xb2c1c8428989da 0x5ee276817a8597 0xe42143c4ed050d) (w 0x13b4261439194e6 0x73e27681ce8987 0xf02145cbc90515 0x10bc31a44ed879a)))) (q (q (q (w 0x1af604d87368d73 0x72c083807500b1 0x85c25b46c18522 0x193c03c833c842f) (w 0x1cb4261884e80f3 0x1b5e273864c8987 0x2ec3bc800f10cd 0x1b66445879b0dd2)) (q (w 0x203a36ec4bd0be1 0x1b663cd86d91602 0x85a371c16b1789 0x139c32742178156) (w 0x12ec25e86808dd7 0x91c00784168d03 0x1bc62c98504882f 0xc6415681ef06b9))) (q (q (w 0xd76547820483df 0x3ba37dc61b0be1 0xa52035c06b03a6 0x183a38bc66304c2) (w 0x15e4508460f86c6 0x2e0a391cbad0c7a 0x1154221839f12ea 0xe7e60785370a36)) (q (w 0x50e2d181430bf9 0x13ca2d1c5790c51 0x21022fec341068a 0x17942fe4629801e) (w 0xa41704727875e 0x2802395c341067e 0x2182396c341067e 0x122a3a0c8590cc2))))) (q (q (q (q (w 0xfbc36c8747885e 0x29623a4c343067e 0x1d0436c874b885e 0x8123a8c5f90e83) (w 0xfac36c44fb89f6 0x1d56314877087d7 0x1b621efc3df0db1 0x4d436c46618cc2)) (q (w 0xf861f086d8826b 0x1b621eac3d50db1 0x19ec36c46698cd2 0x196e32d86d88cf7) (w 0x1b62338c6710db1 0x112c36c43ef87de 0xf8e1f186d88897 0x1b6233bc6770db1))) (q (q (w 0x4cc36c445388a6 0x113622686d88267 0x1b62332c6650db1 0x114436c444f889e) (w 0x112622486d888a3 0x1b621b2c3650db1 0x11cc36c447588ea 0x11de23b86d888e7)) (q (w 0x1b621b5c36b0db1 0xd9c36c436f86de 0x127624e86d886cf 0x1b621e9c3d30db1) (w 0xf2c36c43d787ae 0x125624a86d88797 0x1b6209cc1390db1 0x10f436c44998932)))) (q (q (q (w 0x10fe21f86d8887b 0x1b62220c4410db1 0x4ac36c412d825a 0x4ee09d86d88257) (w 0x1b62255c4ab0db1 0x129436c44a18942 0x129e25386d8894b 0x1182254c4a90db1)) (q (w 0x120c23f44618906 0x1206241848088ff 0x1a121b9c48306e5 0x120c34146858906) (w 0xfd624183f48d07 0x11721fdc48307f5 0x120c22f445d8906 0x4fe241813e88bf))) (q (q (w 0xff21fbc48307ed 0x120c1f943fd8906 0x120e225880887e7 0x45a0a4c3630291) (w 0x85438b41178cd6 0x5633180148db3 0x55238bc247158d 0x17dc174415584d6)) (q (w 0x45e08b839e8eaf 0x2ffa08ec30b0239 0x111420c439f8032 0x1d6613a8b0c8833) (w 0x18f23adc42514b1 0x274c42a475d8896 0x15243bec5710ef3 0x1e4e3ac86130c76)))))) (q (q (q (q (q (w 0x2eb43cdc43f0629 0x1d643c981f30c7a 0x7cc3ad863c8f27 0x18a23acc7590f26) (w 0x214449c877107ca 0x201c42c850d10c2 0x178c3b846298eb2 0x2521f3c3e707be)) (q (w 0xd0402240958896 0xf6c01b40458686 0x10c00780450ee2 0xbf417a804b0092) (w 0x1d64403862905fe 0x178c04d88408bc7 0xe9c33681d68c53 0x21041f386cf0706))) (q (q (w 0x18a43ac88070bc6 0x178e585885487cf 0x4ec1848349051d 0x1de2314c25f025a) (w 0x184431d85490d42 0x2104396803110c2 0xbf402483e71062 0xbfc021804b05ea)) (q (w 0x19b632c85e287cf 0x21821f3c86107ce 0x1df418a466d8cda 0x18ec31e85490886) (w 0x18441f3866d175a 0x3c3b843e790c2 0xf844844443900e 0xd0c1a087268cdb)))) (q (q (q (w 0x1b3e42283e70bee 0x2102393c71b1081 0x23f4426875b8e5a 0x19ac364883111e2) (w 0x178c42c82110d9e 0xc400e88548cd7 0x12bc43084251616 0xd0c19f85fd0916)) (q (w 0xbd402580490086 0xf9c2f982ff05fa 0x1adc31d45fd8cd6 0x11d4328864d03b6) (w 0x16d443086110cb6 0x19ae1f385fd0d9e 0x17f4364c44f0f35 0xf5c1e587548ef3))) (q (q (w 0x1d6440385fd0d9e 0x1cb429b80308eab 0x12c02480431082 0x20c417f82fd05ea) (w 0x2be43aa84a106d6 0xc62fe866b10aa 0x25241d280a10279 0xf1c083803106fe)) (q (w 0x128403b836b05a2 0x1d6436783e7094a 0x19ac57c88550eaa 0xcfc16e40318bfa) (w 0x11d443041078682 0x17f43678031027b 0xf1e23a81de8063 0xc43bc8613172d))))) (q (q (q (q (w 0x17f4335885515f2 0xf9e22489d68063 0x17f625280770941 0x41a276c2cd09d9) (w 0xcfc23d41078542 0x12f44ab447b868a 0xf7c493466b8a16 0x217423d88548d9f)) (q (w 0x1cb6426847b8062 0x275a3aac43d0629 0x178a3acc381087a 0x17722f1c8610cca) (w 0x12402188610176 0xbfc17e82f50096 0x143628686028bbb 0x3032301c6430be1))) (q (q (w 0x217439587710e92 0x1d262ee88410062 0x210410d821d0885 0x17743ad44438bba) (w 0x110e22185fe8eb7 0x110c290851f0e59 0x2104018885d0ea2 0x1d2c42044438bba)) (q (w 0x1486018885d0bba 0x1ecc22187491061 0xc442e85f90e82 0x178a221c5dd1082) (w 0x177439345e38a42 0x21142fa83410686 0xf6e221885907b6 0x2104221804510b1)))) (q (q (q (w 0xe1463640458bba 0x11d42a483c1171a 0x21543a585b907a6 0xd1419f85db0a8a) (w 0x201c285803110ba 0xb342ee8841001e 0xf6c3b88045006e 0x12c02482f505fa)) (q (w 0x11643082ff0086 0xa843e88549008d 0xcfc16e83cf13a6 0x11e018885d0682) (w 0x41e02281071061 0xe242f8861b10c1 0x25d4272857d062a 0x11c42a84bb020e))) (q (q (w 0x11625e80451062 0x74416683d305d5 0x14242ee88410686 0x2e8a023c52106d6) (w 0xc5419e836300e2 0xb342d383d10b5a 0x17d4430803709ce 0xbd402580490086)) (q (w 0x110c42c82ff05fa 0x218201bc5090bc6 0x178c19885cb09ce 0x10e02285dd0582) (w 0x17740218509057d 0x28044184043808a 0xd0419f85090093 0x11442685dd1082))))))) (q (q (q (q (w 0xa944fd84cc8097 0xdc430883109ce 0x178c2ee88410bb2 0x12c0218045109a) (w 0x1143ad884c806f 0x12c02388308097 0xdaa01bc043006e 0x2104018885d0e96)) (q (w 0xcfc02480370bba 0x21342ee88410682 0x114426847b008a 0xde1e98c2c8063) (w 0x1cac3b883d71471 0xdc41882d10f66 0x21040e0813d0062 0x17cc1a083430bba))) (q (q (w 0x148422188590062 0x1d9c00787ca8063 0x107c21085f0806f 0x116094834a8087) (w 0x59a023c05503d9 0x150c577404982f6 0xc4376404b841a 0x1c601889ea80ab)) (q (w 0x1c12083c0310d29 0xc435141298062 0x136018804c827b 0x1a620b3c0310d49) (w 0xc438541c18062 0x7b6018870283a3 0x1a2215fc0310d25 0xc418342c18062)))) (q (q (q (w 0xbd6018870685d7 0x23ea17ec031168d 0xc41c742ff8062 0x29e01880a6860f) (w 0x2dca19fc03106e1 0xc45c343418062 0xd160188a2c8687 0x1a1a5c03109c1)) (q (w 0xc411340078062 0xd8e0188c32844f 0x22ca0dac0310369 0xc44e643718062) (w 0x1be018806e871f 0x8fa0c2c0310309 0xc4556423f8062 0xbbe01882ee879f))) (q (w 0xd4a1a3c031068d 0xc405c43538062 0xf5e01884168173 0x2652018c0310185) (w 0xc382e6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66498742336049359281397801),(2,8892253976570780434572),(3,342298862460968969),(4,1243039678790311958),(5,79791760610380616759902217),(7,5704785945),(9,486445391383642117),(10,140204444410049),(11,1148546560390693021),(13,64878099054599),(14,1148557009375502556),(16,8117522257818525302908),(18,17114292381),(21,9740205143287027277828),(22,9408979025201156759739),(24,119688268305301607599849532),(25,2080888),(27,864785696656367660),(29,563012081533165628),(30,9445881489759491432608),(31,4501537034272000925731),(33,15168397467),(34,1153027619828375709),(35,131953275011231),(36,16711450727),(37,1581159),(38,1823983139865886726),(41,19608181976366106143532830172054077444),(42,2324550987356571828230),(43,1139539363417522260),(44,11678236816),(46,9335137999115062558876),(49,360328107061944337),(50,4300331398031409449139686190055465),(53,9224362931587671867540),(55,250093207818249693758031446020),(56,3800475185030400884740),(60,77380661420846273020133608),(61,9298023790596242014249),(64,1135035763789889620),(71,563005482785415209),(74,1139529467275976800),(76,120960776315037),(79,1139528917520195737),(83,215421515808933400127878594564),(84,53332488216599),(85,1253479),(86,1148519070318067814),(88,115459392512148),(90,118209178165392),(92,37783101205456476677972001),(93,17114505373),(94,837755300987019325),(97,144296839352552605758951502419591453343750),(101,101165808427144),(102,65289410679056260041703569),(103,132506520494182),(105,563017030140862524),(106,981896881503576221),(108,140204713017564),(116,563005482785415204),(117,1080994217999425708),(123,58830650449961),(124,16779067611),(127,563017030878896187),(131,1783450743219552262),(133,77078245448945237078007958),(134,563003285440045115),(139,9445872513350387933397),(142,72846414752968926645887181),(147,1004385737951076422),(148,1783483732595408962),(149,88521357631584),(150,106113677910112),(152,140200081891487),(153,88521223315552),(154,106113677893728),(156,106113677860960),(157,106113677795424),(158,1751925545827958790),(159,5940563246247708852321),(160,116552594948121),(161,9445854489604150321254),(162,77380587633854030900600916),(163,4612235519711112863829),(164,9445818464106740031689),(165,34636696854548),(166,140200283406502),(168,22542404493329),(169,1148554810352017592),(170,1153061704890155162),(172,463903200232415267),(175,1026915281429946428),(179,1765436344710070278),(186,1324083581899038754),(187,1324114368627269666),(188,11745419366),(189,16711327847),(191,328785315336847385),(194,10323059698187061947150365411412436703578207338500),(195,1031440873437167660),(196,1148555356684542047),(197,118761685852262),(198,33854018603800831694340102),(199,12349440044),(201,139104932823104),(203,12953567398),(205,4464575990481239482406),(206,128655344099495),(210,486444291267928132),(211,1139527814250102848),(212,90714608574489),(213,1135012671697289277),(215,8560262138234951237701),(216,9224317895593277235348),(218,30528697701513611872092164),(220,486444291267928137),(222,563006585048506409),(223,139652205051969),(224,1841997538375368710),(225,1343645),(230,12819243169),(231,1080995317913362535),(232,1837526928123854914),(233,1126002721985609872),(234,136904567234713),(235,1053962173867958469),(238,106114751766686),(239,1153061708514549982),(241,563012082606809147),(243,436901396898914364),(246,1769972933713297474),(247,29017319088586640263872516),(248,9408830389920846012573),(249,2072827),(250,106113341882412),(253,68726658211932),(255,77380661380308925886701670),(257,631424986680919950936589779111),(260,2751750152),(265,106113140916326),(267,140754200338585),(272,16711680064),(273,77078245228215522780905504),(274,140203504844902),(275,14610114065644726198278),(276,59380809375812),(277,5192893616968946859717265602453512),(279,9335137999114189930560),(280,16711630906),(283,1031445275377049801),(286,141300197499030),(287,250093207523047748132936032262),(294,1148554807130562720),(298,1085496715363328102),(303,140753663172768),(305,77380661375799280354730087),(306,140200686117008),(307,102816082477158),(320,9335047913925221113900),(321,53332421550100),(323,8412580048120551309357),(324,8412580045369423429668),(325,633902377916621087640570748998),(329,9445881489759692783776),(334,9335119974268372779052),(335,140204713124060),(342,11953868503918762827780),(343,11953940561512800755716),(344,11953940565911115702276),(351,1806001730732261442),(352,1751958535203815490),(355,179226167279687),(356,9261296970277437530260),(357,9408961006403526860902),(358,118210990497894),(359,14362935495),(360,13423403111),(361,14362927207),(371,8117526774615044055188),(372,4353895523839958990921),(373,1824016129241743426),(374,140202162528409),(375,14610384303065060048941),(376,12885884992),(377,8560262142083443769353),(378,32040076413534074370097218),(382,277331515939669833294700625964),(383,262470491963644309505084358662),(385,68723839295520),(387,19608344257929180757610945773991755782),(388,132504104607902),(391,101165875511440),(392,132503030833310),(394,15705260236),(403,14295531673),(405,9335178529862105907357),(406,563009333827960868),(409,125357748953229),(411,64383048450324653810204820),(412,18777597010780121137247816918254010372),(414,17114325136),(415,32039744327097051387052036),(416,119688268377361402070319164),(417,119687235102965553036509190),(418,29015916919841163460083718),(419,3763342978062366261264),(420,12953575568),(421,15089873537195483340806),(422,77380661137051867469856838),(425,3542067629116113584152),(428,17114292377),(430,104465954095207),(431,12396716465226405969936),(432,9445818464105129156753),(433,14462540113055049785350),(434,132505178579040),(435,114912723607648),(437,132505178546272),(438,1153058406757933216),(439,132505178087520),(440,32039854976030798694629380),(441,1080978823225409633),(445,531475889428029510),(446,1824007332880351315),(454,9408924973208125767857),(455,2535551290036872328000071144620036),(456,1153058409979248742),(458,14429987006),(459,534855084482157975776111304724),(460,563001636575420442),(461,12953567416),(462,1139532216323973222),(463,2435177405305369935876),(465,990910679707459780),(472,9335178529861367341213),(475,1153058408234557624),(479,68727060521005),(481,508960090381090833),(483,9445881516151193395296),(485,119311441764448),(487,277330608654923735874344075280),(488,1153061708313092311),(489,119311441666144),(490,136903762042976),(491,4612194961473526931481),(492,68726725288027),(494,1153058408234418329),(495,119311307448416),(496,136903762026592),(497,119311307055200),(499,972894631594926176),(500,977366891315003476),(501,136903761928288),(502,9445881521095975288935),(503,136903761535072),(505,9150562459341049888865),(506,8006850814871858249825),(507,9150562459341049495649),(509,9150562459340244189281),(510,9150562458240732561505),(518,1148557009375559900),(519,10201530392),(521,137454121885915),(524,8080633273821294731412),(525,1148557009979556033),(531,563003285440004155),(534,140204712902849),(539,138548599554134),(542,121510733455456),(543,139103053766752),(544,121510732996704),(548,121510330736736),(549,139103053717600),(550,121510330343520),(551,139103053652064),(552,121509793472608),(553,139103053258848),(558,9298154428528259072097),(559,8154442781860312612961),(560,1135028616360591457),(561,1085493419445952713),(566,1153061705091604652),(567,1328622920084013102),(568,1576312102422495262),(569,140202699612256),(570,140202699579488),(571,140202699120736),(575,1004422578033639521),(576,1144036915529629793),(577,139103052759124),(578,129207985799341),(585,66498742336044959153856545),(586,122610110439520),(587,77380144857966262831390878),(588,121510598811744),(589,140754468831419),(590,119311038685280),(591,77380144857965714686648528),(592,9445732885817342951520),(593,1153061708312879291),(594,9445732885817342558304),(595,9445732885816805687392),(596,9445732883617782431840),(597,9445723876418527690848),(603,1153058409173942374),(604,136905372803174),(605,132506789388390),(606,15369789542),(607,1117024664621449319),(608,15772442726),(609,1148543263399436391),(611,131406874599526),(612,128654404575399),(618,1062975419631042662),(622,124807925784678),(623,9445872513899606876325),(627,140203907735654),(628,12886245440),(630,8191322759759008440422),(631,1071984269831225446),(637,1076488416798376038),(638,131406874861670),(639,1044959371652808806),(640,1071984269830963302),(641,131404995551334),(642,1071980969417031782),(643,1080995317913337959),(644,132506789159014),(645,128108474212454),(646,1121515067961442406),(647,1117020815994978407),(648,136904835899494),(649,1080992018976014439),(650,132507192090726),(651,140203773485158),(652,140203772993638),(657,132507191599206),(658,7969961829224621981798),(659,1031442525658071142),(663,1837520880809984030),(664,1031441426146426982),(665,436884902144081951),(666,1135028615890567264),(667,1153060609002873052),(671,140754468946013),(675,1148547663123529830),(678,55528357437478),(679,24741763293189),(686,71939646042765478754328612),(692,1062975419899781222),(694,1148550411500175462),(699,1121522215793655910),(703,14295769245),(714,1139543212245418086),(717,1648379043718709294),(718,1648378493627318318),(719,1148557009375182950),(721,9408979017502763098214),(722,1085497267937640550),(723,1085496717242605670),(725,1062977070777794662),(727,8781695138458540515430),(728,1085496716101468262),(729,1130535463905878190),(734,508967238280421393),(738,117658214129767),(739,56628003282952),(740,1148555360107765862),(742,1148557009912447166),(755,9408979020804116889702),(766,9445732885817342435424),(769,1157565308007629010),(774,1148557009912266936),(775,77380661380311125379850342),(783,1153061708111552614),(787,1153061708111528038),(788,1153054008711512160),(813,141304359002208),(816,141304358969440),(818,141304358903904),(820,141304358510688),(821,1062975420436652134),(822,140754200207456),(824,141304224686176),(825,141304223629376),(826,141304223498304),(827,141303956250720),(829,141303955857504),(830,76473450452709699896279142),(831,628948804444712786571789123686),(832,1148550411499913318),(833,9482770504547611181153),(834,9482761497348356440161),(835,1751936541212590084),(837,1769950939722072068),(838,1787965338231554052),(839,1139536613296414822),(840,1805979736741036036),(843,963886876476629076),(845,120960776315028),(846,3252489),(847,9298185902037395644454),(848,633901773896662856316933963878),(851,1769964137351905363),(852,563015380873420860),(853,3187055),(854,140754468831467),(856,3252501),(857,130307430572135),(858,81368759738393),(859,1080995318114664551),(860,563009333559468092),(861,141303418986592),(862,130306423800013),(864,77378373754333815217905815),(866,62129789771821),(868,139103926198368),(869,1148538315932745878),(870,563017031214604365),(871,125908377215072),(873,3252519),(875,9445881521099398430822),(876,1148554807130587296),(878,137454323122278),(879,3219773),(880,3219781),(881,136904500060332),(883,3350845),(884,1286297),(885,9445881521099398168678),(888,1017922378577862758),(889,959352490859167788),(891,3219805),(892,3252549),(893,140202900938962),(894,3763460089245669244944),(896,1153061708379988152),(900,3219821),(905,328801260268757017),(906,65894279507321682803384404),(907,563003284097703961),(908,12886122560),(909,531476438915391558),(913,77380624540873872218169517),(914,140200686084250),(916,140200686084266),(919,71335183677961896250147016),(920,14698397883),(923,1067470223769706644),(926,137454725931218),(927,1157562007659970644),(931,563003286044188752),(938,1053963823135424608),(939,463922444504809545),(940,120411020501088),(942,1153060609606721632),(953,108312969183333),(970,128657491853468),(986,1148555359905636415),(998,68723839320109),(1022,12483231802),(1039,140754468642973),(1043,140204444418241),(1049,140204712665272),(1059,1157562008801550489),(1061,9335119974268373172288),(1065,4612140935321771122748),(1067,631418638861041650076253601876),(1069,864788446912544929),(1107,8449599696438547857609),(1109,535983887169003593),(1110,121504424476732),(1112,68726724984891),(1115,950324398870159430),(1117,17181909224),(1118,999919528229519510),(1119,12349390997),(1122,12349391001),(1123,463918595744276488),(1124,140754200207513),(1125,436884902144081945),(1126,71335257271255916770336908),(1127,4169428079253632917521),(1128,14295531677),(1129,999917878962200774),(1130,7379562389336584855597),(1132,137454121869525),(1133,1121523864859893944),(1134,1139548160517644445),(1135,1745060),(1136,16779067605),(1137,1556633),(1138,15369437357),(1139,1745080),(1144,1153058409979617464),(1145,140204713017537),(1146,9445881522747860492493),(1150,1153058408234655928),(1151,2039956),(1152,16779067541),(1154,12349374617),(1156,17181909208),(1157,1157541660520611924),(1158,9482774955362895003672),(1159,52292351227987830456402068),(1160,117108324352148),(1161,1507352),(1162,14295449750),(1164,68727060914236),(1165,990912329042010260),(1166,1130524467246309524),(1168,1153061709118554305),(1169,56631627382820),(1170,68725651243067),(1175,1153061709319864540),(1176,990909030103941189),(1177,16711852233),(1178,454917444138770437),(1181,106115422945430),(1184,563009333827960900),(1185,1153058409979510985),(1186,140200283406486),(1192,1135009365041324077),(1198,1253524),(1199,40136872591377),(1200,531476438915391510),(1201,61030076817476),(1202,62129655521297),(1204,59380540940324),(1205,120960574849172),(1207,1053968221517553861),(1208,1745089),(1210,1085496718383685828),(1211,2040021),(1213,1139531116543770772),(1214,120960574963908),(1215,8449599696438547857613),(1217,1121528813735911608),(1218,563009333827698724),(1220,4169401049959085973529),(1221,59380406231075),(1222,120957017759884),(1223,4612172462718655627300),(1225,35738289135661),(1226,2150175607069896720337866078683142),(1228,328785314934104084),(1229,14429962393),(1230,454914145604149268),(1231,454911396825079828),(1232,454910296172298260),(1233,508963389520060457),(1235,120960574849181),(1236,486444290798067748),(1237,486445391383535689),(1239,50583374045252),(1240,40134926172185),(1241,508960090381426720),(1245,15369347220),(1246,1581209),(1248,50583374045204),(1251,531485236082286662),(1252,16711663766),(1253,1581220),(1255,1153058407294894229),(1256,118210050629780),(1258,2039961),(1259,120960776315090),(1260,14429659199),(1261,1507485),(1262,10805059644),(1263,17047396501),(1266,4169401049958951755801),(1268,67626139820052),(1270,68726725025851),(1271,563017029805154363),(1273,12818325564),(1275,1745049),(1276,140754603065531),(1278,531478088451285062),(1282,75319298277412),(1283,62129655521353),(1284,531472590490353686),(1285,67626139820100),(1286,563000536661000252),(1287,77380144830936419401334960),(1289,1144053409278304469),(1290,8560284664479895593158),(1291,680108421227929682),(1294,53330676514833),(1297,436899747496984607),(1298,6174711875),(1299,16039944272),(1305,68725987041340),(1306,129205368479917),(1309,1153061707172241598),(1310,1153060609606770845),(1311,121509256011858),(1312,130307900031163),(1313,1148554810352271544),(1315,14429962424),(1316,563017030879158357),(1319,140203706269883),(1322,563000536660934676),(1327,55528357437448),(1328,837755296960454701),(1331,486445391383207977),(1332,869263454807752789),(1333,139103993372892),(1334,303125),(1335,15905726544),(1336,2147688455),(1338,563012082607079492),(1340,1053962173263904832),(1347,531481387657117734),(1348,10201767960),(1349,16779067607),(1350,2039911),(1351,11678310503),(1352,508962289740226605),(1357,2039965),(1359,62129789739081),(1361,53330676531225),(1364,486444291670253609),(1367,9335137999113988702364),(1371,139104127590618),(1372,855705371824824328),(1373,128657693253756),(1374,140200283259030),(1375,15302402220),(1377,62129588445220),(1378,16912654460),(1379,53330676514841),(1380,463918595274473480),(1383,1765463836863447070),(1385,55528088870917),(1387,68726657876013),(1388,14227767320),(1392,53332622319625),(1394,11953940565911115702281),(1395,62129654865929),(1399,1581204),(1400,35738154917935),(1401,35738154639377),(1403,1139548160853123229),(1405,292766965087592473),(1406,68725584339004),(1408,1581213),(1409,16107708528),(1410,47455946793084685954416664),(1411,418878750978547782),(1416,140204713058524),(1417,25390246441303525124259844),(1419,12752044187),(1422,436900847009046560),(1424,382828510462550021),(1427,68726658211900),(1429,83573017853976),(1430,1148550409084141744),(1432,61026049794084),(1433,140203505000658),(1435,1053962173800874068),(1436,1135035763589218428),(1437,454910294360268805),(1438,15369674925),(1440,139650929557548),(1444,16643981336),(1445,11073298440),(1446,15369347229),(1448,140200686059670),(1451,17114341542),(1454,1324114368627286024),(1455,574473094970082798742581878982),(1456,1148555359906676799),(1457,563012082741321764),(1458,1148557009912398008),(1459,139100973129882),(1460,15302041700),(1461,8560226109437932765193),(1463,12349243429),(1464,153),(1466,463926292795432998),(1467,562996687833366573),(1468,436899746289295377),(1469,14899929286),(1470,1153060608667132061),(1471,1153060609606901989),(1473,139653681987788),(1474,40134926188569),(1476,1117021365079736440),(1481,563005485268705340),(1482,14765719765),(1483,1153060609606951147),(1484,8117549279966917795988),(1485,120409275457693),(1487,125908376985757),(1492,8117486221324723634324),(1493,1157561451730042976),(1494,140754468946125),(1495,140204713124045),(1496,563012082606833700),(1497,9298276037813899034733),(1498,25390430926758660729282566),(1500,671105071203450965),(1503,454903697559068697),(1509,9224403481030506987717),(1514,9150670558376892497964),(1515,140200484757661),(1516,1148550412104351937),(1517,1148548761561784510),(1518,563012082002788397),(1522,136904499888276),(1525,14647093138680357363716),(1529,64877494984711),(1530,900805694293991495),(1533,139103926198429),(1536,1765472634030342190),(1537,72846230213461798211363014),(1538,104466155282582),(1539,76473450488741795987030100),(1540,55531578957860),(1541,454911396825112612),(1542,140754200232089),(1545,139104396091610),(1546,1139548159443837101),(1547,1139548158436941981),(1548,508960089911697440),(1549,70729982785781849709060180),(1550,9335106465118758871104),(1551,1139548160047816861),(1552,4353927053985890951215),(1553,139100973129898),(1555,591806674035683027318484590732),(1556,563017030409297997),(1564,463922444504834121),(1569,1139543212782600410),(1571,16107044888),(1573,1253439),(1574,327704),(1576,12396720984770294120464),(1578,563005485335814212),(1579,9298190421031528144920),(1580,139104060407995),(1581,16711843924),(1584,129207985914043),(1588,1139548709266817108),(1589,71637267518373420261245076),(1593,1153060609606951141),(1600,131403183644839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1edc3ef1819 0x60c0d685c1063e 0x904578827904a6 0x91c05c827e800f) (w 0x6b637c81288173 0xdfc276431f855a 0x7cc535832a882f 0x107e28a849e8657)) (q (w 0x1e9a210c9d5037d 0x2eb42b88b83088e 0x19cc0f9863d0c76 0x2002221c89f001e) (w 0x2e0c20c827f0482 0x23742c185710fca 0x19c409081f315ee 0x227c051881f034e))) (q (q (w 0x17c20d3c44310e6 0x7cc6394419895a 0x112421e8b8288f7 0x127e15b823712ea) (w 0x13861c0843d114d 0x120209ac13504bd 0x110406a425f883a 0x37c03540d588a2)) (q (w 0x120c31e406b8c42 0x25c0358b9881bf 0xfac1ea82ce80d7 0x15bc2be8b3689db) (w 0x148623a86508a2b 0x301a0efc1df166d 0x187408545438b02 0x187411d80870106)))) (q (q (q (w 0x15162ab832c8217 0x42e4fc864b0215 0x3563cb80d500d5 0x42c087841d0902) (w 0x43c3928872821f 0x4b409d8058821f 0x16b60358796883b 0x12343cb842500d5)) (q (w 0x202c10787750242 0x11940888113040e 0x120420885ac8b73 0x35408785b90216) (w 0x354135865081ab 0x1e5a06ac8730c3a 0x112085c615028a 0x3fc4054045841a))) (q (q (w 0x3544f687f081ff 0x5160228796821f 0x133a087c10f1016 0x42c59b44818832) (w 0x43c438858d0af2 0x18ec63486408217 0x6ea085c10b021f 0x11407f41bb984e)) (q (w 0x21c406a87f10c16 0xa3a07fc7970216 0x42e130813103ba 0xf02098c9db0f2d) (w 0x99414745ad88ea 0x4b6096813b03ba 0x209dc2530a65 0x9fc08a87970dd2))))) (q (q (q (q (w 0x90c3058631084a 0x316c43787b70fe2 0x277425340d581aa 0x14ce0b484d484cb) (w 0x1e430d8619166d 0x16e627385090c1e 0x263206ac0d51015 0x35222ec31308ba)) (q (w 0x43c43840d5828a 0x35607f854901aa 0x2b1a07fc31308bd 0x35455f410f8482) (w 0x1edc0b08006828b 0x1f540a2880b0ab6 0x1e436886901aa 0x2b9c00682db03dd))) (q (q (w 0x5840c184d30b82 0x27e443941ef8ab6 0x1f542ad85bb0b26 0x1fc4436886901aa) (w 0x9ac2364007800e 0x5b416185048627 0x177612288b08bb7 0x15942f1c2470c69)) (q (w 0x10fc2278b368c1f 0x77e22781de8c43 0x184c59b8b7d0f2d 0x1c43885430c76) (w 0x18f42238796800f 0x21c400386150a87 0x5b42568504800f 0x23e123808e8d13)))) (q (q (q (w 0x1c06a87d50f6e 0x1e43481451016 0x5164058b010f2d 0x16ac2e583290e5d) (w 0x1c25e84bb0b72 0x11cc36b45b989ce 0x14541c486fa8d27 0x21cc00384bd0b72)) (q (w 0xe240f08a8e8713 0x2cb44398261032e 0x290a0f0c873041a 0x77a2dcc51b043a) (w 0x129a0efc43f08ea 0x19442e18605115a 0x4543e6824f0ca6 0x722e1c24704fe))) (q (q (w 0x1f542e1887103be 0x21cc0f0880b01aa 0x7cc31d41df800e 0x1f344ec87748d2b) (w 0x1c23d88710e2e 0x3543ea81e11016 0x1a6423a81de8d33 0x187403241df90e6)) (q (w 0x93c328899b0c0a 0x91c13f81150f9a 0x3543ea88710f6e 0x21bc0f0880b10e6) (w 0x1c23d81df1176 0x11e428a86948d33 0x1a8e00388730d32 0x266c352cac70ee9)))))) (q (q (q (q (q (w 0x145423a80790c96 0x77c439869908f2 0x1a8c4388247000e 0x78440580d50faa) (w 0x139419485ca8c97 0x192c2f586470d47 0x1a6423c8515166e 0x1c0ef83871666)) (q (w 0x17940cd41df90e6 0x21bc145875702da 0x192432386a30a36 0xb1428a869708ca) (w 0x186c59b8463106a 0x1c2f588730c32 0x66e0ef88650712 0x1f54329824f1325))) (q (q (w 0x1fc40f0880b01aa 0xa2e0cd88730c3a 0x287408d825105fd 0x9fc4c9855513fa) (w 0x1d4c410862f0b86 0x181434b880b0faa 0x18740d587f110e2 0xc5c06a861103c2)) (q (w 0x2cdc2318835058a 0x17ac43986190c36 0x77c4328389000e 0x216c000419b8336) (w 0xcbc3db80ab0baa 0x22ec272886f0652 0x2cdc14585a90336 0x186c30c861d0a2a)))) (q (q (q (w 0xe2400380d50bd6 0x2cda0cdc1e110e6 0x11cc3cb800108a2 0x1dd4041812102aa) (w 0x19441f68205041e 0x9fc08a87cd049e 0x66c1c48873151e 0x202c06a87d5048e)) (q (w 0x16a42d087b703c2 0x21bc439819b00f2 0x11ec43841559176 0x18ea0aac00702aa) (w 0xd343f842058336 0x91c31885df0c16 0x1f54212820510e2 0x202c34b887301aa))) (q (q (w 0x20d41c482c503c2 0x5540ef88650a3a 0x49c1f64205800e 0x49e3e6824f0ca2) (w 0x49c43882050039 0x55428e8835058a 0x21cc00380d50faa 0x1a5c43281e11016)) (q (w 0x760cd838903be 0x18bc30583130fe1 0x1f54123854910e6 0x742bd887101aa) (w 0x760f0880b000e 0x122093c217000d 0x49c3ba80291696 0x147c41a87b70a22))))) (q (q (q (q (w 0x12643780071176 0x76436c84950ca5 0x8e2093c2610396 0x93c0bc8c810b66) (w 0x142c29385af0fe2 0xff41fb810f1546 0x17e43cb86e90eea 0x13520aac7d5097a)) (q (w 0x5f42dd81570a92 0x149c2d7816d0b26 0x12f42fc83fd0a16 0x2dec12f80888337) (w 0x2bc0278093070e 0x13e0cd821305da 0x84c09b802f0195 0x83402783f707e6))) (q (q (w 0x3540aa880b0bf2 0x12400e886d000e 0x26f4405402f8f6e 0xfdc044c155009f) (w 0x2241fe40af8bf2 0x35401780af059a 0x12400e80070bf2 0x1dd438b8144805f)) (q (w 0x21cc4f986268093 0x13c06a87d5048e 0x12606a87d50092 0x21c4027c1f316fd) (w 0x2cda024c0070092 0x7cc31e8bad0826 0x1260248007097a 0x2b2044c55f140d)))) (q (q (q (w 0x21cc107809d019a 0x202c1238ac70eea 0x22441a802f1602 0x74436804910e2) (w 0xbe3cb80d50faa 0x37a024c43f0c79 0x96c23640af83e6 0x3543ea83bf0fe2)) (q (w 0x2bc438801d10da 0x2e440540cd805e 0x3543ea8821019a 0x21b401780af10e2) (w 0x4cc02c402f803a 0xbe0178872815f 0x16ec2c984a310e5 0x21b42af83bf0fe2))) (q (q (w 0x33606a87d5003a 0x7401781cf1241 0x1c0f9863b0aea 0x37e43980cd10e2) (w 0x144283892110e5 0x37c14b8109027e 0x28f44de801d005e 0x15d43108bad166e)) (q (w 0x21c40f9863d0c76 0x4fa017c007019a 0xa3c1488075008e 0x7431080d5005e) (w 0x18ec2ba8b37147a 0x26f40f9863d175a 0x83400380cd10e2 0x15d42a18b36805f))))))) (q (q (q (q (q (q (w 0x21c40f98bad0c76 0x2084107877507ae 0x202c43680070faa 0x4c400e80d5005e) (w 0x91c0c38796800f 0x11e2258638805f 0xcb2028c1ed1801 0x16dc0c6407596de)) (q (w 0xb7408181c712c6 0x2dd427989ab12be 0x12bc1528c391412 0x11343d340cd858a) (w 0xea41ef82bc81ab 0x1e1206fc09b13ae 0x4262da81a70dd2 0x284c24283a11375))) (q (q (w 0x4c60f985890c7e 0x26622683e10131 0x4de0f987230c75 0xdc209fc20d0735) (w 0x177c26689350552 0x5160fd898b0c5a 0x123a0aac6790721 0x18fa02fc05f00c2)) (q (w 0x1ec3c640618af6 0xb0c45b82e680f7 0x2561f18094830f 0x66e1ef836b0955) (w 0x129c252836b07f1 0x72e0ed86b6834f 0x73e1e5837f0b59 0x2b3a0efc41108fd)))) (q (q (q (w 0x196c31e41e183da 0x10e0218422840b 0x84e35d841d0529 0x2484329861b08fd) (w 0x44c0ef421784c2 0x62424541138c9a 0x272a0c4c355153e 0x7fa0efc1f309be)) (q (w 0x50e1c884b90286 0x248a0ffc3e50a19 0x2dc401b425f8542 0x1f5405d87e4806f) (w 0x2e5201bc789006e 0xea2145c44b07be 0x11c04d86b309b2 0xa462f8844b0cb6))) (q (q (w 0x13cc27b81c702e9 0xa3e360828e852b 0x63a14bc1f30db9 0xe3a01bc037041a) (w 0x4a20c7c5e518aa 0xaba15ec6070c12 0x12bc2ce42e7835a 0x23d2176c4cd0452)) (q (w 0x46451143138cb6 0xd3628b86548653 0x12a2102c4530409 0x3406341cd839a) (w 0x602006c2ad0022 0x48c1e1400b8016 0xe1e232834c818f 0xf1a1c4c3df09c1))))) (q (q (q (q (w 0xf2c1d2439b8cca 0x147450743a186fe 0x8de1b58389046e 0xcaa1d2c37f07f5) (w 0xeaa195c45912f6 0x25ba1d2c3a9074a 0x28c1958ba901ba 0x7cc22c8a6b183e)) (q (w 0x2be09580ae8657 0x7b21e1c4e700f1 0x166c0c6873308d2 0x6c54384f3038e) (w 0x5843d743c7895e 0xf5e257829909a2 0x133426881a304fd 0x72461043e3895e))) (q (q (w 0xe4c1bc83708393 0x59c0e4827886f3 0x48c08d85f30036 0x1e1c04f87b687db) (w 0x27e3e287b90eca 0xf5c1f1868b07d9 0x13340b2815d0346 0x12bc2f9801b09a2)) (q (w 0x574153839e87af 0x71c028855312d2 0xb1427989fd16ea 0x12bc1eb82990546) (w 0x14407b85f31522 0xf5c15182991522 0xb1427981c713fa 0xe7e2f98b75095e)))) (q (q (q (w 0x91c1ec815f00a1 0x57e0cf84c50aca 0xb5c247810504f5 0xf8e2f9811b052a) (w 0x1a61ab8ae100d1 0x11c40b3805f0246 0x6c368872107c6 0xa64345405f8be6)) (q (w 0x57402f83e38036 0xf5c1cf82a712d2 0x1442a985f3095e 0x2a441eb82990546) (w 0x46c091816680bf 0x123c16b82948247 0x11c40344105820a 0x48c13e810502ce))) (q (q (w 0x6841f186d10e42 0x6c2a9896902ba 0x17cc02f82a7095e 0xa8c02883d7073e) (w 0x14654883d70532 0xd5c02fc401091d 0x1cd42cd406996f2 0x17a40a78a868343)) (q (w 0x123c202840305ae 0x12bc2348105091a 0x684369818d0be6 0x1a418284af0036) (w 0xf5c548827d0be6 0x1a4090809e80d3 0x57c1cf82a500a2 0x2a441eb82990546)))))) (q (q (q (q (q (w 0x123c08d818c80a3 0x13c401382db078e 0x58407b817d14be 0x17cc00d8a9100a2) (w 0xf5c1518299095e 0x102c202848a804f 0x1a60a7817480a3 0x41620484030915)) (q (w 0x122c08d834b0a5d 0x7b430384390922 0x1a9a028c6f700a2 0x13d403485e9020a) (w 0xb5c02882d914be 0xa8c1cf802709e6 0x6c1eb8299054a 0xdf2034c5f3095e))) (q (q (w 0x17c2484105820a 0x17a40a7868a80bf 0x14403486d5020a 0xa8c15282990036) (w 0xb5c27a839f054e 0xf5c257802709e6 0x5740ba40518be6 0x1594123898500d3)) (q (w 0x154c0348968820b 0x41421c871f057e 0x1b44091849100be 0xb5c16c8a5f00a2) (w 0x6c01384f309ea 0xa9414c84af0be6 0x1f32013c3d70546 0x17cc01384af0392)))) (q (q (q (w 0x72413e8121013e 0xa941cf8027095e 0x5f2028c5f307ae 0x9c028816102e6) (w 0x1dd41e58776804f 0x17e1e588d280a3 0xf3a034c3e10c01 0xf640a2409f82a2)) (q (w 0x197c4a14105885e 0x53e17685ba828b 0x30a0afc1e5006d 0x4445a840c3896a) (w 0x2cec0c783928223 0x7cc3504175854a 0x234c17284a0831f 0x112c1d184750cb6))) (q (q (w 0x18e03380628343 0x1e52033c55f0b75 0x14d20f2cb3908a6 0xdb20f2c1e5089e) (w 0x7b633d89090932 0x7b214ac21b11cd 0x86c14a89db08c2 0x1734089875c83db)) (q (w 0x2192089c657053e 0x1dea14ac777001e 0x14cc01b42a3801e 0xb5e2248314854f) (w 0xb661708ae505b9 0x271a16dc4550819 0x4417342dd8be6 0x283452a86070646))))) (q (q (q (q (w 0xb9657e86310c6a 0x30e27c80c309e5 0x2382173c40105e9 0x2ec3c24305897a) (w 0x21c48743238ec6 0x48a1abc2250a8e 0x5c40b989350d16 0x2fec2bc8357095e)) (q (w 0x840ab877b02fa 0xdc0fe89bb0eca 0x1db412182410f06 0x87c3b187850e86) (w 0x9f408a83230eea 0xd5e3b1809704f2 0x2c4432c8b9717f5 0xaa45058c2886fb))) (q (q (w 0x1d8c0128784873f 0xf1e1ab83a38ed2 0x1d8a1ebc6110f05 0xd5a1f1c0370762) (w 0x82c1e98769049e 0x1dac059818b157a 0x1e142fa877716ae 0x62c3bb43578be6)) (q (w 0x2a2a0c5c5f30bea 0x51c3c143ed8c22 0x1dd43c285d707da 0x1ddc0c583d3079a) (w 0x15341f143f38bea 0x5b436581470f06 0x17ac26083570166 0x1d9416685d707e6)))) (q (q (q (w 0xf343ba85f30f0a 0x17d43bb818b07a6 0x2dec3238a8a828f 0x1dec25e850b0b5e) (w 0x1ddc1668785028e 0x31620a3c5f30bea 0x25141068685073a 0x244439b80e513f2)) (q (w 0xf141fe80bb0136 0x17e426e84c70166 0x11d42f781470b6a 0x1ddc23c831508fa) (w 0x17cc26087850bea 0x82c12783c681cb 0x1dac2fa87770166 0x3940c5c78516ae))) (q (q (w 0x17d43bb878508ea 0x1374263820281cb 0x2caa101c5ef0bd6 0x90c48643578bea) (w 0xf2427e82790c9a 0x93c135876906ae 0x1dac0c585ef0bd6 0x1ddc072820316ae)) (q (w 0xd5e3c285f30bea 0x1e0c02882a514e9 0x148427e865b0782 0x80c0c583570caa) (w 0x17bc25e877b01ca 0x1e142f985d90bd6 0x51c3b785f50eee 0x16ec582876281cb)))))))) (q (q (q (q (q (q (q (w 0x62e32d878300ce 0x80e12188ad04c9 0x80c3b5820d0e01 0x1e0c18a80b506ce) (w 0x184430d83c90ed2 0x62c32885ed0c3a 0x164c2fa87770bae 0x1e142f985170a32)) (q (w 0x10944f787688317 0xf5c32885fd0c3a 0x2d41dd86030ca2 0x2d5c105876b077a) (w 0x1ddc2eb818b0a06 0x17cc28c80e50bea 0x1dbc2c98a9f0f0a 0xe54342418b828e))) (q (q (w 0x16d42fa87770bf2 0x9fc21284928407 0xd5e1c582658c62 0xd5c3ba805107cd) (w 0x80c334876b0486 0x184430c83150f06 0x194c5ed87690bda 0x1d940c58a4f0caa)) (q (w 0x17d43bb87850bae 0x1dac12189f280a3 0x144135876904c2 0xfb43c140518f0a) (w 0x17d43bb878500a2 0x3941f6405181ca 0x3963c285f50eee 0x13ac0b4c169006d)))) (q (q (q (w 0x1d1a0c5c5490abe 0x2ec3b1420386aa 0x3943c182030eea 0x1dbc028846508ea) (w 0x17d43bb8785028e 0x39628485ae80a3 0x51e33284750dad 0x90c48981b10ed1)) (q (w 0x1dd421785ef0c62 0x175c1918763012e 0x17ac0a385c90ed6 0x17d43bb80510efe) (w 0x194a0a3c5f30f0a 0x1dea0d8c66508ea 0x10bc35488ab18ae 0xd8401b42038c46))) (q (q (w 0xcf43b483151326 0x6c44fc83d1049e 0x1dbc101839b0cca 0x1e14273814701ca) (w 0x17d43bb80510efe 0x51e19187750be6 0x199c0d8c28f040d 0x1dac130820d032e)) (q (w 0x1e14028877f028e 0x63c455877a828f 0x17cc29f838b05aa 0x63e3c286110cb2) (w 0x14242d38c430785 0x139c32c83d10c22 0xc542c082da8407 0x63c3ba837f044a))))) (q (q (q (q (w 0x19641e882030ede 0x1dfc27381470f06 0x17d43c2877700a2 0x15f435140518be6) (w 0x14841e981cc828f 0x214599418f88ea 0x1e141028762839b 0x18441be420383e6)) (q (w 0x1b12102c7850ec6 0x1dea103c9a30b3a 0x5b41058207039a 0x2fec0c485290016) (w 0x1a74010873b084a 0x28741a181150696 0x188c3a1824104fe 0x1d94102877f0c22))) (q (q (w 0x944129821f049e 0x1d8c3c280bb078e 0x1094063400b8406 0x302c2a489950c7e) (w 0x2143bb848112c2 0x5b410580a50166 0x1dec0ab817d1586 0xdc04b89bb03fa)) (q (w 0x1d0c3b682510016 0x1d94102877f0c22 0x2ec3ba83c7049e 0x80c3b180510f0a) (w 0x2c5eb87688017 0x80c3b183c7049e 0x20cc3c2400b8f0a 0x2e005876b041a)))) (q (q (q (w 0x5344fc81d9151d 0x21651385cc80a3 0x103a059c17b17c9 0x13ec20d400b8016) (w 0x1bc20a6c61104c2 0x2eb422f418982da 0xc9417f41cd8c7a 0x18bc5198631143a)) (q (w 0x8162a485ba83b3 0x81e1b5851d0ba9 0xda01ec2190079 0x98c0e64195832a) (w 0x20520e6c65d0c7a 0x866436800f1606 0x311a112c1790839 0x26ec01b42198432))) (q (q (w 0x1a74015818284c7 0x287401884cb0556 0xe7c4298635141a 0x1d2015c42f03f6) (w 0x162401b40319772 0xa3e2c1803680eb 0xda155c585006d 0x163401b42db8ae6)) (q (w 0xcf62c580368647 0xda01cc039006d 0x67c0f54343919a 0x5ae0cf816a83d7) (w 0xda1a5c19f0b1d 0x15e401b41b38366 0x6de0db803686af 0xda1b0c19f0b21)))))) (q (q (q (q (q (w 0xd401b41998332 0xd9e51a8036806b 0xda188c311006d 0x77401b4337866e) (w 0xdf638a803683bb 0xda1cac8e5006d 0xdb401b424d849a 0xe6e0cf84c886db)) (q (w 0xda002c005006d 0x2e7c01b439d982e 0xec61d880368777 0x6aa1decb3d006d) (w 0x67c00b41ab833e 0xf060cf846c802f 0xda1e1c68f006d 0x95401b40cf819e))) (q (q (w 0xf160cf86e284ab 0xda1e3c5a3006d 0x2e6401b41318262 0x4de09b80368793) (w 0xda022c045006d 0x305401b41bb8376 0xf4e24b803687a3 0xda085c10b006d)) (q (w 0x2d3401b406b80d6 0x4b6096803687af 0x3aa195c19f0655 0x7b401b40eb833e) (w 0x2ce0cf80b283db 0x193201bc03d006d 0x104451d84b70396 0x2ebc31d845f01d6)))) (q (q (q (w 0x5ac482403d853e 0x67e121878c81d7 0x1e9a0e5c38b0841 0x2660e588730132) (w 0x19ec04c871903f1 0xfbc0df40998422 0x22fa0e5c0690c02 0x2641b6817b044a)) (q (w 0x5ee10881f90422 0x26410881cb0441 0x4b4126409982f6 0x5ee04c86610436) (w 0x1dba112c2a31021 0x88214fc777133e 0x22c14f42a3801e 0x5a411282a303f2))) (q (q (w 0xf541f583ef03ee 0x19840348601000e 0x266108817b0132 0x5ee2fd864309dd) (w 0x156403784b306f1 0x2b0c26989a109a2 0x7de112886880df 0x244c4bb800f18b5)) (q (w 0x29220fcc6630442 0x2da42ab842f13d2 0x8f401042258116 0xe54112807d1276) (w 0x7b44ea88ff0132 0x19bc4bb86790432 0x6fc110897718b6 0x8444bb89d503f2))))) (q (q (q (q (w 0x23fc04987628043 0x25dc0108007001e 0x1f611088ff012e 0x25dc010899d000d) (w 0x20fa0dfc8ff0116 0x841db81bf002a 0x273a00ac07d0436 0x7cc0e641bf8436)) (q (w 0x2640df83f4839b 0x180405b897711fe 0x6fe010807d0436 0x109421781931589) (w 0x1c03e8275002a 0x26447f89770042 0x42c1264015837e 0x86010807d0436))) (q (q (w 0x5401083951125 0x23fc544807d0436 0x13aa00ac8ff0126 0xe3a010c16900ea) (w 0xc3422e4075854a 0x18b401a85490686 0x21cc213842f048a 0x96440087a70afe)) (q (w 0x2294146825d0692 0x85c088865280fb 0x8540a9409384c2 0xb2c2d4835c8133) (w 0x98410a82cf0126 0xee430040938132 0x2a3a04cc21517b2 0x55432f80990b52)))) (q (q (q (w 0x84a04ccb570436 0x2d5c04c8093024e 0x197c10d88271392 0x86c521838d04c2) (w 0x2661f581448127 0x42e007866d000d 0xf6c04982210ede 0x1d6460941118cbe)) (q (w 0x3c00383e1008e 0x24c11086110406 0x1e0a093c65f07b6 0xf6c04982210216) (w 0x26aa085c1270cbe 0x1a40fb801d0aca 0x42c10888f10722 0x197c00a83db0222))) (q (q (w 0x3c41a401d8126 0x26400e410b8ede 0x1e0c2138774803b 0x1e0c00788708133) (w 0x50c05980148223 0x3c003865f022e 0x24c110865f0016 0x14610880508167)) (q (w 0x45e32f8a8d0285 0x45c08886b90039 0x152404982210166 0x50e1238014824f) (w 0x1d8c03c85a1002d 0x18142b281f70a36 0x26431886350462 0x10bc0078015024e))))))) (q (q (q (q (q (q (w 0x2cc08b81110286 0x197c0498221003a 0x5e32f8117000e 0x8742dc80eb0029) (w 0x4243d34017802e 0x5c03cc8a5003b 0x5c33b81ca8127 0x24c38b80148133)) (q (w 0x5c4ea87850132 0xd045c982bc802f 0x2661e280148127 0x2ce00b89830441) (w 0x2cc00b80990441 0x15f42b440178422 0x127c4ba8b8305a6 0x147415b8c030712))) (q (q (w 0x1e9a04cc3df06d6 0x2ce40d86bb026a 0x45e43980eb801e 0x1412093c24704fd) (w 0x12b41e4819d0376 0xcc401c8005059e 0x248c268830b061a 0xa8406f83df0622)) (q (w 0x25ac0ab89d70162 0xeec46883831126 0xe842bf881b024e 0x113408480a3114a) (w 0x1e9a002c7a7022e 0x49c058c81b1602 0x20fa084c01d114a 0xdfc4cc8397079a)))) (q (q (q (w 0x1e9c4e88800822f 0x22c577881b0486 0x291a08bc7c7022e 0x834022807d050a) (w 0x3c40d87a702be 0x119c440811710e6 0x18242148a33091a 0x424002801d114a)) (q (w 0x31400f8090808b 0x4a435887c70182 0x3014400407d905e 0x2b1c5518243049e) (w 0x25c440d40c18f4e 0x1e403e80a50182 0x1f6002804510e6 0x27a060c1090779))) (q (q (w 0x27e217817502b6 0x18d4316860b0491 0x12441b8809f05fa 0x110c59088a5085e) (w 0x744373807d001e 0x1f1c4178761008a 0x1162da80050212 0x229421781fb1681)) (q (w 0x42400784431036 0x25aa03ec5b5000a 0x7ec150842513be 0x30444985510452) (w 0x18fa04fc07d10e6 0x14a41478a1303e6 0x45c04f88a4822f 0x1f6084807d10e6))))) (q (q (q (q (w 0x21cc06089411125 0xc6431685e10726 0x142188491063a 0x237a002c07d008a) (w 0x1403c404582ae 0x3c06a8872800b 0x1f635d813480f3 0x206a04fc0790165)) (q (w 0x5b40c0407d80fa 0xb1425d84bd09fe 0x26441f83a11102 0xa8416f80a30586) (w 0xa44d38099107e 0x20fc04f87a70f8e 0x26607588730132 0x3d41c1803901bd))) (q (q (w 0x21cc3d380a3011e 0x224c08a800f00f2 0x229404c87c700fa 0x763d38005003a) (w 0x1400e81210161 0x7660e878c800b 0x1bf201cc28f0d29 0x265438d83b30152)) (q (w 0x1f61238bdc80f3 0x2663c38bbf0029 0x14343cb810507d5 0x1d1404c879103fe) (w 0x1e842af82110f1e 0x2663c38015002e 0x26404fcb710ec5 0x543c3816116c6)))) (q (q (q (w 0x1f204cc0170f42 0x1e343cb807d885e 0x5c3d08663108e 0x1e9c04c879d002a) (w 0x198c38b878c8153 0x5405487630f4e 0x2a433087a68153 0x1441df82308153)) (q (w 0x5400b87a10f4e 0x13b433f40518152 0x5c33083eb07c2 0x1e842af86b88153) (w 0x91c2bb80a9002e 0x12dc3d386630f1a 0x84404c879d00a2 0x5ec2f840a9802a))) (q (q (w 0x2a43cb838311b6 0x14442bb84b70f4e 0x2643ce8051097a 0x195c3d340518422) (w 0xd2a04cc0510f4a 0x23cc5d781130a2e 0xb4118810f0f1a 0x23243b187a703e6)) (q (w 0x1443d28017002a 0x26447e8069096e 0x5343c6402d8422 0x17fc3d38763001e) (w 0xb43cb80510f4a 0xf6a054c2110132 0x5c00a80a9007a 0x7cc3d382110132)))))) (q (q (q (q (q (w 0xb602887a5005a 0x141c18b80ff0c71 0x76c46780c30d6e 0x214232864d0b26) (w 0x1e642e28bf51872 0x1d14007876307ba 0x1e1c01680990f1e 0x1443d282110c22)) (q (w 0x5c3d0835505aa 0x7343c6403d8716 0xb41c5803d010b 0xf600b80510f4a) (w 0x1d8c3cc8029118d 0xf43cb83e911fa 0xb404c85f906aa 0x183400b87a10f0e))) (q (q (w 0xf602887a50422 0x1d8c3cb800f0109 0xf43c883f107ca 0x844306802d002e) (w 0x1e3201ec0510f4a 0x144c3b1800f03be 0x1a41f583ef0f2e 0x5c5b2860d007a)) (q (w 0x26402887a50422 0x742016c7a7005a 0x78201ec2490dce 0x2ac3b140518206) (w 0x12e025878d001e 0x1e9a034c3590f15 0x83c065408586b2 0x2a62338b1c8133)))) (q (q (q (w 0x2aba059c00f013d 0x2c4431d8bad0822 0x10b2060c6590dae 0x30e1c5845f0822) (w 0x30c21f861f03c9 0x2eb4025865d0c46 0x30e308865d0c7a 0x12f40f9890115dd)) (q (w 0x1e3406187a68197 0x185c06040b38166 0x3c04287628183 0xb9421781e0810b) (w 0x1e641bb85f5075e 0x2bf43c7879101ca 0xb43d180b30f4a 0x30e02587a709ce))) (q (q (w 0x30c16a899b059d 0x3ec3d3856d0586 0x1f340938b77049e 0x12f4067824715ae) (w 0x2cc3d2804b098a 0xaa061c00f0ec6 0xd941e9402b801e 0x186c3ca84770556)) (q (w 0x139c37586270ca6 0xac4f980d58cca 0x23c02587a70f1e 0x1e943d080c30f3a) (w 0x21405e402b8166 0x1e3405987a50056 0x5842b289a88057 0x4fc13087a6810b))))) (q (q (q (q (w 0xae3c3802b0187 0x2ec206fc47703b9 0x26f43c640eb82ae 0x1042ce85bc81ff) (w 0x3ec3638739024a 0x9fc35c82bf05d6 0x2bf401d89190f9a 0x1d8c07f855f048e)) (q (w 0x2cc3d2804b0f1e 0x10bc534403b8056 0xec007878d0abe 0x3fe05987a50056) (w 0x1e9c12d86690781 0xec007878d01fe 0x1e9401583bf0f16 0x37c149403b8166))) (q (q (w 0x1874334841d0ca2 0x155c01840df84b6 0x10bc10683950f3a 0xac394819501be) (w 0xc601d80b30f4a 0x292406fc55703e9 0x1e94015860b0076 0xec06f40ff8166)) (q (w 0x37e05987a50056 0xde3348139006d 0x1e1c000820d0259 0x3fc01b86690716) (w 0x37c31684250076 0x1e8c018878b0c16 0xc605987a5005a 0x9e457882530381)))) (q (q (q (w 0x74410780ad00b6 0x90c3668afd1232 0x12c3c787450c16 0x1d8c05987a50056) (w 0x1a4018878d001e 0xc43c6800f0ec6 0x239c3cb402b8f4e 0x287417f40318056)) (q (w 0x94c06a80379466 0xc945788745049e 0x1e9c305863113da 0x1e7459382790f1e) (w 0xab4176403b819e 0x16743ce82fb0a56 0x7c3c88c510d9e 0x1ce43868b5d0052))) (q (q (w 0x13409e86e10da6 0x2b1c5798363044e 0x2bc4129820f0ec6 0x1e5c3a2827f04f2) (w 0xe1c246401f8056 0x152431f842500ae 0x1ce437082ad029e 0xd441ad804d02ce)) (q (w 0x1d8c569822306aa 0x1e9c37989f70c22 0x1d14128825304ee 0x12e3d2802b0f2e) (w 0x1e5c3798aa3013d 0x1e2c00f819f0056 0x12c02dc78d0062 0x1e34018801f033e))))))))) (q (q (q (q (q (q (q (q (w 0xef43cb404b8f16 0x93c02d40698056 0x12e034879d0096 0x48c1b180950ec5) (w 0x16e01587970e8a 0x165c17583510de5 0x1a601587970f1e 0x9f412780e316cd)) (q (w 0x16ec1ff806900b6 0x15241ab87950b82 0x1e9430b8c5907a2 0xf1c341849a80b7) (w 0x16c241805706ae 0x1e9412586e50dbe 0x87c3c6802d0056 0x2ed202bc7a10096))) (q (q (w 0x262c5d885451812 0x316202dc5570b82 0x93c61182810366 0x7f43d2805704f2) (w 0x1e84025878d0136 0x1e72025c02b0f2e 0x60c025826300b6 0x1d1404d81fd02ae)) (q (w 0x1e1c3d0802b0f2e 0x90400f87868097 0xac3c780b8803f 0x1e5c182816a80af) (w 0x185c04d81fd0056 0x7c3c580570f4a 0x1e5c3c687a10096 0x1e9a00fc0310056)))) (q (q (q (w 0x298413c824f0b3e 0x12c06087a68097 0x1b3c074879c8097 0x55c4d881210f22) (w 0x49c10781fd0ec6 0x1e1c02587a5048e 0x1e3404d801f0062 0x1e52025c02b0f2e)) (q (w 0x245411980e3066e 0xe0c13482010622 0x173a034c02b0f2e 0x1e442f88509098e) (w 0xcdc0bf8369046a 0x99c188816d00b2 0x55c04180e10416 0x1e5c1c1873703fa))) (q (q (w 0x18743d340958056 0x1e5204ac0950476 0x95403480950e62 0x1d8c01587970136) (w 0x2f401d4069841e 0xc43c680690f16 0x1e1c3d2804b003e 0xe432c87a68063)) (q (w 0x7e00f80310096 0xa42018c65b008d 0x15d43ca838103e6 0xac3cb80310626) (w 0xc63d3801f03e6 0x1e6436782e90f21 0x1e8c2f9802b0f2e 0x10944be403b805a))))) (q (q (q (q (w 0x186c30c863112de 0xac3cb85ed0c0a 0xbd418d8b06808f 0x1441da404b86f6) (w 0x178430485670076 0x2fd402586310c6a 0x1e3c3cc86cf0f22 0x2b5c2f9802b0f2e)) (q (w 0x8da01dc02d0f46 0x73c168836b031e 0x1e9c02386650076 0x2e43d0802b0f2e) (w 0x91c00f802b0f1e 0xc63c680310f4a 0x41c35780910295 0x2a8c2a7868d0d0e))) (q (q (w 0x5c4055876302a2 0x1d140ab817d02e6 0x7c018802b0f1e 0x26c0fe878d0f0e) (w 0xc6131802b0f2e 0xee015809b0f2d 0xe0c26140318062 0x1e9c305878b008f)) (q (w 0x1e5c018801f0c62 0x1144b440518056 0x1e5c00f80310f3a 0x4040ec40698056) (w 0x48446580090392 0x7c25785f30e8a 0x189404986b10056 0xb43d18b2700d2)))) (q (q (q (w 0x144018879d0f1a 0xc9c3cb40098f1e 0x24c449140918056 0x28404881570706) (w 0x14421280090ec6 0x1e5c018879d003e 0x27dc3cb40098056 0x130c3d340518056)) (q (w 0x1e5c018801f0706 0x1e3400480bd0056 0x15045b0827c8013 0x184c23287a70be2) (w 0xea42128abb091a 0x7f40ab89230542 0x1e5c00f80310f3a 0x1d8c09087a50056))) (q (q (w 0xe0c3c6800912ba 0x1e5c04d802b0f2e 0x188c37940098056 0x246004802b0f2e) (w 0x93c3cc8a170415 0xb0c0b6822d039e 0xb7427a803f0322 0x100420184070db6)) (q (w 0x2bc417a804d031a 0x182c579863115f6 0x1d14023878b017a 0x7c25785f30f1e) (w 0x1e34004802b0f2e 0x15442ab802d0f46 0xc43ce80690ac6 0x1d8c3d380910f4a)))))) (q (q (q (q (q (w 0x15c402e400980a2 0x6f43c3403f925e 0x1e74332803f0f4a 0x11e004801f0062) (w 0x10ec38e8beb0999 0x156c4b480b902ca 0xac3c780470f42 0x1e7400f84af0f1a)) (q (w 0xffc21280090062 0x574589404785f2 0x13626784cd02ca 0x15242ad840d0f41) (w 0x11c21487a5009a 0xac3a2879905d2 0x100417c84250012 0x12bc01687a30be6))) (q (q (w 0x100c00f80310f3a 0x159420687a4808f 0x24018879d0a92 0xfe32c803e809b) (w 0xfc3d282470c5d 0x1094004878d009a 0x2201fc40507fe 0xb42028c78d00ae)) (q (w 0x15e0e783cb0342 0x9c3c883cd13ad 0x1094023837f00ae 0x7c01687a30012) (w 0x1e5c018879d0f1a 0x1e8402887a50056 0x1343d0403f807e 0x24018879d0ab6)))) (q (q (q (w 0x10e41238ad6808f 0xab418f86f90e3a 0x133c26681650642 0x1e34015878f004e) (w 0xc43ce801f095e 0x9e004802d0f46 0xc8421a868d0e39 0x133c266801302ba)) (q (w 0x12bc015878f0e8a 0x24018879d003e 0x109401f8047004e 0x1e8432c863a8027) (w 0x184403485490ab6 0x24009860f0f4a 0x1e9c3c680310f3a 0x56c1b840098186))) (q (q (w 0x262c23781768027 0x5842a68b3101ee 0x25a42dd801f8ab6 0xea013c55b02c2) (w 0xae1068aef13b6 0x1e12016ca9b0011 0x1a0c145403196e2 0x1413a85f9026e)) (q (w 0xce0198b710f0a 0x23440ab805b0305 0x1d8401988a50012 0x1444f87c70716) (w 0x227c0138b710f0a 0x1f1c5b88785000a 0x21cc00780308067 0xce05888930066))))) (q (q (q (q (w 0x3c43980451361 0x206c3e38033107e 0x22018c0310056 0xcac00440338146) (w 0x206c00788730262 0x2458087850062 0x2e41dd403b96e2 0x2c0440d800f10e6)) (q (w 0x20bc3c28005113e 0x2401d88a50062 0xb14025400596e2 0xee22680088063) (w 0x2201fc6930009 0x1eb2022c7b70176 0x3c0224047841a 0x22022c0470eca))) (q (q (w 0x11400240478386 0x7f415080ea808b 0x1ec3d6404d92d6 0x15e085880480a3) (w 0x281202dc1410f59 0x19c4356405d82da 0x246229800880d3 0x1a436486710c81)) (q (w 0x19c402440699826 0x148a024c0690c2a 0x5c2ea85d10a1e 0x5c2da8baa80d3) (w 0x25608888188127 0x2204fc44912fd 0x5ac0fe40a1888a 0x2b622380088147)))) (q (q (q (w 0x18a2058c56f0629 0x22059c20d0d76 0x11d400240bb81ea 0x3141a782f2817b) (w 0x149423280a5091e 0xdfc2848417059a 0x17bc04f40a5879a 0x14744ba8315023a)) (q (w 0x27e1c483df056e 0x134a060c6650009 0x22061c319063a 0x55c0234097812e) (w 0x35624382e6818b 0x28cc5c98af305fd 0x1d4c1298251164e 0x1c00286651042))) (q (q (w 0x90c13d824310d2 0x1c00286650242 0x37c01287f081bf 0x1206fc0050012) (w 0x114403540e184d6 0x8e40048b9b06fa 0x1a14002861d01c2 0x17e4311800704ea)) (q (w 0x1ac0f187f080d7 0x1ae43480df0432 0x1bd439d800d05d9 0x9441a8813d0382) (w 0x17042dd8a0704a6 0x1d4c4b281211546 0x14003865b0fe2 0xb1c16e834c81bf))))))) (q (q (q (q (q (q (w 0x265422386ff0762 0x94c12880090382 0x11942db827d049e 0x26cc063848d0922) (w 0x20843a9863f084a 0x196c09087f10c22 0x15642a48005000e 0x31e43880df0a96)) (q (w 0x664004839d1835 0x1844551824f1846 0x21c410c80c7000a 0x37e32d8006818f) (w 0x31e4388005018e 0x31c071c659000d 0x21a4002806b10e2 0x1ac00a886e80d7))) (q (q (w 0x2bc409d803680d7 0x27b412185630aa2 0x1ae0358ad8806f 0x21a200fc969003d) (w 0x31e3db806b004e 0x21c2071c0e30009 0x8643db80e3011e 0x1ae0358869018e)) (q (w 0x91c03581d50d49 0x31c0448834818f 0x1a063c01710da 0x31e00a80c70e7e) (w 0x17e4063890b000d 0x1edc4718264818f 0x7cc438802f0c0a 0x1874003864500d6)))) (q (q (q (w 0x38e063886f000a 0x18fa075c57d0b49 0x1a142c384eb065e 0x9d40be815701d6) (w 0x38c03584bd018e 0x1bd4355859c81d7 0x281c16c81c70a56 0x8641618355153e)) (q (w 0x13140b686810a0a 0x3d603584bd000a 0xc5c07a80eb000d 0x139c54f821881d7) (w 0x8207bc0050b26 0x3ac03584bd0576 0x20d407b80070d0a 0x122a010c0c704ea))) (q (q (w 0x68c21282790f6a 0x158407a817d01b2 0x152400386850042 0x9d410c8355140e) (w 0x3dc06380e3000a 0x7c40044021906a 0x18d459b87f1084a 0x15242b7802f13da)) (q (w 0x19f4167872f10e2 0x3ac010856d0976 0x1ac25e800501ee 0x9e2010c7b7106a) (w 0x366035802f1896 0x1dd206ac0d50765 0x7141a340d981b2 0xa457981810412))))) (q (q (q (q (w 0xbc13f827901f6 0x20d43db80d900d6 0x36406f887081b3 0xeba010c0050042) (w 0x18c42f8837503ce 0x254443885f50c16 0x179c33288570586 0x15b427380e5019e)) (q (w 0x31c43780050b6a 0x84071806b097a 0xa9a063c7f1000e 0x182c31783bf0a92) (w 0x1fc40358021005e 0x2b62017c0c70432 0x14003865b158e 0xbc43883c30482))) (q (q (w 0x86010806b0fe2 0x9ac017c0870475 0x12f400280210be2 0xf5a010c0e300d6) (w 0x1ac10c88210172 0x199432d88710012 0x22043c005000e 0x1412087f1004a)) (q (w 0x2b1c0558774804b 0x860108087004a 0x8403583d70011 0x96186811c8043) (w 0x1ae10681b1032d 0xf42043c65b0009 0x5c3bf40ab88aa 0x11cc00240c78f02)))) (q (q (q (w 0x2be0578008819f 0x16ec1aa855f1079 0x8440540d98b7e 0x38e00b8bd481bf) (w 0xe7a072c4bb083d 0x5c0d340eb8866 0x3362fb80cc81eb 0xde200dc01b060d)) (q (w 0x2fcc02940f7944a 0x3fe30e800480a7 0x12080c6190009 0x196400241038c36) (w 0x41e2738004820b 0x12084c5a10009 0x98400241138b52 0x47623c8004822f))) (q (q (w 0x12091c2730009 0x9bc002412984e2 0x4c61368004825b 0x1209ac6610009) (w 0x11dc00241378cd2 0x4ee32980048273 0x1209ec64f0009 0x36c00440058c9a)) (q (w 0x37606e800881b7 0x2206bc0d70011 0x115c004413f88b6 0x27604e80088283) (w 0x220a1c4590011 0x39c004412f825e 0xd601a800881cf 0x220a2c4410011)))))) (q (q (q (q (q (w 0x4cc004414b88a2 0x4ae09580088267 0x22077c0ef0011 0x3c400440f381e6) (w 0x26076800881e3 0x129a076c2db07a5 0x29e20a6c133028a 0x30e4406414f8296)) (q (w 0x8ea0a9c465017a 0xbc2f8415581c2 0x57e070813c805f 0x2ea0b2c43d1235) (w 0x2a2a0b5c097006a 0x2b409f8a790982 0x7cc40681778c7e 0xb440b85f30bea))) (q (q (w 0x5ee0f98176805b 0x5bc05f80a906e1 0x270403c817d0306 0xaa40bd880d06ee) (w 0x18fc212815100de 0xb459d880303e6 0xb63a6823f1586 0xc52037c03501e1)) (q (w 0x238203cc1030202 0x12078c53b0a7a 0xfc18a416f8182 0x18ca0bdc0c100f2) (w 0x51418a418d8c16 0x1d520c7c539066a 0xcd418a4191866a 0x3c607881908327)))) (q (q (q (w 0x5ba0c8ca671121 0x65e20a8411031e 0x1524212818d0ff9 0x38c0598817048e) (w 0x12400b88a1032e 0x2e2429e853902be 0xcd400b8093032e 0x38e05e8004802f)) (q (w 0x21c202fc0bd00bd 0x2f641e88910372 0x152421281a5000d 0x6341528006831b) (w 0x12003c0f10182 0x1e40c783150822 0x3420c6c0c1066a 0x1afc31980fd048a))) (q (q (w 0xdc434886090732 0x5740b784650766 0x20dc1bb874f103a 0xaa400880c101c6) (w 0x263c05988d481a3 0x27042a480bd01a2 0x17d42128835135e 0x1e40c780e3106e)) (q (w 0x14a400b80070182 0x3c419a818d05b6 0x2cc40840078092 0xc5412782db0f9a) (w 0x30419a803f027a 0x30e4232816e802f 0x3040718877002e 0x1242128549017a))))) (q (q (q (q (w 0x1e407888691072 0x1e0c78335000e 0x1c2b781970629 0x10540024007866a) (w 0xcd405840178822 0x2c6094813c807f 0x1f1205ec5e30321 0x2cc14380bd0bc6)) (q (w 0x1c2a484250a12 0x64c16d8049007e 0x1f142f187ac8167 0x2f62a484250092) (w 0x109431a815f0355 0x14f402480c10a92 0xb6c024869f05b6 0x34629d850102da))) (q (q (w 0x152421285e3050d 0x152405e80d10322 0x4ea05ec2db0092 0x7a418483490272) (w 0x64c05985d3017a 0xfc003836b0182 0x5e0c780c1002e 0x2d7a010c00f0041)) (q (w 0x36c077403f942a 0x2f619980ba8167 0xf34052825f074d 0x1344296856a814b) (w 0x1a6a068c00d09a6 0xf7c077c0330076 0xa455c817e81e3 0x4f60ca823881fb)))) (q (q (q (w 0x57627780e3059d 0x8ea002c1070009 0x41401c40d781ae 0xd5c05683148073) (w 0x57e31d863d175a 0x6dc0c6c0dd01e5 0x7cc0af863703fa 0x22441918357062a)) (q (w 0x27401981f682bf 0x50c4ae81f6813b 0x9d404e815f0c7e 0x4f20afc89103e6) (w 0x35a098c0ff0262 0x7da06bc0ff025a 0x27dc096c27516e2 0x1641888068827b))) (q (q (w 0xf7c4d8883880d3 0x55c3bd87bd01de 0x4b413a809d03fa 0x3fc11d412d827a) (w 0x93c12187f701b6 0x5520c7c27d04fe 0x4840c7415581b6 0x57c09e877b025a)) (q (w 0xf8409a8908825b 0x2d9c1cd8b16826b 0x9d404e80a2827b 0x45c035409d825a) (w 0xd406d800880d7 0x27457788108013 0xf7c05e409d96d2 0xcc077803b12d6)))))))) (q (q (q (q (q (q (w 0x3be0708366817b 0xaa4304860b0079 0xf64a0862d03f6 0x35e09880d700b1) (w 0x45e123816106a5 0x21c096c0910c79 0x21c3ae415f83e6 0x3c00a8780810f)) (q (w 0x2ecc3b9418f85e2 0xcc00a81fd12d6 0x2740c780df0076 0x4cc63580688323) (w 0xf7c034c49d0256 0xcc34d80bd0706 0x37c04981938076 0x2dc40af818f0322))) (q (q (w 0xf601e86348127 0x3ac59d8ac306e1 0x155c01e842b1316 0x40b580d6807b) (w 0xf40ab84e88003 0xf63b588030e9a 0x37c01d80330099 0x2dc404e8815007a)) (q (w 0xf4c1558a78807b 0x164067811301da 0xf7c09581330942 0xec060819b06d6) (w 0x4e4091813a81d7 0xa94402836b07a6 0x424071880d135e 0x52c00b83150202)))) (q (q (q (w 0x48e0608425028a 0x5ae09481790415 0x1d2094c1290275 0x268404689a90ac6) (w 0x1dac401874d054a 0x48c1c58000811b 0x15244b485088277 0x16408983d30ba6)) (q (w 0x4ec09581330622 0x304046880506d6 0x5d42198074811b 0x58c3b588030e9a) (w 0x40c0584075811a 0xf4c07682ab062a 0x4ac09980590226 0x1d4402836b0002))) (q (q (w 0x1d6060838b0246 0x3ac05e838300d1 0x37c01d80330d36 0x206401e80c100ea) (w 0x57c0498b71013a 0x52c0778314807b 0x155c4f68769028a 0x3c1c58203012a)) (q (w 0x1bc03f80ba80d3 0x35c01a813300d2 0x2542ab89ed0ed2 0xd61c5800f0406) (w 0xdac076813902dd 0xa544d782a50216 0xc54080810901c6 0xe2c21281450296))))) (q (q (q (q (w 0x3c01a877f0182 0x4c41818768806b 0x454095813300b2 0x80c04a80350002) (w 0x5aa01ac38b001e 0x16407989230106 0x4cc150833302ae 0x25ac0fe83df0256)) (q (w 0xec019869b017a 0x24c01e803501be 0x1e0a01ac09d16e2 0x7cc043403d8406) (w 0x1be060819280d3 0x1d604e800f022d 0x1d406f80330145 0x228203ac2f1006a))) (q (q (w 0x57c03a8111026a 0x7a03acb7105e2 0x20540b080670aca 0x19e284855c803f) (w 0x299c0838085100a 0x1fe2b2816101be 0xb3c0bf86891551 0x299c08380330742)) (q (w 0xec2b28161100a 0x20e3b5801f00fe 0x164089828700cd 0x20c0cd812b0266) (w 0x7c060807f0076 0x27401a81610aca 0x57c40c401f96e2 0x1a441e401f803e)))) (q (q (q (w 0x16600780df177e 0x247404381ef1139 0xec02c83df0066 0x23c01e800f01be) (w 0x7c5b8809d006a 0x248c0c385b080b3 0x128415081d708ca 0xf7c1b581650756)) (q (w 0x2efc0be883d02da 0xcc1d0887f0bea 0xec02c80490182 0x23c01e800f01be) (w 0xd40b08075003e 0x1f0200fcb71013a 0x1a403787c5009a 0x16c01d8033013a))) (q (q (w 0xd600f8b710eca 0x1f12024c24701d1 0x55c01a804900d2 0x1d9402d803303fa) (w 0x2745b8801f0f5a 0xd60898128803f 0x2e2200ac0151691 0x4dc03540498202)) (q (w 0x3fc11c401f803e 0x35c04b8008809b 0x166028801e8013 0x4345b880090ed1) (w 0x1744624009811e 0x241410781570132 0x2740048095041e 0x313402c80df003e)))))) (q (q (q (q (q (w 0xc3c064895c8013 0x55202ec20f025e 0x1741d1406781fe 0x25202ec0df021a) (w 0x2400f805d16e2 0x27dc3b5400980b2 0x27dc004405d8012 0x19c01b876880d3)) (q (w 0x274034876d0e86 0x1e0a01bc05d003e 0x26004803713ee 0xacc03c841909a1) (w 0xde21283a90542 0x10c425881ad0019 0xf6419684d3099e 0xf3c23387f2801b))) (q (q (w 0x12442468151014a 0x90c31587fb0fd6 0x342b185510aae 0x48413f800f0242) (w 0xbdc18081b4801b 0x1ad400680030532 0xe0c0fe815700ce 0x48404e8a710066)) (q (w 0x16400780df003e 0x2044b540038012 0x120426981010542 0x82a006c0330706) (w 0x9444ca816d086e 0x9f42a5817d049e 0x30c246882d0ebe 0x1c2406840598922)))) (q (q (q (w 0xd7c388870f0df2 0x3c24880c300b2 0x6a441e80370242 0x3403387ff0706) (w 0xcc0fe8157003e 0x55c0a8809d001e 0x2dc04a803303fa 0x2c5c11d400d9032)) (q (w 0x2a8c0be824f02da 0x58413f895101fe 0x7c090809d001a 0xe00180091032) (w 0x16c006c04511cd 0xe00480b70006 0x19cc31e822f0c75 0x2a004c1f3102a))) (q (q (w 0xc5201bc00316e2 0x7f41ab81b7031a 0x2ac0a180330c7e 0x25ac3b981fc808b) (w 0x1760f9804480b3 0x3c06f80698006 0x132035c03705e2 0x1360708a41027a)) (q (w 0x18fc56382410ffa 0x3c06f81f30286 0x7c001806b05e2 0x2b414e406b806e) (w 0xb2037c63d0c76 0x7431b85290026 0xce2009c8030e9a 0xd541ad805308d6))))) (q (q (w 0x262c1bb85bb0b82 0x2a4009863f0a92 0x200c0378b3b1832 0xb2009c5f50e9a) (w 0x109431b89c114da 0x2dc00981150002 0x4e0f980df00de 0xf445af807706e5)) (w 0x7c2da81f30002 0x5b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66498742218951368842248233),(1,16913301696),(2,1153058959735373926),(3,1085497817156878432),(4,139101106733120),(5,16979787800),(6,14295433256),(7,5704785945),(9,23112358780642911301030611505521475514173831323673),(10,8053424152),(11,132507057758304),(13,2393596711172995697950554904051728),(14,1139539363417817152),(15,1867872),(16,14227611673),(18,8892375604550803562701),(19,62129185333289),(21,193),(22,23112581837112008729685570146994192841314360721449),(23,137454121631931),(24,2393586807652607659465507487686722),(25,1745045),(26,140753663410351),(27,15302393880),(28,16980516908),(29,14832803936),(30,83571205996568),(31,574473095154568256077478568134),(33,9224389972431117967570),(34,139104999874604),(35,164),(36,1130539860543242360),(37,2393586805536876767652216404754498),(38,139104127246381),(39,140754468823269),(40,138551350796352),(42,2324550987356571828230),(43,954873085051469896),(44,990909025942863973),(45,116561117773849),(46,16980287532),(47,118211795796064),(48,1139548160853319900),(49,40136872304657),(50,4300331398031409449139686190055465),(51,187),(52,125358621327404),(53,15302393976),(56,3800475185030400884740),(60,2056396),(61,1135012665723715625),(62,4612194978517299503149),(64,1135035763789889620),(68,563012082338439213),(72,16980353120),(74,1135023667216056444),(75,149),(78,1867876),(79,1085493418573504608),(80,14832853205),(83,215421515808933400127878594564),(87,11678261344),(89,120958829723796),(90,118209178165392),(92,4612194971369198854189),(96,17248952416),(98,37),(99,83570937692184),(101,139103590424678),(102,3800484190580992712710),(103,14967070816),(105,563017030140862524),(106,19608263103528640745475783202078728214),(108,9298059795204877852717),(109,1532059),(110,1794203),(111,14228652116),(112,1564859),(114,9445818462457472614502),(115,10805797013),(120,14295834720),(122,5192893612737263701714228334493792),(123,262471096758640558237613604868),(124,16779067611),(126,7010091533324832210969),(127,2056379),(128,2056427),(129,2056411),(130,17249050865),(131,16175194214),(132,16175194347),(135,436884901942632473),(137,16175194287),(142,14967070935),(147,68723839180832),(150,140754468946016),(153,10805715040),(154,16711852128),(159,16980353229),(160,14832804045),(161,16980353237),(162,14832853088),(163,77380144857964065217855693),(164,9445818464106740031689),(165,14832738400),(166,9445732885267049750624),(167,8634071641873372151872),(168,22542404493329),(169,67404698457163424839835712),(172,463903200232415267),(174,633900866759535753529303810144),(179,1765436344710070278),(180,15369281580),(183,1126032413967499360),(187,76473782525629872521134144),(189,1085496166747783264),(194,10323059698187061947150365411412436703578207338500),(196,1017922374886801447),(197,8449626707035289428077),(212,90714608574489),(215,8560262138234951237701),(228,531481387455733807),(233,1126002721985609872),(245,864788446912315437),(249,2072827),(257,139098422247448),(258,15905726574),(259,77380144848955214816215136),(260,2751750152),(268,16107864176),(275,14610114065644726198278),(277,5192893616968946859717265602453512),(287,250093207523047748132936032262),(305,15369142316),(321,53332421550100),(324,8412580045369423429668),(331,139103590563942),(334,9335119974268372779052),(343,11953940561512800755716),(344,11953940565911115702276),(352,1751958535203815490),(356,9261296970277437530260),(359,14362935495),(360,13423403111),(361,14362927207),(363,1053963823471042656),(366,544996034964398150),(373,1824016129241743426),(375,14610384303065060048941),(383,262470491963644309505084358662),(394,15705260236),(404,436899747496976409),(414,130307497500716),(415,32039744327097051387052036),(418,29015916919841163460083718),(425,3542067629116113584152),(432,9298240007368015970349),(434,132505178579040),(437,132505178546272),(439,132505178087520),(440,32039854976030798694629380),(441,1080978823225409633),(464,990910129816895584),(466,614084758264841224042658824289),(478,15369674796),(479,68727060521005),(507,9150562459341049495649),(519,10201530392),(542,121510733455456),(576,1126015362812125220),(595,9445732885816805687392),(605,132506789388390),(606,15369789542),(607,1117024664621449319),(645,128108474212454),(664,1031441426146426982),(667,1153060609002873052),(679,24741763293189),(714,1139543212245418086),(725,1062977070777794662),(739,56628003282952),(749,1071980962973802535),(750,68726724976685),(821,1062975420436652134),(825,141304223629376),(826,141304223498304),(837,1769950939722072068),(838,1787965338231554052),(860,563009333559468092),(862,130306423800013),(878,137454323122278),(892,3252549),(905,328801260268757017),(907,563003284097703961),(926,137454725931218),(998,68723839320109),(1061,9335119974268373172288),(1118,999919528229519510),(1132,137454121869525),(1135,1745060),(1136,16779067605),(1170,68725651243067),(1177,16711852233),(1192,1135009365041324077),(1204,59380540940324),(1207,1053968221517553861),(1208,1745089),(1210,1085496718383685828),(1214,120960574963908),(1220,4169401049959085973529),(1239,50583374045252),(1241,508960090381426720),(1266,4169401049958951755801),(1275,1745049),(1286,563000536661000252),(1294,53330676514833),(1305,68725987041340),(1311,121509256011858),(1322,563000536660934676),(1331,486445391383207977),(1333,139103993372892),(1335,15905726544),(1340,1053962173263904832),(1371,139104127590618),(1380,463918595274473480),(1387,68726657876013),(1400,35738154917935),(1401,35738154639377),(1406,68725584339004),(1437,454910294360268805),(1461,8560226109437932765193),(1464,153),(1467,562996687833366573),(1468,436899746289295377),(1474,40134926188569),(1509,9224403481030506987717),(1548,508960089911697440),(1579,9298190421031528144920),(1580,139104060407995),(1584,129207985914043)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478301 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x26bc1b98073035d 0xb4212813f007e 0x12fc06682d3100a 0x17e41fb880d0026) (w 0x37c05b874d0b6a 0xc01b806b003e 0x3142404013813a 0x5dc2a4829d070a)) (q (w 0xb0c5b5402d83e6 0xa842db82dd0306 0xd3c04e828912d2 0x3dc2658184807f) (w 0x20141ad803f02b6 0x26cc248848d0a52 0x200c59d8425003a 0xfe04e8c190e9a))) (q (q (w 0x55c21180e703f9 0xa744b4811d070a 0x7cc000863f0a92 0xbfc05f82828003) (w 0xaa400d85990306 0x200c3a68289047e 0x47c2f9809d095e 0xfc29480c50232)) (q (w 0xb425f8001003a 0x16d42fc8013075a 0xdc03580b701be 0x6001809d003e) (w 0x18fc2a4803300b1 0xc0f980010286 0x17406f4001813a 0xc01b8001001e)))) (q (q (q (w 0x4e01c88148003 0x4c007804501bd 0xdc00181f30002 0x299c20880048003) (w 0x18ec31e85491096 0x16339881503e6 0x18f4082804d0ff5 0x9fc0a182410c7e)) (q (w 0x14007812101be 0x27401b8001004e 0x600181f3003e 0x401b806900b5) (w 0x1eac0268c58800b 0x1eb402d810f0286 0xc0008037000a 0x28418a4001803e))) (q (q (w 0xca40b340038282 0x7429483710d16 0x16401874d084a 0x2009c1030091) (w 0x36c0e940018056 0x7e04b80b28037 0x2013c4c50001 0x1c5c03d402d877a)) (q (w 0x164c2ed8180806f 0x20f406c80291312 0x10a01cc001097a 0x40c067843d0702) (w 0x9403c88e0807f 0x9600084bd0976 0x2021c2b70001 0x135c0004045856a))))) (q (q (q (q (w 0x13626d80008093 0x2029c4eb0001 0x138c000405989ca 0x1a615c800080bb) (w 0x2035c5870001 0x15f4000406f867a 0x1d601382b080e7 0x2013c027055d)) (q (w 0x15bc00040778a3a 0x1fe39e800080f7 0x2041c5370001 0x8ac000408594d6) (w 0x2362ca8000810f 0x2047c2630001 0x315c000409392de 0x27663080008133))) (q (q (w 0x2050c1490001 0xb2400040a39796 0x2a625d8000814b 0x2055c5310001) (w 0x16ac00040ad8a16 0x2ce25e80008163 0x205bc9750001 0x18400040bb81ca)) (q (w 0x2f60a3800080c3 0x2027c04f0001 0xa5c00040bf8cd6 0x32655b80008187) (w 0x2066c18b0001 0x5a400040d1840e 0x32e065800081af 0x204fc09f0001)))) (q (q (q (w 0xdc00640018dba 0x1af429e8360801b 0x2ac06b83830002 0x1bc0294037817e) (w 0x1fa037c093062a 0x1be03781010706 0x41d481010125 0xcc03fc03b0706)) (q (w 0xb5a049c0b3007e 0xfc03f40ab8202 0x26c059802d001a 0x1dac05c802c801b) (w 0x941c5800d0efe 0x2cc08188d8801b 0x364fb800c80ff 0x24a037c0d700dd))) (q (q (w 0x22743e287830072 0x9403f803700de 0x25c400689f70166 0x207438987ae801b) (w 0xa8453780528073 0x2029c35513ca 0x2072037c1f30706 0x1fe14c829b0e26)) (q (w 0xa6c01280370071 0x1bc006876d0532 0x1ac18a400d93ee 0x960f9863f010a) (w 0x9a00ec04f0039 0x2a402c40278df2 0xe1406140378432 0x41c060815c8073)))))) (q (q (q (q (q (w 0x2f403c404f8166 0x13c05981070182 0x28405d817a809f 0x2a4060804f06d6) (w 0x25c047404f820e 0x1ae0f9812c80b3 0x1be0f980f90191 0xda02dc05b0ec9)) (q (w 0x152450682a1019a 0x10bc00780990d72 0x25406f80b300a2 0xba01bc02b001a) (w 0xefc3f380e101fe 0xd4a017c0b300b2 0xbc0078099018a 0x254027821901be))) (q (q (w 0x34015805b006e 0x28fc030400f96e2 0x18f2017c1f3011a 0x9200ec1f3003a) (w 0xde0f980b301f2 0x18dc1c982a10161 0x8400e8037084a 0x7cc00083750016)) (q (w 0x3c06580df015a 0x14a00ecb71001a 0x3410c80b30352 0x6041678188806f) (w 0x9431f8039040a 0xbc10c80370122 0x2c02d80570052 0x41ba80b316e2)))) (q (q (q (w 0x3406580df03e6 0xcea000c00f003a 0x9c177400d808a 0xa841d2400f96ee) (w 0x9603f876c803b 0x108a00fc03b003d 0x1c5c0164027887a 0x7c099801a805f)) (q (w 0x1ee200dc033014a 0x43d787b10062 0xe0c02e83a8803f 0xcc0a181fd0c7e) (w 0xb4010403183e6 0x19cc0a18082806f 0xac028802b102a 0x17c405583a88073))) (q (q (w 0x26c024803f0706 0x2034060808711be 0xb4402f87ad0052 0xac3b5809f100a) (w 0xe044be403f8002 0x1c039807b062a 0x1eb438982a1007e 0x201402f880d058a)) (q (w 0x1dac01c809f05a2 0x1e000802b102a 0x26015800900a1 0x3201cc0cf0299) (w 0x1b401c8a790296 0x172c084811303d6 0xdac03b80c101a2 0x44c057400d8056))))) (q (q (q (q (w 0x40c067816f094e 0x5c039807b062a 0x36060836b001a 0x5e084810102dd) (w 0xe60158145029d 0xd9405a88bd0629 0xe425380f506de 0x54c01a80af002e)) (q (w 0x164006805705a2 0x24060800701be 0x1e000802b102a 0x26015803100a1) (w 0x1431f804d00dd 0x1a2c0b381191832 0x5440be817302e2 0x1642a7804702ae))) (q (q (w 0x200c3d6805103e6 0x37c3b580070e9a 0x16000802b0012 0x1f9a004c67500d5) (w 0x206402c83bf00ce 0xac00280070012 0xe00183a8800b 0x12003c02f0009)) (q (w 0x38407e400984fe 0x25440fe81570f8a 0x202004c0050012 0x1ffc1c183a9013a) (w 0x2441e8043021e 0xe2c0908031000e 0x1e0168033000a 0x1dc05b83830005)))) (q (q (q (w 0x1c2001c0330086 0xbfc17181c90046 0x1d0c3b684310912 0x3600080050236) (w 0x177c30581c900a9 0x7400640178002 0x46c00b8631084a 0x1d9413f8a1d0f9a)) (q (w 0xc3b78a3315ae 0x17e412380b90efe 0xcc002838b0be6 0x1c3a1876d005a) (w 0xc43c140038002 0x1eaa001c0070006 0x42f9801f124a 0xcfc05380d4801b))) (q (q (w 0x2bc40ac86310ace 0x1fac41b860b0bba 0x2bcc13f8ad70e9e 0x89a00ec0010be6) (w 0x171c10480190d1a 0x153c00e8029170a 0x2b5c006802504fe 0x3c401983a10716)) (q (w 0xc01d801b12a2 0x40028031005a 0xb8418c8074801b 0x89c37c854f1592) (w 0xb143af800915e2 0x1f140008029000a 0x20f43ff83a110fe 0xec00d8951001a))))))) (q (q (q (q (w 0xcc016800301e2 0x2600280310716 0x3ec03181c90689 0x18c409387cd0bbe) (w 0x2642f98ad70096 0x17c3bb82c50406 0x1dfc04f876f05a2 0xe2c3a1802d0172)) (q (w 0xc002803d0eda 0x5a001c0010012 0x2de409387cd0236 0x22c008808f001e) (w 0x10bc0698a0d14aa 0x2643a1876d01be 0x17cc00180210c46 0x60158001000a))) (q (q (w 0x26410f860b00c9 0x2600280210c46 0x4092804104ad 0xbac37782c10d86) (w 0x2ddc3b68afd15ae 0x3ec06f86230132 0x49c08a80090f9a 0x14010876500b2)) (q (w 0x252000c02b0006 0x1401080010016 0x52000c02b0006 0xe0008005006e) (w 0x1e04499876f0112 0x1e0c0008007018e 0x37a003c0070016 0x1c01080c700fa)))) (q (q (w 0xac00280030002 0x1c010800a8007 0xc04a4009800a 0xe01580070012) (w 0xe0406780dd004d 0x28a003c0030206 0x41d480690026 0xc01d80070706)) (q (w 0xe00181350136 0x40028021081d 0xb710006 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h24 h28 h44 h52 h58 h63 h64 h73 h84 h90 h91 h94 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4064 u63 63),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u91 Z1373 91),(R u37 Z2278 37),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u73 (R u65 Z422 65) 73),(R Z4146 u63 63),(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,Z1638,Z2432,Z3313⟩,⟨(R u7 Z722 7),(R u37 Z1882 37),Z2636,Z3661⟩,⟨(R (R (R (R Z995 u24 24) u28 28) u52 52) u148 148),(R u121 Z2096 121),Z2793,Z3957⟩⟩,⟨⟨⟨Z156,Z4085,Z156,Z156⟩,Z1448,(R u101 Z2322 101),(R u121 Z3150 121)⟩,⟨⟨(R u90 Z482 90),Z4165,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1712,Z2482,Z3380⟩,⟨Z777,(R u37 Z1910 37),Z2690,Z3752⟩,⟨Z1093,Z2161,Z2834,(R Z3976 u14 14)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4114,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1502,Z2359,(R (R Z3210 u94 94) u122 122)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1763 u66 66) u97 97),(R u121 Z2525 121),Z3449⟩,⟨Z807,(R u37 (R u7 Z1971 7) 37),(R u101 Z2738 101),Z3868⟩,⟨(R u7 Z1143 7),(R Z2217 u123 123),(R (R (R (R Z2885 u24 24) u52 52) u64 64) u184 184),(R Z3995 u84 84)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4130 u63 63),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u91 Z1586 91),Z2378,Z3296⟩,⟨(R u73 Z637 73),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2583,Z3599⟩,⟨Z877,Z2035,Z2769,(R Z3937 u63 63)⟩,⟨Z1217,Z2261,(R u57 Z2924 57),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4069,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u37 Z2287 37),(R u57 Z3111 57)⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z4151,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1651,Z2450,Z3318⟩,⟨(R u71 Z739 71),(R u101 Z1889 101),(R Z2644 u123 123),Z3668⟩,⟨Z1028,(R u121 (R u73 Z2109 73) 121),Z2797,(R Z3961 u14 14)⟩⟩,⟨⟨⟨Z161,Z4095,Z161,Z161⟩,(R Z1469 u157 157),Z2332,Z3168⟩,⟨(R (R Z519 u9 9) u27 27),Z1729,Z2486,Z3386⟩,⟨Z787,(R u101 Z1932 101),Z2700,Z3769⟩,⟨(R (R Z1099 u24 24) u150 150),(R Z2168 u122 122),Z2841,(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4118,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1521 u14 14) u26 26),Z2366,Z3253⟩,⟨Z573,Z1788,Z2551,Z3475⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z1997 71) 101),Z2753,Z3901⟩,⟨(R u7 Z1149 7),(R Z2222 u123 123),Z2903,Z4001⟩⟩,⟨⟨⟨(R (R Z360 u24 24) u136 136),Z4134,(R (R Z360 u24 24) u136 136),(R (R Z360 u24 24) u136 136)⟩,(R u91 Z1591 91),Z2386,Z3300⟩,⟨Z682,Z1858,(R Z2591 u122 122),Z3608⟩,⟨(R u90 Z908 90),Z2053,Z2776,Z3944⟩,⟨Z1228,Z2265,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4073,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 (R u90 Z1424 90) 91),(R u101 Z2304 101),(R u121 Z3132 121)⟩,⟨⟨(R (R (R Z465 u9 9) u14 14) u26 26),Z4156,(R (R (R Z465 u9 9) u14 14) u26 26),(R (R (R Z465 u9 9) u14 14) u26 26)⟩,(R Z1655 u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3323⟩,⟨(R u71 Z749 71),(R u101 Z1896 101),Z2675,Z3691⟩,⟨(R Z1046 u5 5),Z2135,Z2803,(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z247,Z4103,Z247,Z247⟩,(R Z1473 u157 157),Z2343,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u91 (R u73 Z531 73) 91),Z1737,(R u57 Z2493 57),Z3415⟩,⟨Z798,(R u101 Z1937 101),(R u37 Z2712 37),Z3818⟩,⟨Z1108,(R (R Z2192 u44 44) u171 171),Z2855,(R Z3987 u84 84)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4122,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1555,Z2370,(R Z3260 u123 123)⟩,⟨(R (R (R Z620 u5 5) u9 9) u14 14),(R (R Z1814 u67 67) u97 97),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3500⟩,⟨(R u1 Z827 1),Z2025,Z2758,Z3918⟩,⟨(R u71 Z1167 71),Z2253,Z2909,Z4006⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4138,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u91 Z1597 91),(R Z2408 u63 63),Z3304⟩,⟨(R Z702 u94 94),Z1868,Z2613,Z3612⟩,⟨Z921,Z2060,Z2781,Z3949⟩,⟨(R (R (R Z1256 u9 9) u26 26) u27 27),Z2269,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4077,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u90 Z1432 90),(R u101 Z2313 101),(R u121 Z3142 121)⟩,⟨⟨(R u73 Z473 73),(R Z4161 u63 63),(R u73 Z473 73),(R u73 Z473 73)⟩,(R u37 (R u1 Z1666 1) 37),Z2474,Z3328⟩,⟨Z765,(R u37 Z1906 37),Z2681,Z3742⟩,⟨Z1058,(R (R Z2142 u58 58) u170 170),Z2813,(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z293,Z4108,Z293,Z293⟩,(R (R Z1495 u89 89) u94 94),(R Z2354 u14 14),(R Z3205 u122 122)⟩,⟨Z547,Z1755,(R u57 Z2506 57),Z3427⟩,⟨Z803,(R u101 Z1941 101),(R u101 Z2729 101),Z3824⟩,⟨(R Z1124 u94 94),Z2203,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z3991 u84 84)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4126,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u91 Z1580 91),Z2374,Z3292⟩,⟨Z629,Z1822,Z2573,Z3521⟩,⟨Z865,Z2030,Z2765,Z3927⟩,⟨(R u71 Z1174 71),Z2257,(R u57 Z2920 57),Z4010⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4142,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R (R Z1628 u24 24) u28 28) u64 64) u160 160),Z2420,Z3308⟩,⟨(R u7 Z710 7),(R u37 Z1875 37),(R (R Z2619 u52 52) u179 179),Z3635⟩,⟨(R u91 Z961 91),(R u57 Z2070 57),Z2788,Z3953⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z2273,Z3052,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4065,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u91 Z1384 91),(R u37 Z2281 37),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z4147,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,Z1639,Z2435,Z3315⟩,⟨(R u7 Z723 7),(R u37 Z1883 37),Z2639,Z3663⟩,⟨(R (R (R (R Z996 u24 24) u28 28) u52 52) u148 148),(R u121 (R u73 Z2100 73) 121),Z2794,Z3958⟩⟩,⟨⟨⟨Z157,Z4087,Z157,Z157⟩,Z1449,Z2325,Z3158⟩,⟨⟨(R u90 Z485 90),(R Z4166 u63 63),(R u90 Z485 90),(R u90 Z485 90)⟩,Z1724,Z2483,Z3382⟩,⟨Z778,(R u37 Z1911 37),(R Z2695 u84 84),Z3754⟩,⟨Z1094,(R Z2164 u122 122),Z2836,(R Z3977 u14 14)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4115,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1504,Z2361,Z3239⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1765,(R (R Z2537 u81 81) u97 97),Z3469⟩,⟨Z809,(R u37 (R u7 Z1973 7) 37),(R u101 Z2742 101),Z3895⟩,⟨(R u7 Z1145 7),(R Z2219 u123 123),Z2891,(R Z3996 u84 84)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4131 u63 63),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1588,Z2381,Z3297⟩,⟨(R u73 Z644 73),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2586,Z3601⟩,⟨Z880,Z2049,Z2770,(R Z3939 u14 14)⟩,⟨Z1222,Z2262,(R u57 Z2925 57),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4070,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u37 Z2290 37),(R u57 Z3112 57)⟩,⟨⟨Z440,(R Z4152 u63 63),Z440,Z440⟩,Z1652,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3319⟩,⟨(R u71 Z740 71),(R u101 Z1891 101),(R Z2645 u123 123),Z3670⟩,⟨Z1032,Z2117,Z2798,(R Z3964 u14 14)⟩⟩,⟨⟨⟨Z163,Z4097,Z163,Z163⟩,(R Z1470 u157 157),Z2335,Z3178⟩,⟨(R u91 (R u73 Z522 73) 91),Z1732,Z2487,Z3388⟩,⟨Z788,(R u101 Z1933 101),(R u37 Z2703 37),Z3810⟩,⟨(R (R Z1100 u24 24) u150 150),(R Z2169 u122 122),Z2843,(R Z3983 u84 84)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4119,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1525 u14 14) u26 26),Z2367,Z3257⟩,⟨Z593,Z1791,Z2560,Z3488⟩,⟨(R u1 Z821 1),(R u101 (R u71 Z1999 71) 101),Z2754,Z3907⟩,⟨(R u71 Z1161 71),Z2250,Z2906,Z4002⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4135,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u91 Z1592 91),Z2389,Z3301⟩,⟨Z687,Z1865,(R Z2592 u122 122),Z3609⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),Z2054,Z2777,Z3945⟩,⟨(R Z1229 u84 84),Z2266,(R u121 Z2939 121),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4074,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z1426 91),(R u101 Z2307 101),(R u121 Z3136 121)⟩,⟨⟨(R u90 (R u73 Z469 73) 90),(R Z4157 u63 63),(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,(R Z1656 u94 94),Z2464,Z3324⟩,⟨(R u71 Z751 71),(R u101 Z1901 101),Z2676,Z3696⟩,⟨(R Z1049 u5 5),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2806,(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4104,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1487,Z2346,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u91 (R u73 Z535 73) 91),Z1749,(R u57 Z2497 57),Z3417⟩,⟨Z799,(R u101 Z1938 101),(R u37 Z2716 37),Z3820⟩,⟨Z1109,(R (R Z2193 u44 44) u171 171),Z2856,(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4123,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1556,Z2371,(R Z3262 u123 123)⟩,⟨(R (R (R Z621 u5 5) u9 9) u14 14),(R (R Z1817 u67 67) u97 97),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3501⟩,⟨(R u1 Z830 1),Z2027,Z2760,Z3921⟩,⟨(R u71 Z1169 71),Z2254,Z2910,Z4007⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z4139 u63 63),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u91 Z1598 91),Z2411,Z3305⟩,⟨(R Z703 u94 94),Z1869,(R (R Z2615 u52 52) u179 179),Z3613⟩,⟨Z924,Z2061,Z2783,Z3950⟩,⟨(R u90 Z1328 90),Z2270,(R u57 Z3001 57),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4078 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u90 Z1433 90),(R u101 Z2316 101),(R u121 Z3143 121)⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z4162,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,(R u37 (R u1 Z1672 1) 37),Z2477,Z3351⟩,⟨Z768,(R u37 Z1907 37),Z2684,Z3743⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2830 u63 63),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4111,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1496 u89 89) u94 94),(R Z2355 u14 14),(R (R Z3206 u94 94) u122 122)⟩,⟨Z548,(R (R Z1760 u66 66) u97 97),Z2511,Z3430⟩,⟨Z804,Z1957,(R u101 Z2732 101),Z3825⟩,⟨(R Z1126 u94 94),Z2205,(R (R (R (R Z2881 u24 24) u52 52) u64 64) u184 184),(R Z3992 u84 84)⟩⟩,⟨⟨⟨Z334,Z4127,Z334,Z334⟩,Z1583,Z2375,Z3293⟩,⟨(R u73 Z631 73),Z1831,Z2574,Z3524⟩,⟨Z868,Z2031,Z2766,Z3931⟩,⟨(R u71 Z1175 71),Z2258,(R u57 Z2921 57),Z4011⟩⟩,⟨⟨⟨Z386,Z4143,Z386,Z386⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2424,Z3309⟩,⟨(R u7 Z713 7),(R u37 Z1876 37),Z2627,Z3644⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u57 Z2076 57),Z2790,Z3954⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2274,Z3095,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4067,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u37 Z2284 37),Z3105⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z4149,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,Z1642,Z2437,Z3316⟩,⟨(R u7 Z725 7),(R u37 Z1885 37),(R Z2641 u123 123),Z3665⟩,⟨Z1023,(R u121 Z2102 121),Z2795,(R Z3959 u63 63)⟩⟩,⟨⟨⟨Z158,Z4089,Z158,Z158⟩,Z1451,Z2329,Z3166⟩,⟨⟨Z493,(R Z4167 u63 63),Z493,Z493⟩,Z1726,Z2484,Z3384⟩,⟨(R Z780 u14 14),(R u37 Z1913 37),(R Z2696 u84 84),Z3756⟩,⟨(R (R Z1097 u24 24) u150 150),(R Z2166 u122 122),Z2837,(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4116,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1509,Z2362,Z3241⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1773,Z2541,Z3470⟩,⟨Z810,(R u37 (R u7 Z1974 7) 37),(R u101 Z2745 101),(R Z3897 u14 14)⟩,⟨(R u7 Z1146 7),(R Z2220 u123 123),Z2892,(R Z3997 u84 84)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4132,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1589,Z2382,Z3298⟩,⟨(R Z649 u69 69),Z1845,(R Z2588 u122 122),Z3603⟩,⟨Z883,Z2051,Z2771,(R Z3940 u84 84)⟩,⟨Z1223,Z2263,(R u57 Z2926 57),(R Z4016 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4071,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 (R u90 Z1421 90) 91),(R u37 Z2291 37),(R u57 Z3123 57)⟩,⟨⟨Z455,Z4154,Z455,Z455⟩,(R Z1653 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3321⟩,⟨(R u71 Z745 71),(R u101 Z1892 101),(R Z2646 u123 123),Z3689⟩,⟨Z1034,Z2122,Z2799,(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z164,Z4099,Z164,Z164⟩,(R Z1471 u157 157),Z2340,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z525 91),Z1734,Z2488,Z3390⟩,⟨Z794,(R u101 Z1934 101),(R u37 Z2706 37),Z3811⟩,⟨(R (R Z1102 u24 24) u150 150),Z2170,Z2847,(R Z3984 u84 84)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4120,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1526 u14 14) u26 26),Z2368,(R Z3258 u123 123)⟩,⟨Z598,Z1799,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3491⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z2000 71) 101),Z2755,Z3909⟩,⟨(R u71 Z1163 71),Z2251,Z2907,Z4003⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4136,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1594,Z2404,Z3302⟩,⟨(R Z699 u94 94),Z1866,Z2594,Z3610⟩,⟨Z917,Z2056,Z2778,Z3946⟩,⟨(R Z1231 u84 84),Z2267,(R u121 Z2940 121),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4075,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u91 Z1427 91),(R u101 Z2310 101),(R u121 Z3137 121)⟩,⟨⟨(R u73 Z470 73),Z4159,(R u73 Z470 73),(R u73 Z470 73)⟩,Z1657,Z2468,Z3325⟩,⟨Z758,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2678,Z3699⟩,⟨Z1051,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2807,(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z287,Z4105,Z287,Z287⟩,Z1493,(R Z2351 u14 14),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z538 91),Z1750,(R u57 Z2499 57),Z3424⟩,⟨Z800,(R u101 Z1939 101),(R u37 Z2719 37),Z3821⟩,⟨Z1114,(R (R Z2194 u44 44) u171 171),Z2859,(R Z3989 u84 84)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4124,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1578 u27 27) u63 63),Z2372,(R Z3263 u123 123)⟩,⟨(R u73 Z626 73),Z1818,Z2568,Z3505⟩,⟨(R Z833 u145 145),Z2028,Z2762,Z3923⟩,⟨(R u71 Z1171 71),Z2255,Z2911,Z4008⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4140,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1606,Z2414,Z3306⟩,⟨(R Z704 u94 94),(R u37 Z1873 37),(R (R Z2616 u52 52) u179 179),Z3632⟩,⟨(R Z938 u27 27),Z2064,Z2784,Z3951⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u94 94),Z2271,(R u57 Z3002 57),Z4058⟩⟩⟩,⟨⟨⟨⟨Z141,Z4079,Z141,Z141⟩,(R u90 Z1436 90),(R u101 Z2317 101),(R u121 Z3144 121)⟩,⟨⟨(R u90 Z478 90),Z4163,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u37 (R u1 Z1677 1) 37),Z2479,Z3353⟩,⟨Z775,(R u37 Z1908 37),Z2685,Z3745⟩,⟨(R (R Z1075 u69 69) u81 81),Z2144,(R Z2832 u63 63),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4112,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R Z1498 u89 89) u94 94),Z2356,(R (R Z3207 u94 94) u122 122)⟩,⟨Z551,(R (R Z1761 u66 66) u97 97),(R u121 Z2516 121),Z3443⟩,⟨Z805,Z1958,(R u101 Z2734 101),Z3854⟩,⟨(R Z1128 u94 94),Z2211,(R (R (R Z2883 u24 24) u64 64) u184 184),(R Z3993 u84 84)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4128,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u91 Z1584 91),Z2376,Z3294⟩,⟨(R u73 Z632 73),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2577,Z3525⟩,⟨Z871,Z2033,Z2767,Z3933⟩,⟨Z1210,Z2259,(R u57 Z2922 57),Z4012⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z4144,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,(R (R (R (R Z1631 u24 24) u28 28) u64 64) u160 160),Z2427,Z3310⟩,⟨(R u7 Z716 7),(R u37 Z1879 37),Z2632,Z3645⟩,⟨(R (R (R (R Z992 u24 24) u28 28) u52 52) u148 148),(R Z2086 u9 9),Z2791,Z3955⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2275,(R (R Z3099 u122 122) u123 123),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4068,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u37 Z2285 37),(R u57 Z3110 57)⟩,⟨⟨(R u73 (R u65 Z431 65) 73),Z4150,(R u73 (R u65 Z431 65) 73),(R u73 (R u65 Z431 65) 73)⟩,Z1650,Z2439,Z3317⟩,⟨(R u71 Z736 71),(R u37 (R Z1888 u5 5) 37),(R Z2642 u123 123),Z3666⟩,⟨Z1025,(R u121 (R u73 Z2106 73) 121),Z2796,(R (R Z3960 u14 14) u84 84)⟩⟩,⟨⟨⟨Z160,Z4091,Z160,Z160⟩,(R Z1468 u157 157),Z2330,Z3167⟩,⟨Z500,Z1728,Z2485,Z3385⟩,⟨(R Z782 u14 14),(R u37 Z1915 37),(R Z2697 u84 84),Z3757⟩,⟨(R (R Z1098 u24 24) u150 150),(R Z2167 u122 122),Z2839,(R (R Z3979 u14 14) u63 63)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4117,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1515,Z2365,Z3251⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1787,Z2547,Z3472⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1988 71) 101),Z2748,(R Z3899 u84 84)⟩,⟨(R u7 Z1148 7),(R Z2221 u123 123),Z2896,(R (R Z3998 u63 63) u84 84)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4133,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u91 Z1590 91),Z2383,Z3299⟩,⟨Z679,Z1846,(R Z2589 u122 122),Z3604⟩,⟨(R Z889 u26 26),Z2052,Z2773,Z3941⟩,⟨Z1224,Z2264,(R u57 Z2928 57),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4072,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 (R u90 Z1423 90) 91),(R Z2299 u173 173),(R u57 Z3124 57)⟩,⟨⟨(R (R (R Z461 u9 9) u14 14) u26 26),Z4155,(R (R (R Z461 u9 9) u14 14) u26 26),(R (R (R Z461 u9 9) u14 14) u26 26)⟩,(R Z1654 u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3322⟩,⟨(R u71 Z746 71),(R u101 Z1895 101),Z2674,Z3690⟩,⟨Z1041,Z2126,Z2802,(R Z3966 u14 14)⟩⟩,⟨⟨⟨Z185,(R Z4101 u63 63),Z185,Z185⟩,(R Z1472 u157 157),Z2341,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z529 91),Z1735,(R u57 Z2490 57),Z3412⟩,⟨Z795,(R u101 Z1936 101),(R u37 Z2710 37),Z3816⟩,⟨Z1103,(R (R Z2191 u44 44) u171 171),Z2850,(R Z3985 u84 84)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4121,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1553,Z2369,(R Z3259 u123 123)⟩,⟨Z599,(R (R Z1813 u67 67) u97 97),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3495⟩,⟨(R u1 Z825 1),Z2011,Z2757,Z3915⟩,⟨(R u71 Z1165 71),Z2252,Z2908,Z4005⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4137,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1595,(R Z2406 u63 63),Z3303⟩,⟨(R Z701 u94 94),Z1867,Z2606,Z3611⟩,⟨Z918,Z2057,Z2780,Z3948⟩,⟨(R u57 Z1253 57),Z2268,(R u121 Z2942 121),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4076,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u91 Z1430 91),(R u101 Z2311 101),(R u121 Z3138 121)⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z4160,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,(R Z1658 u94 94),Z2471,Z3327⟩,⟨Z764,Z1905,Z2679,Z3704⟩,⟨Z1053,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2810,(R Z3971 u14 14)⟩⟩,⟨⟨⟨Z288,Z4106,Z288,Z288⟩,(R (R Z1494 u89 89) u94 94),(R Z2353 u14 14),Z3198⟩,⟨Z546,Z1752,(R u57 Z2503 57),Z3425⟩,⟨Z801,(R u101 Z1940 101),(R Z2722 u181 181),Z3823⟩,⟨Z1121,(R (R Z2195 u44 44) u171 171),Z2862,(R Z3990 u84 84)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4125,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1579 u27 27) u63 63),Z2373,Z3291⟩,⟨Z628,Z1819,Z2571,Z3506⟩,⟨Z864,Z2029,Z2764,Z3925⟩,⟨(R u71 Z1172 71),Z2256,(R u57 Z2919 57),Z4009⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4141,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1609,Z2418,Z3307⟩,⟨(R u7 Z707 7),(R u37 Z1874 37),(R (R Z2618 u52 52) u179 179),Z3633⟩,⟨(R Z943 u27 27),(R u57 Z2067 57),Z2786,Z3952⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2272,(R u57 Z3013 57),Z4059⟩⟩⟩,⟨⟨⟨⟨Z155,Z4082,Z155,Z155⟩,Z1447,(R u101 Z2320 101),(R u121 Z3149 121)⟩,⟨⟨Z479,(R Z4164 u63 63),Z479,Z479⟩,(R u37 (R u1 Z1678 1) 37),Z2480,Z3372⟩,⟨Z776,(R u37 Z1909 37),Z2687,Z3746⟩,⟨Z1076,Z2154,Z2833,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4113 u63 63),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1499 u89 89),Z2358,(R (R Z3209 u94 94) u122 122)⟩,⟨Z557,(R (R Z1762 u66 66) u97 97),(R u121 Z2519 121),Z3446⟩,⟨Z806,(R u37 (R u7 Z1962 7) 37),(R u101 Z2736 101),Z3866⟩,⟨Z1129,Z2214,(R (R (R (R Z2884 u24 24) u52 52) u64 64) u184 184),(R Z3994 u84 84)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4129,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u91 Z1585 91),Z2377,Z3295⟩,⟨Z635,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2580,Z3560⟩,⟨Z876,Z2034,Z2768,Z3935⟩,⟨Z1212,Z2260,(R u57 Z2923 57),Z4013⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),Z4145,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,(R (R (R (R Z1632 u24 24) u28 28) u64 64) u160 160),Z2430,Z3311⟩,⟨(R u7 Z719 7),(R u37 Z1880 37),Z2633,Z3651⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u121 Z2093 121),Z2792,Z3956⟩,⟨(R u91 Z1372 91),Z2276,(R (R Z3100 u122 122) u123 123),Z4063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
