import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2225677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277151) (lf 57349) (lf 57349)) (lf 2080595991) (lf 69823216672799) (lf 53332690051105)) (node (node (lf 92919001325701) (lf 92369446043676) (lf 92919001325701) (lf 92919001325701)) (lf 11208532131) (lf 1630279) (lf 15638257833)) (node (node (lf 5570256915) (lf 12214362166) (lf 5570256915) (lf 5570256915)) (lf 8560081976655523119240) (lf 12396644407632502292496) (lf 1144050110474928310)) (node (node (lf 18143619768329) (lf 819279) (lf 18143619768329) (lf 18143619768329)) (lf 11289668611578869858322) (lf 1008925627771322520) (lf 3260687))) (node (node (node (lf 873787397950718084) (lf 11275395112) (lf 873787397950718084) (lf 873787397950718084)) (lf 14966841503) (lf 140200551833775) (lf 9445746397716005191840)) (node (node (lf 9664831620) (lf 139648446742556) (lf 9664831620) (lf 9664831620)) (lf 99517145063557) (lf 360328107062231048) (lf 17114718383)) (node (node (lf 10182728842672787832836) (lf 13893058618) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 33538393350181) (lf 14698602707) (lf 17181917404)) (node (node (lf 720660063086346376) (lf 126458870415456) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015642742935) (lf 16846151899) (lf 3277089))) (node (node (node (lf 13221568645) (lf 1105999) (lf 13221568645) (lf 13221568645)) (lf 53330676293657) (lf 35738154827808) (lf 55531914428452)) (node (node (lf 1695919) (lf 139649252048936) (lf 1695919) (lf 1695919)) (lf 88859811120685952352403462) (lf 8560262142083443753096) (lf 974899)) (node (node (lf 117108525670533) (lf 126456722931776) (lf 117108525670533) (lf 117108525670533)) (lf 11879702699) (lf 972894631594852500) (lf 9445881518900173848766)) (node (lf 102814874558611) (lf 4501284810151336165402) (lf 14832853205) (lf 3326269))) (node (node (node (lf 1122313) (lf 10200907800) (lf 1122313) (lf 1122313)) (lf 106113677861009) (lf 1859779) (lf 8781695141208057757862)) (node (node (lf 14026940557) (lf 12215287862) (lf 14026940557) (lf 14026940557)) (lf 26940786663433) (lf 5167947789) (lf 1040503)) (node (node (lf 84023517438318590189256710) (lf 17046683715) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737416605713) (lf 9076798002144061472918) (lf 3252619)) (node (lf 3394345040695296950284) (lf 1564735) (lf 69825364418591) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3244399) (lf 286739) (lf 286739)) (lf 6375596055) (lf 106115691405471) (lf 436900847076114464)) (node (node (lf 110511187435657) (lf 102265050841116) (lf 110511187435657) (lf 110511187435657)) (lf 15235113123) (lf 98531217821735768159698950) (lf 8255299691)) (node (node (lf 14161191059) (lf 13893025846) (lf 14161191059) (lf 14161191059)) (lf 1400875) (lf 15101206673) (lf 8523833403)) (node (node (lf 17593863946248) (lf 17046683727) (lf 17593863946248) (lf 17593863946248)) (lf 12148048020) (lf 8255152219) (lf 3227925))) (node (node (node (lf 2483101701) (lf 1474695) (lf 2483101701) (lf 2483101701)) (lf 53328528793629) (lf 9371810785588483047582) (lf 1859683)) (node (node (lf 647185) (lf 102265856147496) (lf 647185) (lf 647185)) (lf 98967322140804) (lf 114912455614661) (lf 2105583)) (node (node (lf 99516071190675) (lf 12483067962) (lf 99516071190675) (lf 99516071190675)) (lf 216197523944275980) (lf 51132995625029) (lf 69826438225983)) (node (node (lf 972865490711134344) (lf 139653412798566) (lf 972865490711134344) (lf 972865490711134344)) (lf 135252682399910) (lf 9224371956933029675162) (lf 3309863))) (node (node (node (lf 11074183301) (lf 14362001415) (lf 11074183301) (lf 11074183301)) (lf 88521357631641) (lf 140750441922720) (lf 57731273252903)) (node (node (lf 2214731789) (lf 12885426220) (lf 2214731789) (lf 2214731789)) (lf 100617059377319) (lf 745551) (lf 811091)) (node (node (lf 7822230220957683957892) (lf 1597519) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11745452199) (lf 47834326425623) (lf 17249067201)) (node (lf 837756402579759250) (lf 137451705688234) (lf 123709890928797) (lf 3350935))) (node (node (node (lf 22541666164741) (lf 105563317338136) (lf 22541666164741) (lf 22541666164741)) (lf 7084274890716363292816) (lf 55531042054213) (lf 1908841)) (node (node (lf 11879587985) (lf 1597620) (lf 11879587985) (lf 11879587985)) (lf 468400752277372964) (lf 647239) (lf 8523800679)) (node (node (lf 118207768879251) (lf 116561655005256) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783081) (lf 119311441764505) (lf 3326211)) (node (lf 3394471143134332092428) (lf 69823350956091) (lf 123710025195735) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (lf 10805829783) (lf 140200686117047) (lf 123710025212065)) (node (node (lf 7379382255801213173892) (lf 109961632350236) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 55528088969251) (lf 8486466157489704943750) (lf 69826438324327)) (node (node (lf 945840594210685075) (lf 12214632502) (lf 945840594210685075) (lf 945840594210685075)) (lf 58827831877675) (lf 6107603027) (lf 2056411)) (node (node (lf 119307280507029) (lf 14227898452) (lf 119307280507029) (lf 119307280507029)) (lf 34638307680279) (lf 6376087579) (lf 3277079))) (node (node (node (lf 4630618117) (lf 12483354682) (lf 4630618117) (lf 4630618117)) (lf 18143888220177) (lf 35738356260897) (lf 7181492323)) (node (node (lf 9961593105864873607174) (lf 109962437656616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 30239724216359) (lf 119310502125705) (lf 2105577)) (node (node (lf 117110136283283) (lf 13087801408) (lf 117110136283283) (lf 117110136283283)) (lf 1433647) (lf 50583239802948) (lf 572024230268092478)) (node (lf 32437539397651) (lf 1107989974220062870) (lf 51133398294557) (lf 3260721))) (node (node (node (lf 73735) (lf 819207) (lf 73735) (lf 73735)) (lf 123705863954585) (lf 1597507) (lf 4353927054535982596166)) (node (node (lf 5435957257) (lf 647212) (lf 5435957257) (lf 5435957257)) (lf 127005875298467) (lf 12175328519692063703106) (lf 2056439)) (node (node (lf 47830433718291) (lf 14362001475) (lf 47830433718291) (lf 47830433718291)) (lf 16040452263) (lf 531472590289027094) (lf 2105569)) (node (lf 1286173) (lf 35738222026797) (lf 1826911) (lf 3211591))) (node (node (node (lf 40133852274697) (lf 10201194520) (lf 40133852274697) (lf 40133852274697)) (lf 1335331) (lf 46734412128261) (lf 7047274569)) (node (node (lf 1204243) (lf 14228553812) (lf 1204243) (lf 1204243)) (lf 97318121824421) (lf 1695943) (lf 7986798647)) (node (node (lf 100615985488019) (lf 126457259802696) (lf 100615985488019) (lf 100615985488019)) (lf 12953460905) (lf 123709622493385) (lf 3227913)) (node (lf 990879889489084564) (lf 69823350956079) (lf 140202833862815) (lf 3178845)))) (node (node (node (node (lf 1335431) (lf 10201653272) (lf 1335431) (lf 1335431)) (lf 12819095707) (lf 105015911309471) (lf 123709622460577)) (node (node (lf 24740957888517) (lf 117658213859356) (lf 24740957888517) (lf 24740957888517)) (lf 55528088969221) (lf 44535120453641) (lf 13503516619794991923246)) (node (node (lf 15944596496389) (lf 12482797626) (lf 15944596496389) (lf 15944596496389)) (lf 11678343330) (lf 102157552558725185994768402) (lf 16846119099)) (node (node (lf 88520954912905) (lf 14362116182) (lf 88520954912905) (lf 88520954912905)) (lf 531458844581576742) (lf 14832853203) (lf 3244315))) (node (node (node (lf 2508919334607006007301) (lf 1105987) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 53328528777233) (lf 35738289143856) (lf 126459072495778)) (node (node (lf 1302663) (lf 117659019165736) (lf 1302663) (lf 1302663)) (lf 56628540203047) (lf 7969930299079227113608) (lf 1153052362061512880)) (node (node (lf 99516071190661) (lf 116561118134336) (lf 99516071190661) (lf 99516071190661)) (lf 7449468971) (lf 50583239688212) (lf 9445881521099734106334)) (node (lf 10404369013426366930962) (lf 34638576115755) (lf 51132995575837) (lf 3195197))) (node (node (node (lf 1122439) (lf 17046683655) (lf 1122439) (lf 1122439)) (lf 123705863938201) (lf 811075) (lf 131407143526599)) (node (node (lf 2951695242168969035784) (lf 15033172012) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 8486322024707295297670) (lf 5436448837) (lf 2056403)) (node (node (lf 30238650327059) (lf 819267) (lf 30238650327059) (lf 30238650327059)) (lf 35737416622125) (lf 9076798002144061571270) (lf 3187075)) (node (lf 51129505521677) (lf 1423172670715281452) (lf 69825498701911) (lf 3162443))) (node (node (node (lf 79791760533807327459983364) (lf 123155503644696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 6644080675) (lf 97926681115943859833552900) (lf 7047258153)) (node (node (lf 5570207763) (lf 15436513382) (lf 5570207763) (lf 5570207763)) (lf 128104984289445) (lf 53331750395977) (lf 17114783927)) (node (node (lf 6715326495144419672198) (lf 14362001487) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691405347) (lf 1008925627905638600) (lf 3326221)) (node (lf 1302559) (lf 69823216705591) (lf 9371954918370892693662) (lf 3342685))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (lf 4228112411) (lf 96114251527134608856825886) (lf 53332689952801)) (node (node (lf 110511187370117) (lf 10469343260) (lf 110511187370117) (lf 110511187370117)) (lf 11476967587) (lf 56630687899719) (lf 128108608430249)) (node (node (lf 3025491222364862709779) (lf 13087719478) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1044928033423917192) (lf 15101206729) (lf 2056315)) (node (node (lf 18143619751945) (lf 1695844) (lf 18143619751945) (lf 18143619751945)) (lf 1482916) (lf 1794139) (lf 3293455))) (node (node (node (lf 1089541) (lf 360455) (lf 1089541) (lf 1089541)) (lf 1318945) (lf 140200551833759) (lf 9445746397716005126304)) (node (node (lf 10470137988) (lf 11274649640) (lf 10470137988) (lf 10470137988)) (lf 98967322140834) (lf 468414498119122952) (lf 140203773452463)) (node (node (lf 10182981044251920580612) (lf 116560715481146) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 26941055082509) (lf 14430134419) (lf 2089087)) (node (node (lf 7969714099905612644488) (lf 139653010145376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 135802505322663) (lf 14967070875) (lf 3309861))) (node (node (node (lf 10000375941) (lf 1695879) (lf 10000375941) (lf 10000375941)) (lf 53330676293649) (lf 141300197744801) (lf 57181383196708)) (node (node (lf 927837191354318982) (lf 1474604) (lf 927837191354318982) (lf 927837191354318982)) (lf 96218610196643) (lf 647245) (lf 1007715)) (node (node (lf 117110136348821) (lf 139650862661696) (lf 117110136348821) (lf 117110136348821)) (lf 11879702695) (lf 990909030104334484) (lf 9408965512754617893054)) (node (lf 120409073885339) (lf 4501275802401721630746) (lf 121510733455517) (lf 3211583))) (node (node (node (lf 13745036271621) (lf 12080840728) (lf 13745036271621) (lf 13745036271621)) (lf 123705863905425) (lf 1613893) (lf 9076843046387410583718)) (node (node (lf 10805715081) (lf 12483723322) (lf 10805715081) (lf 10805715081)) (lf 26940786647049) (lf 414375151351136268) (lf 974951)) (node (node (lf 84023517546408279781031942) (lf 17047249022) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737416572945) (lf 9076798001593970114710) (lf 3260675)) (node (lf 3394471143134332141588) (lf 35738356244535) (lf 105784551419033653416149022) (lf 3178833)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (lf 6375858207) (lf 140200686117051) (lf 53332622934048)) (node (node (lf 110512261177481) (lf 105563585773596) (lf 110512261177481) (lf 110512261177481)) (lf 1017906985415508131) (lf 127008023060679) (lf 7449960491)) (node (node (lf 10403111059) (lf 116560447045686) (lf 10403111059) (lf 10403111059)) (lf 32438747504683) (lf 1008921229322158224) (lf 8255266875)) (node (node (lf 17593863929864) (lf 17047347326) (lf 17593863929864) (lf 17593863929864)) (lf 12148048020) (lf 6241869851) (lf 3277077))) (node (node (node (lf 4630585349) (lf 12214255623) (lf 4630585349) (lf 4630585349)) (lf 35736342749209) (lf 9371806279240076607646) (lf 6913040483)) (node (node (lf 385055) (lf 105564391079976) (lf 385055) (lf 385055)) (lf 1368103) (lf 119310502125765) (lf 1958097)) (node (node (lf 117108257235091) (lf 126456320278586) (lf 117108257235091) (lf 117108257235091)) (lf 270242368941539340) (lf 51132995624981) (lf 572024230805094494)) (node (lf 972865490711117960) (lf 135252682399894) (lf 1810525) (lf 3326247))) (node (node (node (lf 13221666949) (lf 14362402902) (lf 13221666949) (lf 13221666949)) (lf 106113677910173) (lf 1153027620231053472) (lf 61029808365639)) (node (node (lf 5435957261) (lf 548908) (lf 5435957261) (lf 5435957261)) (lf 127005338443943) (lf 876623) (lf 811059)) (node (node (lf 1237015) (lf 1695939) (lf 1237015) (lf 1237015)) (lf 12819226795) (lf 52232641372183) (lf 17249067233)) (node (lf 981871590655615122) (lf 137451705688218) (lf 15101304989) (lf 3178821))) (node (node (node (lf 40133852209157) (lf 10201096216) (lf 40133852209157) (lf 40133852209157)) (lf 8264866511433774596240) (lf 46734143692805) (lf 7047274597)) (node (node (lf 14027071633) (lf 13423247432) (lf 14027071633) (lf 14027071633)) (lf 468396903785332744) (lf 778319) (lf 8523800663)) (node (node (lf 100615985504407) (lf 117661166649416) (lf 100615985504407) (lf 100615985504407)) (lf 11879702697) (lf 123709622509769) (lf 3350935)) (node (lf 121506572230805) (lf 35738356211759) (lf 140202833862875) (lf 3227987)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (lf 12819112095) (lf 140200686117039) (lf 123709890961617)) (node (node (lf 7379454313395251101828) (lf 10469629980) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 55528357404707) (lf 1646665) (lf 61030076833839)) (node (node (lf 1220629) (lf 126456051843126) (lf 1220629) (lf 1220629)) (lf 58827831861283) (lf 5704933395) (lf 2056379)) (node (node (lf 88520954929289) (lf 126458065109076) (lf 88520954929289) (lf 88520954929289)) (lf 30239992635415) (lf 6107586587) (lf 3326231))) (node (node (node (lf 2483200005) (lf 12885426183) (lf 2483200005) (lf 2483200005)) (lf 35736342732825) (lf 35738356162593) (lf 6913024035)) (node (node (lf 1187975) (lf 11274936360) (lf 1187975) (lf 1187975)) (lf 56628003282983) (lf 128107668906181) (lf 1908913)) (node (node (lf 86321931657349) (lf 109964048269376) (lf 86321931657349) (lf 86321931657349)) (lf 3288719399) (lf 50583239802900) (lf 572022031244836926)) (node (lf 50031738724379) (lf 1531963) (lf 53332555767885) (lf 3309873))) (node (node (node (lf 188423) (lf 1106020) (lf 188423) (lf 188423)) (lf 123708011454623) (lf 565315) (lf 4353927054535982596134)) (node (node (lf 3288604689) (lf 1695788) (lf 3288604689) (lf 3288604689)) (lf 127005875364007) (lf 1794255) (lf 2023651)) (node (node (lf 30238650343447) (lf 14362894422) (lf 30238650343447) (lf 30238650343447)) (lf 16040583343) (lf 531476438915268630) (lf 2105537)) (node (lf 18143888236565) (lf 35738222026781) (lf 53332690034775) (lf 3227975))) (node (node (node (lf 40134926016521) (lf 13892780056) (lf 40134926016521) (lf 40134926016521)) (lf 2617548835) (lf 55531042021381) (lf 7047274537)) (node (node (lf 1543675923) (lf 14362771542) (lf 1543675923) (lf 1543675923)) (lf 92919941079177) (lf 1827023) (lf 7986667575)) (node (node (lf 118208171532435) (lf 139651399532616) (lf 118208171532435) (lf 118208171532435)) (lf 11879653521) (lf 123709622493337) (lf 3326217)) (node (lf 990879889489084556) (lf 69823350956063) (lf 140202699612375) (lf 3195229)))) (node (node (node (node (lf 1335443) (lf 10469212167) (lf 1335443) (lf 1335443)) (lf 14966579355) (lf 140200551866551) (lf 141302345441441)) (node (node (lf 42334217805837) (lf 123155772080156) (lf 42334217805837) (lf 42334217805837)) (lf 55528357404677) (lf 44535120437257) (lf 13503584176538449985582)) (node (node (lf 46731190542357) (lf 13087752250) (lf 46731190542357) (lf 46731190542357)) (lf 26941055131685) (lf 14430150867) (lf 2105595)) (node (node (lf 119307817394325) (lf 126458199326806) (lf 119307817394325) (lf 119307817394325)) (lf 531458844581576726) (lf 16846135515) (lf 3277083))) (node (node (node (lf 9463472261) (lf 1597575) (lf 9463472261) (lf 9463472261)) (lf 53330676293661) (lf 35738289143840) (lf 57181383442500)) (node (node (lf 1433735) (lf 123156577386536) (lf 1433735) (lf 1433735)) (lf 88858040197222780681601030) (lf 8560226109437932765320) (lf 1007735)) (node (node (lf 117108257235077) (lf 117660629778496) (lf 117108257235077) (lf 117108257235077)) (lf 4228243495) (lf 121510599237781) (lf 9445881521099734106302)) (node (lf 10404369013426501148690) (lf 67624193450011) (lf 12839366271999406604316) (lf 3244349))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (lf 106113677893777) (lf 1614019) (lf 135805189808295)) (node (node (lf 9731940489) (lf 819244) (lf 9731940489) (lf 9731940489)) (lf 1384489) (lf 6241787981) (lf 1859795)) (node (node (lf 47832446984211) (lf 1597540) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622121) (lf 8191327264458147414166) (lf 3195139)) (node (lf 51131384602653) (lf 1423172670715281436) (lf 53332690001951) (lf 3195211))) (node (node (node (lf 79791760605864921497911300) (lf 10201366552) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 2886000675) (lf 117111478853765) (lf 57731139051561)) (node (node (lf 1812127763) (lf 17047126142) (lf 1812127763) (lf 1812127763)) (lf 128104447385737) (lf 53331750395921) (lf 16577781975)) (node (node (lf 7895918115861830975622) (lf 14362992726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405331) (lf 1008925627905638552) (lf 3162383)) (node (lf 2214846487) (lf 69823216705583) (lf 9371950412022486253726) (lf 3162463))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 286725) (lf 286725)) (lf 6375596059) (lf 106115691405495) (lf 53332555735073)) (node (node (lf 110512261111941) (lf 12080873500) (lf 110512261111941) (lf 110512261111941)) (lf 15235063971) (lf 98530627489893313900199942) (lf 15638012073)) (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (lf 1044931881915957384) (lf 123709085524113) (lf 8523833451)) (node (node (lf 17593863946260) (lf 15435874383) (lf 17593863946260) (lf 17593863946260)) (lf 1482900) (lf 6376104027) (lf 3326223))) (node (node (node (lf 872488965) (lf 1105964) (lf 872488965) (lf 872488965)) (lf 18144022470681) (lf 7084410014100092207262) (lf 9445746397715736690848)) (node (node (lf 253969) (lf 12080971816) (lf 253969) (lf 253969)) (lf 92370051022980) (lf 468418346611163144) (lf 1144045712428351662)) (node (node (lf 10182981046450943836164) (lf 117660227125306) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 33538124849165) (lf 8043744303020015894674) (lf 69827243663455)) (node (node (lf 972865490711134356) (lf 15435874404) (lf 972865490711134356) (lf 972865490711134356)) (lf 135801968320663) (lf 14698569883) (lf 3211559))) (node (node (node (lf 11074117765) (lf 14227767303) (lf 11074117765) (lf 11074117765)) (lf 87045020344130017658339344) (lf 106115624206496) (lf 1892455)) (node (node (lf 1187857) (lf 12214255660) (lf 1187857) (lf 1187857)) (lf 100616656707747) (lf 630851) (lf 1007699)) (node (node (lf 117110136283269) (lf 13423370312) (lf 117110136283269) (lf 117110136283269)) (lf 12819243183) (lf 990910679573102740) (lf 2105599)) (node (lf 102815008776339) (lf 4501284809600976371738) (lf 14832853149) (lf 3244351))) (node (node (node (lf 22541129293829) (lf 100065759117336) (lf 22541129293829) (lf 22541129293829)) (lf 123708011454617) (lf 46734412161093) (lf 9076870068535266164902)) (node (node (lf 11879456905) (lf 12886376512) (lf 11879456905) (lf 11879456905)) (lf 57727649128457) (lf 1695823) (lf 974935)) (node (node (lf 87421443301523) (lf 13422420040) (lf 87421443301523) (lf 87421443301523)) (lf 11215841098488869093392) (lf 123709622509781) (lf 3285391)) (node (lf 3394471143134332141580) (lf 35738356244527) (lf 105785658228184424664121374) (lf 3211601)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3468267126628559306774) (lf 106115691372719) (lf 53332622835744)) (node (node (lf 110512261243017) (lf 10469531676) (lf 110512261243017) (lf 110512261243017)) (lf 1351717) (lf 7896134315035445444742) (lf 549499634860179498)) (node (node (lf 14161207443) (lf 117659958689846) (lf 14161207443) (lf 14161207443)) (lf 32438613270563) (lf 1728595) (lf 8255135803)) (node (node (lf 88520954929301) (lf 117661971955796) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 6376087635) (lf 3211543))) (node (node (node (lf 1409392645) (lf 12214919222) (lf 1409392645) (lf 1409392645)) (lf 53328528793625) (lf 1581121) (lf 7181475939)) (node (node (lf 647199) (lf 11274838056) (lf 647199) (lf 647199)) (lf 30239321546787) (lf 119311039013063) (lf 1958065)) (node (node (lf 99516339626131) (lf 139650460008506) (lf 99516339626131) (lf 99516339626131)) (lf 270240719472721932) (lf 46734814781461) (lf 572024230805094462)) (node (lf 1269787) (lf 135252212498582) (lf 53332555817045) (lf 3309867))) (node (node (node (lf 13221798021) (lf 15033171975) (lf 13221798021) (lf 13221798021)) (lf 123705863954589) (lf 1153027620231053472) (lf 61029808365607)) (node (node (lf 2214731785) (lf 1597484) (lf 2214731785) (lf 2214731785)) (lf 127005875314855) (lf 876611) (lf 679987)) (node (node (lf 17044108140563) (lf 14227767363) (lf 17044108140563) (lf 17044108140563)) (lf 16040452267) (lf 531476438915366982) (lf 17249067201)) (node (lf 981886983952629915) (lf 137451504222362) (lf 14832803997) (lf 3195205))) (node (node (node (lf 40134925950981) (lf 13087473688) (lf 40134925950981) (lf 40134925950981)) (lf 8265006124671624773776) (lf 55530236715013) (lf 57731273498697)) (node (node (lf 14027202705) (lf 1474639) (lf 14027202705) (lf 14027202705)) (lf 468400752277372936) (lf 909391) (lf 8523800631)) (node (node (lf 118208171548823) (lf 123158724870216) (lf 118208171548823) (lf 118208171548823)) (lf 12953460911) (lf 123709622509721) (lf 3178761)) (node (lf 121506840682645) (lf 35738356211743) (lf 140202833862871) (lf 3277139)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 14966595743) (lf 140200686117023) (lf 123709890961569)) (node (node (lf 1155085) (lf 13892812828) (lf 1155085) (lf 1155085)) (lf 24741763391493) (lf 44535120453701) (lf 69826438324271)) (node (node (lf 46730922074131) (lf 139650191573046) (lf 46730922074131) (lf 46730922074131)) (lf 10994736881380318609451) (lf 6107619411) (lf 17114816731)) (node (node (lf 119307817394327) (lf 139652204838996) (lf 119307817394327) (lf 119307817394327)) (lf 34638307581975) (lf 4501428942933745877018) (lf 3162395))) (node (node (node (lf 4630683653) (lf 12886007872) (lf 4630683653) (lf 4630683653)) (lf 53328528777241) (lf 35738221944865) (lf 7181459491)) (node (node (lf 1302673) (lf 13892911144) (lf 1302673) (lf 1302673)) (lf 56628540153895) (lf 119310502109321) (lf 2105521)) (node (node (lf 99516339658901) (lf 12885549120) (lf 99516339658901) (lf 99516339658901)) (lf 4228259887) (lf 46734747664404) (lf 141304358756543)) (node (lf 10404368998033204142098) (lf 34638710399019) (lf 53332555767837) (lf 3309875))) (node (node (node (lf 319495) (lf 15435874311) (lf 319495) (lf 319495)) (lf 88521223381137) (lf 581699) (lf 4353900032388126785574)) (node (node (lf 5436088337) (lf 14227767340) (lf 5436088337) (lf 5436088337)) (lf 6715398561535624495238) (lf 1794243) (lf 2023635)) (node (node (lf 47830836387863) (lf 15033172035) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 4353854987594686316566) (lf 17248821441)) (node (lf 33537319477269) (lf 33539064438813) (lf 69825498701915) (lf 3293511))) (node (node (node (lf 40134926082057) (lf 116558433779736) (lf 40134926082057) (lf 40134926082057)) (lf 2885984291) (lf 97926090784102505085681668) (lf 57731273269289)) (node (node (lf 1812111379) (lf 15033860192) (lf 1812111379) (lf 1812111379)) (lf 128104447402149) (lf 1958095) (lf 17114783975)) (node (node (lf 118209782145171) (lf 14227767375) (lf 118209782145171) (lf 118209782145171)) (lf 12953460881) (lf 119311307448473) (lf 3178765)) (node (lf 990878240020267148) (lf 34638576148527) (lf 8265145767599913156766) (lf 3244381)))) (node (node (node (node (lf 1597587) (lf 10470088732) (lf 1597587) (lf 1597587)) (lf 12819095703) (lf 140200551866543) (lf 141302345375905)) (node (node (lf 9887797112474236461060) (lf 10469802012) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10773096719422698307588) (lf 57729796874249) (lf 17114718439)) (node (node (lf 46730922074117) (lf 109963645616186) (lf 46730922074117) (lf 46730922074117)) (lf 33538393350187) (lf 14698586323) (lf 2056413)) (node (node (lf 119307280490633) (lf 139652339056726) (lf 119307280490633) (lf 119307280490633)) (lf 531454995955236886) (lf 14832853147) (lf 3326235))) (node (node (node (lf 10000343173) (lf 13422878792) (lf 10000343173) (lf 10000343173)) (lf 35736342700049) (lf 292768064666468384) (lf 57181383442468)) (node (node (lf 1433759) (lf 11275108392) (lf 1433759) (lf 1433759)) (lf 88859811084653856798556166) (lf 8560262138234951729288) (lf 974947)) (node (node (lf 117110136316053) (lf 123158187999296) (lf 117110136316053) (lf 117110136316053)) (lf 7449468967) (lf 990910679573217476) (lf 9445881521099733975230)) (node (lf 87421711769747) (lf 4501284810151336230954) (lf 12839352759550854397980) (lf 3277117))) (node (node (node (lf 1368199) (lf 85772107743256) (lf 1368199) (lf 1368199)) (lf 123705863938193) (lf 1630403) (lf 9076870068535266394310)) (node (node (lf 10805715085) (lf 15435874348) (lf 10805715085) (lf 10805715085)) (lf 26940786663461) (lf 5436448781) (lf 137455464104146)) (node (node (lf 47832447049751) (lf 15435874371) (lf 47832447049751) (lf 47832447049751)) (lf 35737416605737) (lf 9076798002144061571222) (lf 3219847)) (node (lf 51131384569877) (lf 1423171021246398492) (lf 69825498701855) (lf 3244363))) (node (node (node (lf 84122371432581) (lf 126454038577176) (lf 84122371432581) (lf 84122371432581)) (lf 3422871587) (lf 109964384813188) (lf 7047028777)) (node (node (lf 3422740499) (lf 102266795671606) (lf 3422740499) (lf 3422740499)) (lf 792726454291169416) (lf 53331750363153) (lf 16577781943)) (node (node (lf 7896026205551422750854) (lf 15033172047) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959840803) (lf 977398781112287384) (lf 3211535)) (node (lf 4228128799) (lf 69823216705567) (lf 1843297) (lf 3211615))))) (node (node (node (node (node (lf 286727) (lf 3211631) (lf 286727) (lf 286727)) (lf 4228112407) (lf 106115691405487) (lf 53332622934096)) (node (node (lf 92919001391241) (lf 100066027552796) (lf 92919001391241) (lf 92919001391241)) (lf 11476983971) (lf 98531217785703672605851654) (lf 7449960547)) (node (node (lf 10403094675) (lf 12214460470) (lf 10403094675) (lf 10403094675)) (lf 1044931881915941000) (lf 14027399313) (lf 8523833435)) (node (node (lf 13745371906056) (lf 15436734566) (lf 13745371906056) (lf 13745371906056)) (lf 12148048020) (lf 6241869907) (lf 3195157))) (node (node (node (lf 1409359877) (lf 1474567) (lf 1409359877) (lf 1409359877)) (lf 35736342749213) (lf 9371810785588751483038) (lf 9445746396616225063072)) (node (node (lf 385041) (lf 100066832859176) (lf 385041) (lf 385041)) (lf 98967120789636) (lf 468418346611146760) (lf 1958121)) (node (node (lf 86321931657363) (lf 123157785346106) (lf 86321931657363) (lf 86321931657363)) (lf 270242368941539364) (lf 1744981) (lf 69827243663423)) (node (node (lf 972861642219094152) (lf 17046683748) (lf 972861642219094152) (lf 972861642219094152)) (lf 104465886920854) (lf 16846119067) (lf 3227943))) (node (node (node (lf 13221601413) (lf 14228185172) (lf 13221601413) (lf 13221601413)) (lf 87046200935750735069642768) (lf 140750441922736) (lf 61029942616103)) (node (node (lf 1140957193) (lf 12482723884) (lf 1140957193) (lf 1140957193)) (lf 127004935774371) (lf 876621) (lf 1007667)) (node (node (lf 7822122132367603810436) (lf 1695811) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040468655) (lf 1761367) (lf 17249067233)) (node (lf 120409073868947) (lf 104466155389082) (lf 15101305045) (lf 3277119))) (node (node (node (lf 40133315338245) (lf 102264782405656) (lf 40133315338245) (lf 40133315338245)) (lf 123708011454609) (lf 55530505183301) (lf 9076870067985174806694)) (node (node (lf 14026940553) (lf 1474627) (lf 14026940553) (lf 14026940553)) (lf 216195324652584968) (lf 663631) (lf 974903)) (node (node (lf 100615582834835) (lf 13893173320) (lf 100615582834835) (lf 100615582834835)) (lf 11215908654132681342992) (lf 119311441764553) (lf 3293443)) (node (lf 3394471141484863324172) (lf 35738356244511) (lf 105785658223678075989245982) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (lf 10805829787) (lf 106115691372703) (lf 53332488618016)) (node (node (lf 6198790635083801870468) (lf 13087506460) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 24741763391523) (lf 8486430125394151096454) (lf 1957999)) (node (node (lf 14161240211) (lf 123157516910646) (lf 14161240211) (lf 14161240211)) (lf 58826892337187) (lf 5839167571) (lf 2089211)) (node (node (lf 84122774184073) (lf 123159530176596) (lf 84122774184073) (lf 84122774184073)) (lf 34638307680295) (lf 8255168603) (lf 3227927))) (node (node (node (lf 2483134469) (lf 12482723847) (lf 2483134469) (lf 2483134469)) (lf 53330676293663) (lf 35738356260913) (lf 6778806307)) (node (node (lf 647215) (lf 13087604776) (lf 647215) (lf 647215)) (lf 56627600613411) (lf 128107668906183) (lf 17248936145)) (node (node (lf 117108525670547) (lf 12885450816) (lf 117108525670547) (lf 117108525670547)) (lf 270242368941490188) (lf 51132995510293) (lf 572024230804963390)) (node (lf 32437673631771) (lf 1107989974220062870) (lf 53332555816989) (lf 3178801))) (node (node (node (lf 1105927) (lf 15033491552) (lf 1105927) (lf 1105927)) (lf 106113677910169) (lf 140750441808032) (lf 61029808136231)) (node (node (lf 3288473609) (lf 13422362668) (lf 3288473609) (lf 3288473609)) (lf 100617059360931) (lf 876635) (lf 549504032302579762)) (node (node (lf 30238247673875) (lf 14228676692) (lf 30238247673875) (lf 30238247673875)) (lf 12819226791) (lf 531476438915366934) (lf 141304358772929)) (node (lf 981886983952621714) (lf 1126004372998013082) (lf 1008927827197329564) (lf 3227973))) (node (node (node (lf 22541666230281) (lf 109961363914776) (lf 22541666230281) (lf 22541666230281)) (lf 8265006124671624741008) (lf 55531042086981) (lf 57731273498665)) (node (node (lf 7674638256168252833928) (lf 1695924) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 468400752277356552) (lf 1712335) (lf 7986798679)) (node (node (lf 118209782161559) (lf 13422592072) (lf 118209782161559) (lf 118209782161559)) (lf 106114751733905) (lf 119311441666201) (lf 3211529)) (node (lf 720662262378037388) (lf 69823350956087) (lf 123710025162911) (lf 3293523)))) (node (node (node (node (lf 1204359) (lf 10200743943) (lf 1204359) (lf 1204359)) (lf 10671579287) (lf 105015911309487) (lf 141302345441489)) (node (node (lf 24740957921293) (lf 116558702215196) (lf 24740957921293) (lf 24740957921293)) (lf 55528357437477) (lf 40136939708425) (lf 69826438291503)) (node (node (lf 46731190509587) (lf 105565599039546) (lf 46731190509587) (lf 46731190509587)) (lf 102816082649251) (lf 5839151123) (lf 17114816699)) (node (node (lf 119307280507017) (lf 123159664394326) (lf 119307280507017) (lf 119307280507017)) (lf 279253416822489110) (lf 14967087323) (lf 3195163))) (node (node (node (lf 4630814725) (lf 1597447) (lf 4630814725) (lf 4630814725)) (lf 35736342732817) (lf 292768064666468384) (lf 15504007331)) (node (node (lf 1433745) (lf 116559507521576) (lf 1433745) (lf 1433745)) (lf 56628540137507) (lf 8560262142083443769540) (lf 1712305)) (node (node (lf 117108525703317) (lf 13893107776) (lf 117108525703317) (lf 117108525703317)) (lf 7449485359) (lf 414377900465750036) (lf 140204310388927)) (node (lf 10404369013426501156891) (lf 33539064487979) (lf 53332555702301) (lf 3178813))) (node (node (node (lf 581639) (lf 15436144742) (lf 581639) (lf 581639)) (lf 106113677893785) (lf 680003) (lf 4353927054535982366758)) (node (node (lf 5436219409) (lf 14362001452) (lf 5436219409) (lf 5436219409)) (lf 8486285992611741450374) (lf 14631420098) (lf 2056419)) (node (node (lf 47832447000599) (lf 15033983072) (lf 47832447000599) (lf 47832447000599)) (lf 26941189365801) (lf 118211661586583) (lf 17248821441)) (node (lf 51129505521685) (lf 35738221912093) (lf 53332690034719) (lf 3342663))) (node (node (node (lf 79790579942186610048679940) (lf 117657945423896) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3422855203) (lf 97926681079912863791333380) (lf 7047258185)) (node (node (lf 3422724115) (lf 1474660) (lf 3422724115) (lf 3422724115)) (lf 97318121808009) (lf 1712209) (lf 17114783959)) (node (node (lf 118209782210711) (lf 14228774996) (lf 118209782210711) (lf 118209782210711)) (lf 3959873587) (lf 123709622395033) (lf 3195149)) (node (lf 990879889489035404) (lf 34638576148511) (lf 9371954918371161129118) (lf 3277149)))) (node (node (node (node (lf 1597603) (lf 11274616839) (lf 1597603) (lf 1597603)) (lf 14966579351) (lf 140200551866527) (lf 9445746397716005191888)) (node (node (lf 9887797121270329483268) (lf 126454307012636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 99517145063587) (lf 468418346611163204) (lf 16040911023)) (node (node (lf 46731190509573) (lf 12482895930) (lf 46731190509573) (lf 46731190509573)) (lf 33538124898341) (lf 14295916691) (lf 2105565)) (node (node (lf 119307817394313) (lf 15033204832) (lf 119307817394313) (lf 119307817394313)) (lf 531458844581478422) (lf 14967070931) (lf 3178785))) (node (node (node (lf 11074084997) (lf 1695751) (lf 11074084997) (lf 11074084997)) (lf 53328528744465) (lf 35738289045536) (lf 468429893160960036)) (node (node (lf 1695903) (lf 126455112319016) (lf 1695903) (lf 1695903)) (lf 88859811120685952419553286) (lf 8560262142083443769480) (lf 974931)) (node (node (lf 99516339626117) (lf 12885721152) (lf 99516339626117) (lf 99516339626117)) (lf 7449600047) (lf 990910679573217428) (lf 9445881521099197104318)) (node (lf 102815008792731) (lf 4501284810151336230938) (lf 15101305051) (lf 3309885))) (node (node (node (lf 1630343) (lf 92369177608216) (lf 1630343) (lf 1630343)) (lf 123708011454621) (lf 1728707) (lf 9076870068535266394278)) (node (node (lf 11879456909) (lf 17046683692) (lf 11879456909) (lf 11879456909)) (lf 22542605918217) (lf 6241755205) (lf 2023543)) (node (node (lf 84022336846697872777953286) (lf 15436636262) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 26941055115281) (lf 9076770979996205891734) (lf 3227907)) (node (lf 2213753419977885646860) (lf 1423172670715166748) (lf 69825364451415) (lf 3260747))) (node (node (node (lf 92918464454789) (lf 139648178307096) (lf 92918464454789) (lf 92918464454789)) (lf 3615787041520735256611) (lf 116561454579844) (lf 15638257865)) (node (node (lf 5570224147) (lf 105565330604086) (lf 5570224147) (lf 5570224147)) (lf 1044931881915957412) (lf 12396576851988690042896) (lf 16577650871)) (node (node (lf 1253401) (lf 15034081376) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 1008925627905540248) (lf 3244303)) (node (lf 6375612447) (lf 69823216672815) (lf 53332690051153) (lf 3244383))))))
set_option maxRecDepth 524288 in
private def p2225677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9a0cdc3d71185000603282c300c622940cd80c5000222dc01181ad1102217c09a85cd014207d2550c575026e068a4e1c70f0e410b0e0318aa1029606b4161819b10ba2064436800110ea050c51b89c307112a8e1c28383025a270a550c06714b6052c03082c31446000454fc94f108e26ba3cbc81d0ebb223c4d742c38586018c43145938b9609642c5c5030aee189a000c19b00c60294013802b0006000452981610f1a1d743cb81b50b26162c29b42c380ce23ac013802b05862a762ba8a5d8ade23c452988f285871a140a58061033603140118a7114ba0b0a54dc413082a030a54cc30505020c1a54bc40507552a5616480c2858720a444281a70352049c124802101860b0c544c36b060926ae1a580c283370194031819b10be019c458814b004e00ac03089ab1512289e5118a27149e22da4d5c065033626aa544c19b14df019445249ab9512228a0cdc0631356066c0678029004a29bc4304a9387ae2182548c6f908460eaa547c2cd06052a0e34e873a940b15dc2b78a83131d26ae03389ab140a2a3634288ea940b26ac0338a050d0a20f2502c14b00ce0314013802b00c2008c547894512ce28144b48a4f12da2a340d481a704a204a4061802113860b0c1b582fc951f1a144d54a8589de13c423f84b89357052c03380270056018401189ab1076017c414883d1446211c52a8a4f0aee213a4d5c14b00ce0314013802b00c2008c4d5894511d62a145028969151b019c013802b149e25b42b68a5312d52a164b389450352069c094813d0042270c4b48303149e0b0c542896c9517122c37d855e94df0f5c19749ab8336008c030802b004e00a4062814b135629bc4618a8987ae2a1e06780cd088129be5118a6f0aee291652289ae9507294c4cb4a6f944629bc0d481a7025229c44e1802106060b0c5418a8584a2030a541c021058e2a0c5278a3f13252a0e51f89a0948b253c52789569357052c06280270056018401188f7144629144c18991149e267c2bb81a9034e09444d580c306860c0a522c305060e2a0c1408577148a293c4cf4a83860a017418381a7025229c44e14a8187561b441e5419b80c200ac01380c500c6019c0cd886910de218c53fc685103221b453f8a0510e929fe439881914fe030c1b88a4f10f2094c3aa844e94ff0da4182834f149e21e43aa844694fb113c109844694f70b141d64a7985860bf253bc713079529d620886f90e7529164ad8a45132129ce0108a7188b6117425e4a6f929613bc278847f097529b620480c294d70b245304a69858a0e9a533c34514cb084c0614a6386d6030a530c40d074d297e1b482c90609297627784f1097d066e033819b14b7251441e89af11d529661b480c28337052c013802b00c2008c0cd88e506e21a14512c307060a0a04153419b8d0a066a4d6c29f0705066e4d6845b08ba24c425e875306e2113c0cd8384935b26b402e8a251069291e20583ca935b291c52489ad06e20c1a523c1ad0706291c4e14a578a3a14fa52ac47f0979294e287853494a3122c3314a4f8b6a14e2526c8150f2d292e0948384949323945118938948f04a4088850d0a69290e2ba8a42948b15d40108a438256069a520c685060528fe3158640947b253c0104a3b8a0612fa4d5c8f712b626aa51cc84712ee030a51bc51f022128d64a2883d138528ce48d8831004128c64a187471279289e45d8a270aee06a2517c93f04ca267a516c685144928ae2bb8a2984ca06a2513c8ab04ca22ea512c3710609288e09e8575034d28861b886b8943f086c0e54a1d8e22135a50dc35d119d28661fc872e942f02c4268877d102a1f6a50ac3a9075a08740bd45c98b9214fa509c5cd0e4128462e3853e941f0fbc21c4a0d8a36157a505c131070928262da8a078476182a502c383070a04c44e14a038e261b72500c217021605e24ffc5d90c1527f615a865293f7146c2ac49f98256147c29f49f784c6030a4fac371049e11324f9c0b100f61dec409876c93e3050c1c449ef8de2194c365839c8f0b1f5c3b5c0b10ed61e124ecc1650221275e12982670185273e120843a938f142431149b7939e271c37c8737120a1ab44678967128a111c49984d712ce251439089b713ae1674448896d07960f5c11d843b07c624724e3c9d9139e1cf43908967128a26dc44889c7119e0f5c1ea8933081624724e3c94512ce275c4b689b711221a744b886a1107a1a9c35688cf12de27b449984150822030c4f488b1089e038c4e349ed87c227ae11d843a93d318ac4f3c2970c79279601082d7020a0eb24f1c01100360a924f0c2850c71277e0f481e3013206c40d789dd801a02c43ad88150ef91d86006875f8ec21d7a4edc5210ac527664e7869d13a225c24ebc5bf09ad273e39c86f512e2273c4e8c66b12dd273e39c86f512e21bdc36a89cf13a1275605a80b7084927464b58967128a25bc26b862b0c7a18ec146846311d627444b4850f0e4216ac29989d382260e224e8c5c10a7a150c09e857e939f259c4a289cd89ae272e2df872093930034268875f10221f724e3c305060e0a0416c49c584ba093406149c3853e0a8401049c18d020b3418249bf923a24a449184690a6126f6141831893771bcc4dcc1570aa126de2e284d6936b05742ed83ed1367153c366839a936316bc2e9860a935f0e0c4d6c385135704a409c829f0041) (ReplayFast.packedGroup 6 0x1a643ed8815100d1ec63d8880b0f412ea604387410356010c0514ba78dfe05dc1d5459b8b36165c39e4ba580b6017442d86f907612e8e33c893e974305bc2ad4b6392422d8a5cfc40b0e7d2e762f085df142d2e6e29685308f3f1e7c0584b998c0e12542a64b97909617442ad4b958226068a5c9c68f0ccd091605882450f3f1dec409879e8ac302dc05a842a8ab7156c36a856097231b242994b8f8df6122c2b04b8d80c2068a3e3c4030f8e02c23c0c80b0f012e2e2a5865496171b845854b898b3616741e54b7596ea135a23fc45b08fd2e1e33f869d0d712e1603084be9707143c298452d8d9214b431f4b8182d2157254ac3ab075205ac54a4b7f82ce06825bec5990b2e1562576c6e115d92dee0a5854e96f3103c20680c296ef13d42798909116a261c39f83e115b92dce5b9867d0ce222fa5bac45b08ba12da5b9c8b10ce625c252cc36f14b12dc61d082fc96df108421180c296db05bc0d44741810e03ba39fc7410da21cfa5b5c4f509de1ae25b4c6c50a612d9e2408b658a1e15425b1c83101852d860e081f096bf0dcc045830496bb14542e9854c8f9f20443e74b5b86660e625acc08d06091dc6408877096af1bd434e865c96ab1b6422f87210b32135a5a9c55f0ac214842fb4b5181c600f40cc808e969f038c01e819901212d361f1843a9697150c2a2851b0afd2d264508b4787ae237a3f0c7e109a10f3e18c83ce968b0ddc1f18b2496871b5429e4b418ace2ae259fc5cd0a7d27364b1898b13992cf628d85670a7d2cee1ae88de967317042d44a65875a0eac1a78a64966f0f4446f4b35874e0bcc1c34b338db6199a598c6d107512cbe04684bc965b18c431989c896571b142994b2982a6053c4ee4b0788d22c1a157c2af0ca92c9e1628a14964b055c379839a9647120c32a4b21846a183a3bec77d01612c7e1ae8440963b04f41c24b1b82860e1258cc4ff01621f8c409877a962f08ec2204b1585e22c52589cb130a652c56227844704260d3c21549e58da2006c08289e5075a0d3c1d54b138d9218f2588c50f0a652c3e08d8af0961b05d41d64b0987a62c22585c6e712291f763ee84d0961308cc21d4b078c5618ea582c6d90da22c0e0b7855e960318040c24aff85560ba257ec24103092bee2da8af495f318fc364853495ef11a45294af588d214e2579c3e107512bc611a8aef80ea062a576c6e313512bae0b783aa95d3064c17e4a1d8e1e258c4c58a1c95cf0b141d44ae5852a0bba3efc3d108711d9626887650fbd0fd615883f507312b8e03a818695c3052c0c249f784a227da56fc16f07592b7637882b507312b6e0ab899c95b3014c02a839c95af19bc15a82e895ab0ad433a82ea9597170456542a9880a0f2a151c2a300260aa2569c10715a316740e54acf84c20dbc22647c78f02202c3e34acd81d2030a565c51d0a852b26111843a958f147429e4ab7810611ec25e4a838e1e2a0a558c74b0d3a1c3c39c4aab8a06187a44ac895111e135a553c37506da030a3ecc50701850d1e074834701851d663ac87d909a12a8e0b7848b0abd2a86315863c953b20543ad4a9389221a0c2464a8784320722542c48b15161b6c3314a7f819e033421f4a5d8d0e18ea10dc21b0b4617da513c50f0a9d1cce25180d1093d1cc639986bb0e611d7638483bc80cf1b04363872e80cb1d444c740638dda0fe41cd400180ca1d7452e806310be252c52e806500c61d7442f80671162052c013802b00c22204000842d144d0006032875d110200044554a6f87ae228a000c0650eba00040668027004a228c1eb81de94bb1d7453749af837e10641e5475d80c61d74030802b004e031403389af10d22064436886f14ba2a8c53f885c94bb018c3ae8862948b1bfc1d54a238916158a4d7c0630eba218c543881910da2a8c4d74a058ea21c824d7ca9310b91e5e3ed84d08ebb052c03380270056018452e87970eba04d40d08257129f24c441a89ae8ebb296c511875d103a20d44238a4f1456213a3aeca23129e288c5228a05149e1d72522caab135d1e5e0338a5b14ba052c013802b00c2288c3cb8135034e15bc55b8135034e15bc5118a45129f253c4d74a45935e294c4a9494b826a0e123cbc06102962974511802700561e5c2bb894b148a1d724a5c81d108e293c427491b8df20eaa3cbc0610296297451180c50046252c3cb891b103a0f5c412491b8eba069c09481a907a626bc26a891b0e262ab40e589aa8f2f297455887969297252c5424a5d80ce23ac0a58027005601845538a9d11ca095c5508a5d03512b1620e841f01852b0e3a38ac18bda1bdc39e4aa987f2250a54ec02700562a74553802300c2031406680cf02962b0447188e9105223bc3898ac503462b0c5544ac58e2623a441488ef049226ac06181c100420c5c1e48ac387c210fa554caa9079606fc0614ac1950e2afe1e888c2957b0f8453b4abb826e2ae62e6851b0a7d2ade4238a5310952ad60df841915012aae3428a70954f22140118061004a00ac01380c5019a052c0008aab11d223bc41488e511862ad43898a9d0352069c12789ab0186041c2038aa6956b238c1ea81de94db101c5364ab38ea6111a558c025004e033400081de955f17643974aad841e26aa555caab110926ae1e583cd042626aa555c19b03bd2aa60938aa780420c5c1e44aa588360eaa161c2c9082e)) (q (ReplayFast.packedGroup 6 0x10fc034835b0f021e440b1800906fe144c07d8c5b0d9e18ac5ed4c4f989e1d6a62fc753127d317628885ad0baa165213ac37d051e09d41ef83c2953b143c2898a9d02c51d7e2c8875e87fb1c2410483fc98b71dec3be87cb0eb6144c299853509be11da62cc1fd03fe1cba3afc0fb0ebd315e27684eb0e55315622b84590d9d313e1be8c4e98a71c242ee83fc98a31d4c4724c4f852218bc29686ce989b1d4446c4c4b8ea62322624c7210e22310e45a8c4297270aac5c94c4787a2228a622c3e90e5d310e00a801f003a1fea620c2dd0c7d30fe2078aa6987b1e9c1604c3b8a2216b429943fd87fa1cba61cc63d05d218a4155865e926300544984c3787d22c2261ac9a1186730c44cd4bdf926e2f7a618c50f183130be0298051030d30b6243854c98570fc41f98766985313fc3ac87e2984f24845e54c258e120fa46014c2393ce230a5f0c8ef17c13086082817a983f0904119889a983b242400f8015003a223a60dc34f05020b5a60cc11b182f16d42994c15869e0b5a609c709180530464cc829711ad303e601890c981b11a431f4c0b8ed230262d68c078b661f82602c4fd09f22fca601c6eb155d30063b387d3090d2ffe3788bfd856a19bc5fc4bfb856a2fe6315865497ef19ec5fac46915f12f2e00a8bca97e717542ee8a1697e301bc11f818a97df2ccc2b14bed831606140378b2897d70c34319827e8207144c0a7810297d30d7c04b832e97ab234c00a8bd497cf00744054be58a2614ca5f1c8ef0e421c445f0c01f003a005441b4bdf803e007400a884697bb16cc3074bdb8e121cb41e283390d162f66058880d0d312f5e096838497ab007400f87f297a71b6c2ac47df86ba1f7a5e8c3f90dda0ddc0318bcf978e0e625e6c01f003a21b25e5c01f003a28ca498c01f12612f1e1588bc6979317443054bc7855a2ca25e2c2ad051e0baa3c2c4e90f0a12225e1cbc111060f444444bc187a60f5c4634bbf852e0bba5dbc6ed07312dd64cf867911752ce610b810b02f92a4e36c853e94e325544be884d13b9291e22887ed13b90596095816702ca06841618087018528f638c85a893cb156c2ae86fb091d258e044850701dd257e3708aed05a2200a4a2c719128a0f2a03fc07f01dd256e38b8a4692af18b436749538baa17643f087650efe1da44a4c62f0d9d059628f8165038a0442330c6610da619924a2c1c709a924c600e881c9207116c2a148e9802e2792466c0b914e122be3798bb68043213c010486d903221b2447c82d115d211e41a888e906f20a441b481d908e28f240ac84b1029204e42b881290232074408480b90a6202a401c85b10051fee41087fa8fe720943f947ef907a1fba421c711167120ee2788a9289af210c26b47ed90821fb23e4c04f0f91117602f845c88a320e4228449189e21242246c4f10919123e278848e891313a4244448789d2121a242c4e90909122622a8488890f1154243448588aa121226bc83b09ad007e00f84d6802b005426b401d803a135a010c957004121b64368020915f240c010488f9262008241bc8e9004120564a980209027257c0104811911e0082405c95b0041200e4b180208ff722bc01047f3919a00823f7c94500411fb64a480208f9320dc01044d589aa008222ec45d00411146228802088bf117c010445b88b60082230c46100411da63e487688f831f243e047ab8f921eaa3cec7c90f391e4e3e487928ef31f243bc47738f921dca28cc8030a3102c640180b0801b200c00647d590061f523b1c80b0ec51e0e40887828f4f20443d3478f90221e3a3c4c8110f111f4e40887d28f2f20543cb475b902a1d6a3f5c8150fe51f3640a87cc8f7320543dc4787902a1e1a3bbc8150eed1dee409877a8f2b204c3ca47b590261fea28cc7ef0a311e0e3f585188eff1fb428c43818f6a0e02058c78301611dee3bd80b08ecf1dfc058400d8ece00323b1c76300191da63b4800c93bf0f544ef4b2d96d62dd24f2c01d13c92ca60298b28936b1bcc4da44d189da1342556c459165929c605f8aac94ab29c452a4bbd8cde27a24f9c05113e52a1637d8a8496bf1a145af4bb184ca2ec259cc51d16712ade2ba8ab696a319ac5504a9388ba2a4a031c37700c50b0602a82c08577015415d415f80a6057a15ec05505790afe02a82be8a33115c28c469b89da1a6a27fc4e709fd11de22984768d3313b434c45e789d6179a2f1c4eb0bc5179627585e488f3114c23c447588a611d203dc05100f501e6028807880ef014403b448980ae1222243c057090d121602b84848a03139c280416380a6058a0b0c05302c10d1e27a834681270164049408f80b2023a048c0590121142e277850a82f7016c0bd417d80b605f20bcc05b02f10b5e02e82d685ab017416a42d980ba0b622fbc4f30bed149622f852488fb116c23e49e188c2278231cc4610c7117ee27985fa8beb13cc2fa45f989e617e2248c45d0921123622e848c8d4b13d4352448f88ba123a1a6c34d06312d3e02c8b4e95a701645a841eb83d62b4a10dc4f30435280602d8a00977718ac3294bb98df6122c32e4bb78a1e055c2a74b2f89162cba5dac7910f031e040584bb382c22a760068a9d0f192ec63ab858a8eb71d6c0064baf856a0baa533c469093d03a60748a66975b1b2c31e4bab82ea0eaa3edc5030ad6187a3afc1b5001a1d7c3cc44d189a2) (ReplayFast.packedGroup 6 0x31263a98c48988f025462388a8992f0f8421d4c958a421b72623cc4910be1d4c3a88745115622ec460824107d2311c21d4a238df6288a61fc44f187e1122572cc930ec201a45724c93851e0ab41744c9187322f1c1cd4c8d867a0bb2498c3f70735053608a814d0309025604a89311919323e2e8872e991b06cc645c7110e4131b633c89909263248c3a2899511aa0c4c3a98938836725dc4984095812a06cc5e6c72112931c444398015179906ce04a81b312421c843888bca836732140d9867912912fa63888bde92931c84296c7110ef106ce37081b3023a04543848c5717ce209c47388f717c2230c2c182970c8614b431e846f08d218b44a44be782260e12160c35f05dd08c60378231031506ce3708c7b185e31b43848c570e421c443bc82c103662f5414b83d517ee2be45a8863d17d211bc23986cb0d9218b43cb89490efa06c41fd8bda85831c84388877905822f523bcc983003e00545f342c18dc231ec6178c6d0e12315c14b8af916a218f423784730d9218bc31685330ef230b4395872f07f20fec34c8809101e1e9c3b582c106be0ba23bccc2f0b5a2fc43cb87e10efa1de41ab830b013a0ca2644c6e5144d321e33c88f6990b28743904c83848211021efc6e711c1025604a83df0ea6245a640c40107fe1df25d1c2910c790f96096813f14650f7e471886717460f7c089811b022a047444481f718fe044c1c58867008a0a3448f8919105e028446382a5018a0d7413883e50ec230aa1efc751124e0f7c63fc67912510f7e1208c6b07be31f61ae88c687bf30ec48f882f087e0fc41f9877d123e24644638929052e2be423783df0c7931ae037823d03152e8e3a2892c812b02545d1875310d12f36439871117992e8e5d18c5f86262182626c3d313d530b663185330b771fc42dd4ba38e8a21fa238c2e900520bb213ac12d027e21b204acc6b04ea02546308753189a0c4c23843e585de060c21f431387d21f7a04ac11306261b846298c2d012a01bc5d183e50cf2317a5d1c35f18950f9617783b5851a0e2a04ac75317460474370870918ae1d4c4198115076a02521dbc3370e590ed6497883311920d5c1f2893e812b046c089888b03e206b40fb809507160a34370870918ae2324194832f127e0edc1da8b5117b531d62d6860a985b1b843848c5718a6045408d83e9048230943978c67087e1f7c2ea835b189e1df43c08a4d0f2206d4616867305ca2f6c0c4837702c530b63848c57023a04546164c6f8c661952627c05300a20622616c8cb1046236c1f2cc4f0ef90c4e638824107ca11041ae8c2c84eb09d41898bf118c10c4e1898c6098cb1d243aa89a298c31d143a889a28fcf136c26c853887cb0f446164313979e0c4c35e86bf0a6a1fc41f28c71045a301c3f34c2d8e8a237a3f3c3e7045a10fc577818b18ca0b8c172860d09fe1f9c31e87cf08ed2f3e3a2898887cb0c4c35f87f10dca30ec6388bcf07c9301e034818a979f1d1442c43e584822bbc1f2877b0f021f8c40084ff0bce18322cac45f08c21b72189cc3b18f630bc2ca80ad045a2bbc0c2818b040e08240a6820100d2183430585b309fe1f9c3f287610f2e0df4385831307891efe00687be92931f843ac87690f960df44a484768b2b31c4120859507cb0d6c1f2843e8b2b09043cc818b00d22bbc57e8c2f0b291e6627384eb0c1916561208c3b18f61dec3be87810ece1f2c3f188010f221e643f885950e161e5a3ccc6cd0a1e144c0b183e3179d165661d8c7b0a6a1fc43cb84ff08ee183431685e70d9e05441be876084eb1b843848c57185e31b463d827507d21cbc3968c671612318c2ca87950d2e1a543cc85e30ffa29343cb87f10d9a144c63747f18a66137c29a479998f6143c529853309be16ee3b287f70b751e56631877b0f021fc440085e30a1e294c29984df0b7516561f48c6718f631b4617870918ae0904630818b00d22f4213ac27517e2165213ac2750b2b1d4c238c751127909d63708c7b18da30bc3848c57187609d45778185031601a45e8847107f61cb460983390d2a16541e286cd06fa0dfc2998769180d165661d8c7b01f6058c3c68a4d0f2e06d42d98a4f09b2183a238cc7b0e12315c3be859518ae1d9c3e987810f2230ec23881630a1e17642a686cf0e56192c24344718efa31ec004851318b614d4367846f07bf18b43cb42758dc230ec63d8c6d185e1c2462b823504ea0fec397872d0c021a5c19c8695066e14e429986cd0a262f6c1de81b50f321e6c3ca87650f6e11c427083df0ec20a3c19442758dc230ec63d8c6d185e1c2462b877d0ece1f4c13a86cd06ee0df41bf85330a6a1d6c2d9860108d611cc3cb8c750e561a4461642758dc231b43848c57185e1e043c8877d149a1dec3db8235187631ec63e86c90a1e144c0da8c7f02c6061c034875b0ea62e8c13a863d127d31fe3848c5707f22b745ed4c7d987631ec62b85330d9e16cc30087970d0e1caa2cac37d06fe1d6a0d9c511036616c4631859498f7115c229853498d731ac3a288fa98f308ac1f3843a98ef1d444be4c75985e1dec3c087cb0f2211dc001806902c6061a639c35b07ca10e2638c7530e8a250a637c1b517b531b63848c5907fa0612635cc5118d30fa43ef88c298cf0d8c11e843e98cb08ac104818498c714442c2853298c30fa43848c570482309457e8aef0316))) (q (q (ReplayFast.packedGroup 6 0x71a583c66d160d36d637c8db49acf1bdc6b34b038dfe2c0a62ec70718b91e1602b878492bf257c58548cd816a2332586c6ff1619330e37f8dd098cb050c6614275826a09d2518cc65146112c602f84b09077017c41d449180be1242247c05f091d37964c580151bc937c62bb8cf29bdf0a1c16b4d5780de01a46ab4ded8b2e17ea606c62b0cda30326f5c113034d37a609c8de785420e1a59fc137167d342e0ab8d0a9bcb262c00f801d10053676315866d0c792516110859f0bed101e20389bd0799071e0e3801b002225146ce83cc9bc30dbc6c84ddb880a0ea26d7c6ff0215294637e8a5106de0da46f04a51859a1a0c52886d3059a1a0c6d7412f828204bc41b4d159bb634545bc4de387c2304a50acdb71429123602f848c9bc32de45d380c29bbf0b2420b83a89bbb14f429f804b020a11826edc44708920da41254dd982362bea6ebc637058e197a5fcc66d17f12c9e00d8b269bab0c443464dd388fa150a6e8c52302ea158a6e7c4fd0486183a6e6c4fd0c19372e3368b238c562c8a6e4c4fd094d371e233846d139137162ec8c030d8a15326e1c3ad043a0ea26e0c2210ac536fe35286b89b4f227409f8da69b7b147c1c48dbb853e0a8422f4db988fa15026dbc05b00ba0eb26dac2c908420ea26d9c2ff007e0c1265bccb70aa136c628384ba842f0b341d6410b8216085a6d7cd9b07520c140458b789b5b1ba41f886970e5936ae2da860a9b530a7c15088029b4f202c096889c9b4b16ac3904da388fe12ea6d0c47313e5367e29f853d0262116a6cec34b0631366e02c805d0609366620284469b2f1bb4640877d0bba1cba6cac4f509e61ce26c9c08d060d364604583069b1f09045774217842e05ea257c65f095e199a6c6c5651421362e2f587150e79362616883ac9b0f024c0d44d85834a00f40d44d8380260b5a020c04108fd039617f80e5060512c6258848c9b03120c37585d90ca21b0c3954d7f8dc20fbc3974a218ea6288269cc51b0aca34e26bec2d50dfa0b5a566c20f1599199637d8683091619926bdc50d0d8a323c2d44c958e2a1bdc64a49db89aa205422e805b0dee276a6bcc5350d9218ea5e5c921179516be2d785d50c1532d63168cb4875f0dbc1b48b79018605ac1d74d7782ce290a6bac16f0dfe15a45064d738ea611326b8c753159d1a8e37a86a29adf07540ee860e9ac716bc2ea8606950719e431e47d98e1e358c37a8a83154e104c3ec46a38d46104c39d4d6d82d606a26b5c1ab0422069a6aec3350c1e182c06b820b0ecd342616686fd075131fe3a286f51505092e12d824a962b0dc417f4831906224a433c88a9178634cc471483198fe22a4418892b0cd624a2418c9171a12238c1c182cd0596248441882f1125219dc48e8753162a1c3c3ec4d09922e238c1c187530cd234241c2811302520dc44338305089e01846ae4d3387060a7c699424b8496030a6b4c5030d711f665c38d630fb1352620886f90892111c6a4834688f300ac23c4d678bda35963a587389ac71a7437a873904421cea6b0c0d1019a18326afcadd056a1b2c3294d5d8446062a6adc4830aa5277615882ad13b935662f685590ab61b642918179043a1cf26abcce70ef92f2e2f98bca8b93050c2e44d55830e354e08a811d0eb532ce65981889aa3136450b4d4f826e15126a6c439088234141f58243142d352e1b182430881337e2e88cde9a9308441d54d4787e235161f98a169a8703cc0af4d418aba0eb41a78221084d34fe231863a9a7b1bf416883b09a771ac43904d398b8e33c269bc55f0ab2087c08281789a6b156c5a98221174d34ce1f283849a631dec3ba809c9a4f1c146934d2f8a1e1532696c067073134ae07e815e9a53146c29e4d278e0e285a67cc63f00c233e2692c14b0ab5348e2e0853e9a43055c59286cd0a9d347e24085529a3b1b3435f8c909a371c4468cc5c10e41345e120843e9a2b096c1b7844e9a2711a43214d11924217145e54ce586ba3392687c9210b7e2f2a4dfc50f0a4e26fa686c131028a28ca685c2350309338e2418ce29a130a8414f8a3299bf337c39c4d07829617444f24d0587da340e117843a829306a40d38255029134063ad87d1090933f61a48cfc99ff07041e54cfd850e0c62531c37314c533ee024814699f3118c25c4cf7813e1ddc3be4cf58fa61f72679c503098133c629e8cef8a7e33b6025847c99d701a408c818a99d31b1c396415182aa05444ee4ce786f20dec3ad4ce5852e2b5a671c67519c61b2c56e4ce38de20ad432a4ce18db2156266fc68f0ca1337637585d90e550d461a882d499b718ec364853099b3046c66bc23315dd33564418bd70fe5332644f813f1991334e0ba85231515334634386ce999f0fe46094ccd814207da654c97d1951332e4b6848b132d332644f812d1025331e31689e6998b07ec104860a998704fc096881c99830dfc65fc5130d9d32f619e833705d132ee19b84d0997318b431d43f586ee0fd2498c37702a624c265bc6c90ca932d63ee862f0ec132ce1ca82ec99630d6c1f88438995f11cc14c8af8995b0ddc56e4cab87f21cb234ac6950e5932a64268955142d329e208891a994b226c096813f0041328e03188de9943139c2758606993f115c229853095b32b644154c9d95de062c29c806908ed2e8e3178ba2993730bc63d8a16993326044ac8851142d) (ReplayFast.packedGroup 6 0x29d63a4870f14e93a0637186e5133539fe03084a29cfb0b240614bf58cee2fd273dc5230db939e600a801d003e205273bc01d002a007c0104e758cfa19e44b74e7389fe181a738c4d71cdf007400f845a9cdb08d40c54e6b803a007c00a88129cd31d2450946a38e9a122c34e867f0d45399e2838b2c9ccb1a746b34e6385a22852730c70f0e8a1c8272fc67f16ad397638b86dc9cb7007c3f74e598f0a128a72bc05b00be157a72ac6a101853526247855894eb352453a4e5380b601741d34e51943a284a727c98f0b96225a103c207031139361558e4b87c20e9a724c28105a9390e34e865e9c8309040c44e3f8a3a310a71cc8050bcd02fe05f8e389c6b02fc71a4a51817e294252cc0bf14b1384605f8e10959b02fc56643af817e0eba68ac0bf1a2934d605f8d34849702fc12547d9817e1f62531c0bf14c530fe05f8c3e802b02fc00a401d817e00720b2c0bf02c9007e05f801e96f302fc5bc40e9817e03a25b7c0bf16dd2b1605f8ac4953702fc54d4a95817e2a52532c0bf14c92d4e05f8b5296ab02fc5aa4aa7817e2a9a4fbc0bf13ed275e05f89d6935702fc4d54a6d817e29b2061c0bf0185271605f89c49c7b17145ef4e378b8a2f526ffc21b0ab937d605f8b89003a005426b85949b8f16fc44a4daf8a7a012c29f40e781ce03b41824d958b421b72221c443075535662908df49a73242c2e6888699f7182c26d860c97a717342e08894976f052c1d64b9f87a22dde1f1843895d7118c25d4ad3809a11f23d1c7690fad0a7600687a30539262e2318642880f101c1e5498783ba0754305403b83de00ec0494983875236bc1d3497f95a612e24bdc50d0a9d25de28f845e92cf1764504494782720e2a49bc223188d2486241854c9213052c2a948ef9aa61df2469c6d90ac522d60b383ac90e71bfc575483f87c6313238dcbd30ccd13d6121876a89e70ad41cb44f18eb6320468e44ef86ee2eda272c5490ca9134e348879682a30e0c67d8384817f22d405f898302a224dc469829713061ac433484f109ea0d745a8898705d2279c15586290cce1bd437e8d5882a3260c45a86b10cd202fc4a384e509a613bc2798bd5052e23bc38d898b13d2261c33f89671a2625dc41f8e371a72171c44a897b0c3e188c2b9822310e601d45df818919d62e8c1ab835f02a120fe14b89670dc2344c4bb86fd128e20fc27884f512fe331c4f386430c521b24233866705560ba4175835706be01d424b8bf310e615346ba897a91df260c14b866905b62424477898b1ab22e7c49089670cfe2dda490c9831a2624844bb4b9f8dce0a5c33484f109e613d44bf8b51130e19fc4f3864312ce18a436586c30d9211a43338b9f12ee0aac4bd839d0a36052c2b14d599316242437382970cd22ddc33f86fb12ce25ec4f386430d861b24234897712422e7c4bf49218b8e24825cfc5d91806153c2a68395092e0baa5bbc9e9130d23be6ca86f511dd2dae37b8d58924313bc279861f0c4615942b9822312f637fc43948ef92122e7c5bb837712411c6e27984f50e3522d605f88ef0ea6260c27784f50d720d5446982971c82260c33c88b491df02fc49b89830cf2234c14b835d16a2261c45acaff1b8d1c6e208873e818303cc1ce40bf916a38fc47787531c7a134c3bc87450e36262c37082ab017e0b3472140bf931624dc26980c1017e242421483ef07320ddc1e48c2691df38fc4778b6b05ea0e0a5b5cb6b05e20e0a723c79706b20d843be4e3f89a61de471f8e439c86261a6cac70f0e8a3652722c709077a10e418d8b509c8718ac33588ef1c560e0a71ec0c106320a0c71e4e4196a2261a71fc6811b8d38f61c188ee833b067401e808e973f13cc27a8b9e9c770dec0a7839c97df1bec5f74e398b8a007a71bc75504be172c3114e359b86377c06146c191ee19e4452439f840e06121cbc39f0d820e5a719c6fd05a20ea2636cc6d116d38c637588f29c5f143c4dc46bd8d961af41cc4c3d987a30aa716c0f313b938ae146863c9c531c4c5094dff82ae37fa607cc0f121d389e0f881f501ba02825dbc3f9176d38962e08c1c9c4704746574e21822a2f92642c5cb1909387e28685329c3b19dc70dc4691af107ce0e181f29c331d4c2244e178e5e0cfc3954e15847e01bc0c44e1381622032708c44f08920dd454d4e0f8dae1cf2706c71903860f2a705c753183a38263888e078b8a1c82702c5c518392e062918b8096c304a412c8b609c071e043c881629c03269c1f789109bff01d40c44dfd9b860ea4145834b084d1a8e37a86610cba1b5c31b8a750d460b526fdc0790ee61f5a3cfc79f048d37e60338adc977f19ec5df4df7838607d26fac1c31479315604381a092a731544a94c2d98f630b20b2c01702c92a7622b8a9c95471bfc5514103822a040a0e3c017038d363628d8d8c9be71c5c38a8c269bbb017402f86609b8f13c427a866092a713ac4a94c5b98f6316a3cac4eb0f2930b62758c2c9abb1e646ae4d5780a2355a6bdc4531b8d1afe35f8d7a980b13ac6024dc58dd637124d9c6f31365277602a89dc9a3b115c68e4d218de634826afc6f11abd05460298150973b13ac5ce4a478f92291a5f9c4eb17e5374636d8ddc8fb31d143ec4a9d80a62a7204ac2db012929966db8a64954715bc5514b2780322c9a5f5c37d17d5040e1bd810291d3004447441c78e32)) (q (ReplayFast.packedGroup 6 0x4f444b83d711a93d461ae88d69e9b2c5c1ae88d498373b5c01d8c1a93bf36b46e789de9837306c2a385d91dee3bcc6448e4b829617644a5838d02fe0e141c181290272282444f88111e3e0a047254c1b9296306c7a686ff11323d3e11d8b1f11ad3d364a58f451e96226477489249e9705bc1d683ab069e0b5c7a4c28107053d161c2838303223d1260dc94b070a0e0c0c88f470dfe0eb460d83aa9e8f22641eb88d69e8b0eb41408f069e871c847a0c5c51ced30561d68c15075537be1a48dee9d2b1c4c74a4f3f81aa091279ec43908760d8c3cf4f3b9ac20bba22bc45508ae25442ec854c9e73349c3674f379b9e182c303872f0e6208bc27c86971a4d3b5e47288f511f63b5c0b7814b007623e447985d90aa6322424188f10aea23aa79acf1511ad3b5e76b88f49a5732c46954f33819a1e7a74acf1b1d293b5e47d88a51dae3b9a797c89f09062242796c05300ae154a78fc4e908aa143c2ec8c030e621c1438386971e5e3cc276bcf1f1e5a229476b8f258b9a04dc3898f2507c23c9a792cef511e617646018dc50e621c143838f3104463c92798c4e9087e33ec794835b09061342792cf2503e13cb678f8f2d1e1e3b5e7988ed69e5f08bc1218f2e9e630c4c4714f2d9e3e15e4249803b071a05fc7968f1b07c2229479888f09e371c4c78d83ca9e633bcc77a88f3180637142ec850f0e0a1c1c274873119123ca411782431e5e1a5c47c4f2f9a4e1e043f887911a853cb64528713135e3c7c2bc849300763cac16b8e8b074e0f8477a88f31dfe17646018dc503421c1438384e904463ca2795c417074e0d241e44eff824e3bfa794c43f19f618341b18c289d1701647454f2787963c960e18be09e4732841f985d9162232243058d4304863c863c78c2a9e3f1bfc1d583e11e3e3c2c4524f1f8dfe0eb401d83ab069e0b5c6f78ed50e263c6c1e64f1d963e230a75ecebd1e37070c00f4f19989a238a785cf0b1e2f230c1eb88849e2317140f84e9587620f241a482d680771bf46db803b059a3a541d64f0d88c23b2e1a9865e80773b2c49e894300763c3449d8f111e271bf41d58d8907c23c1c60989169e1b1bf40b7856f075a36241698f0d1e0704a409c88469d973c0c01d8ecb07092dee5bd88d89e073c0c789803a9e2b17646444f139e123c460c883849e131bf41d58d8907c23c1c7844f0f917230944544f099e120e12786c3ab1e0e3b342134f0b887210ec1ae823b11053b3676683869e1304a409c8811189a28ca783cdb71e0b1c4c1c2812902721652781c94b00753c060a58c8896f70c4c4934af39276176416686fd15e500ee47a803b059a1bf447d8efd16f53bfe09988369dfb1bf40b7821696f723cc2ec8af395e61b145bd83ac976f17645db8c8895e70b3437e8af3180500ee01d88e49b9b08e46e647f98ff2203c2de84cf0d313bc60e18bde807700ec47a4d2b8faa110421d836318551f5611382370ecd1e4e3ea87a8807719141c6817f0076124c2b78575104e239c47688fb114a23cc47885d90a1e3bdc64484870fa21f5c3e987931a563bec11782431de232c46004efb8c1633ec2d687969a571c1466e8c030d0e0fcc69586ce963308ec2208cfb0c1a0d8c58c4ef987e6340a77bc5d91a5d30062748c009deb11546e289509de7014c02b8b65109133d62ec8c031b8a2e0c30387050e0e121c26c8cf49de3143c11784311a86300c61d87f11ddf1c143ee4eed86ba230a775c899184a2222774c3e9189900ee01d88a51dcf2214772c8c31dc70f5c1ae8b169dc316d457d8b9b022e047c14887609dbf1d9c615835b087d3b7658f88de991b0d7417444358bb2373c303860b09f210d41178431180637143988d270932323276bc8d7184a231a01dc8fb00763b5c47188f10ad23b6e61288f29daf00ec38989af11e215a42fc8ed717c13b6645b85690bf2310c76bc1c310853b5663488a48077149c2bc816f0076049c09988371b131bf46c44ed38dfa0eb43898db705a21652768c70911c531a663488e2973711a45cd8af49d9f11ac2984abf845e182a01dc5270af205bc01d41ef957e238a01dc6fd1b6e3aec1d683ab03420b4c16881ef084e02d410c803a83df106438980c300fa036c0f785949d9b02d410981a1007e024a765c6fd025204e40c88d8900413a566e18e949d9322e445b8ec792ce220275dc1951d753b1667e83c89d87049c099881c83df07040f74ec19d7e26bc0614ebf8dfa0b4c20b83b09d7b02fc0f84ebb84aa299275cc52302ea044410d8cc296770a3459d82ee9bff148c0ba8dff022137f61668637053e37f2747c6371d1d3ade01f804d09752ae60a18ab89cc7006c7314eb5826205142ca4e319c6223ea759c35d11b93ac60e081109d5f128c39980769ad335a474cc015003e3a62756c5bf18393aae2f98e769d5309540d14ea7859a0e9a252c78509493a962838b86952305ac54843af859a0eba6b4c7151ad13a8e38b8cfe9d43098412780c29d3f1c542f987389d3b08842124e9b8ad22aea74cc01d10d93a5e12a80c29d2b065c749ca631381353e2e68d4e9d23008c03c4e8f85a2198a746cdb716de2a52745c08901853a262e28de481d302046c281a701d2012417e4e8796be030a6b4c5f30e792aae2b585ed0e8e2aaa6b2c6851ad120ee3878d648cbf199c41d865e9d0b1a04741c69d0cc1) (ReplayFast.packedGroup 6 0x3d8a557c8a911721c241f48aae9ec700ec4718c251ec223ca795c38511e23d8438988f30bb2289c504814b110a069c0d280590492069c0d28f2b01c6030a7b0c6ff02de3d7e0d381a501c629927aec5d90a9d3c6678c88849e8b0f5c58f4ea981ae183274acbd3112d2e3617782231719024e38989af0dfe024c5a98e9500be3aa279bc50d0d8a323c2ae4ea98832105c0618e8b1d51360e5de88f698eb18ac47b4c1b8baa31d24efcb5111790ec65a888da832b07bc21d409382de1bfc2478b0316a6156c05e80b5049225140d183b11b06024a01dc1950076277c4a18c1b133a26a44d188fb1e6e15d44ca850f1e8a044c09a8c1711413d160ca88fb007626a41c3828d16a2269a79bc9730af219c409e8387051a2a844d34ec38d0a298c54c4a418d0a290260dc9a30dfe05bc2b4856f14f6265424788fb1836228450485d11986356e4018da9128d29065318304832b277c0ca8ec31482059c0c88eb9070d290676181950076277c6ad808d1e6e04a409c8eb900420b145204f37832a00ec76189a1070e0a345a8899e9d730a7c15080209ab7123c6ad86ff14f63ae476dc1291d8b04e40104eb99d72379c0104ec3832a23d26d5ca6305f9311621d843901a60d643cf49198eb61e9415d419593be065448c8c4502ce06441c38d81853e0a844234c45923200ec4a0819513be360449d85d9188a15d449c850f1b56044c09a8c17111536ae2ba8939011a17640d08223129636ac4454c45988a24ea6c0c03b13be1bfc2b4856f075624e4247893307c2306c44585b51ebe14c4234893e923306544ef89190296016c0b781670322360275dc29f0542202a6c0cd810aea39f478a8dc1070d39f66cd83869b830a7c150881c9b370a7c15088149b0315e41c3829f054220544a585d91d7524660ca8d8113be24646cd85d91b813936150847e9b830e144d68129027220526cdc57512960e144d6812902722044504881c9b03065448c8d5b963a15e24e8c9d112e219dc4d249d18ce2274248cc9df00761bfc2b4856f14f636dc1d5848f183624642e88563198636ec4a3845e92330f8448c872f0e123d14491491992321cbc3848f451255246639787310e1213b47a28889123a20bc48c85b51e6d306e09a8c1a832b06544724c45926619c424189638a9a1b14364872f1c9a195235ac08102663a5c0d0824901850e8e11d85d90906154c5ae854d1b8a1b1428b83f319ba057c348878d19f61e5a0cac3a313be00ec6c0814b00b605bc0b3816b032206540cb86b50aea26342ec854f0d8a1cbc1f0868514c60c1c1828a99074a207454a804512c51ad62bc8c450d6a37046a2cd4511f131166e08c451b361cbc1f4891d1ab624926cdc6c50e12153c49246b58b9a1c4c50981f10d6a1ac40e18015144936061d18d810aea23c26c0c3a31b02176473e88f29b0300ec47c83a31b3639f46a2c82711ce23b4475888511e6120c338823b1b021a4434b8dc516ba373467d8d449d77240c40885ab140d39f62b488f09b3700ec24783a313be39f42bc81371d2e366c743490388be240a6cdc2c30e26284c55a80c30d6a1ac46cd4e97810e09540d04e7d8dfe15a453d8ec3183518c61248e9687470e8c0a586310ade3c544794dc18bb223ca1d1c6310ade0e8c6d8cdb1047622126d8c8f30bb23aea1d1cdb11b820f841f488e307460e9a6e0c9df0c6202346e081a1024e04cc73e8685106e2a641aa81ef08713a1e76d88e29cfb277c318808d1b82068409981271b620b0c55a8e7d07471b441d18ec49cfb20dc00c8e869b8336c44ef8631011a09541248e7d07463bac3428dc09dd70b0c0618017001e006441b4db18c62277c01d8db09cfb394c73e83a69b83109c1a283049b6315bc248808d1b6e0eac1d682c5069e370447985d91eba06840898a091dd610640618a5308c61a146d84f5d8bb2088c75dcf5d0c15370675d8eff034118c6293803b13be370431881130af205bc37f83ab07c2123c4758f5f0a6614d42da846911393d7e28686c5191e158a7aec5b511093d6e3968dad0d222fca76bc6c30e4a194a318c9df0a4e15e40b786ff075a0b14155803b091e3ae46e08837010206841118a65018a23e447586710c6216d4583889c8c63182c30785d10baa177427c85630a1a14c424a84690caa195c318869719313706293857902de370409381330dfe0eb416288369b83149c2bc848f1835311649587091889306e0b786ff1b6e0eac1d68ebb1d720b141a781a10102021c22f8dc10185277e4ef8ed718363d2e58e89949837277c4d18ed71836350e4ce850f129622842da8be70a65306e01d8ed70dfe3d2a4efc9df1dae306c58e8938983700ec4ef893d1dae20cc4978935071a05fc4a5888b0b6a306c49d85d90a1e322430586070a6614c46628d430472074c26c878d0f2231743cb87810e0a385a60dc6ff02de15bc7a283ad0756123c1a784271d9a08840898e1f0ac5277e4ef88bb1dae252c1c2889b025204e40c8802111b20f5c1ae843907c23d241d349df98363b5c4ef8f59963a22da4efcc1b1dae252c440823b0b6a277c4ff88b893bf306c76b894b110208ec40f88ad116600ec45f86ff02de15bc7a283ad075622c4454834f11461c2416b842704e23b3408989de98373b5c60d894b1ea63d5c1c28f4d827a3d327abc94b1eab2c7444b4f53870a)))) (q (q (q (ReplayFast.packedGroup 6 0x290e040881514f6063c73e490984aa004c01d8d451a6a290c37e82cd1b6e242269ac13d034e0e1c6f4805b053e36ec22d8540948700ec0098255148634d437f84911bd23af269aca430076004c12a8d451b6e2c142488b238d0a34d452a82a1060d2c160b78f6100fa29ec5824a438076004c12a8d4514862c8c60aceb907052c8e60a85d9074a26944c98b2312e10e965bd85d912d228244a583a4982b1bfc60a89989487123c01d801304aa351403e8a431342263c4b6899709062d940a581a714f63b12521c03b0026123c03e8db71486095260ac99b0cd618ac60a4a439a8a290c69a830715320a846cd8813101637fc3f74d458252059c0d34d3594c60dcc0b58a651ad9290e52189a51336264c4b885d9164711a46448a53029637aa521c669148618ac60a85d912962c8c4488a0912d12c8e6a28129164605ac6e58a631a692c8e1d682ab164535166b581a714c6059c6e58d3585560bf41468c0d1b8130564c6896b08d218fc1468bb7929622644e98afa948730544cc425584aa23d2520ca430276117212ac8e504aa004c37e8db71dfa0b3437e83ad1b860ea40b38a410102021c41b80c30c6e3b2a520c6fd059a24266e18e9284ab09545db86ff0922004c01d89090bb222146a2823b011a36c2484cbb70dfe23ca1d2c8911e5e19c44844255976e34d472586ff1d0e004c04686d104aa26bc02d83a51481392e37f8e4a9d2b01640d34d35976e34d401d86d5167e1bfc4cc8c2512521764009808d04aa052c64489909a6b2edc37f88f911d62dec4794255802600ec0d482550da226bc7754bb7802600ec74a808d176e34d424888f3110a176411d8db18c1a13dc34284be9a6b05bc01d83ad055623dc03e848111f218ac3358654976f004c74a808d1b6e00ec69a8db1176e04dc2e68d4f0a7e2a4c23d851d1d7f007c2ca4bb7811a34d447988f10bb22edc64482c50592052c35a88369d7b1a1452a4e9591ee00ec247807d1c9723e447588f31bff19ac24185d9121135162ec8d449b6305bc7b0807d14f604cc22e4d3582ce049c0d34c179332269460ac96f16f717644b1c671090624264848962944f14342a642cf8a0e12fa03ec16f1a69004e01d82cf00fa268445d893d144e2c740098b7a944f23d403ec2cf007601f44a08a27173224ec60b8939027a35042868c149a8314fc634c5c117bd305e2878c158bb2153c0a58f1297331bf40b78f611a6a36245c8c129160b04e422e4a2780fa23924bdc1370b9a14fc28e8bde8293358417640138dfa3c1c38983830036004c31b8283160a1b741e680db8b4a149203ec2cf007601f406d88bf029204a409a8139027a2c147644149914a036e03e82cf0076036c0948135027204f40a4897b160a3d1c78485d9184a052c5138922960b1bf40b78d351b1211724bdc89f1dd224aa0a4c71302921bf47698f07029605bc31b8f470dba17644bd4149913e264c0a48a090bb2266a06dc07d059e036c09b813b025623e44428837047638cc1f089e9833610ea06dc0db00fa0b3c4f48db111e127a64788133024e23e447985d90dfa3bdc24088371c6618dc16883e10cce1a3c39840db80fa0b3c01d86ff02de036c09b813b0256283428d845d13d23c641f083e91c6624aa4f4ca030c6e23e206dcc6911e205bc37f82cf0076036c47c89e91109036e389816f0dfe01f408982cf007604cc09389af16a6117478d83e111f2036c4758f37086b10d429a407d870a01f44524aaf8a1e2e645c1407d870a31a41c28ee500f927a650485b50ba215745c7850d11d614c421ac46911ed036e2458b0513d101f6442807d0a8e115c2ec8f2d059e00ec1c6817f0e263c9447c88f1144e230c0a5835d10523b0412a8435034610e406d81f70b563c8a21ac8ed04aa068c04480db11d607dc33e85ab086901f603e88849547149c28d8e950a7d27a60b78aa3171e251610d8945079501f601d807d11e5024e33c899880fb1c4c4d786ff02de37fc0498b531d7e017c0618255034601f475e845c859f0b3c45d867311b20e8e4f4899e859f0e8c55782cf12762394524c113026a04f444589390b6a2c42167caaf02260e8c322803b0dfe05bc69a8481091e0b3c4728135027a0eb41d5888b12720d3c2da84270442387c2ae42cf82de1bfc08988ab0ce620d432283ad182a0eac15582cf0832030c74581a904aa222c52485b5172219524d8ccfb1362285a58cc35f1e752abe1c288e507470e8c557803b163204f474386ff02de146c6a083aa96333d8c1d1caaf074604f445283a3155e04f409b8ee687470e14452838500763d84557838d02fe3c9447984570bb23cb460b8cb11df223b444283a31631305e1c2803b1ec22abc7928f16955f3b1c7958c171eca3a1c7258aae9dab30944714c179e9a00ec0b786ff1a6a044c76a894b025204e41d683ab08ba0b3c1f08427044215742868f4f182e22027a7cbc3087608ec444831311053b1e7958ec71e9b22dc478894b1eae3d4c7a64ec7807619140a48f671296392c76388b89c97252c3228ef31e8e17645138e4b1ded3d1e44c8f471e9d3d9e01d864502923cac1c6817f1de623cc45285d9144e3bdc5048f1f110a0f8409981271e3620da0a4c6ff02de34d46db8c15075a0eac247801b00260b3c140841901863a2c1c181489ecb263461289229e5700ec7958f63870a) (ReplayFast.packedGroup 6 0x3d8c2ec83ef1afe1b1438287071dea3d5a7b1c3ef09a6235a7abc54d1e621cc27a8c23b1e8a2312671c8871102223444c889107de17646718c23936a371460180670e621c143838c230731074e0e9893d1176004c48783ef04923ca644d8a6f89a62362449c363046e10fa269c35d07ae10e20e9c249112622ac0098939111616d447f8833125e24d4537840107fe3ca4499856f127617642878b831dee182c303853309b208e40e98d271902300462e84d30e553ca600988ff14de0ffc2008939111620cc49789350cfa3cfc11c8f289e7f19f449c888b0b6a20cc49789350c1e13f4794c7671dc224fa537c0131272222c2da88ff125e24d4301856f127617642878b830c16019c2998035047208a47694603802624e444585b511fe24bc499867d14de305c301893f08d22e6c29884a70d9a0b7c1cc4c178e5e37e403387310c0e1c14383839909f2305a537c93912663c3c2da892f126a182c30785dd09fa24fc2348afb0a62045c5374f0f823e11ac5274a6f8d9a27741cc48938492004c44988810476229c1f78a6f087513d611784f494930a5c5cd4893849229241f7801302fe224c2a385d90af2124c5b9894d12ea225c11d8eb187de35fc38287071e51224e1248a4907de224c44c823b1ea210fa5b4cb690e59224e52483ef02fe15bc449823b087e0d8c1ad835d1d613b660298055072d3ac61f7823b0f32235441188cb119e282433e85dd14861e1475848938ade29240bf881b11262234448867d148615bc448867d1492220c44b888d07de3b9c44e4a49802620ac48089071216221c11d85b5141217742ec890d0ade241433e8dcf1dbe3b8448842498492292458d88f496332c646638a16849329241248b1b11c9308e1588ec904863cc2124ca49026e15a429385cd1636308c7878ed9049206fc0f84c23802629242b48575026e3cfc47985d90d8223dc6bf86c318453d3e361863c9e9b011c23e4f3f920a19f448888c5183a0a5c79bc98b15952926524894b11e938f671e87209493004c52488ab1e6e22c445b8f3f026a0e2c14688bd1e8f19dc6894f3f9492229279bc8a707de22dc249856f11722e6467a4a499492252c4724f2b8c163cfc3034a49802629241f7894b11c129264a58a489e3f052c4d9425582d20952524c8e514923c7c79588f09e5f090c7644f2b8ade3c923d1c7a3090d3c96249864519ea23ca78fcf1f11e13c8e6e78cc50f0a128c24f82e109f210fc69386030e5d3c7e73a88eb0026292447086451e33239c47b8ee711853c4e2348b9b15ea14c414882990a262c163b1878b02412926009817f1492124c2b78b0516e62dec4c94f1189b214c25b9cb7b19e92c16582899a9493004c0bf85790a8e23845b98a4911f13a1e6e78cc50efa1d9c743878f00060582786c46f0c853c260e18f109e0f0fbc5d6839886a3198c32e828106a12e2e15a86731bf213cc35e8b8a9dfb280c1c486291df30a3431f4a4387de0ad456e8df909e6357c1bc837b04121a5c0b0878d0f22290c3ad4ea981a63aa2775c2971a253ba64648ee788d20a5c6638b9b0c7e16cc2d686c30d7a305c3964ee5980a127a769c3990736056c4ee4dff9bfe14ca67ac5471dea3bdc60184e9090e1c143838cf50fa216cc3cb4ecb99ce0e62764cd7f00ce1cc43828ad909da2f62763cf511d813b16239863e9d8319e421f82e905de08bc12182b10ece1dc403c8027195d3af6234849f0946180c2ff843f05c62e6a758ce75119e38b4725849f0946180c171843e9d0f327c3ad8ce70a260e6c07985329c9739d446d882311a2232c4678e2d1b6218fc3618d7e9c5b236c23488ce9bff3284033860b07320e6c11782431c5936e61da8db18bba1754234863f17361b0c31685b30c021cb43cb843f197a0d8c3be4d5d8e5e1b0c6a1c3b50c7d323636387050e0e16cc3988399182f0ac42684bb78d9e1c9c32941c1838233fc36c81109733176445388b707de35fc36383991dee193c3984b7b8bb23cb46018dc500ce1b1456e854f1e3e242a582c17f160a15bc48688b9164719cc1f78a48960b241445883ef16e62922579c3ef07d223f2524c2b515ba13cc6af86bd0caa0dec033805309da1a5c22a85dd02c21e343c88ce714871e041b1847092130ad464642558a463ac201dc7611ab9004e01d8b1d002623ea03ecc0d134d00ee00989950026250c01d88fb1346252c45085b5141217446a186ff02de3d842ae81131c3d004e01d801304aa01f41d2c9771a8a34d203ec3a5127a004c12a803b00fa2e64579407d874a24f4009803b128224240468933091e2dec49d86ff00f924261d2893d04aa004c01d8d4512121bfc6f4893b108e0a7c5248386921300ec00982551a8a0e944a0893d106a2c14248893b0bb2258c5918932874b0954009803b12120164040808712ee0e9437e8b99059a2a541d68dc31c6a059c0618dfd1e1925de046808100b204f41c3829f12ee36e21d2c013121209545218a4b0dfe023404080611b62305c5db83a51bd726b44094bb7931a25ac6cd8bb69487004c484808704aa00ec521812902ce29940d24a438076004c484808d091e01f40308255148636c64d0898f12da265c4cf866b090611a42514a43811a021c0408059148617646d8899312c625a26d8ca9507c236c440982c51c6a304c4954db18bb2258c504894b1121)) (q (ReplayFast.packedGroup 6 0x24cc2458c5d171d349633c81d1127220cc49789351e7e3b8411c8766991b0ad4339865713de12046924bfb802623fc30183f9122e0ffc20083e1127216d40e88833125e24d4305860704721dec3b587670fc61f5c49f86791dc2323453b801311fe086c5fd4c8d970611bc27f4bfb926624ec2428bfb12821bec5c7848b170231760b685590a42072a301c93903a2004c47f8833125e24d464685d10bb224ec62e89411d0e180a62ec2b50ce613cc35e8c5c991b16d439780670c16181c36287050e0e0e6411c82290a620ac46a84b938492004c45588ff03a6222c5c983e107f2323448b4ce9856a2eea646c7131de20f2a5ccccb50c7d2e4e49c801311fe24bc0bf893f0cf22e642e885d9127632344a08e8717252e6633c8939106624bc49a872f00ce1b0c382839907360a6415882ad1732056c0ae876918123caa5ccc9390e5e1c2448b80670736052c6fc89410e0619e4497893b128a2e4e7748932894b0ad427742498026092411d84a51166207c45388b707de16d421f843b1412183c1eb85dd16662dce199833719d20e62599c0d7155f02c43d98364894b092411d84a51e8a2352252c1d304922abc1f7823b02fe16d476c8893087e28243cc860f06b617442ee85d90ed62c8c3f48785094a26945998e8713312cce2da823b112628243078ed90f3210fc1ad876b0fd21e14252877d193e25bc73a8b331e1e3b2a252c6791d7a1292557c0131ea1129627f825588de336a124c255112e2204124801302fe129444c85d916e512960e9824904aa220444b888d07de05fc2a38b23113e227433c8aaf0ba23a1c2524aaf8cf2227c44683ef1afe019c3818709073622240a58945094b2244773888284ab09241f78013094a095445b88b90bb22e646bf88bf19ea1b1c3818493155e1cc41cc848d0b561a3c15587210d62198212ac4a504aa04d412483ef1726263460186c318da264471583889727129412a8249002604d40bf8b730bb226641c486790bb213ac1f78ed91dea0a346d88ec696e70fbc77a872f1bf2019c39886c30d8a1c14383839905622dcc4cc867905322e4c6ff4b738e621cbc383870516e62e4c5574eb1816a0282252c2550492129445b813507de074c45e8eb30ba20e241468b51117e3a1c7584ec584860d8421f4eb387de1cbc03387030e120e6c454814b07120a345a888bf128a3ac67a388b0991b18ac33782b509e631760a5855b0902195250dca55009a12f214cc2991d89129612a8249143605fc2a38c5d026a074c63689910df619144ba894d108a0fbc1c4828d191a174474389690bba17442a383ef175a0e641cd82b1094a052c6e7855d0a1a17741f7839905621294791846717e6349c4ab4c8d9e9e1cba62ecb2313252dee176847100f12cce15884a5193e2dea50dc01302fe09242a38b2304aa04d41f781d31436124c62e8b330ba213ac6468e878916392c5c74c8d8a8e2c8c1f78ed9191a0e22599c3ef1afe019c398870907320e6c347892b0556052c37d848b16662a2a62ec49307de3b640bf8547164604d4389838918ba13ac646848b128a392e0a5871a991b0a344d28eb31d81317624983ef0a8e2c8c033873107320e6c27682b1029625144ae8eb1045e3cba50dc3ef1db231744b78965026a05fc1c4828d14363b025bdc4eb05620ab42528b7a98bb39d42a3813507de05fc1c4828d18ba323422a8ebd12b132362ee828d1cea0fbc72584eb06ba324c21f82e90c020ac45bd4c5d87de3b645918d7f00ce1cc436187050e0e0e641cd84ed197a0ab474385b30c7a256426844a58c0217fc21f836305c212925bdced91b9e3a1c3be839b19ce1b347674255914a23c412483ef04aa3b6477a801302fe317473a88eb11e623dc78985d918062dec6464c5d87de004c0bf84931e4a2dcc591899a972716cc268425584aa229258cc78d02c10956124854707de074c0bf8b2304aa23e437d848b0e36052c5c78a8b0ba21b6c033873114df2e4c1cc471b8df60e5c1cd82ab0d8e019c39685d10d1e1c6a4a2cb8f128a2a2a12ac8f1049205fc2a38b2311d639d41f78f188493004c0bf882b1202241c453890b110e09242ec8c2511fa1c4c12a813507120a3453783e107e60fc41e581ad1222317433c8f0d16322312537c90b0bb22dec7b289108493004c486890b114e221c483882b14de0f841f983f115e61c4c1248255026a0e241e48911051a0c241418679111e008c462835d05de190c194846f018e34c2537c013121a242c45381d304aa04d45378f5712261bec24589111eca17442ac83890db619fc1a84f658cf2240439787310e0a1c1c1c48d5d051a11bc7b1ccbd09a13d5e09a801312223b261c48db9851a2d42537c1350026242c48389011056241433e8a6f1b722442537c135122211a46ae425580262382124c12704a9074e009824903a6243c45d889b127a0fbc5374ce38b8239da60bc33d1d91074e0e985690aea1234124801319c624d4497883311fe22ac445893b1266305c1f083f9122e24ec47f8713079224fc7ab894118d21c8435886a919fa19827abc2b51b95305e2ec8dcd1366300c0338731182e05741cc833d0b6e349a671c1d30aea15a4124801319c63d5c45988ad103e229c45c88b10bb20fbc11d8d7f0d8e0e644da843f1b9a33ec1998d269eaf004c0e985690aea09246718f510476) (ReplayFast.packedGroup 6 0x268c47d88c100262c6c1f54013814a250c4d1801307d7228411d8f4511bd004e05289a3002624544a1899519de34146a58a1d11f605fc09a89a7173a237c33c898910b20d7414b8b7708720bbc49683e107d60f2467f877b07120a0c401876d1d2133be0528943132a269c6778b489a4704a409c880299df02944a189a3002624540bf8b9d1312216446f835d07a20a5c4968ec1182f2af45dac1c31bc92e7605286791dd6237a5c6c07313b90296052810d1487290c47a4b8b82520e1a5b4c62b0d9d290e4d68a4b1bd20082052c0a5163a290c4724b3f97be2cbe28e8d2294df19dc52e4a4394862c74052497792ee34d2521c013014a290c59788e107de29bc4f5c9eb110929be0528a4314dd2cbe58e8f1714df2cfc28e8be0948704340098557148629bc11d8b0587de10ea537ca4303a202942938f530335290e0528a43163a2212521c0a5148604dc1c24a43814a04dc08685270ad2004c2ab83ef1486209c47388ed1a72309411188e31e122f82521c8f3173a226411d8f5308751c6e6778d28814b0434692810d014a341a0b0c6771735029638d80a50026043416d817f14de05842da8945949626b44a5881105420e0a0b0c3ef12f63b640b08abf1a82290c0e0894494df252c5c5416182c2114c5c140a58e362da400988e702c20294479494587de350455f8399148608ec21f8bb50c1d05861f785d9171a34b2052c3ef11863b1447688e7104e04340bf8a6f160a16cc47b8c1707320e6c05280f30a26056429a846302c223e43418b2e82c318ac15c8f38814b052c2a388c311da239c41383ef02c207bc389894511f20adc0528473053628fa60bc8e7104e0fbc36380671eb6174474388f8960b151c1f788c31d8a0704473882702fe2afc521837b160a23da521c39914860e6a582c6cd06f214cc298847316092afe2ee8abe966710fc307833716652ed61998b3282c310e4682836106b22ed40b04b8d87de25ec76c85d91a722e344da8ef70e62090c2418c169a9f16cc26887309a83090c21f80d70c1d2da60868b691a4b2a7c4784b69821a2da4683c94f11c9308e6f4884696d31c6c0868b690af2124c1f78b8d11e6235c5ce81c111312e7609a8bd71cf92e361f785d919ea3bdc39880670c9e0e625b4c71b0ade29be1f7810d16d229bc4d6838305420e14094881103821fca5c5cde90d9a26b41c28113025214cc2da881096d3151c1f7817f16d2252c4bd8ed911ce230c47588f708d23d1c149829b014a144c079853496d3252c1f7839b0d9623ac47b8b398cee11a431d4a6f918607044424a4392f6290c29986c517261cb43c8833d0f01290e4bd80f302c21e343c887870f02048419e803516d102963b487630eb61e440b080ab014a33146cb8705181125ee27684eb0e61213e65a86408e37004c086855791c226b41c28de90252223a0e9c88707062f5c14f82a1111d070611d83d7087504360e088d9038224f408688bb0026243c1f781d30aae134c44d4557967e147473b410d838205fc4be8955109a004c48788bb127a263c12489a103a6043447a899f16ea155c4cb88d907de21344aa835d052e331c269843f1e0e3c34177889b04460ac40308a7f026a068c5ce8f1e8aaf24f41f7884f1a4a1bec4b684690aae249c501862911b20a5c31f45578e12018c6838d7e821b0704009890f117624f41f788f5021a04d4794410d838205fc4be8955109a004c48788bb127a09244d081d3133e2dd42ab88d90db2243c1f783130e36249c086817d167208741e5455787de155c46c871b86ba0a5c5c6843e8aaf052c2ab871a84930fbc3398b8b148507064bd8013038222ac41a88ff0492074c611893b11ca04f453783e107f2245c3898a7707120f2459c82831a82147428f845f039600fc10781a294df1764419892f126a2e2c53789b31806019c398853f02ba1c1438383990b560ac4607860694df1b5428686db171615340338731128212045374c23849207040e9851b11ca04f46a04b819a0e1cba4bdc1c10492074c4bd4b2387922e041e64aa38c6e280a0e0caa30492074c0e08b23116622b440f88b91846220411d8d398bb20fbc6bf86c70d8a1c143838399136a1534398860d067a193c6074c239c7e2cfa607c69909a2203c27d876a9647004c0e083ef154609240e9817f1646303c09e8389051a308c69c823b09a6353c29f851d17a9353e2d589ff11ad34e644c889d180619e47a74c23967e353c28e804d003e0a92607c3ef11ce23cc2ec8c2283832a8c12481d30026229c470813d0026243461288fd0712244460783e114ee2ce47a8871307920a0c4168527110e34e46a781c1009a240a607c679121a176448085270e62303c6e28d5d0e0a1c1c2318f310a8a08ec69c4d5185ba2eb2692ca8b0916392a551c2490a36074c55188a5027a14fc646c5c1188531762e08778957702dc2144aa3802609240e9817f18ba0fbc5918aa31576146c62684d31e1604f42a0846311ba1bec46d88c70cf23bf2551cabb110a04f45514c5d95763d444434b2387de2e2c5914bfb8cf224425c7cb8f00363c125c9c50f0a2605825c7c7131e0a0e0c14282830dba0f241e68521170308640e546038e4217140d9424983a6004c12488ff11562e4c30183e107f210041ff891717f617442ec8729127632344a086fb170224fc0e88a771a4a))) (q (q (ReplayFast.packedGroup 6 0x131c26c83150a621b34364827e83731dac3f48aaf00ea13fa0a6c0230482306c21f897b189e10ec0a681b907ae0d641b0835d111a0abc44e8b51063a1c14316872f0c7a177433b87e4863b16cc5f98d4e855f0c740b0889c8373008c1208c4f029a06e42da88828373090460d897b193e06e455f860f1a82046c52787e70316126c5ed41b98482182c2ec860f157e327c6a08c1b087e25ec21d81550e5a2ccc19b8edf0efa1f4c3c787b9037201d433e8c0507ba1a1c67f41b992f61df464f8bdb098e13646078485055d055664f86c51e22344a0a6c4c51afa16cc0118241189e0b6c0e8843b12f610fc0a68e471d8a0f441ac81550ba217742ec81b90e5a277c71f8bf293bf1a1c4ef87e58c8214bc23989f30315055639787e50d860552723c241087e25ec2d685b3189e0b6c6ff872f0e5a177419b8aaf14fe2ce60c584a1823a045429788cb0941213e3888bd48943213c46d414d8046090421f897b087613146be85ad0b66313c16d81d10026124c2c084a11d8a0f441ac814d0bba06e459c8e3f88b2055259cc72d0bb217742e8897b142e1a1c59c89de8f3b19dc31d41b98d860554693414d8b5a16cc398872f0d861c140aa84d1029a2d44494415588a619044ac414d8e5e1c14381873112f616b42d981d10482134450b8c0916a207e43ce8779029a06e40e1820d14ee0f340a58155069610a467e89990dfe0eb2250c241087e25ec21d85b3189e37fc3978c030e5a17442ee85ff066e2abc53f818b031214bc0a584a7094219dc240855b133137fe4658d129afb008c2628d7d0482313c16d831d9a82090421f89cf0c1617643078abf183625ec7108c9f17b6131c26c87e70a62047436686c50d921cb419b8b330ece303c4f9831d0f1e1d840c4827f056e058a6bec0230482313c262860f09f2182c2ec85d11b9e2afc4bd82db03a210ec0b0843f193e38ac1e889df933224a466c8778898b008c12084c5087610fc60d8d7d13be37fa715cd13076f0edc5574dff983622b440f88b3157e183c6a08bdb09b214c43648641117935f60118241098a306c21f843b1afa277e4ef85d10bb222e46ff88a293bf16cc45687310e5e0cdc38289df09a135f6456881f11660744305860f0ba2176427c88b91afa37fe1e888a919b2310a6becabf16661cb4689c7090e0a1c1c1ee87c10fc12e6e33d8b9a8fcb1e64306872f09fe1c1477d87e497b713fc3f287e30f2e1dec3828694899b0d745df44c5804609043cc8c4f03a2273c21f835d06b60d8c26285b31afa37fc2ee87810ed61ef467b83dd0482313c39682410f321774058880d17b613346894bdb8e5a09043cc85dd0f021e6c3b3878f0efa176460d8bf31eb61a1c66081b517b60ddc1be81631aa606126ffc7990c1a13fc3f287e30f721dec62983dc9afb008c2628241087e0d744e7879903a235f42ff80750cfa363c29784a69afb35f4397870907b935f63e0872f19ef1c144658c08898b090421f836306b60d744e78c1b0f32313c0e88abf0c16183c3b387810ef61df42ec87d30f7a1f8c1ee870919ee13fc24284c5098e13641578c0f0e590abe33985390a62354c36482ae99ef090467b843e9a2725645a8869899ef0d7467b4cff9982062c0c482eb02c604745e34cf791b6327633e8d12981723d40118c9d0482302c442811b19eb16d4527818b00561dca605c8f50046327445282410026302c475868519ea0f841f488e30e2633fc1e5821b19ee23cc2bd85d91dee3c6c3068481106e13dc04284be9ab3182c2ec8cf711e533d645288eb11ea10ec6ac85ab11ee2d4467a88f303de1c4c5a88be311f21aa45f08665038633f41e64d5991ea10ec4768827157e182c2e885d911e633dc471870907a233ba67bcbe119b317146ac4c0b91ea23b4473882719b223dc23486770c7e2be4317862d023a04546054cd982c223da64ec02311ea259c67b4bfd87c20fbc1f488e111c60e9c78d871307920eac1a48d7c92cf09044768827023616d460c8cd90462259c50481850a72388455f860f0a1a23ac76f88f30ba2052c26c87cf0fa61e3c5118c9d090a058c5fe88f899ef23d4011888519ee0f841f488e31a731c4c7934cf79dda345a011c01310c621e4011885f1bfe33dc1f083e910ce29dc1c18107150533de42f8cf70b6a217413ac9ad04e933de08985330d9a1b14287887b0e5a21dc0b08b510d1e21bc43e866505560b341cc886495070a7c150886c8047004c43c88631bfe2a0c1f083ef07d20fcc1f8886510ce1c4c1e48a77035a041c69c8113102e21c429c85330a1a143c43b86ff14060a2413a886d10ba008c11d81e11e8a183c27080cb19ed2a0e6ff811305b6004c43c8863150616d442e827510f62fdc4378b5110fa33d433f863710ee1bec2458e8f06a20e0a541c1130a661b24541887a9bff004c1c288629a7316d469c885c9bf31dac5f987e91ce536c619d86528ee714e4307818b01a21f9c24d84ff00f61dcc3f44d5d8e261c826adcd610311316e62d800902c617645298cfb08ed180e38986029a9b35343904097812e077a0f9c5c503e535365c485ce801711540058ef702c5352e55f8a9d0a6534e60e18e989a6b171474c4d2d8eb61dbc03d4cef96661cb2616c6c50e0a30b25cec7070baa1cba052cd051c8e3532009c0a511f6004c1f5c9ad1496356a009c0a51286) (ReplayFast.packedGroup 6 0x3934262c685011a15dc18183070686298c4fb816d0351128604381aa814f029c123449d8e26280c59185a5079911962878a530a62044c08f81170b7216c41c38cb51df10e062b686ff02de3d841c08a7b172110be1eb8237085d10d62bb86ff02de3d841d6813902523d243fd43818ada1bfc0b78f61160636dc53d81390252117a078c671071a3bcc1f28963090603c436187250ca103c62f085df0906143c2a8897b0e5a36b434884831bd203c421a838681e319c4146829f181a256440580f10702057a21ac11302522bdc4d6880a885f0d8421e43e5960e26621c0c78d0f221e5c3c084650e650dae24883498d0a28ea194c45508b21942187c50f124108f637e82cd1b860eb46db8681047a30841c2427795d618ea11ec6ff1b862c345318a8305fd078605e831882c71fec38982830791055644082a1102100f601e804b19e500c6451829f05421fca000c0310e4610b429388f507ca0002063c23d0ef900c6391842d00260ca42508863104e239c476830f0062090421d8163018e046c08a811d02aa0a742d9852b04ee09e468986ce80631284391842d061e22940098863048223b44148329051a0f841f483ef07e20fcc47188e10e260f2c1e481ad006222144d788c303c206140c58061005223dc1498a9d086a23ac4f980c501860dac1a48685060107862508723085a0ca418783e107d2238c1f7801310c6209c4768713079606b401888851186086c1208c1b11ce045408e81e10b6614ac47b8293196a1d8400683811dde1b3a0f0c3e911c609046ac40318482046c2da81e1149e00c424e430f885a1c8c00984a110c60ca4187816311850c3e391842d0942004c431824112ce221416d830f11da239c413832907d20fc41f9842f17fa04540a58e15031230ac3be82e30ec21ee4220828f07b9031e120843b12f6058c63d80c682c709044e78321087d05560b181550c1d031e120843f031629fc26285b50b66344c39785dd018d1316595816289430f94194449d84821dca217c2410f32090418783f307e20fbc1f48aef15fa2fc40c58c2b0efa0b8c3e7878f0f72110462d829705220f742da8d4a87cb0a341c143298e4610b42938000863b014c701400b86b6002a187c11d180d0b9629181750ab9058e39784eb02c50afe03a867d05dd058e55f8cee80470ac46ab40018002008c6058163046630dc49388d907ae3d1421d88bb07c229dc1c28383020e3ae20b1c0010046302c0b182e483071b1429a4163857e22ec0c1835d06260f841f983f1124e1c4c1e48309061e31ac0b18431064d058e42682bf117625f40c58069133e2dd457c846f1a62058a187c8bb023a04544cf8b7505de01bc5d18a70857f26b46528384830721344aa897d11760d7421f823d04560c3c18e8183185a1cb45ba82be863b22ec5ba82ee861f1cbc39886c50e0a1c1c1878183062b16ec595430f85ce0bbc19e867317b10b9600088d8857f0bbc65e81830f290abe6e18daa829b0a04152400b92f6324400586c71b2d031e4bd8e2a8017339c6484001829a008c1208c0b189e000400585b30b6a0fc41f983e907c209043cc80c7085e0d841ae8be703160abc15f82e511110afe38983c906120cb2063c3e907c2090422082bf070a044c5f8818b018e058c5e183e5135a22a215fc24108821e642d685b30b6a0fc41f983e907de0f8461587cf0f1e2f9c0c58c9b055e058c5e18831057e0b9669988a8857f06140c58799198e2bbc0348c5a855f009469841638e260f24184832880170004011814d0482313c1f983ef193e38843cc8c1b0c16183c2ec800b09f60d8406880cb031606240b1878d0f2e0abc6a9400b8482182c39485d90c1e1e647108c9f07e20fcc1f78c2b0efa1e3c3d3816315fa062408e8d53057e0d744f9849b180a126424e8531061e18d400542bf84821e641f983f10efa327c710860b0bb20fbc615878f02c62bf46a9811d023606243bd87750c1e0fa41f08441057e13e426e89f306520c2413d82e910620b8638983c8857f327c5f9809d055f0c3c194400b8ca21b3415f827e800305341f482af0b5a16cc2da80230482313c1f883f30f32002c1708001019e2ce2000c023048205341f483f307e2313c15785b50f32002c17085b307de11041ee8dff0f761f043e7878f05ca31ec0c2818b181201c46b080010bb2058c07e85130d9e14d4316847685cb1e642d985ad189e1282170c781155e1ef41ee84408017008c005836300de0bbc33c88da83731c8438988c68017008c12082af0b6a05341f48c4f07e60fc43cc87810f7a0f74220876b19ee30ac3c787cf0b5a16cc1f7800b030a062c64d8aef03720b94034860d18b617643168af902c614a407e86ce8017008c12082af0b6a05341f48c4f07e60fc43cc87810f7a0f74220876b19ee30ac3c785ad0b660fbc08e81150a5e002c30685d902c6062417288cb1732236a005c52b0f321dac3f4877d0b5a16cc2ff84ff03721cac33e818905d6002c50b8d530d0e09f436742af80460904627814d07e60fbc1208e210f32182c30785d9055e046c0c2818b02c6034479042af8482182c2ec860f1c420fcc1f483ef055e034406b81890882058c1ee87b90f190abe120860b0bb2183c3cc8e21193e0fc41f983e907de30ac3c080b10efa1e3c3de87ad02c60f7457e81890882354c55781b905c2)) (q (ReplayFast.packedGroup 6 0x317c433403d86c638d411e80e5030603c401e88f681e3039447b86e11c6a08f40728363030622f44298771070210e41aa82a7134a1374078896e854f0e1410b818f1381060e0c1889d129623da0c1c4d311b5039611e83631c6a17f460d8183007a2294442825906d623ac461867708d203940f78be119e635e2072c829104e25ec370843b188a2c1c0fc8c5911f21c2437e82cd1d262954471403d8dc21c8c216894b11020e04072889f092203c401e889081cb03941c24183983610d44528829030623ac2bb8685011a0d245478df11d860134153418388d207544f48469104e25ec37085fd044608dc11381d711e614042b6816f155e069419b811303061cb221ac75112f61b843b8843908760d541118237044e14a43f387cf0b1615dc28183590b5616fc3128b2d0ba21a1433f872f103e22b421a8d4f19fe349a3f3ca5b11611dc61eb84fa8a5319dc4bd85fd03ae14a428089bf0702228a280c227046e11a433b8b0706b21f543c28771093e3abc280811f0fcd306e33c8c1b187a22141b588eb1dd6230a61ec751129630f44488d0f19de1c4c695cdc70e41343e21c835d0f9d30f64a58883052e2f9c5fb4c1b89a6306c46141d788d22bdc0eb8b8283ab10e421f81d503b614e260dc4d30ea2306c3e783d30f6206e260dc82f09a6074433c88cf08d2237437e8db71046306c61e854702de2e3c5e0897b0876088c69587d3091239fc0d44c3d904626fa60dc8230ada26fe234897b1196119446b482f9b720e0a3e7c7510876088c2c587b18b7e2f5211ec3631c6a21ec43187510dc21e3443388610e120f44396843906261a3c1aa885f047a21f45838d6510dd0d9634286b8848f0d943d882468b27005c007886c86c70d8c1f083ef121621d41f4892315d623c21b1ce3506c61d441f787ce86c70fa41f08e351c7e20bc4718e3507c20fa471f882f11ee38d41f083e91c7e20bc60d836318790dae3a8859286c7124c1f083e9105e23b4413836b114a1b0446183d71a561dc41b189bf052e0d74239807905dd306e1f08c1b187b34e44424c1b83361b841f08e2b11da209c4758469183622944df88c298370f844398d0911e623e43158c3c937f0d8c695877107de0a5c1ae8d4b0c7e0ba43178c1a905f252c5758e29111226fc4178928937f2bac687857715d6140c3a8894b11121b842c5861f118e088c2e88f451a5e22a42408d09007920be417891f1c5624744df846915ee16e42d88113022e047c6168d429c7f0fa471a878d10cd38d63708723085a004c00088749c5719ac33c867712e234244584e2990ce21cc4924e1187320e6c15c82b71651380e59c87209a4317646904dff9b5e39c429e4dfd8db618dc54e4df98c721b726e8c7510ee936ae00a847c9b2f1c440d94d918b822f826bec563140216a26accf4d0a8514063bd87e30a01354e38c86dc97031c245c08062953b36bc6cf4a8f84a235b21b1c36315391316026845a869315dc0468349151e1314248436b8aee02344398d0906d530f6241830f0e52194260dc3f118792e360368b8c98170514098886c94ab021c60540e58dfa04d409481391102204434082cd18360a7c0728c0a8a53207c1c08848807b14a42bb8685007a29526a7c8b912d602341b5405780ae015432a4d4b8ce618ac14c829706ba3d1460682ef046e01e2699cb930d9d344e08886d514c908161bb84ef0eba1cb419e868b040a1a643d5880e999b0fa4699888896c3291437f8383070a26b4729817500921652144c2890c7125fe38983c919fa0e9a30ec61d12fd036e08780da9577005475f427b85020eb20e9c1d311c1058e2e58259114a04d413d8b6103ee0e24022816283f707ec62c86c7073509ee09a81f7071207c402281bf15763332102c3770e1209ec2774201840a0804033839a99ff11bc5c14cf79bd2292c4d687f299e7044c7844cef92962f0a2ffc1190bfd29560468a54842f1bf410b466f8de219ba674c6f91d1932d637e8e6299431c3c7344c9b994237e24d8c7991361316e3798ed28bff11b42ff4c0f89da303a62ac21d1d9929561d28a54855f36dc15747ad8ea21eb23c6c7510f1930b622c8cb498371bf46fe40e9801e03a2605cdb71c69180e71486028d6b003c35a46bb8d763b5a337c66f19d130263758ef6875f1bf41d74c078e9a3842187c6ef061d300602b8c0097fb1bbc6e54bdb8df239725ecc26118a92e6602d8dd0972304d477f42e58dfe0b9259cc5c719c52cce37b8e9e954b1be45524b038dfa3a3a13ac27507092bf604382fc8a6f1b2429b44fb89f60e0a575c94b0e2629dc1c283c91496394c1c18139050613540e580bd13792b7e2dc809b03cd2a7611b844094e3339c1cd4a3b8466046c0c243158e0a1c1c362831493ef014479949df8dfe2b7a063c22b018d26be2e5893692cf007400a8e5a90631c4c3ba87210b7e007400a801f054a051c1c447fb8e2222523f2c7131d5a1c823e7c3e115e61c4c53b87210b3a30723e0c7751e2d1eb639085bf0ef11e3638987210b7e3a623bac5cb1ab91c9625b8041808212fa13dc3bd04f60af2343c45308b218ea31ac07505d917fe04c829b00d600e20dec68514c616ec16482fe82e305c40de81108b771a145318d91018514ae16282fe8a5315dc0468349034e05bc24844fb949600c226ec08d0aee1a141a48df10922) (q (ReplayFast.packedGroup 6 0xa9e37c8745069902fe05f82a686c7174445740bf817e1be40538a1d07c21d1439e85d11e020eaa1a6c7210b360daa05fc745014e28742a383e107020d8c1f180bf014e287428785271a9a249c60c8888817f1c8468887210b8a29dc1e481bf017e17d41a6873e86c7029c50e850f121e30641b1888687030e040538c85143a0f841fe89cb02ae0f8c613842f9476058a1fec5470dea124436a852702fe20b448983fd183a16fc2f585a912221cfc46286ab0d4e1a845de86230c3e229c107857d0392030c04580111b450ff67308b8918390e060538a1d07c21cf46c585d1115e30721b5c4d706d50d8e7028720854f0a9c1f183e106c60e0448643dd8e8e32121c0c0a7174a1be450e838086c70d8c153439f8a2214ca1b1c3e107c60d8c0538ba5143a0e7a1dbcac30dee166c2e7439f8dee0e063a28e610b360dae00e8aba85bb2b0c16e4363814e287456186f7121e1d14120873d1b4a2f221adc5f319b10b7e2da81e2854f0f8415382de869325f418ac2410f310b7e4928e61171239e2153c3e1054e1c3c37b82df0e8a2f2c39e42df87c21bdc29387450e7a39842f98df5017e173a16ec6f70e8a3aac39e42a78e1e1d1c5608e610b7e39e2124ce0d1bc908ae0fe839e82b325e40ac42278e961cf439d85f11ca9075e3728d2e83ab168c50f415992a2212450b409d86560c9c017809c81e31c5c38c8de481cb228444d889f1cca2262069cc2d0c7d029e05386e1000217f407880e503aa238c1f4870918f225ec21c843b0e5a209c47388c301a60cdc0ac823d11dd075607280f1186e238a072c0e517ce30ba072c0a70dc203c407281d5199a10e400082db0876034c11585fd03ae0d645f38226847b0df4186875c844f25ec63d815883af25ec46388230e120eda0eac0f101ca0b6c0538233023630dc51d843b0882313c0c58c7b123e052c1f083f307e22bcc10b8a45125224ac49281d50cd611920eac0cf160e3682078c6e1000203c40b141598dc20c543ca872e81cb029c37080010a4e03940bf815903aa220445485cb07d22b2462341d583aa0fa4189843b135e220a0eac889118e172c49b8b1e82b308cc61b844118fa22a2072c6e1000203943a881590eea22120b1c7510e261c843ba8dc682b303944528233014e3c72078c713014e1b840008233023610ec1f08a77035a078c2d58a04814f1b8400080a707ae2f0438987510f621c82072c6e10002149c0bf87511061029e0538bc3014e1b8400085cb0ea21c843888bd507a2309a053c6e100021c4c05387511a55029e3708dd1000100f6006803d112e21d44a588f0807b003443a803d11e22a7c45b403d801a0d8c26988d4801b0034053803d12220d8c71a85fd11b607541e880e51251029e00688db001a38d41b1803d1222029c1eb898110a20394494823d06ee1c241eb86e1087210ec1ac82270faa1e3c03184ef0e5a193469940e58e261eb2053c36309a5003601e83631c6a1c8c072800d01e2029c0ac842d07a21d440b181d70f8207ba0ebca4b135a252c0c1c1550705058e44081631151029e07880a706c600f40068e350bfa075c3708ed912f610e421d80d3030607ec3638b5b0f3d075e07880a706c638d42fe81d59db225ec370843b03f63112078c363007a003407280f107ae05664518cf7118503c60538363007a00340ac80a706c600f400680e51c6a17f407881d503ad091e47c848b11e508f63708709040908de09c838483af1d4421c843b06aa088c52d85770a061a1411e41d588d2075476c897b03ad03c63a885fd1166207c4568237116215dc28180f10cd210e421d8355044608f62c585bf165903c63708439087610bc1ac8223044e18940788c8e846f207c459846903aa075e21d81d70a01060e069872d18b20cdc123415992f63b643708439087608dc1138b73155d03c63618d2708de18ea053c363007a00340728557114d00363708e350bfa19e400680f11db2060c0ac88cb014e1cb439886c70d861c1c384839b07320a6415683dd04121eec3db87610f6a056c2f140a78dc238d400685fd01e20564465897b1db208f40c180a70d8e1c14384839905621a6440387b907b9029e370872f0ba238d42fe800d01ca03c40ac82490dc219e40c1815905ba25ec76c823d08d2029c52e82a685bb3b6415883f506b632f41cc847107ba0a441bd87be854f1a644048807101e1f4c3dc848907ba1ccc03183fd0ed505664bd86790dc20a5c1ae82e9087e0bbc15881fb13ed03c63a888c506261f9447e400d9c6a0394370867912f617f42698893118a3b6411e800d0e5a1cc436386c30e0e0e6c1cc829904120ac43c088010bc61a1c62d400d81e21b8433c8ed9112625ec36386c30e0a0e6c1cc829905620ab434c880f101a1dac1138159087e003416e84530c7d03c63708ed901e2134c39785d104931d4446785770a061ec430f40a78dc219e4234872d14ba1cbc4bd8ed9047a029c5c18f0d09b618ec25382df0d79029e4bd85df0bc21d9465d84d10f42029c21f423d8dc2092422a8bfe83073b644bd86e1196210ec0fd8f3c81e31b8433c889308d207541ad80f10d8e1b0c620839881e31b8433c897b0e5a1cbc52e8699101e1dac104839b1aa20e5a072ce3510ca03943a880f110ba172c5e640f19c6a1b843c688671782218438483771c8a0812072ce350f1a) (ReplayFast.packedGroup 6 0x37aa561c9410bfa215c4d486f90e8a28745a3894b113e08ec5618b5b19d237a405a808716c2006c0948b8b02ce351478283ad034211fc17a80eb16d6148c2b78111091e07342d1856296d7124425d857896c333a40438de90df22b2440982c5055d2d6e4a5889f117e2d267a288dc9587252c44f8ac3047623745a48b1f117d2d2609e83870df2215c6de829f1bf12d1e50e887d014e264c59bc721165b17047354afd93c62e2a564cde9053e204a561c3d711b92b0620d8aea95630b1457e8ce89557059c74b8ce88fb7050c09a8993014e21f23eac7d50a36215c67887510fb617a44e64a8f89fa181a52ac23f00de183c06b82ee94831e1415a831c947702342b486ff02de35d453d8a41034d287e14782951391011e023847e82d3148c0b4855e940b113c223826114d927de6c28d8693d3098422749cd88f639ba4e5c8ab12822ef449f49c789ae007c00a801d08b6117c29e49c5965e14fc4dfc6d506d5138619784e10c851fee3fd8bd30e4126be2e68a130db21c446d585428a5b14b4509493787f22e02486c709195519ee2318c690a8504560ab850f0aa222bc1ce8b25055a0ad4158820b1802121c0378d550fa1034e33d8e2317362fdc08a80d291fb38f444546358cea18d2477c2b509e619bc1ce833f1aad224e28386b890931bec28d86dc907717642a942498df20922418c14303ed203e4f8885c8fcf08ec1eb84408fcb170474c43fb8df20ea45af8b6e877b046c685433987f60ef419c872c8f9f31c4728449d893a23923e0c6f51c851276024828d02621f04423828105060a1449f81310286222c09e81130f9e24f4634849d122e21a411a88ab126a24bc7308943030a052c5f88ceb17a223fc1d686ff074e378c49d449d90d2222c49e8235115624d4497849d0e261b7c1e483e10cf22d445d689410dfa2fc46758c9111fd1f562b28d288f9f1d442e38be90e411f060988d808f7f143c3d185df0fba27243e9815b090e15423d1c50f191215340ad87a28f77153c2a6815d18011ede3958731066a349a3d8c5eb0b7e271a3d6c1850312009c09280f901ee1b3a3d0c6fb15463ad42a184c507111e7e3408b568f33016c74a4795927e232414b88aa8f1b0f8c656473383e207dc39980451d61073e10781ce8ee3204c335880a8e97165c2a1417b842205ea38ac7150b511cce28f851d039d1c5e09e8573035517c614083a88bc7098c75080128b931b9424186710ca9081e0fe820687bb146c2b285c8854f13b4709869a82c7170c6fb40e5859a3a1205fc6d50a85029e053816311f6058c07280a71692058c05388df014e058c26e88c1017e0d741538d1713450a9e05385fd0be1058e0728163054e2f0a1a4c13f19a90a9e07281631cc217145ea83d11a21042e1e58b61021625fa0b1c0a7143a058c20d82a682c70d241ee823302c6307a1eec3dd0692039405f87170bc610fa38bc0bf11b2220c46888c50b6a046c0c58c190a7235040158d1d0ee5178e1aa83d70642226c3a28e610b5622743078b5102c213dc44f8b8711210f760538a1d01ca1d1c39085bf17aa0f5c0b143498692029c1208a1d07ba14be3a28f4286930d2473085c517c10d2605f852f070a044c1a4843e8a5f38147304349814e0f741a4818b030a054c73085ab0b8a14e43bc8bd5005611a421ac3590869034e2d985ad0a5e034a2f0c3210c7903760fa80dd03e1157629085f30ab9119623289a281cb029c07285e30bc2268c11988a10be3318464245a18b4217ea2f2c5811a91039607282330bc112262df84d6844f1be45b782268393330c0e440e58e8a039424488f50bc709042f0c0bf0875166e29085f31af9122607288850b361be42e5882917c217ac244883a8b37039444280bf11c21dd447183770b9620a45f085eb09122ccc59288f289131a8435589c50c45039605f80e50912307c21d448981ca1d140538a1d0e42171405f89cf1ced10be109842481cb03940538747190a10bc08986f9070e22741468b51112a227c2f58ab0885f029c3a38c85143a227470e8891085e122444c442f9b8e2aaa072c0a70e8e321444386e70bfa28740bf842f113203946b3868f113a18ac335865109022dac2b58b07112110be0538747190a02fc0ab8b25085e0ddc444458b955a194c345827e8a53022c25d45019002179226dc07100d63842124c41b075102fe12480a7017e2d1c05f80a70492136c60b88a08493029c05f824911f50b7e08d8b108493092408d82df014e143c2808c1918c114060538a1d05be122639085ab1621092605f80a707c2149c0bf88a109121c7c12484dd1182311c1118edc89bb0e140968da90705122605380bf143a3a2439042df817e029c47d82df014e02fc5a482df014e02fc24484db966e24b2244c0bf014e305a16fc489014e02fc4ce8a1d07c2136c1198edd11822d8408d8233017e029c1f0891507c624b453b81ad05be318226dc0bf014e12244ce8a1d07c2136c5b088c11dba090463044db91420f8448a83e3049224b2244c0bf014e23ec05380bf143a149c1f0848909b624b459b80a7017e12244d183e1143a090426e899d1dba2d8446044dd814e02fc48a83e3125a28741f085270912136e53b8bb51a99122605f80a708cb28744e64435819e0d744f943fd8e7a2b0c75543b78b5639821c0c4e909d6075a1a6c3b70e41)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e5c30541a38032005c00788dd103a008402f805900b6211c47c81a302262e444088a090b6a1744588855b109523e600c80b9016609b45c8879891bb215441448bf8cee214a42ac13d0f3120b6414882d10aa1bf400c800f002e0e0c4298771051a20b442a86fd1542003244fc5c509ad21f63a9872090ab36dc416481396a2214a3edc019001e005c3eacb4910391dd63aa87748f6b2e2426b47b19c1a135a3acc31907911a5620283c8845316d4114461b8ade2db223bc449089e0dd453644098b822f5211bc507016e1a146df41998e9a2b3c67440958a3615a429f400d91f206644a08237012a264c053803d135200344d08e6111ba39ac2e28b89113e0f840e0400d833225040068095846e2cb46ae80950ea2268204ac237165a06644a080951cd611dc3ed8409113d11de28e8d5d0e260e244e28acb009a278423e87451406159c3804409846e2cb46ae81991282025448988dd0e8a26a41f781c082c7058c0e180451c4d08de0cc8941125608dc4d08409001b264c053800d135211dc7304409934a06644a080951226171c1f18377081204f443e8b25133615943ea44098332250404a891307c60ddc6c6899b08122c9443e44098b8e15cc4fc854508c625dc45f86790c860a5c46e42378332250404a891312560f8c6268199128217f404a891312561b9c44f8409132600044d482371cc1102644f85cd081239844d444098332250404a89130b9a0e0c14687db134a333c4cd8ab90a36159c2a189d113150b963848a18856302dc05e826a846f171473541ff82a6061411581ff136508960a98225030908163698e0e833323740cc8753056106663d8819903d624ac11b82e507c239ac2e285c1113e0f5404a8913113e264c61986e702fe0e0c1c289e1009232540a389a913c61c2416d820483d70e141c1840903d6101a172c9a105ca11de2df8e6a85cb1d54158c7b10e4108de43e89a511ba292c30d88bf052e066442b8679046e26841328b1d13260e140898af908d225c43aa8577089e0d5417780610352087455342379496186c45f88dd134a2c744c9898512ba215433c8297198e08dc4098271070a044c09a8c3b15f232bc44f846f0b6a2f944e4419983322692125c5b50dce046c0c58185149e30ec595860b05ca126c06881530056136423b87cb0f6a1dec3ac85e707fe1a520ccc2b106e2066443e82b105b626c44c98e190446215c50a824b13ae227c4d0811b0b6a14e42398772942b111c1c1819905623864150829f10262f5c05e80b70eaa09aa0ccc2b11c32215c750836903320a8414f8a4b102506661c581390252066453c881285630ac446e44f19c460bbc174806f055a13c2158c8bf1362264c70c8223012a244c4c2895d10ae285443e82b11342275c12f8331113e046c14b867915f211cc5d18bec856322fc50a887d052e1d4c4d88993012a244c70c8223130a257442b844706aa0db4125889f0cf2046c1748a4f05620ab42398bec942b386442b8a151d41298637b873a942b0db45594a118c5e0ab4186827e93631ec43a98b3693070a8430ec145071508a6114860a85cb16d4590422786820c6204ac227012a24ac20282e50da20e0c1c283ab0be20124082881285cb089c04a892b080a0f24172861d059223a64de83828c3b0b94113809512560aa420283a71306059c30dcac907050b9604a892b044e10141e48def074e0e0c1c2810505060124409414d95d61c4c53b83c9021637bc4c14095844e215c53a89a90e120e0c1c2804902260534740899b12ba2154172887d012a2c6c505889f1026269446e829f050222fc50a86790da208c466384431342176411a8c531c2e26c2221c7550b8e1c8204ac2e510fa089c1c183850092215c0a68993012a26b46648813020a29ac2218c350eaa17962278449081e2962221c85713ae30d204ac99305ca21f41c28113076605344cd8491117e2c4452985ab08c602541118aef030a25c40a58443003623a46648721186a186c30e4443844e0e0c1c2804910ae0544409824b05022982172c227070a044c0a6899b129604f444f8993134a2c4457b85ab0b6a25c45d889a0829b0e1437f8227029a24ac2028383175601242f88812829b0e0c5618cc9029a284437f822710ae01244098bab02ea2c341f0840f08222de420689a905ae1c2452c82f505e6110c22782e50eaa2682172caed1352148c0e886ff0bfa1cbc2e885e505ca330c25680a301dd110e22180eb1b7d2b0e0898a1113261bfc113895d070626b414685f1117e23744d283e1082219e44d48aed15f21c242378cc70e5e1cb46318f6294230e140a281311026146c37f8383050a1b743d8c7111cd5053637f816f075a0e14525838302722b240a6422792822d1c4c980a710fa284456189a110ae1d1c387822704c61ec47354b5b82522dfa5a3ca11158626842e38747138528464a08ac313422d1c0088b5b014e264c098851f014e264c50885710b8e374a5adcb4713522b0c4d0894110fa00f42b985c713f12d1e4d48941168e264c5a4c0a700192d1e1c28145102626b44a08385027a21f43ed889f117e08cc5a44ac3968e22fc4a08ac30e4617f4370801310fa2d6c44f88dd06ba0c4c68b892b07c238347354b5b95861b844a085fd0e462d1c45f801310fa09045a44b4792822b0c2fe86e10002264c1c281450262) (ReplayFast.packedGroup 6 0x20b402d860b0c1e174427b84db0baa13bc384890d0d1e14ec51184d7001914ee710805d1082013c36d850d0daa12bc29985310d9e003408e84d91559136e4258019001e005c4018a1d0dee276c1b544d7856a20843428a2089670064007801710060cee50e88f88457006400780170b26028440e80a7106a1d4c38987210f6a1c4c0f540a1905202841c1822b0046212c28d80b900be016c19d85631cc217da1e7c28d147e214a19dc28d0df6204c006422b834614ec1c2421b80ea2eba050c5c10046212c0d18567107a031c41686e70032164c0078017004202e40598839108208ac423826f06760e6421d839b087e0ccc0a78153043622fc0508d8f00ea319c4ee8a41006a128a050c0bb017202cc00c800f002e00c40e083d1014220440f98b628437006400b800f108e20b42c986e7018e10fc1aa80231096068c2b3883d043620b402e80591072210426d807510ae208434083008437006400780231096068c2b385930316044c10d433b905a0e3402f8019001e005c1f783e3100637cc37b859a8457008c42581a30ace003c05c80b3045609ac0a1821a8457006441686e70b26008c42581a30ace20f4063805d00b220e4420822b02262bbc0c5882106e2111418283e10d02136c006422b801e086e23e8b4a818f00642c981a3001e005c01080b3044608d44088829018e160426b85c3014220c2063c0190b26031c0c0882d029e003c00b8021048220d4116823f0046212c37381a3107221042b3881d043620843cc822b10a6388c14889dd19222ca419a82ec845720b441c884105d62f1c71188528437017402c8a2c818f00642c9882d0dce068c1cd839d018e1604414800f002e006401081dd846a204400c852718ca0e12063c8410032003c00b80210b2608fc027822d06761e043de83e1046a090441a82230046212c41681a3017602e405984930ace20740638b6310520f6c53b81ad020607745f3818683bb2104027877b0eda20b441c81dd00d227720eec07b00520094412844506aa0cba063c019002e003c4168063100628743a48a610d5a112a011c82d0dce00642c981a3001e005c010854702ae15fc2bd83cf1006008c0898d0b030a20441208ca11069008e00c800f002e20b437380210b26068c2a3857f079e200c2bd8157004619240c440bf82ae1b9c592839d06760ad460040238032003c00b8021105a1b9c2c981570346151c2bf857b0456153c2ed89bb04360f3c4018493017e2c941cb86cb06f20dec0118821018e0774259892b148e08fc53f80d10c1e20d42d588f883bb121c3c982bc818f20b402f805d0572215c3418e82804720b441c8841004502fe00c800f002e008441686e70b26055c0d185470afe15ec115854f0ba2086c1e7880307c202fc42b86f50d3a1d0a05fc019001e005c010882d0dce164c0ab81a30a8e15fc2bd822b0a9e176c2e8821b079e200c29388391082013c259885311de18ac49580bf073a27bc363837906f60ddc673833f148e1d8c30080c7019e03443c58441030a183c0ee87ac817f208431583e10926210419d89f3047e034430785ab0d0a34fc02f8059097602fc39e86af0e8512ce3228019001e005c3b8422b905a1b9c00c800f002e00840d1821b079e200c24981570a8e14343668517164a0e741f0822b0bb61afc11f818901a2183c25987710b561b24286854308c62372259c4b303451afe19d882d10722104027877b0eda1afc0c28189004e277403d46bf8032003c00b88030c93090411a87c5106908ae41686e70d9a2c940ab839d0676145c364850d0032003c00b80210346086c1e788030926151c2a986bf0c920ad415b887d0456291c4958187006600d4489492b805200ac489c63f10a508ae41c804f0456081c0138d2c90fb08fc6ad474b96a200dc31d46bf87c2068c42b84b38d3a1bd405c87431bba17d4259874a879f124c41681570bb2348441d854f07fe100436686c5073a3374327868f10ae30046ee8e150d06208210dc82d02ae017436b86d10e061c3c42d8cdd0bb220ec347854f095e1b34006864f0739068e3e383cf0032068c2c9800f002e008405c805f00b6044c414887d1096156c2e8860b046a244c40886f718ca216c10d85f70a66165c35f4913822620b41c6805f0032003c02d8017141a34dc70f881c90fb044c4168019001e005c6858b1118ca20423e3c38510511f1665088108c0320e4420804f0f8e100c11f87c5030a06240138760879f20b437380190346164c007801700420f3c4258601022621f42d5882d0032003c00b8a93103a22bc2ec8a1c90fb006400780170042068c2c9882d0dce0f3c4258601022616ac26b8a57103a029c45788350bb21c843a48802879f16ac00c800f002e0f3c40e80a7106a244c72b86478da221f21e7c05f00b6156c2e8882d017602e40598a0d1a521bec37b8463001a216c10d82e516c60f3c033872f0e620e64361864711bb18ec42943cf8da202ec00c83ce8d7f02e405980bb105a1b9c1728b630da2006435f83cf87c20f3a300c5ab105a1b9c05d80b901660064007801702ae342c46e8185102228e4300854f0a1a14fc6328828922702e402f805b0daa1b645a988f98e921c8246ec8af02ae2c023ccc67910a5068e00c8017001e237440e802100b2016c0d181a90f32088c12b8113102216d402f805b1622)) (q (ReplayFast.packedGroup 6 0x2f6c08986f518ca1bdc44780211022342c40a46fd906e1bf438b800f014e20744818c650e02204238bc0a7103a2f4c380c3d70fe51bf600780a7103a20dc22f846109aa1bf4380890316722f4c12089cf13fe30dc1f78815184e223c37f8a028e03003c05384d5022631944088233186e078c21d8c27035a2af237ec00f014e207441b84d50b56240c0898c65102208cc61b843b030a309c1f083ef029625fc44746fb801e029c40e845f08c220dc5018a330b2a1c3c4018c25186e2ce4408814312051bd6007886d014e20742fe880309aa309c3a386c79672357235fc5fd0ae62ce44e346af801e28cc38784d511f2211c55d86a58df21bdc4478b45102914a634285070a511a8e11581d5059a02e2322c6a108261cfa11bc645046d0536322814c85131914144400d8f3e003234fc84900191a7632289ca8d271e8400646838f820032072c0e500191a066fe800c8cff375c00646679a120032332caa300190d461a8800c8cc7362400643af875e0032330ccb50019197e3228e808cbb3a94006465b9d26003232cc64515d91936753800c8c93397c00646478d46003231ccb030019085e10b800c8c6f197c00646019c6600322e3ca510019166e511800c8b271994006453b9772003229acd3d0019136e63f800c89af1f6400644b399a60032257cccb0019124661c800c891f2e1c006448b96ae0032244ca850019110e545800c85a70b4c00642cb85960032163c2c700190b46168800c8853122c00643dd8d3e00321e7c65900190ede31b800c859b0b3400642d98cb6003216bc6f50019095e37d800c84571a0400641dd8d0600320eac6fd0019068e33f800c824b191416b40cf8c8a0b62063c667001902ee330800c8173198c00640b38cba003202fc69d0019017632289e080b7191431c40598c8a1242027c6450d49008e322848e8033270400640178c8a1c02007c829016602ec05c804f1472008c00788190ae62152007c82d001e016c42580b3017602e40278a3900462d145b1842d105a0e3405d80b90032171c3898d5d0e8e10a43ac400f80b6212c05980bb0172013c51c8023105a016400c800f002e20d402e859302ae1d542e384431aba033c50e405d84ca1c5a02dc0b3017602e40278a390046146c2b28e570da2016c221883480b7008c05980bb0172013c51c85650a36395c37b885b002e0f7402f805b0ab607542e8882d071a10b46bf84290e1229dc5b1404f8046017c02d8527009e212c02e80a7103215b42ad85ed0fb6216a02ec82d0dce008c027884b106a00640928593001e005c0d1881104be031c3ba8723105a0e3405d80b900be0064007805b002e28cc21582e5121a1744347855b0ad620f402e81dd0019017602f805d00b62fba0eec82d0eae112c1aa837110420ad431a41a38046013c4258125001e149c00b81d1028e0e12092c05900b615b451440c7909600640078017100617b426d404f8a4e00640078017009e211c5a48019002e003c0118803143a1d1c2448720809f008c4168019001e005c0278811018e164c0ab81a3105a006400780170eaa049464241a38032003c00b804f113e2042027c1a31032013c42941a38a1e008c4168019001e005c0ab811b0a6616ac3aa84b3024b3574067c0631465013e011805900b609940d08a2b02262bdc41e40239052006400780170042008c027881d019e16d40d1838502262c44425856f107a2bec42940cf801e005c00c881100462e443e340c784ae016400c805b17220682050c2e9019e0baa027c829163a008e00c800f002e008441680bb017202cc02f805b0b26008c42580a10d9a0ddc5b180c710061bdc02781251472146c2b185d10032003c00b81dd108e090411541dd92b632840ea4125814e14cc41a85ab0965013e05c80b3017620b4050837716c600640078017018e200c011884b0d9a164c0d18021009e159c40e80a7183220d4408840b0f61013e41680a10032003c00b80c71006008c42586f706f60de436585930346008402f8839009e016c41e85810a4e146c2b185d103ba1d8c3c58125046a08ae1db860a83bb00cc01a88bf1225031e05c80b3017620b4050882906f60de436686c70046212c37380190b26068c00780170042031c70b872f08020e4443e8a4703ba04740138119006a28e4408856713e220f445f83cf1cb1077605d80b90166061c035802b107a14d42b38a38818f02e405980bb105a0284414802310961b9c00c85930346003c00b802100be016c2e885dd018e28e428d85670ac620f437d800d04560774416837b06f21b1c00c800f002e06140c5839100d601c43968697148d08ae011884b034602cc05d80b9018e28e42b3883d00be174402d851b0ac61bec0068019001e005c01085dd0baa20b405088290dce164c08984af045616ac5a58463079e0e22257c019001e005c08c803510220f3c4f8422b905a0dec1bc86c7107221040278019001e005c67387630f16049411a860f09fa13e45238c8113921a4c39640c7803202e405980bb105a02841bb8b6310521b342c98be7014e20d429985ab0ea63572050c8290032003c00b80210b2620b437380a1103a029c41a81a30b02031c011884b00ba08ac51984d70b5612cc2778709121a0b9434785d10a761b6c28686d5095e1b3c326800c8a77017c02d86470ac5135e05388351096) (ReplayFast.packedGroup 6 0x189a2c5c5bf12a90026004858a8de31bc4477424b846a092a379c6f30f451ba63788e108ceb1ba44b143398de61eea0fec709067107ee0fe81fa843719d410d41638b86058a48cc2931421242602a891882172bac08542018dda080247ac571121120ee37789208dd71bac41d47578d0a23d21b7c2130ead004e2b7801284c309841b7490d8dda2432172c6ed05c919162b8893c8c4b1d3432245e3816e178a2fecb391c9d15e62fe85788b0317f42c0457b8bfa15ea135c5fd04d509b62fe826c84df17f413745cf8bfa173a2bfc5fd0afd142e2fe850a8bef17f42fb45f58bfa17d22fcc5fd0bf1000631280008c47188c00046218c42000230fc61f0001189e313800084c7098c000426784ce0002126c24d00010946128800084a7094c00045e98bd200022dfc5bf0001185630a800084cb099400045658aca00022b6c56d000115ae2b580008aef15dc00046138c26000230cc6190001142628480008c2f185c00045058a0a0002281c5030001184630880008bdf17bc00045eb8bd600022f6c5ed0001096612c800084bb097400045cb8b9600022b9c57300011d463a880008e8f1d1c000474f8e9e000212fc25f00011d563aa80008ae315c4000495d8b822552276c4eb09da1c0c387872b1311256e5a4897492ab007c00e80150fd925063a98371105124f636c8711121124de12b84290171243e4878870924f13a4273849e922719dc53348bb917618ac4c0490f814e25d247ac37116b123661f7897a917713a4276865091371ca43054879947e2b5424b8bfe90b71f541648ae914d5215e42b80188cbb2d4432e47578422083c54041f184ae10a469b40dd81ba1d5c0f8485382ce2a92426c6851b25210609e8386907b07546ed452f95ca0bb4037876689430a7c163822b16290d0e13084a086770d0c724424994d62f643ea8793166a0682072c0e50cb60234246410d859a2d7c3c9866680430884224400186763d04000893d0ea6043447a802111b2092448784f187061e841d184af93c605421d1c85b073f093c3ac42b187060e1402489e3054a05440c686628493008445d82490ce60e8a124c249004222ec19d85ab021a263c47a899f16ea0e7c24982b1132e2f9c588439f949225b2158c5471176226c2d5898f109a25544be896d0562267c5ba856f052e21e408d853315f208c41128e21073e331c278846f06ae32a219dc001127a1d4c42042b1895e095c5be85ce8493008445d8001127a1d4c08689a3143a09244cf8bbd126d0926000893d0676268a086c83d1c06214c000c00111b1004e21481688003267c01088bb0026243c00082970cf20d7417486f905560ea412483e10fbe249a000c021117610b447a89a30dc204340008879131e0c4c49382b113e2050c2e681631ced0ac644d8c1f1e89004e21686e70a5e226c1eb82b11346004c43c8c1f16090ac62978913124e008445d829706ba1c8c56b8c610e461c4c6ae82b1126f0b5c2e785971257017c39c452f91ea244c4938713085a1b9c495852f002524ae43c80a71636263a489c02111760f8c3ef4021948600823dec56708850ac64d18ce31cc1008647a89ad056224f443c80a7131e008447a42b191ea26b4010898f0f7a32940e889130ea60dc422784470562084c06180e301d6267c4958383051a24dc3ec865b046e2c1c4b6493781860dc43a98447126e08ac5108e7700be071c2154937819e30345af896c9257305447a49139db623d23dec38511e9008650580211d721872154c7131b321014154844906d21ef2484cb391bfd240e3ea81a891bb0edc45fc1d50db9227e51d80231ae905e60bc888f843a0844225485b8f42111c20687d490af199c043879290ab1e4c226419988220662429c7531279212e0b583a6909305ac06148418e4220f63888e769073120c3778b6486df0dbc3a045e585d60c84176400f801e179241ac00f1a2911de00784768bc7003c2f14831801e2732318c00f0c610fee00783fa905b003c49b44c5801e1312349c00f0d2520a60078a048d03003c3404825801e3b0a2ddc00f0b7520860078a9c837b003c0de4819801e2e3a409c00f1b79200600789028fb7003c78247d9801e29d21d7c00f075d1f560078ea08cb7003c32d47c7801e3ad22e3c00f0b8d1f160078a588f83003c60347bd801e2b323dac00f1b751ec60078d9e89af003c26b47ad801e298a2cac00f0b291e860078c3e88b7003c22d4461801e118226ac00f09a91e7e0078a7288bf003c22f4799801e27923c9c00f16f11e2e0078b6e8eeb003c5624771801e2a6a3b1c00f15290d1e00783468eb3003c5534757801e26aa3a1c00f14d9030e00780c28e2f0d0c16a4701852e3d1a37ec48518dd1bee47f8e0b110d1bd62ee8c590c151afe2b385588d5f19cc48446a581f621b458e88368b23003c44786f90b29078e00780fb10da10b426a87230dc2004c35f87d481f71bf440181e3022603ea0f1c00f014e207441b870f09aa240c2e681e3184e2c8c1c489bd017a10740e58a7683c7003c38781e3102a1bdc2ca41e3814e207459c8bd30df61be441f888e81f71fb4053881d0dfa20dc3578b39048216ac30588030e2e10ec10587c908820cd430780d70f0220043be8a4d17a6078c0c280fb0b22179c0dd86a50df51abe00780a7103a200c0bf845f08c21abc48183b31406))) (q (q (ReplayFast.packedGroup 6 0xdbc3ac494d8bd624aa301cd97131e180c43a8989132223544a68995007a24e454f8721116e31b41d1890b036616642ce89e70c521b7412b8383131a101c6678922929b26244bc4603931e05fc4a688b712b624e412088d50c0626244bc899508760f841f483ef1246242c389810a92f31c3c73089931255256e4c4822b06e225e42278447016e02d407180eb078e196c35c805f085525360d988d512b60d7c1ab898f13220a5c33c8989108a25342c187110e4216ac2cb85c51256225c4ca82350dc23d3c37a8cc70c86183c26c887092b7263c46a8991052e19e44a681b30b061c4439085ab0b8a225c11a82bf198e190c52a860f09b2256a4cdc95b0c1d17be12985ef0001180e1e883d70c06248a4bcc44f12f2111c109826a846f0dcc11b499799f20bba4c9c5970365263e6cb80649317174450385ec931320bc4c849858bb219d231fc29b08da18fa4c0ca9f10e90f1e38981eb0e41089e22384490f8a083c1e389ad044d25fe20a87710f8a099c227497b8f26099c007497987062f5c6e04977888e112412987c484bf0e0c223844904be094c0a887c513c50f9e1f38d0292eb18f45a88629117d25c612b842916f925b608981de91d3094c13380c28697070c1a58e0c80cb01944b18720869723541e889230e2623c41e6834b11d1233628184be90ab14240004719856a01d410d8635178a0a541ab835f0e35180e30188968c33142430c885487fb1b4423b8447119a1d62180c6f707f9022e045830081bb1c640e180dc92cb16fc2d349638b7e06ca261c6df0dca130c4ce826302de2992261c6e511f626742b684c2811305bc13281a901121e4c439495f827a06923ddc5a30bed130e58589df02de3d846c2812912bd010628181a30ad610a402084c28d7f1d5413382530f7509a628d825708521afc0d182688f9f23ec4ae8995028639443e787510716090446f8de506ba058c22083d1125925760538c7111be287439085ab134e37945de85990b2e17142df88a1046a2c3c08d897316222674570859a92570b5c49548f98396078459140ad84ae146c05646818e1e23e2297c6810d3d025604a852e8497025412547bf812a1efa3dbc0950f6d256e04a8c2881a702540694955812a287a004c095001110d604a8434926b02544e446e9812a1ba2493c0951a8d247e04a8b8c9227025455740a5812a029218ec0950639243e04a8d26920f025461644f5812a13d2122c095048923b604a8d7a91b302544ee48d1812a34c245dc095185522ce04a8c8090e3025450b4765812a1d923cbc0950f2d1f8604a87e08ed702543b54781812a1e023bec0950ef902c604a80b08ef702543bd47dd812a1f723b3c0950ecd1fb604a8bec8e37025459446f1812a27ca36dc4ef00c6333c1568bb2824b0a04092461184ca18822d3cbdf0b4b007400f801503c50e8e1d187a08b172c4452985b508c615dc28284b88ab302540ab81ff0de2061a2aac59f1b2913b62d285a70db913ae43080a71191132e1b88446899314141338000898710a42b584b6862b159c340825708522df441842698a0615c42f48429106212da0acc297092102be28d871a815b10a435f40a98c4203ac30f4095815e02b44b18935015209a42f6898912b602b405482690bd2056404a851b1a52118c47a89650ce2249a134c0ad18ee05644b180a9012a23b4310861f01d6140c011855b04220c5428d8ab90a7e04f41344315815a31dc0ac861f0a060c520acc963126a02b4054856d0aca243a057c58b015b02b44bb8870815b23b405689ad149637a43f640ad916602544688bbd130102a64bc809502b2025426584c9098602bc05680a90cd63262274cb390c3e140c3558cf10daa1ce2273c62b0cd618ea010c3810e42168410a8020870316fc30880210bf5056637788bb012b05644c4870f012a0e044ae8720870305645e74095812a0c564b284cb0992130c05780ad015225d464c84e909ce244a0acc6e109da1b841c088ed0712315c3628709123e0c5404a89650cee1b8447684cb0992130c05780ad015213ac27484e7093e1534234815912ea095c28d86650f8d0e0604a8965062a0a3433b86e11e9e315a18ac4cb0992130c05780ad0152326204ac8ed062a068c04a431592c624d416b81d5131223644834095870202544bc831512c624d42ac897512da2cbc4b886e109d613a4286855511b225ec0a5890707c20eaa18ac09512f20e042ac89750dc2258c49a84eb09d20514098813d03c621c41db83150c8a289c36e409592c624d41c0855912ea25b439184290a36157c4fd821f012a21c43248145026207c431c80fa8c932cbc324853e812b04f404a8b2f0c9317dc59c455992c624d42938b488703258c49a897f12ea029c43885590ade0e044bc455992fe25d44c484cb0992130c05780ad015219241c08159085215642f989548c93132c26484c3015e02b405486db07020564214864892ff258c49a896d12fe04f4597898b12f21b944c2498b8a3625c24c2c963126a25b409e84eb09d2139c2a6850d0a7e16ac3038b3892ff262443889770e8e23ba4bec3e109b525de4b18315126925c6418854092db15d42b8831510e1258e275896309ce1d4c4b687210b56181a4b1c75312c625b6388895492c7162c390493d8bda1ce2477c6451c051eee061875907ba1ae23d1c57704ca) (ReplayFast.packedGroup 6 0x27e03b888b110a05fc00282db013e0e24441831311121c4c06d82a500360a0c591803d0ae62cba06dc17f009a00f42b98b390a8903562b98b3913f1027e0bf8099827a00f203bc885000a09943aa844f06aa01e41c28113027a225c2878383110622743f8828d0cf22b5c663807680f3292c44089ad102205544a34077910a206c44686e7022604e40948a53102209c444e8af708e61efa036c5bf112900de4078874805f0da43ea402d803a007c47c40179aba2e243bc4005800a0fe41f783e1005a005c01b802f1152229445587531892292c53b894b15a2083c23b402f800a0f841f783f9005a005c01b8d07000a0f841f783f9005a005c01b8941005d00de434886710be1d4c1138862805f22a448b8753099500a606d88e2804b26943054017805a005c00283ff08020fbc2ec86e71e5a009433c867d005e22cc3bd80b118020ce43f587e3101a34bc5ae86c519ba1a64263868b00ee13fc303860d03b60764014832d11b500be01286e7000a17644838d61005e3374362854f072a00da017c0250bb2358448386e7000a005c334868f005e00de01482e6805f0aac1ca8d1f017500a633c828d070623da012c0250bb21b9c796854708ae00b400b800507fe10041fc83ef005205246b08395055a32242a785530d8a145c28a8cdd005e1f4440384870d3237345478dc9098e1fe401b8768805f358452687b90fd61d6c0dd8037052a00cc01783d91b92121c3e988090d32131c03680d50c16077c2de406d8c0e183411c85bc805317641c88f2d0a8e115c1ff840107f20fbc459877b0f5e01b4014854f0a9a056c1ca803908e20bb43ad849904f2181c30686cf048a16dc4874029816220343bd87af0fd61ee452687670bb21b1428785170a2a337401c81bb0d32131c345807700520bb446c8037052a00cc01784a707b201e2014c517149a14540dd850f0f721e1c3e68777123e00a41ce875b02460de42a48c9308f20f6404f849f00f3079c30281de80db10041ff877b0f5e1db445983ef0bb2300419c86eb0a2e0e545bd803985c60d9c14a8bc50eb5009637385d9000a0e44796802d002e0ffc20083ef013222cc3bd80b10fd61db43d787e3101a00e41ce82eb05d2056c1b3806d18020ce403c8d2f16ba1b140128cdd0d32131c345807709fe0464196406d8bb23cb4058880d0a8e115c036875b057a153436286c919ba09fc3458698857b1764796854708ae152424c86070c1a09146b185b7121e1e5c66887b6807300141ff84010bb21b9c7968099016220342a38457005a005c1ca8c890a9e154c36285170a2a33746008699098e1a2c01c40998bb2241c79d4039800a0ffc20083ef0bb2247c177890711661dec46c87eb0f5e0d9c03b8099065a261c01c84950233181c0ed860c80ef09142de860a805b005c00283ff08020fe41f785d90a8e1b9c0ab84571e5a0e442a7855310fa0e743628517090222cc600877b01620aac66e87b90f5e203434780bb0cd201dc03a88d915c60464019802d0d320f6c177868b065a0d9a03bc5d902ae1b9c2a98481000a0e441ce82ab002e153c3628cdd0d1e02ec1ff84011e5a21f405887a90d920af413986690c7a08ac45e4017800a1764373801702ae0e442a78553073a1b143278cdc802f00142ec86e7002e0ad433984df00ee0e4636683910a9d01de03b839c89bf176436489a90a9901de2728bb6802f137c2878723071a151c00b800507f20fbc1f085d90dce32246048391072a26a45db866b1252036c03b88bc93531b0c3258cdc93471f946ae44df800a0fbc1fc8723071a151c00b83e109be036c03b810f9eb2217a06dc863114a250447240778e2629dc1e482890dba043c06d80770f6a0e2226fc8e312462c74433430b928a09d442e40cb811a15d40d54077827a051443689ad10bd019e188830b10e1001669085d90a8e1b9c76c84571366300c398806702ba056c36287070e0a1a3c1cc854d05560cf4240864f0176303c334860701961dec0588339121e1db43d484df094e247c03b80050579032e2ec86e718061c1c76c854708ae1cc438289b302ba019c1cc833d0d8a15343278c0f0c0e0aac3478481017619a44d18d61094e137c26840c98192032c30649a581aa181a4d1c5d918061cc436287050a9a121c3e988090d31179617685e506cd05262ec8907029125ee3aa82650899241e2ec8ea8907b0dc441e8755088d20f63aa897a8f9f0b3441e46fd82ae054c3b3871b0fa61bf229bcce714e20e640a782ad0eb50a6608f84730a6e0a621bcc761120e0a441bc82ad04fd1376237893484bf23ec08488c10f9e097a1f5c35d052e2bfa12fc94b10fd042608483eb10fe029c4d4410989ba22844a189a307d621fc4d289ad132a05441c28a1d0212041410b825f1862267437f89ab80b61b7212fca3112f6097a30cc7550c31268e4d189a9932a269650589ad1b52187440149a387d621fc0538943143a268c1f5887f014e31c24d1c72109ba0fac1b88de5089e111c2df821303d6158413549a18342178c532499f8bc6030a4c9c2cb151118be1668dc30cb516c633b84690c76386c3218cb90d9218bc01981170a621da42d885b90fc120e60a58838849304a40b38248824f059c0938e9702e2030a4c7cb39015d25e630188f092b719c424186508973140c25c425d84ba030a1b7c7a11b32)) (q (ReplayFast.packedGroup 6 0x86406184270bc605920c9c01b14f6198c36f86f9038a23ec09384190186021c2f181a90aea261447541278036044676a88fa81d303a437c83ac81d303a404083e10036151c71881c511f604ec0d082130bc6030c20b831311c5006e00d816f055e15bc0888023042d044600d82af0ad2079c13c8b0d059204440948127032607164788b4911f5064e0f3801b04f22c341648111025207140b786ff0326158c15785690e6a25e4163888483cf09e400d816f0dfe064c2b18221055e15a41568a7b0586207426a82c70bee20440f3878a8587006c0b782ad024e020417186b50586088c11d81a102722212171c01b02de1bfc16483ac8587049c00d827907c20b0a163c2ad0b6a049c00d82af0ad22d240b786ff0326158c163898b11f50b1e4c581088327006c29186ff02de29ec36c85951bd2277c16486b5055a09e41f08127032627aa157c279055e006c11183e1024e0b0e0c9843a855f09e400d816f0352023404389df05920b3415780c2855b09e400d86ff02de15b44ef82c9059a0a8453280c3055a0abe110802317410a860438263035109e6439801a824f006c01788e50dfe05bc53d802f042e0eb45228f0305923d842b78023184604467b0856d02de148c0938111198608642d187bb154a07320c9c02f0326253c0c9802f11c9064e0c983b307a60f440f782619296220a0c9c16f02fe064c1308b1d007a042455288c684c307bc0cd86ff02de21cc20c8ddf018629ec122c88503cf2e4474b41938dfe05bc53d83d7128a07bc78b8ddf156a2e4474b80c28037091437c819300360b140f38279055d064e0c9826108b6012c15042618326091467480870493004423e8d7708fd064e124868512d608ac4cc8193160e26320c9c2450df22664124822b0d0a098445a8193102a0b1c1504193848a1be445a827903250a866f388f284c325ac16282f5160e2634163838711e509261248261048a33a416182e300220a82171c24519d202d43d680870df22054512816710a635140948aab0342098c2bc8a3700b613b40e642c3848a33a4043837315310a8604380b50f5a0c1c13ccd9b11e509861228ce9016a0392124c24519d20fec294805905990916017893b133a05fc479803d133204f41d283870aea0a346cd896b02ce19dc55082168473021c06141e7810e33a20e2c9df0a460b24093419f8586067c061811108321b541d5419f838a0b0c0614199808a00bc499817f0332021c674897311d600f444f83a512d6067c2b98165184a24720ccc045005e24cc0bf8199007a25cc674896902ce008c4758d4502520684555822304c622442bc85b51792330a0ccc045141623aa0c9cab106e633a2022c04511d501fe31385cb1751011651a804500fe00bc499817f070e04f409c803d0fde042416286f9055d01fe017893302fe021c17d8ce900fd0116017893302fe23ac0228081010e1fbc674829f00ff25cc03ec841007901160228de90fdd0116162829f060500be02282e3005e0bdc0c980870f2635ca022c07f13be0914130804504920bcc0b3814b00fe079c017828d0eae066411c82a100f9098603f832d0f8a0c14342802f03ce066414f804504920914179814b051a01f64798261130a01f2130cf1512e50926122807f065a1f141328199072225ec3aa85fb0b2e1e4c2848626848b01fc02285270eae15e441e407f85921f543a9800e808b098419c8245008a207412488f0808b09841228a5f0faa00bc0f3804d00920114173827902d605bc3e280c300b20c1403f83a1159e185c2948578848b0ce452f802f048a0124173816b0f8a030c18283a11ae10ce6017828115321f14196c40f109509161b88339068615cc18282ab065a079c44f88150fde09fc0a582e7033209121a1c339065a079c44f8a5f0faa0bcc6b6814b0f8a2a6418287ef102a0aac13f433983ce227c02c832d14be1f542ba8ab71ada1e7c3e28a9884c31a1413042f9947e23da130c02f05f2079c19c834304c2012402282e7033205bc4ca898d130a09944bd81ab0f2618643a04261805e0bd417c81e713be26340cc8995130a25ec3aa8793106a1424051826086870cb41b3834306d206644014369805e0a7c0cc88fa8687079c0118d75067219a4017828d06862a844cc434386d215cc1a1813706f10e46132897b0eaa21543c9437984ca00bc17c897b0f2614245d44369930a079a1b3c1e7004635d419c802f054201240cc834311e6261447d434384ca15cc0d54339805e25a419683390fde0a844754339805e0a7c475432d82ce04ac1734313982615ca179ca6b12050b9e53587d503410b8e01782f3010e1e4c1d342c7825604ec40a42bd821223ea017c753005e003a156c08d0aee06a2017c02f10b509fe24186710dc632da13cc7d5068621240d24245804635d40958239902a1fbc4c28802844f165c2fa41e7875e215a0edc26304a2030a0ecc51f08bd06ee0538527007a2872091c41b1c1902a637b856d06021ce405481230c41052639c873d02471e2c3ba8353085d046613185050001036e1b083590ecd03561db82c7126d027e2b885030c4d01de3aa844880db01dc42e815700c622240028713013e222c3aa806d0e41027e03b885d02ae018c4448005014e17f43a88d5c80ef00140bf888500ee222c04f8881135a036c0aa80d50079036e5c5894703c5) (q (ReplayFast.packedGroup 6 0xd540cc88a3051a236c33c82e905560ea45a881d4833323540cc88c28517230c0c7841111be101446387090dc20f8446a8b1b0e5e17445058a8710862f5213fc51b0ace05c213dc74d0c4a23a4311427985562eec166419b8ca2195419e82ba831b06344f841938a36147c36a87b5070e04f459387c6831f2324461818f11aa064c0cd4249965e2f52122c4091cc1086616883b7034624da0f3c23319d507362e885d9167215c43a885030c3d06be34b82b307e236b435d8730833f1d44390419b870623540cc88611636220c119819b11b60a340cf8385022606140a58b510cc5069e0d189370cc1067e26287f3028a2b2c5ea419b8262278c1c340d583ba03520ccc9ad02d60e120c9cb1d1185063e461818f0325065e2318a3e831f13ac46480a70a4e0e0c0cb82db007a237c37c894b070a220c0898139054a0a042f889df075a1e2c46b814b031e162c3728b66832f13ec2754193918613ac46783830277064c46b89df0502292c09d838483270e140898af711b506462df8bd482e310a4221817113f506360a1816317a905c610f85f682d7282c0a287f282bf230c4418349070904ee09c87f2825f2f54095c5c10a3a33c2092c5c1158d04465a488d481df1d5422740e98aca2832073c55f0ab6167c2fb40e58d0a039a04cc5eb0b7e188a03fc68300be068c24680c680fb19a43398682808f3d2c4d383831182011c146807f01322d444b9856f133a15dc0ea807d01ca3a2c0cb82d3075903960ea86e513420a3433c8f0d0dca25840a58c8916ca174c24387d10f2e331c46f4099918201fc4b9828d0cf2149c07284c301d2052c0b7899d16ca2cec24080611436026451f8463097103a6460867901d203bc0d340e99a46198c5de88de81cb039407481d50cc6348c7af40e9918219e4023842d0cb203a4077c061167503a60d381a9026a178c13640e5918219e403f8973051a149c0a5816f1676267403086e516ca120450d8b510133068c4b9407f851a3d1a03ec19104f6348a023c16b017a05fc023807f010201f203fc04702fe0264109804702d605fc62a807f034902061d383ab024a0752023ca91118205ac02383a707560aac0ea867311be0d741748297134d011e54888c107c21064023407f8aea00f2023c92d0fbe237a022c0b5041e344a021c0450222098c04380b501d205fc040803d11f61be400d88f111ee151c07287ad0a12016407780470a5223ac03f804310720682021c01b0322010c5fe8a7b106e0aac45a407f84c601fa088c17f010200f467488fa81d305fc040803d11f601143a34081808a15cc040812f031a03a42848b390ea2189a074c12f02d6020409d812b106e0b1400d8547018603a40ea83b70c020d4c31b40e9808a03a4040813b025620dc097816b0186044459c82c50ae6057c3b1834505fa0a3417c84630a7a1b6469d415f808a23dc0748081027604ac41b812f02d6030c59c82c50ae61b4c5a1846302be0bf41a0828a82bf0a3451f412f81d201142b982a10352299436881278ea2380a074c081027604ac41b827111ee239c00d8547071a0b6c030808d010e063c4758ce90cc638c447d862b0cda120c33a85df17f2194425186970d22119c15d87ab0fc102060748045010202342b98b3908fa1512074c0450ae635ac0d582630186044459c8a931a75039e046857711990116074816b024e030c04380e7008a196a073c01b01ce23ec2ec86e501d2052c2a786c50e5e0f8409741278036039c47d80e902d6059c0938c2511c6105c097c667130a2a32093c01b0a8e04440468081091a23ac41b89850c71044616487ad0609039e6748111003603a40b5854701ca011604388f70036011407481670a8e016407388eb17fa0aac1b9830481cf021c2ba8ab7097e20dc16280e682231a1400d88f701d205ac2a388eb01ca1eb45fe82ab19d2021c6dc82fc808b23c4074817f007a04441d08044822303a400d814b024e059c5738837022202dc0bf80e911e2006c01e88fb11ee05ac2a380e500b22c1c475804d8a5201342dd404591f603a400d88f702d6059c2a383fb01ca2c1c022411181d205ac08880c2824f23c437c8f1511f504460bf803d1b6a23ea074c0e914d20e9c1648111110a04bc3188b91024d044600d80e90c9a1bbc0b881111236057a088c113022223c42da8b11003505c60888ce90389049e00d8547024d044600d80e90c9a1bbc5348111106e04ac1d586f911f6057c0cf8ed482bf021c2f181a08223006c074864d0dde0e9c15580810276069c2ba88eb1b9623da074c0e905920b14088815f033604be44282450d6a04bc06188370a3e05c20afc11101d20b14164801b0a8e066c44286311722049e0d281a1011a15e2088c0e9059a31d407482c502221e2c122812711e216d416682ab003623c4287878b0a8e01642e481990a62118c294412781d20b14088878b048a08ec0438aa511c60b3415583e1104e006c0bf838d024e20dc09d81a70aea23ac13f843d032606bc0d8815f0f1e036c46141938b92059636586c3077d049e07482c502221e2c12281d1010e2a94211812b146e073409582491595044600d80e9059a1bbc164802f038a059400d80e9059a1bbc16282c9106e049c040813b0832267c0d040e9803603a420b8421022103a6074802f032620dc45a86df0df207140b2c12b146e) (ReplayFast.packedGroup 6 0x55c45784f30ba20f84394873f11bd04ee09d88d501022314373800b1192292c1c1803111b619e414680e904ca1d54224844f06aa0d140af41758082235a0afc3e10aee0bbc56b80610352052c10e839b018605f436585050852265a09dc6790b6a2c4a074c38311b60a347a388ce80e301c4074815f02762ce4281800b11921d5404f861f04a609142d08720827703a4281800b11921d540af813b0c3e17a45ea413b967203a6461815f0276235c07481751105063e45180d711b6063611a8ceb02f5035e28d864701ad05ee33c86e7056a19bc5ff8e3b090a1f4429b875b19ce0cfc148839d01421bf20bacb1d10c208d404088c50a3604444658a0b070a0e0c3f98031022607c4146827111b619cc15a862b05d203b419b8ceb0fd904ee040813b118903a6461852701d227c20afc081118a15c42b388d70277001412288de825f26b450587f28243146c06bc1f1165e035a088c47b028a150205ec0bd08262984113873e81af095c13f4071881201c2065c68919a102a61f6839a8017002c29380a7007a237c3a288db085a13ac05488c70e26020446286e71186357467b85ab11462f5433c85c50b7e16742cb8883157a0f34495823b051218ac15a860b192a19541cb854b11ad002e04088c511aa032c3a8874511be230c00288d7001604f42b482488017235406587510152231c4618081118a1d1446f83ef031a220c11d86e71196208c430843f16e603cc06b800b1225035e11d843f087629fc06b8d6f031503ce0a982010bba0832005c3ef03ce002a065c0a9118e1c4c68c8bd4815f04f406540a981022314054883f110603cc05788610b9a044409d88d68223230c0a185cd168201c603888ce815f230c0a185cd0a4e02ba079c081118a02a441f815f07c60ddc373882311aa029c1cd8399066600d42d5803d025d00d60538d41198a1d9c3c4878f172614c4299803501e60482054c19101521b640dd871111aa01c447a88ce815302a446f8127022102a63a3870f11b62f542f580a911aa01c42748571119d02a64958081118a10b427580a900b22c1c467878d01ca228a0afc081118a0ecc5bb81ef178605ec29381430b9a05d403888cf0ae2057a0bdc42d11aa252c27541758b9a149c04088c507c60ecc5bb843f03de09040a18861015f02bc467857502bf0e24074c8d501d2230c0a185cd165e151429f847b0a3e389c0e7873281d306344614071918601c40dc80e911ae04bc04088c5000a1d42074c071118e020405788db0926146c0b7815f01d22f520b7c54315a60e220afc51b0102231405788610e2619dc46588230226050c0a2813111061fcc349823515e209c43158d9d030a1d2c0a7829c80e3020446280af10c21b9c46d85270926232c41183771262230c09d88d70a36398446f870909de018c48682e5105a053c2b2816f00e2118c23684670a86254c0898143028a04c434888830fe6128457888a280e30cf433b8a6f180a129c24f807102bd05be05788610102231437388db118604ec46b851b092620b42b284ef121a0cf417283f9126219dc465882311922c2444181430a86118c7a68a6f03ee07d4602820f04de127c062815f8c9e1e1209dc081118a055c5a2806311be1a0446440e98a3a15942f48799140228f2057c0af11ae124c04088c501d20014097ce6111bd03a62b9812e815f124c2b480ae80671bdc0744027804e00cc17540c186f6030208cc35505d903b6373867313f9039e1bd8cbe81030464073818f033203b40c78081119e2184073840d11d20a2c14682bf06aa03ba08cc18f0102233c145828d02f600bc451867d11b638b432140ed81da039e145818f01ce237c20886f90be2230c1578ca681cf0a2c0738081119e0a340bd88230232228c0b7886101a6236a08cc0e702960a2c0bd82db118600c40ba8f3481cf063c08c8a97118e1c243918081051605ec29383ab075a0f8420782811806235c09d802f059a160401180e682770204467828b02f6228c461813b02be2c3c43041198102233c0ea86ff130a235a040c8c3031e0a84145808111be1be41618ca68103063c1568861005e228c15188d705420464249828b02f6232c411816f04c216d42ec802f0a1e1b941d383ab01020aac0ea83310ce6137c32985310c0e0094114869109b2326a156c17b0546235c28782a102320a2c15683a7050230640af42ad85160ab416d88c3006204141c242ad82960a8c46b811905a20b1c15642d182f6143c37286f91eba237a163c2a105160b0e2f882af870a012408287f285470a84145818f0dfe2eac2f887f300920abc2e3838505450abe145828d07610ab6151828a8543063c206840f02320abc15088610a8e104446f8405118e1c243708793018a0f840bd838d0e5a1cbc62985d1055a088c12d8883023616d460c81851c4214340a5831d0d2e166a156c2ad031d0a863ea82a0855f063c20888df080a231c1f08c1311ad0a86745861a833320f44514119831e03b4206840f11d21d5415040ed831e1d542248199088d02261328577011211242278411081e1e4c07681191bda189a156c40f05421d4c0c742a18eb2113a145c38311850666129875882df05ec0a5816f1e6905ee46183831186063c14582ad07521bfc0cc83a7054223544f18b1d02f61112156c8d511860e141c1828102d50a8646183830516))))) (q (q (q (ReplayFast.packedGroup 6 0x11a42298057013a08243d487a70f5607fc367827d0eb603f40b587e1019208bc121876681930324307416b8c5605aa0ffc62b03fe14643cb80ff02d71a345a8831f06360a34720816a84131b8c33b862b00ae05d4229846908ce06e40398651092a027424b84cd0ca611b409786cf03fe1e5c3468b51063e0c6c1468c8302d502763f5809d0f2e1c142de860f0c0e08bc27a8e3883ff16342c38606825f09f467382ba813b163c2c4860680e705d4236846708a618ac33b86e300ae027414b8cc706ba0ba45df864f00e6126c097860d045e0a9c43888d10e0e1cbc218832e813b1b8c33b817508ce06e423684690c56015c04e84cf033608bc1218241054e23442ea87070e5e10c4219832f051a05aa0cdc175031e10fc0f8843a831f1b8c33b818f099e18ac02b81ff0f4e082415387290e4e0fbc305860d0b0e12543678bf904fa066a104c6e30cee18ac2eb81d30c1618342c48587092a1b3c13e8bf883ff202445d869a831f373c27e80c98b0a183204ec6e30cee05d4229846708d218ac02b809d03e203243cb8765100e06443fb869b087e16f40c740c982ea11a40dc86e30cee119c04e81f108da18ac02b869116a20a4c19280c90f4a1ff40c8843f03a61df42f3820883a7082c1f6860d092a066a0c8c22f04861df2064c69108a6015c3f5875b0b7a373c0648431045e13d43b388050f4e179c0ff86068193182c21f820b0ed638e204ec6e30cee18ac02b817508a611a423381910d161a440dc846d16a20a4c06487770fd616f46e7809d044e08bc0e9860a844f373c02b84530eb61a443b58767100a1e9c2f3860b0c0e10cc0ffc4950336339c53880ff0195032637180570f4a1ff40ff85e70efa03241b08243041313f46b080d883ff1b8c1178d050336125430681d3841610ea0c8c7970eca064440387f706c21a6c2de8abf10e106e6371867717fa18ac2418651067a2d740ba846708d2114c02b81ff198e1b8c33b862b00ae05d4229846908ce120c3288b5d17fa0cf40ff8b51052611b40dc81f10412176c0e987eb0eb616f428b8dcf01960dec0e741d3867a1e943be82bb1b9e090c2de843f0fea0e3c0e987608413120c371883b0aa6145c3ad8909136a0e54762877c83ff1e5c3b287e1100e1fdc27a869b0b7a226c6e241f186422d420dcc67717fa18ac0ba846d08ce114c0dc836103ce09cc5a841e78dc6120c328833d16ba015c0e789b5014a1df43ad8ce703a7145c06541cf8dc6120c328833d00ae066c48487a90a2e02c42a88209124106e6371867717fa18ac2418651067a2d740ba846d08ce11a4229805703221a2c5a8832b052606e44848517019603f42a841b9936a110412188d083231e5c3b287e1100e1fdc27a869b0b7a10f40c7cdcf124d05d6315879c82d705ec0ba818f10ca283c0b5418f831e3d54442418f9a4a3a6c4a288f282f722e442f88811d3622da0bac01b10ea203c431416b90ea21fc42e87451ca1057e0e988a682770cfc6d8412f8c56015c5fc8651067a2fcc34d82a7100e175c3cb40cd849a097201fc0cd007e04bc4998753135e050c475412f819a17340978a130276050c5f1412f825e314209dc6d90e2220c42a1412f96360332074cbbd114900fe01f80cd927223c405fc7530c050206470800511e500fe249803f0b9a1d4c5f18143135d01c63898928807f23940a1803f15962f7a01fc49315a60e0a018c1430a86147c3da89f08017002c03888d501d2230a005c00b118500862e986f280170e1401888d70016232404088c50226008416d89ad09f605ac4308175000a237c3a481911a16220a010c021022600c446b8493010223144658823114600fc43088db02ae15640ff8487030a061c3e880cd00d2339c05f403f822604f41c1813511aa0a34441813b11b50086089803111ae002c4648081118a232c01f88a3025e218409e813511aa220c58885ab0b6a1a043aa80210aee1842097c6e702ae07fc2a88185030e1b3428b80cd00d223641ce403f8062235c04088c50dce0b6c4d6816b11aa143c27d89b910c100c60c78081118a00c42b788610ace23542b585470926232c41188830b6a046c11a803f11be092c079818503163064527860b0c1e052c015850d0d9a1744068859b02f61bc41ff86e8807f00c42b388d50ade2184441811b010223142b5800b1192232c3a4870f069a236c1f08771081603144638a4f06ee11cc37484d68063236c018862b0cd618f4146828a806304bc01f808111860e0c1c280310a4607c2097c1cf025e23540c78883007e218446d811b0926057c4618175046a30640c2850d037100fe04088c503ce089c463837711860e0c525803105b62b74097808104ae10a40d1835114360a1401f87f2844f1c4c0c781cf001623244618721103207ac1fe41e797aa1c441f0818f025e073c04088c503ce16741a688df07f229dc46341e7839e322a0c7c1cf032104be0e7812f109e284a097c8830a36073c2a384930016232404088c51196208c4618b1d11de0444430812f031d073e0058c4a8373052c22141998ad617b418084c90ee103ce116840101e5064671b884f0e4105d646a88db02ea233c0becf47051a274c70e417591b60204462882f02fa055c0ba417d801623243aa81910016232404088c50d02328c0dc415f8102231433988cb1046388c337817b0d1e) (ReplayFast.packedGroup 6 0x2f82019c35f054d000600080bd0ea1000605e8001020200cc2b6870f06020f8437b84f3029615741b541018202093408c866f07de24fa116c3d10015066e1f18aa88203000405e8033020209942b682db033608b41ba875902da27da116c26505b60e344bd882907c21584279814b13ed066e2b685030bde1d644bd882907c232b449440018336040405e8033056a19cc37387230ea205fc4cc88f7045a25bc2bb8503013e00f4517893f0c4e0e04000409f8a0615dc3a88b39027a027c30f8b2f04a217ea0cdc19b049b04044d3419b8336002c05e8033056a19cc373822d177a25bc3bc8577048b16fc2f58174845b120c32b419b8202266208cc6731abd03b60d0844500c2046205ec66f11ee19cc6af83e10cde00cc05e89a7094a24a40388a4b07060e141e482830092202a05ec6731abe0f84337803300a624fc1f189290e8a005a029c70f0e921a0422484470faa093c1a380bc806708b402982b50ce61b9c1c68d5f13de19bc32b814b02ae12044cc80ed014e3804019899081db08b4029866f0ea20ad43398d5f07c203b449f824d09de066c4944053856a19cc3738e3b1abe27bc19480ed0cae014c0ab81530c66091419a825d04a6121212ec7d10fae1d6c3b5802717e1094e15a89ef0e32002a126c2b50ce61b9c365862b134e1af41ce865707c2052c0ab848113320c0437b85ed11a5091631a84711a0108de3b587e8845f040443d422d8cde21ea114c5cf0e4108363a7820c844f07540074127824e217a0ffc753044d049e4d68a0b18162a0c1c5405d806e21a2007c22900ba21ec007812710d21d4c5a88863070a1e845e681ed0561049e146838310c5003e43d805d10d21d4c1148875040207fc0648371106a219c42e85b5001e1f64223887f07c21e4c384812701c61cbc4378581003217442ec8161004621dc1468b710ab508a63f2805d10d21d4c5e642278fca2f32093c753046e0432045c6850cba0a34045405d90c6017442f803710fe049c42e800b1dc6080202ec03710fe0804005822710ce0f4413a885d04761d1464b805c844f1c3c20d810a80bb199c1d5870f04021cf410f8d69184217d41c3805d0aa908364bf89768413140c0d186be84031d441008bcc833f0804387819e840316fc74c41ff8dc21b8c372887f10ee017c3a28b331d3107ee3a385ed1255058e0d1853a824f34d47304035806a0e6a01bc03d024e00dc0b1886707d2218c0fd885d0b9a050c609843b10ee088c28d8b411ab207da0fdc16310ce0fa4626812682c7218c005803d134610b40938713006e00f438f86a90d6221ec2d381c702c6050c42e823b03822c7c1f083ef10be042c43241638a3a0e244e28acb02de0a3425584c516a20a0405d4037807a149c216800b07a20f5c431886710ba00dc0a181630b4d049e4a48127007907c62b88b391ba5074e1c1849d0709066e3a9801682d317742008cc5040207ec1064055856a0b6c334867900aa39d40b489a7000a140c0cd893f0d7e074c2df877883a700143aa850303a6027c311887b06c631b20cdc0550cf205a44d380051cea0b6c0f8864500aa19e40b489a7000a1d440cd41f1969231b20cdc42d12ca1c820b4c6790cd20ad415586830dae1d1449587790107165c3904055856a0aac02a86790cd239d443d899903e215bc12b8937017605a424483b707ba202c0b68083059e030a02ac2ab056a0e3402a817f0cf2066c16d8e75127e26640538c6d04d2159c090405580aa321a0f8c6791cea10a44cc405585560ad433c866900aa39d44ac899904ae24dc36b87530e420dac2e2889d0b8216fc125860283cf34d442e41d38a061e8a0e7c01f002a007422e41b9814e21ea0cdc67d0cd225bc4cc842900be02ea0c8c3b708c1063e43b80a71319033e54c80ce82f7172c44a41758a061d1c30f416b91ee19dc475415f86ee0fe43ae41558dde120c66f830e82770a5c005412f86ba002a080cbbd001503f63f082710ed101de132807681ef0b6c4d68a0b02aa187440840d98fb20af2064c753055102ae49f8991113a1d4c29640738c5602ac0398b1f17fa19dc220836116a20a4c34381ce81572c1c018843b01562634064899d07d224943a886c6819300c43a3870f1c0502ae01884930156262447840ab8aca263a039c6770c7d00c601881c101560d6401883d704761b8c33b8f4502ea11b423384530c5601cc06c8d050416080c306849517f219445a8829306460aec48481df0f4a03dc07c80cb0f2d01ce37186770c5603240c7807281b318ac33b86e300ae05d4229846d01560d641b087670f4e1df4018823b1e8a0364097876b100a0f5c233887116a20a4c19182bb0ec2079c1f785e70c1a125432880cb01f204040ef40d98c5619dc371805701560d841ac876b100a00c411d8f4502ea2fe45fe8653092a066c30687290bcd02ae3f38030813b229c2ab886480e7125432840318cee01cc1ac8031052e0acc17440318dc619dc0ba846308d206e403983590c5604ec21f8241015611b4229805702f600c400d815f05720e5c1cc80fd19ce2c62018c87510c621742e6803080e705d431586770dc6015c03986510ca6125424b84cd013a1e940c88b5105260aec0b581f1064a10fc06c81d30ef905ae0c884411a0a0d843be409d8dc619dc0ba862b00e6194424b84cd092a194c0dc846d08ce)) (q (ReplayFast.packedGroup 6 0x149c2df8c4911562d244a6802c826f0744458809f005a135c26d89ed1155027e29388b1169222ac624809f0452165c2cc8109114e001445c825708522df42cd856f026e05e44f18105071104de214836d0d5a14ec05d83b705a9042615887a0813f1c74624408997ea24ca036c13700a5004e2b78257002500b647d800b021223044d3829700da00b464e897280db26540c08b1d10fd011e7a2800a805b027c7a5825f00a6269c016800b1286011c48a818110fe042446082970cf2258442c8a1d0ea6056c390892d0b560ddc6f2858312320474663829909ba190a023c52704be014c016894302120e0c1c280890092278c08985b5054a051c14089df16222672016c00b134e0424460835d00da2654053887f008e24545cf892d143a097c0298f450fce134c11185770ea2140c1f08abd0c4e2e24016406d80da027e0c0887e80db01b42ba813d049101b608488c1008e24541ae829715ae097c02987e704d2027a029c06d0ea6014c3fd889681ef1a14449406d80a601b444e800b177a220407b888482a30a340cb414f8dee1b72036c8850016053c440806d111503ee09e8131028a03ec605406d86ba014c44b8b1d14160e141c1885d028a0a3407d8191057e0a0444881a3034e24dc341806d110d053e02980f781ee225a083c51b0f79004e0ee808d01aa004c3cf4053910a066c083888700a6149c0a8888b0f9e053a0a8c107110e014c29380a71692217456088a0829f10145758154820f014c0cd8527020e227433c814f033222845a4888b0ea62d54501800b0c52279a0a7c2d704ae01b6450806d113100860108934820f041c05381d71101041e4458053110a22043898385070626b40c18107080d01e6385895680a7066c103888b11120664450800b02a2221c44e806d11321d4c370888d1036018c277814b055601e433c83f5052e331c029885d029e113c1aa82ef00c206840d481130ade2fdc448414f87f21b84111826518a62e744868c0f17ba1342029c2970cf224c40a780531c46236203cc753110201e411583711b660c14227844701c60244109826b04110546442820711161d4c1d1819b0a4e0e140a88187020a085a044c75507060224257419983361c3c0cc42078336149c0dd8b49114206663a2892b033239820ebc30b110906e629480c2836b1744780419b913a2d441468383110901e603c88848333165c44a41878ea613c20c0c181132a257415e88c08303060412f88a1046a08cc5188a1d1c05060600589a711f60424460895d132a0a5c33c864308c606044b98de50a3a1c44565812512ea044c2b3891515b606120c0c10911822f9c577415d9c121de2054c15d0151056e0ad882906ea1d0a0adc449073e20a20aac4af0705054e43780a712d1033e0678304809b02d4294804d08fd03e607c877e81db007c076411d8a26045c299411991fe242c0538864822302f44c8410188e6047457c40ed803a005406ec0fb10d9032e09e8c0a818318ac0aa40bd837224fa058c157030d028629986c913cd02562e280dc80d31bdc49e405380de0b0201dc6e7056a19cc71d80010076025417580a1197a01a437e84f3073a339c0294095856a38ec14a828f0eb61f4404a86bd072e19540ab8484812b0a3c15a8e3b052a1d6c19f8053073a054c38d835f0129014e19f87c30fa2029c36583770caa121445787290416100a01dc2b500ea086c38c8635178a0a54279835f06ae1d84103876680731d3c16b85ed0ad610a46708198806715a428d8d2913f236bc22d40278222202a012c6e7056a0ddc56e83f7071a2b6427783f50f1a009400582b50ce60b6c013879505d1009e00086730066331c49f4025804a00e405e837715ba0f8402940258072009415a84ef132a2c7447d4025856a13bc05888a106ee2b740cd803902fe02f41fb86e7071a2b641ce83f50b6a23ec0058027162230ec2998b930f221e3c3c087ff0bce0092013c0390dce19cc15a815b017a0ddc1ce814b15ba0f841c68ad90226009c06080ed0716088c14682e917d600ea058c2b509de097a01cc2b509de032c11781010dce19cc15a815b017a0ddc56e83f707c20e3456c839d09de0fd43c680010d1e38ec0eb873f0ba2046411f818101621df417682eb0f6600e208cc2b507ee0ddc3068cfb023202c43bd877d054e1ecc3f18a4d099e1c2c34584ff036a01d42f283c283af0ad4277878d18e1056e22a84590ca904660378ea9196504061bb8add07c21b9c15a839d09de1e34000868f020221a40cd81570e1e24ec6388a608203040405e837715ba0f84000868f0e921cfc2e8822f046a182c2d5868082030ad427780cb8f1a21fc47d8c71143a1c846f285c112ba180a05ec37715ba0f8437382b5073a13bc3c680010d1e02f406581010eaa1192080c4ef14621cfc2f585ed06ee1b9c1ce820102ae39e2065c3e110d2066c0ab8a310e1e0c0449d40bd8f1a0ad4277837715ba02f4080819b111628c42e589c2817b0ddc56e83e1017a01dc0cd40bd8dce0ad41bb839d02962b741fb83e1071a2b6427783f50f1a0004347867314621cfc2e885eb017a17b4080892f1276056c287830f0196075c499800b0c9615dc1ea86cf0e1a0eec01982e902322554111809b0b72079208cc2e905da25540308b9515bd04061bb8add07c201da05eca3112f215cc5ef826512be) (ReplayFast.packedGroup 6 0x2dc01e802d0eea02561708ea3062e20da045c0c301c2037c0058065014e218c0dd803d11ee00b45f0835b012a070c09188f302262e441e688e115ee0a1c4758745091e022c67288a4821701940538863026602545f040bd970614c4479850d029d0196032802d0e8a25e2032c00d11e202f4491811900ca22dc216810b153e00dc4e7834b0b4d0466029800b11e20704085c0bd1246019445b871307c20fbc085890a80cb02f4491871300ca04bc05e892311e21c8c013803d132221141208d1707e20fcc1f7890b024201bc09d81188243180c39180270e26183c30685ab0bb234ec4c6800b0d521bfc5de815880df01bc14683890226363c635806680df0afc177806f00cd046626c8642817b08b41f4800d139e00f201fc5670a36068c0568429088617440a5860d031213dc5c24017807e005c006403f885a0f5c1e88053125223dc01f80bd026a046200bc35d16ee24a41c684390fce380402987230e8a394447b8017127e0d74088813507120a3421c86af12f9005e3a4840b002d00fe4c88143007e0f444948119812a1de208ac1f700a504261b680ed088d03be3ea844f0d5a02ec19d838281db0f741a780ba80cf08dc27f4055865e0c9c04d8066806723840028246804f0034016867912b22144019893f05b601540138c6d01da2444002824b00a61d4c0ae40ed85b61b0433c867301af1d4c0ae8108804f00b402a817f05b61b040198679127e19f44b7867301ae009c33083850706051415240278432146c2b384b3004d035e48880051332159c06b4055805a00cc33c893f10f61d4c0ad83a31252244402a84ee81cb059c40540cd876e2e62049c5c500a500ce33e86730cf200cc4b788f7005a012e216806b05b6169428e871111ba03ec565847b054a0e22019c033005a19e44888005001900ce01686790ce619f4216804b17f60154049825700d625bc28d856704d205c44b884ef125204843328032809719e402589988183170c029404b8ce619e433e842d03aa00b4035896f0a3600342b387bd015a086413f84b302ee1924092804b09a902c608d88f0815303a447b40a386fe0df42ff876081331c242c1823d0e5e174442181ad077e05941e0837f0c760c44476409183aa0eaa03fce1d126501de4ba88fe80470c341888934801b1d4400685bf19150036006802d0046169a035c93f16922642011c77900d6008c33c8c4280eb19ac33988bc80d7008c0358779003e005400e845d0cee1fbc0728074808318b431e4023802a008c0358041188601d6115837101de082447482670122264a020c00d005a1b840118201002a007c00e806b007230743bc87c908a2002c14b8bad17c201d40d98f47022a259c0208e7880eb007400f801508be2ce43d885710aca07c44b38e79022601d40584039802a007c00e845d08c21a8c152803880d71de45a8828d00730e0c5f0402384ca005400f801d08ba0034016875100ee1e84227815b183a1ab4359834506e2309c62182d5094a02ea006c7510e1e1c84005800d0b7e1de4035819f0b7e007c00a801d0f92114459c896302f616ac387820d0046310c16f87010076066401c896680d7003413287c0801b00340c74023803e005400e8590801b0034035800b00462ef403f8099003e005400e89670d4a2c1c40e40998e1e1d442f5812b12f22c1c4db407f848a007c00a801d01da310c22e80e480d71de42df8e60801b002c387875105ae24ac0fd85eb17be1de400f8015003a118422e848b00fe0034334806a8047008c2f685eb00162f7c3bc801f002a0074076846108ba15dc2b98967036619dc0a482d7001a01fc035c3eb1885008e01186131cc101a60768bde80471c3c3a8802305ba1cf439f86d50d1e1a84034806b0186026430a81db041e16a407640998e1e1d44495865f0c4602640cc80ed0aee26dc4ad862b0ef101ae387802305ba1d4439e873f00d21a3c37c892b00d6188c04c85cb002a3074076800118860dcc051874080d7185473040698d421a3c36a870f0ea224ac02c865f02ea24fc49d86230c5619ac5ef86a70e2a083c4ad80c31266038c13b40238ea202a405b80c102ea188c1118263019a066c029819f0e1e1d44495893f0cd618ac371892f018a0f84293811b0046106c08c81850316055c034893b0d1e15ac3298933072601ac37440238a4e1c3c3a8892b02ea02d44ea800b17be06942b585210046072438a41a5816e01642be804d0d39030605480b70e1e1d4449581a5014e08042bb856d04c626dc31180990b96066433881a713aa1be40608778834f007400f870f06322c8a0d2c75103371c3c0cd40a98e1e1d44054819b9c0625e2054c70f0ea224ac0c780a7040215dc4db80a90b7e0526583877881531c3c3a8892b031e029c100856d0cbe15dc4db878b0eea0f8439186230446052421782590e6e0cc4029806900160f5c2878b07122221444948377107602a421b83610ef21e042c18500831f39840bac5bf17bd01a63a8870f00d205d44b581a5033505d629385030ea21c3c0348199034a09ec0ba893b0aee063a0d2c5eb0ea21c3c0348e7883371d44387806907ca24aa0ccc5bf1cf1065e37688e0830f050c0294183926e22e20c0c1a5096206820aac113026a2c442da8052826f0f5c005409f9162002c6218e0700a6055409b809f07ae00b426b88aa82ab))) (q (q (ReplayFast.packedGroup 6 0x334008842901020032013c0130ea61c443908599012616ac00580cd002210a42c180dd001a0d541b8836d0eb2009c0248039006707540194039809207e401c8dc3010100e605d8cfd05aa1a540078235016200e44788b110c1e014406889511172304402a892480930e0c1c289e30092051a013c75906da0dc400987530e221c842cc85ab00160334008842901ba068c249800d07461f54224821d0302044c04086030272292c04f81910dba0b645888999004e0282008c0dd019a1d4c0d1800d0022095c0ea8109011e1c942bd87d5089e0dc40778080811f141c35b8a7d01850046009871101ba03340d187530e4216ac04985990b2e004404780bb01be02e42cd817707421d6422340b9801a1d4c1d1800f046a1c842d5857b0171037e06687530346003416a871701da0f7422586b9044602d205dc3b70db9023e00880130ea61c4439085970b32037406681a30596023c2b180bb009a030a05dc3710ea61c4405d8213089d02ee1b887530e4216ac00689f5089615ec11180b98e4a02d627b860e811f0dc4026888f0185004600987530e221c842cb859901ba03340d1800d01760f7435686ab0e4a023c08687570af6166c0bc801102e611fc0dc408f80261c44066875301ba068c05d86ab0e4a02e41db87210b2e1664049800d011e0e8c007857b046a330c2cd84d502963adc1c180b10309023e0098711019a1d4c06e81a301761aac39287210b3a02e41db83dd06320f34356868f0b2e1664006808f016a03bc0bc85630af502d622383e11da2037a047c01108fe12ec04780b501c605d4225408f8022030c047819d13b1004e00f801d0025037e0cb872c802700540094039844e02c47364013819a1d4c0d1845f0322117422d80df04ae058c49b83dd00720b5429483710026030c0bc85630442085422540df81ba03340d1800d0ea639e40028c1d07461a8c2bd84b7097a141c04740dd819a00343a98d1b01ba037c00e8015003e07640c880ad1cf2001445f8e24815b041c09f80ac81bf1d4c066871d01bb346c0d1872110621b5c36c86d10e0614f40e780b30ace1a3c73c81cd01bd03363a980cd1a361d4c06680d7001a259c0e7801d002a007c0c880e11aba20040898187019608d45778c4304560dc43518109089e037422340e18322076438e88bf1c4a001434f881481af36445f1409b8b6e026c23384e2819b03840a0875312f2033470e88f6819b0034070875312f2035c0a080cd0e221c840498afb117a0dc40b840e18ea625e40a080cd0e221d4c0df8113001a16d464f8385104e16c447b40d7828203343a9800d12f2070c2da8183023e046c08b800d0ea625e416d8c9f027623dc42880d710f624440ad80e102f904ee09d816083871c443a981bf81261c820c1c00d0ea625e416d85b50dc22c3c57a853918f62cac08e88f710a2035c43d846b0dea24440ad817d8db624a20a0c0cd0e2225bc4b4814102fa22c473a875300161c842d580a082fb0334388875306e223ac3908171889e0e142238b4f042607ac00c80bd02e90506089838511d503761098174819b1d4c5f086030ef205f44b340918b82147447588f7019a05ac67888e1001a00c40c18629012215fc02189e7114902462b2856910c6090406e83e10122052c0c281131a7e150a06ec241139e178421f40cd91ee170428e83ef001a001447980cd11d633c4018856904ae0704332817b038e05c406e81411595033647b800d000a23cc2b3812508c6139c2b385c1037e033408341bf8a3a1c4c0c188e1001a001434f88f2830707546a940278cd2009c0c141bb845a273a0d9c709078a1d7c39741a78ade01620b8cf4d19da014a060c0c114ad05a620c8168827f087c0b8412d827e04b442341a5890210a4717893a833f1eb41b2419b83a209aa0ccc1d104d9051e0e88146832707440e5405383ea014a0a0c14100a504fe09f8052831f07b4029418984b6014a096c12d00a504d609a805282f7070c02941758e4610aa0b8c7230bed05a639185f8809f1c8c027402d8e7200b20b2c73d0059057639d802c82b310740164157883e00b20a7c41500590526209802c828b10840164143884600b2099c5f3005904ae208802c80bf017c0164123883600b2090c745005904663a4802c82170b5c01640f78dee00b2004c6f90059001e003800880ab0f5402a40e18dda05a206fc6e10e55036e3858dd4808b0844022407d86e603da013c07d004d02f61158992814b1b640c9409596920192045c065127101e63b080da807b2664488851b0dfe1b7201ac00b00ca00f447181ef07ce07140538863104e239c01a85ad0b6623dc0458243012a010c1ef88e116ee0ddc1f180a501b60e6c03c878f1725025647b882711ce22943608c73198e21c201ac1ef11c623dc1f380a710c6209c473808b0476090c01a8043114a1b041ae82970fbe31cc66384e107c221c419384db0a221c341dc86e316d100d641383df11c22ddc1bb83e306b200d2045c0a710c62d3458f88e10086229201ec0650376209c47380a70116014c2da823b1412183c2e8803d11ee00b400587e7038216c41b0835907c2082c3bd87450fc6081427f846f0179022e0858065014e00f4016808b083a0252045c065014e218c045863103e62f82045c10b00ca029c06f808b016a06fc53b803d0eea00b206fc065014e) (ReplayFast.packedGroup 6 0x159c0b183150a81008656589bf0a850006000800d002e002c012812100410096455881f115a287404581210e4216ac62180930b2e019c335802480cf0f5c11d8b1706b20d842d88cdb007a11bc504860f0416019a038ce9d0059008668d8c428003287400680170002002c01080a71dc601b404540218042022c63882970cf228745ef8bbd175a1474085805f007200b41f0813312762c9403b40479a362f7a010c021186224ec07b8c71143a1c845ef8bbd0b2e011a035c679052e046c57c846f0b6a2c3c11a8231187601044cd4001801a00040058ee3002e002c14b800106ba2874035806d97a601ca035c679143a022c09087210b56024c0b08b5112ce042c0d1805f092100e60858038800321a44728001011604f43ca80170cf23cdc5ef4001802e0034434802111921e544728afd000223fc00485270cf228745de8c7100be00b44f3864312ea18a4234859f0a4a058c49940018b6a19e449788330b620a6408e8679177a00043214021943a31c447e400188de19e46638933125e20cc4f38ba30c52008449d800102c5019602f822b0d7101260a18ba6804f00241648070804b042c023401d82ae030a00bc8f7001a00741c280251222005c49f800b015600544ac8851026a369c43d89ad007622f2012c017127e1d4c1c283830f42369c0c7818905021c843c98b30803b0074005401f829e007c3ac89e8803b005c49f8753002a2564428801d117a009c4888025125235740ad887b0ef200ec2e08990804f005c49f87530746012468d8778803b005c49f8753002a25644288371089e0e141c184470426044c75d81290262041443d819b132202dc07585b51622266412589110dfe03641d6804f00390006347800100bd005e216802700d604440058065125201b445e801702462baa036c38314963aea032c06d0016019448883e30079019621680270222002c0328999003621cc45e83e10fbd0196216802700d6002450e806500da002c03a88bd06ba1f7c3f383e118c20eac0da816480eb10b4013811100d60024036800b1bd200f41f083ab15ce0392013c02713322c7443d800318ba01d44888b45006e24a203ac02700ea2c740018c5d014a002459380fb1042150c006857f096a28744d5862e804f000c01381330ef1009e00180f700da2c7443d823300160f5c50e8121004d01d60368b1d10f608cc00583d7163e22f2039c1210e4101b6216806d070901c60a283a880db04d40c3811080a304ac004815c802719f4009404780be00b2021c4f9013500fe09080d68073017c0ae403782423572001c0030dc20254216803702d623dc41388eb0016169c04888e303de0fa404c4037801a02540018039006e090447b803f11c60fa40ca403f892600fc120842d00a2159c59e8d290226118c0c2814b09ce041a01fc713104e090421688f30bb200143068cfb11c2002c01f85a702f6210c0b483ca80730254001842d0aea00e411d806d11e600144708043008d01b604a842d0aea00e411d854700da006c023c047114901b604a88e107de10b42ba8039047604dc21d403980da03042d34003800600e404a8bd3085a01c428e85a680e3061c0b7406f94ba3b943c2864b0c7500e601c800b007b07040064039800602541f7803d00de24144538039070901be03783ef07c202540388aeb006e08cc03a811301f6002c1eb8b1f116222f40398185029614d203ac06f07c201c438983c914ee02541c4828313c6131456581e1032501c603783e91152002c7a2823b001900e609e8039006d01be02a8094807b025401e8055830e0e1201ec2db07de0f84001803d120a2bcc488882b1202027453b8233035a002c1eb844106c200342d78055051a0c8c4b6838880ab19dc020864308ce249a01ec3e907c2002c333814d123a24a4018800c800700f4001404b97a6061c59e403d812a26b450580fb1bce078a001c00d007a015401b8493012a149c370842d0482313c00185470bb227fc22b860d19f616ac2d3800b0b06147401f81870b7a0e2c2a187f7051a118c3b2862d0c8100fe3f381c1120e0d641f980668007015421680030e2201a2001c055006e090404a8003009622e401f838480a317042d3404b8ace14bc4b880ac800700f402a8095000600dc12088b91d9200fe0238186800700dc12084930ace146c0288113030e062c0c2800b0fce07041b0835907e60fbc18e8003086900f602a8037117a003401f804b00de01c401e406f87d206ea01ec8bd006e00f40978d16807b24a404a83e107de0f24144803c809722f402a8037001a00fc03a81af0482214404a81cd0c1a33ec005835d1a2e0fcc037403f8482025401f8999000a012c4884055812a15d409e8b2f0b4901461c581510a8100e60898cd7030d00ce14f852a802f244400b893e804f325c0b2401f829e0524061401d85ea0bc435c40158ea6003c02f810b143a00b40418753001e017c0858a1d02ba05240958015039e007400f81910166031c11582d4802711a414b8af8802312a42568124801f004400987110ea61c842cc8027089e111c109800f03d600cc1ee83cf117e05d2019c753019a009c227822300261c4439085ab0346003405a86b8801f1d4c00680cd01ba004c38880110e42024c013844f0066111c21481a300720e8c00787930af602c428380e3098223c42318a4e8073)) (q (ReplayFast.packedGroup 6 0x24bc00980170036007403588aa803b004c00d82db023608d467a401b800e00042938095002e004c2da805d129e22ac33c801f023a0a646638385106624bc0898f03187603f2009c01300230004008800e8027001c00980550115004e00380010006006c00e86fb00220e140008017022604b44d688ab002624cc0d182190c7224ec2408c0880230044003401d803a00860e9808a803b0074455801700021e541c68005127620cc49786e10076034c12b8933034a068c1c28383025a0a141a8401d8002005c0798005127620cc497817f003a022c0c38bd30096146c036893308c63d3433b8053022a083c13780c50042095c77e891705ca2434277833d00dd007600e8023051a0e2400080051276005c089812d01aa01fa011c01d0002005c002893b070a044c09680d50111007600e8021876a2d4400b401d802e0004335801f0c5603cc419892f0dc2044c0968c3b04e2007414d8023122e1c4c01287050d221cb41f083c906120082012c765126a1e6c0db810280471c241bb83f91982018c01181b2803b00043708017008204043b289350f36040c0738709036d006e00e801b0ea625240f387208037006c003401d8002001c00d805c8033113c22383c7042605d405b819a800f001c006401587aa000438480170fba1d9405186cf03fa1e0c07c88710362025a003c0010006239400a8019004a218c00388e10152005c000800311ca005437082350b5e18ac47388270192238c384801d0b62010c4c280290d22036a014c62b0fba1d9405186cf0efe03e407f8184803b000400188e506e21d4c475801d0d0a0a3418382ff1bc206f40308085058a1e4c0c58837089a044c0224007804a218c00b80010006239400a88e7104e00640028007114a0a5c10d818c800f005c000800311ca005416d8b510002005c00188e50032009443187530536001c11a85b502361dca00ec0170002000c00e88e4804b005c000800311ca005401288e1005e03a2012c17f002e000400188e5002a19ac0028025114a009e14b82b517fe2b5c51f887905d612141af802b1bf50096000817f002e000c47280150cd61b84473882700320b6c014870907aa0fe41bb815f03fa13bc172890d173a0efc11e868b0556193c0d8875711d623b477240218d221a3200fc5b304a90066000800311ca1d4c00c401d96a20052004cb1d00110006000800a803704d41c24009916e00bc48540018012005400040098012004641780168013360c0008017114a287408c86e30cd60044004812b00a21a3c13c83a88023005c00680010022006c4708863046a239c413811916a20a4c14d80d712f202c42da8dd9077a047461d818b044a1d6c00e401b823200665f1809317c100460008119003e111c1cf8448800f035c47840018022005c03480071266000400688691bb2022c0908046800300040068011000e2874090801b0072042c02f802d04421eb4032850b17be021c2cb8019006e275200dc0010022001c49980170036022c472813d102619dc315867b0c75006e0088007126624bc41980690b62005a003c0110002006c434800700be042c50e8121007201f401683e10442030c0a28159069e23fc48b859306ee2c9449d40078022048400380470115001e0008011002e002c0348493003621a400688e505b616d408d800700422c4449d40218002002450e8685002201243d681bd0066360402d8e7a800f21a408d85b50dc619ac11a892f106630c452788ff08de11cc0c58225023a14cc61d86cd003a1d6c3cb8293056e001a00ec76f0ffa01ec2f380d10c11006e00086850022023400e801b0216017c01280bd0cfe3c0c0858a1d02421f6c01c80770849006e0088001003a023450e802700620024010801a806301a4006800100220074013808b002e00c449d8b51051a05541c3403182422874046868501ee00c401a8213042a059201ac7ad033202dc0674031811a15bc0d581a91e0605b44124027827a15d459f402180e6151c6f4802700b21654026816714ca2d6a00ec8e500230074008800d002e01a40058a1d0042048450e8069001600e41f0803c804300c40a9852700410076008800d002e00d4005801d00010096085862f0cce009c0a18238803b2874090801d021608ac02f80390cfe00b43ed82210f5a0194285808700ea275200ec03114b500460068017006a01a40058001092608ec50e801d007e022c0108121143a1a14085805f007219fc016807d01f608840618025033e03b400885f480430f5c11d862b0cd61b8c5a8844108760a6c191835906c2019c2d585b700ae18ec23a84630f9600843bd81130406077a033c6e30cd618ac1eb823b08762d44149829b064607940f480570d0e080c07a8078807f048450e83d70476029c2da886b102e10ec1f080390cd6019a00ec1210d0a023400e808b027a02bc2ba8b2f1ad61eb47338198803b16d40468121143a1a1400e87ad007e042c02f8039044200b201fc66b19b6118c30784f7007d00760468121143a1a14182884d051a2d44085805f059a007401c80bd00e10076078805f007202f403e801c80ef087410981a0807f13040d384ba806b003401f803480db204c2a1406980da28740908721012601a2036c00100da253c03688e480eb00e40a1865a80e70b146e1882480db00044a2800d006a287403640258a36) (q (ReplayFast.packedGroup 3 0x4400980010006003c00082350dc2005c33585af0c56015c1b8817f0ea626b40048019070a0e0c4bc836f088e260c0988d0d051a0f843f7845118a601046098043002900661b887530031002634283710ea6006c22784470a0e084c0cd4003800e0044000800300410016003801100120074011801f00020014007402383fe21d200fc0110ea625e468d83a3183900160008017000a043c3358026803b001c008800101162c7402e4009800e00440008981003a0b6c4d681271bd2282c06581d90012116c1c580050a8215a46cd401d8002000c003894f00b9006e1b887531442111c1a9804e802300440008527012a) (ReplayFast.packedGroup 1 0xb001a00440008007000a000c05f8009001e2ef400b4009991a3122002c005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2225677 : (runProg 6 (evenMask 217) (s2225677,get4 s2225677 0) p2225677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h28 h44 h58 h60 h64 h89 h92 h94 h118 h120 h122 h126 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2225677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3754,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u7 Z716 7),Z1572,Z2439⟩,⟨⟨Z181,Z3960,Z181,Z181⟩,(R u65 Z840 65),Z1765,(R u120 Z2680 120)⟩,⟨⟨(R u1 Z405 1),Z4036,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1019,(R Z2035 u56 56),(R Z3050 u124 124)⟩,⟨⟨Z551,(R Z4120 u114 114),Z551,Z551⟩,(R Z1256 u26 26),(R Z2275 u124 124),Z3386⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z751 71),Z1597,Z2484⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z3979,(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,Z904,(R (R Z1840 u44 44) u164 164),(R u120 Z2841 120)⟩,⟨⟨(R Z461 u26 26),Z4055,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1087,(R u121 Z2102 121),(R u126 (R (R Z3207 u94 94) u122 122) 126)⟩,⟨⟨(R Z593 u92 92),Z4148,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1384,(R u101 Z2316 101),Z3472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3919,(R u65 Z65 65),(R u65 Z65 65)⟩,Z777,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2566 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z332 71),Z3998,(R u71 Z332 71),(R u71 Z332 71)⟩,Z943,Z1870,(R u57 Z2922 57)⟩,⟨⟨Z484,Z4074,Z484,Z484⟩,(R u71 Z1158 71),(R Z2167 u122 122),Z3262⟩,⟨Z631,(R Z1471 u157 157),(R u126 Z2361 126),Z3604⟩⟩,⟨⟨⟨Z141,(R Z3941 u86 86),Z141,Z141⟩,Z801,(R u101 (R u65 Z1704 65) 101),Z2643⟩,⟨⟨(R u71 Z364 71),(R Z4017 u26 26),(R u71 Z364 71),(R u71 Z364 71)⟩,Z976,(R u37 Z1912 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z515,Z4101,Z515,Z515⟩,Z1196,Z2221,Z3322⟩,⟨(R Z674 u142 142),Z1553,Z2401,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3821,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z723 7),Z1582,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z185,Z3964,Z185,Z185⟩,(R u65 Z856 65),Z1791,(R u37 Z2714 37)⟩,⟨⟨(R u65 Z422 65),Z4040,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1023,(R u120 Z2057 120),(R u57 Z3118 57)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4130,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),(R u37 Z2284 37),Z3415⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3904 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,Z762,Z1604,Z2488⟩,⟨⟨(R u7 Z306 7),Z3983,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z916 u86 86) u114 114),Z1845,(R u120 (R u118 Z2887 118) 120)⟩,⟨⟨Z469,(R Z4059 u114 114),Z469,Z469⟩,(R (R Z1099 u54 54) u150 150),Z2122,Z3231⟩,⟨⟨(R Z597 u92 92),Z4161,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1389 u89 89) u92 92),Z2325,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3923,(R u65 Z69 65),(R u65 Z69 65)⟩,Z785,(R (R Z1655 u92 92) u94 94),Z2604⟩,⟨⟨(R u7 Z336 7),(R Z4002 u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,Z948,(R u37 Z1879 37),(R u57 Z2926 57)⟩,⟨⟨Z491,Z4083,Z491,Z491⟩,(R u71 Z1167 71),Z2185,(R u126 Z3294 126)⟩,⟨(R Z646 u69 69),(R (R Z1495 u89 89) u94 94),Z2368,Z3613⟩⟩,⟨⟨⟨Z155,Z3945,Z155,Z155⟩,Z805,Z1726,Z2647⟩,⟨⟨(R u71 Z368 71),(R Z4021 u26 26),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R u57 Z3010 57)⟩,⟨⟨Z523,Z4105,Z523,Z523⟩,Z1213,Z2253,Z3327⟩,⟨(R Z678 u142 142),Z1557,Z2409,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z736 71),Z1586,Z2465⟩,⟨⟨Z189,Z3968,Z189,Z189⟩,Z868,Z1817,Z2817⟩,⟨⟨(R Z436 u89 89),(R Z4044 u114 114),(R Z436 u89 89),(R Z436 u89 89)⟩,Z1032,(R u57 Z2070 57),(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z576,(R Z4134 u114 114),Z576,Z576⟩,Z1353,(R u37 Z2291 37),Z3427⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3908,(R u1 Z42 1),(R u1 Z42 1)⟩,Z769,Z1609,(R u57 Z2499 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3987,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z922,Z1853,(R u120 (R u118 Z2896 118) 120)⟩,⟨⟨Z476,Z4066,Z476,Z476⟩,Z1129,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3235 u64 64) u191 191)⟩,⟨Z605,(R Z1393 u89 89),Z2336,Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3927 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z791,Z1659,(R Z2615 u179 179)⟩,⟨⟨(R u7 Z341 7),(R Z4006 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,Z958,(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121)⟩,⟨⟨Z497,Z4087,Z497,Z497⟩,(R u71 Z1174 71),(R (R Z2194 u44 44) u171 171),(R u126 (R u120 Z3304 120) 126)⟩,⟨Z652,Z1502,Z2382,Z3644⟩⟩,⟨⟨⟨Z159,Z3949,Z159,Z159⟩,Z811,Z1730,(R u60 Z2655 60)⟩,⟨⟨Z387,(R Z4025 u26 26),Z387,Z387⟩,Z997,(R u101 (R u71 Z1997 71) 101),(R u57 Z3014 57)⟩,⟨⟨Z531,Z4109,Z531,Z531⟩,(R u120 Z1226 120),Z2260,Z3353⟩,⟨(R Z701 u94 94),Z1562,Z2418,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z745 71),Z1591,Z2479⟩,⟨⟨Z264,Z3972,Z264,Z264⟩,Z880,Z1825,(R Z2829 u56 56)⟩,⟨⟨Z451,Z4051,Z451,Z451⟩,(R (R (R Z1072 u69 69) u86 86) u117 117),Z2086,(R u121 Z3150 121)⟩,⟨⟨Z583,(R Z4141 u114 114),Z583,Z583⟩,(R (R Z1363 u28 28) u155 155),(R u101 Z2307 101),Z3445⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3913,(R Z61 u130 130),(R Z61 u130 130)⟩,Z773,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2537 u114 114) u117 117)⟩,⟨⟨(R u71 Z327 71),Z3991,(R u71 Z327 71),(R u71 Z327 71)⟩,Z935,Z1866,(R u120 Z2910 120)⟩,⟨⟨Z480,Z4070,Z480,Z480⟩,(R u7 Z1145 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3258⟩,⟨(R Z624 u5 5),Z1458,Z2347,Z3599⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3937,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z797,(R u37 (R u1 Z1678 1) 37),Z2632⟩,⟨⟨(R Z360 u136 136),(R Z4010 u86 86),(R Z360 u136 136),(R Z360 u136 136)⟩,Z969,(R u37 Z1906 37),(R u121 Z2940 121)⟩,⟨⟨Z505,(R Z4091 u114 114),Z505,Z505⟩,Z1184,Z2217,Z3318⟩,⟨Z667,(R (R Z1522 u26 26) u62 62),Z2388,Z3661⟩⟩,⟨⟨⟨Z163,Z3953,Z163,Z163⟩,(R u1 Z821 1),Z1737,(R u60 Z2662 60)⟩,⟨⟨(R u1 Z396 1),(R Z4029 u26 26),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1009,Z2022,(R u121 Z3038 121)⟩,⟨⟨Z540,Z4116,Z540,Z540⟩,(R u57 Z1250 57),(R Z2270 u124 124),Z3380⟩,⟨Z705,Z1566,Z2433,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z719 7),Z1577,Z2444⟩,⟨⟨Z182,(R Z3961 u86 86),Z182,Z182⟩,(R u65 Z843 65),Z1773,Z2683⟩,⟨⟨(R Z410 u137 137),Z4037,(R Z410 u137 137),(R Z410 u137 137)⟩,(R Z1020 u92 92),(R u120 Z2054 120),Z3105⟩,⟨⟨Z557,(R Z4121 u114 114),Z557,Z557⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2276,Z3388⟩⟩,⟨⟨⟨Z35,(R Z3901 u86 86),Z35,Z35⟩,Z758,Z1598,Z2485⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R Z3980 u86 86),(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,(R (R Z912 u86 86) u114 114),(R (R Z1842 u44 44) u164 164),Z2850⟩,⟨⟨(R Z464 u26 26),Z4056,(R Z464 u26 26),(R Z464 u26 26)⟩,Z1088,(R u121 Z2106 121),Z3211⟩,⟨⟨Z594,Z4152,Z594,Z594⟩,Z1385,(R u101 Z2317 101),Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3920,(R u65 Z66 65),(R u65 Z66 65)⟩,Z778,Z1642,(R (R (R Z2567 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z3999 u26 26) u86 86),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z944,(R u37 Z1873 37),(R u57 Z2923 57)⟩,⟨⟨Z485,Z4078,Z485,Z485⟩,(R u71 Z1161 71),(R Z2168 u122 122),Z3263⟩,⟨Z635,(R Z1472 u157 157),Z2362,Z3608⟩⟩,⟨⟨⟨Z152,(R Z3942 u26 26),Z152,Z152⟩,Z802,Z1712,Z2644⟩,⟨⟨(R u71 Z365 71),(R Z4018 u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,Z982,(R (R Z1931 u54 54) u166 166),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z519,Z4102,Z519,Z519⟩,Z1199,Z2222,Z3323⟩,⟨(R Z675 u142 142),Z1554,Z2404,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z725 7),Z1583,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z186,Z3965,Z186,Z186⟩,(R Z859 u89 89),Z1799,(R u37 Z2716 37)⟩,⟨⟨(R u65 Z424 65),Z4041,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1025,(R Z2059 u102 102),(R u57 Z3123 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4131,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u37 Z2285 37),Z3417⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3905,(R u1 Z39 1),(R u1 Z39 1)⟩,Z764,Z1605,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z314 7),Z3984,(R u7 Z314 7),(R u7 Z314 7)⟩,Z917,Z1846,(R u120 (R u118 Z2888 118) 120)⟩,⟨⟨Z470,Z4060,Z470,Z470⟩,(R (R Z1100 u54 54) u150 150),Z2124,(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z598 u92 92),(R (R Z1390 u89 89) u92 92),Z2329,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3924,(R u65 Z70 65),(R u65 Z70 65)⟩,Z787,(R Z1656 u94 94),Z2606⟩,⟨⟨(R u7 Z338 7),(R Z4003 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,Z950,(R u37 Z1880 37),(R u57 Z2927 57)⟩,⟨⟨Z493,Z4084,Z493,Z493⟩,(R u71 Z1169 71),Z2188,(R u120 Z3298 120)⟩,⟨(R Z647 u69 69),(R (R Z1496 u89 89) u94 94),(R u126 Z2371 126),Z3632⟩⟩,⟨⟨⟨Z156,Z3946,Z156,Z156⟩,Z806,Z1727,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z369 71),(R Z4022 u26 26),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R u57 Z3011 57)⟩,⟨⟨Z525,Z4106,Z525,Z525⟩,(R u120 Z1215 120),Z2254,Z3328⟩,⟨Z685,Z1558,Z2411,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z739 71),Z1588,Z2472⟩,⟨⟨Z190,Z3969,Z190,Z190⟩,Z871,Z1818,Z2819⟩,⟨⟨Z440,Z4045,Z440,Z440⟩,Z1041,(R u57 Z2074 57),(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z577,Z4135,Z577,Z577⟩,Z1355,(R u37 Z2294 37),Z3430⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3909,(R u1 Z43 1),(R u1 Z43 1)⟩,Z770,Z1614,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z319 71),Z3988,(R u71 Z319 71),(R u71 Z319 71)⟩,Z924,Z1858,(R u120 (R u118 Z2898 118) 120)⟩,⟨⟨Z477,Z4067,Z477,Z477⟩,(R u7 Z1135 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3236 u64 64) u191 191)⟩,⟨Z609,Z1447,Z2340,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3928 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z794,(R u37 (R u1 Z1666 1) 37),(R Z2616 u179 179)⟩,⟨⟨(R u7 Z342 7),(R Z4007 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,Z961,(R u101 Z1895 101),(R u121 Z2936 121)⟩,⟨⟨Z499,Z4088,Z499,Z499⟩,(R u71 Z1175 71),(R (R Z2195 u44 44) u171 171),(R u126 (R u120 Z3305 120) 126)⟩,⟨Z653,Z1503,Z2383,Z3645⟩⟩,⟨⟨⟨Z160,Z3950,Z160,Z160⟩,(R u1 Z814 1),Z1732,(R u60 Z2656 60)⟩,⟨⟨(R u1 Z389 1),(R Z4026 u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,Z999,(R u101 (R u71 Z1999 71) 101),(R u57 Z3015 57)⟩,⟨⟨Z532,Z4113,Z532,Z532⟩,(R u120 Z1227 120),Z2262,Z3359⟩,⟨(R Z702 u94 94),Z1563,Z2420,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3897,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z746 71),Z1592,Z2480⟩,⟨⟨Z267,Z3973,Z267,Z267⟩,Z883,Z1831,(R Z2830 u56 56)⟩,⟨⟨Z453,Z4052,Z453,Z453⟩,Z1077,(R u121 Z2093 121),(R u126 (R u118 Z3186 118) 126)⟩,⟨⟨Z585,Z4142,Z585,Z585⟩,(R (R Z1364 u28 28) u155 155),(R u101 Z2310 101),Z3446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3914,(R u65 Z62 65),(R u65 Z62 65)⟩,Z774,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2562 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z328 71),Z3992,(R u71 Z328 71),(R u71 Z328 71)⟩,Z938,Z1867,(R u57 Z2919 57)⟩,⟨⟨Z481,Z4071,Z481,Z481⟩,(R u7 Z1146 7),Z2156,Z3259⟩,⟨(R Z625 u5 5),Z1463,(R Z2353 u62 62),Z3601⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3938,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z798,(R u101 (R u65 Z1692 65) 101),Z2640⟩,⟨⟨(R u71 Z361 71),(R (R Z4011 u86 86) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,Z970,(R u37 Z1907 37),(R u121 Z2942 121)⟩,⟨⟨Z509,(R Z4092 u114 114),Z509,Z509⟩,Z1187,Z2218,Z3319⟩,⟨Z668,(R (R Z1523 u26 26) u62 62),Z2389,Z3663⟩⟩,⟨⟨⟨Z164,(R Z3954 u114 114),Z164,Z164⟩,(R u1 Z823 1),Z1753,Z2663⟩,⟨⟨(R u1 Z398 1),(R Z4033 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1012,Z2026,(R u121 Z3039 121)⟩,⟨⟨Z541,Z4117,Z541,Z541⟩,(R u57 Z1251 57),(R Z2272 u124 124),Z3382⟩,⟨(R u7 Z710 7),Z1568,Z2434,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z720 7),Z1580,Z2450⟩,⟨⟨Z183,(R Z3962 u26 26),Z183,Z183⟩,(R u65 Z847 65),Z1787,(R u120 Z2692 120)⟩,⟨⟨(R u65 Z415 65),Z4038,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1021 u92 92),Z2055,(R u57 Z3116 57)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4122,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R u37 Z2278 37),Z3390⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3902 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,Z759,Z1600,Z2486⟩,⟨⟨(R u7 Z304 7),(R Z3981 u26 26),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z913 u86 86) u114 114),(R (R Z1843 u44 44) u164 164),(R Z2858 u117 117)⟩,⟨⟨(R Z465 u26 26),Z4057,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1093,Z2112,Z3225⟩,⟨⟨(R Z595 u92 92),(R Z4153 u114 114),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1387,(R u101 Z2320 101),Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3921,(R u65 Z67 65),(R u65 Z67 65)⟩,Z779,(R (R Z1653 u92 92) u94 94),Z2594⟩,⟨⟨Z334,(R Z4000 u86 86),Z334,Z334⟩,Z945,(R u37 Z1874 37),(R u57 Z2924 57)⟩,⟨⟨Z486,Z4080,Z486,Z486⟩,(R u71 Z1163 71),(R Z2169 u122 122),(R u126 (R u120 Z3292 120) 126)⟩,⟨Z637,(R Z1473 u157 157),(R u126 Z2365 126),Z3609⟩⟩,⟨⟨⟨Z153,Z3943,Z153,Z153⟩,Z803,Z1723,Z2645⟩,⟨⟨(R u71 Z366 71),(R Z4019 u26 26),(R u71 Z366 71),(R u71 Z366 71)⟩,Z989,Z1958,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z520,Z4103,Z520,Z520⟩,(R Z1205 u56 56),Z2250,Z3324⟩,⟨(R Z676 u142 142),Z1555,Z2406,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z728 u143 143),Z1584,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z187,Z3966,Z187,Z187⟩,Z864,Z1813,(R (R Z2722 u54 54) u181 181)⟩,⟨⟨(R u65 Z428 65),Z4042,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1028,Z2064,(R u57 Z3124 57)⟩,⟨⟨Z573,Z4132,Z573,Z573⟩,Z1341,(R u37 Z2287 37),Z3424⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3906,(R u1 Z40 1),(R u1 Z40 1)⟩,Z765,Z1606,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z315 7),Z3985,(R u7 Z315 7),(R u7 Z315 7)⟩,Z919,Z1849,(R u120 (R u118 Z2889 118) 120)⟩,⟨⟨Z472,Z4064,Z472,Z472⟩,(R (R Z1101 u54 54) u150 150),Z2126,(R (R Z3233 u64 64) u191 191)⟩,⟨Z599,(R (R Z1391 u89 89) u92 92),Z2330,Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3925,(R u65 Z71 65),(R u65 Z71 65)⟩,Z788,(R Z1657 u92 92),Z2607⟩,⟨⟨(R u7 Z339 7),(R Z4004 u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,Z952,(R u37 Z1883 37),(R u57 Z2928 57)⟩,⟨⟨Z494,Z4085,Z494,Z494⟩,(R u71 Z1171 71),(R (R Z2191 u44 44) u171 171),(R u120 Z3299 120)⟩,⟨(R Z649 u69 69),(R (R Z1498 u89 89) u94 94),(R u126 Z2374 126),Z3633⟩⟩,⟨⟨⟨Z157,Z3947,Z157,Z157⟩,Z808,Z1728,Z2650⟩,⟨⟨(R u71 Z370 71),(R Z4023 u26 26),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R u57 Z3012 57)⟩,⟨⟨Z526,Z4107,Z526,Z526⟩,(R u120 Z1217 120),Z2256,Z3351⟩,⟨Z691,Z1559,Z2414,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z740 71),Z1589,Z2474⟩,⟨⟨Z247,Z3970,Z247,Z247⟩,Z876,Z1819,Z2821⟩,⟨⟨Z444,Z4049,Z444,Z444⟩,(R Z1047 u5 5),(R u57 Z2076 57),(R u121 Z3143 121)⟩,⟨⟨Z579,Z4139,Z579,Z579⟩,Z1358,(R Z2299 u173 173),Z3441⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3910,(R u1 Z44 1),(R u1 Z44 1)⟩,Z771,Z1620,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z320 71),Z3989,(R u71 Z320 71),(R u71 Z320 71)⟩,Z926,Z1859,(R u120 (R u118 Z2900 118) 120)⟩,⟨⟨Z478,Z4068,Z478,Z478⟩,(R u7 Z1137 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3247⟩,⟨(R Z621 u5 5),Z1449,Z2342,Z3560⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3929,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z795,(R u37 (R u1 Z1672 1) 37),(R Z2618 u179 179)⟩,⟨⟨(R u7 Z343 7),(R Z4008 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,Z964,(R u101 Z1898 101),(R u121 Z2937 121)⟩,⟨⟨Z500,Z4089,Z500,Z500⟩,Z1182,(R Z2196 u171 171),(R u126 Z3306 126)⟩,⟨Z664,Z1508,Z2385,Z3649⟩⟩,⟨⟨⟨Z161,Z3951,Z161,Z161⟩,(R u1 Z817 1),Z1734,Z2657⟩,⟨⟨(R u1 Z392 1),(R Z4027 u26 26),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1000,(R u101 (R u71 Z2000 71) 101),(R u121 Z3036 121)⟩,⟨⟨Z535,Z4114,Z535,Z535⟩,(R u120 Z1228 120),Z2264,Z3372⟩,⟨(R Z703 u94 94),Z1564,Z2430,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3898,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z748 71),Z1594,Z2481⟩,⟨⟨(R Z269 u5 5),(R Z3974 u114 114),(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z885 u26 26),Z1837,(R u120 Z2837 120)⟩,⟨⟨Z455,Z4053,Z455,Z455⟩,Z1078,(R u121 Z2096 121),(R u126 (R u118 Z3192 118) 126)⟩,⟨⟨Z587,Z4146,Z587,Z587⟩,(R (R Z1365 u28 28) u155 155),(R u101 Z2311 101),Z3449⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3916,(R u65 Z63 65),(R u65 Z63 65)⟩,Z775,(R (R Z1630 u64 64) u160 160),(R (R (R Z2563 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z330 71),(R Z3993 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,Z940,Z1868,(R u57 Z2920 57)⟩,⟨⟨Z482,Z4072,Z482,Z482⟩,(R u7 Z1148 7),(R Z2164 u122 122),Z3260⟩,⟨Z626,(R Z1469 u157 157),(R Z2354 u62 62),Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3939,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z799,(R u101 (R u65 Z1698 65) 101),Z2641⟩,⟨⟨(R u71 Z362 71),(R Z4012 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,Z971,(R u37 Z1909 37),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨Z512,Z4093,Z512,Z512⟩,Z1193,Z2219,Z3320⟩,⟨Z671,(R (R Z1525 u26 26) u62 62),Z2392,Z3665⟩⟩,⟨⟨⟨Z178,Z3955,Z178,Z178⟩,(R u1 Z825 1),(R (R Z1761 u102 102) u114 114),(R u60 Z2667 60)⟩,⟨⟨(R u1 Z401 1),Z4034,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1017 u92 92),Z2029,(R u121 Z3040 121)⟩,⟨⟨Z545,Z4118,Z545,Z545⟩,(R u57 Z1253 57),(R Z2273 u124 124),Z3384⟩,⟨(R u7 Z713 7),Z1569,Z2435,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3820,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u7 Z722 7),Z1581,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z184,Z3963,Z184,Z184⟩,(R u65 Z849 65),Z1788,(R u37 Z2712 37)⟩,⟨⟨(R u65 Z418 65),Z4039,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1022 u92 92),(R u120 Z2056 120),(R u57 Z3117 57)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4123,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u37 Z2281 37),Z3413⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3903 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,Z761,Z1603,Z2487⟩,⟨⟨(R u7 Z305 7),Z3982,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z915 u86 86) u114 114),(R (R Z1844 u44 44) u164 164),(R u120 (R u118 Z2886 118) 120)⟩,⟨⟨Z467,Z4058,Z467,Z467⟩,(R (R Z1098 u54 54) u150 150),Z2117,Z3226⟩,⟨⟨(R Z596 u92 92),(R Z4157 u114 114),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1388 u89 89) u92 92),(R u101 Z2322 101),Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3922,(R u65 Z68 65),(R u65 Z68 65)⟩,Z780,(R (R Z1654 u92 92) u94 94),Z2601⟩,⟨⟨(R u7 Z335 7),(R Z4001 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,Z947,(R u37 Z1876 37),(R u57 Z2925 57)⟩,⟨⟨Z488,Z4082,Z488,Z488⟩,(R u71 Z1165 71),Z2170,(R u126 Z3293 126)⟩,⟨Z644,(R (R Z1494 u89 89) u94 94),(R u126 Z2367 126),Z3610⟩⟩,⟨⟨⟨Z154,Z3944,Z154,Z154⟩,Z804,Z1724,Z2646⟩,⟨⟨(R u71 Z367 71),(R Z4020 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z991 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z522,Z4104,Z522,Z522⟩,(R Z1206 u56 56),Z2251,Z3325⟩,⟨(R Z677 u142 142),Z1556,Z2408,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z733 71),Z1585,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z188,Z3967,Z188,Z188⟩,Z865,Z1814,Z2806⟩,⟨⟨(R u65 Z431 65),Z4043,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1030,(R u57 Z2067 57),(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨Z574,Z4133,Z574,Z574⟩,Z1352,(R u37 Z2290 37),Z3425⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3907,(R u1 Z41 1),(R u1 Z41 1)⟩,Z768,Z1608,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z316 7),Z3986,(R u7 Z316 7),(R u7 Z316 7)⟩,Z921,Z1852,(R u120 Z2893 120)⟩,⟨⟨Z473,Z4065,Z473,Z473⟩,(R (R Z1102 u54 54) u150 150),Z2135,(R (R Z3234 u64 64) u191 191)⟩,⟨Z602,(R Z1392 u92 92),Z2333,Z3545⟩⟩,⟨⟨⟨Z88,Z3926,Z88,Z88⟩,Z790,(R (R Z1658 u92 92) u94 94),Z2613⟩,⟨⟨(R u7 Z340 7),(R Z4005 u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,Z954,(R u37 Z1885 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z496,Z4086,Z496,Z496⟩,(R u71 Z1172 71),(R (R Z2193 u44 44) u171 171),Z3300⟩,⟨(R Z651 u69 69),(R Z1499 u89 89),(R Z2377 u102 102),Z3635⟩⟩,⟨⟨⟨Z158,Z3948,Z158,Z158⟩,Z809,Z1729,Z2651⟩,⟨⟨Z386,(R Z4024 u26 26),Z386,Z386⟩,(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u57 Z3013 57)⟩,⟨⟨Z529,(R Z4108 u114 114),Z529,Z529⟩,Z1225,Z2258,Z3352⟩,⟨(R Z699 u94 94),Z1560,Z2415,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z742 71),Z1590,Z2478⟩,⟨⟨Z261,Z3971,Z261,Z261⟩,Z877,Z1822,Z2824⟩,⟨⟨Z447,Z4050,Z447,Z447⟩,Z1060,(R u57 Z2080 57),(R u121 Z3144 121)⟩,⟨⟨Z581,Z4140,Z581,Z581⟩,(R (R Z1362 u28 28) u155 155),(R u101 Z2304 101),Z3443⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3912,(R u1 Z45 1),(R u1 Z45 1)⟩,Z772,(R (R Z1627 u28 28) u160 160),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z321 71),Z3990,(R u71 Z321 71),(R u71 Z321 71)⟩,Z932,Z1865,(R u120 (R u118 Z2901 118) 120)⟩,⟨⟨Z479,Z4069,Z479,Z479⟩,(R u7 Z1139 7),(R (R Z2142 u58 58) u170 170),Z3255⟩,⟨(R Z623 u5 5),Z1452,Z2344,Z3598⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3930,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z796,(R u37 (R u1 Z1677 1) 37),(R Z2619 u179 179)⟩,⟨⟨(R u7 Z344 7),(R Z4009 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,Z966,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R u121 Z2939 121)⟩,⟨⟨Z503,Z4090,Z503,Z503⟩,Z1183,Z2211,(R u120 Z3310 120)⟩,⟨Z665,Z1514,Z2386,Z3651⟩⟩,⟨⟨⟨Z162,Z3952,Z162,Z162⟩,(R u1 Z819 1),Z1735,(R u60 Z2661 60)⟩,⟨⟨(R u1 Z395 1),(R (R Z4028 u26 26) u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1008,Z2011,(R u121 Z3037 121)⟩,⟨⟨Z538,Z4115,Z538,Z538⟩,(R u57 Z1248 57),Z2267,Z3373⟩,⟨(R Z704 u94 94),Z1565,Z2432,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3899,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z749 71),Z1595,Z2482⟩,⟨⟨(R Z270 u5 5),Z3975,(R Z270 u5 5),(R Z270 u5 5)⟩,Z892,(R (R Z1839 u44 44) u164 164),(R u120 Z2839 120)⟩,⟨⟨Z458,Z4054,Z458,Z458⟩,Z1081,(R u121 Z2100 121),(R u126 (R u118 Z3198 118) 126)⟩,⟨⟨Z590,(R Z4147 u114 114),Z590,Z590⟩,(R (R Z1366 u28 28) u155 155),(R u101 Z2313 101),Z3469⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3918,(R u65 Z64 65),(R u65 Z64 65)⟩,Z776,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z331 71),Z3994,(R u71 Z331 71),(R u71 Z331 71)⟩,Z942,Z1869,(R u57 Z2921 57)⟩,⟨⟨Z483,(R Z4073 u114 114),Z483,Z483⟩,(R u7 Z1149 7),(R Z2166 u122 122),Z3261⟩,⟨Z628,(R Z1470 u157 157),(R u126 Z2358 126),Z3603⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3940,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z800,(R u101 (R u65 Z1703 65) 101),Z2642⟩,⟨⟨(R u71 Z363 71),(R Z4016 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,Z973,(R u37 Z1910 37),Z2999⟩,⟨⟨Z514,Z4094,Z514,Z514⟩,Z1194,Z2220,Z3321⟩,⟨(R Z673 u142 142),(R (R Z1526 u26 26) u62 62),Z2394,Z3666⟩⟩,⟨⟨⟨Z179,Z3959,Z179,Z179⟩,(R Z833 u145 145),(R (R Z1763 u102 102) u114 114),(R u120 Z2679 120)⟩,⟨⟨(R u1 Z402 1),Z4035,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1018 u92 92),(R Z2034 u56 56),(R u121 Z3041 121)⟩,⟨⟨Z546,Z4119,Z546,Z546⟩,(R u57 Z1254 57),(R Z2274 u124 124),Z3385⟩,⟨(R u7 Z714 7),Z1571,Z2437,Z3753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2225677 ok2225677)
