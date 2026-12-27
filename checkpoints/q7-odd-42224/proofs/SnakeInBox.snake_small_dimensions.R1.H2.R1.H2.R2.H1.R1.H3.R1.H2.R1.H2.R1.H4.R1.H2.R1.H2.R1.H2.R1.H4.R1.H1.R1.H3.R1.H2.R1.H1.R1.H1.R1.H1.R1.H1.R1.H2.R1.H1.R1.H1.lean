import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 125906229469349) (lf 15302557780) (lf 125906229469349) (lf 125906229469349)) (lf 12101532530700077023240) (lf 132507057627309)) (node (node (lf 385055) (lf 13422362631) (lf 385055) (lf 385055)) (lf 59926403964965) (lf 51132995510293) (lf 8523833451)) (node (node (lf 819742003801809030) (lf 102265856147496) (lf 819742003801809030) (lf 819742003801809030)) (lf 3691421747) (lf 53332555702301) (lf 3482023)) (node (node (lf 12819095703) (lf 109963645616186) (lf 12819095703) (lf 12819095703)) (lf 106115557073053) (lf 65428391780423) (lf 3457327))) (node (node (node (lf 4630683653) (lf 3260783) (lf 4630683653) (lf 4630683653)) (node (lf 100616656707747) (lf 136354475212896) (lf 100616656707747) (lf 100616656707747)) (lf 1695949) (lf 110620845065368920025317422)) (node (node (lf 3288604689) (lf 16643981319) (lf 3288604689) (lf 3288604689)) (lf 3288719399) (lf 999917878962077846) (lf 69826975227999)) (node (node (lf 720660063086346376) (lf 100067101294636) (lf 720660063086346376) (lf 720660063086346376)) (lf 169328347742228) (lf 123709890928797) (lf 3457297)) (node (node (lf 87045020344130017658339344) (lf 116561118134336) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200551866543) (lf 62129454243881) (lf 3440955))) (node (node (node (lf 22541666164741) (lf 3187075) (lf 22541666164741) (lf 22541666164741)) (node (lf 57727649128457) (lf 139654620758136) (lf 57727649128457) (lf 57727649128457)) (lf 14027432133) (lf 13577312605488510795824)) (node (node (lf 29139004465171) (lf 13892780056) (lf 29139004465171) (lf 29139004465171)) (lf 1450033) (lf 136904298930389) (lf 17114734817)) (node (node (lf 119859250970779) (lf 102266661453876) (lf 119859250970779) (lf 119859250970779)) (lf 104465886920854) (lf 12913288357382577569822) (lf 3195163)) (node (node (lf 8265006124671624773784) (lf 16643981379) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 12953575601) (lf 136904835899593) (lf 3375433))) (node (node (node (lf 24740152582149) (lf 10200743943) (lf 24740152582149) (lf 24740152582149)) (lf 58826892337187) (lf 1712209) (lf 8121147447)) (node (node (lf 117110136348821) (lf 10469531676) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783085) (lf 8255135771) (lf 1144050660901912768)) (node (node (lf 8117414157133615939732) (lf 105565330604086) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 104466222637210) (lf 15101321437) (lf 3211559)) (node (node (lf 24741763391523) (lf 1753295) (lf 24741763391523) (lf 24741763391523)) (lf 125908377247941) (lf 1941613) (lf 3277139)))) (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (node (lf 30239321546787) (lf 138552693194836) (lf 30239321546787) (lf 30239321546787)) (lf 110514274869385) (lf 139104127393965)) (node (node (lf 1433745) (lf 14227767303) (lf 1433745) (lf 1433745)) (lf 11068532859376786292772) (lf 12544200348022960848916) (lf 8255135803)) (node (node (lf 18143619768341) (lf 11274936360) (lf 18143619768341) (lf 18143619768341)) (lf 3959873587) (lf 68725718556701) (lf 3178761)) (node (node (lf 35736342749213) (lf 14362820666) (lf 35736342749213) (lf 35736342749213)) (lf 139100905906333) (lf 13208400242012188368934) (lf 3424565))) (node (node (node (lf 73735) (lf 3375473) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 16107995248) (lf 127005875298467) (lf 127005875298467)) (lf 1925327) (lf 140203773452463)) (node (node (lf 10805715081) (lf 17046683655) (lf 10805715081) (lf 10805715081)) (lf 7449468967) (lf 122060220711062) (lf 1720444884832075870)) (node (node (lf 972865490711134344) (lf 11543371820) (lf 972865490711134344) (lf 972865490711134344)) (lf 12148048020) (lf 139103053717709) (lf 3227925)) (node (node (lf 123705863954589) (lf 126456722931776) (lf 123705863954589) (lf 123705863954589)) (lf 9371810785588751548590) (lf 66528037642313) (lf 3408193))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (lf 10920940892388331929608) (lf 13758931085) (lf 16175177905)) (node (node (lf 29138736029701) (lf 15302066200) (lf 29138736029701) (lf 29138736029701)) (lf 62125695688745) (lf 136903762026649) (lf 16980582625)) (node (node (lf 85837127537679366701088780) (lf 12080242740) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 104465886920854) (lf 140202699612375) (lf 3375389)) (node (node (lf 1335331) (lf 116561655005256) (lf 1335331) (lf 1335331)) (lf 565315) (lf 136905372803241) (lf 3490121))) (node (node (node (lf 42334217674757) (lf 11274616839) (lf 42334217674757) (lf 42334217674757)) (lf 10994520702001000833058) (lf 62128917192777) (lf 2039929)) (node (node (lf 116560313417877) (lf 116558702215196) (lf 116560313417877) (lf 116560313417877)) (lf 106114751766697) (lf 14967070875) (lf 3219847)) (node (node (lf 2214846491) (lf 13893025846) (lf 2214846491) (lf 2214846491)) (lf 106115557187765) (lf 1925349) (lf 3375401)) (node (node (lf 24741763391493) (lf 1867983) (lf 24741763391493) (lf 24741763391493)) (lf 12027628456416746422278) (lf 68727060930637) (lf 3490133)))) (node (node (node (node (lf 872488965) (lf 3408231) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 15436791910) (lf 56628540153895) (lf 56628540153895)) (lf 7969930299079227113608) (lf 69826572574827)) (node (node (lf 1695903) (lf 15033171975) (lf 1695903) (lf 1695903)) (lf 130303739076749) (lf 119311307415701) (lf 208915598884972)) (node (node (lf 10330320810210796666888) (lf 123156577386536) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3959840787) (lf 105181121517887267174711324) (lf 3326221)) (node (node (lf 35736342732825) (lf 131953878499386) (lf 35736342732825) (lf 35736342732825)) (lf 106115691405471) (lf 128108608413863) (lf 3359031))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 131956831289446) (lf 26940786663461) (lf 26940786663461)) (lf 5436448837) (lf 1974385)) (node (node (lf 7674638256168252833928) (lf 94568200896536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 119311441764505) (lf 140203706269886)) (node (node (lf 32437539397651) (lf 123156845821996) (lf 32437539397651) (lf 32437539397651)) (lf 65424633159703) (lf 9298167940976811344076) (lf 3293463)) (node (node (lf 106113677893785) (lf 139650862661696) (lf 106113677893785) (lf 106113677893785)) (lf 1581121) (lf 136904835916005) (lf 3522881))) (node (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (lf 1044931881915957412) (lf 663631) (lf 974931)) (node (node (lf 46731190509573) (lf 138548666662936) (lf 46731190509573) (lf 46731190509573)) (lf 35737416605713) (lf 136903761928345) (lf 16980385985)) (node (node (lf 88521223397517) (lf 123157382692916) (lf 88521223397517) (lf 88521223397517)) (lf 1414197357163462698) (lf 53332690051153) (lf 3522845)) (node (node (lf 10699336765825203077155) (lf 126457259802696) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 46734412161093) (lf 1925227) (lf 3244363))) (node (node (node (lf 95118293082253) (lf 12080021511) (lf 95118293082253) (lf 95118293082253)) (lf 102816082665643) (lf 101553901283135817486237712) (lf 8121139304)) (node (node (lf 30238650343447) (lf 126454307012636) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833297) (lf 68725987057755) (lf 3285391)) (node (node (lf 6375596059) (lf 15302311990) (lf 6375596059) (lf 6375596059)) (lf 103916399665309) (lf 1925283) (lf 3195179)) (node (node (lf 95119098552483) (lf 16107823216) (lf 95119098552483) (lf 95119098552483)) (lf 1035941177416278150) (lf 13429734148749316948012) (lf 3277149)))) (node (node (node (node (lf 1409392645) (lf 3359083) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 17047404670) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8560262142083443753096) (lf 69826572574767)) (node (node (lf 1140957193) (lf 15435874311) (lf 1140957193) (lf 1140957193)) (lf 8707709976289488486540) (lf 118761551593620) (lf 16980353213)) (node (node (lf 1261025489527668744) (lf 136350717116456) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 169328347856932) (lf 139103053766869) (lf 3260687)) (node (node (lf 35736342700049) (lf 12885450816) (lf 35736342700049) (lf 35736342700049)) (lf 140200686117047) (lf 1071984270166769830) (lf 3506487))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 136355548954736) (lf 57727112241161) (lf 57727112241161)) (lf 7315497029) (lf 62129856716849)) (node (node (lf 1812127763) (lf 105563317338136) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 136903762043081) (lf 17114833089)) (node (node (lf 10404369013426501148690) (lf 136350985551916) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11437512780695877238806) (lf 1826911) (lf 3424537)) (node (node (lf 123708011454621) (lf 15033172035) (lf 123708011454621) (lf 123708011454621)) (lf 175926222913568) (lf 136904835915945) (lf 3227973))) (node (node (node (lf 756688309946753158) (lf 3441023) (lf 756688309946753158) (lf 756688309946753158)) (lf 1044931881915941000) (lf 1712335) (lf 679987)) (node (node (lf 83418980732527781374738436) (lf 98966515908636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695639569) (lf 6376104027) (lf 16175079617)) (node (node (lf 103914654638229) (lf 136351522422836) (lf 103914654638229) (lf 103914654638229)) (lf 11585104749883086422042) (lf 1585320401457348640) (lf 3424547)) (node (node (lf 11476983971) (lf 139651399532616) (lf 11476983971) (lf 11476983971)) (lf 11953868503918561476612) (lf 13355992209000642732074) (lf 3440973))) (node (node (node (lf 253969) (lf 12483354682) (lf 253969) (lf 253969)) (lf 129205167022243) (lf 6107603027) (lf 8523849851)) (node (node (lf 100615985504407) (lf 139648446742556) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827497320616) (lf 53332555767885) (lf 3350935)) (node (node (lf 14966595743) (lf 138550679928886) (lf 14966595743) (lf 14966595743)) (lf 139100906021021) (lf 15369543845) (lf 3326251)) (node (node (lf 125905692565667) (lf 16913129596) (lf 125905692565667) (lf 125905692565667)) (lf 44535120437257) (lf 139104127639725) (lf 3277151))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 126458065109076) (lf 125906229502117) (lf 125906229502117)) (lf 12101532530700077006856) (lf 139104127590605)) (node (node (lf 9961593105864873607174) (lf 13422878792) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26941055082509) (lf 1531274456545771588) (lf 8523833435)) (node (node (lf 963857191877664902) (lf 105564391079976) (lf 963857191877664902) (lf 963857191877664902)) (lf 3959857203) (lf 68725987057693) (lf 3514795)) (node (node (lf 14966579351) (lf 12482895930) (lf 14966579351) (lf 14966579351)) (lf 103915996946589) (lf 65428391780391) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 100617059377319) (lf 138553498501216) (lf 100617059377319) (lf 100617059377319)) (lf 1794253) (lf 110621361578709332567638062)) (node (node (lf 5436219409) (lf 16644104312) (lf 5436219409) (lf 5436219409)) (lf 7449485359) (lf 122060287959190) (lf 14093884496544902529118)) (node (node (lf 7969714099905612644488) (lf 102266124582956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366241058964) (lf 139103322218701) (lf 3490065)) (node (node (lf 87046200935750735069642768) (lf 14362869824) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866527) (lf 66527500755017) (lf 3522875))) (node (node (node (lf 40133852209157) (lf 3219847) (lf 40133852209157) (lf 40133852209157)) (node (lf 10920688686960707141640) (lf 139654889193596) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 15906513101) (lf 13577312605488242360368)) (node (node (lf 46732801122323) (lf 116558433779736) (lf 46732801122323) (lf 46732801122323)) (lf 26941189365801) (lf 123709622493337) (lf 17114734785)) (node (node (lf 1286173) (lf 105565196386356) (lf 1286173) (lf 1286173)) (lf 12752183462) (lf 123710025195735) (lf 3244315)) (node (node (lf 8265006124671624773776) (lf 16912449603) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12953575585) (lf 136904835899561) (lf 3408201))) (node (node (node (lf 24740957921293) (lf 10201653272) (lf 24740957921293) (lf 24740957921293)) (lf 58827831877675) (lf 53331750395977) (lf 8523800679)) (node (node (lf 98966516727957) (lf 109961632350236) (lf 98966516727957) (lf 98966516727957)) (lf 132503030849709) (lf 104576584825608357357961242) (lf 3162371)) (node (node (lf 8117414157133615939724) (lf 12214362166) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 855787295844155546) (lf 15101304993) (lf 3227943)) (node (node (lf 29139809902627) (lf 15033172047) (lf 29139809902627) (lf 29139809902627)) (lf 125358017413317) (lf 68727060930667) (lf 3375445)))) (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 139652204838996) (lf 56627600613411) (lf 56627600613411)) (lf 128106595147913) (lf 8855504637150434525356)) (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (lf 90673421184014633310388236) (lf 1531274456545656852) (lf 2072701)) (node (node (lf 13745439023113) (lf 13892911144) (lf 13745439023113) (lf 13745439023113)) (lf 3691405347) (lf 68725718491165) (lf 3211529)) (node (node (lf 35736342749209) (lf 123157785346106) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401632412) (lf 108203214782563847118569510) (lf 3473717))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 16644866168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1925339) (lf 9372026984762366017742)) (node (node (lf 11879456905) (lf 17046757502) (lf 11879456905) (lf 11879456905)) (lf 11142328842871013457958) (lf 123709622509781) (lf 1720444884563640414)) (node (node (lf 972865490711117960) (lf 13892943916) (lf 972865490711117960) (lf 972865490711117960)) (lf 103366241058964) (lf 121510330736797) (lf 3211543)) (node (node (lf 106113677910169) (lf 131954281152576) (lf 106113677910169) (lf 106113677910169)) (lf 9371810785588751548574) (lf 66528037642281) (lf 3440961))) (node (node (node (lf 40134926082057) (lf 3441021) (lf 40134926082057) (lf 40134926082057)) (lf 10920940892388331913224) (lf 15906611405) (lf 16174948529)) (node (node (lf 46730922074117) (lf 126454038577176) (lf 46730922074117) (lf 46730922074117)) (lf 62126769446959) (lf 136904298930377) (lf 16980582593)) (node (node (lf 10478164982626875818004) (lf 13893009460) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 104465886920854) (lf 8265145767599913156766) (lf 3391773)) (node (node (lf 2617548835) (lf 14362935368) (lf 2617548835) (lf 2617548835)) (lf 581699) (lf 136904835670185) (lf 3539273))) (node (node (node (lf 42334217805837) (lf 11275395112) (lf 42334217805837) (lf 42334217805837)) (lf 10994736874783114616866) (lf 53331750363153) (lf 8121139304)) (node (node (lf 1237015) (lf 14362574876) (lf 1237015) (lf 1237015)) (lf 97318390276241) (lf 122060556427418) (lf 3227907)) (node (node (lf 2214846487) (lf 116560447045686) (lf 2214846487) (lf 2214846487)) (lf 106115557187757) (lf 1876131) (lf 3424553)) (node (node (lf 29139809902597) (lf 15435874383) (lf 29139809902597) (lf 29139809902597)) (lf 12027736546106338197510) (lf 68727060930605) (lf 3539285)))) (node (node (node (node (lf 1409359877) (lf 3424615) (lf 1409359877) (lf 1409359877)) (node (lf 30239724199971) (lf 16107880560) (lf 30239724199971) (lf 30239724199971)) (lf 8560226109437932765320) (lf 62129856929839)) (node (node (lf 1695919) (lf 15033491552) (lf 1695919) (lf 1695919)) (lf 6936768500368374268044) (lf 120960776315076) (lf 208915598884956)) (node (node (lf 1261025489527685140) (lf 15302197288) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1482805) (lf 123709890978005) (lf 3162383)) (node (node (lf 53328528777241) (lf 136351925076026) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117051) (lf 16040911047) (lf 3408183))) (node (node (node (lf 1237127) (lf 3506545) (lf 1237127) (lf 1237127)) (node (lf 57727112241189) (lf 136354877866086) (lf 57727112241189) (lf 57727112241189)) (lf 6241787981) (lf 62129856946257)) (node (node (lf 1543675923) (lf 98966247473176) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 123709622509769) (lf 17114833145)) (node (node (lf 50031738724379) (lf 15302230060) (lf 50031738724379) (lf 50031738724379)) (lf 1396146124410372118) (lf 9298167940976811344028) (lf 3326231)) (node (node (lf 123705863938201) (lf 13422362691) (lf 123705863938201) (lf 123705863938201)) (lf 175926222913568) (lf 136905372803303) (lf 3547567))) (node (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (lf 8560081976655523119240) (lf 647239) (lf 974899)) (node (node (lf 46732801187861) (lf 139648178307096) (lf 46732801187861) (lf 46732801187861)) (lf 62126769446957) (lf 9150593986187843240136) (lf 16712081633)) (node (node (lf 103914386186389) (lf 15302295604) (lf 103914386186389) (lf 103914386186389)) (lf 1414197357163462682) (lf 53332690051105) (lf 3178785)) (node (node (lf 11208532131) (lf 131954818023496) (lf 11208532131) (lf 11208532131)) (lf 46734143692805) (lf 7449976939) (lf 3260747))) (node (node (node (lf 112710479126669) (lf 12080701492) (lf 112710479126669) (lf 112710479126669)) (lf 102815948431523) (lf 123709085556937) (lf 991336)) (node (node (lf 84022336846697872777953286) (lf 131951865233436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751733905) (lf 53332555816989) (lf 3293443)) (node (node (lf 6375596055) (lf 126456051843126) (lf 6375596055) (lf 6375596055)) (lf 139100906021045) (lf 128658297356450) (lf 3244331)) (node (node (lf 99517145063587) (lf 16643981391) (lf 99517145063587) (lf 99517145063587)) (lf 1035945575865442438) (lf 132507057873069) (lf 3162463)))) (node (node (node (node (lf 2483134469) (lf 3178861) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 15302656096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 745549) (lf 69826438324327)) (node (node (lf 2214731785) (lf 15436144742) (lf 2214731785) (lf 2214731785)) (lf 8707709974640019669132) (lf 120960574849172) (lf 139104060407996)) (node (node (lf 84122774184073) (lf 138549740404776) (lf 84122774184073) (lf 84122774184073)) (lf 169328347856916) (lf 121510733455517) (lf 3293455)) (node (node (lf 53328528744465) (lf 109964048269376) (lf 53328528744465) (lf 53328528744465)) (lf 105015911309487) (lf 1908841) (lf 3522871))) (node (node (node (lf 13745036271621) (lf 3539315) (lf 13745036271621) (lf 13745036271621)) (node (lf 26940786647049) (lf 138554572243056) (lf 26940786647049) (lf 26940786647049)) (lf 5167947789) (lf 62129722695729)) (node (node (lf 1220629) (lf 10201096216) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 119311441666201) (lf 17114800369)) (node (node (lf 102815008792731) (lf 138550008840236) (lf 102815008792731) (lf 102815008792731)) (lf 1396180759362191382) (lf 69825498701915) (lf 3473689)) (node (node (lf 106113677861009) (lf 1867843) (lf 106113677861009) (lf 106113677861009)) (lf 175926222913568) (lf 128108608430249) (lf 3211591))) (node (node (node (lf 900803498022609030) (lf 3473791) (lf 900803498022609030) (lf 900803498022609030)) (lf 1400875) (lf 1695943) (lf 1666398940255895602)) (node (node (lf 99516339658901) (lf 100066027552796) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446929) (lf 6241869851) (lf 1144052860462170304)) (node (node (lf 103914386137229) (lf 138550545711156) (lf 103914386137229) (lf 103914386137229)) (lf 105015911211163) (lf 12986944728738600452128) (lf 3506467)) (node (node (lf 1368227) (lf 14227767375) (lf 1368227) (lf 1368227)) (lf 117111747322053) (lf 1941739) (lf 3178833))) (node (node (node (lf 385041) (lf 12885426183) (lf 385041) (lf 385041)) (lf 1053937981860438178) (lf 5704933395) (lf 8389615723)) (node (node (lf 118208171548823) (lf 94569274638376) (lf 118208171548823) (lf 118208171548823)) (lf 8855301943827497320592) (lf 68725987057749) (lf 3416479)) (node (node (lf 10671579287) (lf 139650191573046) (lf 10671579287) (lf 10671579287)) (lf 106115557138605) (lf 128108474179749) (lf 3391789)) (node (node (lf 125906229436579) (lf 17046683727) (lf 125906229436579) (lf 125906229436579)) (lf 57729259970569) (lf 139104396091621) (lf 3293535))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 286725) (lf 286725)) (node (lf 1026915284316102818) (lf 131955623329876) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 114912455614661) (lf 139104127590573)) (node (node (lf 1187975) (lf 1105999) (lf 1187975) (lf 1187975)) (lf 59926403915789) (lf 1531274456545771540) (lf 8523833403)) (node (node (lf 963870386419851398) (lf 11274838056) (lf 963870386419851398) (lf 963870386419851398)) (lf 3557187619) (lf 68725718556749) (lf 3547567)) (node (node (lf 14966841503) (lf 13893058618) (lf 14966841503) (lf 14966841503)) (lf 139100905971885) (lf 65427854647335) (lf 3375413))) (node (node (node (lf 78582687194285503361908741) (lf 3309935) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 127005875314855) (lf 139653010145376) (lf 127005875314855) (lf 127005875314855)) (lf 1925325) (lf 140203907735783)) (node (node (lf 82209907429036952849055752) (lf 16912449543) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3154468903) (lf 118761685827734) (lf 1720444884832141422)) (node (node (lf 972865490711134356) (lf 105564659515436) (lf 972865490711134356) (lf 972865490711134356)) (lf 12617949348) (lf 123709890863261) (lf 3178773)) (node (node (lf 88521357631641) (lf 123158187999296) (lf 88521357631641) (lf 88521357631641)) (lf 140200551833775) (lf 66527500754985) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 3375485) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331929636) (lf 14832738501) (lf 13577312604388730732592)) (node (node (lf 29139004497941) (lf 14362542104) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622125) (lf 136903762026697) (lf 17114603713)) (node (node (lf 51129237020685) (lf 12080144436) (lf 51129237020685) (lf 51129237020685)) (lf 12752183446) (lf 140202833862871) (lf 3277083)) (node (node (lf 8265006124671624741008) (lf 13422420040) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 12953460897) (lf 128108474212521) (lf 3424585))) (node (node (node (lf 42334217707533) (lf 10469212167) (lf 42334217707533) (lf 42334217707533)) (lf 58827831894059) (lf 62128917192781) (lf 8523800631)) (node (node (lf 116558702772373) (lf 10469629980) (lf 116558702772373) (lf 116558702772373)) (lf 106114751783081) (lf 14967087323) (lf 3187075)) (node (node (lf 8117414157133615890572) (lf 109963377180726) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103366643761306) (lf 8302034753247350751392) (lf 3260711)) (node (node (lf 29140078338083) (lf 15034081376) (lf 29140078338083) (lf 29140078338083)) (lf 125358554316997) (lf 62129722712109) (lf 3391829)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 15034138720) (lf 30239724216359) (lf 30239724216359)) (lf 128106595131529) (lf 1957999)) (node (node (lf 1433735) (lf 1753095) (lf 1433735) (lf 1433735)) (lf 11068532859376786292748) (lf 121510599237829) (lf 68727732019293)) (node (node (lf 18143619768329) (lf 116559507521576) (lf 18143619768329) (lf 18143619768329)) (lf 3691405331) (lf 105180088500219139439820828) (lf 3326217)) (node (node (lf 53328528793625) (lf 15302344762) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405495) (lf 15638257863) (lf 3506485))) (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 16913301628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 128657491869900) (lf 8855513644349823500462)) (node (node (lf 14026940553) (lf 85772107743256) (lf 14026940553) (lf 14026940553)) (lf 11879702695) (lf 119311441764553) (lf 17114718399)) (node (node (lf 1269787) (lf 116559775957036) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 139103053717661) (lf 3227927)) (node (node (lf 123705863954585) (lf 136352327729216) (lf 123705863954585) (lf 123705863954585)) (lf 9371810785588751483038) (lf 62129453998121) (lf 3473729))) (node (node (node (lf 79791760533807327459983364) (lf 3473789) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104447402121) (lf 14832738445) (lf 8892402629997261095088)) (node (node (lf 46732801155093) (lf 131951596797976) (lf 46732801155093) (lf 46732801155093)) (lf 35737416605737) (lf 123709622395033) (lf 16980517089)) (node (node (lf 10478164982626875768844) (lf 116560312827956) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1531963) (lf 9371954918371161129118) (lf 3440925)) (node (node (lf 2885984291) (lf 123158724870216) (lf 2885984291) (lf 2885984291)) (lf 680003) (lf 9150666052579048063176) (lf 3162443))) (node (node (node (lf 9887797112474236461060) (lf 11543085063) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736881380318601250) (lf 62127843385361) (lf 8121139304)) (node (node (lf 17044108140563) (lf 123155772080156) (lf 17044108140563) (lf 17044108140563)) (lf 132503030833321) (lf 1810525) (lf 3252619)) (node (node (lf 6375612447) (lf 14362787894) (lf 6375612447) (lf 6375612447)) (lf 106115557187741) (lf 1925351) (lf 3457321)) (node (node (lf 29140078338053) (lf 15436734566) (lf 29140078338053) (lf 29140078338053)) (lf 127008023060679) (lf 62129722466349) (lf 3359067)))) (node (node (node (node (lf 2483101701) (lf 3457383) (lf 2483101701) (lf 2483101701)) (node (lf 56628540137507) (lf 16644751480) (lf 56628540137507) (lf 56628540137507)) (lf 8560262138234951729288) (lf 69826572574823)) (node (node (lf 927837191354318982) (lf 1867783) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488486564) (lf 990910679573102740) (lf 1711436586065690716)) (node (node (lf 1261021641035644936) (lf 126455112319016) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 29140480991253) (lf 139103322218715) (lf 3211535)) (node (node (lf 35736342732817) (lf 138550948364346) (lf 35736342732817) (lf 35736342732817)) (lf 106115691372719) (lf 15503777959) (lf 3424567))) (node (node (node (lf 1368199) (lf 3539313) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 138553901154406) (lf 26940786663433) (lf 26940786663433)) (lf 7315529805) (lf 62129856946225)) (node (node (lf 1812111379) (lf 100065759117336) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 136904298930391) (lf 17114833137)) (node (node (lf 10404224882845128286226) (lf 126455380754476) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1396180759362289702) (lf 9298167940976811278492) (lf 3375385)) (node (node (lf 106113677893777) (lf 14227767363) (lf 106113677893777) (lf 106113677893777)) (lf 21475369008) (lf 132506789404841) (lf 3178821))) (node (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (lf 1044928033423917192) (lf 778319) (lf 1007699)) (node (node (lf 46732801122309) (lf 92369446043676) (lf 46732801122309) (lf 46732801122309)) (lf 35737416572945) (lf 8265118743802991411352) (lf 16712081601)) (node (node (lf 121506572230805) (lf 126455917625396) (lf 121506572230805) (lf 121506572230805)) (lf 1414197357163397146) (lf 53332689952801) (lf 3211553)) (node (node (lf 11476967587) (lf 136352864600136) (lf 11476967587) (lf 11476967587)) (lf 46734412128261) (lf 7315742763) (lf 3293515))) (node (node (node (lf 112711552966797) (lf 12214255623) (lf 112711552966797) (lf 112711552966797)) (lf 129204227498147) (lf 132505178546321) (lf 16712016089)) (node (node (lf 10256524826167014998022) (lf 136349911810076) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 132504104607913) (lf 68725718605909) (lf 3318163)) (node (node (lf 10805829787) (lf 131953610063926) (lf 10805829787) (lf 10805829787)) (lf 103916399599773) (lf 15638241477) (lf 3260715)) (node (node (lf 125905424130211) (lf 16644694136) (lf 125905424130211) (lf 125905424130211)) (lf 1646665) (lf 139104127639781) (lf 3211615)))) (node (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 126458870415456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 876635) (lf 69826438324271)) (node (node (lf 3288473609) (lf 16107044871) (lf 3288473609) (lf 3288473609)) (lf 8707709976289488437388) (lf 119311441649815) (lf 2089087)) (node (node (lf 119307280507029) (lf 139649252048936) (lf 119307280507029) (lf 119307280507029)) (lf 1387137825643986964) (lf 139103053766813) (lf 3326223)) (node (node (lf 53330676293657) (lf 12885549120) (lf 53330676293657) (lf 53330676293657)) (lf 105015911309471) (lf 66528037642343) (lf 3359035))) (node (node (node (lf 22541129293829) (lf 3252619) (lf 22541129293829) (lf 22541129293829)) (node (lf 57727649128485) (lf 139654083887216) (lf 57727649128485) (lf 57727649128485)) (lf 7315628109) (lf 13577312605488510992464)) (node (node (lf 29138736029715) (lf 109961363914776) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 136903762043033) (lf 17114800353)) (node (node (lf 120409073885339) (lf 139649520484396) (lf 120409073885339) (lf 120409073885339)) (lf 11437512780695877238806) (lf 69825498701855) (lf 3490073)) (node (node (lf 123705863905425) (lf 15435874371) (lf 123705863905425) (lf 123705863905425)) (lf 175926222913568) (lf 136905372803301) (lf 3227975))) (node (node (node (lf 900812294115631238) (lf 3506559) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747504683) (lf 1827023) (lf 8523817079)) (node (node (lf 117108525703317) (lf 102265050841116) (lf 117108525703317) (lf 117108525703317)) (lf 91882494582086001678942224) (lf 6376087579) (lf 1144052860462039232)) (node (node (lf 6936696433977169445004) (lf 139650057355316) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 855787295844155546) (lf 1585320401457250336) (lf 3178789)) (node (node (lf 1400995) (lf 14228774996) (lf 1400995) (lf 1400995)) (lf 125907840344261) (lf 16040943787) (lf 3211601))) (node (node (node (lf 647185) (lf 12886007872) (lf 647185) (lf 647185)) (lf 1053944579064422562) (lf 12470404363979179180050) (lf 8389615707)) (node (node (lf 118209782161559) (lf 98967321215016) (lf 118209782161559) (lf 118209782161559)) (lf 8855301943827497287824) (lf 53332555767837) (lf 3424517)) (node (node (lf 12819095707) (lf 105565599039546) (lf 12819095707) (lf 12819095707)) (lf 106115557138589) (lf 1062977070777794724) (lf 3440941)) (node (node (lf 99517413531813) (lf 14363033684) (lf 99517413531813) (lf 99517413531813)) (lf 12101532530700077023300) (lf 132507057823917) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3473761) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 136353669906516) (lf 1368103) (lf 1368103)) (lf 128106595147973) (lf 130307497500845)) (node (node (lf 1302673) (lf 1695879) (lf 1302673) (lf 1302673)) (lf 11068262641749675245580) (lf 1531270608053633044) (lf 8255266875)) (node (node (lf 1253401) (lf 109962437656616) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 51132995575837) (lf 3383707)) (node (node (lf 1318945) (lf 116560715481146) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 13208400242012188368966) (lf 3391797))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (node (lf 100617059360931) (lf 15436906598) (lf 100617059360931) (lf 100617059360931)) (lf 1794255) (lf 140203773485287)) (node (node (lf 9731940489) (lf 16912539772) (lf 9731940489) (lf 9731940489)) (lf 7449468971) (lf 999917878962077846) (lf 1720444884832141406)) (node (node (lf 972861642219094152) (lf 109962706092076) (lf 972861642219094152) (lf 972861642219094152)) (lf 12617949332) (lf 139103322218653) (lf 3195157)) (node (node (lf 106113677910173) (lf 15302393920) (lf 106113677910173) (lf 106113677910173)) (lf 140200551833759) (lf 57731273269289) (lf 3375425))) (node (node (node (lf 40133852274697) (lf 3391869) (lf 40133852274697) (lf 40133852274697)) (lf 10920940888539839889416) (lf 15906480325) (lf 16175194289)) (node (node (lf 46731190542357) (lf 123155503644696) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622121) (lf 119311307448473) (lf 16980582641)) (node (node (lf 10477894764999764770828) (lf 109963242962996) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 12282282134) (lf 123710025162911) (lf 3326235)) (node (node (lf 8265006124671490523280) (lf 13893173320) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 869299194305052832) (lf 136905372803273) (lf 3457353))) (node (node (node (lf 24740957888517) (lf 10470088732) (lf 24740957888517) (lf 24740957888517)) (lf 58827831861283) (lf 53331750395921) (lf 7986798647)) (node (node (lf 116560313385109) (lf 13892812828) (lf 116560313385109) (lf 116560313385109)) (lf 132503030849705) (lf 14832853147) (lf 3195139)) (node (node (lf 1302559) (lf 12214460470) (lf 1302559) (lf 1302559)) (lf 104466155389082) (lf 1892581) (lf 3309863)) (node (node (lf 29140078370853) (lf 1867855) (lf 29140078370853) (lf 29140078370853)) (lf 1630279) (lf 68726792478765) (lf 3424597)))) (node (node (node (node (lf 1327238) (lf 3359079) (lf 1327238) (lf 1327238)) (node (lf 56628003282983) (lf 1867990) (lf 56628003282983) (lf 56628003282983)) (lf 8560262142083443769540) (lf 62129856929895)) (node (node (lf 1433759) (lf 1753223) (lf 1433759) (lf 1433759)) (lf 11068532859376786243596) (lf 121510599237781) (lf 1711436586065690716)) (node (node (lf 18143619751945) (lf 14362673192) (lf 18143619751945) (lf 18143619751945)) (lf 3959840803) (lf 105181121531399715726917660) (lf 3244301)) (node (node (lf 53330676293663) (lf 126456320278586) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405487) (lf 131407277777063) (lf 3522869))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 17047519358) (lf 1384489) (lf 1384489)) (lf 1679437) (lf 9372026984762365821102)) (node (node (lf 11879587985) (lf 92369177608216) (lf 11879587985) (lf 11879587985)) (lf 12819243183) (lf 136903762043093) (lf 17114587327)) (node (node (lf 32437673631771) (lf 14362705964) (lf 32437673631771) (lf 32437673631771)) (lf 30239992635415) (lf 139103053652125) (lf 3277079)) (node (node (lf 88521223381137) (lf 138551351017536) (lf 88521223381137) (lf 88521223381137)) (lf 9371810785588483047582) (lf 66527500509225) (lf 3506497))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 792726454291169416) (lf 15906480269) (lf 1007735)) (node (node (lf 29139004465157) (lf 136349643374616) (lf 29139004465157) (lf 29139004465157)) (lf 62125695672361) (lf 136904298930329) (lf 16980517057)) (node (node (lf 88521223397525) (lf 14362771508) (lf 88521223397525) (lf 88521223397525)) (lf 1414162721943142426) (lf 1843297) (lf 3473693)) (node (node (lf 2886000675) (lf 15302459464) (lf 2886000675) (lf 2886000675)) (lf 1613893) (lf 8855486620552901755048) (lf 3195211))) (node (node (node (lf 9887797121270329483268) (lf 11543830572) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 96218878664867) (lf 62128917192721) (lf 991350)) (node (node (lf 30238247673875) (lf 15302098972) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766673) (lf 53332555817045) (lf 3260675)) (node (node (lf 2080595991) (lf 123157516910646) (lf 2080595991) (lf 2080595991)) (lf 103916399665325) (lf 1892515) (lf 3522857)) (node (node (lf 10773096719422698307588) (lf 16107044943) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 963883583378350214) (lf 68726792233005) (lf 3244381)))) (node (node (node (node (lf 4630585349) (lf 3539303) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 16913186940) (lf 56628540203047) (lf 56628540203047)) (lf 8560262142083443769480) (lf 62129856897071)) (node (node (lf 1187857) (lf 1867911) (lf 1187857) (lf 1187857)) (lf 8707655931444491223180) (lf 120960776315028) (lf 208915598770268)) (node (node (lf 1261025489527685128) (lf 131952670539816) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387137825643986964) (lf 123709890977949) (lf 3244303)) (node (node (lf 53330676293661) (lf 139650460008506) (lf 53330676293661) (lf 53330676293661)) (lf 106115691372703) (lf 131407143297191) (lf 3473719))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 57727649128487) (lf 139653412798566) (lf 57727649128487) (lf 57727649128487)) (lf 6241755205) (lf 62129856913457)) (node (node (lf 3422724115) (lf 102264782405656) (lf 3422724115) (lf 3422724115)) (lf 16040452267) (lf 123709622509721) (lf 17114833121)) (node (node (lf 10404368998033204142098) (lf 131952938975276) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396180759362289686) (lf 9298167940976408625308) (lf 3408153)) (node (node (lf 123705863938193) (lf 1753155) (lf 123705863938193) (lf 123705863938193)) (lf 21475368992) (lf 136904835915977) (lf 3195205))) (node (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (lf 1044931881915957384) (lf 909391) (lf 1007667)) (node (node (lf 83417800140907063963435012) (lf 94568469331996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62126769446953) (lf 1794139) (lf 16711950529)) (node (node (lf 88521223348365) (lf 131953475846196) (lf 88521223348365) (lf 88521223348365)) (lf 11585104749883086422042) (lf 1585320401457348688) (lf 3391779)) (node (node (lf 1351843) (lf 138551887888456) (lf 1351843) (lf 1351843)) (lf 11953832472922519257092) (lf 7449960491) (lf 3342667))) (node (node (node (lf 112161729937549) (lf 12214919222) (lf 112161729937549) (lf 112161729937549)) (lf 102816082649251) (lf 8855446076609906966672) (lf 16712007896)) (node (node (lf 10256632915856606773254) (lf 138548935098396) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 132503030800529) (lf 68725718605853) (lf 3326211)) (node (node (lf 12819112095) (lf 136351656640566) (lf 12819112095) (lf 12819112095)) (lf 139100906021037) (lf 15906676933) (lf 3309867)) (node (node (lf 99517413499043) (lf 16912449615) (lf 99517413499043) (lf 99517413499043)) (lf 57729796874309) (lf 130307900350637) (lf 3244383)))) (node (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (node (lf 96218610196643) (lf 131956428636256) (lf 96218610196643) (lf 96218610196643)) (lf 12175328519692063703106) (lf 69826438291503)) (node (node (lf 5435957257) (lf 16107233392) (lf 5435957257) (lf 5435957257)) (lf 3288719403) (lf 122060287959238) (lf 69827243663455)) (node (node (lf 119307280507017) (lf 98967589650476) (lf 119307280507017) (lf 119307280507017)) (lf 1387137825643986964) (lf 123709890928845) (lf 3408145)) (node (node (lf 53330676293649) (lf 13893107776) (lf 53330676293649) (lf 53330676293649)) (lf 140200551866551) (lf 62129454243913) (lf 3391803))) (node (node (node (lf 40133315338245) (lf 3449251) (lf 40133315338245) (lf 40133315338245)) (node (lf 57727112224777) (lf 138555109113976) (lf 57727112224777) (lf 57727112224777)) (lf 100344827939109294114897932) (lf 13577312605488510992432)) (node (node (lf 46730922074131) (lf 10201194520) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715651750) (lf 123709622493385) (lf 17114800321)) (node (node (lf 119857371906203) (lf 100067638165556) (lf 119857371906203) (lf 119857371906203)) (lf 105015642742935) (lf 12913153249393756454942) (lf 3522841)) (node (node (lf 123708011454617) (lf 16107044931) (lf 123708011454617) (lf 123708011454617)) (lf 106115691421857) (lf 132506789388489) (lf 3342663))) (node (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (lf 32438613270563) (lf 1958095) (lf 8121147495)) (node (node (lf 117110136316053) (lf 105563585773596) (lf 117110136316053) (lf 117110136316053)) (lf 97318524526761) (lf 6107586587) (lf 1144052859925168320)) (node (node (lf 8117288054694580748428) (lf 102266795671606) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 104466222637226) (lf 1585320401323032608) (lf 3227941)) (node (node (lf 1351717) (lf 1753167) (lf 1351717) (lf 1351717)) (lf 125908377215173) (lf 1925291) (lf 3342673))) (node (node (node (lf 253959) (lf 1105987) (lf 253959) (lf 253959)) (lf 1417261) (lf 1744981) (lf 8389615675)) (node (node (lf 118209782210711) (lf 100066832859176) (lf 118209782210711) (lf 118209782210711)) (lf 8855301943827363070096) (lf 68725987057741) (lf 3449251)) (node (node (lf 14966579355) (lf 12482797626) (lf 14966579355) (lf 14966579355)) (lf 139101174472885) (lf 1892455) (lf 3457325)) (node (node (lf 125905692598437) (lf 123159530176596) (lf 125905692598437) (lf 125905692598437)) (lf 12101532526851584983048) (lf 139104396091565) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29fc5154bd38fce20fc3a642f584ae00d452c8258837f00fc01d81bf117a2f4417a441d8cc219ba17ac03b037e22e417a82e90072218c12b8b0d04b10bd601c8011002a00ec01f809d037e0bd420e88b085eb22e445e88b305ea2f462e288c885eb2f444318ad706fe0da446888b70cfe296412c82f5119a17ac5cec28f173a1a425e8c8b105d207f412c4bcf898a19da0dfc1bf178b21f453f89a6977b087c1274b5f882e10541ed8476837f06fc01f803905d22ef44418bc513aa2d7c2cd8bcd12ca003c0f88221049d2f36330867096bf220c1748b5e97970c0418e4bc5807e2f145e3c5c3139d2f1601f888305d200e45afcb5f04b12ef60df8039177a2eec2ddc59b0b7617145e24b7f8b8a2f1c5bf4bc98442003a5bfc9e916fd2f1e0468bc7043e003a5e3c08d05d22d7c1274bc5944e2f0e32f867087230e4404a4bc189a22efe0748126977b00e40df8b2d17770ba412c825703e22ee601a800e9757088c5d54bb7801e2ed6110834097670abc5d8c17701292ebe1108346975b04a400781ab044202545d5c39506812ea609481ab174602525d3c2e50446095a5d2c7010f152dfe04a8b7f14012e8e22c845b082d2e8627e8b9f829a1d3437f87890fce0c7c32c84888ea31c143a84b9d909a20c43bf41bf807e06fc5404b9b86fe2b5a0dfc1bf10df21bc53f8932972f0b9404a41bf81d6027c04d8013002e00e40df841d16d3254c4398a7e883b027404d803b00f2005400980110006000419087890dfe1d343be814d051e0a1c21e8b69083906fe5cb81be973307cc1924b4b96ba13f45a54b97963a00d453f41bf964e06fc5c88a0095df2bbc2454b958df62e4e401855e8e631344198c5cb0ced086610c83310cdd1bd637a87308883105c20a844107c92e465ae8b8f89fa2bba5c6c50302992e2e2688676971311fc0744b8789a22d925c2c56711952e0e2a284a29703159c4aa4b7f8356131c0944b7d8e562dee42187408ef721243bd4b79913e003a5bbc8a3001d2dd60948b738976253a577c55f15de1f925b8c4ed092d2dbe0fe832896db21cc0074b6b92862c9c4d04b698dd21cac07a4b67922621ac53f4b658b8219da5b1ca5b0f512d86437800e96bf07c40074b5d89fa122a5adc72b16b3210c3b84b5791922d564318a7e96a70dec1924b518cde233a5a7c38506492d3653b814c95332a643a54b4b8fce1bfc3a6814c9693181434d4b1b92b22c9c503441d80f600143b8841d16352d1e36488c6968b17144a94ab39566251a5a1ca5912a52d0648c89030d96246a596c5c516592cfe2ce866c967b222c4ee8094967719bc5034b3990fa003a59bc879001d2cd61008324966706fc58e8b2b92222cac59941bf943606fc599c4cd025106fe4d381bf14351dd63a288230ee92cc659389ff13422cbe26681bf02512cb62e58a2a9657240c0df891096530bd412b4b2781be131c0934b25939e170c4ea4b239286256c3658958964327fc50586bd140d2c7e26884bb14292c762e2820104a9107620e813304d92c6e3e7874100fa01e400380030272098c20f4219800a000c00080f304321cbc3b2c8230ec92c6657283b4958f17d45634b178d462c5656c8800962711141f14b11801e2c3e0eb8324961b074c0074b0b8f22215439a4b098c2e183c583c083083e1c54582c8430f9d2c0e215853496030d0c1a3818102052bfe1e7849895fb148424b4afb95220ef2543ca8707692be62ac8af78f5e202640588088af719d42bd849895eb132433b4af38ab22bc64238aef9092200a576ca8f10552bae31f86a315d32b644144ae784060c92572cac50d492b8e1dd8ac5958a214a409c83f10251e6e382879a95c313f40cb855895bf1a641934a7d94fa0ca256ec12d06a52b6e0cb83b895b321544294ad794b20c9256ac813107e2162569c1dd001d203e407858895a305ec0804acf827a13aa566c19107792b2e42c8795907e1e52564c225068616642b682bd0c5d2b1e301842c958b21543d3478f8e0a1e3a561c8490e6d2b0654f878c957f14243494837906e196a55ec1ab01292aee01c81168e13020c027871310821c2255cc13b06c12ade1b8832a956b199c2c44ab38402273a558c07105392abe3df871d81061be438e4aad8a061562555c1e7063108b60ec822c94cb29942424aa98f2e1c0440a8588954f02ec1934aa5897a272a551c19d076d2a8652f884a953f1c0c3f44a9d86060c6a54dca91076d2a6642487a8952f067454ac3b715271a4c548c7a9151f21244234a8d83ee003a545c855101d2a2633382cd04220ecc543c335150b1e9c541c8550f212a064e7888314ff15ac0074a7d83f6003a53dc1d70ae529e641f87aa94ef29c43a54a75829a052c0338131025e29ce00580830dce210c38a4a718df61ea41d9470f8ca21212037c14d029601bc098870f14df002c375c6ed0dd529b6181831894d70c0418c4a6986020c6a533c7eb07661ec638287b094cb1ea4531c8490fc92986005841f0dd620f43e84a5f8dfe1e2252ec67f0d211bde00586f90ded296e4248786836f020c16e871310821e0a0d4c1b70352025252cc1f3001d295e2da822504ad07560ea800e94ab08442c44a538a3a14bc2164a51842e185c2c4450188ca14042af4a4f92e616744ba4a4d87be124a525ca27149316745144a47927228e4522c2d30769) (ReplayFast.packedGroup 6 0x12fe06d832684ef03ac5528a81097e0c4c39888a3163626b45968b9b147e14240a48a2b0e9a080437f82590fce0b9413b8ba8954b06e425f4277899a122c27e8a20837f027404d803f002a004c01c81bf02862a9413b8a71128d192e111834684ef00e401f81bf0286192c5524153801e09dc1af815306cd2a960758aa495732ae404a464b8072025c07581bf0c962e844ac4bbf87420d7a3c8c129034a0254007821f068d192e2e584d1024e300406e8791006a00dc12b8441082e192c1ee479189a204a40d285cb17460254007821f03ae09520dfc09b007e00540098017002206fc3c84b9f812a29de111839b06811e464a388e313aa2f1c5cf41bf812e00e40df80eb0f22131c094873113ea228c4d6800f035602541728c1b0b8a28aa3c8c0eb163e2efa18bc147062e137e52f874c837f03ac01c81bf11ea172c6028bc111e906fe09a809d0136004c00881b994ee051a09ac0eb007a00ec01c81bf03722354457813511fa137c06d89030362048226fc039007a03ac0dc803f120e00ec457813511fa2fec593890c84331c1c3c88219066904d601e803b037222bc0df88d51742240c0d8803f120e03ac01c81350f1a1c0c3f484df121a307c06e812288e70a1c14785d504d906e601d8473013606e40df88ad10c6027455988c309be1f9437d87a918220df41dc88b89823218c56b4bfb813a026c53384de95df13ec5774bdd8b962e4e2658676956703845ee4473837203ac04f809b007e00e45c980db024206cc2398883139a2f7c56b89c9070e137c4eb8ab30fc92ca64d7838715ad11ce075803903722e4c06d812709762c9c09081b3007e06fc59489fd037e027c04d803b00f2137c3f286fb100611cc5064b93807200fc07581bf03722ca44718b2711d2137c3f286fb10061ea40df803f11c603ac04f809d013600ec03c803908e60eec6124b29897e156e06d8127163e156a559c6fb09f62e4a2adc0db06262acc19444bf91c61cc447a41b9982200ec5fd88b3026a1e3438187e909be230c3c386fb100600fc45e81bf013e026c03c8473118e12fc0dc4473800600042398c15026d11ce26e84db0ab506e6608803b17f622cc09a878d0e061fa426f88c30f121bfc425877d0f0a1c1c3c88ba1117206fc456803f117a027404b8079002a004401c800300021b4446881b901e61cac3748741026e138426d8692837304b436888d10cc20c045e6859b03720e04458828f0bd60cd44668207165106e62cd85210372218c0b1800f18360ba4464807707be11cc20c4c1197f606fc075803f007230446118943128e23645bac1b116e9309646f8b2f11d9308e0df80eb007e025c01c81350f1a1c0c3f484df175a30864cd88e3139206c406e8120975b307c6098bac983f131c25d89fc9827049c09480dd18252eb643388e711be23a426386ed975a04a446d800f03562f3404a859b05ca306a09ac1bf007601e400a8013000600045e5831d01e60c0c39681350dda1d0a26fc1bf007601e400980170006000407a872b0dd21d0409b84df09b61222608c03f1822307c25d8ba1129d307e60f85c51742254a60fc0eb007204a40df809717462e8443988d9034a003c04a821f04aa07d45a14c158e821ba4395841d01e52fee0df80eb013e026c01f803b002a004c01c8bfb1829307656c88449837095c0e98258983313ec2af4c15954a22f445c88b3119e172c5e788c30d96234436b88c709f630541904c17871a0d1260acb950f0d2a9655289d511ea26b40d88b1f02512a96398899b11c606c45528128982706c44d04bfb807e2fec608cba1128d303e560848697f700ec5fd8ba111652fee5968bfa981b03740934c0b84e60a52604c39f0689301e2968496980b131c09380dd171623d25fdc09d013600540098bfa980715c42164c01899a06cc0944bff95820c7a15ac2b501292fee58f8bfa97fb07d412a4bfb8cee29c44ac4bf98b82244a5fbc59d17eb244c5f9c56712292fc61c28bef83ee0caa0dfc03d037e2d9a5e8c1f7169d2d362848b4c855b21243a541bf807e00ec15688bd17a206fa5f6c59d17d72e1446441bf80760ab40df88b310c600e452c825517d3076c0074be783fa0bb412c4be583fa2d3a0dfc1bf1743027404d8015002629c25cfcb9f15ea27225cfcb9f174214244e686c913ad2f8e2668b4589762832156c013002a026c15681bf013a29c619085bb94e21e1a1eecba3082a105c1ee8476855b00fc15685bb168a251a2ddc03f007216ec01a8883164b2c7444b45bb855a2c9433480eb013e026c01f80970026005c01c85bb138e2f7c4e48b91139a173425b89ca8b9b04a40d68095001e296410f824f05ce15ac2b785cc8b772c942dd82ac97c3108422c845b07cb0f9420842ad81d6027c04d803f0026005c01c82ad006a00dc4398883163a2c9c44584411722133444942ad807e0ab453f89ce97bf037c5eeca5906510bd64e38129024e037c0078a59139209545c8821f05ea27325eac3ed09490bd60d68094855b03ac04f809b012e004c00b8039055a29fc4a942ad964e0bd453f89e914022e4450d84cd025206b45a18095055a0952592c03f17aa2cb45924bdb8a122f5e33f869297ab03ac01f803917ae2f525ecc6550d25165e2cb86b096bf2d7c2204bd7806a00dc439888311462c7459384d108812f5601f8a811716)) (q (ReplayFast.packedGroup 6 0x44c473c3b3118329e439c487986062aaa429c5ad08d210023f4c0fd068d1f9e333821106691f3616985eb0cfe1e46348878795220ed23bfc02b005a0ce23bec6570ca62c623a7c2110b4e091a3a6c19d15f61a423a5c0cd06411c9600580d90dc6210439247078cba19ba381c543093d1bfe42988550f091bee541884485cf0b9c04a46a990ce1aa237cc56f001d1b9647786ab8ace23c2354ca7f11dd192e07e84a28b9b0fb424f455b8cba19b2274c6e50f9a107a266c0fd17a911ce42186e687bb0b6c2378644874319e4348436d907e212a0e3c6650c2a168452a41c18382021c0e3417f82fe13a42a6431f87fe027c1fe42b1819a0c6c32c848684ef1aac32786a883731a141a841358ca6195c353407d8b5e19ca01fc2bb0562095a01ec84b007720fc3f340138cca0cda000c09f013a026c01e803f0076004c00b8011007203ac0008907115e09dc03e891b164e24345778911165630045a688d480fb00f40008277007622bc03e80f381b603ca03ec277007a00ec00088af007e241c09a80eb0136004c00b8011007223540dc83b116562c9c03e41b98022004c01e809b026a000404e81b880fb01f448641b9920606e446a431784e60d7a17ac6570d2509de000803d11fa00ec457803f120e04d4075809d013600540098011007209da172c007012a0ad609d839d06c109de13b88d514e2240c0d881290976243a003c271000d0a1e1ee8b5e800300ec0008b56843f185431e41bf9182156c46441538f9e107a0a4c2011191051e0708c0680f70dbc1b0400787360d7a000c13501d6027c04d803d007e025c0098017002200e4000831300f6001c06d8121036206cc43e899b16d626945778b28800f001c540407d96ba13f40a44007964e001c433887d11162d2c5978892800f2c9c189800716d623a459881470e962e6c37d8a091006140c2af400782a6001c5f18b4b11be2bbc5cd88f6800f2c9c09482b5001e01f45a588df000e2af203ec00f164e0ad409489a5035601f404a4153964e153c2668129056a06b404a800f00fb087c599407b800206fc075809f013600fc04b8013002e00e403d888300fa036c09081b3139a054c55989c882a7036c57780f313ad01f644188e300fa2f7c4e4407d9106271c3348b91139a272c25b85cd05e901ee00081bf01d6027c04d80970026005c01c807b01b6049c09081a518022c9c03e8b3d0c9610744b5414f84020ca2079c387064d01f625d80db168a2bbc1938387142d01ee03d84bb026a027404d8013002206e4475407b8072000403d8035164901ee01c80eb00022c9c15a81bf026a027404d80970026004409481b9001e001c04a8177176a0b92003c21f163a23ba000c13501d6027404d803f012e00540098017002200e400089c71106251c538899b000e238c61081b10242053c4c08303063e1e143c687070e061e743f484870caa0d4a003c99b1106271c18b898102ea051c3a686ff0f122f2c5db8964800303ac01c80f300f600045ba8942800303ac01c800110fa06c409484bb111d000601c8017002600540df8001012e03ac25d800700fa054c090421987420e8c04a4153934627840a7c36d02ea054a03ec1b11345001e25d814313120c0c18f878d0e061fa45d684870ca219ba000c039012e03ac04f809b0026005c6008129182606c44cf89a500022bbc0a789ae800303ac01c8c0101d6027c04e809b0076025c03e8079002a004c0088039000e000c00081290432304c0d8892512fa2694181831f0f0e1e2437d86ff10061df42af828709f213bc131847301e9054e0a98ab88ab718142b48a530d35086609481a50ab501ee0098015013602745388b7301e600e400b8013002a025c04d809d01d629c404f807b128208644a886f912b62bbc606894c8df321cc4a5814f86f2053a10cc03901d63004079407b837e03cc01c8013002a025c04d809d01d629c4439894b007a00ec03d807904321e4449f42198cc20c241de82190f4d1bb613983648dd303746034391894a223a1c7c6530cdd0ad65d185c517c1053e0948127029e0ad2079c135013a026c00a801300222c6c079803901d606fc04b8391071d11ce399841f077f1be43eb4391897623aa1c7c8df11ce219c37642e5883a236a079c0390022005c0098015012e026c04e80eb026a2c6c07982e482932f4c0a442e592862cbc4a8887312962d2c4a684c7025206ac04a894305ca21cc007821f1836093c2e28b4281e700440098015013602740758135163603cc43e831710f200d40a3874d0dfe1e245e58877071a0d0218bc303062d05d61c7839081e700e400880170026005404b809b013a027c0758135163600ec03d8079000a000c00081470e9a1d3c37f87010f121f9c3bf8bcb063e03cc32c83030e561ba43b8898508e60efc09481751256267c5d18b2f16fe2e444f243bf898e121c4d083bf125905d60ba8aa5098e121c4d083bf96fe2eea0bac3bf124205d45cf43bf856a0efc53b809503560e745968924877f258449083bf165b0a1c12d8366954b2a941b58bc4930b26144af897d17562cbc04a898b03562d7409484c7130d2c6e0dc8a7111b12a9609482b502ea156e04a800f05be07c45de42b586c20d940bb82b489bf0b7c04a4277828e137c19041bf826a03ac04e809b007e025c0098017002200e40df855b04ed) (ReplayFast.packedGroup 6 0x210c3db472790861c9a37ec8410df91ece42087f28edf1ecc3b7471f907e1c7a012c83f00491e7e41f87c48e432124390471b90921c6a3c0c8490f3d1c4e40587128eb7202c3e442ab90620aaa38bc8310e2d1d66418882e8eaf20c440a472390621f1a2ecc8550bb1138e42a84e28cb720ec32d47219072196a2ecc8190bb1138e3f684e288fb1f8423e443f8fb210fa20fc7d5083d0aae3c082aa83a31d6c0e8471f8eb2074238dc75703a1029638f80a48e2f1c8405247138e460292041c71b01051bf638980828de71c5c04140258dfa0092005c6f300151bbe377800a94cb1acc5324bd380562f4a3e7c4570f9d1c26014870894a3199c528462d89722f52009c30900250876016821c843700b410d447d879a11f2311c4570c4511c6228847087af0f241eb462188ae18822a0c4550a8114fe22a853e87b30f241ec404f8052013a026c02900990fae01783ea87d300bc1f440f7805603da07ac02b01e915361cf86b088ef00c45fd405d8062017202cc03100b1016e018805a88b3116423b41038066040a082c033020904060198100845b0acc116422b806a08aa22fc45f0c59117622e854c8c57117c315462f88be18ba2a5c45d0a9509ee15b827a82ff11740bf4ad180662b42671cbdf0d25338639787198e32020a239c00b08e61caa658c5091961337e27d869299bb0c1c18281eb14dd336e0668a9c99b304b40b14b05883e2c143fa46e78dce002a5d9c0cd1765335e3cf884910ad335605d816099a716ac5144cd18c7a191430882d9160d333e13a8294999b183415f4ccb883a25ba3d1c7b30f451e7642a879c976713ec62440af815e2eca3aec65f18e91b8e00581ef0dc621043ae4cc9896e2e0a2cbc59706950b8e17882e3012920de09b8356903f215441b46eb8c0e17dc21643ab826e002c375874287530eac04783a88f9f107c31087cf1086207a3bcc6a50c2a31d21dfc26b083e0efc3bc47718a72127a3a0c8430e821dc4663c137001209aa662c0ff06892ef65de831a889b112c226829899872a841904cc18a8a1ac25dbcbb70d2532fe43e8c7a997b03f42504341806600d41a047898cba318a1b6c36d0f1132ee12d81df05292cfe32f8b3e85cb0dd41724cb98bfa15f21c9c39306bd32de1f384a48ea7020c38988410ea532d64d387e7189532ce0ff857c9963034c62a4caf81f6151c2504cad81a62a72655c2110c2a162a654c66d18c62fda653c6790d25129e1f684a6994332844c74ca58ace24d238cc8230e31328e2d586729943159c4c64c9f86021f9a1b6c36d17ad203e42a880e993b00e40934c9b879e15f264cc5671225325e4b88c958ace25ca649c89b001d324607e8124988f19e46234c8f946232362b38a28991716742d489d09913159c5174c8789ca127a642c56711912ace32e8ab2872f159c4d3427984f20d921cac397072a0252641c1e71225320601a80370b3131fe1808aaa98fb151424f4b97972e16bc2d18914972f241c2d289d085e70bcc5cb464b896e192a63dcbc9068531e61d283a70129192e2a2864a98ef03f40944c759896269a639c69318e319542414c6f883a25c2636c5eb145131ae019800e98d3159c4b84c6788d21912632c38f15561e2441f884b0cde193c3494c638b5619b229bc567143914ce29b84230a6531861a18223012a317e07c834498bb287462dc56714353166112834698af194c3288c3498ab311c18d4c5381d6128a628c5671461313e2b38a10989b0e3c18d4c4b8ace26a2624c38f0cde0c6c3278c478f120db43494c4581d6177629c84a284f7177413d4c4383e209cc1494c418cf21a9a61fc071035e059261ec8410dc6002a3dcc83d0f7130ee112805704ad30e60778114986f13442e5805708312e5651b866712f5211e5ca8846986b0c6c560cac1090930ce3d883b6986319fc617c5030d251f5e3eb841e985b2a141db4c2b819a1cf2614c36f0655309e33b8c258b8e1b7a611c8e7022d1cf639e811898430c0419c4c1f945e306e2b38a36980b3014062873d8e7a202c60ac78d0635304e4558a7f145d30462568496981b11ac2004bb1868e0d1415c8bb0807b2f8401e8692980b031408c4c01900a157a5fdc40d00b52f8e26885cb00ae10525f0c4fb09092f7e32a848497a703c40778a72978f0e0c1924bc1863a2ef632c8484977714e42544ba58e961db65d2876c976f00f42424bb58b8628ba5d6c69117572bb43224ba984422c021aec13b06b92e8617782e101291ce639c883f100a2cb239fc83f0e711c16382873e8e2b1c540414b9f94b61f0a5cdc0e1064d2e463d587950fcd2dfe03a829a96eb170451747018e021db25b9c0830fb621043894a658d8e1b2451e8a2505ae13f453283bc96d708941a14b5f817612123b5c83f0ed52d76101832a969b031c5774b4b95ee157a5a2c6c914492d0e1258b33877629e653c876a966311a40ce840307762cbe53c87c4965b11a42af47d18fa2107a561c191076d1f9656187e496570e1c47c4b2981fa1292593c20704892c960ce8112963b12f433b4b1b85ae0ef258cc0fd06892bbe0c98ab8957b0f3c2454ab980960462559c65f146d2a96096818702c52a0606684868ce3197c2d1867094ef08841a147d38fe21bc620f86f10fa5294e0758bd4853b01d414e49e582f605024f0c80b0e79271e1a380eb130b))) (q (q (ReplayFast.packedGroup 6 0x1cdc39d8a830f3a0ab4380814d03c2018c62f43f7832613f4063887b133226744cd804b15de1cd439b873b0e7e2a0c3ce82ad14c61c04402814d0916157c03183f703c2317e6728a748e370b3438d89c113e6264c47a80c7032233e41da87a70f521eac50a8a630e7e12cc08c81131442341427e870e8e3733a426584b911d60b340638191077a1e9c3d487ab0f5e1e74531873f101204640898041008a262450683090e36317a674c2cd19f2237443288e511c2238c02583b50f4e1eac3d78a830f3a2b6439f876b1012339447584b511da06746798117017e032c0788769168333a40788bd314de11ac3fb855f0aba13bc2a047698612199434281b906a61a9c12f874989ba0eaa270cbfb09c21da467d8b410e9225dc4bc8d0f8d962582683c6cb0d92269267dc939127633b636589248ed3234445c86cb119d1d266768cfb135a270451f88a113e6264c47a80c70d721b443678a41144228e433284fd03260b3c6858113023203ac6828d07142a1d243b488011052166c0a685590a7212841f68a330422185412282850c7d342e18487350e6e2a0c3ce82ad066a33940a6820900c629d267dccfd1a1623dc4e189f7135e031c35f86d70daa290c5118a3b09fa064c1678cfb1a0e34362e08a2c99f7046439d870119f619da685c6cb0d921acc4cc899d11be26c44d280c709fa064c6808d071a1317044d34d019a02268a683c665007210645418d05002510663f188010916157c1e7846108313416022804106122a0c3ce833519ca340e1048bd29a030c2467f811901d61cd454187e70c5a26a267dc59b049208444114ced99f626b44ea8a3f11ea031c36886cf144233b451c4cff822a2c2c0094cfb99f6237c36588f699fb25f4365899499f7031c67889d7135e1b5c36a8a2319da28ea678c0c70d961b24363899b134a26ac676c4fd03261ce45774c018e7e3002229c76b10590b0e02587690f82078420084030796114c1e98bd3041a0b0c1244c5f818e13f424583c90abe1144015834e83c308240f0824694cb114c55783ea89c32fec270892112ee25e447f88b511b60b340c883bd0f5e20243d5873f018e044c075896d0d9225bc27e85dd0ab1260e29c8545148225fe33286850d4d208e2db85c1144d1386270882311ae237447a88d511ee0b3418483b50f4e2a0c3f388eb11e21acc67688f890470fd441188fb120224244348905115e246c48c83091586031c0c887a70f521eac541879d055a298c39f8113023203c44c1897f069e1c2412f821318bd25fe033897e9307018c4bfc14d09fa1b244884823904622c446888b71176218445f88cf059a0c24445c3b50f4e1ebc541879d15b2202467286c90d8e231c46686b309fa065c28088d30abe15643328685037214f429d86a508de175c5834823818e0644411892306122b0c3d387ab15061cfc3f38113125e294c49a48238322031c16683bd0f561cfc08980eb0e3e264c50a882317aa28ca38fc191018e0b341de87ab0e7e046402280410052044c3d48a630f4e1e7438f89c313ee26541a783090e351c7e0638191059a0ef43d5873f02260464022804100521ea453187a715061c7c4bf830b0412222a4bfc98312fe03bc06383f517a630f410687b51116196424284870a0e0f5a445c191018e0cd4328866514c91c7e0c880c7059a0ef43d5873f0232011402081130f5e20243d48a630f4e1e74541830919ca222c10481e104be1c7a445c0f101de33c4364888a99e3031c27e855f091611441e48bd289c3138446b88dd11aa0b3418483b50f4e2a0c3f386e489c333c447d8901121221a44828907115e2b0c06381910f4e1ea43d5879d14c61cfc08981190086011c1a781c90fb10d3e07780c706121bdc5e9825d069e0d4427086550d0e121428387d699e333e44688cf1119d33e6063819119e533de02583bd19eb230408c4cf3876e1e9c3d487ab15061e7439f811302320104025804513662714493898119ca0c245e9871b8412078412f871a99e322c445e82cd076a1ebc40486c9118e13f4363819719df157c23488cc97f7261c4a68a0917f625aa676c01319d703ac3164bfb925a2fec4864ce9841207841214bfb91d2230c18480e50ffa2fec4d08191151215bc5014ce78cca0cd2672c309041a097462fc3350c9e0d425fdc37f064d2ac60bd8104911726e44f1889114e5220e16585e3160d219e1ba8ab090ab1c743ff484983e208841a3834301f20e6c04a805105d6093a421c38d06d60f1c62f8ba090830ba41e3483f860220e418d8a5b0f2520f6182830714dd0d7609d839d06c50bbe1cf835e85c30dac17082ef02ea0d7404a483b89ce0d9241cc301066d20c61808334905f0a642f9842c90470c2454448219126003a40cc8a7001d2056431800e901721dc00747fd9116003a3fdc88f001d1fce433800e8fdb225c00747e19156003a3ecc86b001d1f56441800e8f93221400747a5806e003a22dc87f001d08b601a822c87e7116c1f943ef88b60fba1f8c45b07e10fae22983ea87d3114c1f443eb87960faa1f4c3cb07d11d1e3d287468e671e9439947118f4a1c42386c7a50e19107e3fe841e81071ff4041400b8ffa002a3e3c7fd0ff51bbe41186ee8f8b208c4104763907a1d8a3afc83d0ebd1cb641e872c8e5320f439447bd907a1ef20a9c84302a51b9e42186e68f6f) (ReplayFast.packedGroup 6 0x1b1c35986c9071209fc11a87930f2e1e6454187950f02298c38089e10f4e216468c8005144a2c6c51e40058612050c33286850d4a1a9c22b8005033a14f429d83bb05aa0b1c16b889d01061c643bb8745021e0d642eb826b03922de2087c137016a03bc089400588ae1a144488a1f05ae186430883bb0316066437e80830e321ed43bb87f90a7e0c2420d84d909ba0d64135800504120734121804b021e0f5c2454d1993fe2c6c50242358d6608d4689c69b0c0a28ba11ac3090fce1b1c36486650d0a004c19a877f01d603c41068d131a3234740ce83bb05aa0b5c11b823514ca27bc4df8a1314620fdc31680cb13a6347e08c83d30e761c8c1ff4d1d8612199419a820d002603c4075877f0d0a1f9c4dc89e3141a287450f862d05ae27341dd804b0b5a066408484110e3229941e987f907fe1f043e18ad914c61a9c24584d90a7d34663d38ad90d4e14e468c869a9a3716dc4e54d198c0a128c5074d1588ca2c1a689c9ff140a27f4501819d05ae18b41dd89c90f4e1eac0258ad90f3e1a9c429853907ce12825bdc5d70017002c3bb826a877f0efc0314a898f3e2024240471f8e3e33ca031ca8900c505060a0816295132a245bd8923130e22dc16686c90d8e262c4c8819d07761eac3d7873f0f3e20242408981097226225bdc14306122dec4588d1319d92dee5448b7b070e247c4a68ced0f561ebc39f879f1012253c25c84b5128e25440ce848119f31b1c4ab4b7b8d921acc3638d0f0f4e1eac3d687af15061e7456c873f0f3e202468a8b7b0f8a249c67c8931126e345e0ce84809a2b282c50c8a25147a12e40ce848113b11f1667283090fce199434280130efe1a9435380ef01e21f12544cd15151200cc01b83909a2b050c45888b7059a0c241da8d138f4e2a0c56c86c9118e1acc46986650d0a004c3538d0302e614ec05c8d0b826e2df407a4a898d921acc3638d130612342c687891f129a25444ae89570f4e1eac3d7819d15061cfc3cf88091512004c240894f12aa03ac31689469a27248c4c3898b132e2644166819d0cca0eec3d387ab0f5e2a0c5458ad90e7e1e7c40481c7131e12044c08d11026a14e42e689889a230cdc67589888903012c2d684691572100c240855e9a170e1c19683091a1e1e9c3d587ad15061e7456c873f0fce342c5bd8a19144a28dc0ce83ed14a602ec0b08ad102fe12825bdc3090fce199434280130efe0cd435286a701d603bc078820d0f8a24bc31689348f8b115c3428143059a340c0dc812d09ba098c0b1813700be1d145bd87c50e321fd4310804503321c5c237853e9a17343c3d687590f4e2a0c1c38d0b127a28944ec8a3d0d360b3423485ad0bc21912687cced126224dc58dc19d1635342e3428309070e004c0758d0b125e2834681819d025a33546794d0b894a0fc42b787a49a070b341da835319f71e043d44cf9861224b44ff8a0b059a067434283b519e61e9c05d879d15bb2b740b04ced859a0ed2031c32d00c5078636581e119e11ce60c984fd0e722d32208c6650612004c1fb8334877f10445ad83bf11a225064598bd110290efe1df894111ee031c0c883b70f561cfc55c8a1717f712e44eb494197f625045e88b3697f71b243598bfb11b22f443f94bfb8612064456187a70f521eac3d78a8314c61cfc4048ce8877f09fc4c389b513b62824474830903222b0c3d387af0d921acc3638a830f3a2b6440489ff1416281428086650d0a06e419a83530d4a0a9c2eb820902660efa208cbfb08222d6e51f895909c32f445bb441184fe104446888b7115a0c2435986c711a62334332868505ae0ed43d38a830f3a2b64009833506a60d44352820d041204c409785d704d62d6c07a441189c223744ca80c703221b2435986c71316265c4c884fd05ae0eec3d387a90f561ebc5458a630e7e20240e3848b15de04642af898f079e260401c846113120fb420844e1861233b447b86c90d661b1c47688f911e60674332868505ae0eec3d387ab15062b643cf87e700261a9c47588f101d614e431684a109c2238a676c309018e064456187a70f562a0c39f87e7157233b450b8a3513ae294e529811299db064456187ab0e7e0c243d38a830f5e20243d48a630d921acc674c0c70232044c020804519d213f42af848b08a20f241fb870f066933a64dc89e3144a0fdc6734c5f988a15625fdc9871186282450388e906122b0c3d387ab15062b643cf87e713fa280c3638a050d921acc4ff8a0b0cca1a1400986a701d614e431684a1139213861f3834f8096214a031cbfb09c2018c46a891b12320d3c445c6cb12050d3e45780c703222b0c3d487ab0f5e298c39f88090232243c25c84b5120e244427e855f07f2122a031c4e117f6018c49c893b1162248467688d719f212e4497406389c22fec031897712f222d446d8d0f018e0b340c883bd0f561cfc08c804b12ca12e44b6406389c22fec03188d1116e22b4467834f0da31b2c45c434f861222fc43088bb059a222a031cbfb0e36018c4d689c1147e22844f9899311ea0c2406386b90da22904510866509fa064c6858119022601040228d050fc60fdc19a87930f0206e412f834e87ef0834681406399fa018c3658d0711be0fdc0f0c4b91345018e67e88f700c612e450b406399e2275c45289c313ee26bc36b86d5144628ec2d6804b018e13f40c98aef0e6a)) (q (ReplayFast.packedGroup 6 0xb0a1eac2cf13ee270c45287970f321e543ac89e110b201a435386a50c22285c0f485ed08ca19142cd85ad17f619da142c9af0dae288c35f8a430daa28ec18489f71386229469283090d0a1104332879915061e544f081e110b201a4353853d0509029600280a519fa264a052c005014a0f5238dca330903159c515443f81061c643bb874504d620da208cb4914550f564d686b914821b3c2408a3883d314ec29e8b0680d301140cd8118804b004c0778061082207a40124061859e01140cd846f02321cec38b806500c22982012c01301e2104438e80410fae119427c806907aa009421f448186121a14515848110be1e6c3f384188da3012c2d6824a8903199435286150833159c51941e189fa064c22086650e6a1f8c40081e10a0215642af87950a76216435286110a7a11bc583428581061c643bb87450831043e08c8113008a2f4a052c0050da2043c05241e18a9e064c674410f86121b2c68386c7021a26844d586650d0a11040f0899b021e1f9c00989a319d626a2087c0cd133a266443d87930f2a043c52d8a6310b206340cd831d0d4e1c540f181eb0aa61b9c11ac47b09090786184868508820334332804b19fe03c465a804b10f61e5c3ca810f0e4621640cd88530d4a1854532410d8d961acc4d840a5814a0c243658d070d661b1c4d0887b1332267449289ab13620b3c33286850882043408787e700260cd44d189a901d603bc104862d1336012c2d684690e36078438087590e2e092c142864483c311a4403873b10b6157c55c86a509de13e4065861114c1043e3cb87990f2a1c8c4f0880910b2120435386a5133614e430a89a3046a26a2086c3090d0a110433282cf133a266443d818d0336043c3f380130822268c53289a901d604340f4862d133616b4429824b0ede1f2a087c79510b21de2052cb2304fe0e1436589a10d96341c35986c7133226744d889ab0cca1a143e081e106121a14220899d133221ec46f810f0fce004c4d189a901d618b44cd804b08d21c6c16c87c5157202ec0b08165025a017c1a9878101491f1639a873b0f3a1c5c1a9805f19b11c6e025801301e2104453280cb0f89043e342866506121e4c3cc87950e361e044f088590e8a0d4c353817109ba043a3e0c3090d0a1104332899d10f6064c0c6819b0e32020c38e87450eee1efc20c87e70026268c1f589a901d603bc086862d1336214c3e0879d15b20d4c35384dd026d106634287930f2a1e0442c835303721a9c35284dd0bae331a0f0ccf1018e078427e8d0100720104022841115061e5420c88590b6e1a9430a89a88f8b0464031c06310a51c6e3cc87951012216435386a50a7a14ec30887190de211bc27c855e888319941068619066a2b2c3524005800a28fc50388cf132611040668a9d14b61ea41da83b705ae067451c86cd144111060028993061227cc4678a07147e27044ac8441127233b43d387ab15062b6439f87e7142a28cc3e2871b11ea06440638cf3022625041f680eb1442260c25047c599da1eac39f87a715b21e7454187ad13e627041c387c514821adc5108aa7128306743ce8a8319ca0c245928119008201146828bd30c9e097c1a8444196b600160028441141223444ca80cd153a296c3d483b5076e0b5c0ce8a3b0da6288a220c4411281340e1668cd594b61ea41da4b478f520eda220c30108822d1c66a8b41155624b266aca5b0f5233b41da82d70d8e24da5a3c8b114a733b438fc7a914b62aaa220c30108821c7c5298b4111d2031418d4b41819a0c6a529ca5b0f522b0c1da82d70eeb1b1c479471f888209fc18081430d921acc363871f1416346433286850f4e2a0c3ce8ad9002620c40dc83530d4e1a9407780f1041a08242eb84dd0ed304dc3ba826a8e3f0c04066831b0f0a296c54187a9076e067468e8a2488830c044618441115a034c18d8a5b0f520edc0cb8b4688830c041c486b30d8e234c466868505ae0ed43d387a90f3a296c11bc353063604b466a4005800a2824468899512b6294c49d823711ee0644063871e846f234467687a71506285c3ce8ce50f5e20243d5876b0e7e2b6416689f7138622945048143046e12e425a89d71446012c0ce8117023203bc0658769168108de0a188d1061233b43d38a8315b208dc51186bd1486199434280131a061a9c07780f109ba04dc29f87470ffd08de67687a71506285c3d788090f561e7c39f89f713862294504819d0882275c11b848114861aec51d444186121f9c51a8a170b6e0fb425280eb022e00e42b384408ed31da403c841094a7294c5044d258fce348e68f8a349663012c16b85ad1661347e2b38a2c9a2316f45164a53861223442ee88f70322031c56187a70f562a0c39f87e71572285c51a89d70972294a2eec38310320efe0fb8324846f199400980eb0d0a067411b83bb0f4e2b642ee86a6846f012c1848665066a083400980f10fce0b5411b841114ca032c68f40638e461cea002c063077e00144a0c987116e1b2435986c71316265c4c8819d0cca0b5c1dd87a70f561ebc5418a8b15b21cfc3cf8809038e12044c789811a2204d429c8989046b12e42e6400592821b1c364800506b2067458d82d7077608d43d587af0e7e1e7c4048b1b0902348c25c894f17a21fea691c9471a432f443ea4b1b92ae106e5e88b7886b325445e88820846b25345e887fc800b) (q (ReplayFast.packedGroup 6 0x355e33985ab0d9f1b3c4d886b513551b3e35c86cf1479344e689893c9aab1c1c0024d5385aa35460cc83ba9a9f062c0b981129a9b11e426c84849a83066c6a044e388f213bc29d84e288e711cc07b4d4b8d0a05cc3534d498dfa1c543da86e708f61214243843707ad351e0b686a69a8b115c22a86a29a870f3440f4d41808a0b6423787129a7f1a1469ec53d0d4d34e634280618c321a92002c0051236018448c490b921610b2056c415081e02b402c47658d0a199418483b70f4e2a0c3ce8ad900260cd40dc835317f61a9c35280ef01e20aa40e784dd026e086c3b2874499d3033467f406180c2201e363891680c3240467488fd121a22bc4808d39120e1b2c48186c912221acc48e819d1a7a018433b89130b6224545fd885f0f620ee4169880711f534f605d80c7064e0e1c46a40618d96240c364891108d21acc48e819d120a21a44848d3d0cb2244c2b389150b3e2fec30a885f10ba216c3d887a310121d641dc81b90aba157c31e82db059617540304d3d8cea1b2448884690d96240c359891d1226159c48a859f17f6185442f885710b61ec453187590772121c31e82d3079e178447d82030af934ee29e8a649a73243c69bcb5b122533a63658ce9120534d62de891299d3243445780cd19d134ce3d48aa299d31b246748910800b00146964d31958a0eda697c04b165534b6516856b103134ae26580a49a5307ec40c4cd985ae3362633c5ad18cd00160028d069a4f14e4692c6150cc61a8a690c55d0c7209da68ec47909de12122aac6430aaa09da575c5a10c2a2baa68cc1d716ed341e4c38a2a95d32ba431f45f58bea1a6a4c3c56b16ed00160028d07130d345e5b183189a1f03140c88cf09a0f1b2c35986c71342282c5028d0585ae1f043bcca030e9f159c50040058ef21d3c0024d01893a0d1a67fc879153933f60f3893299e700ac014811499e316ec54e474f819a1b2c36486c70e9e26444d58a1f19d32a7462fc19d10f32d8c1db474f8d961d3c43c897c957b0e2434d49839306129243cc6cb10f20b3c4928303134e341c365898111be064c55e89a290f31b2c4d386cb10f2268a4c0c389169121e6181810d0d0a1b2c0668981157a249443c878515b2159c01289a8957b341c36580cd16920e245a088df0f1a33c427e89e1101212e44c7cc5f02252606181810d0d0a341c365831b18961e2c3ac878515b2168430a86630c861554351474f8d661b2406682d719b2262c3a7899691bb1e9c56c82768e9f067416b88dd131a166c2e085b11302263c30a874e91bb033416b819d19d226345a48605071229c41de88dd03be1ea427e857d14c62af2674c92319cb079c5384cd999aa2a72663c5bd134d32d616b83b4969b252c2164b2b849609240ef820706520d1c05d80eb02292c6e1a183470302040a4c4cd21124d25a60ce819111d91cee4b4842c86b30b5c0ce8358800b1de436586c90d8e001450989ab0e76274c5ad8a288e77287c0ce89570e760e1c1db88f30f561cfc5a6473b943e06744ab832701762ae44f087af1636343a002c779000a1cec4c44b2394c61f8a39dc6cb12fa1b244c5819d05ae1acc4cb873b131e168430a874f13022d6c4c64a89868a0d1c15c894183a608aa3a7c4690c8620d441688330e0a2a2239dc97d1316067416b820d13020d664a083ba800b1b2c002877906b22c8c39d89a30d961d3c4d3498381fe117424f474f821a1b2c4d486150b42341c5ad899b08d2260c1928b4f070e249446f82cf032613f43a78642930707ec59c47e3818e13f4242473b8d960e5a1acc7790fc6260c4a78b2b0e760d625a5c2b904550d661ac85a114212cae4c189938ace283a4c1c983132632d45a584b90cee2cac39dc1df0e760c92595c59b06b3264c16b86b30d920d643d387ab15b21cfc3b58245040e0d1c0758cc717f6289459280bb018e2cac1934cc7943a2c9405d80c7064e0e1c4784cb585ae1acc36483590f4e250456c8a25143a2fee342802496b7170425c867693270b5c359895d132625525a5c2d70d6627444ec89938cc6185434286a5158a0d624c1c2d70d92159c50d819d077a20dc4a0c7af10121eac3cf873f1a2d20de10689ce86b31b1c3648d0f077606741ac480784062d3a3f1c2d70d661b244b7897b033a1a141dd87a715b2009464b47798ef222da3e2c4ef09f21f5a3e0c6850f330ed456280248ef31b2c35986c71172234c466868505ae0ed43d38ad9004a2faa3bbc46b08c607a23a7c8331012157a39dc329087f0e1c07243d58c321bca161cb4b07710a161e783e707f9083625c80a58b6e19da012c6630c2a1a92002c005014a28244688025132907862b38a34821f033418e878b0e02012c3a780cd063a1e343c589e10eb61c04034804b0b5a2ae41238853031a0834532406189f207a2012ca3f135e1afc36b86d5144628ec0878b2300c20df401280c711ed043e52189f7138622940f08793021e296c43c41e186123492087c0cd06121a1422086650f261e64541879514b61e0453189e103c2216418e80690d4e1a940f181eb0a7a14ec308810f087e154c11a4061947e2c8c5538025935e0c2435f8a430daa28ec34284410dae288c33289f71386229414283d50fce004c19a8a17146a03ac07782090c5a275c2d6846905862b6435386a50a76184401280610bda07a2161c73500d2) (ReplayFast.packedGroup 6 0x37a60ed867704a2095426280ab00b512462be84910ced379e3f38a850775379656580248da30b5c3684b139626125a6f1c42307c5131e26384989bc3063c1db4ddf8252049c0d780e89bbb061c0954c2b833a30aa6edc3b91bb319146ebc7590f5935ee5488690924b35ec4924cf5895e127a00ac0c914e20ef400a8cf485ef032417b81190e6e296c531831d155f008c54042f7802a005c55742e785ee0b9a39cc7391236170c5164d1183fa0dbc1924d0d958a2fea158ca5b14c60ac239ccd1114761ce436b89af1b1e34344eb4d8f9b521cfc3d58acc981f07ac6c74aaf981e0c72107c5890b0e083c55747398e7228b26eac78d131f2784404898e8e73288c2de85c10b8628ec4eb873912352abe55783e89ba7037424b4dd18b161d5c3cb4dcf87c6124a6e6c30b061a1b9a6e5c3df0931372657d86969b8f1fac3c78b409b8b0e846e1caed0c7d370639f88049b7f0e0c19281f70ff936f63488dbb95da18f26dcc69115420c626dbc117023203ac05d83470652081c0ef82429b6b080c5e34d1d891634741e88b069b670db466d47e58fca04526d8cd851262358e6b183249b5f0d4c05c8dad86a20d4c2ea81371b571d1c3eb4da9818e064455c4b938b822e4a58bcb170aad368e36b8a1c9af70e0c6bd4acd85ae2b326c4c46f03363062584c6450c7e11bc2328b089a7713ec56e485388d216b4347884b109a213c3cf87591012214c322863d0aae0b2416c86151a7535ee19281f7167135ce1928bb383ee2de254bc4fb152d2dce18487e715962fea56ec67f033a0b5c57d8692871f19cc2d28ca10ce61694002838f0ef216945f585a50b56323c56e8bb313e12b7656e866f1b5235ea1c7c6730b4a1de433985a5071e2faa271c13309c50e3e0028673071e2dcc2d28da696e716bc2d285ab15ba19fc27d866f0d261944425803b0fc61aa41be8c7509f619fc349884f101235cc425803b10a21c143d88d5916e50e3e33985a50ef219cc2d2838f17d5306e4f18d88871f001433985a50b560e3c6d18add0e0e306a56ec7071af90e3e33f84fb0d260e3c422884b0f3a00ec33786510fc62f8435480bb15b9368e647869d1b5235f25b9cd531abe06746d1837f16e536a636085369b4f159c6d2c56b1925368e0ce84fb0abe120c21884709b2b354c6ca4da182d605cc2ac416982d20eda6cfc4d9188136764b8856b10151f263e489e682d305a41a94d9b82d604526ccc30901e20cda6cbc7b119d91f262b587c880c301845834d959ab2357c5834b37931a15ac59b4d9384062d4a6c8c8b1077e20526c7c7151b1b078c3734d8b8ba61a9240ec3090fcd107e2f8841f103935fe6bf8a1a8c3b18743524d89912226e45834d8791e60e0c49b4d8591da0e0c4984d838ad61f826c0c56b16f135fe2b588209afb28a450d86c1145d1f4e1e38cc5174114363e9850c9af7159c5594d7982de0d4a6bbc5050bd21a3a6bac20303f62d826b9c45108aa155a6b8c3cd0792120a3bfc77f10e935be22884570c7933ce6798cf1160d35b64f389bb112a2c1a002c00500fe19cc48d8d6d0d6a1c1c48e4d6d97ee245a6b5c2d311f535a619a83f7066d359e0cc86f29a5334a41924d65833a0eea03fc07f1a5927e64fc842c80ff001403f86730b4a1de26a6c567140527764ee842c93e32e044a945ff93e210b20e8c5ff03a12c8e49b85fb126525763d48651164501fe002807f12b9348641e87d0932f0634690495d8e0e265c35a8ca3132101fe002807f0e0e257261ec197076d143e6a68485086e143a4aec8d30d6a328c466428f848a0054124407f800a257403f828f0e0e30f26b1c20314350a3e383828e9aaf13bc2ac46cf8f622a8a1bfc02b0052045a147c28f1aad0a461bf838711bd0a3e06380bb033a328c14782cd04821b3a147c3bd0f521dec354838702ca1a6c195805f0bc2077c14782908d9f0cac148c2410d360a4468986b5126d0a46101829102ca23ba03fc0050e0e01fc61e819b00d227843d786730b561b3c16a83bc80ff01fc61ecca3115228f43668a2491531adc35a8a1e8f67114422b864284cf10cc218848a84830e141c388d6847f1ec465a407f80fe1fac3d887050ce616ac367819d023208e612083bc80ff22a46788d1d0cde194c3288487086e1ecc6ab818d115201fc02080ed023107463028a2880ff0634651867300fa0f5c3da87b709d21f74238807f01db27843d783b680ff063403f8b250232353c076823f0472157461e880904ce07424fdc7b907ad22a64fd86b5194627ba3d9c66f0ca210dc2438d1d1aae067465188a90f6601041e9811913c21cfc3d788051ac522a645486b511391ece0ce87b313c21cfc3d7880500fa358a3d9c19d15720464339824107ae1ed43db83bb0f661f743d7854108e220242ae4d639ac61bf438c87db0ff211c42a0855c9ac70b1c1dd4d6188a211542ae4d5d88d20f5a6adc46509f2155a21bc485086e121a287c6f10fe2143a6aacd4d0a7d33c61e683c9090d25760028d5519e203344ae4cf19aae257454e8cf10f1a01140cc89e1023125764ae86b51946255a678ca9d0ce619bc62b878d14b616bc2d586510cc2278454f87a9090e10dc6788d591aba356c6afc18b076d35764f186cd13dd356e67986fd0e321ed439783d70006010407b81149ab30b1c1da4cf186060674615824119e1))))) (q (q (q (ReplayFast.packedGroup 6 0x2052591c1d1164527d64fa842c990300d464043f3806e0fca1f8c03707e1333e0fc8cce9e6b067c3794f3383b208aa798c5a105ae09123b6c76d0631377601c8ddc95ff02ec57f4f2f88d2167c1fe4f2d8b7a28ba795cc2d10613a7633f8e9c9e5307dc3f04f27810e014408281289e4b049424c812701520f7c02e4f2394ee2dda790c22116ed378e2ba8492850b0fd42578de3050a124a6f1c4af1306378c2494f1f806600dc2524f1d911e2ea43fd427d84fa0a5a78dc22516350fbe01b83ee9e33226c5d48c92974f022402d8ba69e2f07d46494f15871a0d0a111c22307360d0a789ce7d095e170c2dc83f11c3333d470c89829e2330745fd4f0f884a0f8a786cefd001d3c260558f089d2b3a5433b446b88d6067c2af4f0b87062e6a784c05b04a93c1e1a3818106853ba61b88ee89e0b2f241a34ddb833a11a46ed4f0397322062423c469108d3c064758381125d3bfe28b84ea98e7298c5478c729dd33ba43484b139626126277ec033006a0d1a423c1930a06211a77dc25101560bea77cc223074a0d0a77bc2250b3218a4323417b82f60d1277ac2eb10cd2f2601a8bc89de717ac1d04ef1879e118401c84129c4f06047134eef8cc6187c3524eed88861162775c5e10bd622c465988c89be3065c27e8df09dd319fc59b4ee781760ca2772cb9910413b8e6df892c9d5b3ab41a14ed99c4a3b62770c1f316c13b7e1b883269dbb0dcc1b04edb91b60e1c19281f310153b664538ba910313b5e75383429dab1b1c50f4ed380720962768ce2512d93b3e51d86b314793b363638b789d972824764c6c714093b1e4d182d3125d3b1649d86b312793b0e4d082d312593b064d482d312693afe4d382d312653af61128c929d773aec36a86cb14753aee4d586c7135d3ace75989b10d7626aa75cc6d30dae26aa75bc9a70daa28a2744c9a30daa284a15fc3c7057e3a2275acb390daa2de269ec6651a7a1c526f8cdf10ab13ace35f86d514793ac64d286d5143d3abe4d086d514093ab611087fa9d570c94194837101c93a9675286769d5317ac4904ea784422062752c4cb0dbd220e1c18322867b0c2419e469585b6052c34a813311053a8e2e5805704b13a861e683c909110a7e0cf8351039a0a7c53946878e321d1458381370d0e0d4a74fc19d157105ee0bd810284cb1f4413286f29d3b0c243f386fb8df61a4a74dc229068d38a602e8128990316441f84ac78f1a297c54f884b19c502ae12880ab04a900fe112803f158e0d0a580c0d3018a230a563c5b90cee2c0415ec2bd0c8f08942dc862f158e191c12b4b01844a16e47148c8107de13445804e998a062bca74bc679185d00fe2dc86771d2a08945638257007e191c356c2250c5f15b41a186ad0c5d3a561128d011c512b1e01886f8903f27d4563447d8fa211f4340881e9d2711a42ab434981f20d22748c0fd09621292729c503018a312227bc4f71ca53a3e1f684bb165131363d48a5b18993a361f68c7c9d17030418d4e89836a069c04a4e8789662f52742c65f1d0716943364847908e1a5a740c4690e1139fe60e86a490f321e418d4e7d895e19da73dc7a7076d39e625784969cef19ec2f3869097b32a3c53184fb17b22f8273ac0c9017a1b9a739cc41158a2a8a738c2db110717a44414e438636390c3494e6f8a42293256ac0250c9b2b540e34405880a1932736c19d09f6156258ac6a7162a1562735c4af1c1939a605f80cb0dcd399e27a8b069ccb038457e4e638f560ed2730c0bb02212ba6012861515d1397e72588510d252e4610886650cf20c044188b911c961e4c428885f14b61a4434986a518822aac21e861b09b2107a725c3010f621e3c3cd8e4b0769397660e8024978f07f45e34e5b8b8619da72cc5b90ced395e0d880dd024939563d48a8f19bd394e33e86929ca313fc727c5e90d2d39363498691087a13c43e84e4b866a08c418c4e498cca19e41808e4b066a08c418c878514be2b644258e489c9719e43c98795151e2164724c6930aa63102576c6790d1e2bb410f4e478b6219da701c2d51c0539165c8861505ae1df2721c0bb16e139061908319019220f271fc7150de61b9c41e80bd06353006600811897572eac34b4e3d8bd61a5a71dc4fb15830334560885110961e3c01d8bbc9583033417a8693168219545604e398b42185c3214e378b962f3a719c5e31c6538d61658883160e38ce33d86909c6318643088b0699bb0c8466e831a807b13ec01e4af395e61a4a717c3b71182045a716caf10d2538ae234859f043d38a62dc85989c4f1ab415e83ac9be337c44014e2589720cc2711c3d107f936561d086931aee178c27a8d94974b2e943684e218d1e2bc42ab4e1f8b6619da70ec0df04060ca270dc4a30d5e0d1270cc42309ca373a70bca9b0741385606f83289c2718546e24e1188d21572706c4a51c1a127a707cdf3154538360c181009c172bdc2ae4e0985b60ef2703c3bb1bae19026ffc6811bfd381616583ba9c07067c1de4e018c2a009413b868103d137fe3418b069bfb146424b458787ce161a68ac46f1a2937ee16683b295df03145774df995ee0eea6fbc4690b5a190a6fac19701a60ef46f9cb63063537c653184849bdf2d8c5a04ded879e124a6f5c5f908592e4616b8b91076933de0fd83249553067416b8cf686731684108861515520ce2528ca5117a5) (ReplayFast.packedGroup 6 0x20f4061831a986f379464f4c05833a0b5c6fc8e1098071d4c3e84ab795c62fea2bdc0df15ea15ec1944a8790b21552102c1d7040927b630a85a1059e27a62f58dc4933f11a4161494b859237da495ce4d017a1d4a38fc77d0e3e0ed20bfc5ed02fd221e6eb8642843b1b9c30c821c905f064c60246ed8c36107a300c88714fe27a226fc1e70641113e1b98326889712ac24f444381c22ada214c19f0e39109e1088332884b085437344218612339a1c9c56b0455094e1808ce682ff0b340f38288815f0ed454883a08123112c04880af0d96267a057c6cb06f205fc297869b0c06269a048c44b0ade024426f40938a3a2b3a048c37901221a6c297856b13d205fa048c0af13da198c1bc84251296109c04980910852108434e83b10c62094c39d83af06020c5c495860b05a60e4a129c631084210a404982530c0a27a2129c22103ea182a057c0af02ff15c430040af86761a741bc84250a5e1b2434d85e10c06113c223844303b6075c0ee835f06ca04ec0bf80af092619d42648d14815f0ec405783f11d7e289c50d89cf141e167c6ed849f038b12f446440af801a172c61b80e702ca071405782528c570c04707460186f210b409e81dd06c9137e22586b30ad628ba225c56b145910961b88b98872707d41038a8683eb07d42e18efa86bb132c25a83ee867715bc14d431d922e334c51c42e385c628dc2ad8a3285c73a1430a8a40857f280406688c885370dd400682731eea300c14d835d05c60afa177ca0512ae233471d8a1e85c70b8c3008298857f0dd47ba827305360d7426f82ef180610945e186ed1f1218ac15f8913134e0cec51442e18642035441e42bf871a0afa14dcc03084a2f0c1ba800d0dda09cc7ba8f8905360b841c98c4305320a4c226860103be07dc31582bf02ea06d40b280bb12e2244c4a98a29144e0c0418e8f850f090afe13983751eea0034170829303a60afa14dcc0306ea00341398f751eda3de4057882f03e2137c14d813b089520be1ba8f750dda09cc7c4882f12253e2e5b18a689ef309cc7bc482f9f160dd437682731eea3e244178a289f170dd41df8f8a9f1b1af450d4f8b86ea003437682731eea3e247c68f8b144e254c4b88f8f996a2a1464f4f8d86ea1bb41398f751f12269c4a98971144e0844180876d1e61300e3768c029f170dd40ef829305c2269a7c2cad91506327c7c2897a9f0f036c191433b9f0e289a199c33b0ca60cca572c67915ca32d25e0c0cd09f61a3c428884b0f1e00ec5e04f7f899e1592225c44b02c53dde5418ad91ade3dce62286a69bd735c406186e68aab1eac416855507752f0e0eb83750dda09cc7ba8f89053637ac51641558ade0dd40aa831689bf003462182eb09bd05567b983750dda09cc7ba8f8902aa20bc7b78bc29ee73dd41ba800d18860bac1578f771efd2f0e5158f73178624527b9ce85144d05560aa84c51ee53dee4ab89bf14622e444ba41559ef613040aa4f8983f21bac14d4f87996a1e9c56c8a2f1f0b19e40124f7b9ef613240aa4f8392ae0b5c47e482f84e60dd41af836502fa3dd400686ed05c620ba7bdc3751ef60c5a7bec91105ae287a7bdc3751eea09cc7bd81d705353dee00686ed0dd617847bd8f7f02fa0b8c157809505d609cc17082c11f0a3df405d89a31f06286a7c2c4af1ee53e0e1da87ab0f5a1cfc3ac8f83139e11a47c086449f07245c4668e9f13a53e063188f6b12253dfe139837506c93df60068f7b015e3dd4376837502ca14ac6014f7b9eea09cc1ba8f7983ae0a4a7bac6ed1ee93dde0be80949bd718246f54f7580ea300a417c2990c0220ba7b9c6ed02aa3da46014f7192ae00944aa4f6f9226289c2d08a2882ab15ac139837516263dbc249815506c93dbe139837507c6111c0eb8b7e9edb0dd418b4f6b945216b44e74f6987b614ac2494f67818a06445384f65897a13441f74f6392721af449e4f618c9e1a427afc9b10d7a26927aec97b0d7a25ba7adc8c70d7a234a412ca411442188e3608a388107115c38a80830dce209414782d70c453d665178f418d7628a2606c049181939d67a081151cea1c527abca5b151e0bd418d4b03884a2c0a7aac0cf10791bb61ba813d0dd93d4e2628a4c9ea303342424f4f817e08d2164c2d9059207a27a6c6330c32157c2ab819b03d13d2e341853b0d4618cc2ab421d8ec208726d9c4fb1b653d260f6883c9e8f0c8452f884b07413d161f884a49e8707ec4054f418336011408b4f3f8b7a25c279eca6317813cee295851b0e753b7e09e83609d731c6439780f695a7129467a803302fe2b4c1b34ea19dfa1be274ac0db1dbd38e62e38bce8ea707ac0f18a6e83471d4c0d14b0b96160cda71ac6110a1d38c609a87e69bd3045c585833a96672ccc12442538152094a6b7c6651071131e1ef84c68d2b19fc34a40618cca0182287ccf10a1d2126006884885ff16e474a42f985f2022417f4d4985b638d268eccf11a9101866a2806099a335bc6684b099d4234723d9c7b31611143e22a850e821f0c040874d1583ae37a23bbc4550eed333e22b8e309747114468a4a558cce295219cc66506712bae3318aea83d311540f4428797460a1a03fc22f00fd2ec677e8bb0975300345d44a65859238e2344c3831ae5138e34484e28bef17dc667433d8cca0cf2017c02f14c93ac675c8eb09e7303843fe4f3781b6)) (q (ReplayFast.packedGroup 6 0x16ec1778e3b05ae276c44489b50e9a359468b85e30f52296c547892b063516ee51d8a0905ae16ea6d9cded0805344e19d87d898f3193c329831b0632032405e81e31452279c44a89bb14de31e2579c4ed0a722bca63cc2d70e9a35942f187a9151e3932630c3890a5a1a6c249860907c5307e4bd8667183d2e9e11d8ba7136130be3278c2e8aeb12d429084930aea28ba62fc5211895180611d8c128677180419d429b8c020a6a179c60105e51bae30086ea978718045e141558c020552173c60105cd1f4e30087d2974318045d048498c022122216c6010859210e3008842872b18041ca4c478c0231e210cc601043130563008c60976318045d842e58c020b920bac60102e92b263008ac8812b180404a41a98c0206a25d3cdf314792b1e13f823b0ca61b243638a25147a067416b8df3077a23e43d483891a26296c2968b411415299e11d8c888f7f1efc1f5488b85960ed23e5c60106762062323c9610cce26a2317c0cd164908ee11d8c5e85ef044c6228e10847720dc3e586630476284425784b514062874066862f05ee28d2317c6510c9e00f217bc6010cc608ec3e58a11096a28742578a0313d6194c36589a90d8e06745188ce9132e0bdc59b893509da13f41bb869b11e22d242fc829b0ae508ee3e5823b020e18bc25a8f1b121d18be62380cd182a16e444587cb0d3a041c6d984b905fe191c59b856714ce18bc3188eb11d762a7427d8ac68c5f089436f8ba70c5d36ce06686510c9e283401e8a16988f041c3e58c15044a24043a74c1591161f2c11d86510c9e243c488891b095e24345cfc0cd00792b4e0ce8ce9166d222e08387cb1116089448086cb0e9e159c4d38a67819a194c7078a1a8c8f0bfc1118646920312bc58d488b84762444403823b0f96243c257890d111608ec4848653033a0bdc674899709da13f448088fb122623541bc8b48932f0b4c2ddc5bb16810bde3288f51007620143f587050f62033411d8653033a38145928a6705ee04642af8da105b63a024a5c98f182920de3328663192d1f2e331823b106e1f2a429c5b91cf920de11d86770fcb16e42d889128f97245472d8a26850b365459b423b8cba22043e5823b050a3ada350cc4706310a163e58663144e1f2c3328971045e041c3f287cb132e08ec4d38ad3106e0fd47c0869d0dae39f44f388951376286c4298469166e1a842f485e3050a13b45eb884d109e1d6440485571e9a252a142c69d050a2e7c6f74ad38f96283a4cbcdb30f9639ba429c4af1e2a0e342c88ad28f97198c32e87cb08311a86234804b0c9e214c6de83a1175a13fc27886a10c221864422884f05b22c1c56c8809132d368e1e18344989712b452647cb8476198c62587e50cc61a743e586d70ace28442578e7d16b60fc467a898309ca378a3e5c6630cca1f946d181070c9e194c4b9896d095e1b5c4b78e6b0daa0f9c1f6897512ca0d3c3e587c31f531e3c7d3ca8f1c85368e7d485b11cfa1b2c50b47e58cca198c62f8db31f4e28444b98a03144e2d6c6d189d10fca3ea63658a349f4f1d3c2b38fa71b66317c36b8a1a9f4f0334329831b019a36cc62f86510f1a2a7c5f08e6f8d9628b26d9c23b0cc631d260bce4714511f9627d8db300961f9459b80eb182d104627684109b2b180419d8b7696fb02e409b8b7d01ed27161148b768477197411d88818cc61c6a11dc23b0cc622041fa89c5142228741f884b5094a00cc53f8663144d27166ca86d30ace27140838e6f14be37bc2908fa69cdf1eac65a8a289b2b08ec62d49c58476271462d8e6f13ce22544dd8a011b2a1b4c5144e6f8ace271611d866313d626f444c8e6f1439220611d8663110227ac4de8899142228744e889c51cdf280c6ca8fa8938b12d43698a311be6289c73788f09103264c11d8c5b0ca608344e2888113661b4c4e98df311c636544e485211cf202ec18d8faf94be1eac65a4d959f5e193c3298b4114be1eac4258d949f5f198c691823b0cc6317c7d786c914393ebe11d86c918b53eb633184189f5728fc51184b5142d3ea63698a309f4f23bc6f98a288edb194c3b6824a9be7194c0628df315991f9632880cd0fca3d427d1c0eb184537be3298fa706352a5665384ed1ea508ee0ce8663020e194c54a8def0476317c1de87a914b60c6c05d8fa898bf198c32e871a847737bc54a8c5f0cc61974083823b1f4602ec38d8fa99f4e159c5088e7914053e9e05d82bf1f4b39e45074fa3833a194c39e4def98be194c6f7823b185537be3298def1ac9299e0ce865114ce3d4254acc5f033a19442768fa3152a03347a887eb0f621c1408c823b07753e8e62f819d0ca603147d14a95833a13b454a86631a461de429686e4952b193c54a4fa38e7a0c6c11d85ba9a2f194c68b83bc9f43281c47a852d147d10ce2ac84330ab9317e3298c5f06313e7e3d58aa29f3b12e42534f9b8e5a03da7ccca0911ee14ac28d89f89f2f285c73c8a0896472c8c34d4f958ade12b46358bd49f2716e457a4f91897a127a7c4c88707753e161808f79819a383a7bac3770d3538260cf8e088f7f1bdc3df4841836221027b6c05716252bb6234859f09f62bb27aac4bd1cb527a616989e89b9713146e54df989b639c26f2c1cb14e50d5e13583569bb70e0c25f450b8bd2142c34b4d4180be3502399c7330f89375e2f0828a9a2b3d541904ce78ea6) (ReplayFast.packedGroup 6 0x6345908b4114be212c34885e10f1a2a7c7ae86670ca217ac13e85c315020f3c2b3857d03fe24d213ecf8d145d06367ae866710f63a0435e86770b722872053c10d1c76029c500810d1c76016c05385671f81029e01e805b1c6e041c053818d0cea16e44b883f10cce3834508418d814e045e73e8a0e814f00f402d8e5b095e3ec202dc10d0d1600f40c686bf00b637bc35f81071c6e045c1f889a319ea1abc65f405b831a1af401e86bb020e0434334823b0626194432786530e7a0bbc02d8b2116821e3452f8a9f10961a442f085eb1262286c0ff85c310a5016e086873d1c76280439e803d020e06340868e3b0d761af418982ef0e9e27f471289c914061afc2e1892b0bc217ac2b5892d03fe16ec2be80c50ad20f3c4748ef90b020b0412c805b014e09f22c0c59f08d235943d587ad0f3e1d641fe85810c8524ae2cf84690c9e3d843a68dbd10960b0476185810f3e07fc76984008e7b04340c686bd007a1aec0838e37022e0fc439e8a1f1426067425784a515e61f0e7a887c28e7b00f40c686bd0e7a240650684af1cb6286a39ec03d0e7a170c33a819d1c6e041c08b83f1021a273c5ba8a0e8f8703ac39b80bb02251cf6083803d1cfa3c722ddc19d0ca60c6c39e8a5f00721eac12c82c11ac90636086803d0476194432785bb13621b5c3e1818d173e282a0c6c8ab1c6e06322ddc10d007a19a411d86510c9e194c2dd8a0b1c762d04512878d14be1b4c54f884b147a1a442f08bb50bd63d8c51781ff10a7326c54045bb847600f42dd8a3d0b922b1a2ddc23b007a04341d8868b0c621b7c2608e5b145d043611d8b450b763f1401e810d0d761acc35f8ecf114a26bc4fb8a171c4a275c0ce80cd047619443298c2b063630d4023878d14be13bc4f088090f5618bc7088d6502e615041658854821b08ec5a2865314861b1c0868ecf033a265c7628a2f0b861944329860503fe15f41e78dc7150116ee01e823b0b7621ec3598a1710a63f0a43dc97b0cce28dc4298a188b77041c11d803d0b761acc08b8a171c6e0fc467a86af1dad16ee71b8b450a9e22ac0c6cf131431045e72c8225120100f6334823b0ca600f40c68f5d0cce1f0c7af85bb16422d0452f87ab022e1aec35e8a1f196a244208bca25146e286425a81168b773d743338e810b751f0e36b86bf144916ee2dd86bd143a391c50d45bb822e28da0c6c92b031a1afc35d85bb1c761a2c5028fbd134116ee0c686bb0d7e24ac01e85bb11fe199c48a890f0fca39f22ddc5bb12c2268c3338e7d135216c44d345bb847616ec16b8a1312ea39f43338a310b623d622ddc64f0ca635943d48a5b151e0c6c63c86930176159c2768e791f69063601e823b183d045e7238a2e807b19a411d8653125600f408b86bf0d761af47af89111efa063466a8b20831b287c0c686750b0b3d442bac7a91969063673e8a0c822f00f411d8653123a289436b86d313622e9c51e88f905ae045c66a8a0a822f130433b8575143100f64958e3b0f861afc35d892b007a08ec4c186750b763acc4d0899b133a2664481887b009611a44d38e4707e226a44d184a50b0a03ac0f18f510e6e20ac08b8a65031a39d22ddc54f0d1606742dd89d9122e1f9448383f1121e2dd667a85391ea2200c70849d98d16153c2dd819d0ca627644e9804b0e7a02ec57985b114512bce32783f1142633d45798e7893b31a2c2a78fa70b75260e3e186bf1306268473e89a2930724ac3e186bb007a260c3e1892b0d16153c35d85bb1cfa243a4c1c68b0a9e16ec73e8a13033a193c50782d71aca1d3468b87ab139617840ef879f009616b42348c050af91f0e495803d047624743e18e3b14151f0e11d89d90096153c5ba859b0cea3cb451e8469145e159c1f88a1919ea260c7a884e50f8636ca602c3cf08052dd611d8ac79cfa2862495c03d04762d142a7892b0d661afc35d89af1236275c767819d05ae012c6028539142e16ec2578fa3094524ae11d803d123a290c4ec86c7021a012c76785ad0eda2b1c762403d847600f47e3847f168a1a2c5ba86bf0d761af44958f5e96eb2d143458a250dae1b4c5ba8ea4968b3f245a28a429f8f19a411d8b21179e17047c68fc69f931acc35e8a22807b19443278fc9019a00f47e4847f04763f2c35986bb1d9e1afc7de89ae9f9708ec329891d14861b1c0868ecf033a265c563893c9f933f247e586750b82171c7e386bf134e1a2c2a785bb14523d443d48d6505ae244a7e5c68b0a9e08ec5e78a0b0d7e1aec2dd89a09f9308ec7e28bcf0b823f1c3598a2c9f8f08ec5174fc594161acc5044f1b9e361e2e4c98a108eb72874333896e8e030b4c6b245858b4e194c18c878d0f161d6c38084010b0a091a3b6c1e7059a1db27e1ca350cce25e27e0c96b0cce280a7dfc2a5160d3de63298f7899ab33545a04fbd8c62153c2dd4fbb8cce23fa7dcca270cce25c27dbc4a5006629fa7dacf1b142109f6433827c9f67175420f4df3817637ca7d8cf1b189d3d4632786531ea13e9e16b864f0ca635943d48f5194b63e9a7a6c0e30931382e0ce8e0b076d3c6e333896c9d6325d43338a309d0312bc2608a0c99fb320c67e88fa9be713b473c4ded8676202a2ddc5bb1bd937be11d86510c9e3d7c4d78b9f134124ae49589111bdb246c71d890c9257194c2dd89ff143e3ebc5a045bb820e0c4c3278653033a))) (q (q (ReplayFast.packedGroup 6 0x193c3298a4d07e222f42348faf063602ec64d88c309f633543498ba7109a063c0cf875914cb299438a4c9b99ea12642a484da949b00f432788531a2e230a429c64f0ca629341ef88528b07243c4d186b3142e283c506803d118a193c64d85bd1426160c2648d8c8b07283464d85bd1426193c2c18d8d93fa345e27d869319a708fc4284583941a00f44628c9b0b7a284c2e089cb0b36194c669831b0176193c16b8a1116e21a4c428884d0f621dbc3ac8c790b060ef46ee824899a7283401e88c50c9e297c4258c2f0d26334c4754c9b807a2314328864f0ca62bd433b86bb13fa134450984fb13960b5c23486930b5a2eb4428884b0bc21e3c01d83190906077c64d45b19c8e269a2c8c9931a2e16c44c084bd0b21345e4c98b1d8ace2c744c04cd58ca60c6c18c801f01863632669c4ed1ba50a7e0c7829e997f014c04a4c899b861a4263cc2d71bed18263048c79172b2e54331866512e531e6644866518d1317e50c866512d9315e46986651169315625e8e5896eb133c5ba4c49807e16ea60fc4bd16eb03f42528af38cee16662dc85cb07e10af62cc82bd06852a7e2768503092e037447a4a67832e33fa304c60914563eb452045918fd21644594499d87e22ca2495c92b1cf926667238a0e932f00f464246098c12265c5138663145d265e304898110f618245074981807a232243dc4bd01fa19dc43d84a492573a4443dc5910fd1182601e8567089616ec300c4bd01fa2d6c7a245bb9432198c508444b91a6198c465428181861d4a11ec66317d508ee5e18814814f1824297869a807b08f401e86c50c0100f62dd844b0cbe289c2dd844b0cbe08f411d803d05021d742a280a7020e0c4c328865310f628d44958a03168219cc3c68a5f0b362a7c4258a811ec20f3c2f08f170af924ae255849f07e20f7c4ce444b807a28ac01e823d0476153c4128653007a08f42dd823b050226b443d8a3f0896281c5a08a5f10961eac3c2879d1466199c4bb88a3114227044f980a70c9e32c47b0869311ea17842f584f5127224ac0ff8b371dea0b92495c64f0ca605a47b08e710769112e23f8981089521ee01e85bb047a08ec35b82808e77198463445bb94ce21ec11e89930a8a2b1c2b386730d822ed2140cab3148108f60538601047a197c33082810b7625cc1cc8a77192516ee11e82810cc216ea140c23d0cbe317411e865f05021cec5018f7913511cee39d8f79072d1cee140874e8d731474297873a847b0a04300803d1442281c066823d135a315c27d86b9147d21e60b78b7c847b00f45108281047917565e18b76893b147429789f48503175443c865f144e21e42ea865f050218045ba85d510f2197c30082810d7228d401e875d093a312243cc03d0c020a042ea80a71466199c4bb83991e451d7650a865f1421175643d8661050216ee3008c69014e08941cc83428503265c32f8c75132e197c14085b59b4a289a26dc56915e5127625683df13310a064cb866118d218043ae8625014e16d431889930b7608947ca85990ace286c0ce88790176193c32989e713762c4c24e8c05131a0edc3d387a90f3a296c547835306a20c64348869309b60a042ea843d083d1d764cb8c1f132516ee2dd875d132d16ee4cb865f0c0216ec49586b5146924ae30085670d6a28b22ddc9970cbe16ec60f8a1d146224ac624cc8b0ce524ae4958a4b0ce530ae294842c983f159c7ca8673176b2ed45144c05873e0d2a5dac5a9139d2e9e3278e2d165921e632988788edb12b47b440a7814e00f43b64b9f89562bcc24945af8b5e273a053c0a7132e197c51380a7144b15bc3f640a78c02265c32f80a7144a159c5bac6c314612bce1f0842c944b328c4cb460787c2181c2be494b82aa003a053c9970cbe2fd44cb865f014e18046518673144a1b044a54a258d82284c5128a30958f12cc2e64a3d8ace0fc2512c4b31d19267662f8f4c8897281c1f88a150a8a112a11cc2291635029e4ce865f18ba26743ae80a704723de44864239933a029c3298a2504722802512c65f0ca6353411cc19d019a30ac3398c4d0471276619d8f0c933b029c01e89ad144208f67bc8a06814f00f43b6899d134e26744cb80a7047a286a4d8c56f0f873c7c007423d92f6197c513819d145a08f42768a0f095a2f543e18496933b265c053865f133a159c03e89d0847b193c329869310a21ec43c78d65063208f4339499d8cbe0f7c2b38a35142212b44cccc4b093213b405d8c48932f00f4515803d0ace28cc333897713073bf453f49818c9e194c1ef8a15095a312c429c49909da02ec62a40a7807a029c3b6c9191226197c5f940a79306029c3b6865f144d1db601e8a2a814f260c429847f014e2e5c33940a78d1600f44d68a2113aa28cc02585a7014e1db447a8fa1130224e24c1c8530ace21ec4bdc07d139d252e2d785ab13a521ee01e848090a7041c1898853121e21ec489492b833a12b432983df1896126427680bb1295214e42986010b76041c189887b0ce61ad4669487b895a0f7c62584990a5a038a429c5bb007a28ac417cc4b0e7b14a428c856913e916ee2dd865f0f1516ee01e8a148b033eec48a418d87e2127a086c6e70fea1502053c653105d016e2db89ce807b016c11d80a71eba199c01e810d146e1aec518410d807a08ec2b38f58807b043432786530cd2029c11d803d00b6) (ReplayFast.packedGroup 6 0x37bc49c82cd03ce07641cd8ced0e3e02543d387a90c3e025c56c8a5b15560c841828307026a0354373853d0e2937be25e8d94800f3bf4497829b000e0b941158347023a30fc28e852f085a15a45074ddd812e0b926e1c3b5076e0b540d145fb8d3617ec3704d8d9ab236326bcc68506060edc6ac81691af107666e1837903b132fe0188cbe9b8f33b449741d9869607641af41618a3a05826e1c34b06be0acc1154dbd859a24c26d9c36f076a0edc166819711ad36be3528679142d368e4048b2c8e4b02cc3924d8d876e06560c481950de5334e3a98cd29af30ed405081a29a2f0ddc5a44d1592620cec4104ce58ab210cc277815299bf0a0454e42e1936e277c49786f303ce0b845554cd5999224b2669cd150631332619d87fc93030edc5368a9d076a07ac4c04cc588ba12a265cc18f0ab132c639d8328938b03f44e283468243021c0bb805d024132061948c7d83f62dda15ec2251eca16e415e4a4d832e2932632ccb516c629b260fc6110f892c7658e8cec980b24bc5d6c33b0ff52c763d387a915b2296c09a8aaa949b19e474c4997932e23d40cb80d309fa33fc59b8a4d147e0ddc49c8ab3859a3392526c0d30cf232c432c8bb6932f265c51f838906f224e459b897b83ce25ea4cbc8a1138227cc27d86790d26214442787b11012356423580b703ce07ac49c899706ea2cda05bc67909f61a4c428878f108a2b6418c8321016e0c1406a86e70e2a14f462049978cf213ec34988510f1e1ec4422879d06060edc5368a9d076a2606061829e92f7340c536475d8d0a0c0c1a987a10f3a1e0452f87a710ae0c646ac83b71a7e1d4c79a475b8f4e30f239dc1f316ed19d66bc8dae8ccf19dc2d986de8c97193c54b458397322dda029c94f007b160c029865f0cce2874559803d119619a43ae86610c9625ca333c0530cbe160c334875d007a232c33089730cce03f45d78c928ccf014c32f8583144e014c32f85830cce280c33a8a31122a1944329873b146a13ec3568c6510a2212c49a878f00760c64241867303be0f3c2cd8cb88e77160c02986b5156519d62c180530cbe328c48a466780a6197c2c1803d119619a43ae84b10c8f3c7c53f45838c8e265c4c980fd18b2160c64c46478e76014a314c629074a1ac22c1c9930ace265c02986610b0625c22cac56d0859160e0298e8f12f50bf65e187fa80a700f402988cf05fa160c3ae8a330cc6199c520859512ed16162c289388c131524358459587322c622c2cd9511e9160e02984808b0303f42528595068d15360dd81ab01290716521866512f1014e17e803d0d7e071422585bb172a12f407e84a5006e0fc41a28da3072a014c09443979486198c51a41c5807a159c1cb81c5141d0e5e17e89930ace1afc33b820d13020e5c4b88665145d0e5e07e84a519021fa217ec2fd0a9a25dc333871a85fb153401e82fd072e3ed42c084bd1cb63ee22c0c8b50cce232a1cbc2fd132616e458e40fb824a04ac07d805101290bf62a686090b063c6c33a82fd0c8e16041f886b31f860e5c35d8eb0872f12f41cb875b097a16123adcfc119a61ab21cbcc7d0eb50bf61cb860905fa2932549c6bb0d7a287a526c5671e810bf617e8c9891731d6463c42fd8c121a742b3827d0c12153433a86b31e36159c4e786311ed60b5c01e864f0ca611a445c81df03d6078c67e8a2d112a26ec5d685e11f5e0c6c52688ef05fa2cdc65a87a70f521e7454783530d5a02d439242fd8ada2a4c17e842c9527193c2a48acf076a13b45494a4d832e2bec61742fd86ea15bc5bf829d04e20bf4042800e90a7037458946758c1215342c18f1b097a189432385810cea3ee2356c64f19bd19d632786bd0d761acc3ad8eb11f86214c68b8fc08c4b159c5124583807a22d43338bea8a9b00f42a688cf0b06285407e8f21068d04be327865306a60d440988133025e29bc13245838a9a26b401e88cf0c12160c07e86ad0cea293451f803d119e03f448c88a1138227cc3278653183e28ac0f3862512721a4c42288510f3a1ec43c78cc5140e32c466a88f519922cdc14d8c0506ea001c1154cc98c9e194c6ac81690e2a0b541da4cc589623a4442983f0983f00f4467864f0ca60c6452f884b0c4a1a4a5d5c57113e929365158919007a233c35b8a210d6a28e445c81e712720b5c3298605149a281c6fa88f5153f0e2434d849d8ad21272526ce91105e0fc245cc6531f5e0c62356c54d090119d66648a208c4b13ec50384b1153d160e50a854d8c12160c33a8c1f0d661aec33a869d007a22e44688f5b119a15342e188c88a9b00f431288cb0c9e194c73e88c309f61a4c428878f06360c6406a80c30a9a23222abc095188e33122a6c64f1cfa230c27d8693109e20244268759109600ec422879d10c222ec45f86510ca62d6c45e84690b3e2e9c2418557079e14e4775863d1756183414f854d116d189617f86290c4a1ab233ac03d118a164433a8a0f149a2ff677e8c471829293602887fb0c0308845fe45919cb6283a2c1c6090d7a182401e85910b06180452688b88c03160c3008a4d1301326e25e8b2894cb02240e14a4d81fa12f470d46018b0618043598583007a22bc46388d1149a1aec4664a4d807a232c43088bb117e193c52684af0972230c45e84fb08d22e9c349818f033e2144426878f0eb233545324a4d807a232c43088bb117e)) (q (ReplayFast.packedGroup 6 0x254a003c007044e180478985909e2f1c1c51046019d4218022e2c3df0b8a1052338c031024d18061138efd000e19c43008a0f1e2703f45948baf0f49180602b85c50c02003a338c00707e22ca450a89cb0ce2284277aca6d0f0a297c3ce87ab1af13a0e2848ead049721446534227844e3a0c00386770496170450d424b844e092c5064d098a3214a4335424b800e2ca412583f0844f3a0c0038677044e199c36f85bd0b8e0fc45948a0e97d3037c58942279d06001c33b82271a1216c45f44ae381be2b7c24b42279d06001c11386c701e619dc6128b371dea16dc571867701fa2ca41a2840b146e04a277ace83000e089c6128b370d8e03cc77a83f116522b8e571890e9e1b35d41924ae39422284c4758bfb05ae065c5714c259e1a0dcc58742279d06001c11385b1000e19dc6848be987e22ca44d142279d06089c57a8be90dbe16cc2de8e3918493c1651689e7112a26ec77588ee984b0fc47488a0e97d330945f4890e984b3a0c1138be9184a001c7418ef597d2266270dc377123d32ee65d8a10984b2bd461285c1141d31e61db87a70f522b6452d8135063130963638a111426272c30a8c7917f308fc41a4a759c8e2802113c0071d0629d4113866694eb089c741800714ea243c0038e830cee3a0c1138c25000e3a0c1138a750dbe16f44a985bd1bd6280253ac677165230941f842279d06001c1138c99121e19dc5948bf907e1089e0038e831d42089a125c0070b01089e1138a110d8e3bd4125894f1dfa23ac4fe89df111a26dc0cb80d309fa2acc53a8e1b125d3bd659b8cbb94260e6e16b87c08497253c12580bb17a22764497424b9dfa0de415a8cbb073602540d786770b3627640958dc7125e00e43d582cd03ce1dac12542278d8e19dc07e822701522ca459b80bb07e2102c3428129030e33fc7c18ae31ee13bae74b8ed790a23ab63d8878f1b193a6651a8e991d593b1661e88d88adf15bc2b58a269d5b214474b4e998f1e1ec444c89bd13d63632745c9350536324a5b8cb71194d36366c68cd399a60c1c7454c7d98fa28aa5f4c0fd068e3bf45f445bf87be16fc2074e838e0e285438380fd16ee076c1a34ddf95363a5a113c0fd094a3bf45a58347068a0fc411381d3073a025465f8ddf1ceb0dcc1924daf8cde28526abc707142902a607e8127024a02a45d84abd8a5a2af2681c5fb145530ce54e8b3697a3079c6818320968f13b42fd4aad9eae2d1a53ac197073a0e6c1db80950f4e1ea404b8ad9055a296c0a6831b0642006c32b8135107a3bbc29e86f293030c0c3d8878f0f462602532ca0f148315ac3fd466b8ad210b219fc66f12b107d629d8d5683e307643d441219866203208fc1f1049e0b7c1758094800f19ac0908007023e03e425e8a411d5a00cc19f8257055e0b9c04a82eb141e07d43fd4a418b86283a51bc17714ca0eb250cc66f1441247633789ac8d3f07cc3fe4121824219bc73a4121824219bc58f466b9e0a001a312c6a51dde186c0f444d38d3e1622090c00708fe134c08ec0fd1e09001e0038a190c4a001c51b891d1d0a2902003c0071d8a189400389a91d06240a003cd7f000e3a64003890f0c4a12ec5cb866a800f001c31281210cd212f40e8811d09a212f450b888d136e28444e5867909f6329c422884f141e2b644048eef14ea23ac0cb8aad0abe1ddc30d8dae94eb12f406d832903f61fea08eced7166e1a1407984d1097a22344db8a11139623ac0cb84fd162a04741c2892f059a0ee43d387af15b2202477786a50abe186c3bb411d897a0c9c192811d14ea1fea090c1210e0e39d253ac1d3068d048609080070c4a1c1c4f988a1146628fc50a8b1f0cf213ec07e89d5068e0d1415c8ca704562114425884f03a62b6401d88091dde3104352846b065214f430d80bb16110486003862501e619bc47a84fd01e623d40cb8a33114227044f98a15163e03f44ea8ed7068e0d1459b82b90d0a0eb4115812103922f4405d8939059a0ee43d387a90f5e2b6415688091dde11ac53a4ed786e60c9c192811d1da70d1c0e98f0c800f19bc0038ec5935a3ace25e89a2800f19bc0038a211d4b12f450640078cde001c4ac8e8f897a253a003c66f0c4a001c7478ea496970d1c5a583449d1f3a3c75884bd121e3ac426884bd1bd722344ef89b71396285c508867909f637ac6534eb193e627044508a33123228fc33c84fb163e329c4ea8deb908a2144425884f15b21ec401d88091dde378423580b70e2a1bcc0f181eb0ea637ac23d8be0800f19bc0038ea59482286625e8a18800f19bc0038e9992322ef625e890e800f19bc0038bbd1d1f39d4746c4bd03a139d65038e2d896228525decdef097a2ef44754e1b86ee32ea6f7c8f5177b065c27e80d3168e076652d8a631779001e33781d9000e074650a84c913f9001e0ec866f0c4a2c7c23f84d3000e2cdc508897b125e0e2449781d117f60b863638a12800f22345088efd06f20ad465d839b012a025c003827f059a0ed438f87a70f52187c56c8a5b155604d429e82e099770d7c1a182b385663cca003c379000d07663378625097a12c425d89d5140e265c0ec8b37197625ec49c4cbb966e1a1425e84bb13aa12c4503899707e203f40e88bbb0d4d0746181885f0f621e3c3d183b5196a0c640dc82c103a232ea0ecc4bd0962281c51988a3114227044f980fd056a) (q (ReplayFast.packedGroup 6 0x18445d1855e95ab0dcc5884a4d82fa04fa46ec61505ae14f41dd8f890f4e11a42378a8b041d1d7627e896310ea065c0698cff0d8e25d416b8df514e20ef4182830703d61ea437782ad0e8a04e40a545bd800e17ec2de8a4d12f116f62de89730e47391c4b845bd9f5e065c1fec2d70c2a23741dd41619ed217ec0b083fd0e461d743cb88f30cee16f4477475d8d8e23cc3ae881389a62b5432b87e68e470ff447481611ed217ec3918f4311ed1c8e391875d91e2391c47747238c9a1dd21fec1611ed217ec1fe872314121d74620853913fa199c3e5475d90be1ec4676892d1c96376c4a6472387fa05847b4875d0e46204c72f894e90271b7c2fd8b1f1026199c5134b1f8a7215fc3e5cc2703191e5e31886de8e472c7c29e853b1a460c04529893b193e1e5442c87cb166e1a1439186a48ebb05841fe875d1ed217ec3cb8f4316e7199c51a48138b7a19da3cbc2111c621e9c3b48b371d2a33b47dd47698d0a108456586a68ebb196c1808a53127627dc45289c31ee61f2c59b465b9c96217c62043fd82c23da42fd83fd0cb62cdc342875d10be1a9c29c89fd1d923a9465a475d8f621b1c65a8a048cb70ff40b08fa7129a0c045298cd487fb3da40b085fb194a0ff432d875d01e633e23aec75d01e6253a3aec75d01e6254a3aecb3716e614e43ae8a830f4e33b47de8b8101b635d4191475d9be22cda32dc3fd194a3da40b08fa70d8e255c32d84d313e1196e7d386c70cb627c2269c79510b21e5c3ab82110b42134c012465b92ae15fc3f381c70cae204c42c8f7087fb329429e853b08aa0584083830107fa2cdc3428e4b10be1a9439183330026196c1e6847b1a161d72391c6850602294c3c98a8314b61e043d38a9d14d60d4c1a88d590186078c2eb876887fb3da41fe830114a61c8a602c6c714511c8e3638555926e0cec5bc43fd8602294c6028a870602294c29c85fb1f5a3f142e686310602294c7b58f4d150e0b5c29e853b0a7211a4629879715061e5439187a710b215541dd86190c22067c01783fd07a235b2629cc531add3f16543830114a63a2a7d6c5671d152a1e16b8c9f0c2a16843ca8a86994b3da40b08ca5166e1a14353885f0f6233b47d68e4b1f7a12fc67c4fc18b6e2e2a7dec3870712247a7d6c6850d4e08fc42f4ca582c23da46528fa70d8e3eb44ab4fbb923e3ee619d8b6c9f5b27c4326c6150c9a09da7d3c0db089d32966528fb11f5932967b486c71f4e1b1c58e8937130232927d8c33b0fd93eb658e89329f4f0cec5bc85671926260664f86150f2a216413b41619ed2001c4b588db0bf6058400389811e7f19dc79f86de99cf19e427d869310a21ec46ac878f0de6339c05b498181e624fc29d896712c621d47d38b370d0a260442f8fad12e13ebe36389749f5b1b1c4ba8bfb19293e9e4b3896310ea0d3436389751ea23e8e16b8ced17a2294c38f87a901aa0c1441e86190c221dec0bfc7730fa209b40bf4161800e25c400381609ef311ec61a416182c225e47a1c4fb1882215c5478ca682c33d0c0b0893e9e87036c1c38f430645058658e8921071218140b0869a9ee71a14353898110bd302e3028c0b0fb13da63378f691455302e0fb8c0a9ed319bc4c34f65940e25647afc0d31e373e2c1db4ea58f4e2a0c6f8cc530025355e3428f730025129e56c8a8307da129c0758d568497392c125490b8ad2242a6abc3370ee204d2615c09f0abd2ef628c8c2a8bf7355c2fd8ea5177937be5428420977b28642fdc5fb1d6624722fdc5fb177a3cca30fc6851be22cdc05d844e8bf717ec30f84bd1bde23ac4fe819709fa1ae450b4def89a212f46f789fd032e13f461e87af1012272c59682e09e27034c5344def897a23aa214c18f0851187e2fd861f0e0e281c51f88f509fa065c35cca9b194d187e3838a150bf61c1c47a8def1e2612ec0838f1b0f4e1eac3b58a2b0c3e159c35c461f914227044f9861f08313c6e0cb83bb059a138449c4c7198e21a92199c02b005a0cca6f7c66f140e37bc4ac4f13800e37aa2fdcd570bf53ac638389589aaf12c42648d569bd71c1c4bb478b870e2e6a2fdc5fb1d4a28642fdc5fb097a243c2fd84bd000e268c26884bd0f1637ac72fc0db13fa285c33c84fb064e0e0c349892f1b2f365c4284deb929e27f44c98dea8f17397c26884bd01e61e2a45cca25144d1e2e4a789cb0d8e284c3c58c9f0c2a22e43cb4e5f897a25b272acd1311f517ee799891d0bf61c1c06d8a071caa0c9a5cbcf45126517ee2fd891c963f19e427d8e5e932f19e46bb8cce8bf717ec51285670bf717ec1fa8b1e8bf72cec2fd870712b2265c4ea46b9972e28cc2d389d48bf71ae42fd87071d62256235cc66f14663c6c4ea45fb8cde127624e85fa82c315a435c413d827a058230fca8b150608443f38e31084e2954185830d02e6187c07a872b0e5e3c4c3734f4d9e9a249a7adc371065607ec3fe4f519bda248272ac371070e0e0c59b8a3f12721a1472a8cec97e32fc43fd4f4d86761f527a2c1f70fd93cd63378a2a9e671c1c48c4e3195062b647184f2d83f6324a58fcf2d0e0e2c7a796c70713a93c8e33789769e4319bc48c4f1b8b4e19cc5154f138e320b541474c0f83f61f6252ccc271625102e20583f08c0335646074007800e304a093c12700ae037c19482011625049e06f8127065200cc52c42279cb6) (ReplayFast.packedGroup 6 0x3a1429b41238b6e2c4a001cbc502aa048c48d800304662352001c15502460634001890f01ba246c33c800711fe17ec73c84ed041223f4202cf7702f3211434941558246063400185fb02f205542028a17046623aa202c007080a10a43d3840916e608cc33388f0885310a461e88d901be39e433384d309da23c474e8b3689a736cc193442992b6037c2bd8a58880b25e411988da82ab05e40918003031a17ec0038405085205543d38a83129e3a5459b83090fce199c50841558bf606340918179000e000c202842919da055459b84d31e16253a269c5530cce24d20aace9502aa247a214c0070bf6000c0c6812302f2101406e8e790a56146c1048b4d12b610a43d384090ada2552214c0dd1cf2146c2958b4d0ba2252443884ed1e3e33b448f83b5076e356416b8429104e252c59b86791d3a1a4c3108e7e880b24fc104cc270af6214a0bcc007024605e42698301000611fc08384050f4e1ea45418a5b066635bc1298209193e3c1429485950ace3a62202cc3d080a23da269c87512c6259c4bc8eeb11b505e60bc80030286048c23f8007020e25b418084d30f4e1ea45418a5b066635bc12982090a521656180831914d207ac3924529938619e46a144d3942e10161da8e49076d05e600180dd031a39e427685fb0932050c091847f000e05e420284d3166e1a147bb884517ae3e642b48a2c89a73c7c4a54405860210143d387a91eee296c33c8aab1275101667683b5076e392449d417989da21d44b389791e7619e465385d1108a214456c87b118821a9465a8ced1ab20ed41db85390c1a25d44908429058233d42f988270c4215fc1f885c70809048e003817911fe000c0c685fb121e1ba427288d5024623f20bcc179031a000c2fd800709a614a459b896d0b2a253c06f8bf08b2b154c4cc8a108aa70c243f38a830f4e371a294c94f01be113a269c179000617ec2a986e911d6065c61e8f2b0f52084452d8a690176125c28c852909a5162e1af8a4d06c9154e0bc800712d9111e223860a82f30634001817909cb037c56f8e7882f3000c2fd86e9000e05e449f8ec50f4e27c4204ca831c6231142134179800e17ec001818d1b3a1ba42a9858b0247065c1db87a70f522a0c52d8d6f14d203ac05d84a5094639e424c84e508ba021c0bc8123081201722c5c6e90dc9154e5438c9f0f262a0c52d87a70d8e23cc44e89bf13de3632269c5951421106e0eb87d8831b063436e433d95062b6419b8c45188108ce0cb8dde82ab05545b6418d800617ec0c6870712b228ac06f873d092d063600380030bf606347998deb1e6a0cf4119819701763c6a19ec233049703743544233892e126427683df049628fc03e89d6831b3c8419e8007031a106c0cb8f2b076e1ea452d8a6b145608cc336441b800617ec37488ef067b17ec00180070dd206341808291032e0edc3d387a91506296c6b7831b01d602ec79242918e0e23d20c6c9771d0a325a02dc615101d000e001805b13563da42fd8cc70ced016e02d879680c3204c4c0405b9ed21a2c00189a110fa240c00389610bf6018402d89431d7606344d1867715aa166c4be82910b6226a2148c539042218542698bfb067a216c075875709420f9c2c5418d89fa268c43e8ad512fa1a14353885d10123a4c4cd8b5b134d018600188df00b6250c14884be80b7001c7b4800300b601843458eba80c3240c4b0881318e9016e0038f690006240c4b0868b1d76260463a40039ed217ec003805b11fe243400181971ebe23f40c6890d09fa065c43489050d8e245c20d853b0a7a243c33b859b0aa62cdc0308d37120d0186342830908d22cb4400880d100a1e7456c87b10f3e06e401286a51a720ee42eb82db00c2187e0178e228b9b343461e455395aa00343ec441b921a08c627e8197162a195430f400380b63da42fd8003031b19dc69a86de8007016c46a80071ed217ec20d87210a72243c47f890d020e1b1c53a818d120e173448b891500062a0c3ca87a710b229145fd88fb1a262cda001c553033e14f443489091ade094c10b82150de608c4396875f0fd61ec43c78a450005063664c83f5031929d647f8539185a314c48747cb999e37fc352441b80b6235420d872181e623f220dc05b08362fd22dec2770d4e1a0c667447b99d635ba20dc05b121a001c47f83011ed221a44828909020e1b1c48b861504ee217c42b885d0f621e6c4048d6f04a6085c1db818f033e1bcc39682351ab637fc390400381ea000c06181ef179508d623d80f4846321a448486f30e5a03d40b0c0c30469016e7b485fb02c2065c2de805b0462377c5044231832e13f435c8b730afe08c429c87cb142d08c6718880115c1016e118805b163e1b1c20d8a7514052c7e61e87a71506327c3bc405b8462065c7af86c708362c7c33b819709fa0b5c1dd87af10122cb402d89cb0b6e284202dc6770eba391c02d475d93a22d6c513475b965a251a20dc5390422204c4ab8a130836128401b8ad5166e37bc61e441b81d6109c541875a846308c461e87a71c621de2118c2310d8e106c3ae8b1f982e28c23aec4fd032e0b5c57c83ba883738c432687a712ae33b420d89368463065c1808df518f208c479545bd82c23da42fd800712d616f429d853d1e7e13f443b81970eba24fc363897505ae2b5459b868512c621d41dc87a70f5e2b6440486a51a72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72c00f80bb01821b9c24b872b09da1b7407a40d78002020623f84b10cde0742035c1ed03ca1b9a000c00113fa00040018707140e12f417e400180d600044d184bd0262000a000c06b0002041c06b818d0042020450b42538e8e1f12040c003097a02020c6c00100d6035c083818d09c6285a0c6c0d70602001c08384bd031a19e427d8ca70c9a2114428884f15062b6429486e50f6220241298d6f0efe351461a8de10bf6134a0c6c4bd08ce000a06bc00712da12f40c640818cee01e62e486de80d701ac0008007123a01e41138f2304660202010c233004101e608383130cde25dc03c85b10c420dd41d4406b800601ac06b8eb30261035e000806b000e000c19f840501ae19e427d8595032e3a5c4228851109e2b643d888091cb61a941dc855f0c72254c5cc86770b922de22cac405000e000c000806b067e035c0c68081820e008627d8ca7109e202436e884b007635c433c884515b21a9422b88510f622a0c19983b50bf60a8c04087150cb237345f0802109051016000806b000e000c19f818d020e165433c84fb080a138a310c1971ebd1656000806b000e000c19f84679cb628b20c6c007031a000a19fc4bd020e25b419f846709c713ec180888d0c9a277c4db8ca7108a21444278a8315b21ec43c788091ade094c2fd8de114d2134e06a862088cf253c5cc87fa867f12f450b40d79e06256a035c0010006001c48e8f2308ce3c8c083870711ea035c035842881af23d4083807901ae0cfa233c1971ebe165419f442991ea25640fe8f8680d701ac1d4c2270cf213ec3498b370cb6211203cc22709f601e2113c707147d01ae19d866f16ed00060358001044e01ac001800105fb396c5004227897a27f207dca5f14d501ae07d806b00060004098ce5b134d03ee0358eb3000101ae03581550006000407d81971ebe04c43638e59044e253c1b98385166e24bc5098a1105c30b4c55b4227832e3d7c712822707e21dc41184131832e3d7c27e84bd09a23a3c1c2892f139617c417040fb80d6055407d82fd020e04c207dc0030002055403583a9000e396c07d88ef070e089a07dce5b0cee03ec1bc88ee81f70c0408380fa8753041c25e813105fb253c1c388ea826304c459b837911d509364718e2511d501ae000800300d62e643d284bf0fe608c429c8f910ff501ae0aa8001000601ac0cb8f5f1d1e089a035c155000600040358227049a000c2c88000849b055418080010006001c083867705fa03ee1d48b370d0a196c3c287a7153a0edc1da80bb030e0b0409581250062093407580fb10721e4c3ca878110b20d44352825b19990bf600180011cb6055447786770b32396c36384a501d620e454187a705fa24cc5228a2885fb19dc2cc84a500661a2c5e1800e80d712f44a784bd020e01ac59b81318d0a0c0444689df136e196c3c287a710022a7453683b71bc20ed406a80c3033e0a7c3d087810f2a215c6b7862104a501ae25e88eb09a212f40358a0f125e272c3638567142628445228ec708d2167c214406b8d160bf2000cb3b123a05542698003020e16541c38373070a1c1c4f989c1114223d459b8939032e1a141848c3d0f4e1eb4541879d15b2138c0098353037234fc098825d04be098c07a872b0e5e054c373871900d6119c00082d10e2d1656383858289a73ac42ca8155020e134c1c487070b6316c447a44d380f213f438389f31382228449c88f506f22cdc32d84d280f319bc03c89388b2b16547584081866a020419b465b8d0a0c04541879d15b235bc1a98d3f0d4e02e426e8d0a89a71e143d38a691bc2030c26945958e0e05542d888f5020e196c2ca89388dcb19547bb46dd8a7a32e232dca2b168e01e645089c113e60c0432680790f4e378426940798602193445089f315062b646b782530cb61ea43d781d91012035403c465b876a378416882c519c203d203cc8a1138227cc03c82150e3519360618f788c4301e407a821319c117ee0cf83bb0146157a2f9cb990ff917c6169899e846b0e1c06bc0db0e760c8a040c4570102121432a82350d4a1cbc15487188103115c05980f50e561cbc393871901ae0aa40108c7080f31bdc37786e70e5e03d404080791b4234f434087c48b2b165451545b1832e3d922cac605153d115e22b845504ed154e3838a0689a71e143d38a6914d60ed406a81e505a20b1453944c78e0e28aa214c615110d04f61bc813c831b396c4b84155800e3672030c83d03ca0c62001c0070bf6000c4b78911134a06340308951085205545108667143a131c4988e1d1435131e10880df059a33b43d58a1b0ed60ca426381df139a169c1224061831a11fc00189a51222001c4b788911372278c0308a230cf22e4432d8e4b10a2217c1d08ca70d4a174c21e84d90fa214346698a5f0f5632d46ac87ce831b000c4d28911000e25bc2fd89ff031a10a426989510aa6199c50e4553944608442a9827f0b2a142474e898b06de358a2cac8ed1b0a12fa2a9ca23126233b43d387a915062a3c2108ca71316142474a88ec89a727fc5118679134a24444b789b913c6392c180885110be294c1d08ca70d4a174c21e84f509d2206c3cb85f080c3000c50d80031222001c4b7818d0a6e018476a44298006286c0c680031222001c4b785fb1daa391c50e8209902619320aaca1b02aa24420c6c0031436000c4888a2102ab) (ReplayFast.packedGroup 6 0x6640c581b71dde215c54783a10bc20a821eac6790f4e1ea456c8a8f1eae1a941d084f50a0a1bb218ac0cd05e22d04182874b0cf222444dc89e308e607b456084f50a0a1f4473b884510a22b643d8870518821a941db83b51a9e0a8c0cc8e3e85e319e43c28a5f15b21eac42586a5076e0ed41d08ca7054606640c5843d0ba613d460d42e585ba224c44889b913c603345e8823b1262336c3a58a69166e077c4b78a1b0bfa0a8216ec8ed12d20ad628486b885430b941788866847719e43c28a5f15b21eac42586a5076e35646a983a1194e062c38a843d0ba613d40a9410b80ca0244150806a816f010408c406b8002231c46884fb194e213c404884b007621443d8884515b219e443088bb117e3104352853d021608bc1da81610bf60a8c05b87150dfa1e0c03582dc821713ec653884515b2310429e884f101221443d88861117622fc4578d590bf6042a0bfca5b1eae0c6c27a8d20821702dc0f58ce681231e5c032c3a90d160244765809113fe0004461819d075201940bf8b370d0a0edc3d38ad90d4a1834085823b11d1042e4ff88c3033a0edc3d38ad917f6050c1c4892d1d86042a0bfc37902fd01960488001075201944ff88c302ff23a4062819d187a1ea452d82b5121a05fc4748c3d0f52296c3d38ad9007e0c5418d42b593b622243a78a03044704d41fe417f94d225aa032c143012227fc00088c3033a0ea40328b370d0a0edc3d38ad917f61a944fe8a030c1a3414486876505fe25aa032c0650122332209ac5a111b901960008091118624b44ff87010f4e2b647618143033a0ea40328b370d0a1f04352860d0217042c4b5817f045e1d92085c9fd14060bfc4bd890c80cb000404888c3125a27fc38087a914b63b0c1d4813512d629a446187010f4e2a0c6b7810b033a005407880ef060227f479587af10121ea452d8ad913b626d44448a6b03ca29bc37782bf0fde088c4e4847b1406009410b86810d062f4c23e8ba300ca1c4a111c1430d16384459685390a7613b428885f5085e2b3c4ee417f92d60c044868bd11bce280c2b382be826b0d340008091118627fc1d482b502fe24341118b3d012e24b438087a715b23b0c0ce8015026a271c7078225062b195c0128a02826b24b438087a914b61e9c56c819d13b626d444480bd08760c5409a853d07a910ee56c892d1d8618c44ed89b511120c640ef81e5087629bc3778a030c2a0094341847d0bda1194703417f925a27fc38087a914b61dec76189db136a22240f3871f0c2218645298b1d1c820c1429d817e8913336c06bca5f0f562912048c0910752035c76a447396823d243a540d780020244463847301ae262c66d878515b22fec62e447392d20edc3d387a915b2296c5a08657004a317206bc1430d16035c06682d3148a1e9c3d48ad914b6298c5a08659026a38d43be42fd89fa1dd2048c091054300040ce80cd076e383c3d387a90f56195c32c8301060a0c1c56c8a5b14c61cfc3538a810e960bf41508b250a7a008c239448389f211942af44678b72089412841bf999e1f2c0df85bc887716e4218c2251df509b630a8e0104ee06fe16585511c0d063e29e8cce81230244000818f07120ddc456823b116d063e0488001031e22dc11d81bf115908ee5808a6683e30e6c5c2418f8002218445d88bf07521b1c466818f115a2c040cb84fd187a1e9c3d48ad9055a296c531814d06420c6c00d86570cb20c1418381350d4a122437b853b0c2210ec3eb418f800208ec048c3a9000222c40c788ad01220de40f8409180020ea4458818f012207c645b897b115e101434282d3148a1f043d388cb15b21a94462865b0c1a0bfc45a418f9602065c27e8bd1118a22bc3638e25119a17c445e409180020ea404888ad160213f40f88c3c812322c436388cd148a1ea452d82d310c222ec45f809103b20c6c1908305060e1df40f686f7183d0246458868b031e079c45786c7119a024440a418f81aa218445d88bf04da063c0cf83d5080b1b1c46643d585a629143d48a5b063220f41ea877c84db0d3443088bb076e31e43d387a90f5e14ec56c877b14b6298c40483190cae1964182883d0d4a1dcc202869b0d8e178446682d30c2218641368288880b22ec45f84ed0a5e14742af8483085a10c42e887d0879b296c79e43a98aa60ea40008a1916a238ec3378a3e8753000433788cf1442281c0ce8ce9166e0ea427684fd11ea0de468143a9800219bc4678a21140e03340ec8d32867f09dc32a86810a1d08ee345823a85fb0f341e489b5150222ea150c02b111218bc43041d19e520c920c6c0db110504c600f8839016604c2000c001182504c61da83b7106202841508de4800300046bf40078d0a2fec3e0885f05b60b2c3d8878f0f460edc18d8169000d035e68a88ec81030b4c3e0400781a6068a000c001000e0204001866f135a01e44d14081800e268c00080030962055448e80078002000c06b8007026202046d741318962049a003c001000e000c06b80818dbe172457a407980f239f2003cdaf1d62000400380d7010237ac180866f147e0cf433c83010f0a211472140d78262000400180d7024d04c65b48001000604c4264859102ab2bcc7128cf5094a396c0c1845d084614646e7413181ae055400081070dd219bc4e088a111ea065c7958c3d0f4e2a0c6b787af10121ea452d8a6b14d2)) (q (ReplayFast.packedGroup 6 0x63a0dfc8ed070e0c940eb882082fb027478b40f790aa14fa04ec253026a000404e8387038203dc04f8080826f03941944081870e219447088e504820dcc59b8685033a0edc3d387af15061e7456c88091a7e1a940fa808111b60c24009842101de06e41a982a9039e098c09b87430e8a1d1c53787190f8a032c161408186e62cdc120838702161b1c01f88f3010223c2085c3730d160a8207bc253013a04d4051c3870522027e27e80c7033a028a04ec10b026a094c04e819d013e031c27e80a3987a0b0c016409f833a027c59b8685076e1e9c3d487ab0f5e1e7456c8a630e7e202422b8d3f03ea028c1968327064a02ec08980eb16fa0d1c1a9835503a61964188826308b6121439980f6814706741db87af101207d43d5873f06fe1a143d38ad90d4a34fc22b879d1506028c7d78309002610840dc83530552098c55380ef026e04643a287470e320b0c16a80470f8a24144db8e251365028e0ce83b70f5e20240fa87ab0e7e1a143d38ad90d4a34fc22b87a914c634e42418aa7085e0b543b28edb11fd027e22780bb037e027c17e880705aa067401482cd07761e9c3d587af005a2a0c56c873f101213e422b811902262ae402080eb0d8e26fc50989d31ad20c5425c80a2813f113c05d81bf065a067416983bb0f521eac3d6877b0e7e1d6408c8113007203ac04f826708de0b54023809909da0bc434d85e107ba381c145859b0c2a096c1b2817d075e0ae41578257121e241c3168914813f067405d809e837f113c1118faf05fa02ec0ce8807059a0eec3d5873f022603ac0df4223889e02ec0ce82d307761eac39f811301d6088c133846f05aa13b434d85e11c0e18541368b9919263164405426d837e23fa111c19d01761eac39f811301d61ebc404848306fe1e9c56c8457005a13b434d85e104462e6422d8edb04da3af41a3422381d6115c0ce81bf11fe088c1ac897312ca18b44b641bf9da60c92016c7af10120674195802c81472f5432b86251461027e3d5873f022603c43d78809090607d43d38ad908ae1ea45318029005a13b434d85e119e206fa04ec10b026a094c04e83f9013e028c19380bb05aa201c17ecb991d990b560ce806905aa239a051c685033a0b6c1dd87a70f562b6439f8bfb0d4e14e45538119022601a402380eb0146241c48a8f9d121d027e59b86c705fa13b434d85e109fa067416d846f0776381c3d387ab0f5e185439f88090aba14e4553809f0232044c034804701d6028c48a88ff121e241c25c84a687f304d4129810b013a13b427c84ef07f20ff4591868515461e9c3d487ab15b2298c39f84571a7e1a9469c842f8c2233ca1fecb370d8e0ff417ec55505f90ff62768b370d36178427e819d013e10bc1dd87a70f562b6439f837f02260ff4075845709de13e427e819d06b210ec0788209037e26f44db862d136510ee4908ded11b510be59b84fd05ae0ff616383a8813f0c9404f8d7507fa0b5c1dd87ab0e7e044c075834703a61fb21fec8d513b223ea1fccaa704a50ea672a88d485871eac3d7873f101230ac08c426785b611bc16140a397321e944c487fb0972128204fcb9917ca2d8204ec19d013e2a9c195826701460274600432b8a7a1b7458a880305bb298c5ef42c7973234445b0426785ba2a9c0ce8aa3005b157c0fa87a70f521eac56c8a630e7e099a014c02b005200b46f4409f833a0eec3d387a90f561ebc56c8a630e7e202436e855f058e027c5538118858f157c0fa8aa704cf0dfc22b811909162f7c13383c9058d0bc61af869b04b6375a176c3bd1532052a163c3f900d60bb2085c6e105e21c1c47a84fd026a031c45089f3033a18c4195885f10ae21743d8870514c620241dd811909161b742af85fb002e099c1fc847102161f6c16386fc865718c4178870711ea13f409a80c7114227044f9819d07521ea43d587af14c61cfc404848b023207d436e855f013e099c19543a98e0e0bc409a8ac311e90cae1fc82ec862b35842ae86a708e21a0467287dc85e31c1c515870709390bb623887dd0fb6054c37e86810c390b962e1860519650b76367880c84a701945b44135800204d446686c70463000438388ce83e30e1c0f88326826b000403288b3118e04d427e88ad070e08c45878f368463000403288b3118e04d427e88ad070e094c46441b78412232a09ac065036e000446388b310c222ec45f82dd017604d445781f1115a065c118853b0a7a231471288bd165a2004406880315b21ec453183bb1c0a122c16d83d10f9507c61c38b991e6d04d616e81b7000223240008065116604d4192837303e22cda09ac001118e218445f820303f622c479b88ad032e08c42f88135117a231410688ca85bb00044648065000222cc16e814f115d0b76032800111661a2c1178253070e0dcc0e082a18d320012129c32b03f620520dbc6310dc101960328bc4831f180c34d410b8916157c08c809f04ce0fe4238804f0e1a1f7a048c1370bae094a035c6a5031e1a9a032c00100ca01ac46189ff141219e44ed89b511122a8c73987a70f5214ec56c8a5b151e1a941d08ca70ba610f43eb87d11c82024420f81e503da1bdc41e80bd1c1d024633c80250ef101ae03283a9012201ac0858a230cf2287c44988911372278c06682dd05ca24441788cdb0e9629a459b81df12de0c5449882ed08ce28741ea83b7076a) (ReplayFast.packedGroup 6 0x23da21dc6690a9e28b47d586770e7223dc1b88d2887ab0f5415088d706e23c321eac8ef12660a6c3f64253959a07c65488abe829300842a7814903e20f5445788fd10d2242448d8917122a133c30a86770b3617041f889e911f6001c59b825311aa0a6c3ec425381a6094a003c303000d094e33c85091eae243c42b8d2704a50f560a4802107aa234451d8a35099e0b5c3e08b37087602a450b443b92b602ec5c4881906762f4449d43d5829200841ea88cb113227ac4de89551462133c74188f1036610ec09280fd142110ee05d8c9317a224d419d8cd9166d0f560a480210516233444e89ef137e255c2678e8311e606cc1ea812501fa284a1eac89d137e27bc74188f30042153c05d8b7917a224dc19d8b37153a1e141ea879d1af10a2e30a8ae483e3244c5168a271ede052451482d70c2a1f0459b8953112a26ec4f38dc50bd624cc741828a829300840a4832903e22e4c101843b1236245c48a890711f60f442cf861505a6371221dc149065207c40fd8b791032324c214c679044d07c64898149145a3dbc19381f1144d05263348021029210a45c9831513ae274c48382d70b4218543e08b371b8a0a842f589268853244c51683af8cf2289c118ca29044f0b5c3cc41f194520b5c30a839b1b8a2cdc2f5836f1265052601083f5075e089c0a488af0fd2243a0a4c3f507e205243f48231142619a415482d703e1089e01083f5075e0fc421488af1236245406d822711a910a60108149099e19dc2cd8207085228ec51a82d7076a016c3d3442987ea0fc433482a901b610a411388f311ae10be1cd82a1166d089e33c8021157e211456c8025044d10a601084cf0cee166c1668429014623ca214c67907fb365c55f414991a2233446582d70b420e6c30a88b7029237121d7c3af07f3133c46443dd887e160a1e8c9170cf2244c2f588fb1b6a0a8446a8b371e222afa1dcc05102550a0e519859f05050ebe33b86d30b9d0d967508a3313a2133c198435d9d420c521aac4cf1c8d0c565198b9313a10aa601082a9062a1064195c4cf1cb50c5638d82fd899e396451342a980420aa417e84190623133c3648e4714690bf6154802114561b247508a3485530aa420c867907ea00842678e4707e228440548cbd01b614e44788c41183a2afa16acf2d06510aa6515802107ea133c33b86d31d42173a0f9c1f30fd90a0e3668a3884db0e0c2144253896e32f2120c8ef126607f40c642318042133c3648b29142d089e36984cf15b2310429c8cbd142507c633c802510b61d6430a8021099e19dc2cd8ae90c8617ac2308857151e217c3d886790042133c34e83b10d260ee42768509030e3dfc0f880a90fd203f42a380db068a235c15c82a1075907c64758ddb125d06fe1128e59096a2c6a0bec5b91cb20d74564415989ea1a4a0a4c2a10bd622c2051c5eb1c25027e1008c0e81030204048c1fd1dc102060df88fa80d73b94488402d83321c52010cd7f00421a741d8847f04a5008603580210102089c38380a3004200b42c1891881030ec434e800116a2008601081df064a00840ef806b02922cdc01683b10d3a00040ac8091013e11fc0404091813e1a144e189f7123605f44bc83090482285c71289d715460aa43d384ef15061e7456c801303720d4c35280ef012105f619480bb10322a8c5d787ab01d61cfc592415991a222bc0f888ad187a065c27e87af118a202471286c719de22f2016c149005a05f2040c38703820202016c06b0042077c1d8869d000211fc192832901762a8c16a802d09da01fc0ac81c082fb0524035802103be0ec434e800108fe2344192838703821a6403f414980d600840ef83b10d3a000473a832511a20dc404f88f6821720246b0406b80d61a741d8847f00ca19e4000817c80d7042c03583b10d3a08c2035c679152e13ec345802103be1a741d8800110c222ec65388c5108a052456c88bd065202ec1368b37188213ec653884515b219e4352853b109e2024235884b00761e745f0848b0cb20f440dc806b0c4a0a9c2eb87ce84db13ec65388510ea21ec40ef8329064a02ec1b78371116222b40cb814d05060ee2010c69d076211fc010826c85531a1455187a715b21a94306819d0f5e20240fa86a71a7e1e74541809f13ee270c452855f08d6118c0168625017e28d417f897906121084154868685e30dc478142af87062a3419242a39dfa29f2150c36f15cd088e0158eb8837f07dc3ec41498972309a09ac325013b080c7a2402189f619e434e83b108fe04d4032809d037e00040858861044622fc34988c5108a2144425884f1c4a2b643d8803b1012008445e86a50bf60ed46f088b50c1a0a8c17f88cb0c3605247738b08852323bc7d8893285173ec4477426d813a34b2120cd99159634fa05bc0cb016d088e00088af013a01940df800111a213ec11988ad048208cc11188ac848323441c18ca71b2e22c2111c325064e3cdc0fd88c8837f00044ad867902fb2a5c4594135800202745a88227021719e454b409d800204d4129809d02fa06fc0a181c1021609040c883b70f4e2b643ce8a83044625bc11786c7143e3b941b9898b0d0a0c242108d9903722fec69c83530d4e097c099821b0a7e1f1c3b3424197ca24c2111cbe5007e1b1c4988a1d143e0b4c3e08b3706e63b92085c1430216039419341bf813a06fc129418f8a5e))) (q (q (ReplayFast.packedGroup 6 0x34c2b2ca4507a31e9c3d48ad914b60c6c32b83d089c3150c2b242e382fe02bc2ba866d0d3a246449c82d7076a1ea452d84e112b2034c18d8a2b0efa159c1714575815e15d43368d191ce915d6057866d123225640698bd08abb02bc33688ce8aa7030c2a3c307063514fe515881f0d3514be2d0871a8a53178431f451d8322031c08944a784ee1a0c29f441f85be02521e8c0250e350cfe19f866c86cb24e44248b76867f31a452742b18d4a18dc1da428b85a60f42136c8f504da2562104c02105520d920f0c34118290666676841e82ff1a7405783b10db50456148898c815f008436980210d920a2c10481e1094e02bc066828b041219e408a8c95060229a441f878514be00ac56c85290f56212c6a2817f18a104560578679094e041c145811500422f740df89d113d622644de8a3105622b043d488570a0a13d41db86a50316066466740af894e0a2c10483b10ace28d45188955056a0cfc49a8ec10bd602ba287c1070b8606fc2698f1889f319e401286ff14d10a2e01086d300421b2408a820900420a2c25a8e5a85170a2c25344e38b860804784428b942e223450989df136e19e414544a7822a08242e18021094e134e25a8676894f0454104802106562312104c0210d920822238c7c1166d0bf60c880c71309082601086d3041109a62388a68841328a41048115004209a459b8685145a22544dd895306060bf46748cdb031606643c28a5f0f3a2b6442583530d4a310426e899685fb279c44a854f1192001c17e426984120454010834d145a22544dd89e712a6129c08380cd04d2289c0df897114d2297c3d5884b02fd09a606686790c2a009442f88570f622a3c7ab83b504d20eda253c67913ce225408a80210a9e23242678e59144e009442f88570f621e6c54783b5076e2afc16d82cb034605ac6b7897107f32dd4507402d831600b2120c301168108265148241022a0fe459b8a2d1172279c4dd889504122fea1fcc3b11a2228b44998ebf07a1090608a802107f22cdc51481150042090417e88c8848304545fd8857151e28b44648ef317b609021fccbdd1a220fe472c8a29144e129c4e740af815e28d2253c6150b3e28b44f48932822b0084364811489433d9c477449d944e0e6c51444839c8a25c223ec937073624d223dc8f3073623c2239c8c11585118e16b8462836f23340db88b488e33ddc3c2446b859a33b40a4c1490f55045608a86d3004105b60b681a288cf062c6b3446594760b5c2b38d2b13ae3dac02584639cc6052639f876b165504560a48d1f0229116e1aa8a2c829304540a48c8c885f06440768da8829304540a48c9887fb0d440e7821a829304540a4856713cd05260a48679022a0ff40668ae5196a18443d48a5b151e3d5c5a0874b1aee13d418385671376225460143fd8292045433c825305ae0ed43d48a8f1de6159c4a98933050323bc1c18f450649052608a8021029222fc1aa89e68293045464c8115190a0b5c33c8021076a1e9c3d48ad914b62a3c3528ef3157e35dc3498e330c3213d42b3889511de26ec49987d70fa20ff42178b37029225c4534828114d5052601084cf1dfa0522217ccdf18c905266ee89bb112a19e438e8d47141e052405d80a887fb0d544a988ef1bb624ca134cd7709ea0b2c0c58e7105b61c545ac82d31a92054c42288510bb21e3c134830516810f4e011883c85170094104c85f10ae1ec4547817f8cf235dc1da888b076e1a4c71982db0316399a0a4c3bd14e21ea40f5817e822b04540a4891b147628d410489788293045433c814911fe21a44828909122e2454012885f10ae1ec43c7879b151e3bcc55f88d5051623f45358839076e29a4098c16b02610a2e47d8383031b02041924149822a05240c689ef1ef5063633c82d7051625cc44c89eb137a25541808e4b196a2b9405788510f5218442f4869314b613d4535831b05021f420a4c14913de26fc51889750422063415a88f3145210fc59b84211d3a0c243c98a830a0a13d43c08a8f0f4e33b433c83511f660e820c6c21113de227433c80210a9e23340c68b370ed2108474e8a830a121e9c1e9418d9d2a063447983fd126d0f4e6ac83b702da370a0c6c36f1ae5052633c82d7029206344658253144e0cfc49a83d18bd602ba19fc8f1070633dc649418d85ae19e41da80af144e1ea42f58a8f126a2afc101818d11e1052610485a10c2a27a4490842f12e104560108149022a21a448289091236245c48a8679067e23f44898b93120e0ac442b802485632b0428280cd05620f4c14d433f922e185433c802107a21a444228ad917f62cdc4898b930542241c47d859f13d104560a48021022a22644f589bd146a28c433c8253047625540668a27172627445d28ac103d614142ba829b951e38cc0bf423b91e207ec1c1893519da2a4477941fb864a324c0fd8a26822b0524010833f147622744f789bf08b6255c5148b9313a6045459b823b19b5045656084f50a0a012c4f7889d137e3a0c47980cd0cf22f4449b829b169603ac08a87350e6e2b6454783a11b16107a22dc2b511e61a2449b82cd19da28a43d58b930e7e1dac4e985a71a5d0ad60c882b4887f0dc421dccf716f10cfe0a480210a9e0b5c30a87c1166e0a2c21d895b019a28b45c989d7009610fc0a18bd112762f0c5a580eb022a1cd439b8ad914c60cfc012443f9b1e) (ReplayFast.packedGroup 6 0x2454513850f0dbd019e318817f0d3a3bf4327800700ce034407a820d027a238c4eb82af0516249a09ec0070b5a012c23140f5942e23ac14582af125d034631883b104a6119436f4081820e08e43fd4067800e18c40bf86630c9e1a741cb82530475001e003803d0cc6199432e80f500ce256449f895510f6014a033c0f5000e1974332869d00ce2e5462f8977097a1c8a033c0f5000e1974331813d000e03d434e80d10cba198c612808105ae019a068c0f5000e19743328663007a1a74068895912ee05ac0ca40d181ea001c32e86650cc600f432780d112b624fc4aa8053034603f425e82d71d3602a429788d90f0e2afa068c0f5000e1994318869d076203445ca817d12e1034607a80070cc618c434e80d102ed03d611e800681e728cc4e289768103309403382d3010224d40e788fa80cf1b241d880f301ea019c07e84bd163219dc2528581146e05b2033ca11141a086c68d8066843713f40cb899e84132bdc59641cf857a39620d1c03d12b223f44aa8c5500a50656318813d02ef0ec4750817682fb0d5436f41778b762c6407e87e9097a0ae433b83ad0dbe05dc25b816d881604a20b5c0d1027b28544e28a3281a33a5406880f591d621ec47840d19d42194432783970b76142455f84bd109602a401d8b5e814305f436f4067942a2e2c4e540078c6205fc033816b027a001c3d387a915061e7456c8a5b014219b419f859d01a23282050c0af119e23d448c8235043a2562003c13d02d6019c00380210a9e18c40bf80af0d52149c52281950aba06cc050816d097e068c1b28301166e1a140e7888b01ea217c3c287a3046d073e34282b0834718c40bf816b015e00842a7800700ce04f42ad80a081eb2b6422b8a8306660ed41db82db01ea068a0b6c0af0c6205fc010854f000e019c0b5813d067e02863548a45032a08241db83b5111602840b6419587120ed41db8929124621b449082db05960c2434281a305520d3209ec16b00ce001c318817f015e00843378977119e23d40d9852706f208246ca8939148a1ea452d830106f204f418d416b8f120d7207ac16b1a8e195c19b40678cde019a068c3090d0a004c69c80d11a961d9c37a8353017203d2068c3090d0a0ff42104067858e001c0578977166e22844e089f306121a141ae826d0f4e1ea4541879d15b20ab4210801306a20d4c69c8bfb0d4a073c05c85d70266086c3b0876316b21b9c0a9819504d6019c28380d1029909b61ae80af0c6205fc52383b5076e09b44ac838504110d76057800705c70b8c4bb42c78cde0b1a19fc0070c620cfa163c2c70f52296c00380af12ee3c4c057800712ee18c40bf895906e60824171ce450e350b1e16383b5076e1764136c18905960b6c06980070042153c0578977114227cc534871d0f0a1ffc56c826d0e350b1e318817f015e0ed416b82d30aea0824318817f05a615d417182c706ca156a171c63102fe0b4c16b82c111fa23ec301891284db18542538024841324642c18958800f157400382e304121e9c3d4879d15b2296c136866f043b154c0578b37114227043428303153a29b4353835106a603540e6821c84db18c40bf80af0cde23d40798958841318c41368a4505c6157410480070042153c05783b1076a0b0416d82cb02da0d7405780210a9e001c171826d076a0b6c165866d02d90d3622b892310da0d320b6c3b7166e22844f9816c84db0824003855d0c6205fc05783b505820b4c13686a90ab603cc2ce8b810b790d36342862084db09b449c42e38aba001c318817f015e0084337868b11ea03cc0d9852706f225642ea89390aca04f605d813d0a7d0826337820882db068c0b6868506061a9c154ccd702d1082610480070aba00842a7863102fe02bc59b8919114227044f988f50d0a03cc4ac8cb51dea0c0c3d387a903c607ac3ce8ad914b60d4c3538553043b05c43a44209800e1574318817f015e008410e8595069a1a2c48c88a1138227cc47a80f30a4e0de451589590bea17540c7893913ea135c7d140078aba18c405782e30552001c3d387a915b2296c3378b3717f608246568958800f1574154863107620ed416082d3000e156c1aec59b0b3a16a42de85b103fe09642b380571915001e318817f05c60ed416982a90042153c0578b37114227cc49c8be512b2001c38d42a999520aa2040c081169d0aa631882e3015e2cdc48c82d7076a1ea452d8cad0c620b8c59b8685044e157401080af12b20aa41ae8a2a8c431a9c0b6c3b7076a02840b6455d815e233c5f6855c84cf080c589419f833e099a30ec6650ed10b0e01e8f768337066c161460386ee302a2fec03d1e5517ee1a087d280b7198c02d4155895e05521c7c22f071d05f6369817c823f003408f40a78712029a266c4ad0999176601e866e8b9300f441c45ab807a318a25bc4b7195d14be06d8b6c87c70fd47c0424588920f8a10ec2e302fe02bc2ae866d065a1a2c4e088a1123223d407989590baa24e416b83b50f52296c2a987ab0ed6079c5e88a530e3e091406a83050c2a08721b2c59d13e10b8e171817f015e14bc2d5866f06c916f62cd8a4b18762ed22d8c2c11d8230ec49345ab815e2fb4467452f815e14bc2cac5ab17ed14be297891885c705fc2ae82e3015e19b41b2459180a2093a2bac3731c350d962ba858312b2034c2b283648aeb0dcc1bb89591272)) (q (ReplayFast.packedGroup 6 0x63e091816f01be1a2c34e83b10da6063c0ca817d05a906563698a2901be13245138d2b051624cc1338328831f048c0b780df099203d40c7819512ea068c70e89368347084416683b50f4e1eac541876b0652109c0ef80eb193a090a0cac6791c8a0b5c2d08ae91c3a3aa20c7c0f5090628a20b7c31300ce048c07a869d076225ac3328001031e05bc486418f92d61a741d886650002063c50183551401063e4b5869d076219940008e4502ff1b4c502412381ea0c4c03388c3119e04f4091816d82da22ba091cbeb0d3a315c2bf81b7027a15fc71c83f11c1a231207ac31300ce03d4091817f140e2464716812682ff0c4c033812301ea05fc264857b024e244a0bfc69d076224340e78a030cc600040b7c32b1401048e07a831300ce230c46788af024605b672d88c8824712bc5d4881481eb0c4c033816d027e05b407a831300ce05bc091817f09922b8a0bfca0310f627f2091c31300ce03d40b6816f141228d406f8af5099215ec091416f8d3a0ec433180010d9228242bd8a2c82db0c4c03380f51186233c4688beb080a1b244638efd05ae04f40a388ad032e2adc56a88b6827b12bc46240f5845e0c4c03383b10d1605b407a813f0d3a1b4c001813d1d1a199a07ac68b0d3a0ec436f816d01ea1a2c18980670d3a0ec40b7817f140e037c640417f82fa15ec501416f82da03d418980671456133c0b780df144e05de6958b1282df3a84501416d81ea2faa0b5c43d1b5903d618980670d3a0ec43318b57000203d4369813f940e037c63e832881eb2d5c18980671dfa03d453e831300ce2d5c07a813f02d62cdc1cd893717660ca20b5c93306de0c9a09fc0d1145103d606f80f38ffa15ac50040d1859a168405140a18b46273a033c0d10cc6199403388cf01e62852033c0d10cca198c003869d00ce028436380f480cf03443318007027e22cc4ab805300ce255209fc0d10cca198c003869d014203d409e85b30da619dc09f84bd132504fe328864f11a2231c27d8bb701760a8c464413d889616ec25e86770b8e267207ac8cd142621ec51840d1815e341a050cc5712ee2e5462f897500cf12f470f4021942e03f446840078e0e008401e80af00ce001c59b88a113e6336c674868509120c0c3c2819103161e7456c81b906a634e435286a709ba00b430887408043008405080b9967e27c2050c02112b2034405740678e0e019c01e802101a1019e0338021000e02bc4ac88f5019a36542b2893880cf1c1c033409382de02e4111406780ce001c0638021012600f405783d11586001a049c959015e198c332893f007e2552033c02100ce176465188fc80cf0084033800701261ea452d8a630142001c01080c712b2246418d8a2b0cae159c1138a32814302bc328803d0fc61b244a84093800e00840c88631012602bc01e8f830779024e5668918810306445668d6b077900863838021014203d4240402180ce028407a808111ea25dc33280210a4e28cc3188093166e2fec42f87b1148e28ac1c38b488127019c05080f512ee1994010808111ea149c1c38a330c2a04f434d85e10b0a0b4c049885f10b61ec43ac83bb0c7e19040c3828308c2275451584b309c2207a049c8f50c2a09dc29c8a2b0126207a040c0a101ea28cc0038081166e2fec07bcac51585020605080f512ee02040338373000e031c0c88a330c2a199401089f313822284033813f05b60b2c169893901ee217c42b885b0e0a298c3ab851d023203c4077871502d61c2400b8411091505ae51989c111420a0c0218425156903de30a86650042153c003802504ee195c341816b01e203da0b5cb0b0a3904fe00380c70322185433280210a9e0bf41dd80f10f4e1ea456c8a63004a09dc32a86810d06355421b8b04827b028450a80f58102019c00380af0ca2199447f8edb1da21b240c88965027a25ba050c0070142019c0408919020e11fc1ee8cb08143020403380070c621a7405786510cc61b2405080f5070e0c9404f813f122616e41128e591a022b2209fc9151732324a07ac96901ea083401f89071222235409ec469171e1f8a07ac969122a28744788be51c4a13f449a85f113a10286624890e81031c1c040869d01ea008433280a081eb020403380f50cca1b244bb40f5810202bc171408181ea1974040888081eb318c07a8081090103d604082d7146611c40408a330042019c003837302d603d41ce8a2b027a23d4293869b103e150c049413d86e6168430a88a3028604f434d85230a2a27d409f8279001d03d60338373010203d20b5c081142903d676e812d1456019c00382d7146618542d080f511ea064409e80c70d3613b4176413d85ae178431f88350f622b3207ac5271dbe063c2fa89f481030cb400382d700ce1a7405786530c9e194433180f5166e05ac04086c9041a04f44e6819d1aca1e9c3d487af0f3a298c40487e303ea238c1c3832706a602ec43c898481031a740038067015e198c040816b8b761b2450e83590eb903d616b822f1cea113c0ef80bb01ea0204364820d0ace0b5c3188f6b02d627340ce8d65130a1eac075876b164e0d1a0b5c359143503d63648a1d033a26140758a8880cf18c40bf803d00ce034633189f080cf019c318883702fd02866348b9480cf18c40bf865d0cc61c6c318869d0762019c06880a119310346033863102fe198c003869d0762) (q (ReplayFast.packedGroup 6 0x2e540688917122a1854352885f0f620ed41db82d303220ea2068c4c101a228c44ba8a13032a10240c88e7a81a319e41138da4814706fc07f86d3014623f44ab85670cf2089c4aa40a38006130436986771c8e0a842cd80a301a2081c1a380eb03f6274c0db89370096064467682cd16861eac0ef873f1cc20ca20fdc679044e0a2c49a41cf8a7233d2051c0a3122d03461508003039e012c18a89d301a2249a0e7c2a1039e06dc49b8191059a2cca0e7c2d704921dac3d58acd07aa03440fd837111e1028e48a88fb05a6028a0dfc69d076206fc0e7803d00c9073e0df80ff0006041c34e83b10466170c11c894d13fe138c100819d0dbe081c11d8b37076e1e9c3d58a830e7e10844b58b3504420ca479c80bb0716073c08c423b820e08047554233837e03fc0018233166e08e44e4894d13fe24340ce83b70f4e1eac541873f1d3e02ec151896b06121f9c6a64239815e198c33c8a970a6d08ce11c89c9129a27fc4868aa30f561cfc74f80bb04663d6c47442398cf20ad454b822392a223b41b88cf7104106fe07f8003020e06fc36982370446243211bc007015e198c64742359c821d4c05e8cdc837f06fc36985c3044a134c4fe41bf8b861a740df84d30b7608c605789fc844b001c057866512e9088e33c8a05044e35320dbc957087e23ca0ccc94d00a602ba098c1311545049e0c880c51e3503fe516800301fe00f41898127020e1a741d88679141e12bc78f81991226396433b80790da6289c1f8859b145233d430a85390ac227a43518e791266217c05d80e3001e1e3c19d8c32833303fc0938003141e12bc4e7804b036e066450d41b781fe049c50784af13ce26ec44a8f1f01ea23bc0078afd01762f4449989b106762cdc369849c833300f40db410b8cf235144f1885d033a042a0a4c04b0e7e1e7c74f8aff07fd047e56c8a831aad03fe51681270006041c34e83b112a6225c50784af0292244c03c8e7d1cb21b4c2cd8599144e28a42528cf51cd603fc2b08493001e088c53b8221023e34441d6808908ed05260938a0f095e273c001869d009605244b88665033206dc50d41998cca273c001804b095e399436988ef14523dac0c88acd05ae1e9c3d58b43067a1cfc3b581df05160c241248933166e0cbc7308c288293273c02584af0762066433b8e650da6166c0a488ee84470ec44998ebf0145052651482d702922b3210ec2d7069e2cbc6b2421b895e0cec3e141f586e22e6a0e7c03917cd071673288d4836f06747398c451c5d06560ca8956833312bc0b6866707e1065673288f282fb0d1c10383b714f2091a0b6c4af1c3104fe4a888ed1b0a2e6a093c12702da280451680030c96286a093c6d3024d04f650080071451049e0b68663191e001c500406793fa001c509400380ce000c4c340f58cf200f4756885110be0e8434984f70d4a10f42e987d119a6297c3d58cb50331019e515800380061a741d880f5027a049c72d812700ce000c07a817d027e00f434e83b1000204f457a831106aa245444c89eb137a378c2768521194e3b5c478417d800603d40338127027e00f434e83b100021b2400180f500ce049c09f869d076204f40be819483471b4c51d4195807a1a741d8800115ea378c289851f031f15a44fc417d800603d40338127027e1a741d8813d02fa00f434e83b100022bd46f185130a3e242a0bec00301ea019c093813f007a1a741d88001027a1b4c57a84291bc605be44e89bf13de19e40b7417780b6211209fcb810d3a0ec409f800111fa05dc0bcc6d312ad05de2bf869d076204fc0008e45127e2e4c1f88e91129d049e00180f512a600f434e83b10002049c3648a2c82632d8c5354127800603d40338953007a1a741d880010cf2049c7c986d3112a26ec4f38a27145205dc4b884f9004a217c3d8878f0f360edc53581310b9105de01e869d07620fe40004127800603d40338953007a1a741d88001027a05dc513817912e2049c50741799256283a0bbc9130cf21b4c118416f89da14843498ed711e504fe331866500a62554495893e80cf03d409f806682db02bc500413f807a02bc34e83b100021b24504867914020cac1aa86d3121a280c1138a0480cf000c033894c827b12f42678053000103d600180f48247166470640f581ea048c0b641278cf2049c16184ed02f1049e33c803d1cf202ec13441239166048c468803d015e230c4648d0911921b1c46686c9118e2e1401e80af11860b5c30a8bf91bee049a091c0f51166321443088bb117e048c4638eeb115a00f405788c3119204f445e8f530a56146c335413d91920fd41f88fb71189048e46485670da6048c46641279ea622f2091c429119503d6459803d015e04f4461400382460c4c033813f024603d434e83b102de000c0938177000219945ca8f9311fd05de26480df0d92246c72d818e824f132434e83b10d16049c0ca8000824f13243698177024e245a0bbc6d30cf21a2c264869d076205dc0be8e5b122a397406f8e1d092e23ec2768e3c82ef05dc26480df031f125c7b68563025505de0c780df099205dc48a418f8da6037c33c84c9004a244c42b8a8f092e13b434b8c6d16de24ca001c12302de03d434e83b1045e063c0d1800318be13940e241a38da61b244bc8a3b1c8a116c51a418f845e048c0b784c901ea1a741d8868b031e000c0cac6671729) (ReplayFast.packedGroup 6 0x19e44da89db111200f4001823f10a2217c1d08ca71c6617a4051850d09b21a9a051ce33159a13dc3d480d10fa101e63648079014605e40118bdd004601e40518953032a18c447e895b0cf2000c46c8acd0f4e2b642b38f70832b14847a940a380462e4c3698a29032a028c59b80230996073a0fdc7a715b22fec51341cf839e07e6499838311dd07d646a838311f5073e011800315861e9c56c8bfb014a289a0cac0a30046132c1d8827f1cca0e2a051c37111de0dbc001819112661b4c51482d3077a1ea45478ef3145901e6364802300f22e4c00186d30146065450488e9140a0e0c145892c832b1b4c11b40a394020ad4051415582aa23641ba891e82ab0dc41b788d680f325340038178804701e40118986828b1cec22140799456008e03c8023028a0654364869d02a9068e4b7812711d906560a2802300f2000c50781f9032a2cdc3638a130ace28345088d0d154506562e185670cee1b1c0ca83b1139628345098a111d8e0674234859f0c2a3e220cac2e5091a345a0bec12711d505b62348e0a828b01e40ca802300f205b43648201028a1b1c73a8b3702fa27fc5028d4d03461734474416d804601e4363816c83470e1c2f9417d8762001c05782250cc628c417f8b6b1c4e31620b6ca01000e02bc1128663007e28c20a2c079023f1b1c03340238046047c03c81450292042c48641458046047c085814482d7391c1f84145823e01e40a281a2827b001c09e80ae828b01e4363800300f2047c364814502d628144ff82d70b5a11a40ce8f890c2a35320b5c007085e23cc1c3843a823f047c4894149800e201a08fc0790d8e047a0a3c94d007a07d209ec03d19f1047e001802300f207e40b58b37023e28a409e89cf095e05f460380bb1552286a08fcf6b0d3a04f42578147029227344e988e30b9a30f44e887a702da2594332811e82db12bc0b6858d0ced0526257814712d2012c0e78a1f11e630f471787ab01d632dc0a441cf809612bc0a38969020e0b5c1dd87ab0e7e1dac50d821d1b6e0f9c735416b83f604f4257816b139e30140bec96905ae0eec3d7880902fa087470883e7039d05f60be895083f704f42578f1f15a907e63648078828b272400389d2804701e4001890f028a1b243638a131396008c4a741458d8e284c4e586c900ce16b43c5814480470b5c2d6804b136e2234506819d08d208745988aa916863e2401180bd03c618543df41f58d3a01944a64145809625a40fa8b430776308c3d387ab0f5e2b6439f876b1012115c08c8db70492007c4db8a1312da0fdc2368713141a23ac0a2855e83eb0b5c50941c598be08c20dfc3251dfa2c3458d41a3834600f43318b80834702bc34e83b1034625320dbc0c51565065634e83b1032a00f40d1c6c900c906564a6800719f105ae78f852d18c20de4007869b02d6124a0bec2d712d20ef43d588ef0e7e286c0628e9e82d715c4223415b895204fe56884ea826317bc2f387d681ff13d423c8bb680f301e44c380791455034652d823480f301e407f80d10ace1a741cb80af1412042e257864681a301e450b40a3800e068a03cc0ff000606fc05180d1020e01e407a83b100f2170c34e8c5f021628340ce8131129e080436f83290176124432482590072046439f8f9e8263067434e8c5f0cf22a8c4b689b7111a1e9c3d483010262385c2fe8ad9151e383c00f81cb0d4a02f453785d31c9901e6083869d076201e478e40d1814606fc07f8003020e056c0688b37027e03d40be413f8c8e04fa07bc0f7060600f433c87a71a8605aa068c10701a2290407aca3d1cd503463238567121e03d40ca819d01a2253c0fa88ea832b088c0c880d082b706fc0ad80fe82fb243c2b38a0d15461e9c541896d103a284209fc90f0ace03d409f819d15461eac39f8a111396253c74f85a7009602ec717832901d6077c0be413f81ea27344a88a1d0096169c0ca846b027d065602581911c5e03ac1a2834705720e4a0adc4af148103d601e810b0cf228345518a11136e22343d387a915b2296c54786a5046a186c72640d1876e1e9c3d487ab0f5e2a3c39f876b10120dfc07a80d1122103d633c869d0b762b643528c410a0626dc34b855f1422272c2e98eef0eed03464e6895100960a846de8db6814703fc0df80d1014606fc07f8003032a2cdc2b380f481ef06440628cfe81eb130436983f101ee245c4f789bf113a25ec23e816f01ea11ec0b583b5058232ec3818e791e3e003c5cf81f90dd609d42fb815b052d05ae181803d0cf21e9c3d4879d15b2296c547835318822a741d08bd702e2137405e816a81ef0c0c01e867901ee050c0db8915137a226465a8c650f4e1ea40f181eb0f3a2b6452d835318822a740b884dd017a0eaa0dbc3030cf22fec42f8fa910ad06560df80ff0146159c26086d307e206dc48b816f032a284a0dbc3f10006130414580f70a4206547458679044e243a07bc0f7122a27ac4de889901ea23c207bc679044e009407b88d4832b1c0c2b48b9e814706fc07f80a301a3130472d40a3837e130407f800301462cdc06881b711fa1b4c723819512a906de2608679036e1b4c48b8bf3004a217c3d88ac3038906de2b384c107e21b4c0ca897314620b5c1da87a71506004c07584a5189d06561cd83f112ea084430e81cf197503464c180fe814706fc07f800301461b4c2b386790d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x151436089750ce616a45278ac712c9001e036867f152e01644f989c1114223d44bb8a151442209418485450f9a24e403a80f70f3a0d4c0968eff000d03de3d38845076a357c0e240758cfe149403a80f70d2217845158203053a2dfc160825b076a33ec1a840f7908a21443ce87b106a62a941db406d966e03dc0368149947e10744bc406d80da05240df89768293052405181fb883a2882051c059014501b635486c100da25dc4ba8f5102070b4c2f583b502061ea2036c41d0a9e016445189f3138222844128219012e161416985eb076a1e9c3d48a830ef62a3c7b0807f011e38cc34887d70cae1c4419b833500da03c47df41bf83ba25ba051c19d09f62a5c1db86570c9e19f43d387a90f5e2a0c0518809066e1fe473680f10a8103de35480f712f225b44bb81bf03bb2a5c327866e837f0d7c4b7880b04e603fc49040f786c204ec1af80f7062e10745bb40f780b203dc1db83b5033a10740df41c5811e01fc6a441bf92720b4c41240f780b21e9c3d487af15061dec5478809083a28fc4f989c11272034403f8e7702a61f5c3fa871101ee13ec73686ad05ea15046d0833681ef228c12d80f7104a0adc16985eb012a025c03641b7947e2f6451041998322031c0a540479c22011c42a854082ff3a1469141798cd215a418e4005838214cc002416f9442328c488415989fa052a0a4c41d13e5047e425807f114227cc3d5884b023d051e4ac8e3b144104f63d5884b027905063588a310282189c28b85250bfd05065188b6b0c52245c0d4838e827b01fc08fce33011e2c1c6a48d50815b19fc131825f1cd202b2039c52500e60502081ca8f1ec219ba07fc35f04fe151407f86b081a3141406840ff83ba09ea036c28d0512006c03640f79442330450a40d18bde1a5a03dc509055a052c096807b015f3d8c49840ad81fe10dc58340a596ba0a02051ca8f00fe298c349869718e635c433d84390de1023e2828e4e80ff19f40ac407987a61d2a033c5710859019603080d503da0c82030c06114dd0166383800280470b5c169891917ca24e2003cbab16ed000e0038003130d001e51580038006001c712802280a70cec59b4007800e008c26283310005001e34e81c5000600fc34e85bb015e008c0018e3713f9000e00380670046014c36384c500ca01640018f9500f2244448a8917033a023c32380230006041c03f8b371a622fea047c41b064901e6003806700461314323800300ca008c02980670d8e001c2628059020e01e450d807f166e28a416b81fb1ac901fe78f807f0a5a1db434d800f0bb60cec305407f80fe15cc0ee80e31bfa162a03fc42b0bbe162a03cc059000e019c01184c51e3e2c42033c9930046001c001810707e6283c26280d0800f008c03380530d8e2d6c1068a01000e02bc3318a3080cf047c02940658d92014e032802300a62d6c51640658d3a008c02984b902fe008c02984b9014a008c3698b93075e244a029c003020e008c03c805300ca283c262807e80a7014c0118003020e019c2658a2d00ff17041ef821d0159014e03f85670da601e402980af12a6244c514854f000626ec4f38895047e214442f83a11c66329c2f480a31b3e143203fc0670046132c001810707e6034450740678da6019a03cc3b10d3a008c03f84c5184e01e42b38a2500f3000c083802300b201e4369807f098a0fcc04780d18b820f7c056408f922628a42418a2680f30c946958b1b00f2250203fc69d038a01640018107037d01e658d808f0572040c1a24059804601fc25c83310046016403c83b102de04f40a381490046016403f816f076201e425c813d028e1b1c07b800301a22cdc3428a2915461e9c56c8bfb02f200f43538539093e0fb451341799f2a2552068c003033a254c068891281ef008c02c816f027a01e407b814913fd05be02c8373166e01e4001838712d20e14011807f097219dc2e085c70b6e127447d891705c2245203fc02300fe016419886c7098a019a03fc059004601fc50781498d323d4a068c37706f233f40688937036e23ca03fc05900f2052403f80658d3a0ec40298065033101fe03c8a0d0006041c02c868b07620dcc1c381c1154601fc3d489fd11d613b453180af018e1c3a0a4c14912190166011805902de38dc112416f804601642e58bcf02dd03de03c8a1a80b303dc0118179044628ec1128b5b004613142e08003020e0162112c07900461a741d88a09142e02bc25c8667072d088e011817916b605bc0bc80790046000c083869d076213142e086df00b3016410ec56707e501661ef85bf082a11d402c416f82f2008c5ad8079000605bc4fe41cf8e7e0dfa0cace97018a330a0bfc3b1184d05e6011869d00f20ec436f85c7179e01e4011869d07621b7c2e38677004612e450b8079000628040b7c0af0c96283207bc0790d3a0ec43cb40798d9201e2068c2d7094101e60118bdd01a201e401186d301ee05e451d891702de312c5094179804603dc2e080d100f205e448d819505ae008c1ef800311ee159c5668f67146a1eb40ef86150b421d64294857c82f3034401180f7152a21144288ad9047e19e40128bf281ef1b4c5148079145a000c0bc8b37122632d44f380f682f3244c4dd889513ce08fc42883a11de617a449980a306ea23ba068c079007a02bc504817f00f200f4057854f004603445ee890c81a3) (ReplayFast.packedGroup 6 0x298c05b873f101228e403a81c11442024c28e811915c2140427e819b02b203ac0b980390a7207640a68b2d0abe122c5ef812d09ba256402f801113aa11841e7802318b2013c1cf8c47166e02c417c827f00de0c3c03c8350809f0d2c35885970b1e104a011ca39004611841db87a9055a0534008805f00721eb43ac87ab0ed61e9c545879d138227cc45188a1076228cc027822f0b421ecc319807b073e311c59b80b105f209fc037820b061e3cc40e6835080f70d2c3588edd040e0aec59b858904560724097404f809e1c2c3db83d680eb031c0c883b70f5202dc51c8a8f003a01642a786b7147e14245ed86971eae2cdc2f58959073e01ea00ec0c7032201641db87a90f561ebc1568a630e7e202405b8a3900ea1adc510851d15c2140427e815902e60534596848b09ba150400e80a4816f1ad436081b6815f023c0c88a23076e02b64ae866e814b27ec3fb40939442031c0db87a91879023e0c8866f0c9e00b203cc4851e9e11e47cd826480eb064403a866f0c9e1984016897880eb06444bb89f3138228fc28483b7005a1e9c3d486570c9e19ec33e867f15060ab454783370332023c07880ef1b5604e2022c3f100f100b60f883b6800f001c03a86b30d6e024c0168045154602943d5402d819a0c4c0568aa30f52313452d802c815b07ec4b740a3833a028a049c03d0126336c52f87ab15462862049cad31315020e180830312bd01d600380750d661ad404140798a92056a03ac6a9000e0e1c03c809300ea3bf43398ad70b2901d635a838700ea3a146474093800e024c59f841d192d024e35a841d12e901e600386b31456001c359898680db2e643f64007800e01b44ad8079144606740498979076e33a43d58b37014b1cfc31780eb1811028e62683b681273e14511407992b6176435e8a3e80db001c23f810700da028c71d80cd1372278c448809305de01e43d48a5b14c62a3c3a58b41011e1964557829a80f338ec44889e313720edc1da818b059604f42338a5f00762d0432c80791501024e04986bb028d028e049814708fe041c4a4894512a2067427d8a97076e19ec33e87a90f5e2a3c5ec8c7310121a5c06584390abe13a43da86bb1aba0bba049c1dd0bb22542036c0070d7a1b0404185d900d9020e4ac80b912ad01b647a8a39114227044f980cd0a9e016403687a914b62a3c3a58cdb011e2cdc14d81ed1b2a02ba036c9c1076e0ed4522818b059624e408f8a5f19b60a12022c5d9144100b64ac824112ed001e003802d11ee01142ee893b00da1af451182cd033a0ecc3d5876b0e7e36dc02589d7145a2d6c50b406d805a0114003810712363b64035ca2d1d4e138a022c02d1386229400389790d7a288c0ce806b00da28ec1db87a70f562a0c545876b1a460b5c02c82110b421f9c2138a5516660c3418580f10c1e185c022808280db1aec003406b805a001c47b86bd1446067402c891b05e21aec4ca8a3b076e1e9c3d587af15061cfc4048a171c4a275c59684ef1a3e38444bc8309138627dc4528a351f86366419a8541042a085c3fa80471cd20462016c007062601ac016806d0d7a23b44b486bb09f62a5c1db88f30cfe1ea416b8b3717b2372405d85eb02aa0c9a036c6bd0d7601b459b867f152e36c40a08a1e80db3bf41cf837106be0754192402d800e00b447288db0d7a01b2016c06b000e00b435d809312ea25bc69d82d7033a13ec59b83b51b920dc43d485eb17b2248405d80a4812701cc62d822f1372278c4488a1f1efa28741da85a104221e9c3d487ab15062a3c3b587e71c66023c03f828f061a0c2c53040738146114422a8e0a80d7001c03588d50d7623cc12686bd11da25a427d8121165901b605188ec80d7001c0358371166e19fc54b86bb005a36143e68a1e80d700b4035819d076e1ea45538bd8805b1af4003c00700da00b451f817f000e01b4016891b11ee28fc1b88995070624ec0398a3b167e348a039c8a71df2285c2ab8087012e0b9c3608a23033a27dc19683b70f4e1eac3ce873f0cde194c327865f06a20d4c51a825d01262aec52b402d8d5203fc0168ca307060dc40ee80731b0a1b046c3407399460774196847f020e0b3467687a70f521eac3ce8a8f0e7e01fc73b80d10cde194c327869309da0e3c0c3837f016e02b41a8835304be21e44c280bf00e627bc4df8a6080e71b0403940ad93161b0407b402d87060dc407f80ad0292040c0168a1282930ec46c381f5167e19cc4998ef9126a166c1008430805b03dc33f8efd0206227448b89ef137e3be42ab8097005a1a446c08c6c815b03fc36081dd1afd00b633f884510a2212c3ce87b100760edc1da8d5f0cde0b143298651005a02b41a841418bd635ec67640ff91ea0dc459b867f152e28841c189390d8228e416985eb0f2101b60a4806d0d5205041c186c101fd05060ee8cca81ff1074490810312e903de4918103132101b647a8371070624e459b867f152e01643e68824800f001c51f817f1e06246a003c0071a0e0774036806b00e73a1462e406d8d5211fc08386c100da03dc651889f00e60d042a280f7194611fc08380ff1d0a050207fc0f7194603fc2aa40f780ea040c0c64073845e0e7c1d283a7188e06a41c780730a2e10b40bc867280e7108c0394075922e2e645bc406d9e3a284c651890e800f0524036867f152e001c20e896d12de)) (q (ReplayFast.packedGroup 6 0x17c0028a09145a170c73e8a1680bf140c00389210a06001c02f8503000e0014496819d0762041c71b8927174e2cb44238801101a2a2c3d889331aca138c2b3863b0c6a081c2c48ec0800f17ac003870080d7001447488f711ae17ac16987010f5a1d6471b88e308d21914477859f0d55018603986bd1201017e093891e8083341c7a086bb1b0100764ff84af1419005668386b31a0e00540028107003a23ec499892d0b8639f45d48b60803b341c020891b122600742f5804f8d76245a00ec005121a21a448289090d76245c35e89110e021ea4547869709da007447e80e1065215e424d40419a0e0054020804f0d7631b4516404f8ad61aec35e805f1c6e050c4108b790bd61c042f285ed13ee270c4eb87af1012013a02fc00500c22822020c0151a0e01e402f86bb1c6e023c0358a2901260fbc02085b91ded024e38087ad0eb20b4c73e859b0c8a11a44e7406b9a0e005403c808f033a38dc0838b9b076e1ea45478ee900d5023e00a8d0700f23e3402fc6bb0d7a38dc00283b1020e170c02f8e7d0ace2ea44108041833a023c50982d30e021eac3d687af0e7e1e7c3ac880906fe3584049801d13ae010451a409387960f244d98f2f1379023e4a3895712aa11a416987010b3e376203cc005141200546838061000a2802030c005136a22244ed869d07621aec5908a0500be00744a6405f8d76170c1008ef906523bec1108f38809f06740028e11165a136437887f10a210106234859f0c89008e3e8867d1c9900762f582d30e021d343d486570cfa296c547831b0192010200ac01d0d66007449c86b71442067400281430d163e844bb869d009e256451586b51472008c2fe80ef01e2285400a821508310056169819d000a281c4e088a1189627542f8816d002a1364086404f800a281c0a1868b1f4203841c3869b093615dc515401d803a3672020ce770d221a5c32b84ff0fa20c6c05e8060803b341c00e819d000a017c020892d1276247c18083b7005a1ea40758a5b151e24bc257804f0946390c3468074809f296c5478a691be61a5a020c01d1a0e017c696819d076e013c0208a0f0f522a3c73b87a715060ccc3d7880914b612bc4a983010b9229ac72180eb01de07940f689bb13ce19f42518a610a7210ca020c10b033a0edc3d38a8306661aec4a789df136e284c1698040809f06741db87a715060ccc3d48a5b000a276c4da894d0b9229ac02080f103ca0b44162804e80bf001402f892d011e24ca02fc005033a017c504891b01c21aec71b8a3b13ae17c42768f9680bf00140ce83b70f4e1ea45418a8f00f2017c59b867f011e1a4435d8c6c811f0384047890f095e39e424c851b09b5023e070814e80bf017c489809f088501e6083890d00be1aec59b8a05061217ac7b08a0113fa0cd47128078808306746b287a914b62a3c5358a691cee07940f680bd14de1bdc726867d0262298427f8dc8803b010400e807b011e1a747ae80930d7a24c2049c00500be1af44a88a93004629140848f8a803b288451f8939003a2cdc3e68622803b00144bb8a21003a24e450389190d3a05144ac80231049013e53581ed1c7d008e0118a4480830104027808f966e2a4c35e8a230f9a24c203cc20709c5013e0028a0712ee288400e8521005a25640708a150956125a020c041009e01e403dc6bd122101e634e800500be3d7403986bd1446254449885eb05a637241de84ed0f52296c53480bb1cf22832039c00500df1af44ff405f86e20c945cd869e809f2a4c020c91912ee0014510801d140e05144ac802d876e008e54285c8803b281c0758a1509562e0a008c5490945001602c8005145e001402c8d82800f2a4434b4005800e0644063804f00e6007402080110286016423f83b1020e00b401f86b31d9e0014011806f181100b602f8011005a013c00383f30d6613f40c880c7003a11fc0838739076e19dc3d487ab0f5e1354531873f1012122c08c8ef10abd00b60088059008200b435d8007007e013c0638191041a01ec00e86b31d9e008c1ac89d6805b00440038073005a017c03c84b909fa031c0c88ac3131e1eba03cc4fd018e06441db87a90f5e0764404875b12ad00b60208007018e06440a1847f020e017c03c802d01d603b45924079800e0644063807300be007427e801100b238943598ecf076e08244eb405f8022016400380c7032200745a240418082004400380c70322007402f406f81d60b5c17e404180820044039820d00dd01060038191018e010400e801100bf1acc50b4041809e004402086b300bd01d629c8074808301e4039804f0022001c3598191018e0074011897913ee270c5118a3b0b420b5c10884fd033e359417e8b331bce1e9c020830b1516294203dc9cd1222363c50f407980e60044712806e80eb2be41db406f809e004400380c70322016435983b7003a01bc51187af1d9e13f46d140738d760042037c9cd12ca01cc4eb405f943a25cc0398a34809f1af4008402d868a0d1c1d2822b03a604da011c91b003b14241db802d05ba1ea2008c007018e0644008808f0cde0edc328865f0cc21ea43d580ad14c61cfc243851d023219cc07583fb003a008c0578a1d115231640b740238d6e28d450b8e8713ad00764bc86b712dd0046003801d065a27044f988a31142031c0c881430762041c1db87a70f521eac3d7879d055a) (q (ReplayFast.packedGroup 6 0x34407788a3001a2ce400187e1113e031c0468085006a00c443f8885004e2bd412b82550d661ff417d81df03fa229c43980fb017103fe00680ef000600743f040f581de228c04280370062003414384c501e9032e07788a301961b5c43e40d18b86225a065c00d01de032c4514029801a03dc59c8037006600a41c88085011a022c0028b3d01de228c257888e8053003407780f71672000c3f088a301160214018803310c603fc06886bd025200a479b81c281a30344078889f001a03dc59c88730b6a3e3c06340ff81de228c25e888e81ef03bc45186bf084600dc019888f094a03bc451888f011600dc01984b5198903c631880ef1146003407888ab00063ad207ac7fd09a2001440a40f181de1aec45140ef883a031a071c89b01a3159c44b40cb80061af43f040c79dfa21da05ec03d0cd9002e342800a81731eac4258de1038a0ed205bc4fb17ad02ce0d88057097604aa058c3df093502be16b8ada815b12ec63b40ab95e22cb2052c4b1092d027e7018600805700ac61e4093844216445fe408f8072100a041c0bd0a8d01fe73b80d100fe1f42040c5031c7901ee25e84a480872de42b58a288017010c00f81b906a61a942eb81cd016a002a03cc043003e004c21081b90d4a02cc0e58b7a80eb0e14437406789260f6c033407380920b64124406f8d0a1a92035c0fd1811017e5318a8f19c501561a981710d4d013e27b83b5076e06246a440478006282c00288d280870d4415386a4807f12bc249402d9516071a015c7a9151e30bc3374029806619c2000c1bd0a9a000200ecd070d66001e5b3806f020e0074014802b005a2ea440c800704fe2cdc6838107175200fc0ce804313762a8c03581cf0f55010e71b81ff0b862ee4784403f9a0e1af4410402d80de00a401f8d068057010c014c01d000e09fc0148047166e00b4015896310ea25e403d896e8057285c015819d141900b635e8d06805700b401589b700d5011e023806f1a0e013c2608969003a00a402a88db12f225bc0628503155901560be801c809f007402380291a0e01bc00386bb0d7a013c506807900a9013e0d1805f11b60314027405f8c56031447540558c5625c2027c96903fe170c2b383f30346015431588db12f225d44b28503009d01561ef85c50afa103c02a8eec808f001c5d68029803a341c037869d000e09fc35d86bd00522cdc0418047033a12bc70780bb1cf213b402f8979005a03ac03a84a280bf2a6c5eb40118a9204fc0084047968a25bc4dc89e31122287c33f806b031601cc05d81091cf2172427686fa8053341c083806f0d7a1aec00e8007043625a40d1802900be011c0408a2c808f12bc73c84991606111429a85490022139c0238cf4810302ec5518aad0f52140c52d8a6911b5017e2e5821b0d7a12bc35d81ff0c0e3d4c29a8b031c1a00442738047808e0e8c08040299a0e0074083806f095e1aec35e80070436068c4b480f5005225e451d88f713ae0314534878d13c2202417b4029805225c402f8079818a23ba02fca690f1a278440482f7139d011e0408608805325d447980c50a063754534401d9a0e01bc083805f00de341c003801d011e253c05d8b6e803b341c037869d000e011c014801d1a0e001c0838d11129e0e8c25786af0202128a023c6bb0d7a38dc51d8a2313ae285c0b68e7d0a72166467a40299a0e01bc34e800700f2007659b808f0d7a253c35d8bc71c6e25a4014801d076e1ebc40488eb1426272c2818b2c803b001400e402992d219fc72d8e591f6a09f44b8830900520edc3d387ab0f5e2a0c3ce873f1012366419a835306a204646b088eb1426272c1528133008d023e08384af024639f203ccd0700de001c688894f1a2212bc35d86bd00f239e424c84451f722c0c29a85490c12139c67a808186ce164c138845e80f334440838fb901c501be0038005020e2434504807901762dbc4a68b01000a24340038b6f129a23a46648b371a0e00144da8889000e09fc037407b833a01aa037c06b033a01ba03cc005141201ec0038d07000a243403c89b5111209fc35e89ff033a01ac59b839f14ee1ff203dc0051412001c6838005121a01e44b58a6914be1eac551806e80f300144a68d11166e36fc47489fd0322001435d8a05136a22244ed86bd1c4a27fc4e48503165a203440187b10ea22a3c6af8695077901ce181867f153a01143c28a5f0f3a1eac4258353076a37e4348406b860619fc1db87a70f521e7452d835106a62a7453681cd016a03243714061818a29a2020c0ab083e094200acc31152230f2003c0151a0e1acc35e86bb0082235447d891b1222001c48b404f965a3d5c40140419a0e0104083804f00bf3c7401fc03f1c6e0fc42578cf51e3e1abc63d404f9a0e1acc00a800511d224b4683869d14121aec5908a05000f140c003404597ae2a8454e404398120e7c53b8c6a80830104021891b0d662462021c0150082235447d8919008617ac04087a9151e1a5c281807a8087013c48c404180821acc0208015127223d402f8a150d6e28ac0028a07105e00145038a210e021ebc40487ab0e7e1eb40c88977138227cc450869d020e2754596850109da13cc02180bb09360f842b48567008a27d2021ce1105a604640898d4f008e010c07785410fee1fd453781530426098430982aa80bf1ad451c4041802a341c020806100d6) (ReplayFast.packedGroup 6 0x3cc03a80db03b62f1406886b30d76010c1198d2d09f602dc428884f0f62202465a81f90fe61f640b687310fa907e603a81db178a034435986bb008634b406d8233016e21443d88cb5109e202427d856b11de244c0b68731139d076e09a8075000e07ac35f86cb044a3cdc0ed87fd0fc220643d287f317b621143fd8ad9097a1dc44bf41db83d636420dec1ff064904d60838075000e03940f8806680eb08c40de81db00ea04d20edc2230fd904d65e281bd026a28b2055c197015505d60ba8a00837b35d41944015802a22b209ac1ff166e08cc00a81f881a319a40018233037a07fc03a81f1166e290c00a88f8819708940ed87ec800f089c00381d91789001e003813c80cf08940074011841610b2003c09504661acc00380d101be003c09a84af007e004406586770d5e33d42038028802312bc73580290022019a09ac09504661acc00380d1001e0384119822503fe04d459b40d1892e126c26283291aea3c3c0684233827e08aa0bac175134d08c60f5832684130824007422d82fe0392115c14304532f1409ec6690279089e0fb800e83ab07544374137826e21ba112c3bf10dd088e5f7886e80830104437421d9eea21ba053c0a710dd086e55e886e84332f9443742178bf621ba045c08b10dd0856226886e810b02144374213988621ba107cc3f10dd01c6038886e841b09bc437420b8bf221ba104c27310dd0816174886e80ef09fc03b4203853221ba100c60510dd07fe1b7886e83ef07dc43741fd85d621ba0fdc38110dd07d61ba886e83e30e0c43741eb86f621ba0eec27f0409076e6c9886e83b32d4c43740bf817e30e20ebcc6d074107561c0884080a7014c43741d39a2221ba0e8c27110dd073e149886e81130da4044418b951e062a024c469181a0b640248644838b38246f083b50596062209cc1391779067e2d0861508d211bc29e819e80930fac01787bb009207140a941cd820e0afa0e5ca2f0347000c4d3401394be212c3c2879d15060c0433c8bd714ba004c27f81a2838f17ac6dc41bb86da29b2003c00710dd06b6108809482eb001446440ef88a637da04ec4c50b962f8c02b83db082e05d40dd8f268137166473e400d833a06b2003c6690136000c35d800d166e001c785809d01de36047ac40ef833a13b407788f7159a1ebc4048b2d13ae13145b28a2c81df13b456e409d813a03bc2bd8b5481df38544644007813a026c07780071c2a22ba003c669000d03be04e8669013603bc70a88c91cb6123c194400d86de003c139883b0019026e04d8bc4835b0b5c4cf413591d6005450b409b86f604d200bc46902a606643dd83eb063e100400b809b183206b2078c5e10bd603c443741ab89f61a3a0c1c36b10dd021e04381ab030638a20d6c3c9035a0f620e2c439086a100a0c5c50b09ee334c719818a8387168465541b9898a03d2034c0691b8236220c2c211037105be3b88b1682db065c596400181fa12c4748802909462c643f480010572061465f411d823a2992046c00f03ae2f24046824f00a201ec0f0407f82de05b40184065951e019403f41c181d606e20dfc753031103260f580c9179503c617485c303fe0a540788250819b13ec0668bc10cae2ffc5ef41bd83a224f20dcc03d1841056e0ad8496800302b407e8001176101962a98064836f33dc3fe41b380ce003a0d6c7b90315008e3e48022813f1f2404f407f8f9201fa027c7c9009d06a63e4829e83471f2433a419f8f92083a0cdc7c91a3906663e48b0682a71f240a9418d8f921c520c5c7c90fa106263e486f282ff2f1406d800516ad022667b800e80ab1a1402a40738b5a01ca037c66500dd0006044800082fb153c36f41798a9e14c20bac54f08b105ce2a7845c82e3153c2a5416f837a35fa0b6c1ad1afd05ae2898d7e82b712ac6bf41598a8a35fa0aac51f1afd053e3608d7e829b06cc6bf41498db235fa0a3c4c31afd051635b8d7e82871b5c6bf41418d8a35fa09fc6bd1afd04f60018c12827315c4007413785d60b7c01840f181e2369a099c5e114b901e6181867f007a2f5c02286a1108a2a0c3ce8ad900f104c60dd83b8824712f40b58c9a81eb208c33b40ef845e0072071c4ad01fd032e0ed8342811b0f041a4808c818f03e401840a581be0292006c2730676162a000c00d000101060068040812b0034091408d801a0bca045c00d17410216006884280f700341ca4037801a05d2019c00d14fd00c60068094804f14f46a38558801f003c006c00d004e1fec0988037006612bc2524027801a02340458085167a009c3ea80310ff6003459c800500f62052018c00d02621afc3f086cb103219e4065882109f6031c33283b11d6a11a401b803301c61fec30a8bbb162d009e006813101de2ce436a802709721fea013c0270196021422c8131006e00c4099828681df0214046808b167a032c098802701de00dc018800d000600143f088150d76134407a8459026717041f2407b826200dc019807a826303bc451412f9f8216d2093ce590b69048e37c85b4824313342da411f925616d208ccf930b6904363f285b4821715fc15941098afe3dba081c20d0b69040672385b481ff2f542da40fb845216d207bc57f0b9d03c62bf822c81a315fc53d40b98ada16d201ac57f07e500a62bf83f0804f03bc451800d01e200a443580cb104203dc59c80ff10c6)))) (q (q (ReplayFast.packedGroup 6 0x176451f800501e6123c0518b6513ad028e00280f309da176451f805f1476000c609801d001a05540b5818e807f176451f800501e600fc50b4011800a03cc08385d916ae004428c800318260074051821b043a1ad435486b3166e28e416b8d0e814708041d8808e802300445ab86a90146051460985d90005028e051800318261acc68340a3818a028a008c21b014e004207ec7a9148903c60788c1281ef19bc01e8b68818707d435440af815e030c3d440f183a22efa074cf07026d03860a78c1281bb00f433f83031a85034e0ac8c12818f04744b8408d811a1a7400084c681671764515408d982602344b886bf14561b0c5e687ed149215ba056cbcd12e102a606284de813b0524514408f94561acc0e5408982ca1aa2043c5eb1e8d01d633c81e7038d01be7b5805f1455019628d86a880bb01644d3405b8b4a244a029ca5b00c900d62f584fb1b2e1a5a016c0e10d51008609f8000802f1afc0004015829a1aa2000c001097a2992000c2290286304c000801500422da45c3812f000e005c3988895122639bc013c2cf0cf217ac0d5803515d500866098001002a11fc1898b870d9628b450780210d52034c74b88510f1e03a453480a912e1008600b8b870d9628b427d8679007a017c0d887ed004e02ec016884510a22a2c3c78021015a29a44b8402182360082016c4fb03562f5c2f58052804f06c43658a2d024a02cc07e891312e202540168845194d0086094805701fe129430a81090b0d005e02f8b87145100561158001002a13ec02f8107182600846d381271452273c44a89bb07c6244c01486190c2201242f5800716d200f400b8bd71d2e045200bc5e90cf22114425884f15b21e7c40480271e96005a024c46909f619e43478e211096213429e853b0f3e1d6466880490c3d00a623484fb0cf200a46dd868e805311a427d86790cd2000c2f585e90bc6001c5b4803d162e14f429d82c902a6190c3dd8755105620b441983eb151e1e7c4048c0d1d2e068460c40218002005427d8c130052008433b859b0086016c4e78f55120e129407e8965042205dc653405b8c2a198c27d867908d205ba010c05f142613ec33c8e5d194d005600a86cb045100563348c13000626bc51681431826017c51d8da70052275c0838a171eaa129448d80eb004225e400a807516d1005610886150b3e001c1678df700b620a2000c2290d9634b43348e8d0452050c00080870d16017c0be800100ba2cdc00a8b690112280202ecc130cd2000c0008eaf11121a2c02f817d0cf201745b480070bd601bc48682cf140204040db8aeb06fa00d404086a880df001c2f9808d024e0df44b586150d5201bc2818c1d1c790176000805d010f28047aa89fc80bb000400aca0102022e1c000890d182619a40018eaf005227f425280eb01fa01d44b540018d16017c0be80151826017473e8043010e208c5c386630002244c44a89bb12e2023c5b489ed000d023e10886150cc639f42cd8679011e1a8c29c84a319ea03ac1f38dd10309023e42f88570f36030c0c286a901d6395a043c68b00be05f473e8015182619e404380f7023e25c45f48b69058621145898e970495021e00a8c130cf204040148cf50a72021c692817310ae321c5478dd31d2e1aa202ec68b00be05f400a805d1825010e02f804280ef374c354405d8cf219a40018e89121e283c08080771a4a215c42d8a8f0eb2023c2f58e970d523c0406e81b10256329c2768f53041e0172047c6790d1e38ac06383df139501de08085a10c2a198c446867900ee023c3478845109a2a2c3ac819f0c79023e28180c70aa21aa41e783df043e03740d889cb105a04ac3cf808e80ef22344db85e90bc60b2401a8e970d5203745b840358b4218543318845109a2a2c3ac819f0c85005602f8c130cf2023402181190cc6185403b80350bd6329c4228ad90d4614e404d8015141e2cdc0c180f08137026c67a40358cf21a3c08c805f008621343ac8e2b006a3d5471289ce806b0464046805f006a02744e54077811a13b428180c70d5203740d88e571cf204c40828ab10302057c0ea844900ed031e276850304961252027c7ab1096142c027407f83f61aa2028c07f0256049402880c681cb0c0c33f81c680470b5c6b287a914b62a3c11a8e331ca2008a06cc21702f5034616785eb18cd030e52d818a8157065c5594093895a06ca004c1ef0012036203ac3010671019e3618c1280bf00cc35d86690daa072a023c4fb016e011442880c30f621e3c04f8a6c802b01bc4b6400780ea001c33480150126011c033805e8127005403a80070d7e024c055822d118502ae03a8007000a3b8c072409380ea001c02fc92501c9005600a8075000e08cc33480db00be02440e9821903b22cdc5e2800318261cc435d8043012625ac4bc88db12ca13ec05580b681272ff40fe8093001d017e02f86cb0d6608a202fc01500be25e45168b870246285a02fc01500ea036c003823300ce2f1409e86bb0086017c4b588db101613ec0fb81bd166e02dc427880902da25945c3897080bf01d406d80bb000e08cc00780d1170e048c4fe84fb00be200c4e5816d11d50346003807501b608cc0fb81bd166e280448988ef016e0b5c065c19715f5019e0f580ca802b005459b81ff00cd005609a8075000e08cc0ed8bc501a21acc0fc88c311a205fc00a41f9800e) (ReplayFast.packedGroup 6 0x2c00288c900da00b451689bb112a03cc27d8291131a0c0c33f800d016e01144e7884510a202ec268879d0f6204ac0b48057008e244a005c093003e002c0098fa5098d004e4d38013022a046c01883c50522263403f802d145a001c4a980bb02322a743f68a5f041a212c09982028027024c263802d145a001c4a98291131a0c0c04989a700fe01b401e89bb112a005c75b88c9005e02ec54e80450f0a1e3452f84ed09fe13c43ce8ad91096004c02a8d391c6625c40cc809700f6020406c89131a8204c2017c01f1f4a002e0168a2d000e254c148898d0606024c01e89bb112a13b45eb80450376002c42240298136283a011c08d1191007e013802d145a01b40498a0109f6269c03f800712a628ac00f88c9057e011459b802307860f1408a811b006207441b180d7039e0284101402380fe00a40118217141d008e014806d1402007c464805f1452001c4a982bf005a28b433c84fb00fe26ec44a89710602283c1e382050116244c0b3844100d2062401787bd139e0fa401b8023020500de40b88110f1e298c1e680c903c6066a017c6790602110401e80730096025401780628053001c00f807f00da00b41e0803700e2039c044813509ce0d6c10a8178803f00b4516806d140213ec082801f131a283c25e802d145a001c4a989bb112a011403c80bb192225c200fc01f020a01fc1e3808b01ba08241b1401f80fe0f0401b8071003e244c10987ec803f00dc03883c1000e254c082808512e20c04083805f145200b4516806d0cf2280403f89bb112a110461b812f139e007c0148611009217841048202814317840ef80cc812b012c09b810f017e06fa049c9a7000e254c048c03d00763cd2047c3b903c101b6013806c810308141e3406d9456028c020c143034500b600380f7005a023a01cc1c90fd900b63658a2b004f001c007c5d912a5001e013802d12e2003c4d380a70686019c514800714561fb459f80fa805b001c0204027898e001e00789a70286003c4d3806d020203bc00789a7140200ec0168a2d0072244c02f800718da28a444a8679004e06ac426875901a2273c0818a0e80db00b4516805f1452001c01c8913059e31b400789a7112a0204426875901a2273c0368a01141e040c013803a80db06e42d0863f0c2a00ea01cc03900d900fe02f8c6d1452211c71b89ce807300b4516800f134e040402f800718da00fc01c806b802e232201fc00f0286269a01cc05f1452211c4e78e25141d00b600786cb134d008602f8a2905a628b40658080801f003c515803900be28a41698003005a00844648191077a1ea454780a3005a00e40078a2b00be28a4001803e8043003c515805f1452000c0168039004201ac3d48a8f007f020401f8a2c80d7003c515803900be28a4169802d15b60082007cc6f0762003c0ba8a0f023a1fa44898e8501f61fb2007ca0f00b20244016800f01a602ac0158a2d012601aa007c059005a02440078c1102b600ac516806b8ce601ac5da400f805a025446480bb001e0294256856f014219ca052c191094603ac0768112812b02440528a0e812302440b58155085a1c1c05c8b3f1af90246016802b027228b2037c06f0689010620e8a2a805b0ec4016804103e60ca2020c039076200b40ee832880730ec404a8091027e025404880db000e28ac02080ad065202ec06f800f119208840c880e9049e00e41a380eb08e60442020c095000e28ac2cd8c6f0122003c1108f070081025600380951455036e06d83b101e6017409d8a290282048c0ff8509131a2f5c42887b1187a03820a0cb97064904f66378a2a8277001c5158c6f027626341d880db0fda07dc09e813f824600b4191413d876205d4079850917ae21443d8811d196a244a09dc7ed03fe089206dca2d00b201ac514800701b6086448940db994628aa016c0db005a05d2005cad90f3a002a077c02d064d0256339805b80b60252032c065092d035603780d480e711a427d821115da185433c84410bd2178c58b81e9059203bc03941378096366c55c413582ba1aa2098c1630d5104a60af86a8824707c4354411f834a1aa208dc1a70d5101c603886a88233055c3544115836a1aa2084c1af0d5104160d886a882030df435440db81b61aa207fc52b0d51037609d86a881af054435440d58d62304a059c141182502c61d28c128157152460940a78732304a037c39f182501ae35a8c12807f1acc609403b8d7e304a011c663038500060358000803f16bc037401d8602001401e81e5148a1e9c3d48a8314b6014c19b872514d1004606b8a6a801b13ec05b884f10122cb4425803b02c221443d8884501ba1e7433f8303008a06ec06a81a90769002618180050f621e3c0e2831b06321ca43af801f001100162ec8003182600fc2ec80031826003435980b3033a17640018c13001a004400e8dfb0f561dac16681e714e202ec00280f3004614b435a86b314721b4405889d4804717640018c13003a003400886a9018a02aa006c033001a029c2ec80031826007451588951376017c0118a28807f04fc01f40a78bb2000c01f80a3827e304a01fc5d91a0d003651685d9147e017c51d8003000a03cc609801d001a0f3c1ef89d716622d12006c5d9147e017c51d800501e6000c609801d007e13b405180a713ae00347408498814f028c2ec8a3f000a372c07940a3807e)) (q (ReplayFast.packedGroup 5 0xe4dd800712a600f40168a2d000201b448989a7112a02bc514805f1e6900060008707001a002c1178001000e254c0168a2d001228ac001805f0086269c636808d003a23244268e3b0eb2280471b89cf1c56043408b400d801a00040208a2a8017002c515800d8e0e0002005c00b0022002400389531906244c0168a2d000219e400689bb112a017c5148c6d003a01d44f682cf010e03945ce8851109a0c14183898d00321dbc3ac8f150dce0344103870b139e090c0dc81cd01320132008c00712a6244c0058143145616ac04e400b8002001c4a989a70006016c05e4001800e254c0488001001a001c4a989a7000a047446440018002269c00389531226002c007ca2b0b560042005c00b0003004c500800712a6244c006800511920004515807d1d0a273c0908a0e8003004c500800712a60014464824b122600241668c83001e00340168a2d00be132457a8a2918da01942cd80e514a6263432b800100de322407c860d02e20352009c009000e254c489800f005a28b401e866f1456017c514803500762f12007c00d000e254c00780b3134e004c00288c9002a092c0a380510162023a009ca01000e254c01e89a71e6a001c4a9802d145a00244dd88950086014c07e400f9226001c4a9803d014628ac6318d7c801b004c0168a2d001a19e44b88009001e007c20e8a2b00be010c00e884515b2008c69285390051008e09384af141d007e0048971001a004c007805d000e254c0168a2d140238ec011400f800e254c180802d145a244c64180750d4228a427d805f1402003c5154013802623240038953000a269c01e81431e69007601681d71459004e00680090026023402e4013800e254c4b88301005a28b448980751452017c09e401180ce28a2007c00712a631fc03e8785139e2a0c74281ad141e0704071400d8126001c4a98971007a3cd40038953005a28b400489bb112a017c514801103da0072005c03b134d00260058059000e00240078a2a8013001c4a9800b000a232402f8a29003e0034500824b09920194004800712a6002c0028077119100360168a2d003e263433f800712a60c0c009818700be28a40058005119201b44dd889509f6003405b81bb139e211442881df0f3a1ec40b483bd008e0b047518912803f001c4a9800b000a23240098109023e00c406180f08027017c514800712a6002c00288c90026092c264806505222bd4092812b13ca002424a8129081a0912004c02d145a263433f800712a60c0c23f800b00da26ec44a84ed01fe2f5c02281bb085a211442885d10f3a1ec400481691c12027c6ac81e3031a02d45ac83568027017c514800712a6) (q (ReplayFast.packedGroup 3 0xc6c500801b060a00fc3714005800a002400b84c68013009c515803b000b00b4516800100da269c002802b14550016001800712a6269c00288c9018e001c4a98003008608bc036802d145a00044dd8895009e297c5348a6b0182033c01c80210dc5000e00484c70016273c000802d145a001c4a9806d00123a5c42887510f1e000c4898503001a23240c980c500c202a4507814b008a25c425c812d131a0e340c18f1501ea042c1b1400d8016273c02f8a29000200b4516806d00123a5c4228ad90cf20094097400b800200b4516800712a601b40048e9710a21c14001891315de01aa004c003000e254c489800f0076) (ReplayFast.packedGroup 1 0x33000200b4516800712a601b40048e9710a21d443c78003045e26ec44a8005119206547298193018a38ec0418a2b171a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h30 h31 h43 h44 h50 h58 h64 h66 h73 h92 h113 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z905,(R Z4134 u50 50),Z905,Z905⟩,(R Z1843 u44 44),Z2795⟩,⟨⟨(R u7 Z314 7),Z3915,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1083,Z2135,(R u57 Z3116 57)⟩,⟨⟨(R Z540 u73 73),Z3983,(R Z540 u73 73),(R Z540 u73 73)⟩,(R u57 Z1239 57),Z2344,Z3335⟩,⟨⟨(R u71 Z748 71),Z4053,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1540,Z2611,Z3540⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3822,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z945,Z4150,Z945,Z945⟩,(R u101 Z1889 101),Z2829⟩,⟨⟨(R u7 Z342 7),Z3933,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1135 7),(R Z2218 u105 105),Z3228⟩,⟨⟨(R Z593 u92 92),Z4000,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2368,Z3395⟩,⟨⟨Z779,Z4070,Z779,Z779⟩,Z1594,Z2654,Z3593⟩⟩,⟨⟨⟨Z155,Z3866,Z155,Z155⟩,⟨Z989,Z4166,Z989,Z989⟩,(R u101 Z1932 101),(R Z2883 u64 64)⟩,⟨⟨Z446,Z3950,Z446,Z446⟩,Z1182,Z2261,(R u128 Z3298 128)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4018,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R (R Z1388 u89 89) u92 92),(R Z2408 u43 43),Z3443⟩,⟨⟨Z807,Z4097,Z807,Z807⟩,(R u128 Z1641 128),Z2687,Z3652⟩⟩,⟨⟨⟨Z259,Z3895,Z259,Z259⟩,Z1030,Z2011,(R u57 Z3003 57)⟩,⟨⟨Z485,Z3966,Z485,Z485⟩,Z1210,(R u37 Z2296 37),(R u128 Z3315 128)⟩,⟨⟨Z701,Z4035,Z701,Z701⟩,(R (R Z1496 u89 89) u125 125),(R u128 Z2464 128),Z3500⟩,⟨⟨Z865,(R Z4117 u43 43),Z865,Z865⟩,Z1755,Z2753,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z919,Z4138,Z919,Z919⟩,Z1848,Z2799⟩,⟨⟨(R u71 Z321 71),Z3921,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1098 u30 30),(R Z2142 u58 58),(R u57 Z3124 57)⟩,⟨⟨Z547,Z3988,Z547,Z547⟩,(R u57 Z1248 57),Z2348,Z3351⟩,⟨⟨Z761,(R Z4057 u43 43),Z761,Z761⟩,Z1546,(R Z2616 u49 49),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3826,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R Z4154 u50 50),Z958,Z958⟩,(R u101 Z1896 101),Z2850⟩,⟨⟨(R u71 Z365 71),Z3937,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1148 7),(R (R Z2222 u105 105) u123 123),(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R Z597 u92 92),Z4006,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2372,Z3415⟩,⟨⟨Z788,Z4074,Z788,Z788⟩,Z1601,Z2664,Z3615⟩⟩,⟨⟨⟨Z160,Z3875,Z160,Z160⟩,(R Z995 u28 28),(R u101 Z1938 101),(R u128 Z2900 128)⟩,⟨⟨Z454,(R Z3954 u50 50),Z454,Z454⟩,Z1189,Z2265,(R u128 Z3302 128)⟩,⟨⟨Z674,Z4023,Z674,Z674⟩,(R (R Z1392 u92 92) u123 123),Z2420,Z3451⟩,⟨⟨Z811,Z4105,Z811,Z811⟩,(R u37 (R u1 Z1666 1) 37),Z2691,Z3658⟩⟩,⟨⟨⟨Z266,Z3899,Z266,Z266⟩,(R Z1044 u5 5),Z2028,Z3052⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3971,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1219,(R u101 Z2317 101),Z3320⟩,⟨⟨(R u7 Z707 7),Z4040,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1527,(R u121 (R u113 Z2519 113) 121),Z3508⟩,⟨⟨Z876,(R Z4121 u50 50),Z876,Z876⟩,(R Z1787 u43 43),Z2767,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3786,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R Z4142 u43 43),Z926,Z926⟩,Z1866,Z2808⟩,⟨⟨(R u71 Z331 71),Z3925,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1121,Z2158,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z567 u28 28),Z3992,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 Z1254 57),Z2354,Z3380⟩,⟨⟨Z770,Z4061,Z770,Z770⟩,Z1582,Z2630,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,Z4158,Z971,Z971⟩,(R u37 Z1906 37),Z2859⟩,⟨⟨Z386,Z3941,Z386,Z386⟩,(R u71 Z1165 71),Z2253,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z605,Z4010,Z605,Z605⟩,Z1361,Z2376,Z3428⟩,⟨⟨Z796,Z4078,Z796,Z796⟩,Z1606,Z2675,Z3619⟩⟩,⟨⟨⟨Z184,Z3879,Z184,Z184⟩,(R Z1018 u92 92),(R u37 (R u7 Z1962 7) 37),(R u57 Z2921 57)⟩,⟨⟨Z458,Z3958,Z458,Z458⟩,Z1196,Z2269,(R u128 Z3306 128)⟩,⟨⟨Z680,Z4027,Z680,Z680⟩,(R (R Z1469 u30 30) u31 31),Z2437,Z3458⟩,⟨⟨(R Z833 u49 49),Z4109,(R Z833 u49 49),(R Z833 u49 49)⟩,Z1723,Z2700,Z3665⟩⟩,⟨⟨⟨Z287,Z3903,Z287,Z287⟩,Z1051,Z2034,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188)⟩,⟨⟨Z499,Z3975,Z499,Z499⟩,Z1224,Z2332,Z3324⟩,⟨⟨(R u7 Z720 7),(R Z4044 u50 50),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1532,(R u121 (R u113 Z2532 113) 121),Z3519⟩,⟨⟨Z891,Z4125,Z891,Z891⟩,(R Z1814 u97 97),(R Z2776 u50 50),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3801,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,(R Z4146 u43 43),Z938,Z938⟩,Z1870,Z2815⟩,⟨⟨(R u7 Z335 7),Z3929,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1126,(R (R Z2167 u105 105) u122 122),(R u128 Z3200 128)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3996,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2361,Z3386⟩,⟨⟨Z775,Z4065,Z775,Z775⟩,Z1586,(R Z2645 u123 123),Z3578⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨Z980,Z4162,Z980,Z980⟩,(R u37 Z1911 37),Z2869⟩,⟨⟨(R u1 Z398 1),Z3945,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1172 71),Z2257,(R u128 Z3294 128)⟩,⟨⟨(R Z625 u5 5),Z4014,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1365 u28 28),Z2382,Z3434⟩,⟨⟨Z800,Z4089,Z800,Z800⟩,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2682,Z3635⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3883,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1022 u92 92),(R u101 (R u71 Z1988 71) 101),(R u57 Z2928 57)⟩,⟨⟨Z462,Z3962,Z462,Z462⟩,Z1201,(R u37 Z2278 37),(R u128 Z3310 128)⟩,⟨⟨Z690,Z4031,Z690,Z690⟩,(R Z1473 u31 31),(R (R Z2458 u44 44) u64 64),Z3481⟩,⟨⟨(R u65 Z849 65),Z4113,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1737 u50 50),(R Z2722 u49 49),Z3674⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3908,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1067,(R u57 Z2070 57),(R u57 Z3106 57)⟩,⟨⟨Z525,Z3979,Z525,Z525⟩,Z1230,Z2340,Z3328⟩,⟨⟨(R u71 Z740 71),Z4048,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1536,(R u113 Z2577 113),Z3525⟩,⟨⟨Z897,Z4129,Z897,Z897⟩,Z1831,Z2788,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,Z4135,Z908,Z908⟩,(R Z1844 u44 44),Z2796⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3916,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1088,(R (R Z2138 u44 44) u58 58),(R u57 Z3117 57)⟩,⟨⟨(R Z541 u73 73),Z3984,(R Z541 u73 73),(R Z541 u73 73)⟩,(R u57 Z1242 57),Z2345,Z3337⟩,⟨⟨(R u71 Z749 71),Z4054,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1543,Z2612,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z948,Z4151,Z948,Z948⟩,(R u101 Z1891 101),Z2830⟩,⟨⟨(R u7 Z344 7),Z3934,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1139 7),(R (R Z2219 u105 105) u123 123),(R Z3232 u64 64)⟩,⟨⟨Z594,Z4001,Z594,Z594⟩,(R (R Z1335 u89 89) u92 92),Z2369,Z3397⟩,⟨⟨Z780,(R Z4071 u43 43),Z780,Z780⟩,Z1595,Z2655,Z3596⟩⟩,⟨⟨⟨Z156,Z3868,Z156,Z156⟩,⟨(R Z991 u28 28),Z4167,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u101 Z1934 101),(R Z2884 u64 64)⟩,⟨⟨Z450,Z3951,Z450,Z450⟩,Z1183,Z2262,(R u128 Z3299 128)⟩,⟨⟨Z652,Z4019,Z652,Z652⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2409,Z3445⟩,⟨⟨Z808,Z4099,Z808,Z808⟩,(R u128 Z1642 128),Z2688,Z3653⟩⟩,⟨⟨⟨Z261,Z3896,Z261,Z261⟩,Z1032,Z2022,(R u57 Z3010 57)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3968,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1212,Z2299,Z3317⟩,⟨⟨Z702,Z4036,Z702,Z702⟩,(R Z1497 u125 125),(R u128 Z2477 128),Z3501⟩,⟨⟨Z866,Z4118,Z866,Z866⟩,(R (R Z1761 u66 66) u97 97),Z2755,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z4139,Z921,Z921⟩,Z1854,Z2802⟩,⟨⟨(R u71 Z327 71),Z3922,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1099,(R (R Z2143 u44 44) u58 58),Z3158⟩,⟨⟨Z548,Z3989,Z548,Z548⟩,(R u57 Z1250 57),Z2349,Z3352⟩,⟨⟨Z764,Z4058,Z764,Z764⟩,Z1550,Z2619,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3827,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z966,(R Z4155 u50 50),Z966,Z966⟩,(R u101 Z1901 101),Z2853⟩,⟨⟨(R u71 Z366 71),Z3938,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1151 u31 31),Z2250,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨(R Z598 u92 92),Z4007,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1339 u89 89) u122 122),Z2373,Z3424⟩,⟨⟨Z790,Z4075,Z790,Z790⟩,Z1602,Z2665,Z3616⟩⟩,⟨⟨⟨Z161,Z3876,Z161,Z161⟩,(R Z996 u28 28),(R u101 Z1939 101),(R u128 Z2905 128)⟩,⟨⟨Z455,Z3955,Z455,Z455⟩,Z1191,Z2266,(R u128 Z3303 128)⟩,⟨⟨(R Z675 u30 30),Z4024,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1393 u89 89) u123 123),Z2430,Z3452⟩,⟨⟨(R u1 Z814 1),(R Z4106 u43 43),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 (R u1 Z1672 1) 37),Z2693,Z3660⟩⟩,⟨⟨⟨Z267,Z3900,Z267,Z267⟩,(R Z1046 u5 5),Z2029,(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z493,(R Z3972 u43 43),Z493,Z493⟩,Z1220,(R (R Z2325 u105 105) u125 125),Z3321⟩,⟨⟨(R u7 Z710 7),Z4041,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1528,(R u121 (R u113 Z2523 113) 121),Z3510⟩,⟨⟨Z878,Z4122,Z878,Z878⟩,(R Z1791 u43 43),Z2768,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3787,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z928,(R Z4143 u43 43),Z928,Z928⟩,Z1867,Z2810⟩,⟨⟨(R u71 Z332 71),Z3926,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1123,(R (R Z2164 u105 105) u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z3993 u50 50),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1288,Z2356,Z3382⟩,⟨⟨Z771,Z4062,Z771,Z771⟩,Z1583,(R u113 Z2632 113),Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3831,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,Z4159,Z974,Z974⟩,(R u37 Z1907 37),Z2862⟩,⟨⟨(R u1 Z389 1),Z3942,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1167 71),Z2254,(R u128 Z3291 128)⟩,⟨⟨Z609,(R Z4011 u50 50),Z609,Z609⟩,(R (R Z1362 u28 28) u31 31),Z2378,Z3430⟩,⟨⟨Z797,Z4079,Z797,Z797⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),Z2678,Z3620⟩⟩,⟨⟨⟨Z185,Z3880,Z185,Z185⟩,Z1019,(R u37 (R u7 Z1971 7) 37),(R u57 Z2922 57)⟩,⟨⟨Z459,Z3959,Z459,Z459⟩,Z1197,Z2270,(R u128 Z3307 128)⟩,⟨⟨Z684,(R Z4028 u50 50),Z684,Z684⟩,(R (R Z1470 u30 30) u31 31),Z2439,Z3469⟩,⟨⟨(R u65 Z840 65),Z4110,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1727,(R u37 Z2703 37),Z3666⟩⟩,⟨⟨⟨Z288,Z3904,Z288,Z288⟩,Z1054,Z2048,(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z514,Z3976,Z514,Z514⟩,Z1225,Z2333,Z3325⟩,⟨⟨(R u7 Z723 7),Z4045,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1533,(R u113 (R Z2537 u97 97) 113),Z3521⟩,⟨⟨Z892,Z4126,Z892,Z892⟩,(R Z1817 u97 97),Z2783,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3810,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,(R Z4147 u50 50),Z940,Z940⟩,(R u37 Z1875 37),Z2817⟩,⟨⟨(R u7 Z339 7),Z3930,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1127,(R (R Z2168 u105 105) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z574,Z3997,Z574,Z574⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2362,Z3388⟩,⟨⟨Z776,Z4067,Z776,Z776⟩,Z1590,Z2647,Z3579⟩⟩,⟨⟨⟨Z152,Z3841,Z152,Z152⟩,⟨Z982,Z4163,Z982,Z982⟩,(R u37 Z1912 37),Z2872⟩,⟨⟨Z440,Z3946,Z440,Z440⟩,(R u71 Z1174 71),Z2258,(R u128 Z3295 128)⟩,⟨⟨Z628,Z4015,Z628,Z628⟩,(R (R Z1366 u28 28) u31 31),Z2385,Z3436⟩,⟨⟨Z801,(R Z4091 u50 50),Z801,Z801⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2683,Z3644⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3884,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1023,(R u101 (R u71 Z1997 71) 101),(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨Z478,Z3963,Z478,Z478⟩,Z1202,(R u37 Z2285 37),(R u128 Z3312 128)⟩,⟨⟨Z695,Z4032,Z695,Z695⟩,Z1487,(R Z2459 u64 64),Z3485⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4114,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z1749,(R u113 (R u101 Z2732 101) 113),Z3689⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3909,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1072 u69 69),(R u57 Z2074 57),(R u57 Z3110 57)⟩,⟨⟨Z526,Z3980,Z526,Z526⟩,Z1232,Z2341,Z3331⟩,⟨⟨(R u71 Z742 71),Z4049,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1537,Z2583,Z3528⟩,⟨⟨Z899,Z4130,Z899,Z899⟩,Z1834,Z2790,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u66 66),Z4136,(R Z913 u66 66),(R Z913 u66 66)⟩,Z1845,Z2797⟩,⟨⟨(R u71 Z319 71),Z3919,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1095,(R (R Z2140 u44 44) u58 58),(R u57 Z3118 57)⟩,⟨⟨(R Z545 u73 73),Z3985,(R Z545 u73 73),(R Z545 u73 73)⟩,(R u57 Z1244 57),Z2346,Z3339⟩,⟨⟨(R u71 Z751 71),Z4055,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1544,Z2614,Z3563⟩⟩,⟨⟨⟨Z61,Z3824,Z61,Z61⟩,⟨Z952,Z4152,Z952,Z952⟩,(R u101 Z1892 101),Z2837⟩,⟨⟨Z360,Z3935,Z360,Z360⟩,(R u7 Z1141 7),(R (R Z2220 u105 105) u123 123),(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R Z595 u92 92),Z4002,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2370,Z3412⟩,⟨⟨Z785,Z4072,Z785,Z785⟩,Z1597,Z2656,Z3613⟩⟩,⟨⟨⟨Z158,Z3873,Z158,Z158⟩,(R Z992 u28 28),(R u101 Z1936 101),(R Z2885 u64 64)⟩,⟨⟨Z452,(R Z3952 u43 43),Z452,Z452⟩,Z1184,Z2263,(R u128 Z3300 128)⟩,⟨⟨Z670,Z4020,Z670,Z670⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2414,Z3446⟩,⟨⟨Z809,Z4103,Z809,Z809⟩,(R u128 Z1652 128),Z2689,Z3654⟩⟩,⟨⟨⟨Z263,Z3897,Z263,Z263⟩,Z1038,Z2025,(R u57 Z3012 57)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3969,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1213,(R u101 Z2304 101),Z3318⟩,⟨⟨Z704,Z4038,Z704,Z704⟩,(R (R Z1498 u89 89) u125 125),Z2483,Z3503⟩,⟨⟨Z869,Z4119,Z869,Z869⟩,(R (R Z1763 u66 66) u97 97),Z2757,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,(R Z4140 u43 43),Z922,Z922⟩,Z1860,Z2806⟩,⟨⟨(R u71 Z328 71),(R Z3923 u43 43),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1100 u30 30),Z2154,Z3166⟩,⟨⟨Z551,Z3990,Z551,Z551⟩,(R u57 Z1251 57),Z2351,Z3359⟩,⟨⟨Z765,(R Z4059 u50 50),Z765,Z765⟩,Z1580,(R u113 Z2623 113),Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3828,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R Z4156 u50 50),Z969,Z969⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2855⟩,⟨⟨(R u71 Z367 71),Z3939,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1161 71),Z2251,(R u128 Z3246 128)⟩,⟨⟨Z599,Z4008,Z599,Z599⟩,Z1341,Z2374,Z3425⟩,⟨⟨Z791,Z4076,Z791,Z791⟩,Z1603,Z2666,Z3617⟩⟩,⟨⟨⟨Z163,Z3877,Z163,Z163⟩,Z1006,(R u101 Z1940 101),Z2908⟩,⟨⟨Z456,Z3956,Z456,Z456⟩,Z1193,Z2267,(R u128 Z3304 128)⟩,⟨⟨(R Z678 u30 30),Z4025,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1447,Z2432,Z3454⟩,⟨⟨(R u1 Z817 1),Z4107,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 (R u1 Z1677 1) 37),Z2694,Z3661⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3901,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1049 u5 5),Z2030,(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z494,Z3973,Z494,Z494⟩,Z1221,Z2329,Z3322⟩,⟨⟨(R u7 Z714 7),(R Z4042 u43 43),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1529,(R u121 (R u113 Z2525 113) 121),Z3512⟩,⟨⟨Z881,Z4123,Z881,Z881⟩,Z1799,Z2769,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3789,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R Z4144 u43 43),Z932,Z932⟩,Z1868,Z2811⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3927 u50 50),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1124,(R Z2165 u105 105),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3994,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1296,Z2358,Z3384⟩,⟨⟨Z772,Z4063,Z772,Z772⟩,Z1584,(R u113 Z2636 113),Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3832,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z4160,Z976,Z976⟩,(R u37 Z1908 37),Z2863⟩,⟨⟨(R u1 Z392 1),Z3943,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1169 71),Z2255,(R u128 Z3292 128)⟩,⟨⟨(R Z620 u5 5),Z4012,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R Z1363 u28 28) u31 31),Z2379,Z3432⟩,⟨⟨Z798,Z4085,Z798,Z798⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2680,Z3632⟩⟩,⟨⟨⟨Z186,Z3881,Z186,Z186⟩,(R Z1020 u92 92),(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57)⟩,⟨⟨Z460,Z3960,Z460,Z460⟩,Z1199,Z2271,(R u128 Z3308 128)⟩,⟨⟨Z685,Z4029,Z685,Z685⟩,(R (R Z1471 u30 30) u31 31),Z2444,Z3470⟩,⟨⟨(R u65 Z843 65),Z4111,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1730,(R u37 Z2710 37),Z3668⟩⟩,⟨⟨⟨Z293,Z3905,Z293,Z293⟩,Z1056,Z2056,(R u128 Z3095 128)⟩,⟨⟨(R Z515 u43 43),Z3977,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1226,Z2335,Z3326⟩,⟨⟨(R u71 Z733 71),Z4046,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1534,(R u113 Z2570 113),Z3522⟩,⟨⟨Z894,Z4127,Z894,Z894⟩,Z1818,Z2784,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,Z4148,Z943,Z943⟩,(R u37 Z1885 37),Z2821⟩,⟨⟨(R u7 Z340 7),Z3931,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1128,Z2205,Z3211⟩,⟨⟨Z576,Z3998,Z576,Z576⟩,(R (R Z1312 u28 28) u58 58),Z2365,Z3390⟩,⟨⟨Z777,Z4068,Z777,Z777⟩,Z1591,Z2652,Z3589⟩⟩,⟨⟨⟨Z153,Z3854,Z153,Z153⟩,⟨Z983,Z4164,Z983,Z983⟩,(R u37 Z1913 37),(R Z2880 u64 64)⟩,⟨⟨Z443,Z3948,Z443,Z443⟩,(R u71 Z1175 71),Z2259,(R u128 Z3296 128)⟩,⟨⟨Z635,Z4016,Z635,Z635⟩,(R Z1367 u31 31),Z2392,Z3437⟩,⟨⟨Z802,Z4093,Z802,Z802⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2684,Z3645⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3885,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1025,(R u101 (R u71 Z1999 71) 101),(R u57 Z3000 57)⟩,⟨⟨Z479,Z3964,Z479,Z479⟩,Z1205,(R u37 Z2291 37),(R u128 Z3313 128)⟩,⟨⟨Z699,Z4033,Z699,Z699⟩,(R Z1494 u89 89),(R (R Z2460 u44 44) u64 64),Z3488⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4115,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z1750,(R u101 Z2742 101),Z3690⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3910,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1075 u69 69),(R Z2086 u43 43),(R u57 Z3111 57)⟩,⟨⟨Z529,Z3981,Z529,Z529⟩,Z1233,Z2342,Z3332⟩,⟨⟨(R u71 Z745 71),Z4050,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1538,(R Z2593 u122 122),Z3530⟩,⟨⟨Z901,(R Z4132 u43 43),Z901,Z901⟩,(R Z1839 u44 44),Z2792,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3761,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,Z4137,Z917,Z917⟩,Z1847,Z2798⟩,⟨⟨(R u71 Z320 71),Z3920,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1097 u30 30),(R (R Z2141 u44 44) u58 58),(R u57 Z3123 57)⟩,⟨⟨Z546,Z3987,Z546,Z546⟩,(R u57 Z1245 57),Z2347,Z3341⟩,⟨⟨Z758,Z4056,Z758,Z758⟩,Z1545,(R Z2615 u49 49),Z3564⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,⟨Z954,(R Z4153 u50 50),Z954,Z954⟩,(R u101 Z1895 101),Z2843⟩,⟨⟨(R u71 Z361 71),Z3936,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1145 7),(R Z2221 u123 123),(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R Z596 u92 92),Z4005,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2371,Z3413⟩,⟨⟨Z787,(R Z4073 u50 50),Z787,Z787⟩,Z1598,Z2657,Z3614⟩⟩,⟨⟨⟨Z159,Z3874,Z159,Z159⟩,(R Z994 u28 28),(R u101 Z1937 101),(R u128 Z2894 128)⟩,⟨⟨Z453,Z3953,Z453,Z453⟩,Z1187,Z2264,(R u128 Z3301 128)⟩,⟨⟨(R Z673 u30 30),Z4022,(R Z673 u30 30),(R Z673 u30 30)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2415,Z3449⟩,⟨⟨Z810,Z4104,Z810,Z810⟩,(R Z1653 u92 92),Z2690,Z3656⟩⟩,⟨⟨⟨Z264,Z3898,Z264,Z264⟩,Z1041,Z2026,(R u57 Z3014 57)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3970,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1215,(R u101 Z2311 101),Z3319⟩,⟨⟨Z705,Z4039,Z705,Z705⟩,(R (R Z1499 u89 89) u125 125),(R u121 (R u113 Z2516 113) 121),Z3505⟩,⟨⟨Z875,(R Z4120 u50 50),Z875,Z875⟩,Z1765,Z2762,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3784,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨Z924,(R (R Z4141 u43 43) u50 50),Z924,Z924⟩,Z1865,Z2807⟩,⟨⟨(R u71 Z330 71),(R Z3924 u43 43),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1102 u30 30),Z2156,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z557,(R Z3991 u43 43),Z557,Z557⟩,(R u57 Z1253 57),Z2353,Z3375⟩,⟨⟨Z768,Z4060,Z768,Z768⟩,Z1581,Z2627,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z970,(R Z4157 u50 50),Z970,Z970⟩,Z1905,Z2856⟩,⟨⟨(R u71 Z368 71),Z3940,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1163 71),Z2252,(R u128 Z3247 128)⟩,⟨⟨Z602,(R Z4009 u43 43),Z602,Z602⟩,Z1355,Z2375,Z3427⟩,⟨⟨Z795,Z4077,Z795,Z795⟩,Z1604,Z2667,Z3618⟩⟩,⟨⟨⟨Z164,Z3878,Z164,Z164⟩,(R Z1017 u92 92),(R u101 Z1941 101),(R u57 Z2919 57)⟩,⟨⟨Z457,Z3957,Z457,Z457⟩,Z1195,Z2268,(R u128 Z3305 128)⟩,⟨⟨Z679,(R Z4026 u43 43),Z679,Z679⟩,(R (R Z1468 u30 30) u31 31),Z2435,Z3455⟩,⟨⟨(R u1 Z823 1),(R Z4108 u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1712,Z2696,Z3663⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3902,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1050,Z2031,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z496,(R Z3974 u50 50),Z496,Z496⟩,Z1222,Z2330,Z3323⟩,⟨⟨(R u7 Z716 7),Z4043,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1531,(R u121 (R u113 Z2529 113) 121),Z3515⟩,⟨⟨(R Z887 u50 50),Z4124,(R Z887 u50 50),(R Z887 u50 50)⟩,(R Z1813 u97 97),Z2773,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3792,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R Z4145 u43 43),Z935,Z935⟩,Z1869,Z2813⟩,⟨⟨Z334,(R Z3928 u50 50),Z334,Z334⟩,Z1125,(R (R Z2166 u105 105) u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3995,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R Z1309 u28 28) u30 30),Z2359,Z3385⟩,⟨⟨Z774,Z4064,Z774,Z774⟩,Z1585,Z2639,Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,Z4161,Z977,Z977⟩,(R u37 Z1910 37),Z2866⟩,⟨⟨(R u1 Z395 1),Z3944,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1171 71),Z2256,(R u128 Z3293 128)⟩,⟨⟨(R Z621 u5 5),Z4013,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1364 u28 28) u31 31),Z2381,Z3433⟩,⟨⟨Z799,(R Z4087 u43 43),Z799,Z799⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2681,Z3633⟩⟩,⟨⟨⟨Z187,Z3882,Z187,Z187⟩,(R Z1021 u92 92),(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57)⟩,⟨⟨Z461,Z3961,Z461,Z461⟩,Z1200,Z2276,(R u128 Z3309 128)⟩,⟨⟨Z689,Z4030,Z689,Z689⟩,(R Z1472 u30 30),(R (R Z2456 u44 44) u64 64),Z3479⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4112,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R Z1735 u50 50),(R u37 Z2716 37),Z3670⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3906,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1060,Z2061,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z519 u43 43),Z3978,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1227,Z2339,Z3327⟩,⟨⟨(R u71 Z739 71),Z4047,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1535,(R u113 Z2573 113),Z3524⟩,⟨⟨Z895,Z4128,Z895,Z895⟩,Z1830,Z2786,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z944,Z4149,Z944,Z944⟩,(R u37 (R Z1888 u5 5) 37),Z2824⟩,⟨⟨(R u7 Z341 7),Z3932,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1132 7),(R (R Z2217 u105 105) u123 123),Z3225⟩,⟨⟨Z581,Z3999,Z581,Z581⟩,(R (R Z1313 u30 30) u58 58),Z2366,Z3393⟩,⟨⟨Z778,Z4069,Z778,Z778⟩,Z1592,Z2653,Z3591⟩⟩,⟨⟨⟨Z154,Z3861,Z154,Z154⟩,⟨Z986,Z4165,Z986,Z986⟩,Z1931,(R Z2881 u64 64)⟩,⟨⟨Z444,Z3949,Z444,Z444⟩,Z1177,Z2260,(R u128 Z3297 128)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4017,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1384,(R Z2404 u43 43),Z3439⟩,⟨⟨Z803,Z4095,Z803,Z803⟩,Z1635,Z2685,Z3651⟩⟩,⟨⟨⟨Z247,Z3886,Z247,Z247⟩,Z1028,(R u101 (R u71 Z2000 71) 101),(R u57 Z3001 57)⟩,⟨⟨Z482,Z3965,Z482,Z482⟩,Z1209,(R u37 Z2294 37),(R u128 Z3314 128)⟩,⟨⟨Z700,Z4034,Z700,Z700⟩,(R (R Z1495 u89 89) u125 125),(R (R Z2461 u44 44) u64 64),Z3491⟩,⟨⟨Z864,(R Z4116 u43 43),Z864,Z864⟩,Z1752,(R u113 (R u101 Z2745 101) 113),Z3696⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3913,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1076,Z2117,(R u57 Z3112 57)⟩,⟨⟨Z538,Z3982,Z538,Z538⟩,Z1234,Z2343,Z3333⟩,⟨⟨(R u71 Z746 71),Z4051,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1539,Z2594,Z3531⟩,⟨⟨Z903,Z4133,Z903,Z903⟩,(R Z1842 u44 44),Z2794,Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
