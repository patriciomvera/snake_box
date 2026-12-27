import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2468318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1105999) (lf 57349) (lf 57349)) (lf 99517413499013) (lf 140200686117023) (lf 16040960235)) (node (node (lf 918820095555379332) (lf 139649252048936) (lf 918820095555379332) (lf 918820095555379332)) (lf 102815948431523) (lf 936859236700815496) (lf 140203773452463)) (node (node (lf 7896026205551489900678) (lf 138551351017536) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 62126769446953) (lf 14698569875) (lf 17181941980)) (node (lf 14966579351) (lf 135801968320663) (lf 7181492323) (lf 3326247))) (node (node (node (lf 872488965) (lf 11543969836) (lf 872488965) (lf 872488965)) (lf 88859811084653856798556166) (lf 4362584096) (lf 62129722662957)) (node (node (lf 1695919) (lf 100067638165556) (lf 1695919) (lf 1695919)) (lf 486413501586505740) (lf 1925325) (lf 141303419363537)) (node (node (lf 10404369013426501148690) (lf 16912449603) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 132503030833297) (lf 6241869907) (lf 1153061708313116862)) (node (lf 106113677861009) (lf 106115288604825) (lf 486444291670442020) (lf 3227975))) (node (node (node (lf 73735) (lf 92369446043676) (lf 73735) (lf 73735)) (lf 1384489) (lf 1597507) (lf 132507057823949)) (node (node (lf 11879587985) (lf 12214362166) (lf 11879587985) (lf 11879587985)) (lf 3288719399) (lf 14832738501) (lf 2023635)) (node (node (lf 51129237069837) (lf 15435874383) (lf 51129237069837) (lf 51129237069837)) (lf 3959840803) (lf 8389369885) (lf 3293443)) (node (lf 12013887651) (lf 104466155454618) (lf 56631426072614) (lf 3244399))) (node (node (node (lf 92919001391241) (lf 139648446742556) (lf 92919001391241) (lf 92919001391241)) (lf 101716705222793) (lf 15369609413) (lf 62129856929895)) (node (node (lf 29139004465157) (lf 13893058618) (lf 29139004465157) (lf 29139004465157)) (lf 16040452263) (lf 1712209) (lf 8523833451)) (node (node (lf 2214846491) (lf 139653278580836) (lf 2214846491) (lf 2214846491)) (lf 29140413874196) (lf 140202699579551) (lf 3326223)) (node (lf 55528357404677) (lf 69823216705591) (lf 132506789404873) (lf 12080021511)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301640199) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6641602578041397330052) (lf 140200551866543) (lf 16040943787)) (node (node (lf 139271) (lf 105564659515436) (lf 139271) (lf 139271)) (lf 129205167055019) (lf 1044949476249731208) (lf 9372022478413690945710)) (node (node (lf 101715094462601) (lf 647235) (lf 101715094462601) (lf 101715094462601)) (lf 91882494582086001678942224) (lf 1720516) (lf 69826438225983)) (node (lf 35736342749213) (lf 9076626847213796245654) (lf 15772459235) (lf 3326251))) (node (node (node (lf 1409392645) (lf 12886147136) (lf 1409392645) (lf 1409392645)) (lf 127004935774371) (lf 141300197744825) (lf 68726792429645)) (node (node (lf 2214731785) (lf 13087703092) (lf 2214731785) (lf 2214731785)) (lf 95119232770189) (lf 1925315) (lf 9445818464107210014928)) (node (node (lf 102814874558611) (lf 1638479) (lf 102814874558611) (lf 102814874558611)) (lf 132504104607889) (lf 14832853203) (lf 141304358904001)) (node (lf 2617548835) (lf 864792845361676440) (lf 130307766132933) (lf 3244363))) (node (node (node (lf 1122439) (lf 102265050841116) (lf 1122439) (lf 1122439)) (lf 22542538801160) (lf 811075) (lf 132507057627309)) (node (node (lf 1204243) (lf 13893025846) (lf 1204243) (lf 1204243)) (lf 7449468971) (lf 14832738445) (lf 1728691)) (node (node (lf 414348759850500108) (lf 16912449615) (lf 414348759850500108) (lf 414348759850500108)) (lf 12148170915) (lf 139103053766813) (lf 3211529)) (node (lf 29139809902627) (lf 1564735) (lf 131407143526567) (lf 3252619))) (node (node (node (lf 7379454313395251101828) (lf 102265856147496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560081976655523119240) (lf 1630279) (lf 69826572574767)) (node (node (lf 1237015) (lf 131953878499386) (lf 1237015) (lf 1237015)) (lf 35737416622125) (lf 132505178579089) (lf 8255135803)) (node (node (lf 4228112411) (lf 138554572243056) (lf 4228112411) (lf 4228112411)) (lf 101167217918116) (lf 6376103969) (lf 3277077)) (node (lf 95119098552483) (lf 69823216672799) (lf 132506789388457) (lf 12482723847)))) (node (node (node (node (lf 1597573) (lf 16107044871) (lf 1597573) (lf 1597573)) (lf 30239321546787) (lf 7084410014100092207262) (lf 62129722712165)) (node (node (lf 9961593105864873607174) (lf 11543371820) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064422562) (lf 745551) (lf 62129789829200)) (node (node (lf 101165338640520) (lf 1753155) (lf 101165338640520) (lf 101165338640520)) (lf 106114751783081) (lf 1108007568553951430) (lf 69826371108926)) (node (lf 4362346525) (lf 101717107974313) (lf 15772442787) (lf 3277119))) (node (node (node (lf 9463472261) (lf 1245263) (lf 9463472261) (lf 9463472261)) (lf 100617059360931) (lf 141300197695665) (lf 110016824868412175078228012)) (node (node (lf 5436219409) (lf 14362771508) (lf 5436219409) (lf 5436219409)) (lf 130303739076749) (lf 7315529805) (lf 9445818464106941382832)) (node (node (lf 120409073901723) (lf 15436677222) (lf 120409073901723) (lf 120409073901723)) (lf 1466419) (lf 14698569883) (lf 141304291786944)) (node (lf 3615787041520735256611) (lf 549473243359494170) (lf 1062977070778040516) (lf 3342675))) (node (node (node (lf 1122313) (lf 13423050780) (lf 1122313) (lf 1122313)) (lf 92919941079177) (lf 1859779) (lf 139104127393965)) (node (node (lf 1812127763) (lf 131953610063926) (lf 1812127763) (lf 1812127763)) (lf 11879702699) (lf 663631) (lf 17114783927)) (node (node (lf 121506572230797) (lf 15302574180) (lf 121506572230797) (lf 121506572230797)) (lf 12282388627) (lf 139103053652125) (lf 3195149)) (node (lf 55528894275619) (lf 69823350956091) (lf 9076870068535266394278) (lf 1245191))) (node (node (node (lf 42334217805837) (lf 13423149096) (lf 42334217805837) (lf 42334217805837)) (lf 1400875) (lf 8486430125394151096454) (lf 110621361574202983892762670)) (node (node (lf 118207768879251) (lf 13087801408) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446959) (lf 1080978823360118928) (lf 68727664902236)) (node (lf 10805829787) (lf 34088551858214) (lf 761889) (lf 3326231)) (node (lf 125905692565667) (lf 106115691405495) (lf 1049465172316979368) (lf 548871)))) (node (node (node (node (lf 1597587) (lf 17046683655) (lf 1597587) (lf 1597587)) (lf 56628540153895) (lf 1581121) (lf 59930565189677)) (node (node (lf 1302663) (lf 126455380754476) (lf 1302663) (lf 1302663)) (lf 26941055082509) (lf 12175328519692063703106) (lf 141303419363565)) (node (node (lf 32437673631771) (lf 15435874371) (lf 32437673631771) (lf 32437673631771)) (lf 97318390276241) (lf 1108007568553853078) (lf 140203773386943)) (node (lf 106113677910169) (lf 101717107875993) (lf 59930162274341) (lf 3195205))) (node (node (node (lf 13221601413) (lf 15436284006) (lf 13221601413) (lf 13221601413)) (lf 6715398561535624495238) (lf 1153027620231119008) (lf 139104127639781)) (node (node (lf 14026940557) (lf 138550545711156) (lf 14026940557) (lf 14026940557)) (lf 1062946280693907596) (lf 7315496973) (lf 811091)) (node (node (lf 981886983952621714) (lf 1753167) (lf 981886983952621714) (lf 981886983952621714)) (lf 3557187603) (lf 6241869853) (lf 3195139)) (node (lf 15235063971) (lf 105015911276699) (lf 1062977070777794724) (lf 3244397))) (node (node (node (lf 92918464454789) (lf 125354795368476) (lf 92918464454789) (lf 92918464454789)) (lf 101716168335497) (lf 125907840344261) (lf 9298240007368015970476)) (node (node (lf 12013723795) (lf 12482797626) (lf 12013723795) (lf 12013723795)) (lf 11745452199) (lf 1712335) (lf 8523849851)) (node (node (lf 990879889489084556) (lf 17047404670) (lf 990879889489084556) (lf 990879889489084556)) (lf 1482805) (lf 8523603999) (lf 3211535)) (node (lf 55528894308389) (lf 69823350956079) (lf 9076870067985174806694) (lf 11274616839))) (node (node (node (lf 95117487743109) (lf 125355600674856) (lf 95117487743109) (lf 95117487743109)) (lf 10994736881380318601250) (lf 110514274869385) (lf 132507192058031)) (node (node (lf 100615985488019) (lf 14362869824) (lf 100615985488019) (lf 100615985488019)) (lf 35737416605713) (lf 1794259) (lf 8389492828)) (node (lf 10671579287) (lf 105015777091735) (lf 1859683) (lf 3178789)) (node (lf 125905692598437) (lf 106115691372719) (lf 7449976939) (lf 1638407))))) (node (node (node (node (node (lf 548869) (lf 1695879) (lf 548869) (lf 548869)) (lf 125906229502117) (lf 105015911309487) (lf 15906726115)) (node (node (lf 918828891648401540) (lf 98967589650476) (lf 918828891648401540) (lf 918828891648401540)) (lf 129204227498147) (lf 8560226109437932765320) (lf 8855513644349823500462)) (node (node (lf 7896026205551422750854) (lf 139650862661696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 62125695639569) (lf 14832787653) (lf 16980476124)) (node (lf 14966841503) (lf 7010591510958326464662) (lf 6913024035) (lf 3195179))) (node (node (node (lf 1409359877) (lf 12080840756) (lf 1409359877) (lf 1409359877)) (lf 88859811120685952352403462) (lf 35738289045536) (lf 68727060930637)) (node (node (lf 927837191354318982) (lf 102266661453876) (lf 927837191354318982) (lf 927837191354318982)) (lf 486415151055273996) (lf 1794255) (lf 141303419347177)) (node (node (lf 87421711769747) (lf 16913031292) (lf 87421711769747) (lf 87421711769747)) (lf 106114751733905) (lf 6241869851) (lf 1148553160883421374)) (node (lf 864779649745649808) (lf 864792845495992488) (lf 59380406452260) (lf 3342663))) (node (node (node (lf 188423) (lf 94568469331996) (lf 188423) (lf 188423)) (lf 26940786663461) (lf 565315) (lf 132507057823917)) (node (node (lf 14027071633) (lf 13087719478) (lf 14027071633) (lf 14027071633)) (lf 4228259887) (lf 15906480325) (lf 2023603)) (node (node (lf 18143888187405) (lf 15436734566) (lf 18143888187405) (lf 18143888187405)) (lf 92484965266054652776169490) (lf 68725718491165) (lf 3326211)) (node (lf 15235113123) (lf 104466155389082) (lf 60480052314150) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 94569274638376) (lf 110511187435657) (lf 110511187435657)) (lf 128104984289417) (lf 13758931077) (lf 69826572574827)) (node (node (lf 1243008891726479364) (lf 14362820666) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 16040583343) (lf 7583965261) (lf 8523833435)) (node (node (lf 2214846487) (lf 131956831289446) (lf 2214846487) (lf 2214846487)) (lf 3557064724) (lf 1004422578034032798) (lf 3178773)) (node (lf 55528894275589) (lf 69823216705583) (lf 132506789404841) (lf 12080701492)))) (node (node (node (node (lf 1106053) (lf 15301927012) (lf 1106053) (lf 1106053)) (lf 8412490009117514285188) (lf 140200551866527) (lf 15772442795)) (node (node (lf 647185) (lf 11543273516) (lf 647185) (lf 647185)) (lf 129205167022243) (lf 647245) (lf 1974385)) (node (node (lf 828750302635278472) (lf 1695811) (lf 828750302635278472) (lf 828750302635278472)) (lf 97318524526761) (lf 14765670596) (lf 69827176546398)) (node (lf 4362346527) (lf 9076653869361651826838) (lf 15369789603) (lf 3178801))) (node (node (node (lf 2483200005) (lf 1245251) (lf 2483200005) (lf 2483200005)) (lf 100617059377319) (lf 141300197744817) (lf 68726792429613)) (node (node (lf 3288473609) (lf 13423247412) (lf 3288473609) (lf 3288473609)) (lf 130303739125925) (lf 1925339) (lf 9445818464107210014896)) (node (node (lf 120407060603027) (lf 1695944) (lf 120407060603027) (lf 120407060603027)) (lf 7084346957107568115856) (lf 14832853147) (lf 141304224686273)) (node (lf 2885984291) (lf 1531963) (lf 130307766132901) (lf 3293515))) (node (node (node (lf 1237127) (lf 105563585773596) (lf 1237127) (lf 1237127)) (lf 26391030841352) (lf 1614019) (lf 139104127590605)) (node (node (lf 1543675923) (lf 14362787894) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 15906480269) (lf 135255098540210)) (node (node (lf 414348759850450956) (lf 16913129596) (lf 414348759850450956) (lf 414348759850450956)) (lf 12148170899) (lf 16980353229) (lf 3227913)) (node (lf 55528088969251) (lf 35738356244535) (lf 127008828350631) (lf 3187075))) (node (node (node (lf 1155085) (lf 105564391079976) (lf 1155085) (lf 1155085)) (lf 8560118005452542083208) (lf 1468216364241534982) (lf 69826438291503)) (node (node (lf 1252017190627065862) (lf 138550948364346) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 62125695688749) (lf 132505178546321) (lf 114248139091603012690067514)) (node (node (lf 4228112407) (lf 139654083887216) (lf 4228112407) (lf 4228112407)) (lf 12148162724) (lf 778273) (lf 3326229)) (node (lf 99517145063587) (lf 96111964126363120197550110) (lf 128108474212521) (lf 12483354682)))) (node (node (node (node (lf 1204359) (lf 16107233392) (lf 1204359) (lf 1204359)) (lf 56627600613411) (lf 9371810785588751483038) (lf 68727060930667)) (node (node (lf 1302673) (lf 13892943916) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 876623) (lf 62129789829168)) (node (node (lf 828750302635278472) (lf 1753283) (lf 828750302635278472) (lf 828750302635278472)) (lf 132503030849705) (lf 999917328870719638) (lf 141304358953151)) (node (lf 4362346513) (lf 101717107974297) (lf 8634112179769926238370) (lf 3326271))) (node (node (node (lf 11074084997) (lf 1695896) (lf 11074084997) (lf 11074084997)) (lf 127005338427555) (lf 141300197630113) (lf 132507057873125)) (node (node (lf 2951695242168969035784) (lf 125356405981236) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 792728653582860428) (lf 6241755205) (lf 9445818463007429755056)) (node (node (lf 120409073868947) (lf 16107765872) (lf 120409073868947) (lf 120409073868947)) (lf 3691421747) (lf 999920078253867162) (lf 141304157569216)) (node (lf 11208532131) (lf 549473243359428634) (lf 1062977070778040484) (lf 3318163))) (node (node (node (lf 1188959098322862084) (lf 10469629980) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 128104447402149) (lf 1613893) (lf 9298240007368016167116)) (node (node (lf 5570224147) (lf 138550679928886) (lf 5570224147) (lf 5570224147)) (lf 11879702695) (lf 647239) (lf 16577781975)) (node (node (lf 121506840682637) (lf 15436791910) (lf 121506840682637) (lf 121506840682637)) (lf 12550824099) (lf 1135028616763637916) (lf 3260685)) (node (lf 29140078370853) (lf 35738356211759) (lf 8781695141208057757862) (lf 1245319))) (node (node (node (lf 9887797112474236461060) (lf 11274936360) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 32438613270563) (lf 8486466157489704943750) (lf 132507192090855)) (node (node (lf 100615985504407) (lf 13423345728) (lf 100615985504407) (lf 100615985504407)) (lf 35737416605737) (lf 1728595) (lf 8389607532)) (node (lf 10805829783) (lf 34088551858198) (lf 6241787937) (lf 3195163)) (node (lf 125906229436579) (lf 106115691405487) (lf 1080992019110232232) (lf 1597447)))) (node (node (node (node (lf 1597603) (lf 17046757502) (lf 1597603) (lf 1597603)) (lf 56628540137507) (lf 35738356162593) (lf 68726792478765)) (node (node (lf 1433735) (lf 131952938975276) (lf 1433735) (lf 1433735)) (lf 59926672416805) (lf 1695949) (lf 132507192107185)) (node (node (lf 32437539397651) (lf 15436636262) (lf 32437539397651) (lf 32437539397651)) (lf 132503030833321) (lf 9076798001593970114710) (lf 1153061708850118878)) (node (lf 88521223381137) (lf 106115288703145) (lf 59380406698052) (lf 3227973))) (node (node (node (lf 13221798021) (lf 16107372656) (lf 13221798021) (lf 13221798021)) (lf 8486285992611741450374) (lf 1153027620231053472) (lf 130307900350637)) (node (node (lf 10805715081) (lf 139650057355316) (lf 10805715081) (lf 10805715081)) (lf 1062944631225090188) (lf 14027432133) (lf 811059)) (node (node (lf 1286173) (lf 1753295) (lf 1286173) (lf 1286173)) (lf 3959873587) (lf 68725718605853) (lf 3227907)) (node (lf 11476983971) (lf 105015911211163) (lf 1892455) (lf 3309933))) (node (node (node (lf 92919001325701) (lf 126454307012636) (lf 92919001325701) (lf 92919001325701)) (lf 128105521160359) (lf 15369576645) (lf 9298226494919463764140)) (node (node (lf 12013756563) (lf 13087752250) (lf 12013756563) (lf 12013756563)) (lf 12819226795) (lf 1695943) (lf 8389615723)) (node (node (lf 120956816408716) (lf 126459138850916) (lf 120956816408716) (lf 120956816408716)) (lf 29140480991253) (lf 12913288357382577569822) (lf 3244303)) (node (lf 55528088969221) (lf 69823350956063) (lf 132506789404901) (lf 11275395112))) (node (node (node (lf 95118293082253) (lf 126455112319016) (lf 95118293082253) (lf 95118293082253)) (lf 96218878664867) (lf 128107132035269) (lf 140203907735727)) (node (node (lf 118209782145171) (lf 125357211287616) (lf 118209782145171) (lf 118209782145171)) (lf 62126769446957) (lf 1728659) (lf 141304224653533)) (node (lf 12819095707) (lf 135802102669463) (lf 6913040483) (lf 3211559)) (node (lf 99517145063557) (lf 106115691372703) (lf 7315742763) (lf 1638535))))) (node (node (node (node (node (lf 548883) (lf 1753095) (lf 548883) (lf 548883)) (lf 125905692565637) (lf 105015911309471) (lf 15906726059)) (node (node (lf 918828892453732493) (lf 100067101294636) (lf 918828892453732493) (lf 918828892453732493)) (lf 129205167038635) (lf 1044945627757707400) (lf 9372026984762365821102)) (node (node (lf 88520954929289) (lf 1638467) (lf 88520954929289) (lf 88520954929289)) (lf 62126769446929) (lf 14765670596) (lf 140754468831452)) (node (lf 8191210140627843104918) (lf 9076653869361651925158) (lf 106993846205060452603936802) (lf 3244331))) (node (node (node (lf 2483101701) (lf 12215058486) (lf 2483101701) (lf 2483101701)) (lf 96218610196643) (lf 35738289045536) (lf 68727060930605)) (node (node (lf 1187857) (lf 105565196386356) (lf 1187857) (lf 1187857)) (lf 97318390292621) (lf 1925327) (lf 141303419347121)) (node (node (lf 102815008792731) (lf 17046683715) (lf 102815008792731) (lf 102815008792731)) (lf 132504104607913) (lf 6376087635) (lf 141304359002353)) (node (lf 864779649745617040) (lf 833265998702641304) (lf 130307497681093) (lf 3162443))) (node (node (node (lf 319495) (lf 98966515908636) (lf 319495) (lf 319495)) (lf 216195324652584968) (lf 581699) (lf 139104396091597)) (node (node (lf 14027202705) (lf 13423263798) (lf 14027202705) (lf 14027202705)) (lf 7449485359) (lf 13758931085) (lf 1859795)) (node (node (lf 51129505521677) (lf 16107044943) (lf 51129505521677) (lf 51129505521677)) (lf 12282405043) (lf 16980353243) (lf 3350935)) (node (lf 8338730055520019054755) (lf 102816283967642) (lf 131407277777123) (lf 3309935))) (node (node (node (lf 110512261177481) (lf 98967321215016) (lf 110512261177481) (lf 110512261177481)) (lf 6789194545579406164104) (lf 15369543813) (lf 69826572574823)) (node (node (lf 1243022085866012676) (lf 125356808634426) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 8781505959783715651750) (lf 7583965201) (lf 8523833403)) (node (node (lf 4228128799) (lf 138553901154406) (lf 4228128799) (lf 4228128799)) (lf 101167217918116) (lf 1144036915530023070) (lf 3195157)) (node (lf 88253503491431971867082756) (lf 69823216705567) (lf 128108608430249) (lf 12214255623)))) (node (node (node (node (lf 1204357) (lf 15435874311) (lf 1204357) (lf 1204357)) (lf 8412526037914533249156) (lf 140200551833775) (lf 1071986469458690218)) (node (node (lf 647199) (lf 13087637548) (lf 647199) (lf 647199)) (lf 837765199746654370) (lf 630851) (lf 62129856946225)) (node (node (lf 87971199107208) (lf 1597519) (lf 87971199107208) (lf 87971199107208)) (lf 106114751783085) (lf 1802436) (lf 69827176546366)) (node (lf 35736342732817) (lf 9076653868811560468630) (lf 15772475619) (lf 3326257))) (node (node (node (lf 4630683653) (lf 1597592) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 141300197744801) (lf 68726792233005)) (node (node (lf 5435957257) (lf 12080242740) (lf 5435957257) (lf 5435957257)) (lf 130303739125901) (lf 1053962173398220994) (lf 8892402629997261095088)) (node (node (lf 120409073885339) (lf 1753288) (lf 120409073885339) (lf 120409073885339)) (lf 8855234388183685070992) (lf 14967070931) (lf 141304291885296)) (node (lf 6644080675) (lf 279255615845777434) (lf 128108474179749) (lf 3342667))) (node (node (node (lf 1368199) (lf 10469531676) (lf 1368199) (lf 1368199)) (lf 26391030824968) (lf 1630403) (lf 139104127590573)) (node (node (lf 1812111379) (lf 125356540198966) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 8707854109071898083468) (lf 17114783975)) (node (node (lf 88521223397517) (lf 17046683727) (lf 88521223397517) (lf 88521223397517)) (lf 12550856883) (lf 14832738461) (lf 3326217)) (node (lf 29140078338083) (lf 35738356244527) (lf 131407143297191) (lf 3195259))) (node (node (node (lf 24740957921293) (lf 11274838056) (lf 24740957921293) (lf 24740957921293)) (lf 8560118009301034123400) (lf 127008023060679) (lf 110620845065368920025317422)) (node (node (lf 87421443301523) (lf 139650460008506) (lf 87421443301523) (lf 87421443301523)) (lf 35737416622121) (lf 1080978823360118984) (lf 2072701)) (node (node (lf 6375596055) (lf 139654889193596) (lf 6375596055) (lf 6375596055)) (lf 12349513892) (lf 6376005665) (lf 3211543)) (node (lf 125905424130211) (lf 96114251527134608856825886) (lf 132506789159081) (lf 12885426183)))) (node (node (node (node (lf 1335431) (lf 16912449543) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 9371810785588483047582) (lf 62129722712109)) (node (node (lf 1433745) (lf 14362705964) (lf 1433745) (lf 1433745)) (lf 26941055131685) (lf 745539) (lf 62129789599792)) (node (node (lf 101165808427144) (lf 15301640259) (lf 101165808427144) (lf 101165808427144)) (lf 132504104607919) (lf 1108007568553951382) (lf 141304358887647)) (node (lf 88521357631641) (lf 106115288719529) (lf 1876069) (lf 3350935))) (node (node (node (lf 13221568645) (lf 1753240) (lf 13221568645) (lf 13221568645)) (lf 127005875298467) (lf 869299194036617376) (lf 139104396091627)) (node (node (lf 9731940489) (lf 126455917625396) (lf 9731940489) (lf 9731940489)) (lf 1062946280693907620) (lf 7315497029) (lf 1007715)) (node (node (lf 981871590655615122) (lf 16913072252) (lf 981871590655615122) (lf 981871590655615122)) (lf 3959857203) (lf 1810525) (lf 3162371)) (node (lf 11476967587) (lf 549471593488007194) (lf 1044961022799544484) (lf 3342687))) (node (node (node (lf 1188972292462395396) (lf 13892812828) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 101716705222823) (lf 1459208065340948484) (lf 9298240007368016167084)) (node (node (lf 3025491222364862709779) (lf 139650191573046) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819243183) (lf 778319) (lf 16577781943)) (node (node (lf 87971467575436) (lf 16107880560) (lf 87971467575436) (lf 87971467575436)) (lf 12550824083) (lf 1826911) (lf 3326221)) (node (lf 55528357437477) (lf 35738356211743) (lf 9076843046387410583718) (lf 10469212167))) (node (node (node (lf 9887797121270329483268) (lf 13892911144) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 58827831877675) (lf 114912455614661) (lf 140203907735787)) (node (node (lf 118208171548823) (lf 12885549120) (lf 118208171548823) (lf 118208171548823)) (lf 26941055115281) (lf 1522266157645053970) (lf 8389607516)) (node (lf 12819112095) (lf 30239925518358) (lf 663585) (lf 3244315)) (node (lf 99517413531813) (lf 106115691405471) (lf 1080992018976014504) (lf 1105987)))) (node (node (node (node (lf 873787397950718084) (lf 10470227996) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540203047) (lf 35738289045536) (lf 68727060930661)) (node (node (lf 1433759) (lf 138550008840236) (lf 1433759) (lf 1433759)) (lf 216197523944275980) (lf 1679555) (lf 141303419363561)) (node (node (lf 50031738724379) (lf 16107044931) (lf 50031738724379) (lf 50031738724379)) (lf 106114751766673) (lf 1794139) (lf 1153061708850118846)) (node (lf 106113677893785) (lf 106115288703129) (lf 59380406698020) (lf 3293509))) (node (node (node (lf 882795696314450053) (lf 16912679036) (lf 882795696314450053) (lf 882795696314450053)) (lf 8486322024707362447494) (lf 9445602264933327044768) (lf 139104127639725)) (node (node (lf 11879456905) (lf 102266795671606) (lf 11879456905) (lf 11879456905)) (lf 1062946280693858444) (lf 14832771277) (lf 67076786634802)) (node (node (lf 18143888236565) (lf 15301640271) (lf 18143888236565) (lf 18143888236565)) (lf 3691405347) (lf 8389369933) (lf 3252619)) (node (lf 12013854883) (lf 102816351084699) (lf 60480052543558) (lf 3162479))) (node (node (node (lf 110511187370117) (lf 131951865233436) (lf 110511187370117) (lf 110511187370117)) (lf 101716705222821) (lf 13490495621) (lf 9298240007367613317292)) (node (node (lf 945853788618670227) (lf 13423296570) (lf 945853788618670227) (lf 945853788618670227)) (lf 16040452267) (lf 1827023) (lf 8389615707)) (node (node (lf 120957017759884) (lf 131956697071716) (lf 120957017759884) (lf 120957017759884)) (lf 3557179428) (lf 140202699612375) (lf 3260687)) (node (lf 29140078338053) (lf 34638576148527) (lf 128108608659657) (lf 11543085063))) (node (node (node (lf 95118293049477) (lf 131952670539816) (lf 95118293049477) (lf 95118293049477)) (lf 102816082665643) (lf 128106595131529) (lf 140203773485287)) (node (node (lf 118209782210711) (lf 126456722931776) (lf 118209782210711) (lf 118209782210711)) (lf 62125695672337) (lf 14698602707) (lf 140754468831452)) (node (lf 14966579355) (lf 100617327796375) (lf 7181475939) (lf 3227943)) (node (lf 125906229469349) (lf 140200686117047) (lf 7449960491) (lf 647175))))) (node (node (node (node (node (lf 548899) (lf 1753223) (lf 548899) (lf 548899)) (lf 125906229436549) (lf 140200551866551) (lf 16040943843)) (node (node (lf 918828892453707908) (lf 102266124582956) (lf 918828892453707908) (lf 918828892453707908)) (lf 102816082649251) (lf 1044949476249747592) (lf 9372026984762097385646)) (node (node (lf 101715631349911) (lf 1638595) (lf 101715631349911) (lf 101715631349911)) (lf 91880723694654925561987088) (lf 1802450) (lf 2089087)) (node (lf 1318945) (lf 9076653869361651925142) (lf 15504023779) (lf 3309867))) (node (node (node (lf 4630585349) (lf 12483493946) (lf 4630585349) (lf 4630585349)) (lf 100616656707747) (lf 4362469408) (lf 62129722466349)) (node (node (lf 3288473613) (lf 12080144436) (lf 3288473613) (lf 3288473613)) (lf 130304007577771) (lf 1794243) (lf 141303419314353)) (node (node (lf 120407194837147) (lf 17047249022) (lf 120407194837147) (lf 120407194837147)) (lf 132503030800529) (lf 14967087323) (lf 141304359002305)) (node (lf 1335331) (lf 864792845495894168) (lf 130307497681061) (lf 3195211))) (node (node (node (lf 581639) (lf 100066027552796) (lf 581639) (lf 581639)) (lf 26391030841380) (lf 680003) (lf 139104396091565)) (node (node (lf 7674638256168252833928) (lf 12214460470) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243499) (lf 15906611405) (lf 1859763)) (node (node (lf 414348759850500116) (lf 16107823216) (lf 414348759850500116) (lf 414348759850500116)) (lf 12550840499) (lf 14832853149) (lf 3178761)) (node (lf 1351717) (lf 855786745484361882) (lf 128108608413863) (lf 3342703))) (node (node (node (lf 110512261243017) (lf 100066832859176) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123428) (lf 8412634141899923931268) (lf 62129856897071)) (node (node (lf 1243022086335799300) (lf 126456320278586) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 1450033) (lf 132505178579145) (lf 8255266875)) (node (node (lf 2080595991) (lf 139653412798566) (lf 2080595991) (lf 2080595991)) (lf 12349513906) (lf 778333) (lf 3227925)) (node (lf 88255274378863047984037892) (lf 69823216672815) (lf 132506789388489) (lf 12214919222)))) (node (node (node (node (lf 1335429) (lf 15436144742) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 140200551833759) (lf 1941613)) (node (node (lf 647215) (lf 13423181868) (lf 647215) (lf 647215)) (lf 1053937981860438178) (lf 876621) (lf 62129856716849)) (node (node (lf 101165808427158) (lf 1695939) (lf 101165808427158) (lf 101165808427158)) (lf 132503030849709) (lf 122609976533143) (lf 69827176415294)) (node (lf 2214830097) (lf 106115288719541) (lf 15504007331) (lf 3277107))) (node (node (node (lf 4630814725) (lf 1638552) (lf 4630814725) (lf 4630814725)) (lf 127005875314855) (lf 106115288670369) (lf 110016382146554406048989228)) (node (node (lf 3288604689) (lf 13893009460) (lf 3288604689) (lf 3288604689)) (lf 130304007577765) (lf 1679437) (lf 9445818464107209818288)) (node (node (lf 102815008776339) (lf 15302459492) (lf 102815008776339) (lf 102815008776339)) (lf 8855301943827497287824) (lf 14967070875) (lf 141304291885248)) (node (lf 2886000675) (lf 549473243359494186) (lf 130307497435301) (lf 3227987))) (node (node (node (lf 1630343) (lf 13087506460) (lf 1630343) (lf 1630343)) (lf 97318121824421) (lf 1728707) (lf 130307497500845)) (node (node (lf 5570207763) (lf 126456051843126) (lf 5570207763) (lf 5570207763)) (lf 7449600047) (lf 1695823) (lf 17114783959)) (node (node (lf 121506840682651) (lf 17047347326) (lf 121506840682651) (lf 121506840682651)) (lf 12282388643) (lf 16980353181) (lf 3178765)) (node (lf 55528357404707) (lf 35738356244511) (lf 9076870068535266394310) (lf 3219847))) (node (node (node (lf 24740957888517) (lf 13087604776) (lf 24740957888517) (lf 24740957888517)) (lf 8560118009301034107016) (lf 7896134315035445444742) (lf 110621361578709332567638062)) (node (node (lf 100615582834835) (lf 12885450816) (lf 100615582834835) (lf 100615582834835)) (lf 62125695688745) (lf 941365585509941392) (lf 68727732019293)) (node (lf 6375858207) (lf 1499191) (lf 761937) (lf 3277079)) (node (lf 99517413499043) (lf 96114251522628260181950494) (lf 1080992019110461640) (lf 12886007872)))) (node (node (node (node (lf 1335443) (lf 16912539772) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 9371806279240076607646) (lf 68726792478821)) (node (node (lf 1695889) (lf 125355869110316) (lf 1695889) (lf 1695889)) (lf 59926403964965) (lf 876611) (lf 62129655382064)) (node (node (lf 1269787) (lf 15302418532) (lf 1269787) (lf 1269787)) (lf 106114751766697) (lf 1108003719927611542) (lf 141304358756543)) (node (lf 106113677910173) (lf 106115288719513) (lf 59930162520101) (lf 3178821))) (node (node (node (lf 11074117765) (lf 15302066276) (lf 11074117765) (lf 11074117765)) (lf 127005875364007) (lf 1153027620231119024) (lf 132507057873069)) (node (node (lf 10805715085) (lf 131953475846196) (lf 10805715085) (lf 10805715085)) (lf 8707655931444491223180) (lf 7315628109) (lf 1007667)) (node (node (lf 981886983952629915) (lf 17047289982) (lf 981886983952629915) (lf 981886983952629915)) (lf 3557187619) (lf 8389369947) (lf 3187075)) (node (lf 12013838499) (lf 4501284809600976371738) (lf 1062975421309026468) (lf 3309923))) (node (node (node (lf 84122371432581) (lf 14362574876) (lf 84122371432581) (lf 84122371432581)) (lf 97318121824393) (lf 13758963909) (lf 8855504637150434525356)) (node (node (lf 10403111059) (lf 105565599039546) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 909391) (lf 16577650871)) (node (node (lf 120957017759898) (lf 16913186940) (lf 120957017759898) (lf 120957017759898)) (lf 6863008549520194945170) (lf 8523604059) (lf 3162383)) (node (lf 29139809902597) (lf 69823350956087) (lf 9076870068535266164902) (lf 10470088732))) (node (node (node (lf 86321394720901) (lf 14362673192) (lf 86321394720901) (lf 86321394720901)) (lf 10994736874783114616866) (lf 128106595147973) (lf 140203907735783)) (node (node (lf 118209782161559) (lf 13893107776) (lf 118209782161559) (lf 118209782161559)) (lf 62125695672361) (lf 1761491) (lf 68727664902236)) (node (lf 14966595743) (lf 34088551759894) (lf 51683221176352) (lf 3326235)) (node (lf 95119098552453) (lf 140200686117051) (lf 1925227) (lf 1597575)))) (node (node (node (node (lf 1089541) (lf 11275534376) (lf 1089541) (lf 1089541)) (lf 88858040197222780681601030) (lf 4362584112) (lf 62129722662989)) (node (node (lf 1695903) (lf 139649520484396) (lf 1695903) (lf 1695903)) (lf 486415151055323172) (lf 1794253) (lf 132507192074417)) (node (node (lf 10404368998033204142098) (lf 16107724912) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 132504104607917) (lf 6376104027) (lf 1153061708849987774)) (node (lf 106113677893777) (lf 101716973658265) (lf 55531914428452) (lf 3211591))) (node (node (node (lf 1105927) (lf 17046896766) (lf 1105927) (lf 1105927)) (lf 8486322024707295297670) (lf 1153027619828400288) (lf 139104396091621)) (node (node (lf 14026940553) (lf 105565330604086) (lf 14026940553) (lf 14026940553)) (lf 3288719403) (lf 15906513101) (lf 2023651)) (node (node (lf 51129505521691) (lf 15302516836) (lf 51129505521691) (lf 51129505521691)) (lf 3691405331) (lf 6241755165) (lf 3260675)) (node (lf 15235080355) (lf 104466155454634) (lf 60480052543526) (lf 3211631))) (node (node (node (lf 110512261111941) (lf 138548935098396) (lf 110512261111941) (lf 110512261111941)) (lf 128104447385737) (lf 125907571875973) (lf 1957999)) (node (node (lf 29139004465171) (lf 12482895930) (lf 29139004465171) (lf 29139004465171)) (lf 12819226791) (lf 1958095) (lf 8389615675)) (node (node (lf 1302559) (lf 138553766936676) (lf 1302559) (lf 1302559)) (lf 3557179412) (lf 140202699612319) (lf 3293455)) (node (lf 55528894341157) (lf 34638576148511) (lf 128108608659625) (lf 11543830572))) (node (node (node (lf 112711552966797) (lf 138549740404776) (lf 112711552966797) (lf 112711552966797)) (lf 129204361732267) (lf 1044949476249747652) (lf 131407411994799)) (node (node (lf 7895918115861830975622) (lf 131954281152576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737416572945) (lf 14430134419) (lf 17181941996)) (node (lf 12819095703) (lf 105015642742935) (lf 6778806307) (lf 3309863)) (node (lf 125905424130181) (lf 140200686117039) (lf 4501501009324950700074) (lf 1695751))))))
set_option maxRecDepth 524288 in
private def p2468318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d7c5b64b7987ee10ea5bbc5e10cee1ac25bac3c913092dce0788514947b0e1c1c280f314792dc607b810e96df03bc0854b6d8d621acc2638601095914a629485270a212dae26084bd08fd2da61fd83f901452d9e26f84dd119221d44a1872116cb0f245624b6383be074c43c4b618666268a5afc44b089a11fa4fac32313e92d76206840f01452d6e07b811296b301840634b5783be20da5aac4df09b21ac25a9c62b0c4a25725a8c05d0be52d3e0748514969b161c59c4b4b81d2155428a4b498c120a3a5a3c1e905020aca5a2c28103892d0e193806504d92d0636c870e967f01ec0cd815c967b1f2c39a80088f371f243cd4b3b80ce09b23a5c7c90e952ce636686770b9d2cde32286fc940f0e545034b358a2e146427e856496670c5c21b4b3189920202597c6df165b150437a4b2b87360db23d6c7ad09312ca627b8508964f0d1c1b54b2583b20932591c20f07192c863078702963f0ccc1ba4b1d8d82141258dc54f0a0d27fe1c4838705be27fa58cc4790a112c5e28486c906d52c5636285d896270da4588c6c90a111bde35b86f6961f019c2424b0980a22c22586c33306b92c2e0ec8a129613083c1254b07833e2822582c31d061a028a581c30712fb25f40484b018c3a1bca3acc75901212bfe2bd85bc95fb01fc15d4afb81e2037257cc22f07092bde101836a95eb176c2d94af381f60e223d4c7a909312bc607b851695df083c1234aed80a20932569c0d715a52bae310859c95d303dc1c34ae787920e12572c0f707320e1a571c5df0b652b86082826495bf17b43594add81ee288256dc22707092b6623085b695af01fc15e4ad5842a0f741b84ad382f204e2568c45f0b692b3e37b86b50b392b3614282ba95970cd44d14aa18b0e177c5504ac981ee0e22563c5870da611b42ee85d4958b08641b84ac38c4a25fa560c5df04cd2afe021804506e92af62ce86b50de52aee10c824695731b2c1e384f902f204d2551c54515452ade1a683f107812ad629581349567068419183a108792ac61a3836487df02441f787918eba1f0c3c84aaf8182028a556c00901c61cd43e587629557161c22d85dd0b692aa60ff84650b692a9e339858d0b9d2a9607980a2954713e42824aa183da16ca54fc31301452a763198a9b8b1216c254cc45b0a112a5e02e845d09092a5633b822f0ba11e96194831501450b5e06082d701451cde39b87a509312a4e42884f701ee11b428b4a918af61672547c4e50d2d2a3623985e508dd2a2e1e0852f0e452a2636c86f2950f05f42978564950b1b941d74a838d6e1c3a540c67b06261ac253fc173034529f61f0837294f71adc37a4a7994ce29440514a6784fa299a53bc5350a1529d616f826c94e7116c2d84a718cca1a42537c7270dfd29b6236851a94d704a44ed4a698f4e1262533c403077d29960fe836894c71b441c34a618812102c0514a5f91f618fc47f4a5d87c2240a52dc281078929661e483c094af153c52ac4f70a0d294e1a68a51824a10141e04a0987e62822527c17114730f041e28175147129362038386949708ac201838294930a7415185fb04f1291e3628506948b0f242114a4387fe10040514a4184da06cc1374a3f87e20e1a51ec22b014528ee189826c94730b6c0514a3783da09aa51ac4f70d9e145a519c5870b6128c60f7836a945f19342d94a2d83de0d92515c1f5063609ba514c4c309821bf2513c22f04d5289633d80a2944719dc38e441d87961072510c46d0da6145a50fc6d9143b18ac3794a1b89f6142250cc6df0de9285e22d85b4942b089c1a7838894270ccc1b04a118af6167a507c727141b0ff4368871c94170074225844d0909132e15982b509960202504c3f50145281e11589fd93fa0fe4502c6c30715280e113834f0705280616a89ff82ea028a4fec3f9070527ee188822b04d927e626c84db090d27de22d89eb0b6927d618880a293e707ac1b249f187ee0f024f7c34906c927b627c850693d71b1428449e9836a082a4f3c46d0ba91dce3b687cf0ee527962f6831b04d1278e4f18317063623fa4f1c889064a226a4f0c2770f061dea4efc64d0dfd1e0e3e7878293bb0e7c1d088a493b713ec06e48db91b61fac00e49d990e224bc2f4893293af0e741cf886a93ab0c9435849d38b221b2a4e8c17d0269273e1f0870e939b199c33089cb812212643ac87cf0f4d27262558552938f13dc4e2c4530a11270e2a7870093830f5c20f49bf89ee145a4dec34b06cd26ee232850a80d701ac15e49b98b0e177c2e849b789ee14524dac54f0e0526ce30786fe936308642df49af89ee14424d6c4fb0a0d26ae0e3826e93030ff44c049a9864a066421e49a78b7e1aec1ba49a580f60af23b0c39f06d91d1604887450ec1268e0e9835c934301ec063499f83be0d724cec061105d266e0dd823e93030e842008325014601844c049998c86080c2d949978c8616ca4cac1d906b9264e19a835e93230af415c81b50521263e28086ca931b003400b820a80df052c0a3806f023604644c5c00901221ce43e787588e7b002439dc73d0e75262619a835c930f0ccc1af498581d20dca4c1c00909321cec3e487a8930309b413781b3047d25fe36f86f292fb1d5c3e5878a92f7178c117826c895312a400e4979843216fc4bbc6bb06e125d610e86670b7d25ce496897188b614124b7c2fb083d) (ReplayFast.packedGroup 6 0x8ea607c6e5181530361e8841e981719943864c09843215ec2e04c0783721b2a5f6c01117d9301632387049807155c2ac89ca962b2c5428d427384e6160c0d84c019126226c3228bf380222fca5ffc0190f852ff600d801900221f3a5fdc01b003200443eb47b58eee1ed25fcc3490fbd2fde27189ca97eb155423485128f0f17f4004c0090f0e09da5f9c01900361eca3b9c0d1023e1dcc0754bf18d8a14425f7c2f3083d2fb600d801911b52fae00d80190f912fa617b869697cf024c1964be58d9a19f42e741478a8206440a34be382f2035c0814be180f60aca5efc2f10c26272a5eec20f06ea03a412cc10d04b2043a5edc67d0b1a18325ecc34d050207a411381c50d7e0e241c280f30806028c030831904c92f5e07780ed0216292c03080a297a30fc41cb8bd5086a0c3458280f317a12f5618b83a108692f4e232803b0ca60af25e8c34d07060e1c36a83bf050208ea5d4c355175200625cbc4fb0a092de628985150da611c2546c5890d9529a61aa8353094d293e03184eb018d0ab615682ab0079266e0968ab693030cdc19c873c924f131c261850a9247213c1e0491f93d616da48dc34d080e0efa486c30d063a243248bc6c30781244e1aa89da921f21e430e887c81db0d5427d80ed025e0372486ca09014604941e149078df21bcc29d85430db61ea2478c3530789230e364850a915321040ec8858911b0ccc1b9486f86660dc22e9c5d30d7e175a427c133094d20b636483531037112c285481384fa0a043d780a2901700e404041e7967a1cf43bc87a90c52079a400c2b9056618dc321801b002208323fdc8f7050a004447b8281050a00643eb47f587fe26023f9c72916f11f8e04c8a4e803b204c00e47df902e21ba3e9c7d310591f6e3f3884e8faf1fbc3f947cf8fc61f3a3e6c8070f991f2e40787ca8f931f5c3e447c390161f0a3dec81b0f791ede3ed87b68f671f7c3d947b18ff61ec23d5c4db151912b640184ac8f2b20043d5403f807e1e52226c04f089911063fa84408fef01344cd447389b611ca237c4db08dd11c626d84708f5f200c3d7446b89a6111423544ad8fee12b200dc01b0959004600884ac80330064256401d923e0072437c923003920b6416801c909f230c00e47f391e200723e7c8a900391f36489801c8f97246c00e47c9909e00723e1c91700391ef6493801c8f6f21bc00e47b3911a00723d8c90700391ebe487801c8f57243400e47958fe60072253c4a700391136226801c8883110400e444f889e007224ec49d0039112e225801c88a3114400e47438f2a1d0a3c9c7950f251e363ca878c8f131e543c447818f2a1e023bbc7950eed1dc63ca87708ed71e543b547558f2a1d523a6c7950e9912663d9849881231ecc04840098f6600223cec7b30f391cfe3e1873e8ea71f0c3a944f58f9213d23bec7c90ef91d9e3e487668f431f243d046eb8f9e1baa3ccc7cf14d11ce63e787388f1f1f3c3cc47658f9e1d923a8c7cf0ea11d5e3e587568ebf1f2c3de46eb8f9a1baa2c2c7b70b0913d63d784f48eb71ec427a44998f5612621a1c78f068502463af80908eaf1d5c04847418eb60242004c74100111cfe39f80088e871d0c0044b7996f22e5a5c3c301170d28f61cc8a3c96bf2d545af4a79869a29e2336c4d70cd9293e04f8a4e93530e844d44b79863e2de25a1c5ed16852b3631e8acc951b11345464a67869a299a525c34d14952f3e0618a7e979b0d245184a7d867629f24fdc39513f5088e0228222843f011410f4221808a088227ac44709e9161622485848cdf135c337467189ae19c22adc4d50ab51156221845480a70104029405580820152235c04708d503ae02180ea9797101c5df42d789be0b5a516c349145901a6024806889df136427744f189b213c2276c4d909d903fe02580fe8207012c0814101809604024cdc2d9133508f6026823c8477013411d468389be1a0a11cc04d047108fe026823e8acb13742b244678896119a342c4df0d091a1e26f86868b2711442c9456389ba158a239c44d08e511be226846e8d13137c3444471889a11c25a4c2dd16912a1e26e8a8697930ff4394843c978f19945e2c57b0b7d2f0e28d893a97831b4c23685ce961f11b4587475d8eba02425bcc72916f12efe36887228f230ce419b81d70e790fae386869305de1c2c349816f06061e441f547398e7200225dec0b116052eee02c826497731a4434b86630606272a500c0c114012ede2c581c4976b1aec2ce4bb381f60e1a39ac00903ce1cd43e5877897630c6405149a186420c3c05147a785020efa3bac06313410a0e14181c48e77047c004873b0ee919b624c866d0f4e1f3c3df43bb87760aca07ec6d701fa0e1a5d7c5270e3d2eb626384c905712eae1a68ba9850a0efa5d3c6750e392e9636c86f09747207c0ec8836974307644ae4b9f80b6042a5cdc6010c0a2e6c38e4b97972e2de25cec1bf037b06f43654b9b8d860efa5ccc3f70e412e5e1fb83150e521e9409283c307821b0c1a98b490e392e56107826c97271ca433b86aa9723161c36985d88a3319f438e45138a261b0428c4b8f8db21bd25c6c6d308da14625c5c0e9171301440864b8785de0c0c5c2c3ed0f231e44048475d8f861d725c1c60f0de12e0618f819f13412dfe0ec889696fb0ccc5624b7b8a560f024d0c4eb13412db603d815496bf)) (q (ReplayFast.packedGroup 6 0x1aac55989a9144934764718d6711b92e4e2a085e30df21bd430786d9172623b229dc53b1a3934161b1835d01be038435b833714f61cf4379853b0a8634126b9c1df1ae318ac6b7c35d0d6e1bca6aecd5d10d12a9636a8aa49adb19d45064d5d83b21fa446c8d511ab91e5e59e879708a935ae53d835c944f0e645134d539aa6076443481e303a2071c46e87e911b2237c0c88421084e0b0c173882700ce238c6b388bd066632fc1af80df0e7a1cfc3a0876f060a03ac47483751ad317b410782689acf019c1cc8d6581ee04426b1c39901e6044a6b0c6d3135d357e08a81730221354e6a987e911b235761ae8363066e0ce40708b3d0f2e167c2ce84b508a9356e3be87409ab3037c39e4d57930235326aac2c5058216fa6a9c8dd0af6239c6a985e51aa221a26a9c57b11ce15e46a8886911c6209c369846d0baa26fc54b822901e2236a511c7250d9a288a6a8c6bb1329353e0e881e313021ce46a6c0df06bd352e1ae86bb0b3d351e0ec8d469a93074439e4d4783be0c226a2c5db1465350e0ec85a29333176c4cc4d418aa219143814d3f857a0acc31b82909a73067c69c4d3d8ce616345e04d3b8ce616342e84d39832e028a563c587158e1ddc5e04d0b87fa1b4421c84371a160b5a5a6c5db1699344e68986f29a4b11b46554bdf9a6e2f7c37a86f90db618b46924bdf8a6e14f468c478b86361aaa3abc3d307aa1d143ab878b17be14dc29e8cff0f5a0c2469bc6db0c361bca5efc7570f161bd437c86db0dba2f7c4e5862d06112e565ca83749a6b0c145efc62317bd34ce29b853d0f3134c610a8211131534be68886f49a5b0dd42e080e908d2145a695c3490696236a694c3d710dd090e1998243083d349e2ea820f10dd349668e8d189a4706740874d218d82142268fc5371a3b1b7437a4d1b8dea1bcc25b85370f51090e1b8824306b915a62b48b409a33107c2138cbf07a6345e0c989ca9a2b0bfc0c984269a271ad42cd4d118a6a141a687cbb506b9343630e8cd89a1705dc38f4ced833e065c5b48cec9a13166c683c6b50de1341630b87a89a0707641234d0188a6142a67ec61319f933fe1788bdf139633f636d86f28f230d8c3c8835e99f707dc03e82bd056633e6302829099e333c44434cf78cca2bfa67ac4530b3533ce35a86f499e307c410288da99df0d3c36a8235071933b6582843699d7302c35a85bc99d3144c28b8b350d92060c07e4c2783ea0d923a7c7570e9e01ca308c611184d300e27b85048dc3199460587110dc2300a673c0e90a2533962c686ca99c71424670c0350221337e2a2850699bb1b8c3854cdb88ba14225fbc4e517ed33660ec8a9099af06442bb4cd58c421a4a669c333132933462a28700998f1bfc380863d11c215146634ccf83e208142544cc186d22c4c1a58349198133362c385d4999703a42aa8b7899931b242834cc78a962fb2662c3931069330e1b586c706960d242db8cc188ca112a65fc3d5197b062c2104cbb86ea0dc439f816b0ede03aa65bc2d9196d1e9e1a987a699730d5409483c0996f06ec1474a9f864e2a7a65ac33307ae0dca659c1f5156128fe1a68a3e996311ac3d087a8995f03640814c958d6e1c32552c39716d20e141c382371549186630c8c94995b0d141c9838899571b5c07b89be99530d3c1a8844a994f075417b8aba994b0cf419f87389947009c02984550f1e1d22650c2190495327e18f843a993b18ac60a477785c208e208fc3af076217ec08f87770f59326e10387b2939b1a5c34984e509c6273264cc33b07c22b121eec3df07ba1d0264bc50106961b2a4ccc5871331269618e89a4992b15f460a4161879e05842104c93859a0b14123416182c20ec2648c2c50cd9323e2be859a95ab0cec56a4c8d8f5215fc39e4c8b8faa21344e54c898b1216da643c2ed07b2107a642c7830eb1320e36a858f046a1742640c33b158931fe1e88b408f770f84386462f8c5e12643dd4c7d87fa298a63dc34b0fb5059e0b58167076d31e655f87e498ef134426b8690989f15fc6274c758b0e17742d94a6d8da629b2639c33b06e531c62c585b698df01f401e4c6d849a06a41254c6b8446092a634c6d1068a0e3c1fe838498cf197c3064c659296006c00880190fbd318e2aa870e98c318fc37e4bff98b62ffa62fcbfb0c8a23fa62ec6470ca2316262dc63f0c9631664a3801b0022006400e4bff92ba24fc322801b00222ffa61ec6471879315e44d863f112d315642e863f10b1314e17b8301111131461f483e70eb1313e0e5859c989b0d141c7836496470f245914c4b866a0ec2624c1910841009612380250495311e1e88bee988b30b419d88c098870d141c7836698830dac1b68345074d30fe26884d70d2930f6326895c9877113c22886ca9873253439388f4986f0b9c1234c3585da0f3420f4c339866240c39288fe98671c9c395896a986319343814c2f89ae13543854c2d888e112435e43e58dca15641f24c2b8dca0f8c334870c984b21d46124c2984020db2613c61f0f513096008801b00321eda611c6650e153086308857d0b3915b634a856d0e210f961f2870e88b311642ee85b0983f15e42ce4c1d8c721c0a60dc43f08720fec5824bfb91ee2fea5f5c01117d52dfe0e98b7e98330f641ed8740982f192c31c8bfd915e2ff260ac1d50b39304e464801b002200643ed4c1185be) (ReplayFast.packedGroup 6 0x29ec1af4e5d868e0d9a4e4c4a11391304e2a2854b1825396e213842106c60d7417f8c191cb303844c04a5b825a29a452d4e499c920db272ac3f7077d0fce1f983c29ca7119446144bf8d6212fc3554e178bce385a3f3c7e71c9f141c27b88ca9c970cd41da835d052e1bca722c1f306d538de03e82bc98f70d2463d47e78fce22842a38e451c963954729834906961f6c412839d06da38dc7278037021605e40aa4e538fce394c4504e5781221f1272ac3471ca738f41b34e5187e60a241df4e4f86da0d9c4de834902721f6c01b81549c930d9c4de86c906921f6c6a9c03b0a111f9e7258e510fce0c5421d83ff1c9d1f9e72485350fce23246a980a31be2394a6a9ce4b1caa0b9c192831f10ce354c41288cb01ea2bb40864e559ca2392c21d84011c9d394e7288e450652393c33a86af09d62312727ce4f1c91394672487291c9f2354726c535171d392e0ce88249c93153c4694e478c6616ca722c54d0a8e304a721c27d0565390609683c09c7f18141df4077833e01dc0ae4e3d873a209271dc635182538e631a86fe9c6f01241b689bd006612a471ac34906cd2dce27f8b729c6718a4718c53d0df138be36c8c8d15121bd43148537139538b66e38385038a0b6c2094e2b83ae072439e4e298c8218cc6324e2780a61d343d14e25872e0e1a711c1ef04021f7a710ca8315892d161a9858f03d22d1270fc6490c6e319270ec12d02b5386e14286370ce6183270cc605078d14ce09685329c2f1b142d84e1593d616c2709ca731c23116c4f54e0f8a8a1bf267fc1df113d2f4e2318bd297af004c5eb4cb1888a32c25ecc01517b104ce00981328cbb136c26f85d28cab1954250865c87d730bc1f54c77860a33fa5dccc771771273661f89cc97a700e45e94bf789a22fda698c0451a612f5e1cc8bd681fb0e5407e4cb189aa32c26c7c0131b1d1e5e221879699f7003c67d4c8b90a6322a5ecc39917b127fe6dd89fe9afb177c6be4ac78bba2b1a1a0c72b0e0109ce1a08272905b0d544164bbb86322eea6edc6c31bb5120e2f584829b3b1ca46ce4af18dae2bc257ac58715e938361a5836a88b3161c22c4afb89fe2bea600cc5d18011f8e04987e295e71b5c5794dcd8dae373269ec5e11a79351631f8d4498bb18f462e4c5b8c72316a62bcc3d18ad382e3958c0497cb16345f24bf391262fca5f6c8e117d936160268d849a570d1c695480b898a202a3d5c04f0f5511ce027847288e3013c2384e0982ba055c03e81290f79381e20f8427079a064c3a04ded929e00446f64e05837608ea701c301048d38060fd83689bff357c0814dfd817601a26fdc285078937e60118aac9bef18f437f4df5897205226f9c20b06d537c630786f89bdf040c0894ded929e006c00c87bc9b43060c296856492470fcc1e281b5051d04ce0998355002e003425589231b420f126f5c6bf0b6537a61e08ab50e05379e11786d51999362e1918d8a9bcb193415e4de387e20d341c24bbb83ee2eea6cfc60f19e9279e36b8d8881fb179436a822f08da279c2ea8323062203f24f3c22f0bca367c4f34cb18aae32c26cfc6c70d7e08bc2f28d9e9bc317ac2d84a9b88b617ac54d4ddf88ca16dc38185890a8a152c0084ccd8bbe33326eec6390dfd376e364837d0a3503f636380fc88df013c23740fd96d203f40514dd9869a08ac20183849baf0e146eac6c90a21374e0ef8dd18c422a426e7c58f045217426e6c4ff01f6146a6e5c12902b537266468d1a9b8f0e240bf83849b8b1b6438545ff880e1c7213ac66104ea17fa6e1c4fb1b821b241b44dc183d607ec2274dbf8252244a6dec5090a0e13042334dbb809601341c44db986960da26dbc1c706d136d6133803304d92b6e1a78ada9b671b14285448380be117c2414d8981ae36226cfcd9f070a09b40328b689b630f64335870c83ff07fc1374daf8db2302a6d6c1eb03f61ef26d5c34913e536a647c82fb1129369e47e82fb113136963c687ac9b471d1430b86290f59368616d828e9b3f0124026826c9b3b0ffc6cdc67b0e39366630e8a909b2f31443ac85590e1d363e1a88b691b1d36561a587d69b1f363c0514d9389be137438d4d918c021a226c7c0f9070d3636033826e9b170194137441b8326106c1d781ab057e262a6c4c17901fd361e1a78235071136162e384709b07003c11d4d81869e11326bfc00d002e083205ec267017a09aa5d8c2d517612cb636c8b2c95e70d445794d7d8b0e07fc0f6844d0ba935ee1a383c097d721545f54a058602107a1c1ca050705275639589d4955f05c455745d78da6179423685d69af30b6c16f81c49aef193453749ef83e627ba6bac34b1abb0e741b34d1d803634726a9c88503a6219a68ec019002212b41ab8c3a998f117458b4c8d8db6185c3794b93841e0992559c57d19192896229850c935319942df46f78dee209a1c5c3a106460c445b480a301e60e2a37bcd5d0dee347445e47eb81de044237bcd5d1aa6235c1d086f711d61654199835d038e077c4438317198e1c9c39588ed11d21fac2dd857b0cca16fc107826704ca019c2f747eb91ce1fac03388dc8fd709bc2f288dc8def35746a988d70a821fac192831711d2221c30e81df0dee0d723f5c5410fd623a43fac61d0df11fae6ae8d5311ae209c3f585ed11b91fae5c9854111c21fac37c86f50c1e1b6447687290fea))) (q (q (ReplayFast.packedGroup 6 0x137426f8b989cfb129424d894712863a1c32d82ab1ce624fc3078e7d1cf6137c36a834d09b619742e7822f0af221d42ce81d91d053a1e25286430bb632dc32e4e7d9286251c73e88750bc63a1649589f900ce20ca73fce7f10653a0e1b588ae9cfb129424d85950cb639cc14080a1048208e473e4e818d9a364a73ec9431cfa251a58ac6d3162939fe25184a5093606742a08bea9ce739cc4a54e7d8cba39ee2f0892a9cef0d941ce88329cc30cec7304e758bda24aa739c8e10dbe39c630786f29cd7019c4954bbd9512253a5a5c5510a92006a0b6c8f7128605b45a58bbc82db23dc14081e9062e05b415a864d127d2ef644984df09ba36644a788f1115e39ac5de8e6d8c1e26d2735c8931ba624fa6ccc3f71af31c9c3904b4791ee2d1c49f8b4b0a9e2bb44a787030c1e19344498bbd83da199448587ff099e0d4c349869105ce0bf417584e30dc224ac1e485eb077e06ec1334b4b874220ca5a3c8f711e222bc0b68dd311252bb63938d9294b7083c6f148f1873636aa0b6c57b11ee1ffc267835305260a040f487a7062e39541e483f1056a253c464860f0cca2f34457833306e625d438886930d2205b45de456d9b8e3764051456792b6076445a42af96961c3a048c015001e296c14082b11af20d4c5188e7101222d145a382af0ace22e44af8d510d0d159e00a800f14b60a041588d7901222d145a3835314620abc40087a70b1e36640e281c70572183c1e485bb0ace22dc48e895d0ada1c1c36c8e7516821c3464986871a86147c2be84b30cd915b645b83c912d615b448d88ff048623422b3c01505020ac40488b45168e0d4c51882af0f4e163c6cc81c5038e0ae430783c90ace2a2445d8e5514c222941808697084a13840c38aed018d159e14082b1055e1e9c15c860f079223c45d28567168123c60488b4505622d1c00a83530502003c52d8d790f4e163c6cc81c5038e0abc15c860f0792069c09d856d1d0e246c73d8a050fda23bc45f8a13111a350c065802d155915b672a8a09033e39f473a42af86a60a04048858f1b3207143d382b1002a003c52d8d7905ce24341578a0111e205ec4d0856d0792057429a854d1cd62f6c00d4e6b883e240c47d88ff18cf18745d2456d802a1e9c1588a0111e205ec4d08353050202442c78d99038a0abc48682e7079239c40078a5b120225a4735891b12da10940ae854d0036319c2b64e6b850200543d382b1140223c40bd8091001e296c1a9858f1b3207141578e6b17b6006c2a6815c9b331e9c1e48091168a0ac45a38e7106a628c400a800f14b60a046bc820f036608cc11a82b305760b9c486860f11e205ec0518d991172340c4af4d999b32340c47d82431199366645083710d6e1bc44118535167d2ec6013879685630ac43d34b4584522d125a3c01505020d4c5a3835314622194738887f05020ae4159860f038e2ec454488809763246c5868866968f0b9c486886b077e2c1e1e4841e812302443d3468785720acc30782d5838e1672048c2b11ce22c1c16a8091002a003c52d82811af20d4c518868705720acc400860f038e366472a872c8d0f024400a82811ce20d4c518890d1cda1cca16ac2b1002a2d1c18c82d51ce623c2048c2b1002a23c40bd809117622d1a048c35314620ac44e188f11cda05ec00a800f14b60a046bc81a70d0e071c15982e705aa243405180a517420f24048841f10d502461e48e770fc2229c45988b9114a22d46d7857b1176109420388a1158a25e44ba8219067e19841bb8163012139de0ec8e7a974321f45d088b68d0f0d4c51882b113862c1c4788e6d02f600540078a5b050235e41e48e770c1e0ae4173890d0d0e107c47f4687802a003c52d8281056235e430782b9121a0f2434388791cf7281447d4687802a003c52d828105620d4c51888f11cda183c15c817b05aa028c06282bb03720f2430e887f117225942bd8b7d0b3e234c229891b0d0e183400d84cd8a9a133273bc9c31b322c1473f4d99879236642038e7710f22a4443d4e779cee39ec74088fe9cf739ec73ec53502b939de73b887e9b33366473e8e8312ba2a444b14e839d06281447e4e839b5e3a1a73fc9c307e23954504843f074a2cfc29a8e751cfb257c54889649ceb1bc435a86d90b3a2582583c015001e296c14082b11af20d4c5188a011cea0ae415988010c1e071c583818707923a14530819b103e20ec741883d1cfa39fc2b78e7a9d0b36640ba818707923a140cd80a3080639dc5448e889d0b366441e8e851d1325ac743ca0512053a166cc883b1b5e3a0e47e83010849366643c887f10fa366443d4e819cfa23f273fce7d06021a5a73ec8a51a1a23ea73bc90112d20c0473b4d7983e235e415d4e7b883e1be443f8e79860225a273bc87f11a62aec4b24e6d86a60a041df83c502f60ac400a800f14b6268473a880095b307c43278ad891e30a044784d798c7639b2158c281002a003c52d835300fe01ec00d8a0914c21644478817b14f210546bc82e30562183273ac281002a003c52d835303d22d1c5f0807f003616444788d791ce705ec0514e71802a003c52d854f0e0639be328863d0035200615c8649100139b6327801a9cd70b5448684149cd318742d14e6788ae15342824e658dfe131c380409189ae1d6404887390f8a0094180866e9cc7055c0ad80b7010539861f083709cbf) (ReplayFast.packedGroup 6 0x24ea12bcaef055222bc149891304aa242c40187ff099e128c04f8097094a126c29b853d0a822fac73a86b70dbe1b6c12b835d06be2fb43d488c9038e00ac3b38d1905ce0ad415e807d102603240714e75928e39d415488af128e242c3ff84cf1cf6250c49585e7127e37240ec835d06c628445a6c02d1301244e4a384dd09be397c37c86f5171e29ec36e86db04ae253c1ae88c9122600ac48587ff099e21bc4468b4d0352032c0f34bf184062c9a5cccbf10bb10aa61548b75868a20cc353c39306cd0aa657782551d36253c4a386a71d0621d405084a505522dd420f82f311260dac59382b506920a425bac94f09ba137c489c3c91d1d10460c987448553232474d894f1d0621d437684a3094a126c1548beb0aa6150453d84110a0d0aa657788c904aa3a6c4a789470d4e3a0c43a88030946028404f8097094a126c48982a90a6a1be437a8a7b0dbe1b7436d8bed068e2d341e483bf036a0a3c1008812969b32fc48587ff09b6133c210841f158a064c176894313962d34314893e8823136c26e84df0d8a1b0439183c9158a0dc45cc8942855321d420c80a1013e137426f85070d821c8c1e48411083e0aa41798892922713ec68884a3094a126c37a8a7b0dbe2fb40948cb916ea244a583c9c514210aa61a38b0703de08043d781291b960aa41e24b079006027c04b82bd056a01f470688128d4f0b9c35384dd09be2c1c3904e9b95de251c26d84dd125624ec41985130bc217b45b280e9128621d446483d71d3308641bb4e7d8d4a2322577c94715de39d673a88749c6f07dc71b4b5583ea2caa577cb551066251c47b86a511921294251849b15de2fb449d8e7d115e3a4e1a38d5c9d0b136c26e85129cfb136c26e833319ce0dd23b2c76501c52d564a386a516aa23226b0c4db09ba35825aac21916a939ce26d84dd09be2b141b883731286083c0748b1495df23241208e73129e1ca47408aee9ce70cec5efc4db09ba137c1f08e6114fa2b1410780e912762c544a14bbd83de08043d746a38d4624fa5b2c4db17bd096e1f8843884ab251c12d82550d47179c495425584b609544a386a31cfa224a351c2550d4624fc4a3825b1ce6183c2518c5d1c3e39ec4a18b65177939f674d893e96ab39ec4a14b3983aa3a62351c9470c1e095412d86a30d4a2d5459c4b99841e17625aac25b1cf6251a59cc93f1192090425184a50936250c10c8cd9152222bc0e38aef129e39845938bec95df23245cc8b6706762382352c4db1cf9096e12a8e730c1e251c26d84a509ba126c5aa8b3915de1a94394872b129e252c32d8e851286096c36a8e91935e24ea12dc65d0482136c05084df047206fc12d4e85927e1b6425184a509363a140e381d9115e1bc42a082b3189a2fac03e88c906d632646954aef927e183c26c84df0d620b9c18f889303aa2bbc742894295df24fc44981d515dd3a16548893e9cfb20cc5efccab12752ce612a8b55127e0904739860f128e136c25180a109ba137c5ef8c5d1c3e39f44a78b6512862ce432e86cd0d8a163c391823906fe2f0a5b2c0a1013e137426f8a9103b222bc5b286c3068a0d1c208872296cb128c252849b0de61adc36f825717da23245b283be9cfb183c4a384a304aa2d545ef8c5d1512387a6acc7070e5d2f7e47b893f0c1e224c0ea82f31522250c577caef0cb92d5612a860f128e128c3218c5b1126252c5aa88f705e6242c3ff84cf0de6095c5ef88c896ab2a244a78729173225fc47049f983b209224eacd590f51095e25184a509ba126c26f86df0db22fb45e5894e84ab251c12a88750636136426f8257128e1a8c74845a781960dd212ac25510e911fe23f892a84ab251c12a86a31d0911fe03389f885ab0be44e5425b8b9e1b4c49d4255928e136426f825511ee0c9412bce750d6109564a3847f04aa24fc2f48b5504ae3a4a12ac41904aa224c30784a50936165432d82d50b4e2754457425584b609545aa42d58142027c26e84df129e3aa43908ea10d9a104416a894293ab077c54889430bc608bc5aa88c905ce27022d3ce7516aa093c2d3836509b6028426f86c7068a0d242e7823e8b4f093c361836488ff224c4a384a50936275432d8e7d0b4e11fa74ec3c90e4539f6252849b0cb63a742f484db09ba24ec28886c51cf93a7635f847f8bd2136c26c892b08fe16bc73e4e978e42253a4eac9471d2e250c30784a3094a2ffc16a88e113aa23dc75588c91d3e23241e5833b0c1e1c9474e4ead81d22f0a755ce971286183c7538e95115d3aa63928d929d4f0e44752c34506cd3a8e36b893a9d431b446c94e9f91c223dc050809f09ba137c1b7833b079610443908e9d929e1b941d7841f052a2a4274ac57b1d29275626c84df13a90b5630782d493ab39d44ea42d58af63a54457834705aa0daa74ac1df0b3939ce4a384a3014212947398c5d18022ffc1478cb7038206d43078e9510ea075474e865d1d313a7643a8e9b83aa183c73d8e999522250a74ace9512863a5e2f1865c9d2b183c54881df115e0d94745c39f106539ce4a380a1094a126c739828f0cb606d40e18e8a9d2727e44954e919d0a21d2747c7231d1b1b3c49d4e8b92563a262f38a169cfb285c4954e739cfa251c321893f0af6252c1558e730c1e242c2678b27115e2af42cd86f90de632340f184b30dba1ea4743c79b08a93a0e73a89469733)) (q (ReplayFast.packedGroup 6 0x1a94464841511ee0c0409b83a3140a109c4e08187129e3a7441986cd0d9e250c081821918ea042a09bc255082a23dc18086a5119204dc25184a50936107c1e483cb1af62fb220ac145026e129420a88af08fe0d1c409880316ce248c1e14813828a10544578bbd10071054457847f068e39da23fc8e108fe095436f86f30c4a224c0a2861d127e39ec3078415115e200c661441588fe105447086df13a9105635288c906662d4435288c9026e090426d84dd0782245c36484151286086440949d5866a04dc12a847f0946129424d86f30c46184c4c9835d143207240eb853513aa27c45f549d588fe242c3ff84cf0a7627524f8ce7f02ad244e22985a2828b11fc12a89130c3a189449f889316720d540a28af7115d051623f8a6311ee2ce409b835513e2253c36c8bcb0192242c3ff8e2b02892f2e12a847f19fa242c2678d1a828b136c26e835d0666051259cc47f04aa244c31288930c3a24fc3118cfd0192242c3ff84cf11c21b7c37a8bcb115e0cd4725835d0a462ce25e5c34b15ed298e23f825512261894449861d127e183c00b82410d16028404b84a508320cbc53188e105220ad40e38203131222ba531c2550602107c1e4813706aa0f02489c47f04aa04dc25184a509361bcc54486df129e2fb41aa83c113e20f24739423d8c46150c37c41459226232209bc4a50946126c09b8bed1066095423f809f047a2fac09a835514c622bc5e5893f15ee0dac6ba889318a6071c47b86250546109c0a286f8979708f404f84a3026a032424d84a517d6095423f861d189e242c3ff84cf1a262af4483802f0e79298e04f84a3026a032424d84a517d604dc5f6825508fe242c3ff84cf09ba137c67e853b14c6253c5e588c906660d7471589070c461ea2531cb2d08fd08f653188af1d022324199823d16a30f24754423d894a128c24d813717da298c7408255025220cc120823d11ee39d41d18301084e253c0c38d93021d08f625284a3093604dc5f68a63115e2d444498e8111920ccc23f825502521ffc26784dd09be08f438387230f4e1b343d7894300fa34345be8219127e0dd473d816b08ca2e1c01e8c7580a2092a5a8c47f04aa18946cc423d929e11fc36c8833033a1294251849b026e2fb4094823d0de214d43d38eaa90273ab41ba423d9d021294251849b026e2fb423f8255025220cc12088030142027c04b860f0c3a24fc73d8b5110261ebc1a9858b038a08f463a892a96a3090412a868b00fa11942dc85b7007a161c5a84e81894a128c24d813717da04a426e84df1796253c73a83f11d0139d623f825504821a2c40180a1013e025c1978a890c1e1874312893f112639ec73a4e81894a128c24d813717da137c26e8bcb08fe095441986ed0d1606741cb872d0871364e23f8255094a128c24d813717da1bb434584dd09be2f2c5f186cf1b261c8c1fb873294c73a041e48a629d0320cc25284a3093604dc5f68e9304aa39ce50288f694c71294251849b026e2fb41a3812906d62d9c1df41379066045c12a84a3013e0eac09b813915a6032406d8e4b115e39cc47b8301083e0f241e583d11192253c1c98a629c9711fc36f825512161ffc19a8e4b13260ed41d88cfd06ba00ac0d582c7001139ce0ce839d021d366623f84dd09be074c544894f17962c344644bdf8c4a1bca5b3c0a1094a06d45de828e88ff3acc47b8b6708fe22ba58ac4db09ba137c58a4b9189ba137c1e483e11af2253a23fc47f10661b0c6ae4b678d4a23244a584db0946027c25284dd09360ccc5b38bed17be2e444498c31127611fc4198e730a261b0c1e480f10782153c09a4b9197be1a94464825509be136c17b81d3048e083c10c8943172224ea5efc93f04aa1a944648eb311ee252c26f84dd094a128c24d8b6717da36644a78d6117be250a6b0c219178d2f7e6b0893a96cf1a94464833316ce2f7c4a74b678d4a23241998eb311ee252c12087271d022d9a4f3c38513ce0e0a75cc3971d6f067421a4eb39d6639f275ac4db09be070c0dd85d89cb339641b14d5b9ab6088a5dfc4dd09be2efa759c2550832252c3458eaf129e1cc41eb82550602128c252849b13862fac0c884249d63116c5944eaf92761b3c23f4eab8f5e3a4603e815c967338ac3d4494783e6081c397c4fb089d105626d80a109be1b1c1a982390bb10cae0dd823884ab09544194257868a0e4c1b44255882a252c26f84d904aa251c12b86ad0e5e224c19588f7064a21d423f86bf125624ec5e08e13127e18ac59c447f89b61374748432b8142025c20c847f06551cbe4a3825704aa136426f86ad0d52105426d84dd063e1cbc7468e909d5339cc49d4e9d89ba137c74e4ea181de0e2274fc1d306c5105612b8255128e136426f86ad0d521cac392894f11ee0b9c20a8c0d11c13a6e1a286a6882b095c4198255128e136426f86a90e561c9420a4b65842e092a20ac4db0946028404f84dd12762d94289841501e2295c4d78135122d2ba636b8ae89d1f1c9437f4aef8796312212bcaef04ae252c4a386a51192095425184a509361bfc38187250a9e253c5f58e8387ae312273dc20503e21eba73ac2b5057a01f4409441b866a0f944c4899307a21b941d8802b083e1084066841a9b9b0d1c05084a5077e0a3c0da836a8d47014c3a5874085530bcc55d4257928e0aa44578257112635cc35149139b9a) (q (ReplayFast.packedGroup 6 0x24ee02d8399045e0e0c1c48d0b1276042a6c9c05b02212c8e20f8b230489363e2fc8c909b03157438f4d798bb21eac2e84d398bc619dc2e94b358e4e2cd25fac0e917e9347631c85b69a171b1c11785d51b6a2f5a674c5df0b0e2aa467486ca99f71c943804ced880e0d341c64ce9845e2f5c6664cc3814205b263acbc30b6906960ab815b02e602dc0d24c5f89ee399a62bc54b183715146f64bd989fe1b2a5ebc3511b012f46008801900361f3253bca7714312f2e00882089787119423084ad177f006400d844a977b006400d8ba980221f2a5cfc54b0c961bf25c8c72713852dfe2a78c3096eb162c3654b6988c2193c2dc4b5f89d62d7a5b3c54d0a3529361a68a4c96bb11742864b5180361ec25a5c34d0d952d1e47f863518bd2ce6025804f0a2d2cd66858a0c962b012c0268382960b114c5574aed8b0e07e42da4ae5836608e2560c54b17f52abe29a850c954b2d8c5bf8862953f1b1428185b6932f07e42c3899694f313dc4b8403180622d2a2b6c0310ad903f601880fc93eb00c44fa4a63806239ba400c031100102460188090856300c41584a6180622aba522c0311bbd0e2e018838a948700c468e4a3d8062363a51cc03119d928260188ce8940300c469c49ff80622a924f8c031153d27560188c1a802300c40084019806200624d0c0311751262e0188bd6929f00c4582494b80622f62486c0311219006e018801a928700c45e8493f80622da249dc0311401248e0188b5c91ef00c453048e18062290a3f9c0310fe523260188a3c915f00c44d04893806227fa42ac03116691e9601887a4906700c451c4813806229e23d7c0311411028e01880a28d4b161c3218a728cbb05540ae852b027114ce54385148a37118c28644df80622dec00c8011095a30ea26ec54f01420a1442144db9afa2b0226cc03508cd133e05f80c504d91296590859a894713f4299449b895615140b6447f98ae227432189688847163470d441d91a6153c423425588b614320b6c85f0a9a151c63240a18a9e15142a58bea812f0f44210406b869a0e22018c255006223dc03588af012e2dd4464816d11c20f2c1488893083a0b9c0508c4910a9028640981f50142383467d8bcd0f5d107603588af006223dc04b8b75119205b409b88e085230bec09b416d9246252c38188131d160d1c12a868b1026129424d8cb306ca07f432b409780d622bc0188096826f0f2c20f40979246252c12a88f70a9e21540c8841d026e204c12a80a1012e129424d88e102da0b9c17d889303ea264415a8081001e0a4220ec9231296153c42a88f70df611fc4708c4909ba137c1e483d11d2d05b620e842302da232223fc9231296153c42a88f70322095409bc1371126373417d8a44826f204c04fc1f5164d01ae12a803111ee248c4a584dd09be11fc1e4809f11c204dc29a854f10aa064421382e705f6224c03586fb0e42133c4a7406b9246252c47b819104aa1a2c26e84df0dfe1cc45df87231192245c5868117038e01ac0a4413788fe00c41e489231296095434584dd09be1c0439887230d82141a04fc47f079200c447b809f07a204dc464447f906611fc4648255006223dc21081871246252c62488550a9e25bc44988130732057403e89231296204c24d81150a1a019c618846689071b5c1a68ae488ff095401888f7083e0bc41828b0d08fe261a20bc7a108d5098e0c98305084d05b61e483d1026f2efc4a7409f806223dc4c9898904aa0f2c20f830505e211fa018c923129600c44a78e8d15d900c601883c910260954050809f0e0e04dc4708417181e1a944a1413780621c1c49d8137115e0f2426d84dd07e22324673888c826f204c050809f0736310c72e8416806320cc0b6894f00623a8c09b416d9246252c26e84df1af104de46480311246252c12a813711c22e442418a7d181e083c0748943162a24ea09bc81307421b0c20c8923129604dc12a84a30142027c25283bf0782136465b828f002e04d40ce816d086a197436982631bdd136640984a3013e2f540ce813501ae3a1449d403189b6137401884d9127e2384419898b0a360f043648bc28a37204c1d084a3013e146c1df835306aa04d43d7819d173d146e49d892312961064409813704aa136c25180a1013e129426e851b162a13fc4a18135168e06745ea828e9317204c491894b083204dc12a84a30142027c252898b17c6035c09a819d17aa27541df828f1d6a05b24eac4db09ba37524c5c4db013e13741e086c90a2232ba49fc8331246252c01888c9172224fc457888d01d2262c7358812938306745ea498b90260e84088493f90260e8449f44d98062232410784d90906238249fc8f11aea1ebc495c1fb06d91366018883311923a4c4578333041e136c26e837501d2144c49d44839246252c19d8b9106e100c601888331276136c26e80f71bb63892018c813072a24ac4a18adb09b6028425284d91bc60e141488351068a1ebc4578031090624fa018c81304aa15ec6e98893062e07dc343803104c924ae40984db09be08bc1c286c70bb1248e4918eaf129d248e49d890b89ee21d636c8d2e902704dc43a48038762107c0b086f50a4631da3ffc6251511120e241892a8d4b08bc32e85e51255133e1eb8e7c88ff00ac48587ff099e1084446886f0196058c20ac1a9131505163118e30826f095404f8241028a) (ReplayFast.packedGroup 6 0x239a2e5c845109221343ea8853083501a61a686a7006201a42e5890b916a22c436a80f7137e11b445545cb832210841e4890b0b9624e440289110805172e36a834d01ee0e344df84f70b961b2a485c80d123225042014069806201a442d88570daa2a4a40bc4f719ca0284283406980d222c452b890b117101a676b806912722014488895715122e3c76a8c870a6a14dc25b8d171bf101a61a686d701ee14cc0348a511216205a75acd510b3d205e1a68ec9102e227404887df00fa3ad40518edb824a3baa034c0f700d13b5e52b8f028807100c769ced71a9b0ce46a64403990e3b642108edb084d00c620180310b763b4c47c4ee3840e07cc22d8a1b0fad3b4e36b80f714123bf40888eff08e1396e77e88f88807100c7698403006216ec1bd8ea51cb622c26d0c57b1939100e018834d1dfa3b8c43b834d06ce0d3477e8da1080622c26d0c34d1dfa04ec4968957122222c46ed86d90ad636841e48895162a204a771c031069a3bf443b8031069a0d9c77e892d1272201448888b11e063ba442b8efb03223b8c4a84f038eea153c770870308a62544780c60f1a853bfe02e8bd69dfb1b5c07b8111021e02ec4494031806216ec1bd88f89df719344ef87311df3179c70942b1896a1e5a018c3930b7600c41bd88b0806300c41588ed286f703dc1bd4ed38ad203dc769456992ae2e3c2b488e29da716ec1bd4ecf83b22622158c031056203dc72dc8771cb604ec0848acb11b23682158c5bb05620dec43b42b1806216ec158810906f6396e42b81911aaf025c471437b8dae26fc27b84710a2a141c284852708f215940bb810c8213295c2a78ecf112900c61c9803102120de607b88b082130e4c018834d021222e445885bb0dae26fc27b846908e214542aa8b4107920e3410785c10af62a644594109872600c41a685bb11621b5c29989bf09ee1b2c02784710a2a141c28485270a961174225859117f900c601885bb10ee03dc1a686d70a6626fc27b804f08e2141c28a86cb0a12115c22e852708a216446124031806203dc07780f302120de41bd8d571cb5100e20188569cb7012c1a6892d1dd2215c49c880512221e9c53381911cb630ec05181c700f23b4622e803c9aaf04ec6ab895712222e3c6d085351bf33b4c44a4da185e6074c4d1824d06c60cdc19c80411bf1355e1a683c1077e04b449687750a9e115c38188558c0a2f42201c1910842109c17f8b2d1292248440a8e5b1832075c6ab8ed6806300c41588403125a215c49c88051222064472d8427038e0764180895112aa179c4fb44038b761b5c2018a6703760f24202885508e237340868b23830e1082201c8430fba22444458191137e13dc72d84710a12116c5524031856216ec0188403125a22544ab8a6b01222e3c3e6853516b9100e2dd80698dae01a40dd86d7080a100c027885485630bcc0e98edd05620932528c2f303a63b7459182b1830e2e22018c0311b4224b453587750a9e043422e845702ba018c3e682b1010500c61a68a510dae01a442a8031009e100a759c2ff0e8106ee1a681ba8ad71c3c2b584208807101420180a31b9a3aca6d0c18703363b7404b889511c602447684d838d922f5c578406981ee1b5c2388af110aa144c364809d012606546d0810d071a360c0344ef78f7e19ba77ac1e904ca0c2c18c80a29de710145014ef183d607ec3e64eef80b639d408581950145206e227881a9ceb01840cd810a995b065473a4c11982232b2776c643115e0af2702c34d077e0e1416c8e0480630d340184d179a6e345c76e4eeb832a0552770c7030e0218fc398403180623b820ddc1bb1dc13ba642b88951dcf064476e4ecd9d9a1c02018c3c1077e04b4145803100361c046a087309b9b01246e64b6d802604a45b680a29dcb19145fe4c718c9a31c20ddc38d03760efa771c1d91cb53b861c683bf05b208ea76fc1f3040e1f5a76ec2f3084d32165c7887f11d6311c44e457d8d7a0ec41da857d079a321413b4edb85fe306276cc189031a1d0276bce2b1cb13b561ed8cbc9da3204c0098ed09cb339641ae4ecf9d9e1c022b4c3d10ad2025a000c00101c53b4e5358091167e204c768c00b0f993b3e3818ecd8c8e1cc26c3c6d51b0d1d8e59e876294d70d340778a6a9d970b9c1594ec98daa08dc201838c8a670d4427f80fb0a660372725c58f1c953b1e1cc80f7195611c403381109d8b259452b885a9d8704a406e42a385461c7a760c0f71956338c2264ebf89ee2b744384ebd8a9639f275dc3fd072e2c5459a4e7d8022006c73e4d5b808a356a75ac0571d67066c0864eaf8c7616da4fec3971d1608dc4fe493b89ee2b7449b4389873208bc49d8ccd17ae0e22756c399045e0e0a755c4650a112dde2758b769d5308bc1c542a38ac2028a038c62700e20a8a751c22f071609b274ec55d0e453a5e2328e8d840a16da745c1a10332028a742c509006a36f251fc0f7147d3a0603181148f17178c3c54e7f818a13ba517c1f9145d39f600c87d29cf7043c08a80f500c2028a73bc3d305e2107a73ac19b014539ce008801900361f0a5edc28517b539be2a38bc292f727c44bd4e6b8d0235e23bac54f0a190c86190819b0ee9399e35480c50d55392e11a85d49c3736ec49188c8946f089c51b4def951a2f0a6efc0570229376e0318db49b9b018c0514db5833604526ccc5630e45))))) (q (q (q (ReplayFast.packedGroup 6 0x2fec1bb83c907c2235c1a3836b077e00ec560828513d12e36665870e86ef13dc01887ef117e0ddc46b86e5067629f43878ac501d2155447e8b8d16f10dde27b85070a8a13dc2848453006222fc1a3836b038e00ec56088fb1b7a0ddc764ca1111f92b061a384f70fde3b8c56080ed01e215945bc4e99821221ac01888bf09ee1424479845b19a623ea73fc1091baa23e448086d909ee34bc4804e2d946e02443eb4dd594ae23e26a9c9210db230b2642c6c909f213ec5cc84dd050a1c0c3288bea97330efc71683c4969b00a45564a878692112a518c58f102f0d4c36541098062205c084855991963b0c4ab4109902e21dc51883d7102e2d342ac88b1150e32145cc8b1b0a9e042427c87010e06311c39886450c6a2fb2642c34706d6321442b819117de10941808d530a0e1c0438184f91baa1cc26a9c5450a96254c44a8bd108462552642cb1b0eea153c2e589c309f200ec38187310416191431a801a950f0f5c5438b999892215a543c54f1dc128c674c881789ee205c518887510fd28c640b8b4d006213dc7648559146204ec59689650da6141c28489c909823194293851108da24d2518cb9914623b0c42f4a319aa613dc28385350ab20f5c5188ecd06ee36f464284f70a0e151c100807d06d635945438eeb0ac928c627b850907ae28dc1a3836b127600ec5188377944211b41bb4a3192b625943e58a1f146222626a9c4f70a0e14d46a94e798d5239fc3554d5387ae3b5c6a98b8f190a107c4cc8e789daf1564766cec312c92e662ac83d7117222d45a08555173222aa764c4f710ea234a40bc031102e219c1eb8a57189221026fcc1c7164d2d3e1a583490f861174497481780622d346fc83d70ab2312440b4a518a8a2f0a40bca57108a216c3698817068e2d3c52888489bf3295c27b88a1108e14242298ebf119a37e45938c63038e1b4c50888ce9bf32b9c6244b4d969a21dc5a68df91d3300c44654b4d80623a645a6886710fe3b0e36c83d70ad52d3627b8df90fca230446388d30db23afc46681d91aa21bcc30b8d1b06ba0d8c5a6859e9d7f142422d88c49d3300c452b8e9910ce3a0c4204e998062295c6fc87e51182231c20188469c5b05ec09a498f86aa263a6fcc3d70485375631a8c009b6b0d540948dfb0031339e10c85c3134e11a46734bc584322f1264acc9506e135963618b4f86621b245a783729aaf00940294d53946e0d1c5f8836b03e6081c5f787b2973311b45c6837781d20dda541c2cd06e10dde369837706e6083c35b8a830e1a155432f8b988137017404d4d338d863752208c18b0821345e021804506ed31fe01c8466946f0d540788a3698df17542e781b30eed318e1a38c0d06d615e40e3859e8b5716ac37f4c0d868e1b2a58ac635184915661eb855895e7081c0f987b695cf0f5c1e888bc95833b7c1b5455984322b1474c897912ee170419f8a830086135c33584450ab203ac3b6876f194a1d7417f8024946f13fc761493b9aa636f22b4c02b03522ab220bc393068a3bf44ac40c39a661d62018c0c3006224ec4ac4413866e0dee19c8aac818700c41bd89588137117c1028c6e809b0d141cc8381013500c6026834500620e64061838180ce016c024836903d607f43978dbc818701341a280310732026e3f5806b82220da4700804b03d637042258508809b00c420b8031073201ac36a804d0186104c36a83990ad203cc49680671bb6045405181871bb2355a035c06b070211cc0188399125a255c0338a370db21fac0888d5f12a2012c04d8b0112a915a61cc8111021e39d402d88930d9232a42844381870200c2035c03100d6105e20b80c311f1105e01888f907030e6436b85691ace11c2035c381082e01aa50ac22f0daa177c6be8a26882f00c40618413845e1b541cc88571162064448888051272106c4718421069a2b9a1c0c03100d60e6436a804d018608bc36a83990a9e2c6c52386c91af2371c1c282e3014601846da40c3845e1b541cc80f70ad22bcc50a8d930899026e03385ed13e22a5c209406b882e026c03586d700620e644a988570322109c173892d00ce030c1c0826d04ca17b40e3873113662a42549c067146d105e03586d708e600c420b806712a228de22d85eb0909105e36b892c81870e64088409b80d61b0458d406b80d622c401883990136030c035804d082d23262f68a92882f254c1cc857b1272201448888570836064437b8421069a0f241c288c9041e02942e084171831104e5208a0a80d700c41cc806b00ce3592061c03100d6019c04d8399009a1fac2a787751bb6357c2838a4708ba115c05186c909f230ec1158dd91192006c71682db05c6071c306860f12261dd204dc031073201340358d6708e6254403383990bd628dc243848508be282c65480ef0226030c449406b80620e64238856912590136025804d0132026c58a806b08252a4e275848694a31b946314a09860230322b4c0f7141101a62a28ac0806301a4018856911f9172e2a78ecd136915a647c8d2511e501a6034887700d200c475f887a80d33a6c0348569032231242138ed5190e0f4417f88df0fd223644518ed30e8115a603485cb14a215a40348a511162042456588e294a301a401886d701ee295c27b85150aaa29444518c7f1171294636b80f709ee14542aa8a511a4a23743fc8929120a106a528c96518fe) (ReplayFast.packedGroup 6 0x38b2751c6d51d450e2636a83888adb0d342b642758c2a09d270dc6d11c352c3e2f28b0e98e307c46384a3f8dae28fa606c347181938b635f8efa9b7736ec7164ea3872a3a8a2b4c4a10ad12ace2248ab299d31b546744ec189ee3b021c4c5df071115b66dd856c9c13024470442758dce09d273fc39f1cfd3afe0058ebe9ddf002c7774015802a3bd270dc3991c353aa636a8ea89a171b0c68540f986a203e2464c06511913c661c987ea9c030e7c7004a3f872e28fa4cbc5db132d3c5e3688b4a95db177c57646a58bb61a9256cc58b15b1349e36b8d269d3b1b3c74e4ced8da233b2526c6d11499146636685189c971b54725447f8b2a11fa714c39d06d9387e3238e1e98ff18fc71444c5898a31fa195c2d9065531ee1a28c7a945f161c5174f1580c20992789c041008a1f64180824a996b0c140c6c18d084d048e65a8421130e048c58645019e061402564c6d715913c46327863b17f93c3e32386fe8e87107c210830505e21d0a786c61d151137ce32b8605068e2e6400680171be53c2e3258bf296a300640088b5098db08045934c6b98da31aa784c1af04413c1e22184490b353c16020804504950cbe13e832e8247058c16040f981f2048c06e4f03937a3b0a77fc0610229335617d8cd4981b30345cc853107893bee2c78e0118753bb63078a909cff39fc44b4eeb83e6081c00e4ee9888a11242de4ee383aa374276bc84103f61f22579c1fd15e53b362bd8c1495f31b5457c4ec39d8607d40f581fb0f653b0e431820103de1eda280c34506c9069609481a51b96037403f85011b693afe1028eec9a4f13fc07d85148aa315446934eb383f607ac00e4e2d9b8e27c41324e0386961eca2a4c3450722309a251c549094535060f581fb0fa514ce36b85329a6704b453483c09a530b2c2df4d278c961c0a16acd3705a934760ec81d30c5d33fe31e8285056925f64be830899d715442a48e7c981f16242d94b178aa21b8e3288702820b1b8c2ab870e809312cc25b85a28063041458b8105009225b401888bb150e25844ac84f70a12114c37a86b50dbe167c6fc88ec80630414481803111aa01244b68b17150e2584591888112b224dc0338c0f09ee336c1e588ed07920ccc4cf889f129a249440c8b0d1a5e1be464681e303a21b740f387a719bf03243de4c0f8842061c08680e911192ce665f8d3705aa3462160c02b111a032c1604b23950e334c4b04b178a6a29544ac4a8792b213dc54c893693d326f41b683670d920d2449d8cdb0f79012608289e911762a1c0248958950f041448189e9117600c446a8881150e2c5c430494788b6251c5554b1783223b742138421113e0c041e483cb12d623b43238347077e35ec38182850a56152c6f64ac188b62c5c4a3c9470a112a1e2a789c30e6214943818d410c6a37b250ec2191c0527a6018810511aa240c4f48a1d10c231244ac83cb11da13dc49b8cdb161a071c292850908ae116c6f689610ad233fa50ec105082b295c4ac42c1883e108443780af058210524f4c105120600c44ac888111aa2534492881914ae21840c8824307aa0f4c3adc4271da63aca3a1c1891a9d172e3328cea870307a411482688213162468e4105821204141c085598ab223e21c0c031020a22fc4528381120223e427b88f30a12141c66d845b0a6a23ec2e589e91c5a286446b45cb9dbe22221c0c105070223e2292c4f919bd0e060188105117e295c27b83330212142428385450a962fec1c08cdb08b623ec29283e111ae15ac2b4899f111115ae0e3835c8a4b1fb44778b0d038e078c0e881df111215a446b86e50ad6149447e86d308da16346934525866615ec35e888d0e1e034c29287430eb515ae2f285ed11fa303c47f45698c7a0a1456682b5063202021c0c8f3020b042408283810ab2255c1cf892d00ce04445c7804b0a6a370c2834559873e13dc284836d06ce26f46d581fb0d862ce42254381820a00c42ac8031020a0e0445c8ec311410e0601881050ad613dc2e58e8307ae0e044a48815124215a427b8cdb0a12116c4af8a1d083623aa50eca370fbe024476f889c8b9721d449a45c7807a117449a456b91a615ac59688468ad7231436c84f71d7e2334726850d08ba0e045738a370fb6024450e888487031b642b541058b9604241cf80311a520f5c082806716460452082c5cb021224b4024c39f09ee295c28485070a8a01245438ac100d61b0c1a48d330a2a2ce4225810503f6336c766826508e2171c137406b873e0e040354ac180262b02543c1770ac901261cf8115021e012402d838101e22a1a694c8cb073e13dc46280670222336c0788c7b00d5172e01885cb11420f5c6948c49108934a62e58a571161172e6948ed7125a3a0c2b487750b96116c44a89511dbf077c5864d2994ae3b5c1eb8c490ad30ccc3ea884d06ba34a465a8987019615a276bc031119600c452b8847118a31241ed83d915ce211c0c884f70a12141c22d8c13119a211c46388c10fca109c1738d4f014a0c1417c880b11a2221431a82850571353e3ac87411a9e3962766c1151abe03040d14e99873e39fe0fa836c9c87135c26a87109bd707dc1344ccb83f237aa560c39f09fe03c4088806716f10dde1858e42855f0abc4464109821239fc1bb89e990962cb44804377821223e4084886b006222fc27b8e99114a141c28485450a96)) (q (ReplayFast.packedGroup 6 0x3c40e38a211d912b8e57188fb1e4723e475888f29d97074c3128d6e95c720a40ec89011f7a35cc44480910fde3b2c6568031081209f465c83c3077e1f5c0a7812d0d9202442ca83590482230c79a845308c63c045714ecb81220d641208fd3006215342a38f230ff61f5c48d807d0746045402880331d962c927e9c09102ba055c03e81290fad3d7603385e504d52b8e0488db50ff63d743eb49d38b0e2b8a23bc03109ee142423b87ef0d9e26bc2ae8bbf09ee336c284847709fe112c1a489d29fa313f4288855d00613ec62f18d0b15f113fe27f80f10a2d3eae2a08fb69eb710fc21b81a10f5d2a160d0843e87c704b40ad8f5b00fa29a2075c37506e205ac07541ab9f6220e2004c3e300562a141d8870d0bfa06ac06680088f0f0f8c01583e114fa3984542870d019606a43c34e87805e3a1a0c6ce77047a06341ea8faa831b33f429d823d139631dc0c64fcf98b60d727e6c6c909592efe22e8457177d3f2e79785eb15262aa40f6844c9f93225c50888989f8f14942838fc58d8212b23bfc22308aa1e743bf4fc38cce085c2e14b8d87c22e323ddc6e50f753f060e982468bff19dc2ff4fbf838e077c4f1826e9f7b262446b4fbb89ce12227dccdf911ad0bbe18182ef13953ede31286f89f6b1b6c30b86f0968313ac358468d87a2147e36c8b410e1a107c544868d0a3d3ece283850d09f611743e9472f8b0e2aac4b88aa903da1cba091c3d7106220ac3e881229f6320bc38388350da613dc2368a21135e06042b285270a0d3ebe75e87009ef31b447bc4ebd8a8a3af27d6cd370df214f43d44fab8a76107c210818918ed3ea619a899e9f4f1ebc71f4fa5850a243415c43f3940209f41f94fa18322109a6d9cdb30b6d29961a2839114c9069620c883110561f446b98fa31042209c7d086b714f637242a08981103a007c04881a50fa53e863e8882b1f46209c6b98821191a1654418835d06be071c0ec81e3174607447d086dd0db220fc7d2898303ce38c27d2c83110561f4406480df103a02443e9800b00fa3874008828512360aec15988250c1e0b9c7188d189f4337243798fa10e793e8e19a86df1312264c59786f303c607445568fa18b2e3e2a7cfc28b077d0f8e1f183af05921c327cec64f0c7600627cdc68d15753e6624f84ab0cad196e24f84ab0cb53dc617b8f709f2f00c44144dd7978e33dc6058c23041e11a41e485551bad00561138014952b1b442f18a949f2b3c0c62645338a6620d27c9c62b157937fe6ff81109e8323ec44481d510d539ae1168e6a99030f2c64040fb840e03ea009c34500260d9a662c4c30a19301e22d882e81f707cc22740138026295466240f985e63d02009c54d0a8e153c3688c43068a3a6c1b58ea71f2a13dc6038f93001a004c07c801901f62a344ed86cb0416054430186070c160ae417388af0e661c741e4841f10513e4e1a286d106d63e5427b8c071d363e4c3e94f959d3620d27c9c34506d600ec5944f91955607cc103844c81ff05cc07f48038dbe200a7c7ce8b00613e361a2838f0709395e26b8e570cdd3e2e06786bc9f13005c0e189d1078d3b461e982e9083d317637f87010a8a3172005c1f700fa0ddc00584630a9a3df4461815d0fc6028a0d2c355034938762a38e1c80bf07dc03e805e97a701f401e8bd3050a0aca737c5091cde141a607c63b181d2ece1a88bb280bf017c7684f3997863ce269cc22f1a713e1e0f682669f0b131c32c4f838da20d342038551183a390465c8c3a9f031ea436e8d1a9a93078c6a440b782b602dc0ab4c0198ba300431a889a9eff13f42ae85149efb01640fb803c9b37028c47b8d9a95bf13ac56f4c5b86660cd445e4bff98b62ffc31a895c9ef7239c407881311313de62038384945328a43258a32980b1c946024f4786d63d1c1b34c1f8c42307c3654f778796234a5d7c71d0e022ebc7bace650dfe18042564f738c120b743414e3b9cca38ec37f44ad895a006461d4f7183aa091a251c55d09453dbe0be852f0ac53d9663c88ad1ec93dae49c8f6a93a314bc4e84f6d836a2d227b5c911100a272a7b4c61d15793d9e7618b269ecb229c4e54da592fa0c243f88da49ec72acc2cf4f618c7e1bfa7afc63517d53d7603e82ba9eb7056c0ab807b1065372e6e5807f1b693d660fe87609eaf02444424f5581221f2a7a9c73d130207341ae4a2b873e17b45154f51873e397446e4f4f8bda1ac27a6c3931cb928ae0338a2a9d6b076475a4f4b868a0e4c5744f498dae1b2a7a3c1f5074d3d1644c80911b6a1f2a7a1c885012236d43ed4f4185f621f279eca311e793cfe2a28bfc9e7b1b2c6c7c3550899147e5448b8f096e147c6c74f3b8a6e186e316861b0f590eee1dd81549e7319042d84f3789f636f279ac20d0076142a5c6c6e5171a29f2799c9bd1c47388c44e4f31898a1432723c5891c8d3cbe2f589f69e5b11942864f2b85fe0632725c5870bb62bd42d88e4b1e5300ec2254f27869a2eac7208e7c94c7298c38141a5834a3c962a68f238a8e36d2790c06700b636f208fc4b7023d3c7e10383688f8f011c02285c08f031e043e34f1d91b21b946224f1b888611242cf89148b27182c0e185929877004400d8c3a9df732e43e54c959b561f22334c669042a325277ac347073e380465989bd1b561eca517c5df145d14061c9850085ab0ba416a4e2d873e) (q (ReplayFast.packedGroup 6 0x366445a887b0ace35ba79ac3a11e47019c08a4b818a0e13dc4a941ad866a286436f89890a7a14dc67e86bd093206b42c240c3879e0f340618a18934b3cbc498480b86023e8234ec067074209ba1fac3c917a90fce6a487a886ff10fc21c831d0f5d047e08f8930864302444078f250a9a151c3e58bbd00fa3e9208fcd99116a0c841bf887b03b2047c47e83f50e5625944c488e7128224644068d0510b635cc44c872912ce1b64407869d0c1e18dc32486f1177a14d409683f302ad1a766cc88b506420dfc43d811f11fa0fd40ec89410e56259448c880d1a0a216c6b988991312239c048831f0b2a203c40589a51ef61ebc21a869d074926964d2820d00662e0234ec11f11fa0fd4395896506fe21ec6cc88b5064207644a98d99116a250448c880d1a0a216c6b9889909ee336c283869d0a6a286447343f59b3222d41fa88e7066a0c841bf899510f535c60ec8d7087eb3d1479a811f11fa203c3d283f5062a3c8c21c4f45823e23f44078f351eb620e279ac37f10f60c846cc88b5023e23f441c839719a6233a763c3a11eb50a8e36788e105450dfe1bf88cf1b3222d408f88fd06660c84345893110720d7403385ed07423efa1bfc37f1071364627580950bda1ac46c88ade86ff047c47e8395101e3b1c1fe893f07f23e3c030893116860dfc0894ec79262203c08f88fd072a0c9403385ed13f63b1674584349cdf0fc475c4e13947e254a0ffc05b03fd369e1138f869b4701ec03e87af1df5202e50083f304fa053415c43218642216c4ad8fbd12a618cc27b8e6e8a470cd41da432192b624c42f383210c7e384a190c93108b604ec77c85090a1a190427c8552827f03a4088411f8832368c4b38953023e233c41c8ec710f603dc3688d99116a250448c880d027e216c7d0819118920bb41e4875b079e06ec473413f92a6047c46788391d8e21ec15b88991262366445a8919101e203452b832112ca248c7bd813f1f463fa215bc9531b3222d41798edd13463e842b88a7b1d89047e08f84191b45047e4b3811f0e4a0adc4e1885a856f047c392868b032231241e48c5d11323b7443d880f1072254c49886cf1eaa17b4033871f0cea15745de8bbf1f75047e65f8941123220344b2811f10b63e840c88c49056e3b7417c8756856f366445a895307a60f2441c833306de1a2c44c813f0a4615ac44c893112ca216c41c82e70d1625044068fbd1e6a21ec4be85ed00ce029413487f7056e202c244850d09ce154a08fc839023e239c6cc88b50666369c7a28fc71dbe256a7e3cd99116a3f6c0e9887b0bd23f1a7edcd99161a22d27e3c9f712613d166cc88b51c6b0ccc2b54da79b3222d444c8d330ad6369a699c899101e01f403d807f1e8a23dc6994da7901e387476d88af057a192431b8bbc9b3338d44b28fdb11fa36640c8885b14ae254a6ccce3512ca36643818fdb11fa3f1c328864512c6369c2134fc79c6a25947f18d990e063fbc1a38fc69b3338d44b28fdb11fa15142a5854f177a216c0c88fef1b321bfa7f7cfe31c6a25947ed88fd068e18f471f86350792258c6d384249b333f8c72e8d99073e20e26ccce3512ca3f8c72e8fdb11fa153c42d81911b3221ec1d380310e4a258c7f6c301084d3f8624f8e1d025a00dc7314e35907238d47f088991b32233c7ed88fd1fc60d1c4a08919101a0e7c43d8b27038e0bcc5f78cbf1da234541e48745077e3cec13886dd0c360a7a7f0c8391fc63f6c47e880f00620e7c593887b1fc2080c79a80ed10b632e42048cad16d93fae07881109fd33ef44ad4fe78e4a1bf27f2c5e714e53f8e7ed88fd1b32233c473811f12ca0f2c4a98a571892216a7edce35073a20e27e9c6dd0a6e1bc27bfc62517d119a61f38668818f00cc06349cf8dca273a7aac6cf0e3938d671a89bd101e0db41b38f2916213c8e74588389d3b10fc21c83fb13e939063158d129227183c4894da38e0e3f6a6ccce9b107130461c98345002e03bc6088386946f1b4443d8963060222d47d0885b146e262412388e7041e101c1a68a53071a246c72080f71ee6366251bc8b510f6159c0e98b7f11311a861cc834f044e3c5470d469d946e3d5234cc8fd060221ec6d3830505e2250448c880d09ee3b1c4678c49197e353c1e5895b11ce3aac79184711fa5148e36783c912c6157474e871f0d3a1a84392896512c60f2474e867b0aba147436789411232203c4068f7f135e03dc07a8471119e028c6e683d507a60294190848910b6116c2a0895b1b461be209fc6cf0c6e19245de855d1d3a1a6438f411f92822464068c6df07960cec1b983b102c2108437986f501a2148c09f811e96371b2458d4fe1840207bc3e54fdf825a3d127eec61d1add3f6e018883882b30fcc0ac477588b61dd27eccc1d08ca2a8c00845738c4a1be42b986969faf116c4984fd58c6619040084fd38d9e13dc27f8fd10a121f2c1a98dee9f7b3be44984ba98122101c1a68bab197239045d44f3b8dea3cec3794f9383aa3e4a79ac19112b614ec6468941123220342a086f90c521ea4795842708423b4c16188b5139620e465f8e9b119d3c8e0fc8f2e9d93148435e4ae3869207ac1b547ef8a9a115c286447795c6229412087ef1e4620a447c88f311f613dc28385090a8e11dc2298bbf1e6a23f47648f4114213cd62368be500613b2627b850908a6336c5e687d71c1a) (ReplayFast.packedGroup 6 0x26ec025801d109e006426384c3172d2f4e30282811f0a19642618c0312a926ee1de860507ee26ec27c8d0a9377249c62c865316f626ea5cdc72707ee395436186c906a60d5400e8b9b0e46180475589270ca52e6e72a835506a6007436483f7078605f44e885090096119401d80350caa253c5e9472f91fe0fdc5cd872f1caa0f0c36186c90e3e14bc677c92718b11cbe47f83f719de1c8438f872f0d9933be47f83f719de2e6c2978d0b98b2131c6624cef80960fdc48b83c10e3a0d4c16e8b49054e10ec745883a99d32c344c3890703ba037c7a94ce58452174a251c4a311d1133623184cc999b22f47ab88468fcf22fc42387e711a1320e02584a91986206a637c7d308321c1c0184c1185ee1a4a5f2c67b07fe1c822ddc5bb1b212f862dd8c108b2716ec2c9472f8b763dca004c72f001117fe2ff800897b739ac00449d393a600225e0cf5d00112ef67d88008976b3e440044a95952a00225d4c5bb1f912e0669c8008945328a40044b779e7a0022553caa700112d1672580089663373c0044b0f9c5a002257ccaf900112c266f38008945f28bc0044947928e00221c0c381001128c6518800895eb16ec7024a15942a00220ddc5bb03752bb6637800895bb34940044ac79b0e0022555cce500112a867548008937326e40044a6d97b6002251bcd0b001128ce5bb80088f171e2c0044997932e00224bdc97b0011289e756800893fb27f400445198a320022511cce900112886576800893ff2c3c00449c99d4600221c4c389001127066bc800889b7136c00446a58d4a002207ec0fd0011108e2118008933329b40044967968a00224b2cadd0011175e2eb800892c73334004495b9afa00224a9c999001125065e08008926328cc004491999de002247ecac70011239e69e8008919f34ec00448b595ea002244cca23001121ee6a2800890b7289c004483993fe002222cc4590011203e6418008901b2f940044807954200223fbcaab00111f2e5108008846708cc0044237846e0022116c22d001117362e68008845308a40044235846a0022236c46d001119e633c80088d031a04004467d8cfa0022339c673001119fe33f80088b1f163c004422f845e0022366c6cd00111b4e36980088bc7178c00445df8bbe00222f2c5e5001117c62dd85f08dab1b5400445dd8bba00222f0c5e100111e062dd87f6847716ec11d46838b761a0a11fc5bb047d17662ec80088ba7174c00445d18ba200222eac5d50011173e2e780088cef19dc00445c58b8a00222e4c5c9001116362c680088b0f161c00444738b7611ca344c5bb0d1117be2dd85ee88e316ec23845db8bb600222f9c5bb0be5159e1fb8f548a270c942f486b286ef10ec21c83170749058e0b184208643080c2c48eae81332a44017859a809f1c9c380404b8132013c0258807137e144c36785650a4e295202cc0591bd50ade1d08f5b08720c8c3d7425b872e096a08fc7810ce1035e03380f716b6281c745409b8da20ff4393871e8013035c43d8839170214d408f89631b32002447e80310602026c4738a19026e259451b88ce8137047c4b180d710f6002447e880b10b628141e482b7113220e41bb895b1df6026c49840099b3222d408f896301ae21ec5c0853512822464406800912ca3b2c37c8a1919fa1bd444c860f0c46239c36e83210f523b4c42d400986ee256c6cc88b501ae21ec5c08919101a00244678333130e268c1ae8899038e19346bb89670f0e239c4ef87cb086210ac2b347cb99fe0af426487ca8f0f1b943c3456786ee256c6cc88b501ae21ec00488cf0666268c44c835d038e20e45c0880f13be159c21a894f021e03d44a9400986ee256c6cc88b501ae21ec41c8b81001222645658e1311cd00261cb8d99116a2464407880d052635dc4b3847b11ce0cd4372835d06be071c00483c90d3206642b3894f086d1a661cb843505ce253c079810b16120e0a2b3c64d086606740d082bd148a2cc223dc94314ce3a2a1bbcd99116a047c4b180d710f620e440781d919a626941ae88cf11320cd44738a6706ee3a2c4a143779b3222d406b887b023e334c467856712ca20e447e8a37006109fe372800881af0ddc4b28b810a9e216c06b88fd023e258c6cc88b5107200c47d0869912a5035e1bb8965170215142a58bbd0a9e366445a847b12b620e408f89631232203c40683a1134a226418b863d14de035c4b388e7066a1b941ae835f038e002415a83c904fe3b124d2c99f03be18845da447b86ee25945c085450a962ef431c8a9b12610dde1bb88e717020eee29a8a1886ef2e0429a811f12c60ddc7db889886ef1bb441c8b81023e0eec01889c11b46131c1bb89c9134a194a1bbcb81098e0a4c08f880f012234cc5d483771db608fc65680a302aa0c640308b5917c23f7c13484ed08f60ab277dc0911df5368e4e08da31e2a17ac4984f159fae16e26d1c11f12c62e0429a87f512b5270608f89631b32368c45a43bb823e258c6cc88b50dda20e44e083bb1b47071c0fc8fdd12b50eee18b83a11702203c15e83bb056a13242a9827d0a563a2c55b8bd50fee3c543d749c1970214d46f843bb862e06744e08da307751f2e2a28bbc81af0a1431e83a1062e33fc15c803703d22cc43e581a100c20d5408580d71bf53dee1f8834d077d3d1627283030d2d368e048880f1b45159e4b1861d0b2a)))) (q (q (ReplayFast.packedGroup 6 0x27c21c0c93d1252134c1c088df106210642f284d709a2216c4a28c3f0d220b9c3108d791676224461c822d1c86333c1fa485b8e560c946bc4381927a134c49485e51f52224418b88311272019c34e86d313fe36441c08d3a8987134c49485e50986272441844c38986237c26989290bca26240e3883100ce216a261c03109a6101c1a684c310613786369846d0ba930be0fc89d289a724a4617894d183615ec49e86b50af2135c26984d108b63ab44a285c30d2a1a443078de10b6e21cc0e382f704322244463820503e21e544c484fb1e2e237a756cfe50c1e18fc3798948985f306c35a8c2e9d5304942b080f503093a2e1928b3a9837134c26b85bc94db18f453641a59cca1c0431e8c1a82473a2c4b64031806220a4018883f106a20bc27b81a5103a2a6441a84f7035620c43e8882b0246106c412882718920d3436b83c90d96164c1df41a5806220d40d28a57107906960188f971d46069441b4ea3906a3ac441743f387e618ba750c4750a113a760ec8d0497071b1c23288c30b6e14d45c14e8b8c3a07646b7490d873a30a218cc90d05650c2e18c830b01452b86667822b15c2281a56fcadf1dda28ca743cd9d054520ce1498f94816f02dc419815682c70ccc586835f02c60dca6c6c5ed1b1939ee1a88ea085770a1431d82ba9ce30d141c883689cd71b546f14e4b8cbe1762716c6f30d6a166c2ce823d1d0e241a709c1a11dfd38160d088e085a70b4c5724deb834220e25c0c5e51393019c4e4497b87322e044bd806708dd2ef61658244968708bc1ca8325168624fc5de4de7859e19ba6e7c4c1097a12226e1c45b15262ca42394dc18b16114259dc3a11675368e36686770e390a962c386ca82b324344a782a5024a05626cdcd3b0a112c7658e8d9983321e926c8c46d09fd2f863688be09b0f0e4c1a28f1e9afb19dc38d4d3d85e20f4c2124d338bc6174a677cbd30d9524c631c85df12612d662c686730c192cde31c8a9a87170e841138adb07160fe449f8a41199e02d405f8b588b931cac59b45c58b1e1b541a786ca854f359c2388caa826315ec61e8d4f079a355420f40598b8a1b343658a8b07820efc2e4868102620a9c02c80a2987b0f3c0c4842097930b1c14e4bc18a9e34ca5cdc91b0b263c5a530c7af07810b461688a60963b25cc21b83f9199d2be61cb8bc892e70e5c3a8c439087e0ca449f407380a601cc3a887488d470bdc7e0442b874210ac4fa865581e60e0a329c6650f75146e21a83c1024a27d2261c39915f10ee61cc822f17810b0607980a282c7058c160432d845a028a060c43905a605cc06080a281570864199837516fa05ac55d89f9058602ac35142db86fe34e40cc894e84bb0c8c5ac41c3898600e412e41bf802e0a040488b98837328fc4aa403991d223fc261803905b601dc19683b90a361b14397870100ee183c0dc801d037e255457d883a837f213c67741b98b2a06e40df81c30b1e0efc54887af085610a45d0826704ca01942f7451b92ba30f45ff858b02660072196c4c311d223fc01c82db0e5e0cb45ff84f912ba25cc4ae8a7912650ee66ae883a865b1cbc03b860f12aa13dc36586d3163a15ec67a42db80ee183c255860304ba2ffc600883b05b6357445b42db83be2a444aa826189ee1b4c365425d92d225ac042c6d91ce101de1a98355003900e616d8039078a1b246be403991fe0b6c28d84ab0942003401c863d0ca601dc09a809d012605c40428b9902f6230c1dc86fb08760cb412e826100790ee61dc88c30df610e203bc54f00ed194e22e893280733dec4688b9b116e0ccc3298465007600e432a82b3062e2e841ae46538c1e25a44b586d9001a194c03b85350de101de46180771a79194e2558b111731146e16d88ff0ca6146a5cdc00d068e0dac77582010ca9194e39787010ca610a43d7842d1bbe20ea329c72f19920efa16dc6530c0a1cbc007800d1736127c328828f013a0b6c5b3813519920f025cdc6050e5e27b462c472f8a96151462c46538c0a146e28d8c590ca613e4755451b898e146a261c8ff11d20fdc39787271736130c1e086c906a60d5400e8d7d99b624ca025c04b1d390ade02582b681af012c06b469980961a6223dc04b08f50dfe025837e9af3012c76342a380960a8a0acc04b02b135de0258f8e9a8b012c7d240098096002207dc04b01f534f60258fa687c7012c1f14bbf80962efa656c04b19592e360258b8c9a77012c7944d3980963d6a699c04b1f0534960258d9a9877012c61d4b4580962d12587c04b161d251e02589469583012c5604d0b8096370a40dc04b10352cd60258b349543012c5504ccf80963a2a660c04b1cf525ee025897a93fb012c4fe49c9809627221c4c04b071103f602580fc93eb012c4fa4a61809629821c5c04b071532a60258dc09473012c51c4a01809628025e9c04b19512e5e0258cce9073012c41c49f1809627c25bcc04b1981275602589d4909f012c4274a69809629a24a7c04b129d20b6025882c8897012c225445180961142253c04b094d282e0258a0a8953012c254444f8096113a486c04b12191276025849c9377012c5bc49438096250a49fc04b127d248e025892291ef012c47b48e1809623823f9c04b0fe522be02588ae85af012c16b47a580961e92419c04b1065204e02588128f5f012c3d740a38096028a261c60517a6) (ReplayFast.packedGroup 6 0x26f461487c89b9339244504db597260dd25ecc395045e39aa3c5c6430f150cf61a58bd883970d54530812f014506c639e8ab303960cf410881b09a8b333c08a43198122372425084ab050a36d43de807d1a8a0c6431d863d0c6e071c4b0896d12d637b429a8ace9b9337246f6ce09033a20fa6e4c54d0a8e37b20d2c1a50dfd2e2e4de8c29145a1ef24fcc33313f22e2c1ba4d4d903235346b781d103c636b637986b70d6a0d7c2cd86f901be12cc3cb4d4d9ae6249440c861d0c2e18a46a68925103228e26d2c6290c2e18746a6c53b1a9a0fca2e6c5cd0d59365e1f88ab71d72279a6c5c5eb142d361e39889de83ff07fc41f4b5b8c561be2449cb5b01ee130c4494a3b845a28ea6bec7991ded09ae26181a283ff24dc033839f03fe36b408880f112b107fe1cf8d0b1b720da41a487bd19b624da007c1fd073e003c02d81ff1b0e09ac189823e805f00bc0168362811b0e7c0464d77869e0d443de4d5b8a6e24e250ac247041e17421c4c38901de2852653c3cb02c51aa62d884bb0d51305629e85371671186e30d8e3094671ebc1df45bb864e16ea154c1d505511f8e1cd8347086e10e43f189f48f3b04743c7cca70cd30bdc0ea86210d2e1a4c1268c930c32168c27180270ce211543ce87c4823b0bdc0ea86210cd21a5c1268c150b46138c27280270d6a11543c78a328237046c08e8982997b0f3c65e4d4f88da17d269ac6d308da14a2567c61d159d34c601887309a3b18ac548473b812a13ba2fdc02b03922e142fd8523075e05a4066873a9a3701941344bf799fa3f4c5fb4d199a92165c19c86bd019e0d7a682c7a90f2226042c2c499130616147c544b7896e17e431740b7825a02da319c5870ce6391c54e86330c1a108c45681b51a7531d67238c7499d30d1436a86ca99171b346be4c85983a154400c4c77816a0992269c6d309ee134a62ec53d18a311543cd87a88ae715cc21349ad94aa26b46ff4c3f8e7a1d02004c0091f010fce00483f29873002474e41638012058a498c009126104c60048130815700240554c1b80123cea0c6c009031906b600481ac81a300240684c19801233a2061c00901852f9e0048d5a97cb00247d6461180121842177c00905dd200e00488028c37002430d49838012260a5e5c0091b492ee60048f628e8700243a14b878012353a16ac00905a925f6004897c970b002468e4b3980122ce23adc0090eb5100e0048402956700245594411801210422bec0090af9106e004841a9643002476c4b0380122c0a58ec0091c0d2b860048e2e94e700246e44a3980123412519c0091b2d27fe0048c768dc3002437049cb8012346a4cec0091a611d3e004874e92e7002468c475780121d5a4a4c00917090f7600483dc928b002460c493d8012314249cc009139518be004862e8933002424c473780121cda3ccc0090f311eb600487ac8e8b00243a2475d80121d723acc0090eb11ea600487a88e8300243a041e78012079a494c0091a69241e004890691eb00245c343ef80120fba037c00900dd06ce0d9823a915b003400b8208906702745f3483197f6006400d801118dd203600d8bca8a6320cc4b9452d9472275226bc52d0d95124e29886ca89230c8c6c5899d04dd122e1078c68811f041c1b4408d83fa36e2045c873148d0026406893d011600244a2408b8926022c047808d091612447b584f7106224a4406893d0a0e135c439c6d308da239c2948bbe901b2034418c4930922122c047808d01162ca47b5480d88b624a226bc57b18351356293852d0a0913462ee858714e50026004894909ae134430e869089a711b4288445983f62caa004c93909261244245808f011a022c26a84d10012295c6458a55032214d42bb40098012134c456883111e90026494800911ea135c26889ff101a17842f2894508b221ca4ffc6d31271203649c880d0e0e11b427b8517135e06044e4c5250ac92536243848509760042406c94d0a4a24e423684f7101a2efc2844009801222b4418c4930922122c047808d011620c47b58d5d073a35d40dbc4f706da14240db8d3a9263187471649098dbe2c0246fc5471fc1231e24f8f3891230a4c642485387422b82419c39716391fce2f68e8a8f2b0e3c41945678742384a12ec1a104b9035e1cb80d680970e5402544c3812a35da018c72b00610fd63f9872914022f946ce86c3033e298433d85671edd00261fa88f5001221cc26b84d108b2251401889c318ba214c44882f307ea3e8447a40318e4a00c222cc3010d290fd600488731252134c26b84d106b2106426185e10bba251449e81d90d2a116417382f70a9e152c2a2889107ea37dc4c48c3911be390c49c8cff050a0f24369846d09ee35fc1e189d10a21130e49484d3098616343fe879512791ff631c8a728f2b0024439892909a607644c488df106224e43698add1bc2250427b8a310eed130e22c854b0a8a0fd222cc701001221cc20c89090922122c047808d0ffa13443958c39128a2c845dc43818c961162004c38109a6161c49488310012116c7e5854b0a8a24c400c40099252134c1c085e500110fd600d801900221e521c0c4c3118e0e0447a83f511be2bbc4298a5712710fd649483811062134c01886cd127a0fd44e48945134a2244536893908da27fc7e88bbe939322643928a3311ed0fd626b84d105ce1a544a288990816)) (q (ReplayFast.packedGroup 6 0x19c0978e1b0286089c1298e9511623c6424087cd017200f20a1c39900ee1b4473d868b01ae037409e85ef00ce03e444a87ab12a2386c7bc88e31f5222c47788265018a120209ec03301f2225447c80dd12a201dc3688399045e39ec0978f7911c604c45878fa9116104c64e0865f19a904be1a2834d11623ea447140f980ee1b441cc80f9045e39ec00a86c7069e2f6c3e68bbb1246028c0798a26802b01dc1cc86d11cf6012c70d8dc7177600543e640f981f222c41a28399184d03e634580d701ba17bc03387ab0732120407c88570fde376c27840f9806623e406e895104c601dc4888805073204ec09888e3149a2f3c79140d7925a01dc06b8e1b0d920d441a78cdb0f99035e033839901ae08bc267848881af019c239848480ef03e406b8857006623e44ac804d11622444402841b11c601dc44a81df1ae6343c736895680ef01dc535809101e61f34185807d16ce07dc71b82b31c3a215206bc0d7009a22c207cc95101bb0e2449640d78066035c47c407781f200cc1cc8111021e018403b81a31de6037207cc399149629ac73a8eef01463bcc3e640d792b2025c471839901ae03bc4c58111017601da06bc959012e238c1cc80f901e6035c3e6805b022a061c261842701460b9c1158dd904ca34ec69040d7812e238c488880500660e644a5889501ae109c21082e71b520be417483db00162e1c4a885e91b4d035e0c38399022a04bc03080a2812f025c06b813d132504be113834f0732376414386bf0d8207140f68f2081f30e6406e8a03079210840c3810e81bb364c3e6404b80b6018402587cc80ef0d4452580770146037420286c1070d035e37283d1189501de0978a4b0145012e1a78e1a806701dc033804b006607b412f838b0d8224ea019c04b00ee050c07b80ef00661f3203bc07701f20a9c06b892c83d30fec32a40d781f20a9c239825113f6333c1cc8a971ac6282c4fa8a4080ef03e402583990582035c2f685eb08e610ac3f5847f0902138424187cd0096071c07c81e90d42254403b862111291a86548896114e22572241c39907fa1b4456d844f0a1111fe2f5845301ae03e402581c714222542215c47300762d742b38481097a13c2128c0ef04a10b0607c8471195624b2128c399140e333c085414380960e641288061127e0e0a025c14300963a744294143828608ac66783990ace0b04087414382860e642158ac904ca019c496437d8a4e158a0a1c399028611fc132885306fa044a23fc14313ea06646b1414386a20d3c02d80670f6103e61cc8b81045e2a8407c826500b6018441c8351069e1ec207ccaa1073203e4030825f146e20e207cc39901f2068408a40f990721b241a8834f1b3501de49980d712a9002e0058969123a2044241883b028603e444d807708fe23444da885d03223e8462483c905861a8443e875b197a23a46188bab0e5d03e641d8143090603e4350c5eb1265050e00589690286217452b895481f32474408887d01f2345476e89a317de074c74f824d048e062c19b833900460b2c61f41439266120c4fb81c715fa2c3444d88d10712050a25ace110ff9120e4ae800b12d2106440884b50526077c7d4899f1dbe23a419886bb066e0ce4468848310ba270c4da87310c1e101c2d08e3f005e195c25787968907257425a8edf11a23ea44748c4902860f2441d848312a912d60058969113601dc46884b518920f2435088e917561cbc38189ed18011a864ae84b518923e8416182e700ee234448e8811083630f47678989107625ac4be887d038e0e6435080a51c360d447608954896b002c4b4885d136a1494600400b923a204425a887d152625745d08d730d6e1b6436f889b00ee0d744b588e911a2071c203800b179221725d0c811123a2a4c4ae8a730dea1bcc3cd853d174234646a54ba1805e1152549c9551d6224ca25ac933048212d47588954896b0d6448e881112ba2e845498d6f096a185c1ae802f13020022549c95d1d6a21f21c4c0671ace2a4c23983889b4b28e45e4c1e303a2369257eca9903e2081456bc4fb089d050e48e881110fa03e45f78edd03a63a7c769814317922c82266c989197a073439e8b1d065f0be4174874080ef2c3448e881100ee329c4744077838e3ae444d84191dda024477d82bb00ee372a15dc46500fa00f470e82bb0022193c2668afd15ae02fc1974efb9136247440881630792002a776c91d1022217477b8eed10f93bde769816307a60f54590875a9ddb3ae40e38f2f12653ae644d833306b22474408895d194e23a475c896906ba058c0e381d103c62e841e4800b10ba36966d28dac8017024465c801d00fa002c70e8c59050a0acc1e1812506153ae6408891d194e23a444d8eed10ba26d42a783e31d713bb6408891d194e23a444d833306ba071c7d082e719fe1cbc52a89549db713ec22e844e9b97007479280b71b953b662c782291bc13b1e10780e9163d3b1602e810c9d732ffc76f8c009d6f0e744de884111e23b5c5954eaf87ae147a0acc85d11360564474447788ee212a756c39d1d6d3a761888cce99cb161c2ef8aa919ca129a735ce6b15623a2e4eb88290736207a735c8691656235a721cef5104138be31a8ebc9c5b208c43288a510b622da709cab111d5382631f87029c0f0f5c0b14ded945a37b26ffc0311e1d361e6c3803113bd328617f8ca09bdb) (q (ReplayFast.packedGroup 6 0x34212fc09b110a2bbc12f40dd9e561be4646853b01b916f608088828b4f086458f45a58cfa1c8a290cae307362cac4de8d3a8a33162c40b44e18b0e16d42db85db0cb1130e1a48e0287eb166c647857b0ce1079e06f81e687e700c463043eb8f0e26221d9c6db0dba1ea21c5c02300560922168c33f0b4d0a9e34983f50d210946173824a8183030421b417d956e0b447bd40a99ef60d342198a0105b2365a04dc0a90136220c1c783450766208204dc09b02fa02a41f888870792094212fc84314ae2252128c89f066a222c3ee898904fe264a0bec17d1136094444e8031015214c441042518152097c0be82a707162a94054898904a10e2e44d860f1df2223a153c09b1512227a128c88707e622520bec09b113e02a4128889d02fa225c30e897f174a221c29a82a717b2195443142a78db202a420c836f0fba36bc3328c2302de0faa0bec09b04a20e2c0be82a687d70fac349869105860fd60588b02871722743648351069e0d343d9888708ca29da153c89f054e19941c5820f0b7e15e40d6438b87ea02a2153c58704c22252128c09b07160a9c12843f5870a0e5c41043ad869e2dd2153c1c7015220841cb82a70fee223a128c17d01522624443834d156e094438182c1148e124a1c5c89709862a940be80a91312221c1a68ab7077e0944381860f1c7e2a442ce8cb70af20e141c68261072e3622128c34d077e152c2a28bf30c1606b61c586ca82fb1b5c44a409b8986094404d889b0da202a41fe888b0fba218c0d68887069a0fd444e817d17e6266c421823d847a0eb21fac727175d05f6128809b035a221c1a686d1015205f454688970956226c43183fd11161f746868c390cfa210c3918a530ac60fce51f882082fb12ac1a686d107fa13dc1f986090e46158c049817d14c10fce1a68e54835b226c368888b07ea12ac270889d0dbe242437988970c1e16241f9898908b611940e38bd30b6637bc2f984f30359138619a80a907fa1c9c50685190c0e18041ae81c7154a04242d9845b0be50fd636880a917e613e41fa87270a8a383c32b85050b4a119467743f589f2227436f8d2e84a302a412f80a907ea221c270809b11360d3425086d107fa218c48d8cb704a20e121fac4a1093e02a426183f5113a13863938e6487eb26245528bc307e71b7c379860f0ef50eb629d8ed319fa1ea204dc5bd015214845f9809b113a0fcc44b8bc30c820eb43bd8886875b190427080a907ea0d3439486d11b3a0ff46d1871f1f120eb4410477b931228640e385351b6514863948d6c87e702a404d889d07fa222c3ee83f31086208461c803310c50fce25787291b4615ec44e868b07ea221c36f833511161f741af86f30c2e1af40678989143214841f945bd81521ca436883fd0ef61c7a04dc0a90e521a2c04d8a0d0cea16f43bdc55d112916f66008bf30a961bf2270cfe5111d02a6054889b0b7a225c44785e708b62a7477c85090c8213e45f943db94aa2252054c3db09c2222462980a9049a071c502824b05963fb40b285bd112e222c3ee888f0ef61d04769884308b61dd412a8509113a14d43c8cdf1153d1dee0c98fec815322241ed84e1140a3fb444587dd01521dec4a2874b0f22008c029477b911213846298a051fda02a40b2836f0fba1dec1f782cf0d26183c1658247038e16f444b888f08b6247a3bdc7dd11120f6c2708fed015228140b28c3513121d040eb874b00a51a864da854f0c1e19565128d428b7b0f6c27081d90fba0ac22b6c031138513c639c879f0ef611ac2de85c1059a087a05ec3990daa177c1178e7b0ada256c05e42b186ba352c6878337067200bc15844e190c6130e00a8820879b0f345c3410182022c9a241cedb0a1911fe11a858f0bc23782239c1f3193510ae2f28ed8880b162c6c543db9042220c1a2839307673bf444a43ad872e00cc667823b15f207a43d2438b89ee2252080c88f038e04045608d2108a62ea43698894820304040e38ac1112a271c5d4410191be040444a838989ee0ba623687cb05d226ba080c8df068e0eb4080894707121c747b683be8713004c72e840b11ee0e244104101868e237c1d68947020232e41c543ad89ee317c5558bf287170d1c08083c1077e04940da8d3b169214341be87228203004c72e8429081623dc1c483a7020209046df8ec287130e7c031819b131a040c08642e983021592160c6391e150a9e129889484bf00cc410425381ee32ac36b84f708e2338c28a8bd715d22b2444982df03063732128c397071e208441e8ecb104503fe36486c109f613dc07f8386844f07e463b8de48367163430641759546196a0a1c31b1b1904f61e58420826311bc2ec412f868a0e4c77e895681f324b44a3895081bb18a449c40d7872603cc04e834506d2035c0ba810e81af0e0c1c381b30da901de1d686b70765005600a839901ae01dc56440d7802a03dc1cc8d931b0501de153822e809722c474c8894802b01dc368839901f2005c1a7822700963de447180151b76071c77889891161005606e8951025e035c07c8227069e15ec00a889508a62554310859a825f03e41a78227002a225403b83990da2371c06e8951006623e44bd858f0262255207cc92d01ae03e422e844a81f301dc1cc83511c3601843f540d781ae03e44aa85ed125903e606e895101ae1eac03b868b01f22254310813d0bde) (ReplayFast.packedGroup 6 0x91669b84b880e7163c228404185e6109c0c58d15083e2b2c0e9802116c2091402283ee804301041798d15083e3e8416381d30041010668a82f3084e062c02087410e96074c03980528973306c36e861b12e501ce011836280430a7414f8021097201ca449c1f90135133e35884bf017f13bc2678095017e223e520823e9117189434942758b0209d2443c8a5114e1f847688c151da21bb445387e10df2221c31686dd16712226284850708a614d468448878dea22e2109c583042626a2442ce8d0135220e4ea809a90c70fdc38e431f863e026a42ac6351dc917262a585c88f77150466b477387ea1a4a3aac0750eaa1eb21dbc3a1076e333c1ff8311086d0a365a4828d05b217420d7c859035e242442f46638736155e1208367137a0d242ab41af835e21622abced706d90ede21c843f080227d20d7c1af10c20edc40e44c98e0237dc05043b78e4e09041d08eb7108a3ea404d83171666381421f41af8992211c1f086e50676090440e8eb7108a194c53e886f139e0f9461587bb1f52155c3318773076e06bc4f08f08899300cc40e40a9872a00cc1a683f11ef62adc4f384c9015232dc31c8a9b105d13260198f7b17b2164c0b8c34d106a13dc7a440a998620c5c0fc8de50992277c1ca834d07e22adc0548cff16f610d40b880190269214e45c8e2d1145182e41e8823103a153c30548218aae33723fec18b03261d623d5c87f0eeb21dc52b884085970b3c694421f8596087a0eecbe50de63d4c35b81dd06b91d0e0878dfd022115464358015117d148627b88f88257153c04d812b11e6148460e85510e8614945e14521925e2e4449b87f90a9e270c39589330eea22ac3d58521023a21c23bac9c30e5624cc310854f0e22114c28584f7125904ae4e1812b01361dd44da860f0a9e295445889510a9e289438847dd85fa2a3a3d9ca79106904ae2a7809b025629546ea8b910e5614843d589550f66254443b880502391ece4b0878f11011eae6218e3d1c911dfe52a88f88dc3138c3bf451b8cca11ac3d187a10a3629c434980b109c61d141f486e08a3718543138cb119ba1ea2054c39501520fc41a6851a825726d42a78c1d0aa23f643a18e63178616bc095836b0692206a290c5210c151e461168264875b1b5c1d647438a9e3f6460e8aa30a16321400d844e8e23077c2d1460b8a16230c3a145cb86a63e7a2dec58d0dfe399432b42b79d3a0ada261c66518161adc2e5837317ea1c42160c22d1675026e04d888e84bf13ec27b810281bb34d412f409b8136220c06e888910420e741b386c905810f6e1ce80631a890b0666d84c2835b02741ff8f5506fa1c8204dc88f035a227c04d88850666037444483db113a1c9c2de845b173e2a8c1ae82c117e6071c64445bd81ba2224447809b110a0ccc410835d038e2a941d080671abe04444fa80e91b690f6e447809b110a0ccc1ed88970b7a0d74552860b0d4318744218b050df1182e06e88891136278c2f6869d104116f604d8e3511090f6e04d8885066615ac44783db0a6a09521edc88f08b609543c885088627149412fc6d3071106b60d6889d0136221419980dd1112222c3ee888f07b615142a58bf3112a261c27b88210a12336c22d835d154a1e1c1d0856700ce221c6af80a30222394407883530f6506b604d8885066606b444b8a890c1e0d745c781c70a6a182c6d941ad81362214199888b0fba040636c8a890c2e18a41ae8b8f1a32165c76487a881bb026c442888b0fba037444f83d702c61a8206ec1ad112e040444e809b110a106444587dd0ffa1eac44a83d507a6037444d87330c3a3d5432f8bf70d21037612f888701ba223c2de8821112a1ff409d81ad112e026c442888b0fba261c586802b038e2a940e885ed00ce2ab4168820f04d20c4c4f88cad1d51210e30e8d128ffb0f243d5c0dd04be221c04d888511161f740b185bc8d43037412f85bd110d03763ee809b110a06b444b8101113a222c421818d0832223c2a081911042108421383d507a603743508da510c6029444180670c0e0e7c53f81108d4303744be45a587a62a0a24fc975043a0f4c4bb44739aae092a080c25f110e127c080889b0e4a00c44418347112a13dc410836b14aa142429281c70a9600ec5f985a51b7a11cc07680f1139226ea2d2c45308b62ea44734101820206b64478eb11129040624f85a50df604043458cc50cad04062d2809b110a225c345825f110e222c3ee84a1095606b408088431be619c44414101835a218c44b825f110e04043508882835b169424f809b110a225c345825f110e106444587dd0f56220c33888431636106412f8887093e1a2c2d287ab1106180c71f81ad093e10643898d308f57180c1a38e3f0e861b2c38987308e8713ec654836a8b4b026c442889704be221c44587dd136a210c33888830322169421283011c86218a2d2c25f110e1f74445809b110a225c4da88430ce2220c721825f110e1f74445809b110a225c4da88430ce2220c1a38a5907921c0c2a2854b17e6127c34584190e62218c59381c7131a28744e886cd0b49127e37f888f0caa1a2c12f88871386210c04d888511161f7424f82c1112e19c44418e651c8637ca338c743196a39dc1ea8b86893f1954345849f0956151427c89710cad195637f8cd11801182e22d888e8c0f0e7c791425f8136221412f889d1116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6a43ce881e87131b44009431382e220a418983890753004c36b883486271c1c18943a78daa004a189c31310690e264128d61104a10643e8882b060f15ec3328cf712ea2084235851b0f461e843c686110d221a4c2728306855f20bc3838013104a20d427b83e10dca0abc189882319320e160d4881e84571cac3808e2f0dfd06a61cd89bd1a822caa095ce610e1a083c72540a99bee3eba02cc1711051004e0098829105e08ac41b845b00b220ec2f380a880b3004c0d4809b00b2207c41482f71886208c56588271ef609c409581d30c1e0a7a095c013105201640d4809b045620dc40f8c43104604ac5658827156e0d341f8882f08b613443d98ebd021222b46f48179037508ae1c28703070a004c414822b068220ea115c60f0b2a06a43458f990352026c02c881f05ee004c41788291d9a1a4c32f822b141e20fa115c70704550e160d4809b00b2207c0ea8013105e20a475e8545070a18d4300883b141e374411543858a8a29bc37f872b10763b8c115c389106906a6417822b035220da115c45b0c9a30c46388ebd0b12042474b8b9703f32b5c1a886ca8353016400988291886208c2ca8ba30352183c4c4882707e22eac75e87028353016400988291886208c2ca881f174635442ce40ff8c422fa202cc059105e2cdc75e87b281531cac6308a9d1d7901660098829072a20dc0d4883f105e02a449f8adb03f20164107822b147a1f4c22e8bc710760c94395843d01fe142202cc93f072a2b6c1c286c906a201620fcc0fd106902a6417801310520e541918065015208bc2f2826c8153004c41481a9105e07e441d80a9104e20fc3728837072a375c41a41f98e5616ec5a141a9802620a41ca8b3480b3336c3e9401382e220fc00988230352209c203834d074e20ec0fc8837134a026c1e08bab0f4e3af435487030dc6207473e880b09f22a2c4278493103e2e6c02c41f98352209c0b8883f03f22f0440e41f9874e20ec0d488270322109c173830105f6207c04d81f9186233fc75e43a782e220fc0d48827080e004c392871d0cea0e9c41b8ebd18c10e9e0b8883f080e1c7432f871f0bfe0d3420c857b105e16fc1078ced1ef206041d489f11a4a17b456f81c71a3506a600988230352033e40e854f066a05c43e8882b06be32f44c4802b074e20ec13183cf01362c5c4da8b7f0c1e18f441b8e7d03a22a8c5568453019e03342cd86b50af90f3e4c481c703be2b2c41b881f1e5e20ba1d3c83f0e4a30146308b57013506a60098823066a05c441f87d1105606441d3842708420d7c1e482c3079e038406f8989099a026c0d4883b0e4a191c38e8e0f11ee19d473e41a9813609040c88171107e1f444158305170e1d1441b8735145e160c0d485bf0cbe1a3c33087230aaa15dc29c853f0f590e9e0c887d11056207c213842105da0f3c3ad40139d4e207c1d3883b06023e840b8883f00262072354cb171e4d0e9e0b8883f0e4a0e9c40e8ee70c833c3c04d43cd85f6109a1d7c93f086d0afe61e83cc82c30cec1e586df084204dc05783af02c20afc4be45fb83be0ac22ccc53d0bf515b62ed86410d5114ce2f089408a3f183c31285b7094b080c04d43d9840e177456843a799f61c9471c8cea85170a2c5cc435b8c6a191441841ab8db236c41ec851e82e30d6c0b8883b0356208c0188faf0356208c1ad8171107600c471c41ab8b3206ac1d3817110760d6c2528ebd0c6a20bc54d8837106a13dc66d854f103a28440e385331c1a1f4a299c4f70692164436586d71d062092252c35b035620d4601882f08b620dc2bd84a4874f0d6c0b8883b03561c1c20c881f0ada208c2cc83a7106a300c417845b106e28440ea809b0c8e1c0a1d3cebd106a13dc4178cdb12961f4c54c834b0a6620dc1d38db71421252e27b8635103e0d242c88fe50d9620dc36b8a11074e07542dcca2d0135166622985b88adb207c1ad817110761f44415856d080620721adc83d151206ac41e835b1296256c229881f106e368404d84190fa216644b882b1104525c65e685091882080456b495b906e106450881c717463104411494b907a1b640b8883b0de62e3c3078535180e141470b882e86b720f41ad87979d4620da2dccb2910690d6e20c87d110562a24315809b06b620940688e07104e208c1a38f4686b720d4544862b013618a43e8882b09ee1524411810106720cdc1ad802f0f2d0d6e3e8882b03560404508835b1a22397a0b8c171107a16e4786883682e3252c0d58171104e0f4460549459862026a0b8c94b0d1606ac3838419128a05c441245b98d1616e24a5c94b104a1b6441e86e5104e1a2c383841902e31cc40b886ff0e02180c75e494b83560f5c2618834928b0f5c605409f8136027c413440589ee13ec56b846f12b610122dcc5b90e0e1064398883b128a207c18087d1105620f42f5ca89084e188c30981930316321c6ad8b8e8b7320ec4a5883d105e1ffc22d85eb013607e404285b892971c1c20c8731128b1c046ee8ebc8c87190c04d492394d21b2a48fc2fb1f422072162c697058a1a4248dc015114123de2a58fe691bf17a4665489f8bd607e434e489d8b1a1b4c31a86010bb2353c2e8489b8c021bfa44bc39d1aea3bac1b6489590f6294463046a58d4a026a0f8c1f10135186e54c82550d9213ec27c84c7187512e600d801100321132163cad70a0d) (ReplayFast.packedGroup 6 0x16065aa809a8a370b8c341448791fe121442e819111d2121c09e88d089e30ed44aa44879076002c02688b685170e7c14542838b220a0a242c83b090a0e7c1d0847c890b121445b828b85160db2242c00b11fe0674791893288fb23fc1efc00b116d0f3e0fe8ab0851726f475942898a9e15142a58289002e0d4c145801a85130e8427b85670a120b3c3d7828900ce336c08880f108950b3e1d0809d03323302144c5650146027427b89bb01e22ad448b83c3135e0a24008844c84fb09f404d42b7856e35e2166c727076d08ce132826700ce17ba10ec2cd059e21ba071c0e303c615ec646821d0df2166c7e98f0718b908760718c8d03c607440e38edf013602ac1998abf0c3a18a41198aad0202002416887a11a32087423586dd1afa2bfa119c86d10561984482891d00ce083c4f240e386662afc15840b98ed6038a055c333157e08640558b0a816f232c46284f719b602e446087e5118a20941198867079e234c6e188cd1ae60f7c0f388470fde33247d188bd016e3d0a0f3cd730a8228e47da8e5f0df214ec0e881e303cd0f7e4338dc3119a234c6b988c10fca14d41ef8fb5143207440f188bd08fa211c6d68e5f0a76079a23ec7ef0a8e3d0a1efcdc3119a234c6b988c10fca28e442387ef0a8e3d0c7e743cf8466219c05c88cb09ee231452b8a5518262cdc4668b070af6211c43388c10fca071c0ef81d103c6026c2b48c5b06be037c27842339196231405c84f70a12114c22d88cd01bb076450840b9919613dc462882508da1b4c3e58d9101ea336c3ed8073017237341198de10bb211f434080dd0a1902e641288cb118a0ed443386d31b221f9403980b90bba2334062c1d9056102e641288cb118a0ed443384f70f9603d4369846d090a121c2e785d515da116c107832b05c2233405184eb017203144688f7105670acc04d43b58da6364423680670bca10ac54b8a0a8643005443b887109ee03dc56e8ce304a6360c63e42a188961422139c4e50d2a02bc2bb42518cca011a081cbe30206024c530420399c21d0a0d6c20308b638441908d210c3616da0a0c39d1aea27bc29c84650895013e3548251009e050410c866106760dd407481ad10a2215c2e186cf09ee26fc422839d163204420d6c2190cc20cec56283c9035a09cc36782190cc20cec1ba80e909ee160c696857b0b8622ca139c5c3116105060278c8108ee01be6ea884a809f0944354833b158a0f2428d806f028209cc02787271bee399479f870084e7086419d837501d2398464088a511e62b0447d8c0908d217fc47c41418d52094428d806f04320cec56283df06de31e41ba8e6115aa32040a088a5013603a410c824104e6091c7a0858311f109ce02382f70b0230cc30c85bb11f5050612886a906762b141e480470cbe013c3938f55116101be5978c81008e22e4480839d0e16026c03781c703aa2de44af406f8432198419d837501d22b141ef836f18f2398456a8247049209cc2c082f500a20f3c37385fd0bf2042c1da82a1030e0504037470b873a30a45e68d750fbd146e10c866106760dbc63c84a284a31aa410c866106760dbc63c8e610e16218425182191cc20cec562851b0cc20dd407483c906de31e456a88bb073a35745c58d750d920d2404d825106da34ec0c381c70a16091c139853505ea0f3c037470b84323984385874d882a25b2385c33b158a146c35482190cc20f247308b2f0b8621840d688ba8d530864730883f04320cec41a882f0d9e13dc696857b153220da330c445089217022c0c2f70b010a5e14b862702360ed22e1c33b06de31e44c989890afb075c0e4857c8b030bd472b451b87962972251c333094607241ae44a386660d744c381d70a350e2e56b8508862737e450842ff8b2a23cc48088ff14be3f92055c1d9071602aa023c21913622f142e189a70d6a11a4074804719ce155438582ff146a258217fc2ff0432269c07480470626090425185808bff28d4481458193621ad40238ce70aaa1c2c10c89a70d76170c23587a30ee203ac06580e908d226fc367835f1175011e10c89a713621aec18985c308d61e8c3b880eb019603244bc816b008e15e45e282ff12a223e4496845b0a7222c450981c71d1219844aa4539873a2c4c07d8508894713dc7558a9911e60e743a142ff92f208642e1846b0f460f5402383d30e8a328405682ff08220f2c10c8247038e26c45e285790b0217fc25185770aaa339c4a889551d1224b2251c46b0f3e111420c85350a721e6429f853d0d1e1d347048ee10d522554251885c8e9b255c53c89348a7314d428e85370a721a3c3548969126a31fc7f246a997fe1c0a347c95112be295c42c46618bfe0b0c18187450f4611aa2ffc69508d613943d1874d08e50946085843500a209420d6ce291d5a071c61b404f8e4e013c1ce8439086e333c0cc82d7035916ee7b0889711fd160e27b86cf137e2a64238457d85a22ab228dc2d1197513361a48e44879f0e2c168876301c90c4e5e2879683530c4c2a583cf035239f431c8589106a0cf427b86cb06921f4c1038a44879f1514189c313106e20d453c882e8627013c380883f0e560c4a0d4c837035213343958727079d13361a38e650dfe3dd473e88630c6a0f3e41f831390760c4c41741a9906e209c0d48727055e20fa0d4ce651cfa37dc04d86ff0c6a20ec00988250fa2)) (q (ReplayFast.packedGroup 6 0x280c59381c7068e1b2c2bc83918b3e0ba62298a5e8557212c024855705562104174885f151e2a82174c2ab10820e441a38a7306d629dc42b84f7054a24ec29282e8872321245f783c907a2226443040498aae212c42e8049072221242b9834706d6071c37081fb03fa2b5c42c8a77183d1b8642086e104162b5c53b82a48dc30bec0e382470faa007c103885919aa188407f879d1926313c37085a28ae7212c2ab885d00920e4442487d5002e163c1a4836b03d607cc0da884110b230343ce86d5108d137617d857287230a44552884707222102024c55700922104155c39f10390126425885d0faa0c0455889c9164e19240e387c9049a0324155889700922162155c85d1562212c59383470602217c20f83c9077e13741558702809318746278e69159e01245d8470f8dca2144387855509a6215a558c84b0aae2124552c301026e2a8642383931039155e2ab89ee9537347c68a89388aaf155c420884b1cba21245f783cb1d4a211a549c2f30ae52a3e76e82f3109a1f547688244951b13dc3e54a0b8bca019c2158d9114152a2e02d8114950732743158d0694b711ec1cb8a5b0d4529fe0c5819317cd29de369885694e71c946458cfb0dfe39942938f5e93ab07d41cf8db913aa3252538c39316dd29be1768b6494db011c7cd8a90861b0e5c4418ccf07f20c3421b4a6b9d56336c284893b098a0af2533ca5510ad298e354834d1bd5297e0f7850894bb1bd453d86f90db62e141ae473b8e761ab252cc9e70d8e218a243c34b10c507760ee8d371ea6121c4e54599866a25fc36f8a190b32262218cc3631326074c18c88ec94a309f415a4a4d88320ccc3f34a4b94e638cc1d944118c863852122c411048928f651e8d3906521eba51ec4391b3234e251bcd3b0b6113d627a87a8946b112c2da488f911e09b243ec03910f902be2bd841f084235540578d46843f379c10f85be945b1924516839d121a28be6958366945b1f5c4e488d69457113c1504a27894a12142db4a258c9226f44ea87c2944318ec0344a1d8c3a3422507c8c31406142a506c201198d07be10081ef15ad281e4e481bf15ad280e3248a0306d5120e24185069407080456b4a0183de34ea145c98d1b71026e145809a835b06b404d470b8e16026a054c0a90135237e46f809a8527327c04d428d85260a32113c227013527ee788809a82eb0a4c0ba45bd852616f2270c29309c1050e0a1809a93e7379404d44c98992026a18cc31901351e2e3c5809a8dc71b8c04d49ef9bda026a4f3ce97013506960d2809a80bf017c04d42bb8576026a4f2cd87013527866ff809a90670a4c41949df94da026a16dc2db01352756614809a921b243404d49c998da026a0dfc1bf01350c2e185809a8a5b14b404d47958f2a026a406c293101922b614988ac938330bc04d49af9442026a4b3c967013526a66fb809a88f711ec04d44238846026a4a9c95301350dde1bb809a934f3a4404d437f86fe026a34cc6990135196e149865a931b0a4c4c643e387c6026a4d0cf9d0135266e531809a85070a0c04d499785263d024c8cf470135262e7be809a92fb303c04d497b9bf6026a4bcca2b013525de517809a92e32c5c04d495b99fe026a2b4c56901352246448809a929f3afc04d45498a92026a4a5cb6d0135250e638809a915f2da404d489f932e026a048c0910135225e5f8809a90c72bdc04d48139c3e026a400c80101351a1e343809a8f4f1e9c04d47fb95b2026a099c29302651fbe599809a8fc734fc04d47b3972e026a156c2ad01351e863fd809a8f2f268404d476b97aa026a3b1c94f01351d6e705809a8dcf2eb404d46a99286026a341c29316911966457809a8caf2eac04d4651967e026a327cacd01351936533809a8c932f3404d46479026026a265c4cb013501ee03d809a80f301e404d427b84f6026a187c30f01350c36186809a810f0a4c0434285850a026a31ec2930cb118ee31e809a8c6f18ec04d42ab8556026a2ffc2930cad01f603e809a85030a0404d4317862e026a105c29304150826149820881070a4c041428f85260a3a2fec99101350ae615c809a80ff01fc04d45ef8c9e026a2e1c65101350ad615a809a857b0af404d45bb8c6e026a2c8c649013513c6323809a890b193404d41f783ee026a0f7c1ef01350806100809a840b081404d431b8636026a0fac1f501350c7618e809a879f011c56285a507aa395a145c39d1aea2434516801c83cf0fc457a4039807220ea09fc39f1a721f8c19187ae807313c441d8039051622da01cc1e712d220ec00588ff027e255416683ab00720a2438141e79076164445b800b11fe00cc46883cf090a21740f3891d102230620f3c83b0b2222dc00588ff0136278c0f3889f1265079e2c888b7090a2174120891d1022079c4ae4591907604fc1cf85911966026a2c8c5bb0b86164400e45c3827e0d1c700883a8b7720ec064808d12ba121442e83cf123a204468e81e1039e1cf44834591827e0d1c41d839f13e50f3e41d813f0b2222dc1cf85bb01360f3c5a945bb827e0e7c6594591890a2174120891d1022079c41d895d1b8624ca243c62d1ea60eca09fc487027e1644468413f890e16ec474848510ba04fc5978968827f20ec47485c312d6255427b8b8d15323c8409f8a7c8b8720ec166848689e313c449945bb874220ea2c8c0331075) (ReplayFast.packedGroup 6 0x19404e809305450f6e3678d80875701241e483f707fa2124639884685d31b3c27b80e90a2a012439486cf01d20ba45d3855d0ac22fac42880658bda2efc2738a810912019405142e980920c94367872907920fdc47083fd1092211c19d8371041e0ba42ae871906f60eac23889be8757012419285e3097e233c5f5437b8bda2d02174c6cf136d0aae39586fe85370a041a98a33063a0ad2135c8511d62215a10fc34916e9035e22d8a1b0a71028627d80fa813302541ed4049903a028442c8049109602643ea88510bf6211406b821f10820aa474d8846843f0e7c30380671abe09aa06bc0a110b2026406b8b5b10be087c30786211d1e217210fc0a110b20264024857b1d2a3b342ce859b108a21040e38453103a07161cf8b1281af14d453340cf89f2281a04cc0cf103a026442f884b0142216402489d51d3621044238c81109222444e28312819f026405088590092033c29a881d01ae071c0f78d011421035e04c884b109a2c9c12b884901a2211a067c0990142216402486f50dbe2124057cb27038e0ba4508409981422164024857b1096213442280d7019e32345258d1f1c661df43d687990f1a1efc04c8b8f14f61be41ae861d03b2074405780e3043d02663ea884d014221647198d1f1496026437781ab9a320ac204cc0a110b23234024857b109a0264628859a81af211406b884710be028402481ab112213245cd8d308357211406b8847014221644248ecf0aae210206bc85f0faa01240508859109621346538849112221442848cdb0156114c22b8525108228445f581c70ad1033e0508859109a1f541af8363191a1adc19c8d49139502860508049019e21040d58845094a225c424804f01ae211a0d5c84b019e2104024884d0faa071442381ab1092106c430881d10ae03dc2c141ab8faa21344258049019e21040e2884707560aac14d8fed03560594383885709ee3c5c2bc82cb04c60fba14dc0a105350aae42580cf10820284502829b90ba190c77c8850838b261c58682190af906ae050884b009221343ea886113ca217c67e8a890db206ac5c78daf0c46308c29b816f02eb098c49c40cf8142224c797885081430284422881d019e3d6442040cf819e211c42580a1108a01241798c81043221246fc8246819f02844228a65019e035e12b881c819f212c42082f30092028442281c703e6081c12687c900a220745f08a7101ae09aa050c0a110ba1654067853502ea217c6618c550b123f9442841759096012442687d51a6e347c37a8a7b0df21ad41ae862d05361e6420f842705961ff2067c85114f2215a050c84b05f6012406786950cca0282067c84b05f615d421340a19096098c48f896f05f6109c0b280490faa199c050884116c22b2c1f740a19b862142024c049108a071406780a1038e077c44c40a1908a29dc42687d506ba0d8c19886bb066e0ce41bd885f055621644d2885d006205d437e80a115562ab400f8ad682eb216430786450c6a16845f5845302e90aae422835d0662161c155437b86ba1adc1988a771ae61bcc42c860f0c4a161c42e86cb0bb622d427d8a36819f0dec42c8049108a033c4c488490856217c2b98891099212cc05089df0e6112ce38189130a1510ae1bd88590092211406781c506ba29ec29a8507109a1f5456b801f1302292a1bdc049108a033c4c4884914ee07142c3837b10be0d7419886b70de6183c36589e715ad033e2158841038e0124422884d0faa033c36383310dc2217c1af89c10e1e00ac4238859020212cc4308a9510b91b8621588410dc2012442280cf0d92212c4918d310991248e3ea884d194e212437689df1986141a067c0cf108e10ac4208a7710960124422884d0faa270442f897710b2248c653884893830124422884b130e10ac42081c7109a1f54387816310b20f4c0e889c11495033e2158841038e08bc067885d0bc60c6c13383991039033e2158841038e212c02488450e1e21640f1884114ee12cc42f89231092005406749c18efa352411082d09247217c4488aab0d9602842bc8703115f183c680859a8967213430e8b01191a210c37c86dd09663142387c1c50b0e177c4e0897712fa2aa4457860f10be2fac56b8a8912fe218442486cd124510ae0e38049108a0904387437b809221144f2894513be02820e2c84b0092211442687d5034e163c215884114e621241a98aa110ba0c04552837b0502071410782470e1f1c3c454437b83a63a7c4d1837b04992a96425842b10822a8442e8301034e0124422884d0faa071c1268aa51d3e268c1bdc02306f52a960e3842b10822a8442e8049108a29cc42481f110b22ac453b8aa495633da442f4aa5912228c2550c049108a1f5455081c7154a07c41588858954b2a840da884b00922114215884114e621241a9858f002e2fbc5b083c9108e246436a8ab89543212c024884508562104539884906a6163c0d3884d0faa2a840e98e9f13460bcc5b08339108e08d40e28271169a0a72550c049108a10ac4208a7310920d4c2c78281038a08d44238b0d11522a3e32188b494e726240e38ecf11332164387c7f710a110ae42b842b10a11b864238557802a2072155c26110ad01260248557055615cc320884b10921c9443083d10e1d15ce27886ed0846330c381455790be155c55080490556254c42c884b109a29dc0688849068e))) (q (q (ReplayFast.packedGroup 6 0x297a218c547009110ae36a846d08fe36444b2844f09fa3f545a2412b8d821b14372812a806b1b540198035199e068411b88390d8e1b242ec85d51d5619e42fa4035872e377c08a8839006a2c4220bc39713fa043a20ac101115507be09d8552834b06740f741018ff224140d288c5082e10ac20988dd06660d7408081c7082910ae6b98b0d171e2a2449781c70a6a183c3128a4713b216ca20bc1a5118a2d840d288c50ff2241420988dd06660d740e381d9082b24bc36c8b8f151234bc29a860f09f63cb414d881a88270ccc1f58992834b20bc01988710826237450c8acb072e0692209c82f147e24b2202c8cb118a1f6c27b8cda87b7117c44243838da611ba18cc3971df90bae1d0831108690ba61d08a8a858f336c47942bb861607dc15942a39142221c45c429588ee21aa149c7af0785028654c80a113ed09ee077874284e3071c5758ec284d72bcc1b4423180ce17b447386d308da04647e8894c82ff2f8c1e283c302fe32ba111c317087d05be165816f054d080e4388cd3118907be5968048834b14d42a08049033a348c4d38cc913da055c16381bf15a5017e31d8e7c805f20fc0f788bb00be2204591802e8247116c50d8fca82331b4c505405f80be048a03bc2eb05fa0a541ee8759023201da0b2c4351dfe1eba02fc05f12da00bc0f788bb0666267c0b28d31034905961d0802f03de22ec199831706ba071c49b809180ce0444763826480bf07bc45d81231a9a012402f890307420674791893680bf05940f788bb02463534024893700be00bc0f788bb1a9a0124199892510322c341af80d103c607444768aad0122337a0b2c12303de35cc45d4123950e2582017c83f005e220400a88d4807b2c242ef822f0b0e1b545118aa9080900be41f822304062354135812312c20124017830103de22ec20c8427030e27944b6803d02ca23b40f788bb12fe183c232877a82cb08143458241057500f60178049140a0f2401e88ed012232e43de403d83de22ec6bb8925103226244c981d7039200f43de80c9155900f60f788bb005e26240e38301140a0f2401e8165014603cc4ac86d7071a083c5c4824a82cb08c413d8bb6807b012405280950126066c03d803d02ca1ef4048865c82cb07bc45d8301124a2064064894b11da262461a8427140a38ac0b28740807b01ec102805708ca00f2091c26b0406088c017804903de22ec20c81231a62270a017c1ef1176249440c827112c207646a5836306ba00bc2094271926e25ac3218ef884d707bc45d826b12da09c44b589a31ae61adc4b086f30c1e3be449b427183de22ec765896c84d7080c20a80488447080c02488d51206088c3a64253833a194449f8698844707bc45d80490dda20fc1cb8d1f04461a2c765872d0a59088e02481ef11760c64492881912d616644768e6f14a61e92101c8d503de22ec135896d040625ac018825312c2088c0d2425391aa09ac4b6820312d607bc45d863f07e6315c2c48fe5126d080e0f788bb11aa09ac4b6825312c2080c0ec81af1a1e20fc23d8d311365094e129880b1205094e135896d03de22ec09d825315960bdc0e989a30d4623b4198820f07e23dec41f8271072e0a7c1c181e90c1e03bc6f4425384d625b4242893712b220fc268839704a501c617b81d300e109ae0f788bb124a206411e854104d6240c41f81ef117635ac50c81d308f623b2135c26b05da3e82135c1ef11763cac49288191da6241c29d8b210e8210840b482450a822972122c5431be907fe76e8ed105e609120f7ca87126e07bc481883f073a27a20f7c961107e10640ff81ef12da09ac39881a483df105c46a892501a223b459381c703de297c28384530a6a33cc2cf426b8d16105c46a81ff082a1494600864900921c0c5068ad715de315c28488ed050a2d64229831283ff07fc44082f31f2625b420a8fa10091088e1118f9312d9088e41f8417117600c43808e3918ad080e0ea8621023f0bdc54886930c4207547b88c930c32313c08f8222835f3b3c37b406588320e844eb886480930194024884080cb06bc1518844809309ac42c806510ba06bc42280490faa080c423879d0525080e1018861035e2114032885d04d62164024838f18d2083c7b889ee840706bc4228049052609ac42c806510ba06bc42280490faa0a8c420811d1886211a0d7c81d00920f6c42f82e9108e0e5c75d81af04a6215a0d7c2e9108e10ac0d78049072e215c56e80f7040510ae28484f710ad0f6e13581af115221640328fdd10b90eae218895a85d306bc420826b19a621620d7c06510ba09ac42c8049035e212440e80330742211c1748edf062e0b6c1d5876b199e1cb413e8e5507861e9c361835513a21f24391805b03ee0b8413243ab87ee1cb2174c049103a019442e826b035e21241668857051313dc144850680cb0194430885709ee21d4024885f0e561bfc380863519850a8e3318048852727bc1ce881c81770cd4080406590ae012427b8065108202ec1e483f707fa2124423833b07562b1407487cb10a102ee135885900ca210436780490e52368c38e857b0cbe02ec4d885bf108a122c42340bb84d6216402487291b461b3c38e865f15fe11a45d383db17d63a1c274832900ca21044548cd91422183c22988f70d66217c2f88da1090202ec14940658d9e012439482e9075621445d383db17d6) (ReplayFast.packedGroup 6 0x3a6c43382f31f42153c28687010e062efc31a86e690830f5c41f8841108f2954422cc490a9d21061eb8bef10ed20fe3248e9b141a13f42968c6f0a9e14241a5845306d6071c74188cd142215cc465431392be20fc43f8935107a21044228313025e234a189c84115de255c18988ea908b1c6c74d88d312ae0c4c3878c9911d521061798fa10e363a6c46982a90e1e255a189c4f70a12114c59383130ae6388a41fc935107e10841eb88d3009a20f240ec81d126920fe0c38607107920764ab83b5107920660068f368707178c6998383119d1f563ec886d170e21e23e5c71f10d506d646681b511f5114600884b90036006422885d88f9318cc3674689808e3092171c2e30d12223c03087bd88020ffc05147838b0e33a23bfc5fb07fa1b42274c72b055618cc33b86cf0dc210041ff83fd0f4a028c27487010dfe149c31a80110972006400d80730b9e17642f1823889d3191427486ae8b1f11d455141bd8b1e06f23bdc4370876333c1d242ab85561cac66887010a961bfc31a8bd10e1f2a3438784d285571cac66882ab0c8a18d45a847558a962d423a7c7010a8a215437f474d8a8a2d423a1c72b1366343a39dc8950c7e176c51486731cf11cc61d0819d087d1cb602482bd1afe04e2394c5e116811c9e2aa80e913311c9603d815c8e3f1c7c39289010e4e1ca439688fb0b0e23fc7f288f28e5b23bc3f68c388e531c7c39284768e4f1dfc263871f0e4a11dc0f788f91a6a23ca392c8ff00621c0447f80310a8a1c8e5a386fe8e43176c7f28e788e3f1fb438f80c511f51c7e38e871f00d218e426888f28e3f14942868c1d17851c7647787ed120208f423b471b886227b2140c281037e04b41e247199ede00ba38bc52f0ac91c564cd8ad68c9f13143274181951a134c0c087138a4a1592388c70114421bfa28bc5170e1f06042b2470d825225ea383c12d02ad017602e81148a371b8428d86d08b0b27c47a741a38cf21b3a0aacc2d0b0904ee09d81a2810f04ec043408182760202024c1550091056e0ad804882af055c0244195832a01220cbc197009101ee03d804882a7054c024407d80fa01220cfc19f0091066e0cd8048833b0674024454f8a9e012203fc07f009115362a68048825b04b4024414f829e01220a8c1510091049e0938048824b0494024414d829a0122094c12900911b9e38387308dc71c1c39645658e0e1592344c7070d111a163838684805f1c8c01746e18e3600ba368c71f005d1b3e38e802e8d9b1c84017467d8cfa00ba2afc55f005d1026204802e8817102c0174401880200ba1ffc3ff005d1036206802e881f103c017455d8aba00ba2b0c561005d1a06340802e87ef0fdc01746b38e2600ba1fec3fd005d19ee38b802e8cf319ec01746758cea00ba33bc677005d198e38a802e880f101c017465d8e5200ba328c725005d191e393802e8c671b3401746198d9e00ba2fdc6d1005d0a5e30a82968be332f458e43e389360f8a23fc35108fd0c861cb832084f7003413d45d38c722272113c317044d16fe2ed863286e30cec1b8429b83e20a6a2dcc44318a115b62c3856c8b431884388400f8bd2003a0acc31f02b10dee36c870c864f0c9c1bd41bf86a606fa1ecc58707b1160e2f18a3a8afb01e44c544818b121202067c347019d15d632188de83d30e5c0f445738da63642278c6d71765139e43f886d01a221a2091ce1102450f1e4ff897287130a141e1432f991a32fc1e341358e7a0cba049c4dd12b9017e02f8171005e20ac3e8854507122094381848509e220dc41d8ca70ce20f8a02fc05f02e200ba02fc05f0fa220ac4138389194e209202fc05f094239f431d870300920644142863b084e108417383c90ae60f0c3cb8093026912862a586e280bf26d44b8805e87c701241f18826891f01240b686510c8d0f1e7198d1f09cd0e1e07080df130503061c783451f1a03041c3428f8ac63dbc04e828f078d0a7e25088c6853b176c2c486730ba109e63ac878314920a743a7848f04f10a7614f829d0c4e1d3a021c043008a2c7c3f2437187960dc22b9c2b90dce0ad401b808082eb051467e8d1f197e05d2265c53b191a38cc3aa443392fe18a430b8c35197a2a6a089c181022506ce14281b2876f1b7c19a8c2c85131b6435e41a5925e00cc46688b305120ccc1d081a512ba0c942b58d8c834b019c01988cd11661c1c1d081a51e6a333c586831113550a261d0802f05120674166cf23125d0a26166895f00920a2459788e4851324bc02483b70066233445982cd12be019c394895d06660e8479185670222357c2198ccf04be0d747d5827d19b6071c26541a5806623342f28067074200bc329895111ca04540d2828912bd155e03381fb1fd61f0a129c03310f22864597853504a601222a3c5470091082e5ff86fe836b0bcc09b8b61116623941a38557048224bc4a884f714ae295466d854506d6082c4c681b5173115a64978a8d12a1155e404891503fe257a2a9c5530d9214245a785539aba20da2a3ca5712a114e610682b319f20af2296c6c9140513f62838cc9140505760ae804889cf25cc176893885bf0e7451e410b8cf20b7c2e940b5816a042a259ce51039507ce2c581f3142d122e2a283f2891316e44de8a2a85170e7414544818c6e279a23fc4d71a4d0b4e169873b15c9117e195860c88af03c43a1444f9402)) (q (ReplayFast.packedGroup 6 0x4941c4453f806e28644af43e78f4e067415343e5887210043b143038e4a1eba153c15702ba04a4317420b8e4a1ef201bc1871166082c018803712b9082e01b8cd1041505f600a8878806f1bb4347817d006e23ec13fc191079905f60c388b3006e23ec41b85470b8600c44ae880b10f209fc0be88e484ff061c459803711f6151c2e1803112ba202c43c883704fe00dc47d81871166151c2508191161a109c0e382e70a4a256c739417d82fa09fe00a88cc82fb061c45989151012329a01bc187116624544048547006e20dc44888cd066625444d18879074213dc3b6835c806f05f4395895d0c8e20dc13f8879006623344a8803711ca194c1da84f7171900de0be8647106e09fc43c8033119a25442a3872b12ba20242508885062e106433284c307920fa41f3876b054e0684667860f04fa00da13fc17d0a8e061c395895d0c8e1bb4459891510122274472833507ca30ac4c4835f1da609fc3dc874109ca063c18186950d2e17e438486310a7e15da44ec17d0e562574323847b119a09444a8883f125d22460c388b3006621e456588e5147e2542301c6030c0225020b2c3a1033a055c09289f502c90a061a9828082fb05f42a38837056e23944a888910b8522661fb86ce82fb20dc43c81871166170c44a88cd072e22640d0893f086e2b2c0be88e49133061c459825b1596239244ac18716c222ca2e1c6ff0c76170c6688e72912300cc46683a1030e22cc19a8915101213dc4c4876d930e071c01581cd01be1ce479082cf0eda27d45c980ea910b0ed449748838f4a2a122a9c6c90692366a0c3c1870aa623ea43ac65d073a067421c843f08021e9242ec65f008e19da424c347080521061a3840308161d8c051819f08751ace36686cf0c323dba03fc54d00fe0572317c07d0f8515c65308125014503061fe85fb01810ebe4418197033e1d8c1d74557833e028a162c3230f79061e41b82c5030e09041cf836903d625442ab8818830f106443c8187036a0e4c42082c5830e10641a282c5036a21e2162c83706920d2c3e1839f1255061e0c38e7f106d061e2b88915101221e431788cd030e0b144728f2b048b14ec0c88541197e312437c86f507920f4c36d8d7b1272045c12241878c5e15c43768649030e1f0c4e483f511c9061e296862f119a0d2c32088e5079604dc0c384208c830034386871b0a122efc6de462f906e0d14424440b88162172201c409080515c641b895f0c92025c16a895d1d362894466839f10f20c0429684a10ae239cc31d86ff125e336c3e1813711ca1e5c33d86b316e625422b8c52512bd061e41b8e7f10f20c044ae818712be025c16ac6510c81061e2b88d1f03160b9c48a88090dea1be436f86db125223940c3862d05a9061e4ae860f0322061c48a88750c5e1e9c257888100920f0403e83550f85220609681291ce61f0c142807d057121d60c88837030e217c205840910c3028c03d8a4f125d217e2b88b8e90bb04941e0404180f6028a010cbef05e600845de8040806f0ae415a803701011e7e27c8bfc8ee31e7c3d18ca50ee203aa357c4eb0d5d21661fe85fb0d9d140e281846517a637ba0fcc58903e2279c0fc87b284bf18cc3de871682e70054469408f873e019c0268607024604440b9895f04be142466d84530ef228440e3808e8ef30d2c5fc475f86920d2c3e947379306046c37483b08aff2164474451d9eee23aa1fac95f058b245406888cc83cb1c0c620860f0c76090401c859b0b46323c7838e7d0afe079428e87790ebe1cdc27182c507ea1a4242cc8d1123a034242bc6751cf90ef603e86c903ee0c6c15e82b3124e16ec1de80110862056a428c8a701a121361aa83530f9d12f633b86ce818f18cc33e845f0bb101e603c84c7097a031c15e469d87fa0e5c34e81a1063a10d2423c3fd1e96255a422c3290cba10f238bc6770cba1b3a34ec8390d9224d44b289568b2701f40ae440384fa0efa160c2c1199d0d6e4af8097102a0d6c15843d191a600cc41e435b9202077c18b81c7107a24d412089011242205434e8033074236342f288d3060e25a2189cf3102b9025e1898097102a24844af88b9107a381c46980c5002a21fa04bc313012e22ac497841907a211f420c80310dfe14941ad43d188321a2c4d283c58dce21420ddc54f0e0105ee292899a812f05c41898097080622c427b883f07a20d3400a86d701ee26dc365859303760f140bd8716907f13dc66d870f09a615cc3698a6900e6135a1e8c40311420f5c20c8c4907a1100e20c83d10322100c27b8847109a21143f2883e908b13dc422484d908a2302423c3d70841211600a89650dae03dc21083c9037520fe70380b6880710641e888051222100c70388ca880724444028015080621da1e8c54f0e36213438140978626025c47283d118921a3a04bc83f108a0f4404b88471161215627b854f0a0d025e04b854f1d9e295443b484591461fa40628868907f005441f8a5511c62014488841b116120fe573884486270c4c41f854f0e06153c20c850709f221364268700907f20fc624485189421bfc668863b1061206640c893b09ee32a443b483f907e0f5c46288511e9a05c2428c3d111b921361ad86e6907f20fc20c8059073e36ac4de892b18dd20fe41f83129097295469a870e907f20fc0b848498726210677e8950907f210441f85250832) (q (ReplayFast.packedGroup 6 0x229459788d707222c9a125c19b04b502b6056824a871b345419743898e3a21aa1bfc6810f910c3e37f8e650c0217fa11dc6f7114507a607981e904760d3c71243038c6619f436742f9835e228a172c3f710810b661cb83ae859b15244c842bb9086110c49842a7918a241406888dc805f197c01742938cee178c358425b8816100c051425983ea1d8211fc9d706d908de3768e9b10ce139c6fc8abc844b053c51c81d103c614ec6468983070e0ce41af41b58c7630920d3c82b034b20940d1c0d1104d06261a38990830f17842e8415183120f54210414f8a8618a437c410791421f944608c3881eb101c3d3409d83b21f441584041829e028a01dc28102521f3a01bc40b080601040ae4021806e008401d80f5020e2332010c021006f061c01d81a5106d008601d8837002a23ec4048915006e257c010803b0482233404e8fa118920be43ab409d919a061c4598987161a061c459802101c2037c47d88370076202448a803712be24bc466815112ba25441da8619063617b459788e500ce09040e38735034609a40d38095013a102433c813b005e096428780f1152e1f0a0d1c241038e1cd413481a7047d063620481a282a3008401b895f122a20240c6403b806e257c0108b2d007621e401b895f0042061c4598915101208f441b895d0cba054429888cc82a324bc01d8915030e22cc01b895f004221e4404823d12ba197442e8895063e024c5be804f0792239435989170d9d024e32e872904bd00ee010803712be2cb448a8187116600dc4af802110f223ec4048951106e150401d85fb01ee26dc2aa86f91da61bd43dd84b1076500ee0c388fb10122454459887900423bdc466402182a220dc0108093033a0e5c181402190f2008401b895f007623ec42f8edc804300840a8c093020f005441b4021906e008447d803b006e257c0c388b310f23b2c4ae865d01260ff40ce8397087a1e94079810e804300ec0c388b316c6008443c4093906e00ec4668093020e03d40ce83a10599041e44a887881eb061c45989151012381c47d4093906e061c45988cd066600ec0a888fb036a21e44a8809312ba24bc2f6806701ea06544f8822501d2041c5ca42258076054447d803712be2544049895d030e22cc2f6806701ea06540cd80a30cf227c427b86190a2a26fc2ae82370cf6089412d860f1d421ab2112c5ed0a1a33245ae8475177e1ab430282e5041e08941b887c311ca04a44ed425b806e257c29a86f8846f27c42f686ab0b0a183c23a820b955e1be207ac33317ba043407a89f11c6a09a2049c03712be1a2c0494151807606740a8895d0cba225443c83a1064a10f40beceff0f7905460c388b3006e257c76581a510f100ee0c388b3007620dc01b895f122a20240a8817d1c0e23344a886d709ee03dc28a8555151237145c78d1f096d05f641b820b119a05f401b895f122a202418085ea8417061c45989151012381a0a8c03b106e0544472825b04160c3c01d88370576066c0ca80a302a22394149825b081a17ec4ae8679041600dc4af86df020e3324523850d071a00bc16c823712a21bcc27b8af10aba183c238860d177d0a4e41b820b05260a9c187c95119923bf215dc2bb106e0a4c181cb7112a10aee0a888e5007620dc153895d04b617ec10582bb12a213dc07b8af10a2a15841818cc90a1a043432c859109760e3423c84711b0a19dc356430389ee03dc578850d021a11e426c42bb807620dc0a888e5054e096c4ae840f081a196443042a7806e257c0a888e50dbe00ec41b891510120a4c1cc88790602281437984270c26064c061429382a2239401d825b806e0fd2105c25b02a300ec41b8419006e05440cd81950146102413e814f07860c3c16b87330d650546140883702a22544087820b0229054614082a7086201fc73982530076061c14082a7086201fc20c83a3052639cc142879707861f0c092815105750a4e46681871166245440483c902c5096e01b895f07762392129c4070cad082e27b80f10a123a1422e87c2807723ec105803712be23ec01d825b11ca14fc29a82530dc60c7c0c388b302ba055c03d81170526233449f8435072e20da149c3350db20f841d8425b91f6082c129803b006e1b8c47d807f04b610c4383425b863e39cc14285bb037e0ae4440807b0525094e47d820b04b6239441b818711660cd401d88fb06be061c4598335122a2024129853107d6233212dc83711f60dfc12d83a1119a21e41f3803b12a223ec0c388b307920c0c5be84310e1e24ba01dc8fb041600ea0a7c7a704fa100c1e18355029e05344618d3b056500ee0c388b300760e244c988e4807723ec01d865d0712239441b8253806e257c0c388b30dbe0cd44ae89151012069443c82530de623343118613009e0d7468f802b039234121c4c8fb00fe0fdc3d382a708621e5c73987c3050a01f41e183bf024a1b243b18d9b056500ee47d803b0417067441b403b906e00dc4af8187116600ec47286df066a23ec40481a510f2082c21d8439063e0e5c4ae88cd130e1bcc02786130c460d7468f802b03920552105c8fb030e22cc0d2887907920ff43de820b119a01ec2188b7d00922b4c2b4403b91f60fdc3d38389033e065c3b180a304fa100c1e18355029e05343e188c300760aca1c4c8fb08760e2415343e791f606741f3843b071310c42a687631ce6) (ReplayFast.packedGroup 6 0x30b408f415380ea183c12c80d10636286453d835d038e054c0b18253057a0d541544163917a23740a1c3990285054e03a860f04b2034453d835d038e286418d824101c6241446c80670bda0af40da826902a62f72071ca7b157e0d740e881e31cbe292c55681630efa0b441e980e3044101d60c48237031201d4125c5410df106266b786f90de6078c29e85370d6a1b6c2dc859a81a30c6c48d88a701a2228c125854d08622ff433a828503110aa603d825a84a70a0415e807b00fa096c1a687da8497228c01b83bd109909163508020846f208c0fa81a590562c9c73881a480eb0964453891b1156034403a88a2836b332401b40578052015c010413195c636541b54057848220a402b81f513ae0da46dc8d0b01eb0d2416387d680af2404452805711de1fb4112405780ae229441480f50261069e03385ed1b1a1fac5578a411a7503d64f1803901ea15342188bfb0f4216ec33a81898572183403d86c704b504c648088ef0fda3e8c46b411f9a32292a07ac037077a20b202bc057120101d614088890d922b5c12d845d0af9015e30e8521111100a603a886b00521bb402b80f510fa194466886ff1cca2c5207ac27f0f55015e03a802900ae0b5443e405780ea21ac010881f00521dd402b88650a02219c2968aef026221a202bc19100421f6443686710842109c43383c905e20c142fd87d5057e057c4348657069a193407a84a1184a0f041df80a309be13e442780570e060ebc6cf82ac813b128437f8cd1036901d603a809d1dce00a408f8021013a06242a7870114aa19444aa418983aa1bb43108a910c661e3c0c48e9b0025062620e8e4e823f01d404e82f31f42047a0a7c6330979047e010809d00ea00a42a7811f07be1944380411f83aa18843c7811e813b01d40148021029e0b540d3809d10763a6c29688d115de23a4098c347026102760148075029e069c180809d040206244128137104d08062fd8012813b064425080210c923a6c29682010e061514097809d141a1424254845306960dac0e38a110c662aaa04ec301118a10941e483cb11ba1e5c04e42018c76080437d84fc840319242508cd1025d069e2a784fc829f00a403a814f10160f7c0c3c6510ca9053e010854f09421c0438186510c1e18ec0a783de82c3017c411414f86021a4c32f814f03b2054638d8bfc829f2a4412385a30c66083c2298aa308a104be0088019145501d60148021105201d40978393005200843f688bf0f3a30cc2928722825f2294097860f0c4230cc37f412f9d9a1c7a03ac075105200a4097802905aa23fc0108e9b117e1924296850908a60544307870300d205840e3814f06d505860108a6d0b3e18cc33e858d075e1834063834b065611342e88cdb0be90546229859b075e053e1a582c7089504be01088a5025e22fc0a7860f0e0601a412981ae829f076425081af04a60d345fd84f9075e1672097c8a5025e183c0ec87110e0630cc03481af14da051e33e81b2825f22940ec8a910c6623cc47c84f719b607640d78a91146215cc3eb407580de00a201bc24b006d00a60108391005221fc40f8075025e15045ad8e9b10ce2cbc434834706d621b43ec88491d8603b405180a5048904be01080cf0c5608da067ce9b10ce00843ec84fd0a6a153421887f5184a058443483470e1a3d9a03ac391005221fc010881f0fb221b4432822510ca033c09788691ae601d2097c7d910da3e8a03ac407069a01d409683c0819f219443383a31dbe21b43ec80cf02c20396434887105020394364835519b61eda072c24b1d02096a067cb010fea058c36e86db0a7a0f541e34075880e0d3432b824b00fe3092014c391005220f403a812f0042234c072819115de3b744758347019e04c659383af038e27142cf40e58042234c40a80e505e60754154879d026e091c319896911d6083c42e8347028e1b140c38130828f18cc55583af02da34042cf41318d8a13dc09840e591a613f4296849b1986039428e88eb009e0dc4319867d0b1a083c36585d10bb21de466d85f508de204c6b28a6b0ac21962072c52d068e190404e4075902a008406288b8807f195c24740298722008401f8029068a01d441587d11f260bb4324836b04021f4c0728433104d039620381291af501d601f8e9b005300fc1c880210052069c7c98188805300fc1c880211f2600a40108f9309fa14d450c88bd0fd223641c64029868e0d644e480cf0c92100c04e80c90c8203b42a081910146029462483c91af6045c427814702921e5c01484af01ca01d43a98768813b113c593403f8722008401f809d004202e445387e102a20bb40a7843311450bb62a08191189214ec7da84271a2a38cc176893902d2051c0a48029099505460ea8d1d1215053e1a684070496094c1e0807f025a2ff205cc1d91ade185c314899506c6352c68f833914f600b422187ad0a8202e201fc3a3029e00fc04ec09d1045053e0a78cd310a2228a0a7c8a11d9e22f201fc32f029e3e4c125803e829f15040838c491f6a053c68a853b14f626540a883d31ec90cbe1988c791a2a2654453832f114100fe7c9828104b6029403d80490252045402b803f08820cbc3ed4391852a0e444804393868a0e4c72d439190d600842a088ef0fda089459788a511ae2a0c1a380cf1bf20e441d7c5790af618cc36543918a822a0c47787ed044a))))) (q (q (q (ReplayFast.packedGroup 6 0x37440e383a11a1607146dc88f119b6112a071c0210482034443e8dd3003e027c07182bb1171038e010824101a221f46e980e3038e22c400f80670742186427b8cdb021608cc5ce8feb0f9d042e30c8647064627d43de812e81c7008412080d11ba221f2068c01f00ce0e8401983250cba17b40718436813f0e84035c19d1e45015e0ce83a10c8e10e41628730803f007c04f404d9052374c452806713ba0444685850919b623e4078806b00530d24225401f8052007c41740298052015c0c880d1003e0132066c62b049501367a8813d026d007e026805704fe007a026c02101a2015c00f802900720334026811f028620f2026c0210052007c02b80d1019a00e4033839f0bda181c0268d5f135a373c4f8813b03de09b404a84eb1192196c44785cc819b00e42f681910ca2054c08580cd084e183c1738e0f0dfa1aac2a58856821719442f686330cee053c37083270306028c04585850216163c2b140cd832215ec21380cd0a6a166c37e84530c8a18d402f40cd8af606442108a91039e078414c814902961f1c7838169019a04d20a9c6510bda0e7c03386071a1614942838d5f13e22d7c09d412f8ac21b42071ca75111d034602b801f0052008413f803901c604bc068883c81c7008400f80e3024f208c76f82011049038e01480390ca2008400f81270e9d015e07180570052054c2a78ae31f6620ba0a9c0e30042015c00f80290482054c43e89a51045054e2a786510dfa183c32286351cfa208c74a86330cee1b842ae883481c7038c037805681c7015c376802901c60e7c571836d137a07ec64140e380ae007c01482410042153c0a9887d134a0bec48d8291114622ac286848301c6107c1e485ca82a7015c2a786510dfa191431a805f01c6119c4f6801081c71c6c5df4057803e00a401080570072038c41e882f023e050e3158d1d0de61be40f086dd0db614f42dc8e40823f19dc41a808b89ee14cc045850881a318ac08f882501a23a5441140d18cee0344417411f9dbe221a071c02900ae00e400f8021025e047c49a839f00ce023c303858301c5047e0148021003e04bc1cf8d0b0286047c0a181370051050e0148021003e04bc1cf8d0b0c56050c66d897f145d050e1b780290042007c04f812f073e39741534137802a2312097c075024f3b7c053409f905200a42ac80290482008400f88a51dbe154202bc021003e00a402b809f107a26944118621157a071c0d2409f9052015e00f80210c4200a402b89a505f601d41cf809f1cba23ac09b8172813f027c010411f99b631ec1b3409f957a210c0e38453038901d600a82a280af00844808d730ab2229200fc02900ae007c0c38038803f01d402b8029003e027c08f85491049047e0b0809f84b2029c48d405f9546230c7e2850a803f01d400f805700520084577811f013e1bb402f8822823f1bb402f8aef09420964451811f0af604bc0938bfd0e0613e4457412f84b212ac31d8285037e1bfc455804b0c3213dc66d884d09520efc33d8b72823f1284376805f15de047c0938a550095049e2a28121803604ba08fc05b04b208ea02fcaef032234f41b78333008632d465f86710eb2125424b86eb1859007e02b80750dda00a4010801f0af6047c2a7805f0e06367c305411f804215ec02b836f0052153c381860f023e166c3608d00803f015c1b780750d161bb401480210c66153c250811f02c2017c0fa82cd0c160d2c1a484530896007c0f2411f8a9e1c0c31d84a104b200dc075c525148500de0758037002220b208dc12702ad03ae096803702b601f4534407580ae01d4619865480eb20a4075802900ae15644528241004223bc3f688f90aa2186427b8333023e15ec4ba8d2d0436048446b8989130e078c06f8a550a12352403484530f0a17dc2cd82770c3e184408d80748243008401484f700ae04840fb8cdb0a0e14243278068824313dc52a85090a4a01a422981bf14221f5c0e380ed0616256a08fc82911f20ed447940eb80de015a071c19b032a028a03ac6e90a45016e31d814680af015c014802100ea20f402d817300720c6c41e80e315de23ac0758ef5117103ae01c883d124220541998b0d130e071c0f181d101be1cfc49a876f00ce17b4134820f01d5038e18d883d1242205412c88b9161a261c0e381e303a22ab449a82d100ce35a202dc83d02e620f4490881500b619c457788b91dea23aa02dc83d1242205412c88b9161a261c65381c703c607444758aad050203243ef807d00b6171a03ac05700520084122807481a308bc2eb8834814f005405b4089920a0ed4488407580720c6c12080750c2e18a4044882b0fa203440538225104a152441140d1848208dc3e8882b0c52185c30782b1038e078c0e88d1f1496260c68c80c90dbe1bbc41380e304a5022601c80750c52185c12080d10112029c48d81f512f2095c46240a78322109c62482c30a822cbc65f8d1f179602c405385770296052406681210f6a156a044c191084e312416185410072090468f8a7b06ba071c08f8089120a050c46040898f5a08943c680890611047e2a08a7b06ba071c01c831b157e089448280670bda09a410789110cc208c2068c0750c1e0c6c12c80d102a61bbc08f8001120a23041cc81a68003292c3b38001038e165c68c80430ff21f1c1dc400186ba0ac41b183390001047e1998b0d157e) (ReplayFast.packedGroup 6 0x1dac79187bd00fe13b403d825c823f019c00f801d00420484411882b0fa2207c18b83951f46209c08f887d0c3a053a0a9c3c1077e04b40a9414f829e20d20a9c2851cf901061fb8197033e010208fc3f70cba047c1bb86c3033e096a090c067003a007c01083a100ca0e5c090890f10ee053e27b888882771b0c44c4121833a197418f843b0f7a01ec52782028123032c0a18317103d019e00e80670122007c385883c8197050c0ce83e48123007c323801d00d739944d48cd10241019e010806b0122019a04ec1e714c5024645c81d9102a0ac2033c01f003a01ac41e8067117221fc41e83a1038e00cc4698317012224d2033c06b1172007c43f83a100ce008400e898904760fdc3b58935199e01cc2018a110d922712033c06b107a007400f806b033a027443f806711a60ff434c406780d6007c00e88b90042019c0658934823718cc2c6867d0ba1032e04e887f03b219744b48a6d033a01fc4fc820f12ae18cc269846d0cc615742ec858d18c9019e010806b1172007c00e809d10fe07640ce8921102a0b64469813b1426046c1e487bd10de223403d821101960574556849b005a3c04033411b833a01fc181843b1986319408d876282770b6405588d2813b06741d0817d0ed501ae00e801f0c8e02a400e801f0c8e26a466884a10032006c008844117fa1bfc600860f0e0214d42648021061a04ec609809d03b206bc5098a9107ee038406f863306fe333c035413d8a4e146a09dc3a10c8e088c3f781a10f79024e33b831f0125026618b873080d71b3c368843b0cbe1554173876304e6340c0af899c80cf007400f83f708021ef43b1807b0e590076010806b013204ec04c806b0042007400f878f00ce234c423883c8227106406087e6813300840358f9300d6090400e80990c66007c08989690c8e1bfc3808cd1061e1cbc06086cf0dc210041ff856309ee174c0de82388227026400f84e9022501ae035881f003e0074035841913ae033614583670aa60db2035c06700d60264066882f0bca20d4269846d09ee15742838b6b03dd033600f8099003a0e6c0668d0b125a049e49d8f21059e04544fa8791199d03361cd80738bca3c8c6678311058101ae00f801d070a007c00e8419047e206400e801f073601aa033c01d013218cc00f86470dfe1c0427484c70b7a030418785ff0d9e1b8420083ff06fa0cf413083490952116411c85d2803b01cc00e80210132007c03380cd0c8e13a445b86211822197c42c878f1141019e039801d0042019c066410b8066208a033c01d0132007c411886500ca019c4554073803a0264319801f0042042c45c8073024e228c1fb8717116e04ee0ea8acf0ade3dfa093c13d117101ce00e810b1172007c4328073116e208c432819d00ca2b0c45183f705d610d4191857105d22132039c01d0132007c33b8325012622aa00ec01d0042026400f80731ae6049c3348968824f35cc089c9350cee024c194825e80e701cc00e813b004101ce01089a5003e21f404c86770c661c5c20087a50126044c438401d8042026400f84e9003a269441d401d8132007c2748647004218cc0938241134a007430786fd0e5e1634181867d07fa100437080c706fa11b4499401d8c66255449984f70ae611b466d801d00e6350c0de84530bb2300c33e872e824f00844d2887c8217042c00f40e38cba038a089c099003e19742f18677064a0a4c25f80930ace13ba033c6470c66019c2b387bd06fe1b446678113014502660108099029e049c0ea8d1d1079050e21b8143087d053e00f80210c8e1bfc3078ecd024f007c09380990709050e0cf87bc824f02640108127104604ee6b9883c825f19741fb811f08761b0c48b819f077e1acc2b882870d05049e0108099024d047e32e83f7031a10ec36881770aad044620c823e81a313040f7409981a2026400f839d1aba0db4364893a81c7044421b8d990871034604c802101a222ac0718d711269038e43888ab1dbe04da068c021013203446e988aa81a3026406888ab0482007c04c813b1266191c08f40d1803e008404c887d10e222ac019885b03be3f3a04cc0210132188476680d101c60264010801f0af6106411f898d04e1026607180d1003e008409781d50132050c6d08968828719740a1814f023f17ec1fe811f0d9d053e6d088d28287197442e8ecd0c1e18ac0a189570c321b3a04cc39d0c8e1c04060809911a2191c71d8527022210e421b86cd03320b5a04cc647073a2aec173843701321ef2097c02101a2038c00f887d0cba0b7c434812f10fe04f6315897e825f034443e801f0cba0d0437f8e650c6a151461241118802220c3de40e381a200840888021003e038c097813d029e052445b414f83aa05240a5c8110561052632e8530823f19e408f413d8042007c09d88b7027a033606688b8828710043de87a50d5d04f6323874e827702dc09accd3004104be00f80d110fa1974298886500423b7c433411f872e0ff42fd8ccf108a07a405140e381a2008407181118c42374c766886481c7007c0ce802101c622dc08883fd072e047c6b98968823f191c21c410b8c8e06ea071c01f01a2067432e810b0bf60ff41cb80e282170084085811110ca368445c41119dbe02da085c01f0cba1d3c00f86ed0cba00843d589b319b1038e21e87a5062a07a2068c021003e0904068887d01c6)) (q (ReplayFast.packedGroup 6 0x7403c868b0dc60d6404b814f027e05644754117822e207c08b804d01fa23c41cd8119137a11643e64119873604640e383650d8606a208cc1530da606a208bc0fd009a35d409280fd009a35d400e809711e211643d887cd0232054c0e381591cd5013600e809700f20084479886b11f2016402683b481ff20cc21e40fd80f2007401080fd1dc603fc45c88ab030222c2085c02100f2047400e40ff804201e417b86210fba03fc2718b251946168207ec12b00f20084310811701fa22ac49a8871118a077c5488033074d03f608b812b01fa219408588a081fb01e400e80210c42077c548815b02c20e9c43f80fd12ad0586469815f8302232a0adc321016d045e03c8021022e26944554117803a025c03c8021022e1f8445388b911620c1c0c04159803a194c03c415380f23744010414f93ba01ca095c01d012e229408bc021134a01e206ac2dd0d0903364a086031bc20b8434240798126035441d80d5003a025c47f807900720e7406640d581260352074c0f7082d035603c80e9022e052c095814b073a007406a82ab12ae13dc52a850910e62e3449d8e12829708ac41e412b80f204ac4698143868a3572095c72b19a214c471d40d5803a025c01080d51d16033440f4125873a21dc0db8d5c8243013c475411781d201e400e809700b2265c08381110227008400e88f909ee2954369850908a621cc6318b8d11ad04461c988be820f008447c89c7142103a603c801d012e090474580e9003a025c03c855900b1039623680e481d32cac0f58d0b137a366a073c39f15c6342c4de8d9b06d903961f089cf14fa04ac39340cb88da2bb203cc09300f2208c0108079003a025c45288b7117213a406588a1006621940ea8a1108a62ca445840cb804201e400e8097114a22dc45c84e90196219406ac1d50432302455d8a11049211ac17a80271c4d032e03c801d1162008404b88a5116e22e4274857b0482214c3728a7d067639844e780e90d7a083c2aa84f30fe626ea03cc07901962cb400e40cb803a00840ef80e5019601643a1883c8197035406540e58042077c0a540d58042077c4cf8331066602dc18c88050561032e00e80970042077c3f682b0813b0de4087407980f2024e049801c80f301e445b801d012e22e4452809b8e561d3a03cc01d00f2024e50f802080f301e404e883b013a022c049809b0039027600e8acb012e027406588e916c206e43f340cb813a0674049801d055603064ab8935005b1c3c01684d2813b024c00e80970e3d024e049808b1076008441e81df0e85024e010801d1596025c05580930fce02740dc88e8813b02744758a3f12ad027639585308127008400e8cd90c1e025c47f890100621bfa03cc09300f2007443e808b01370aac41e4093804201e443e81df01162a44307883d0e56153c382408b80b2007203cc87d00f2022c526899f0041022e0ce8033072e21fc395875080f3007404b806f1201019e21d83c1024a1e92020c54d08c6283a016c4310a5e055a00fc6190aba1b4200ec01f003a00b4010806700f20104045882f106a1864049883b141a1d7c2a0809a8127197404980c1104a21740278899104d022e1ce80e3011624341ce8541159e2cbc0e38d2b06c90246486848880f301e400e802d0042019c048882f09fa283429a875f01370dac0e38ace8123007c00e802d0042019c1ce836d038e2b3c29a84fc80f300740168041003e022c32e887505ca01e4413408b813620ea03cc65d10ea044c41a882f10ba013c0454041803a00b400f803b88323a2c0178581103d00be7818110805b019c00e801f00420244016803b104601e445b804104822cbc45183f7005e17ec04e402f965e150456781db0c3a229c3f086ed11423f4c7da8a1d005e1bc203cc14f008301040ce853502b601ec3de8157086a1d8c0bc810e808301e43fa88b68077076401d85411ad500ee0ec89890076209c03c883b159e39a429a84530082230c18e825a80f3197418f8142807707644c48fdd019619740ce841911d20fdc35484350fce070c0ac80ab00fe051c090402d812200840338241003a007c016882310561f445d183a5044a0ff44c4882705020d3455b825b02a604a418e807b033e127403c815c805b024401080670dda007400f8397005a15040838b2f1f6a08ec1fb803b0fc2229c06a88b70c3a2b3c50e8fd30de2076c017c6b701ca18cc22985b90a1a12bc27181ef0d22149c01740e584322b141ba816b11ea273206ac3f70482197418f885d0ef61b3c3618402807707646b5402d8042019c048801f072e00740ce802d0fc2229c45080e5116e18747e98f6903b61fd429a853d02b601f40ab81170076228c36f833b15aa2c14627859b191e1ae455987990f521eb43df87670f121dcc073827705de059c06a415b8a6a0572072c02d003e067400e831f0cba10ec3de807b149e22aa016c02100ce02440ec80e50c3a39a45678c211e3616747e9853d0d761ea41b0879b005a1152090c43118b103960108091003e0e5c0ec8a4d06b902460338021012203940908067003a007c01085410fea21f40a7c65d05b62cbc11d40e580ce024400f802101ca0486411882b023f1f4411240e58742019443687d904490246033801d003e008408f80910cba21f4072881f062e0104484882680830fdc020843481cb21f448480e5033a) (q (ReplayFast.packedGroup 6 0x30245e28219196211ac3358e210f460fa43a2818f0aee02c4056400d809a00042a08135012222dc18f88b109ee22ac0108065029e21940068d8c80771c2c45c4025907e0072001c003004a00ea03cc9e1078900961d480248077000c00e804d0042009441287d1015200c441a883b105e06040558306804b0004010811f1079000e04580031886208a00bc04d11720e3c7998c4c8007007402c80030dda005c0a9814b1075005e1c28822800720f40008021009a000c5978823015e209a006c1c7160d000e41a882f10960072000c01d004200340008447089223bc04b80170006229c05c828910da0ccc0534003801a005c00e800111de025c36c8e9b00050006006804d003a01f40004017801a022a000c001001a02640164001801a00b401280210172007400680590db22e3c00b80010fb10096006802d004200ec012857b00f21f1c0444025801a007401280591d36242a044c01d0042321c68a8ed515c101e6006802d004a0dbc026808900f2152448d4089807605c400e4025801a013400e802500fb1bb42a780970e021b9c01884fd1149009603e8021004a15ec006802d003a2e9467a8aae80fb0084012857b001a00b400e804d0c2e18a403e84770f8e031404488a11c9a13f2044c01d00420f5c6048cb11c4101f6006802d003a022400e800d00b200b4010861d10fa183c6ac804d00f200ec12c831b11420f5c1bd865f0d5617b4455403b801a00b4010861d0c1e013414a88a513c607d4098807d0579009600e800d005a2a24006803b08ee007401680210d1a013405c8025114222f429683471392190408e4025804218a430b861d003a0f5c68b837b020a324433687a90b4a0854164833f004a06c201dc00d005a007401d8a8881332a2400e403b801a00b400e8059007602260218017171d00ee006802d007601e6006804d10d6033c432403b809a096403c88aa805b007404b8900801b003401680c1105500b60068443004224840168c43114e00ec04480dd10d90226006802d006620aa01dc00d124200b4096882a805b007436c800d0007230400e8021092a12342248443000a000c3f884470d7a3c741998bb91bf2229a013c0891055005e29e8537003a1b64010861703561ea2009c43117d90036009800d01820ea2006c01302ae004c026801d05b206741cb80330d521b8c621831f086a0fe449f83fb00f6057402484310272003400b85388027004c026801d004e1bb401688250a9e12843ad8703107618ec73e865307c500b60608027803a004c010857b009a106401687d1107a009c01d881f10460c5c08580bb1076209c04c812b032e067c05187af04fa0f0c0a6868681330c5c25585bb050a06fc15a82b903ee01ec3e983551465009e0168825002620f401087d1009a056410c804f1046209c4e48b270c9230240e387d314220924064846b004e1dc2016c013009a067407e803b0132027c016833310fe0e843b583c9130a043a04fc19d10ca019445884f71e42045204cc04d0832026400e402d803a1b64010804d033a15ec20c83330d7a010c209810b10fa00b4189819d013e045c434402d809a0c7c010801d033a01fc29a8431174a3ed43078629005a1dac1e48373020a034c27a402d809a21a40168c2481fb004c026802101fa234c38580ab117103f60098021009a10640ac813f009e302423480fd02530e744de8a2c81fb0674026801d1162228c27b811701fa3484455845d0251056620c802103b22a44055861d0fcd00b614281bf056a200403e820c802700b436a81590182004a0acc02d025a055e41e801d0fa201340108c43104602ec41383f10cae04ac0cb819f0c9a028a096c04d003a0b640ce83970066298c62186e3063e10d41fc893f07f601ec0ae804908622b4c09c8ac71afe1f8a016c04d003a00b4376854f01821284381863b106a39f436982af07c503062a7804d033a05742c980c1098a2a8c38a850a8183153c0bd8482805b03040ac881f106a00b4417412b825601fc0968156805b0074016870f0bca065c0cf8431148e0cb46f041598182056204cc7e70132219a0acc1590f56255c04f83a109ee049a0acc15910ee027c4964159809a067403f801d09ee1b4c01683130a6a10c407e8a19097204d443e84230ce621a41c183a1045a330209ac01d18ce008204cc0990d161b8a060c0c1106a13dc283801d08621c3c417412d825a39f2095c54d086239f2060c01d033a03040ce80210832007409587e7119618740168ba50a6a0c4a095c19d009a007409a8091115600b4458412985021f3c426812914c201ec095414f90ca053c4554153803a008441288231ac206a43698834827f22841ce8dc88257067c0244125916228fc17c4091873a024208ecccd0fb5045e140815d0a1a055c03e81290895042e010801d0c3a1b64026857b0cca36bc0b78c2281fb14a4049c5170a2101e61da88b0809b024c07e8079003a00840268ee3022e042c08cc9351096255a085c02100f23b8c08c83a70216008403c801d1dc6057c46241199aea050c085840506923572085c07905ee3c140854117809a008403c801d1dc6025c479884b11f1013600e8097022e013448083d110fd013608b80fd009a04646218866823323c408c883511e204640d486d7104904660198d7508b21f6a08bc04d022e21fc49a883d01fa) (ReplayFast.packedGroup 6 0x20dcc977000106de2ba8000836b279c00041b38ada00020d8c1f1000106be30d80008357251400041a9953200020d3c2ff000106964d7800083470f6400040f9913e0002001c00301f1067e1f980008337089c00041978a32000205ec0bd000106562708000831b27cc0004189854a00020c3c4d10001060e6ee800083033ac4000400f801e00020bec78b000105ee672800082f331d4000408d811a00020aac00302a905de2df800082e712d400041719b8600020b7ca9d000105a65c1800082cf3f940004163870200020b0c5df0001057e4dc800082bb274c000415b8b0e00020acc8070001055e514800082a7258c000414f8bba00020a6c7f70001052e47e80008287095400041418d4a000209cc5db000104d645a800082632d1400040fb81f60002096c9a1000104ae4be80008253253c000412795e60002092cac10001047e77c800082130424000411d9286000208bceab0001044e54f800082172f0c00041078ff60002082ca45000103f6678800081eb21ec00040f1983a0002077cc1700010396554800081bb000c4ec40d38c6e0002067c639000103362da8000819316a400040c583da0002060c207000102ee2f38000817317bc00040b18c960002057c461000102b62d78000815716b400040a988ca0002050c5b10001027e2d98000813716dc00040998b16000204bc589000102563218000812317a4000408b8c7e000203cc1fd0001012e22d80008077003445c804b104601e401d40898002176c22d84d1153a186a03cc8a5002a2194549847d000222ac21588b080770034025803b00022294411801510ca1b542c3807908fa2824451802513f61344455407980021a94455404b801a012c411402d80021b542c385db053e1a9432185b108de279c5a28bd3154e03bc4ed84930031009627c8b4a801b003445c807d1269007600085870b6e031c5e1400d801a00840128079003a01f40168059118a21c447981ff1e26204203ec947000100b600086330b0e176c33b802d0b9e1b241a583491d56113200ec001001a008401280590b0e254c44b81ad10e2007459788d7101623a200ec295003a15fa03cc00d004201e4000807d128e231203ec07d1d5e1ffc47f407d8002176c0508eaf11e5016600085870bbe2aa41cf81fd011a01642da4079804200340128079165a0a54346801280f3000425285870bbe2aa41cf89af011a01660148368804b00042c38059105220943198079004a207c549883b0bb619dc01685d1068e083c1b88826804b00042c385df155207f401285b5069600a203cc829005e068a010c00d004201ce0a0800080cb00042c385df155207f404688f11469008641a8065004220ba032c00103fa1fdc417402f912e0002006c823001a0a8c017404d800218cc2c385db0c8619dc547829f05a61742006c02f001a00043198587009a219400b88b705ee22ac3fb85dd1116071c32f8a14801b2cb4458800d1155013600081231155010600086d307420674167810f198227d4078822d09b500be017803b9156000431984d10c6e186a017c8b1115600042c384d10bba1a94066402d800218cc2c385db0cee173c13086cb08de13ec5da40258002161c0fe80250fee098423740278002176c723402180420002012c0010c66161c2ef81fd13a616d42e784610cee19f431e40218bba07cc47e401d80021334252848710c6004c36f8b831036112c29a851f0de1004e0008863112e121c26688db0902394c0208012802f00042c385db0c6619dc32e825f0ba2173c370809506521ca4572846f0aba31d2006c0010e1e10c453c40038b2a0006000804d00420034001844311de005c62188a7105600cc43681d9035e28445314017801a000c47784490886111400e8021009a23044158091114e0ccc012886d002e3c746a98cf710b62472012c1d90b3d005e00680270005003600e8001165a025a001c003001a005c3f68393114a00ec0008021044a00b200bc00d00060084000804d0066005c012847b035e21da012c001004228fc0d78320802f050c0128017013622dc01788b1003a0084655846919ed012e07488b0804b01340198025028600840008b2f024900be0a1890a804b1e54432400d801a009401789010077013403c801c805f1fb400082250041009600680b70002003401280210086076451c804d035e09041ac8003015600ec29284a1037e00bc4968bd10c7626a40d982850cfe05fc6678ec5021e08341d5402f8a4a013427b802f0a1224ec3278b508077255c49a802f86b200ba012c00d016e0034012801d0042013401d804313c20c1c43e403b800600341ac803b10ee00bc438403b800600ec1d08073125900ee1d0835909ee00bc0934025803a0004596835b10fd0036001801d009a003445288bf11f213dc012803b0e221b9c089804f1f72041a01dca5509ee14242608001009a00b40f78b2f0a56235c1a38afb14590096452804d10d6275c0fa8db901ea0da2006c003003a013400680250076012c4868d5d0252326463d404b803a0084450809b1ac222da01dc04d0122228445888ab005f00740008021107e039411d4025809a0034001801d0042019401787e11142026c43288b700960c1c27b83b5024d0036001801d00020134010803b0a82024445588b10fc222840068b2f174a08ec30b8629004a)))) (q (q (ReplayFast.packedGroup 6 0x6c1b7847d0082205443f88eb0602264c2138193186a17c44c4874b0efa00ac0298c6a808300b4013800d00360464098847d017a04d400887cb03b2098c7898cfd028a237419a80c2803718cc0ad8677027202540f6880f0b9e06d40fc821f08990046319815b069a0094365801b040606d405c8010805b003408c80e912ae009c006802d009a0ff4020811901d202f44aa8ecb10ed01063198716805b003401381190d3a0034013804d07fa07640ca80bd023203a4531895508de00d401686df1a5e1b2400d402d90d21fa446c823d033a1a6200bcecb01f100360168027001a00fc00b88151242234c4808041194e23aa020c3590042010200bc03f06b2005c06c808508fa2b0c46e40858c6604640ad8677027208142e785d108de13dc13081bd051a0d5c5b985090aba05e452180ad0c19005e01f8359004211f400b84dd0711005e319815b02c2039400b820d0cfa031456b86cb14d20d54085849d0c7a0282010c63302b619dc09c8017006e041a00bc15b0b9e046409180e51662034c237400d805a009c010801712420034020c969103a21fc351820f126a18cc0c3814f023606ba010c02d004e18cc020802118b6005c04280d1134603e6561886881b3012c0c38aaf1be1021608c8123074205844628b0d038e24b41068491059e0cb40af40178232005c1d080e2808300b4013863307ee1c5c0268041010a0344765887081a323445b0887c810b18cc0ad8187029e0534576846d035206bc36481b2808304640ad812302c201044628b0d038e24b4066803701a22952020c16102320e84091815b033a010421a846f02a6173c127820c809b04640398134805b00b401380d9126900de27c898f032e045c253402d805a0d640138085009a11f40ec803718b603e41c4804304c6347c67e8145018621a445e88d9060225ca061c3b70186200a07cc15b02c2075409588dd125a2cbc2188a54806f02141ac804d08fa18cc07c8389006e04b64058870806f18cc08c815b050200dc0da814715ae1b2c1988a6906ba042c11240f982b6058407281d5034a259c095898f0895013607c8141009903f61db88d8810b03f40be80d90086347c0428c5b1f9e0d7c0eb81c9025a33f40a281550dbe2372096c91d11d22cbc2cc408581b204640ad83f70f4e021401b846f036a034e6c78260810b0214319811902b60fdc3d38037036a04b456b81c70d960cc41ae40378c1e02e406986f90a6a150401b412d8c66056c0da801d131e129a07ec08501b221c206dc15b0baa1ddc2e740d9829e053409684f903510216319811902b60e840b080e503aa0c5c095826f04ce13e4030822d04521b2c3de80a3199e129c06d80d90abe0612016c00d026a248401788d90dbe3112013c02706de0214016803f017a1f2c07e887f03a60bcc4d18427066e321c53f8246820f056c09c820502ed03f601f835901fa1ffc23e40fd86b203f449680f78272056c10280bd0daa046465580f709ee145408b8d8309ae05e425c8209046a07da07ec13902b6081405e83590daa04640258add029a05bc08381c71312009447140bd802a046201fc00d045e04d2016c0850232009c09880fd1202248440a81351ab200b423e841b11d602f443f880b140a0f2401f40fd8db204640138131026a056c544860f036a03f437a801b1a2107660a681b103b22b5c0d4402d823200b404a8141044104d6453800c826306fc12b4085804e021408c80e912ad02160138227045602141ac811901d200cc0c3846f10ee3b2c4aa8135115a04c2115c027023203a401686e3165a0b62113c11901d224440064027804e230411388ef07ae08ac436822f0486229a117c07d120908ae08c8059114e0ccc6a94227823223046a9833106663574453403d807a1f2a103c0b1019e12b20d9c67d0e3238620cac15b0cba19dc04a81b3040d041e4068194803713e456b8107046a06c4141801a844b071c04d422382b6076c1118107069e08d40d882830f3e1712111c15b038606d40ed86d515ae1f3c1a88188843f1b540ad81870142087c237417782ee20340bc42218daa056c09c820503da39e405081b10ce634ec10fc47f021503f61a88bd3069a026c07e81c71311086e328821483e7191c03541db838606d40f981da82fb197433b817d002d07ce0f48649089502460488038825b07640d881d50c66056c576844d025a0284085867d08be046a08cc835030220ba01dc09b0a12034c7e640278232003405b800d03e6086c71a86d906b2056c01d8b2d0e36042c0138bdf08f9086e00683330ad62cb40ad871b02560584757829483e707cc08c420d82c2056c0ae80cd0c0202bc31e412b819a04ac08541f3801a02dc71a8359029a105201dc08501350036006803b03470d14353882f029e07cc0d18ad7041900062818000842b1cec00042119b820002106c783000107e60fc8000840f1c840004205853e0002101c48100010806245800083ff0eb400041fd87b600020fdce53000107de14e800083e707cc00041f5853600020f8c513000107b6547800083d7296400041e9890e00020f2c26b000100f601e80008247048c00041e3882200020f0c5ab0001035e06b800083bf087c00041db944e00020ecc20500010756449800083a3384400041cf90c600020d6c1ad000107163d980008387121400041bf894a) (ReplayFast.packedGroup 6 0xc005804b009200340b880410cca00d4021882100a200dc4c38e9f10cd00de00086651dd2012c0c0850d10ee00dc10980710bee0e1a028c1d10096000c026c1c3023a07f41c540498a9e1432020c18112a900fe0e181db03d207ac10840378002152c2a28689182500d601a8000801b012c00180bb0e56022c2e480a11c1e003201ac86504a2228200ecd21012e0072001c1810006255a00bc04b006d000e00580d70302000c01a81d10a82244440288b1047a1be400b8954806b002c01a8033007b060443b4035800600ec597854108321be453d80350c1e31e446088a1023e08f44684035971e29ec37a86b5006900ee0c0800b000205c443b40378176078a01ac00104322b141ba85c1059605ac23583ed0f261e8a00fc4f11a4e0fec1fe84d50ac9000e000800b003e0d641ce8e9b06da0d9c001813f0182013c695401b805604bc00d86790d360ca40e586c706a6027c69d80a0803f007c005402b81c6197409d801a803f00040ce802b117205c4012887f12d2007c0e982f70d46093410c805111a60e5c08a402b803e000401a8397005609040ce804b1a42050c38d805d021e04540f3854d15a6018c0418048806b00ac1208419006a060401b89551d96004201bc19d009606042848d2102861c6c36484fb0a9a12b40818e51021a018c2b840358d1602ec3f38b6100960744102816f02a100ae012887d0c4a012c10540258176012c08f816f1a4206ba00fc19d009607440d48d2100fe1c6c36484fb095a00760e2803a803704bc32e83f7085e019a006c6bf0019005e3078166802300044508865009e228a006c6c7012e12b2005c1811069000e6ba812706d9000600181a3002222ac006800300161b5400b800101ea006c23e854f002202f4096803c80370044001801b0d920d3c1a881170f61006e0088119000603a42378397017a003400586d5002e152c41c8189040e12b40d0827b006a044c25481c7046a378c04e898911c5005e00180170d920d3c1a881fb0896141200bc00d00061b5400b800b8daa13e42a285c503120d440124003800618cc00681190016006c03e805908de007c01587550232016400f86330056042c285805f09f603ec058801c8057056c27c8545192e06240ef802583f6129a00fc15b019e031a00dc011001624b200cc8ab120a237465388c4802f1c0c07880b10959004608c8123006d002e001863302b613dc08b800b067a077c150400b823200340ad80030c66009400584f7022e098400b80110032006c2a58a43019e19f4306801f018e07041d184570899007e0ad816102b20a3200dcc0301e2042a00cc35306aa1ec2005c1190246007a001c01b0006006c00b800d116200ac43b80370f96006400586e7101606ea015c01b0232048c496401b82b61b4c27b8261022e006c19e83490541006e00d815b04c20cc44258011115600864d188708037003408c884b002e01640b088ab00321b9c0ab8cd1030620c200bc00d002e191c3198119003600ac010807d1aba0e741a4846f06da078406d4021801a005c319801b005600b4323815b006e11bc01080b1019e290c27c85450a0a03242ea81bd01b500de008800d0096053c0a6816302e62a8c406402d8c8e226444d8cd11cca2f42015c00d0c8e18cc27480110232056c032812302c2039415b805708de055c2ea80870b9e13b4170825d0cfa1ef40518a430abe1b4200dc00d002e191c319811900e6006c01080b1019e290c012c54514a9008637f800c803f056c0a780cb0299006e00b801b001a056c27b86470c6600dc40b8899113639940a58b508037046427b8117001a01cc323863309d200440918161056e015c0ab84ed010e09743de801f0606290a00bc0170022046400d802110ee01cc4588c5b13450086425801b002e004408c815b09ee098419880731156268c4338b8d10d1006e00b800d0232048c00d80b1019e24b408c80650da603aa00dc1610232048c0ad815d02b2028469d892d02321b4c5b982cf0e25005e00881191d26005c458801b10ee268c19988ca8037003400b84e9002204640ad812302c2039415b846f003602c406786fb09da0084043825d0f5e2f440ad816101ca00440998a6902f603541df4021833a017c383810a8037056c0b080e50232056438180a10a8a112c085856706aa12ca00bc15b0da613dc01b8117002d004600680110446006c01e81b902b6076c0e181870032009c096847c803700340e180110daa04640ad80e9035615142a58001013607e45e84011801a070c0c380110036086c010815b03b606e401381c3030e11f44558043004a202c3e540278a9e06aa012c86d10ce21ac6538868804300340e181870036016c0d584a10e99006e008815b001a076c0e1818711560f1400cc03104290046006801103e6070c0c3801918b63c740218fcf06be23743c388c4803306ac2a58545038601ac0f9815b036a04640fa8ad7002e1f34076879700321d8c3d78429085a0a1415c817f0169005e0ad86d316ee024a008c15b03b6070c0c388aa801b009c0068011007e0d6401080bd005a006c1ac847d002e21fc56588ea804318cc0ad86770272173c07b808908dd006e01f8359002200b400680270c6604640ad834d004a101c01082610e660c0c3688563051e03cc48c4011801a02f408c8131026a00b401380110f96)) (q (ReplayFast.packedGroup 6 0x2c003800d06020044213818b03263c1400781d313463a7c56586a3049a0cdc10b802304f1003e002800f004e012c0a185090e3605b42a684fb0039004600288b910aa22c2006c0030016001c037802c8017001c005800d1dce0004003800b001a0bcc00881d3084e268c74f8f05048e093419c821700461d943fe4011800611f401288aa801b000c23e8007002e0032007c005004e24d2005c00308fa00144528901033e01a404b81a6800f002c008802103220f34003800f006a21c2007c0010232000c010800b0322003c21382e7000e05c40ea8471002a24143fc801b125a006470386190356256c7e887548023000c005847d0042001c045800f033e00c4100854b0022309404b816710e10046000811902e2024473c8b510cea3a0c053400f8232000443281711155002e003800990aa153c0a1892c800f000408c800510fe05c449a40058016001400380091016002c0028007001215047db800b035a007a004c0030dda11dc26e8012800f001400586ed0042137408c8131005e09642738866800b0464000800b001e00a4002854103222cbc5c78a7b0dea3b7468a86b50db604c401787c7079e22f2002c00106b21bb400982f317de3b7468a8d3703163c140048005000e112477486610596086472b875d188e0d0c6a9400980260bcc7828edd0316347c69b8d15002200243a58001127229bc10b8d56802700040df8013039e1b7c027816918f500a6007800b0232000c37684770a8223bc59788d7005e1be469b8d1f165a29ec31684990f8a04440228000801f002c43e800f004a21c2007c001023221f4046800f00f202441cf821103ca00a4066400b8002002c376802b048200b47898033140a098c7f6818b006e111477483b70cc23f0c332821907dd00de0008fed0316098c68f814519fa09047898301001224e43a5821708e500ce005802b0dda00b41808fa1001600ac376802d09ba22ac025814303521c6c2a684fb003a2ff2016c0030e3a2292015c001001600ec0108871120a1fe400d849f02e9006e09b81188017000c005847d004a003608c800108e224b445589050ff232ac05b82190945002e006887d0dda008400d800b007a21c2005c0010232000c376809102e2005423889050ff224b405b84f714aa381c2848619001602bc7e881ee8043000c08c800110d605c4479400d90fa02540068001023221f400b8471012a0374496887103c600dc0db84ff0895007e00188f28037000c08c807510c900463168e308017000408c802508e2186427b811709fe1c6c28482110016112a006c0a913d606d2001c00300e60032005c0c502f1000e00d801f000600442fd800b03e600344558033000621c45658a5b11b9002e008801b003e0084006800b0056000c49a89050ff208f4438402b833a0ff4001893510e23b2c34c4021805a004600d868b003e000c01581f3007200444628333004100e600f802b03e6191c00d800b001a015c15b800118b6000c48287f9118a23741af80e101be09d47e781cd0e7a1ce403b80390d2e189c14b86e9070d00e639e84e309ca0f7439b402b8002006c345801f0006002c006802b0be6010c0008003083224d448288c510e23b2c11e80470432013c2d38b7d0cce23740b5894911ea02947a2824704b6183c0e386c7013d00ae001893500563eac3128ac30df2237429a81648057000c0ea831700562cbc2a088dd0df20fdc30780410ed500ae000831703aa0e840ce876b0f7a018403d82650f020aca00dc0031266006c00f86470071006e00f8003001a006c0a489328037003400f80030036002c026802b009224d42a08e5f0086347c53d80e101be268c43681dc809b000c4994049803e0034005801b000619740158095063e24d400f8541165e397c02186f514f6037c36d835d038e012407e88bd10d2000471580470f820874337404987ee29443bd4045808e379c562402b8002197400183a101220c9402284cf0cf2333a00dc003126600040058049033a000c022801b016e21c402788dc80371974015812f147a1a7c00d4049800624cc0ce865d012a0c7c21d83f708021ef41ff807b057a0ae42fe81290362182473380ab07150116000865d00060e840488325087a133c33a82e280830ad413e8cce803f007c0068001000611c46558003125900de04c81b1013d00b60018033105d007e00f800d001600b401b8003016e0004332804710e100de00f800b006e0344395803981161bfa01bc00300d61cac499402d87420904001802d006e00e446280010cca0ccc4c380e101be010c774835d039a24b439c84c30e9224f402a84e505fa01b40c780b28073000c42a892c806f00040e1802709420c5c0ea818d020a0ad40408781033500b6000800300720244395808b064a172405f81f0803f002c001810112690036001882e801722ac001c00b01ae002c001802d00660e5c006868b006e191c0f983fd0efe010402584d5003e158a020c19901fd007e1cb84f7003e07fc7604037801a002c01680030096060402488b100a20c8400086651dd2208435182131d3e01c460880450c2a0e1a01ac1d100960132006c00d008100463238011006e0fdc380852b122e0004255813c805b002c01a802c806f03bc37f402d8002000c0258aa302e20604690850d005a152c0088a430212071c7e740358002) (q (ReplayFast.packedGroup 2 0x24d2006c003000a002448081911dba04640008005000e04c4017812111a500260028009126a002e0928007800e002c006800f05ee3e84001800105ee23bc3f688a503a63a7c4d18acb1cb21a8c12680e101be0cdc3c28217167a29243a3806d00a5003e006800b000e202c0058007005a00d400f400d8002) (ReplayFast.packedGroup 1 0x1c000803f0012000c0c88edd0232001c09280e710e1000e001800b11e500060008119000e0014006887f011e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468318 : (runProg 6 (evenMask 217) (s2468318,get4 s2468318 0) p2468318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h30 h44 h48 h52 h58 h59 h60 h64 h74 h94 h106 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2468318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3919,(R u1 Z3 1),(R u1 Z3 1)⟩,Z907,Z1589,(R u101 Z2729 101)⟩,⟨⟨(R Z295 u69 69),Z3998,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1054,(R Z1866 u108 108),Z2850⟩,⟨⟨Z544,Z4077,Z544,Z544⟩,Z1200,(R u121 Z2109 121),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R u71 Z749 71),Z1387,(R u57 Z2499 57),Z3506⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3941 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,Z940,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2766⟩,⟨⟨(R u71 Z332 71),Z4017,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1101 u30 30) u150 150),(R u101 Z1892 101),Z2893⟩,⟨⟨(R Z625 u5 5),Z4099,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1224,(R u37 Z2281 37),(R Z3261 u125 125)⟩,⟨Z801,Z1437,(R (R Z2566 u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3960,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z970,Z1659,Z2791⟩,⟨⟨(R u71 Z368 71),Z4036,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1135 7),(R u101 Z1936 101),(R u121 Z2937 121)⟩,⟨⟨Z661,Z4122,Z661,Z661⟩,(R u57 Z1253 57),(R u48 Z2345 48),Z3325⟩,⟨(R u65 Z854 65),(R (R Z1496 u94 94) u125 125),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨Z184,Z3979,Z184,Z184⟩,Z1013,(R u106 Z1755 106),Z2807⟩,⟨⟨Z457,Z4055,Z457,Z457⟩,(R u71 Z1174 71),Z2011,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z707 7),Z4157,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2427,Z3390⟩,⟨Z883,Z1566,Z2679,Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3927,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z911,Z1594,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z303 7),Z4002,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1064,(R Z1870 u108 108),Z2858⟩,⟨⟨Z580,Z4081,Z580,Z580⟩,Z1205,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3231⟩,⟨Z761,Z1391,(R u121 Z2519 121),Z3525⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3945 u12 12),(R u1 Z40 1),(R u1 Z40 1)⟩,Z947,Z1639,Z2770⟩,⟨⟨(R u7 Z339 7),Z4021,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1108,(R u101 Z1899 101),Z2906⟩,⟨⟨Z631,(R Z4103 u36 36),Z631,Z631⟩,Z1228,(R u101 Z2307 101),Z3299⟩,⟨(R u1 Z814 1),(R Z1446 u124 124),Z2579,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3964,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 (R u1 Z1678 1) 37),Z2795⟩,⟨⟨Z387,Z4040,Z387,Z387⟩,(R u7 Z1145 7),(R u101 Z1940 101),(R u121 Z2944 121)⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4128,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,(R u121 Z1270 121),Z2365,Z3352⟩,⟨Z866,Z1553,Z2633,Z3854⟩⟩,⟨⟨⟨Z190,Z3983,Z190,Z190⟩,Z1019,Z1765,Z2815⟩,⟨⟨Z493,Z4061,Z493,Z493⟩,Z1184,Z2053,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z719 7),Z4163,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1338 u74 74) u122 122),(R u48 Z2439 48),Z3417⟩,⟨Z891,Z1572,Z2686,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3931,(R u65 Z23 65),(R u65 Z23 65)⟩,Z919,Z1600,Z2754⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4006,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1075 u69 69),(R u37 Z1879 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z4087 u43 43),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,Z1213,(R Z2217 u108 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u48 Z774 48),Z1422,(R u121 Z2532 121),Z3610⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3949 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,Z954,Z1650,Z2778⟩,⟨⟨(R u7 Z344 7),(R Z4026 u43 43),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1121,(R u37 Z1908 37),Z2910⟩,⟨⟨Z641,(R Z4109 u36 36),Z641,Z641⟩,Z1235,(R u101 Z2320 101),(R (R Z3315 u112 112) u124 124)⟩,⟨(R Z833 u145 145),(R (R Z1470 u30 30) u157 157),(R Z2588 u122 122),Z3706⟩⟩,⟨⟨⟨Z141,(R Z3968 u36 36),Z141,Z141⟩,Z999,(R u101 (R u65 Z1704 65) 101),Z2799⟩,⟨⟨(R u1 Z398 1),Z4046,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1158 71),(R u37 (R u7 Z1962 7) 37),(R u121 Z3038 121)⟩,⟨⟨Z687,(R Z4141 u43 43),Z687,Z687⟩,(R u121 Z1277 121),Z2375,Z3373⟩,⟨Z873,Z1557,Z2642,(R Z3895 u12 12)⟩⟩,⟨⟨⟨Z267,(R Z3987 u36 36),Z267,Z267⟩,Z1023,Z1814,Z2832⟩,⟨⟨Z523,Z4066,Z523,Z523⟩,Z1191,(R Z2061 u112 112),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z733 71),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u48 (R u44 Z2448 44) 48),Z3430⟩,⟨Z897,Z1580,(R Z2697 u124 124),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3937,(R u65 Z32 65),(R u65 Z32 65)⟩,Z926,Z1606,Z2760⟩,⟨⟨(R u71 Z327 71),Z4012,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1088,(R u37 (R Z1888 u5 5) 37),Z2887⟩,⟨⟨Z602,Z4093,Z602,Z602⟩,Z1220,(R Z2221 u108 108),Z3257⟩,⟨Z790,Z1428,Z2560,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3955 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,Z964,(R Z1655 u94 94),Z2784⟩,⟨⟨(R u71 Z364 71),Z4032,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1126 u94 94),(R u37 Z1915 37),(R u57 Z2926 57)⟩,⟨⟨(R Z651 u69 69),(R Z4116 u43 43),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u57 Z1245 57),(R u48 Z2333 48),Z3319⟩,⟨(R u65 Z847 65),Z1485,(R Z2593 u122 122),Z3813⟩⟩,⟨⟨⟨Z179,Z3974,Z179,Z179⟩,Z1004,Z1750,Z2803⟩,⟨⟨(R u65 Z427 65),Z4051,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1167 71),(R u101 (R u71 Z1988 71) 101),(R u57 Z3106 57)⟩,⟨⟨(R Z702 u94 94),(R Z4146 u43 43),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1288,(R u48 Z2392 48),Z3384⟩,⟨Z879,Z1562,Z2646,Z3899⟩⟩,⟨⟨⟨Z285,Z3993,Z285,Z285⟩,(R Z1049 u5 5),Z1848,Z2839⟩,⟨⟨Z531,(R Z4071 u43 43),Z531,Z531⟩,Z1196,(R u121 (R u106 Z2096 106) 121),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z742 71),Z1373,Z2488,Z3488⟩,⟨Z903,Z1584,(R u37 Z2703 37),(R Z3915 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3920,(R u1 Z7 1),(R u1 Z7 1)⟩,Z908,Z1590,(R u101 Z2732 101)⟩,⟨⟨(R Z296 u69 69),Z3999,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1056,Z1867,Z2855⟩,⟨⟨Z545,Z4078,Z545,Z545⟩,Z1201,(R u106 Z2148 106),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u71 Z751 71),Z1388,(R u57 Z2503 57),Z3519⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3942 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,Z943,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2767⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4018,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1102 u30 30) u150 150),(R u101 Z1895 101),Z2896⟩,⟨⟨Z626,Z4100,Z626,Z626⟩,Z1225,(R u37 Z2285 37),(R Z3263 u125 125)⟩,⟨(R Z808 u112 112),(R Z1442 u124 124),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3961,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z971,(R u37 (R u1 Z1666 1) 37),Z2792⟩,⟨⟨(R u71 Z369 71),Z4037,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1137 7),(R u101 Z1937 101),(R u121 Z2938 121)⟩,⟨⟨Z663,Z4123,Z663,Z663⟩,Z1256,Z2349,Z3327⟩,⟨(R u65 Z856 65),(R (R Z1497 u94 94) u125 125),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨Z185,Z3980,Z185,Z185⟩,Z1015,(R u106 Z1756 106),Z2808⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4057 u43 43),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,(R u71 Z1175 71),(R u48 Z2025 48),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z710 7),Z4158,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2430 u112 112),Z3412⟩,⟨Z884,Z1568,Z2680,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3928,(R u65 Z19 65),(R u65 Z19 65)⟩,Z913,Z1595,(R u101 Z2745 101)⟩,⟨⟨(R u7 Z306 7),Z4003,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1067,(R u37 Z1873 37),Z2859⟩,⟨⟨(R Z593 u74 74),Z4082,(R Z593 u74 74),(R Z593 u74 74)⟩,Z1209,(R (R u106 (R Z2168 u74 74) 106) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u48 Z768 48),Z1392,(R u121 Z2523 121),Z3545⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3946 u12 12),(R u1 Z43 1),(R u1 Z43 1)⟩,Z948,Z1641,Z2771⟩,⟨⟨(R u7 Z340 7),(R Z4022 u36 36),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1109,(R u101 Z1901 101),Z2907⟩,⟨⟨Z632,(R Z4104 u36 36),Z632,Z632⟩,Z1229,(R u101 Z2311 101),Z3305⟩,⟨(R u1 Z817 1),Z1447,Z2580,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3965,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 (R u65 Z1692 65) 101),Z2796⟩,⟨⟨(R u1 Z389 1),(R Z4042 u43 43),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1146 7),(R u101 Z1941 101),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4129,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,(R u121 Z1271 121),(R u106 Z2372 106),Z3353⟩,⟨Z868,Z1554,Z2636,Z3866⟩⟩,⟨⟨⟨Z247,Z3984,Z247,Z247⟩,Z1020,(R (R Z1787 u36 36) u43 43),Z2824⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4063,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,Z1186,Z2056,Z3129⟩,⟨⟨(R u7 Z722 7),Z4164,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),(R u48 (R u44 Z2442 44) 48),Z3420⟩,⟨Z892,Z1574,Z2689,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3932,(R u65 Z25 65),(R u65 Z25 65)⟩,Z921,Z1603,Z2755⟩,⟨⟨(R u71 Z320 71),Z4007,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,(R u37 Z1880 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z597 u108 108),(R Z4088 u43 43),(R Z597 u108 108),(R Z597 u108 108)⟩,Z1215,(R Z2218 u108 108),Z3244⟩,⟨(R u48 Z778 48),Z1423,Z2537,Z3612⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3950 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,Z956,Z1652,Z2780⟩,⟨⟨(R Z360 u136 136),Z4028,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1123 u94 94),(R u37 Z1910 37),Z2911⟩,⟨⟨Z644,(R Z4110 u36 36),Z644,Z644⟩,(R u57 Z1239 57),(R Z2325 u125 125),(R (R Z3316 u112 112) u124 124)⟩,⟨(R u65 Z840 65),(R (R Z1471 u30 30) u157 157),(R Z2589 u122 122),Z3756⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3969,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1000,Z1712,Z2800⟩,⟨⟨(R u1 Z402 1),Z4048,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1161 71),(R u37 (R u7 Z1971 7) 37),(R u121 Z3039 121)⟩,⟨⟨Z693,(R Z4142 u43 43),Z693,Z693⟩,(R u121 Z1279 121),(R Z2379 u112 112),Z3376⟩,⟨Z875,Z1558,Z2643,(R Z3896 u12 12)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3988,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1028,Z1817,Z2833⟩,⟨⟨Z525,(R Z4067 u36 36),Z525,Z525⟩,Z1193,Z2064,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z736 71),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u48 Z2450 48),Z3443⟩,⟨Z899,Z1581,(R Z2698 u124 124),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3938,(R u65 Z33 65),(R u65 Z33 65)⟩,Z932,Z1614,Z2762⟩,⟨⟨(R u71 Z328 71),Z4013,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1089,(R u101 Z1889 101),Z2889⟩,⟨⟨Z605,Z4094,Z605,Z605⟩,Z1221,Z2222,(R Z3258 u125 125)⟩,⟨Z795,Z1431,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3956 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,Z966,(R Z1656 u94 94),Z2786⟩,⟨⟨(R u71 Z365 71),Z4033,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1127 u94 94),(R u101 Z1932 101),(R u57 Z2927 57)⟩,⟨⟨Z652,(R Z4117 u43 43),Z652,Z652⟩,(R u57 Z1248 57),Z2339,Z3321⟩,⟨(R u65 Z849 65),Z1487,Z2594,Z3816⟩⟩,⟨⟨⟨Z181,Z3975,Z181,Z181⟩,Z1005,(R u106 Z1752 106),Z2804⟩,⟨⟨(R u65 Z430 65),Z4052,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1169 71),(R u101 (R u71 Z1997 71) 101),(R u57 Z3110 57)⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4153,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,Z1296,(R Z2408 u43 43),Z3385⟩,⟨Z880,Z1563,Z2674,Z3900⟩⟩,⟨⟨⟨Z287,Z3994,Z287,Z287⟩,Z1050,Z1856,Z2841⟩,⟨⟨Z535,Z4073,Z535,Z535⟩,Z1197,(R u121 (R u106 Z2100 106) 121),Z3198⟩,⟨(R u71 Z745 71),Z1377,(R u57 Z2490 57),Z3500⟩,⟨Z904,Z1585,(R u37 Z2710 37),(R Z3916 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3923 u43 43),(R u1 Z16 1),(R u1 Z16 1)⟩,Z909,Z1591,(R u101 Z2736 101)⟩,⟨⟨(R Z297 u69 69),Z4000,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1058,(R Z1868 u108 108),Z2856⟩,⟨⟨Z577,(R Z4079 u36 36),Z577,Z577⟩,Z1202,(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R Z3210 u94 94) u122 122)⟩,⟨Z754,Z1389,Z2511,Z3521⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3943 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,Z944,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2768⟩,⟨⟨Z334,Z4019,Z334,Z334⟩,Z1105,(R u101 Z1896 101),Z2900⟩,⟨⟨Z628,Z4101,Z628,Z628⟩,Z1226,(R u37 Z2287 37),Z3292⟩,⟨(R Z809 u112 112),(R Z1444 u124 124),Z2573,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3962,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z991 u28 28) u148 148),(R u37 (R u1 Z1672 1) 37),Z2793⟩,⟨⟨(R u71 Z370 71),(R Z4038 u36 36),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1139 7),(R u101 Z1938 101),(R u121 Z2942 121)⟩,⟨⟨Z667,Z4124,Z667,Z667⟩,(R u121 Z1265 121),(R u106 Z2361 106),Z3328⟩,⟨Z859,(R (R Z1498 u94 94) u125 125),Z2621,Z3824⟩⟩,⟨⟨⟨Z186,Z3981,Z186,Z186⟩,Z1017,(R u106 Z1758 106),Z2811⟩,⟨⟨(R (R Z464 u12 12) u42 42),Z4059,(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,Z1177,(R u48 Z2031 48),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z713 7),Z4160,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1336 u94 94) u122 122),(R Z2432 u112 112),Z3413⟩,⟨Z885,Z1569,Z2683,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3929,(R u65 Z21 65),(R u65 Z21 65)⟩,Z914,Z1597,(R Z2748 u125 125)⟩,⟨⟨(R u7 Z315 7),Z4004,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1070 u69 69),(R u37 Z1874 37),Z2863⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4083,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,Z1210,(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z772,Z1393,(R u121 Z2525 121),Z3551⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3947 u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,Z950,Z1642,Z2773⟩,⟨⟨(R u7 Z341 7),Z4023,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1112,(R u101 (R Z1904 u69 69) 101),Z2908⟩,⟨⟨Z635,(R (R Z4106 u36 36) u43 43),Z635,Z635⟩,Z1231,(R u101 Z2313 101),(R (R Z3311 u112 112) u124 124)⟩,⟨(R u1 Z821 1),(R (R Z1468 u30 30) u157 157),Z2583,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3966,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 (R u65 Z1698 65) 101),Z2797⟩,⟨⟨(R u1 Z392 1),Z4044,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1148 7),Z1957,(R u121 Z3036 121)⟩,⟨⟨Z680,Z4130,Z680,Z680⟩,(R u121 Z1274 121),(R u106 Z2373 106),Z3359⟩,⟨Z869,Z1555,Z2639,Z3867⟩⟩,⟨⟨⟨Z261,Z3985,Z261,Z261⟩,Z1021,Z1799,Z2829⟩,⟨⟨Z520,Z4064,Z520,Z520⟩,Z1187,(R Z2058 u112 112),Z3158⟩,⟨⟨(R u7 Z723 7),Z4167,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),(R u48 Z2444 48),Z3424⟩,⟨Z894,Z1577,Z2692,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,Z1604,Z2757⟩,⟨⟨(R u71 Z321 71),(R Z4009 u43 43),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1077,(R u37 Z1882 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4091,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,Z1217,(R Z2219 u108 108),Z3245⟩,⟨Z785,Z1425,Z2541,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3952 u12 12) u43 43),(R u65 Z65 65),(R u65 Z65 65)⟩,Z958,(R Z1653 u94 94),Z2781⟩,⟨⟨(R u71 Z361 71),Z4029,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1124 u94 94),(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨⟨(R Z647 u69 69),(R Z4112 u36 36),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u57 Z1242 57),Z2329,Z3317⟩,⟨(R u65 Z843 65),(R (R Z1472 u30 30) u157 157),(R Z2591 u122 122),Z3757⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3970,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,Z1001,(R (R Z1734 u36 36) u42 42),Z2801⟩,⟨⟨(R Z410 u137 137),Z4049,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u71 Z1163 71),(R u37 (R u7 Z1973 7) 37),(R u121 Z3040 121)⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4143 u43 43),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,(R u121 Z1280 121),Z2382,Z3380⟩,⟨Z877,Z1559,Z2644,Z3897⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3989,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1032,Z1845,Z2834⟩,⟨⟨Z526,Z4068,Z526,Z526⟩,Z1194,(R (R Z2086 u42 42) u43 43),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z739 71),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u48 (R u44 Z2453 44) 48),Z3445⟩,⟨Z901,Z1582,(R Z2699 u124 124),Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3939 u12 12),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z935,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2764⟩,⟨⟨(R u71 Z330 71),Z4015,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1890 101),Z2890⟩,⟨⟨Z609,Z4095,Z609,Z609⟩,Z1222,Z2276,(R Z3259 u125 125)⟩,⟨Z796,Z1432,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3639⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z3958 u12 12),(R Z87 u74 74),(R Z87 u74 74)⟩,Z968,Z1657,Z2788⟩,⟨⟨(R u71 Z366 71),Z4034,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1128 u94 94),(R u101 Z1933 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z653,Z4120,Z653,Z653⟩,(R u57 Z1250 57),(R u48 Z2343 48),Z3322⟩,⟨(R u65 Z851 65),Z1490,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3818⟩⟩,⟨⟨⟨Z182,Z3976,Z182,Z182⟩,Z1007,(R u106 Z1753 106),Z2805⟩,⟨⟨(R Z436 u74 74),(R Z4053 u36 36),(R Z436 u74 74),(R Z436 u74 74)⟩,(R u71 Z1171 71),(R u101 (R u71 Z1999 71) 101),(R u57 Z3111 57)⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4154,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2420,Z3386⟩,⟨Z881,Z1564,Z2676,Z3901⟩⟩,⟨⟨⟨Z290,Z3995,Z290,Z290⟩,Z1051,Z1860,Z2843⟩,⟨⟨Z538,Z4074,Z538,Z538⟩,Z1198,(R u121 Z2102 121),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u71 Z746 71),Z1381,(R u57 Z2493 57),Z3501⟩,⟨Z905,Z1586,(R u37 Z2716 37),Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3924 u43 43),(R u1 Z17 1),(R u1 Z17 1)⟩,Z910,Z1592,(R u101 Z2738 101)⟩,⟨⟨(R Z298 u69 69),Z4001,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1060,(R Z1869 u108 108),Z2857⟩,⟨⟨Z578,(R Z4080 u36 36),Z578,Z578⟩,Z1203,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3211⟩,⟨Z758,Z1390,(R u121 Z2516 121),Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3944 u12 12),(R u1 Z39 1),(R u1 Z39 1)⟩,Z945,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2769⟩,⟨⟨(R u7 Z337 7),Z4020,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1106,(R u101 Z1898 101),Z2903⟩,⟨⟨Z629,Z4102,Z629,Z629⟩,Z1227,(R u101 Z2304 101),Z3294⟩,⟨Z811,(R Z1445 u124 124),Z2574,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3963,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 (R u1 Z1677 1) 37),Z2794⟩,⟨⟨Z386,Z4039,Z386,Z386⟩,(R u7 Z1143 7),(R u101 Z1939 101),(R u121 Z2943 121)⟩,⟨⟨(R (R Z675 u30 30) u142 142),Z4125,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,(R u121 Z1268 121),(R u106 Z2362 106),Z3351⟩,⟨Z864,(R Z1499 u125 125),Z2630,Z3825⟩⟩,⟨⟨⟨Z187,Z3982,Z187,Z187⟩,Z1018,Z1761,Z2813⟩,⟨⟨(R (R Z466 u12 12) u42 42),Z4060,(R (R Z466 u12 12) u42 42),(R (R Z466 u12 12) u42 42)⟩,Z1182,Z2049,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z716 7),Z4161,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z1337 u74 74) u94 94) u122 122),(R u48 (R u44 Z2436 44) 48),Z3415⟩,⟨Z887,Z1571,Z2685,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3930,(R u65 Z22 65),(R u65 Z22 65)⟩,Z917,Z1598,Z2753⟩,⟨⟨(R u7 Z316 7),(R Z4005 u36 36),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1072 u69 69),(R u37 Z1876 37),Z2869⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4084,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,Z1212,Z2214,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u48 Z773 48),Z1421,(R u121 Z2529 121),Z3559⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3948 u12 12) u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,Z952,Z1649,Z2776⟩,⟨⟨(R u7 Z342 7),Z4024,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1115,Z1905,Z2909⟩,⟨⟨Z637,(R Z4108 u36 36),Z637,Z637⟩,Z1233,(R u101 Z2317 101),(R (R Z3313 u112 112) u124 124)⟩,⟨(R u1 Z823 1),(R (R Z1469 u30 30) u157 157),Z2586,Z3701⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3967,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z997,(R u101 (R u65 Z1703 65) 101),Z2798⟩,⟨⟨(R u1 Z396 1),Z4045,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1149 7),Z1958,(R u121 Z3037 121)⟩,⟨⟨Z682,Z4131,Z682,Z682⟩,(R u121 Z1276 121),(R u106 Z2374 106),Z3372⟩,⟨Z871,Z1556,Z2641,Z3868⟩⟩,⟨⟨⟨Z264,Z3986,Z264,Z264⟩,Z1022,Z1813,Z2830⟩,⟨⟨Z522,Z4065,Z522,Z522⟩,Z1189,(R Z2059 u112 112),Z3166⟩,⟨(R u7 Z725 7),Z1341,(R u48 (R u44 Z2446 44) 48),Z3427⟩,⟨Z895,Z1579,(R Z2694 u124 124),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,Z1605,Z2758⟩,⟨⟨(R u71 Z322 71),Z4011,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1083,(R u37 Z1883 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z599,Z4092,Z599,Z599⟩,Z1219,(R Z2220 u108 108),Z3247⟩,⟨Z787,Z1426,Z2548,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3954 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,Z961,(R Z1654 u94 94),Z2783⟩,⟨⟨(R u71 Z362 71),Z4030,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1125,(R u37 Z1913 37),(R u57 Z2925 57)⟩,⟨⟨(R Z649 u69 69),(R Z4113 u36 36),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u57 Z1244 57),(R u48 Z2332 48),Z3318⟩,⟨(R u65 Z845 65),(R Z1473 u157 157),(R Z2592 u122 122),Z3773⟩⟩,⟨⟨⟨Z178,(R Z3972 u43 43),Z178,Z178⟩,Z1002,(R u106 Z1749 106),Z2802⟩,⟨⟨(R u65 Z424 65),Z4050,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1165 71),(R u37 (R u7 Z1974 7) 37),(R u121 Z3041 121)⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4145 u43 43),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,Z1282,(R u48 Z2385 48),Z3382⟩,⟨Z878,Z1560,Z2645,Z3898⟩⟩,⟨⟨⟨Z284,(R Z3991 u43 43),Z284,Z284⟩,(R Z1046 u5 5),Z1847,Z2837⟩,⟨⟨Z529,Z4069,Z529,Z529⟩,Z1195,(R u121 (R u106 Z2093 106) 121),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z740 71),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3449⟩,⟨Z902,Z1583,Z2700,Z3914⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3940 u12 12),Z35,Z35⟩,Z938,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2765⟩,⟨⟨(R u71 Z331 71),Z4016,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1891 101),Z2892⟩,⟨⟨(R Z621 u5 5),Z4096,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1223,(R u37 Z2278 37),(R Z3260 u125 125)⟩,⟨Z798,Z1434,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3644⟩⟩,⟨⟨⟨Z88,(R Z3959 u12 12),Z88,Z88⟩,Z969,(R Z1658 u94 94),Z2790⟩,⟨⟨(R u71 Z367 71),Z4035,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1132 7),(R u101 Z1934 101),(R u121 Z2936 121)⟩,⟨⟨Z656,Z4121,Z656,Z656⟩,(R u57 Z1251 57),(R u48 Z2344 48),Z3323⟩,⟨(R u65 Z853 65),(R (R Z1495 u94 94) u125 125),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨Z183,Z3978,Z183,Z183⟩,Z1012,Z1754,Z2806⟩,⟨⟨Z446,Z4054,Z446,Z446⟩,(R u71 Z1172 71),(R u101 (R u71 Z2000 71) 101),(R u57 Z3112 57)⟩,⟨⟨Z705,Z4156,Z705,Z705⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2424,Z3388⟩,⟨Z882,Z1565,Z2677,Z3902⟩⟩,⟨⟨⟨Z293,Z3997,Z293,Z293⟩,Z1053,(R Z1865 u108 108),Z2845⟩,⟨⟨Z541,Z4075,Z541,Z541⟩,Z1199,(R u121 Z2106 121),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u71 Z748 71),Z1384,(R u57 Z2497 57),Z3505⟩,⟨Z906,Z1588,(R Z2722 u181 181),Z3918⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2468318 ok2468318)
