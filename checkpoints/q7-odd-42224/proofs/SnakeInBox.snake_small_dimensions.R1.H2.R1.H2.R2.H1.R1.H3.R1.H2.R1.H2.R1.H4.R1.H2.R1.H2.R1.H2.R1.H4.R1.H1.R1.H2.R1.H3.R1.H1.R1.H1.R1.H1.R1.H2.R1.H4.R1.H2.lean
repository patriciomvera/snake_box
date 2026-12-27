import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s1859764 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 57349) (lf 57349)) (node (lf 11476967587) (lf 15436734566) (lf 11476967587) (lf 11476967587)) (lf 12953559227) (lf 6913024035)) (node (node (lf 95118293049477) (lf 3309933) (lf 95118293049477) (lf 95118293049477)) (lf 1384489) (lf 11806492703664571285536) (lf 1071986469458690218)) (node (node (lf 99516339626131) (lf 92369177608216) (lf 99516339626131) (lf 99516339626131)) (lf 7449468971) (lf 7315496973) (lf 974935)) (node (node (lf 1286173) (lf 12080144436) (lf 1286173) (lf 1286173)) (lf 1387141674136010772) (lf 9076798001593970114710) (lf 3547567))) (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 55528894308389) (lf 139653278580836) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244527) (lf 1062977070778040516)) (node (node (lf 1695889) (lf 3424633) (lf 1695889) (lf 1695889)) (lf 8560081976655523119240) (lf 55531042086981) (lf 15906480301)) (node (node (lf 30238247673875) (lf 92369446043676) (lf 30238247673875) (lf 30238247673875)) (lf 35737416622125) (lf 1827023) (lf 206716776923240)) (node (node (lf 6375612447) (lf 116560447045686) (lf 6375612447) (lf 6375612447)) (lf 105015642841239) (lf 1794139) (lf 3326231))) (node (node (node (lf 13221798021) (lf 3375445) (lf 13221798021) (lf 13221798021)) (lf 125906229469349) (lf 96114251522628260181950494) (lf 9076870068535266394310)) (node (node (lf 14027202705) (lf 10469212167) (lf 14027202705) (lf 14027202705)) (lf 1053937981860438178) (lf 15503909063) (lf 140203773452463)) (node (node (lf 118209782145171) (lf 94569274638376) (lf 118209782145171) (lf 118209782145171)) (lf 106114751733905) (lf 14698602707) (lf 69827243663455)) (node (node (lf 8191210140627843104918) (lf 139650460008506) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105565331456152) (lf 1843413) (lf 3178785))) (node (node (node (lf 9739988966106397196292) (lf 3342687) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 56628003282983) (lf 140200551833759) (lf 15638257833)) (node (node (lf 46730922074131) (lf 1597575) (lf 46730922074131) (lf 46730922074131)) (lf 130303739125925) (lf 630851) (lf 1007699)) (node (node (lf 10268876937) (lf 100067101294636) (lf 10268876937) (lf 10268876937)) (lf 12550840499) (lf 48934106587159) (lf 211114890608704)) (node (node (lf 106113677893785) (lf 14362894422) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 123710025162911) (lf 3244331)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506487) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8338730055520019054755) (lf 15034122324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685107373) (lf 15369789603)) (node (node (lf 918828892453732493) (lf 3285391) (lf 918828892453732493) (lf 918828892453732493)) (lf 57727649128457) (lf 106115557105825) (lf 1639370194860933196)) (node (node (lf 117108525703317) (lf 102264782405656) (lf 117108525703317) (lf 117108525703317)) (lf 11879702699) (lf 1679557) (lf 8523800631)) (node (node (lf 10478020867438799962132) (lf 116560312827956) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 12685058197) (lf 5973401625) (lf 3227913))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (lf 55528357404677) (lf 35738356211743) (lf 1062977070777794724)) (node (node (lf 1695919) (lf 3539321) (lf 1695919) (lf 1695919)) (lf 58827831877675) (lf 11953940561512599404548) (lf 1957999)) (node (node (lf 47832447000599) (lf 102265050841116) (lf 47832447000599) (lf 47832447000599)) (lf 35737416605713) (lf 14027432081) (lf 8523833451)) (node (node (lf 6375858207) (lf 126456051843126) (lf 6375858207) (lf 6375858207)) (lf 12953510069) (lf 1827035) (lf 3490073))) (node (node (node (lf 188423) (lf 3490133) (lf 188423) (lf 188423)) (lf 125905692565637) (lf 140200686117051) (lf 9076870068535266164902)) (node (node (lf 1812111379) (lf 11543085063) (lf 1812111379) (lf 1812111379)) (lf 26941055131685) (lf 14564335815) (lf 16040730801)) (node (node (lf 7896026205551422750854) (lf 105564391079976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7084346957107568115856) (lf 48933972369477) (lf 115457138711704186634616894)) (node (node (lf 35736342749209) (lf 13893107776) (lf 35736342749209) (lf 35736342749209)) (lf 34638576115739) (lf 1745101) (lf 3309861))) (node (node (node (lf 10268778629) (lf 3424613) (lf 10268778629) (lf 10268778629)) (lf 88858040197222780681601030) (lf 9371806279240076607646) (lf 1908905)) (node (node (lf 29139004497941) (lf 14227767303) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488486564) (lf 1695949) (lf 679987)) (node (node (lf 32437673631771) (lf 13087637548) (lf 32437673631771) (lf 32437673631771)) (lf 12282388643) (lf 103367511432038939215151126) (lf 3219847)) (node (node (lf 123708011454617) (lf 15302418532) (lf 123708011454617) (lf 123708011454617)) (lf 35738222026805) (lf 8265145767599913156766) (lf 3440941)))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 15034138710) (lf 55528088969251) (lf 55528088969251)) (lf 12953559197) (lf 1876069)) (node (node (lf 647185) (lf 3359091) (lf 647185) (lf 647185)) (lf 10920940892388331929608) (lf 581699) (lf 15906726061)) (node (node (lf 99516339626117) (lf 10201194520) (lf 99516339626117) (lf 99516339626117)) (lf 12819226795) (lf 1679501) (lf 17114783975)) (node (node (lf 86322065875085) (lf 126455917625396) (lf 86322065875085) (lf 86322065875085)) (lf 30239992635415) (lf 15101272279) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (lf 99517145063587) (lf 34638576148527) (lf 61029808136231)) (node (node (lf 2214731789) (lf 3359103) (lf 2214731789) (lf 2214731789)) (lf 102816082665643) (lf 15369674949) (lf 16040943847)) (node (node (lf 84022336846697872777953286) (lf 10469629980) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11879702701) (lf 15101206673) (lf 8255135803)) (node (node (lf 12819112095) (lf 13087752250) (lf 12819112095) (lf 12819112095)) (lf 12953510041) (lf 14967070875) (lf 3277083))) (node (node (node (lf 1237127) (lf 3490135) (lf 1237127) (lf 1237127)) (lf 8412490009117514285188) (lf 140200686117039) (lf 57731273498665)) (node (node (lf 10403094675) (lf 12214255623) (lf 10403094675) (lf 10403094675)) (lf 59926672416781) (lf 15637995657) (lf 130857723101360)) (node (node (lf 48929945346069) (lf 13892911144) (lf 48929945346069) (lf 48929945346069)) (lf 3557187619) (lf 1531272257522515988) (lf 140204310388959)) (node (node (lf 35736342700049) (lf 125357211287616) (lf 35736342700049) (lf 35736342700049)) (lf 94905178124558541550665770) (lf 1826911) (lf 3309863))) (node (node (node (lf 6198790635083801870468) (lf 3359079) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127004935774371) (lf 70922862583869) (lf 7449960547)) (node (node (lf 46732801155093) (lf 1835015) (lf 46732801155093) (lf 46732801155093)) (lf 8707709976289488437388) (lf 1925327) (lf 2023603)) (node (node (lf 10404224882845128286226) (lf 117659287601196) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 6863008549520194945170) (lf 118211661586583) (lf 3293443)) (node (node (lf 8265006124671490523280) (lf 14227767375) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 33539064504349) (lf 15101321425) (lf 3244337)))) (node (node (node (node (lf 1597587) (lf 3244349) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 15302656100) (lf 29140078370853) (lf 29140078370853)) (lf 12684992669) (lf 13134568226422340206628)) (node (node (lf 9961593105864873607174) (lf 3539315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15637749927) (lf 1630403) (lf 15906676941)) (node (node (lf 7822122132367603810436) (lf 15033630744) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040583343) (lf 778319) (lf 16577781943)) (node (node (lf 1302559) (lf 12214362166) (lf 1302559) (lf 1302559)) (lf 11437512784544503578646) (lf 123709622493337) (lf 3490067))) (node (node (node (lf 10000375941) (lf 3244363) (lf 10000375941) (lf 10000375941)) (lf 99517413531813) (lf 69823216705567) (lf 108203214782563847118569510)) (node (node (lf 9731940489) (lf 3539327) (lf 9731940489) (lf 9731940489)) (lf 129205167038635) (lf 8412670172895966150788) (lf 16040911023)) (node (node (lf 100615582834835) (lf 15033663516) (lf 100615582834835) (lf 100615582834835)) (lf 106114751766697) (lf 5704933395) (lf 70927023825007)) (node (node (lf 14966579355) (lf 117660227125306) (lf 14966579355) (lf 14966579355)) (lf 12148088985) (lf 15101288605) (lf 3473693))) (node (node (node (lf 13745036271621) (lf 3211615) (lf 13745036271621) (lf 13745036271621)) (lf 1368103) (lf 140200551866551) (lf 15638257893)) (node (node (lf 14161240211) (lf 12885426183) (lf 14161240211) (lf 14161240211)) (lf 90673421238059478307602444) (lf 1044953874094915720) (lf 974947)) (node (node (lf 10330573015638421454868) (lf 125355600674856) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3691405331) (lf 14295916741) (lf 140204243140798)) (node (node (lf 106113677910169) (lf 1597519) (lf 106113677910169) (lf 106113677910169)) (lf 94905178124557991190806554) (lf 12913288357382577569822) (lf 3424553))) (node (node (node (lf 9887797121270329483268) (lf 3539303) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875298467) (lf 11806492703664705601584) (lf 15906726059)) (node (node (lf 46732801122309) (lf 15436144742) (lf 46732801122309) (lf 46732801122309)) (lf 4228259887) (lf 1053962173398220994) (lf 135255098540210)) (node (node (lf 120409073885339) (lf 139649520484396) (lf 120409073885339) (lf 120409073885339)) (lf 1387141674136125476) (lf 8191327264458147414166) (lf 3449251)) (node (node (lf 2886000675) (lf 1835087) (lf 2886000675) (lf 2886000675)) (lf 35738221912093) (lf 6913040483) (lf 3424565))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 17046683727) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 7181459491)) (node (node (lf 112711552966797) (lf 3162479) (lf 112711552966797) (lf 112711552966797)) (lf 26940786663461) (lf 12953575613) (lf 1941613)) (node (node (lf 117110136283283) (lf 94568200896536) (lf 117110136283283) (lf 117110136283283)) (lf 4228243495) (lf 14027432133) (lf 974903)) (node (node (lf 18143888236565) (lf 13087703092) (lf 18143888236565) (lf 18143888236565)) (lf 12685058227) (lf 1777753) (lf 3383707))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 55528088969221) (lf 139653412798566) (lf 55528088969221) (lf 55528088969221)) (lf 35738356244511) (lf 1062977070778040484)) (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (lf 1400875) (lf 46734412128261) (lf 15906676941)) (node (node (lf 47830433718291) (lf 94568469331996) (lf 47830433718291) (lf 47830433718291)) (lf 35737416622121) (lf 1958095) (lf 206716776923224)) (node (node (lf 2080595991) (lf 117659958689846) (lf 2080595991) (lf 2080595991)) (lf 100617327796375) (lf 6376087635) (lf 3375385))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130181) (lf 106115691405495) (lf 9076870068535266394278)) (node (node (lf 7674638256168252833928) (lf 10470088732) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053944579064430763) (lf 8486466157489704943750) (lf 9372022478413690945710)) (node (node (lf 118209782210711) (lf 98967321215016) (lf 118209782210711) (lf 118209782210711)) (lf 12953460905) (lf 14430134419) (lf 69826438225983)) (node (node (lf 1318945) (lf 12885450816) (lf 1318945) (lf 1318945)) (lf 105565197238424) (lf 15101239453) (lf 3277089))) (node (node (node (lf 9740061023700435124228) (lf 3514795) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 56628540153895) (lf 7084410014100092207262) (lf 1908965)) (node (node (lf 29139004465171) (lf 1695751) (lf 29139004465171) (lf 29139004465171)) (lf 103915728511141) (lf 745551) (lf 1007667)) (node (node (lf 14563877013) (lf 102266124582956) (lf 14563877013) (lf 14563877013)) (lf 12148170915) (lf 48934106488855) (lf 3162371)) (node (node (lf 123705863938201) (lf 1835075) (lf 123705863938201) (lf 123705863938201)) (lf 846779546229620890) (lf 140202833862815) (lf 3260715)))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 125358553464916) (lf 1351717) (lf 1351717)) (lf 12685107357) (lf 15772475619)) (node (node (lf 918828892453707908) (lf 3309935) (lf 918828892453707908) (lf 918828892453707908)) (lf 10920688686960707141640) (lf 869299194305052832) (lf 1639370194860736556)) (node (node (lf 99516071190661) (lf 105563317338136) (lf 99516071190661) (lf 99516071190661)) (lf 12819243183) (lf 15906480325) (lf 7986798679)) (node (node (lf 10478020865789331144716) (lf 117659824472116) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 103915996881045) (lf 5973385241) (lf 3326221))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (lf 55528894275589) (lf 69823350956087) (lf 1892455)) (node (node (lf 927837191354318982) (lf 3187075) (lf 927837191354318982) (lf 927837191354318982)) (lf 10994520702001000833058) (lf 14295867589) (lf 69826438291503)) (node (node (lf 30238650327059) (lf 105563585773596) (lf 30238650327059) (lf 30238650327059)) (lf 35737416572945) (lf 1843409) (lf 8523833435)) (node (node (lf 86441664369572614550798358) (lf 139650191573046) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12282405033) (lf 1794259) (lf 3522841))) (node (node (node (lf 319495) (lf 3539285) (lf 319495) (lf 319495)) (lf 125906229436549) (lf 106115691372719) (lf 9076870067985174806694)) (node (node (lf 1812127763) (lf 11543830572) (lf 1812127763) (lf 1812127763)) (lf 59926672416811) (lf 15638077639) (lf 130857723298000)) (node (node (lf 1253401) (lf 11274838056) (lf 1253401) (lf 1253401)) (lf 1466419) (lf 46734814781461) (lf 115457138711704186097745982)) (node (node (lf 18143888220177) (lf 116561118134336) (lf 18143888220177) (lf 18143888220177)) (lf 34638576050203) (lf 1745053) (lf 3211559))) (node (node (node (lf 11342520453) (lf 3457381) (lf 11342520453) (lf 11342520453)) (lf 88859811084653856798556166) (lf 1581121) (lf 1925227)) (node (node (lf 46731190542357) (lf 14228185172) (lf 46731190542357) (lf 46731190542357)) (lf 8707655931444491223180) (lf 1794253) (lf 13651140118577370775602)) (node (node (lf 32437539397651) (lf 11543371820) (lf 32437539397651) (lf 32437539397651)) (lf 12282388627) (lf 103367511405016791359471638) (lf 3227907)) (node (node (lf 123708011454609) (lf 15436636262) (lf 123708011454609) (lf 123708011454609)) (lf 35738222026797) (lf 9371954918371161129118) (lf 3457325)))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 125358687682646) (lf 29140078338083) (lf 29140078338083)) (lf 103915996946589) (lf 59930430971973)) (node (node (lf 385055) (lf 3391859) (lf 385055) (lf 385055)) (lf 10920940892388331913224) (lf 680003) (lf 15906726117)) (node (node (lf 117110136348821) (lf 13892780056) (lf 117110136348821) (lf 117110136348821)) (lf 16040452267) (lf 15906480269) (lf 17114783959)) (node (node (lf 103914386186389) (lf 139650057355316) (lf 103914386186389) (lf 103914386186389)) (lf 34638307581975) (lf 123709622509721) (lf 3260687))) (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (lf 125905424130211) (lf 34638576148511) (lf 108203214782563847118798918)) (node (node (lf 2214731785) (lf 3383707) (lf 2214731785) (lf 2214731785)) (lf 129204361732267) (lf 14295801989) (lf 17114718443)) (node (node (lf 84023517438318590189256710) (lf 13892812828) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751783081) (lf 1728595) (lf 1941693)) (node (node (lf 14966595743) (lf 12482895930) (lf 14966595743) (lf 14966595743)) (lf 12282306713) (lf 14698569883) (lf 3375389))) (node (node (node (lf 1368199) (lf 3539287) (lf 1368199) (lf 1368199)) (lf 8412526037914533249156) (lf 140200686117023) (lf 7047274537)) (node (node (lf 12013707411) (lf 12214919222) (lf 12013707411) (lf 12013707411)) (lf 90671650296583557193433100) (lf 1044953874766020804) (lf 130857454665904)) (node (node (lf 48929945346057) (lf 116559507521576) (lf 48929945346057) (lf 48929945346057)) (lf 3557187603) (lf 12544182333624451366932) (lf 140203773386943)) (node (node (lf 10625473221738958618640) (lf 126456722931776) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 94905178124558541550665754) (lf 69825364451415) (lf 3326247))) (node (node (node (lf 24740957921293) (lf 3408231) (lf 24740957921293) (lf 24740957921293)) (lf 100617059377319) (lf 70922862583857) (lf 7449960491)) (node (node (lf 29139004465157) (lf 1835143) (lf 29139004465157) (lf 29139004465157)) (lf 1433647) (lf 1794243) (lf 1859795)) (node (node (lf 10404368998033204142098) (lf 15033794604) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1482805) (lf 135804653068487) (lf 3326211)) (node (node (lf 1335331) (lf 14228774996) (lf 1335331) (lf 1335331)) (lf 33539064438813) (lf 15101272273) (lf 3260721)))) (node (node (node (node (lf 1597603) (lf 3211583) (lf 1597603) (lf 1597603)) (node (lf 24741763391493) (lf 15436873830) (lf 24741763391493) (lf 24741763391493)) (lf 7084401006900703232156) (lf 13134550210374361710628)) (node (node (lf 1187975) (lf 3252619) (lf 1187975) (lf 1187975)) (lf 11879653541) (lf 1728707) (lf 15906676909)) (node (node (lf 7822230220957683957892) (lf 125354526933016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8781505959783715651750) (lf 909391) (lf 16577650871)) (node (node (lf 2214846491) (lf 13087719478) (lf 2214846491) (lf 2214846491)) (lf 11437512780695877238806) (lf 14564368537) (lf 3211543))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13221601413) (lf 13221601413)) (lf 95119098552453) (lf 69823216672815) (lf 108203214782563297027211302)) (node (node (lf 11879456905) (lf 3342721) (lf 11879456905) (lf 11879456905)) (lf 102816082649251) (lf 1630279) (lf 17114718383)) (node (node (lf 118207768879251) (lf 125354795368476) (lf 118207768879251) (lf 118207768879251)) (lf 11879686313) (lf 102157552558725185994768402) (lf 70927023824959)) (node (node (lf 12819095703) (lf 15033909306) (lf 12819095703) (lf 12819095703)) (lf 12953395353) (lf 1794261) (lf 3490077))) (node (node (node (lf 22541129293829) (lf 3244383) (lf 22541129293829) (lf 22541129293829)) (lf 30239321546787) (lf 140200551866543) (lf 128108608659625)) (node (node (lf 7748434236364146507923) (lf 12886007872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318390292645) (lf 1044953874766020744) (lf 974931)) (node (node (lf 10330573011789929414664) (lf 126455112319016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3959840803) (lf 14295802005) (lf 140203706269886)) (node (node (lf 123705863954585) (lf 14227767363) (lf 123705863954585) (lf 123705863954585)) (lf 105016045559979) (lf 123710025195735) (lf 3457321))) (node (node (node (lf 95117487743109) (lf 3359083) (lf 95117487743109) (lf 95117487743109)) (lf 127005875364007) (lf 11806492703664705601568) (lf 16040943843)) (node (node (lf 86321931657363) (lf 17046683655) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 1679437) (lf 2023543)) (node (node (lf 102815008776339) (lf 100067638165556) (lf 102815008776339) (lf 102815008776339)) (lf 1387141674136125460) (lf 9076798002144061571222) (lf 3457285)) (node (node (lf 3422871587) (lf 1835215) (lf 3422871587) (lf 3422871587)) (lf 33538661785629) (lf 7181475939) (lf 3473717))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 17047347326) (lf 15235080355) (lf 15235080355)) (lf 12685107381) (lf 15504023779)) (node (node (lf 918820095555379332) (lf 3211631) (lf 918820095555379332) (lf 918820095555379332)) (lf 22542605918217) (lf 106115691421873) (lf 59930565189677)) (node (node (lf 86321931657349) (lf 98966247473176) (lf 86321931657349) (lf 86321931657349)) (lf 7449468967) (lf 1712333) (lf 8523800679)) (node (node (lf 85835946946058649289785356) (lf 12080242740) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 103915996995749) (lf 5973401685) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (lf 29140078338053) (lf 69823350956091) (lf 1044961022799544484)) (node (node (lf 1433735) (lf 3473785) (lf 1433735) (lf 1433735)) (lf 32438747504683) (lf 55531042021381) (lf 15906676909)) (node (node (lf 30238650343447) (lf 98966515908636) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605737) (lf 1712333) (lf 206716105719896)) (node (node (lf 4228112407) (lf 15033876534) (lf 4228112407) (lf 4228112407)) (lf 105015642742935) (lf 6107586587) (lf 3408153))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (lf 99517413499013) (lf 106115691405487) (lf 8781695141208057757862)) (node (node (lf 1204243) (lf 11274616839) (lf 1204243) (lf 1204243)) (lf 1053944579064422562) (lf 14027382981) (lf 16040960177)) (node (node (lf 6715326495144419672198) (lf 100066832859176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11879653521) (lf 8043744303020015894674) (lf 115457138711704186634747998)) (node (node (lf 18144022470681) (lf 13087801408) (lf 18144022470681) (lf 18144022470681)) (lf 1531963) (lf 1843405) (lf 3359011))) (node (node (node (lf 84122371432581) (lf 3375461) (lf 84122371432581) (lf 84122371432581)) (lf 56628540137507) (lf 9371810785588751483038) (lf 15638241449)) (node (node (lf 46731190509587) (lf 1105999) (lf 46731190509587) (lf 46731190509587)) (lf 130303739076749) (lf 876623) (lf 811091)) (node (node (lf 7969714099905612644488) (lf 105564659515436) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148170899) (lf 52232641372183) (lf 3187075)) (node (node (lf 106113677861009) (lf 1835203) (lf 106113677861009) (lf 106113677861009)) (lf 855786745484361882) (lf 140202699612375) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 24741763391523) (lf 126458065109076) (lf 24741763391523) (lf 24741763391523)) (lf 12953559221) (lf 15504007331)) (node (node (lf 253969) (lf 3342703) (lf 253969) (lf 253969)) (lf 10920940892388331929636) (lf 1597507) (lf 15906726117)) (node (node (lf 117108257235077) (lf 10201096216) (lf 117108257235077) (lf 117108257235077)) (lf 16040468655) (lf 13758931085) (lf 7986798647)) (node (node (lf 10478020867438799912972) (lf 15033860148) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 846776247694688404) (lf 123709622509781) (lf 3162383))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (lf 88253503491431971867082756) (lf 69823350956079) (lf 61029942616103)) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (lf 10994736874783114616866) (lf 15369609413) (lf 13503516619794991923246)) (node (node (lf 47832446984211) (lf 10469531676) (lf 47832446984211) (lf 47832446984211)) (lf 11215841098488869093392) (lf 15101206673) (lf 8523833403)) (node (node (lf 10805829787) (lf 105565599039546) (lf 10805829787) (lf 10805829787)) (lf 12282405017) (lf 1794203) (lf 3195163))) (node (node (node (lf 581639) (lf 3359063) (lf 581639) (lf 581639)) (lf 6641602578041397330052) (lf 106115691372703) (lf 1908841)) (node (node (lf 3422740499) (lf 12080021511) (lf 3422740499) (lf 3422740499)) (lf 59926403964941) (lf 15638143175) (lf 130857723297968)) (node (node (lf 18143619768341) (lf 13087604776) (lf 18143619768341) (lf 18143619768341)) (lf 3691421747) (lf 48933972254741) (lf 115457138711701987074490430)) (node (node (lf 35736342732825) (lf 117660629778496) (lf 35736342732825) (lf 35736342732825)) (lf 67624193450011) (lf 1679517) (lf 3227943))) (node (node (node (lf 10268844169) (lf 3506533) (lf 10268844169) (lf 10268844169)) (lf 88859811120685952352403462) (lf 35738356260913) (lf 7449976939)) (node (node (lf 29138736029701) (lf 14362001415) (lf 29138736029701) (lf 29138736029701)) (lf 8707709976289488486540) (lf 1925325) (lf 2023651)) (node (node (lf 50029725442067) (lf 13892943916) (lf 50029725442067) (lf 50029725442067)) (lf 12550824099) (lf 103367511432038939215052822) (lf 3252619)) (node (node (lf 8265006124671624773784) (lf 17046683715) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 35738222026781) (lf 9371950412022486253726) (lf 3522861)))) (node (node (node (node (lf 1335431) (lf 3178813) (lf 1335431) (lf 1335431)) (node (lf 55528357404707) (lf 126458199326806) (lf 55528357404707) (lf 55528357404707)) (lf 12685058221) (lf 59930162274341)) (node (node (lf 647199) (lf 3424627) (lf 647199) (lf 647199)) (lf 11342766245) (lf 811075) (lf 15906726061)) (node (node (lf 117110136283269) (lf 116558433779736) (lf 117110136283269) (lf 117110136283269)) (lf 12819226791) (lf 1695823) (lf 17114783927)) (node (node (lf 10537361557) (lf 102266795671606) (lf 10537361557) (lf 10537361557)) (lf 11437260579116744491030) (lf 14564384921) (lf 3293455))) (node (node (node (lf 11074084997) (lf 3162443) (lf 11074084997) (lf 11074084997)) (lf 99517413499043) (lf 69823216705591) (lf 108203214782563847118798886)) (node (node (lf 3288473609) (lf 3408255) (lf 3288473609) (lf 3288473609)) (lf 102815948431523) (lf 15369543813) (lf 16040943791)) (node (node (lf 84023517546408279781031942) (lf 116558702215196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879702697) (lf 5839167571) (lf 1933500)) (node (node (lf 10671579287) (lf 13893058618) (lf 10671579287) (lf 10671579287)) (lf 12953493673) (lf 15101288661) (lf 3391773))) (node (node (node (lf 1630343) (lf 3359067) (lf 1630343) (lf 1630343)) (lf 8412526040113556504708) (lf 105015911309487) (lf 7047258153)) (node (node (lf 10403111059) (lf 12482723847) (lf 10403111059) (lf 10403111059)) (lf 90673421238059478307651620) (lf 972891882010476680) (lf 129757943038128)) (node (node (lf 18143619751945) (lf 117659019165736) (lf 18143619751945) (lf 18143619751945)) (lf 3959873587) (lf 1531270608053633044) (lf 140204243271902)) (node (node (lf 88521357631641) (lf 139650862661696) (lf 88521357631641) (lf 88521357631641)) (lf 94905178124558541550600218) (lf 69825364418591) (lf 3375401))) (node (node (node (lf 24740957888517) (lf 3424615) (lf 24740957888517) (lf 24740957888517)) (lf 127005338443943) (lf 70922862583841) (lf 109412288176133265261609002)) (node (node (lf 46731190509573) (lf 15301640199) (lf 46731190509573) (lf 46731190509573)) (lf 3288719403) (lf 1925315) (lf 1859763)) (node (node (lf 102815008792731) (lf 125355869110316) (lf 102815008792731) (lf 102815008792731)) (lf 33538661720085) (lf 122609976533143) (lf 3350935)) (node (node (lf 2617548835) (lf 14362001487) (lf 2617548835) (lf 2617548835)) (lf 35738221977645) (lf 1013431976446263456) (lf 3375413)))) (node (node (node (node (lf 873787397950718084) (lf 3277119) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357437477) (lf 17047486590) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 13134568224772871192612)) (node (node (lf 1302673) (lf 3375481) (lf 1302673) (lf 1302673)) (lf 15637749925) (lf 1859779) (lf 1941709)) (node (node (lf 1237015) (lf 126454038577176) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 1712335) (lf 8658018393)) (node (node (lf 2214846487) (lf 12214460470) (lf 2214846487) (lf 2214846487)) (lf 11437512784544503480342) (lf 15101272217) (lf 3227927))) (node (node (node (lf 11074183301) (lf 3342667) (lf 11074183301) (lf 11074183301)) (lf 125905692598437) (lf 69823216672799) (lf 128108608643239)) (node (node (lf 14026940553) (lf 10200743943) (lf 14026940553) (lf 14026940553)) (lf 129205167022243) (lf 12027664488512300269574) (lf 140203773485287)) (node (node (lf 118208171548823) (lf 126454307012636) (lf 118208171548823) (lf 118208171548823)) (lf 12953460909) (lf 14430150867) (lf 70927023726655)) (node (node (lf 14966579351) (lf 125356808634426) (lf 14966579351) (lf 14966579351)) (lf 105565331554472) (lf 1794205) (lf 3522845))) (node (node (node (lf 22541666164741) (lf 3277151) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613411) (lf 140200551866527) (lf 1908967)) (node (node (lf 1220629) (lf 1597447) (lf 1220629) (lf 1220629)) (lf 103915728511147) (lf 1044953874766004360) (lf 974899)) (node (node (lf 10330573015638421454856) (lf 139649252048936) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3959840787) (lf 972894631594852500) (lf 1148553160883421374)) (node (node (lf 123708011454623) (lf 14228676692) (lf 123708011454623) (lf 123708011454623)) (lf 855787295844221098) (lf 140202833862875) (lf 3522857))) (node (node (node (lf 95118293082253) (lf 3178861) (lf 95118293082253) (lf 95118293082253)) (lf 6715398561535624495238) (lf 96718788228421268288176160) (lf 16040943787)) (node (node (lf 99516071190675) (lf 17046757502) (lf 99516071190675) (lf 99516071190675)) (lf 3154468903) (lf 7315497029) (lf 1040503)) (node (node (lf 120409073868947) (lf 102266661453876) (lf 120409073868947) (lf 120409073868947)) (lf 1387137825643986964) (lf 9076770979996205891734) (lf 3482023)) (node (node (lf 87650737709102135901454371) (lf 15301640271) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11658630518499585654812) (lf 6778806307) (lf 3506485))))) (node (node (node (node (node (lf 286739) (lf 3473719) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 117661971955796) (lf 12013887651) (lf 12013887651)) (lf 103916399599773) (lf 15772459235)) (node (node (lf 918828891648401540) (lf 3244399) (lf 918828891648401540) (lf 918828891648401540)) (lf 26940786647049) (lf 12953559217) (lf 59930162339885)) (node (node (lf 99516339658901) (lf 100065759117336) (lf 99516339658901) (lf 99516339658901)) (lf 7449600047) (lf 15906513101) (lf 8523800663)) (node (node (lf 10477894764999764770828) (lf 13893009460) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 12685058213) (lf 48934106603545) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (lf 55528894341157) (lf 35738356211759) (lf 1062975421309026468)) (node (node (lf 1695903) (lf 3506553) (lf 1695903) (lf 1695903)) (lf 32438613270563) (lf 11953868503918561476612) (lf 15906480301)) (node (node (lf 47830836387863) (lf 100066027552796) (lf 47830836387863) (lf 47830836387863)) (lf 26941055115281) (lf 14027432081) (lf 206716776808536)) (node (node (lf 6375596055) (lf 125356540198966) (lf 6375596055) (lf 6375596055)) (lf 9076653868811560468630) (lf 12765696389844703002650) (lf 3424537))) (node (node (node (lf 73735) (lf 3473749) (lf 73735) (lf 73735)) (lf 125906229502117) (lf 106115691405471) (lf 9076843046387410583718)) (node (node (lf 1543675923) (lf 11275395112) (lf 1543675923) (lf 1543675923)) (lf 1417261) (lf 15637995717) (lf 16040927409)) (node (node (lf 7895918115861830975622) (lf 102265856147496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953460881) (lf 1744981) (lf 115457138711704186634747966)) (node (node (lf 35736342749213) (lf 12885549120) (lf 35736342749213) (lf 35736342749213)) (lf 33539064422427) (lf 1843357) (lf 3457315))) (node (node (node (lf 9731907717) (lf 3391845) (lf 9731907717) (lf 9731907717)) (lf 56628540203047) (lf 9371810785588483047582) (lf 15638241449)) (node (node (lf 46732801122323) (lf 1695879) (lf 46732801122323) (lf 46732801122323)) (lf 6936768500368374268044) (lf 12175328519692063703106) (lf 811059)) (node (node (lf 1269787) (lf 11543273516) (lf 1269787) (lf 1269787)) (lf 12550856883) (lf 103367511432038939215151174) (lf 3195139)) (node (node (lf 123705863905425) (lf 15301640259) (lf 123705863905425) (lf 123705863905425)) (lf 1548349) (lf 140202699579551) (lf 3391789)))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 139652204838996) (lf 29139809902627) (lf 29139809902627)) (lf 12953559213) (lf 15772442787)) (node (node (lf 385041) (lf 3482023) (lf 385041) (lf 385041)) (lf 10920940888539839889416) (lf 565315) (lf 1941739)) (node (node (lf 117110136316053) (lf 13087473688) (lf 117110136316053) (lf 117110136316053)) (lf 11745452199) (lf 1941709) (lf 7986667575)) (node (node (lf 10805813403) (lf 125356405981236) (lf 10805813403) (lf 10805813403)) (lf 1499191) (lf 14564384981) (lf 3211535))) (node (node (node (lf 78582687194285503361908741) (lf 3211591) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 95119098552483) (lf 69823350956063) (lf 57731273252903)) (node (node (lf 1140957193) (lf 3416479) (lf 1140957193) (lf 1140957193)) (lf 10994736881380318601250) (lf 13758931077) (lf 13503584176538449985582)) (node (node (lf 47832447049751) (lf 13087506460) (lf 47832447049751) (lf 47832447049751)) (lf 97318524526761) (lf 1712273) (lf 8255266875)) (node (node (lf 10805829783) (lf 12482797626) (lf 10805829783) (lf 10805829783)) (lf 12953510057) (lf 14967070931) (lf 3244315))) (node (node (node (lf 1122439) (lf 3473751) (lf 1122439) (lf 1122439)) (lf 8412526040113757855906) (lf 140200686117047) (lf 7047274597)) (node (node (lf 82814444134824463330082835) (lf 12080701492) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 26941055082509) (lf 14564253833) (lf 1071986469257216176)) (node (node (lf 13745439023113) (lf 11274936360) (lf 13745439023113) (lf 13745439023113)) (lf 3959857203) (lf 1531272257522516036) (lf 115457101795695841518534718)) (node (node (lf 35736342732817) (lf 15033958464) (lf 35736342732817) (lf 35736342732817)) (lf 94902964506261946789871642) (lf 1008926177527169180) (lf 3260711))) (node (node (node (lf 11342651529) (lf 3539301) (lf 11342651529) (lf 11342651529)) (lf 100616656707747) (lf 35738356260897) (lf 7315742763)) (node (node (lf 46730922074117) (lf 14362402902) (lf 46730922074117) (lf 46730922074117)) (lf 8707709974640019669132) (lf 1794255) (lf 2023635)) (node (node (lf 50031738724379) (lf 116559775957036) (lf 50031738724379) (lf 50031738724379)) (lf 12550824083) (lf 122609976631495) (lf 3260675)) (node (node (lf 8265006124671624773776) (lf 17047249022) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064504365) (lf 15101321433) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3195197) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 139652339056726) (lf 55528894275619) (lf 55528894275619)) (lf 12685058205) (lf 13134568226422340206660)) (node (node (lf 647215) (lf 3473779) (lf 647215) (lf 647215)) (lf 11879653543) (lf 1614019) (lf 1941733)) (node (node (lf 6641530511650192507012) (lf 117657945423896) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452263) (lf 647239) (lf 16577781975)) (node (node (lf 6936696433977169445004) (lf 105565330604086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11437512784544503578662) (lf 15101272277) (lf 3326223))) (node (node (node (lf 13221568645) (lf 3195211) (lf 13221568645) (lf 13221568645)) (lf 125906229436579) (lf 69823216705583) (lf 108203214755541699262988326)) (node (node (lf 3288604689) (lf 3441023) (lf 3288604689) (lf 3288604689)) (lf 129204227498147) (lf 125908377182341) (lf 17114718439)) (node (node (lf 87421443301523) (lf 117658213859356) (lf 87421443301523) (lf 87421443301523)) (lf 12953460911) (lf 6107603027) (lf 2089087)) (node (node (lf 12819095707) (lf 116560715481146) (lf 12819095707) (lf 12819095707)) (lf 12953493657) (lf 1843419) (lf 3440925))) (node (node (node (lf 1122313) (lf 3162463) (lf 1122313) (lf 1122313)) (lf 8412526040113757855876) (lf 105015911309471) (lf 15638257893)) (node (node (lf 14161207443) (lf 12483354682) (lf 14161207443) (lf 14161207443)) (lf 90673421184014633310388236) (lf 1044949476048404616) (lf 1007735)) (node (node (lf 10330320810210796666888) (lf 15033761832) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3691405347) (lf 1531272257522401300) (lf 140204243271870)) (node (node (lf 123705863954589) (lf 1695811) (lf 123705863954589) (lf 123705863954589)) (lf 94905178115550791936065562) (lf 12913148743045081579550) (lf 3408169))) (node (node (node (lf 42334217805837) (lf 3457383) (lf 42334217805837) (lf 42334217805837)) (lf 127005875314855) (lf 11806208975238779502624) (lf 16040960235)) (node (node (lf 46732801187861) (lf 15301927012) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 1925339) (lf 1728691)) (node (node (lf 102814874558611) (lf 126455380754476) (lf 102814874558611) (lf 102814874558611)) (lf 11363464594523139899412) (lf 9076798002144061571270) (lf 3416479)) (node (node (lf 2885984291) (lf 14362992726) (lf 2885984291) (lf 2885984291)) (lf 35738221977629) (lf 1859683) (lf 3391797)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 29139809902597) (lf 126459138850916) (lf 29139809902597) (lf 29139809902597)) (lf 35738356244535) (lf 13134568226422339960868)) (node (node (lf 1433745) (lf 3408249) (lf 1433745) (lf 1433745)) (lf 11879653513) (lf 1613893) (lf 1941677)) (node (node (lf 17044108140563) (lf 139648178307096) (lf 17044108140563) (lf 17044108140563)) (lf 26941189365801) (lf 1695943) (lf 8657903705)) (node (node (lf 4228128799) (lf 13893025846) (lf 4228128799) (lf 4228128799)) (lf 12819292311) (lf 1008925627905638552) (lf 3277079))) (node (node (node (lf 13221666949) (lf 3195219) (lf 13221666949) (lf 13221666949)) (lf 99517145063557) (lf 96114251527134608856825886) (lf 127008828350631)) (node (node (lf 11879587985) (lf 10201653272) (lf 11879587985) (lf 11879587985)) (lf 837765199746654370) (lf 12027736546106338197510) (lf 140203773485231)) (node (node (lf 118209782161559) (lf 139648446742556) (lf 118209782161559) (lf 118209782161559)) (lf 11879686289) (lf 14295916691) (lf 70927023595583)) (node (node (lf 14966841503) (lf 126456320278586) (lf 14966841503) (lf 14966841503)) (lf 100067639099544) (lf 15101239501) (lf 3490079))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (lf 30239724216359) (lf 140200551833775) (lf 15638257833)) (node (node (lf 29138736029715) (lf 1105987) (lf 29138736029715) (lf 29138736029715)) (lf 103915460059301) (lf 647245) (lf 1007715)) (node (node (lf 10330573015638421438472) (lf 98967589650476) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12282405043) (lf 1761367) (lf 8658083905)) (node (node (lf 88521223381137) (lf 14362001475) (lf 88521223381137) (lf 88521223381137)) (lf 855787295844221082) (lf 140202833862871) (lf 3195179))) (node (node (node (lf 112710479126669) (lf 3244397) (lf 112710479126669) (lf 112710479126669)) (lf 8486285992611741450374) (lf 11806492703664705503264) (lf 15772442795)) (node (node (lf 117108257235091) (lf 85772107743256) (lf 117108257235091) (lf 117108257235091)) (lf 4228243499) (lf 5167947789) (lf 974951)) (node (node (lf 981871590655615122) (lf 105565196386356) (lf 981871590655615122) (lf 981871590655615122)) (lf 11363464594523139899412) (lf 9076798002144061472918) (lf 3514795)) (node (node (lf 11208532131) (lf 15302516836) (lf 11208532131) (lf 11208532131)) (lf 11658617006051033448476) (lf 7181492323) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p1859764 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b6634d833d15b92afe5608aa912852aee155808d011e016402d826907220e4c12c80b501660094011802100ae2b6455f8ad115da2aec4814aed8046009405980b5011a023c02c805b04d20e4c1c88ad115d719a41dc895f06762ba44c64add8a561b5256ac7130af52afe02b8021004e008c012805900b602cc05a8259011a023c134839307220aac56c8abf15ba240c485833915aa246c1be87fb0efa21ac571891915d314ac573c69f0da92b8e32686610c3617e448e4add80ae00840138023004a016402d80b3023a059c12c808d011e09a400f80b507260e441558ad9157e2b741be87f90ff61de43be87b710d60eec571864d0cc2186c2fc89d295c70eec4b288db138a2b8c4e58adf003a08bc572c7df05412b7e29f80ff01b60dbc56f89ac95c7151c4e787df0b3a2b864e286110a56137425c850b0da92b7e1f8818c95bb0084011802500b2016c0598259011a023c13480b507260e441558ad915912b6e3cd88ad0f592b665608abf15a70fe423b82d310462b0e45787e695830fec1bb82d3078f0f1c3fc4abf95562a9254fc10315690f1e45187e885570234047805900b609a41c8839302ce02d40598025004600841518a9f15820aac1e38ad1157d187626d84d90a4a12e21e3c05b00b224040478ad3011a09a41c880250046009c0028001155218744a142ab811e016c54f8ac1011a016413483910726096405a80b3004a008c02b82ab12060f1c4858ad11577241411c866915850f1e02c808f00b62b4c0128023004e001400083b50c3a2412155c08f00b62a7c560808d00b209a41c8839304b2059c08e80b501660094011802100ae007c1558ad915a20ee44c188cf12be2624334833b054208bc00e853f01fe036c1b7897d078e2aea56cc08f00b62b4c0128023004e00140008aab0c3b0df43fd877d10d618723efc33b06862592155c08f00b62a7c5608ad3011a01641348391004a008c013800500022b6c1be8aab0556187630d861d0cde0ab43ef87690f96193c13542ab953e0234047805900b609a41c980b50166008c013800500060004433886b0eee1df4411884708ee0fb456c82aa95b7023c02d8ad3011a01640128023004e001400180010ff61ff43be877f10d6212430e866f055a2b663ef87690f362ac40994ad3800a00042fc85fb04d60ab456587ca95832a7c046808f00b2016c134839101660094011802115822b4c4a0895906fa1fe43bc87b7031a0f9c56bc6a50e692b4e0118025016602d4046808f00b2016c134839307222b045688a9f04b2015c56989031236242c19c8ad5847a199c1504ad38046009405980b5011a023c02c805b04d20e4c1c88ac115a22a7c12c8ac980ae2b22568c3f715a20ddc567ca2910452b265678ac90cce0a841dd833b12c92b461fb8476959f2b2411e8acd87762592565c8ad0fbd2b261dd89d095830a8c046808f00b2016c134839302ce02d4059802300422b04480894315522afe55d83e707da2afa560ca9f00b2096402b8ac11206246c333823d15852b1e2a98ac5947a227a560cac10772263c4af866715870cec1504a5f94be1ed2560c3b9131e08f44af4aab87722af254fc2a300b2016c0b38a9f07ce0fec1fc83f3157e2aac552caa512152aae02d8aaa957f250c4a3836107c52af61dd897e953f0234047805900b609a41c980b50166008c0108a9f157711dc559c8230eee2aca4eec9dd00392a9e29584da953f0234047805900b609a41c880b3004a008c0108a9f154d2ae647589f301552ade07f801c956b14fc06d4aa780b6016455348698fd2228c43449b19362235c00e47e3855e1ec444487e295671ed40c64ab18a6a1552557c5c112312a9e5538aab95522aaa556c94903d2255a555c97f0776250a554c3b707722522553c90b12022a961da89049547177c389875495430d0c3694a9f87f60ddc3e7c7f90ef21edc0c64269800a000c000813104d21e7c44487ce953b107c52b4a9b8d2e1cd254cca530fa92a5e30786f8952b06e40bf4a93886a1d22548c159151f200445987a2951b0264273878f115a20da545c53d0af921d6451887490171e0440548b1916622c2450c8a311412a2652c889c950f0d941b1801c950b22dc402c8a310092a0e131863495031e043ff4a7f8a7a15da53ec7f714f722bc3d24a7994c61ff2448c1e701551b1e44886ea8d8b0c7436386c5051a082c31140638132018c3c688ab0f09044e089838c94ef1c3431a86e707351e5e419877581321dd43cb4a7584320de2539c07d018529c6113837894df05ec00e4a6d8ffe1c943c088a894d71a6c123862294d30c7436a4a678d36188a532c22106f1298e3bf8848858b0bc41768201058929862da85bf09f1297e457882294bb294c44e4a5b8e1a17e410e82630c3218d44328a59916621c252bc70d064a098c23b839714ab2084529c8b3100129461a486d4949f003400b8250949b11ec525c8a111462092524c00901321d9c456878e948f00243b5c76d0ed529163fd8a43911e21aa520c34d06f5209e3c08826947f113c22c841a947b22bc4214a3b8b6e171427c4a39813a027c2314a3781ba0e3251ac4a114670024273876b113620e2518c40d0e6928be3bc87f8945b22bc44f4a2b913e28a645787f68fdf0264196878d11561fba27ac4f50039289e2de85cd09f128962b486e90731) (q (ReplayFast.packedGroup 6 0x1e6c3b487ad02e616942aa408f816a02cc047808d004a008400280031272249c334852b15ce248c1fa847705a60b6420f866f0fc605c2554c3f507d2258a229c45108a602aa438ca790aa521160e08059011a0094011800300020e041be83e9069a2b6c0b84783856a0ba2134c36f06da00720e0c05b00b207044808aad15522114326805b00b207044808269023a009401386630cba25644ad86ff0bf22c34432886710d61e0c3bb877d10e2227c423863709762bcc2cd87210e4a1d7c2b1895d12aa14f4389857c95e712ec02d805912022534011802700ae007c4ab8b130a562bcc26a4af58bbe15fa556c84500b601640e08901004a008c0138943155a2524331865d12b2256c586886b0efa1fec58783b1128929463818a50957f28ac3904aad908a016c0e080250046009c1fb83810ff61df4331865d10d62564586895a908b016c02c81c112022114554805b038221144a48943155a250455ac69f1567103c39a4aa58c0a1882528c72114562c3a422c05b00b207044808167023a02b402b801f108a2a944ab859d0a5613742e0850908d6231c4a68b1b09721a5c55f8a50954b2114559805b0382253400f88c7023a059c54380591202043c55a801d016a02cc0118021163a25041fc8aa49567007c02b805b023a059c0e0805912022114463894d1566255c4a0859d0a562afc57a48458382016c02b8023004a02cc05a8059120211ac4638951129a250c1de83f7155a0e0442289410fee1d7c3bb895712ba208c34f859d0a561c5423b86cb09b6107435b87590bbe130a58ec415046a0e3255fcabf14d52c6e4a6875f12ba1aec28486cb0d2e12e2557c8af0f6921161fb87e789021f3e5678380838319a402c87cf155e01643e781c10166008c0138021122a24643f385830b22245c29a8553108a1de43db852b15ce240c1fc818c95cf0cec57347e78f9e016448c801f121e1f9c482891300ae14ac26e85090972090434b86231633181c51d47e780b21f3c556890315d224623e7c1c10fce0fdc0598023004200943e74ae986762ba258bc711162b1adc3ab4b138b0616742ca8a0915da284256dcadb0261297e52f84808fcf19a43f34b0590d61c8457bc77d11491f9e3f383b9119d2bae20f84768fcf1f9c572c2c715d52b8626087170af92b7e52584808fcf070408e80b5016602b401280270042015c1dc895f130e0fe456f898f131a14ac3f3859d09ba02ac5728ae08fcf0cd43f38777104612043af86d30d76264a3f3c7e710ce0b64586868313221ae43674ae583b6156c0b24ae195be0ee44c18057003e2bdc4c64adf8772257c0e08987130626342958ab30ebe264c34b8acd8d962b263598a3a95670fe405a80b300460084552cab309010ce63af85f50bc6264a18dc59d13190b8620f89ba84eb1bb431141c18cd201640e0890b15920ce40138023004a02b41348aa5122622fc1d789070e060d3458787f50ff61e0c3be880110d60e5c20e8275047a0a5448d8b0d123a2b7c35c86cd05c20c6a13ac0590382242c1d789070e0609a402b8027004600940568aa5069a2c3c3fa878310020e5c20e87fb0efa21ac5648339122622fc1508acd12362c3448e827515bf02ac207848b03ba2462566c0590382242c5648ad912312b2602c81c1154a2ab448141c1804a008c01383bb07662aac4cb8b0f0ff61df443581c10cc2199c4e982eb961a27420e0c01f00ae00840138023004a02cc08e8167159a0eec1d9899715562c3c3fd877d10d61fe43bc87b711b6271416381c113962b7c00e822f15ca081413889d3161a2744139c4b10c4907060138023004a02b408e8167077609a41d989970e062aac1a68b0f0fea1e0c4008397083a1ff43bf884911b627244e782730156076c0e085e115622732139c01f004e008c01280ad159a0eec5558181065e2b2414a8273061e274435282eb0c5214340424ac9959a0cbc1dd801f00ae273c2ce8547058e2b84564427384ea09cc4e98b05132d2c46540837c961f0d341be4b0d8bf2193c30d4b0b889e1c543ab4b09803a2c1e24b849909b12c161a685f90c9e0df4581ca450c35144e17382e90a260212223c44701552c06435888f108d2bfe18581b101552be619a80aa95df1df43fd4ad38a3a147c26d47bd8f021ef2568c88f0fd52b365688acc945b28b44334333866602aa568c3b9155a2af255dc8af10cd2ab60598025004600841fd87cf8f9e0e02155c6970c4509a60b3811d016a02cc02d8059011e02340128023004e008400f826907260e441558abb12022ab4568894315a62504577895915f2193432e895b0bf2186c4338777104611dc57ec3e715f71a7c39a4af980b6008c01280b3016a0234047805904d20e4c1c88ad1128624044638951129a04740568057003e2be42cd810f02ca255c29581db01560cc436a869114c12be64a689570b3a2bde2958af589ba2bce28484b895df231c4a68247157e198c5334abf8de61bd4304801d01fa036a556c05b00b22404046808f04d20e4408e80b5004a008c013802100ae007c55f89411552250c577895906fa1fec3be886b155a193430d85f90cba256a556c94912ae2ab42ce816515e6254c295855b09b92bce4a68547067a14ac26e86d50d4212e2577c66315dd2bc60f48164956f1bcc3048ab70ab92bbe02d894915b2255a576c5350aa5) (ReplayFast.packedGroup 6 0x28ec2e289350d1e161449b85e10ff21b4435a80ab00da030c01c8ab3011500e601c803b02ca15d426a486b906a160c2c5884511fd212641a8938908b14ac0f485f48fd31c943f489371272161441ac5c112691fe61a3833701551fa63dd89388fc714bc05547bb8e261ed62ef8933125e2b243aa47ad8a6217d23b2c765106a139a3bfc13f098215f23bcc34f07d20de23a6c5f90c3107c62608ae10de6191a0f6c1ed013a07c23a5c0b5016611fa36bc1b90b6217aa289c5350ad10dde3a686d70e950c6e39683d085771b743718748832729141bc408f8d760cd4369405b8e1210d41cc40598b3a2bca000c05b011e1eb40c9805b00b2023c48083b70042008c02d80b30002023c02c8901032602d44a48921075a251415d83f915fa250215dc951129a06143da877712ae208c5758947080a1cd43478a3a8327023c02d894300b2240400080b5016602b401280230042007c0c987e284d307043db80aa8327231c4a8894d157a0ddc4a48947076209a42228401128a0f741ef834d05462b040c9894083830ac43dd418789621882047c059030e070448583b500b2061c0108023004a02cc0e0890b000224140478401082224241bb88fe811f01640c3801f015a0704482890b011e243c45f8913063623fc15d890907de2ad448142bb84d20aea18dc913117e243c1f883fb1212240c134844507ba0f7c0c9c2b1056a0c6a047c059030e007c01080270046009405680b3038224144858913117e243c000884511fe023c333891b15c621ac3be87fb06fe0d2c1a782bb1211023e0c380590042008c01280b30002241442288ff03260d2c0474193830e016400f80210046009405680b3000207044858905108a23fc48988bf121e0aec484834f011f0dfc3fc87fb0ffa1de43be877f0fd221ac424808f00b2061c0108025016a244c4878513032629bc4814193847a064a289c059004e008c55889170a8e009402b801f0a26164448c42bb888a0f741ef817702ea007415d80aa94df0b643f5c6830e6916962608580863729bc05541c180b2061c00f80210046009405680b300022b34482831b0b4a07023dcc6090c4507061f388bf121e2a1c48988ff07f20fb44818909123208e41c681c107c60ae451d476d906e139a289c90f1236187458684c112390c6e0598059030e00840118001063606143b6431b80b2061c0108025016a244c48787b90efa1fac56f875f1232247c28986690a560c6c4814adf8f6a1ddc41180b3016a120256dc40307bd2b3655e876c8f7711541ee4513955a24620f0c77f0f75061e1dc818680070784001419195be1c8a0c3c1870322144a513c45b08ba02aa289c3bb0b8e273a223c5df0e261d620d6c43513a9064e35286230c0e289a0c8c187003e015c0138023004a02b405980b5023a1da41d98193035a0ce40c841ad835a0ce62e388f283271674223419187ea0f9c1d98acd067206440ba81d502ca03ec56d81930ebe144c134801d07c60f7c15a845d12f12b6e4cd896104d2007452fc2b507c5064e5878a510fee19343bb8b07104609a423f841d07bd0646055819115b61d7c0c9845b065f25e45568a1c8323266c4d2896104d2078c19782b107c605940bb819114be007256dcb0f14a21fdc3268777160e208c134847f083a0f741ef82bb02ee0072566c3e915b506b61d987e707021d7c3fb87fd0eee1dfc411884908ee06b420e8acd083e2b6c289826915ca05d40c985210a462c4e3ad8a048327064c0554ae588160f7a0c9c51315ca064c579c1e302c92b963af89e5143a19a419a826908161aec36986cd07be0f74292867902f213e256dc5c713752b362e389a495570d9c3dbc17508ae0f7a223c1ad10921dfc3fe8b0f134906b62cd8b12830f000405a80b3015a00940118021003e06b40c383bb1255061e00f80210046009405680b3016a00040d683b307762aac4cb8b0f0ff21de43db818686ef0d3c1f88376888b111422345138cd22c1a19cc66915a506b61d981ad125e230c4998925124e2c3c3fb877710460ce41f383e907ea24a44918269159a02ac28983dd07be0ad45374513883a11742894acd85620f7420e845b0a2711fc3af893e86732c3c3fc87790fd224cc49787e70ebe24e449f86690a562b9c491831b85b21a0c56641ad87662af418d897b035a0fe4572895e838309a4068801d045e0ad41ee8513036e2b6a0d6cabd119e261c4c1818503821ed43dc87770efa263441187eb0cd214ac23b8ae7083a107c4af897d05a60b6413482a30d060f9436a8335015606b419c4adb865e02aa55ec3f710892ab63348ae8832703ec00e836d05760f740c983e494bf08bc1734845830a1edc3bc87f907010dde0c28377145e1eda0e0ca5f0309042608481648003016c00081c10fc724843d6c5c712ad00060e0805900021db647f85a58b8e2462046c701142100061dc808d00b224140e088ff00021ff43bf88490b4a023e2e58914811b023c55e81c1023a015c00087fd0efe21242d283bb1256272c2cd808c82e3166c504408d82120594001c1e3139d00060e08059011a0094011800300022c3c1be8131069e1e740b8876d0f5d023e1d9808f038224943b4c5c71319023e42287fd0efe21242d287f90ef21fa43fb877710460704047866f8b96171c50445a5838201640468023004e000c0008ab10266))) (q (q (ReplayFast.packedGroup 6 0x130a361c5230d8506561898ba081a3065406846d78a421b5a610c5f90c69307e38b84c10c81307629a81290ad12dfe2608b7e8f271e4c04c47a18f42207c446475d8e2a1d7260dc35306a2087c5234aff85460c6a3b3c7670011204e4148812901b22cc40640bf817e2bfa60cc6e70c31305e2ee87588d8f22cc3634c15867e0cc40554c13856a0f72539c06d14e5304624f854e8ed705cc004876b0f5d20de27386ad106e22b444247f3916222723e1c7f311121f0a607c5850b16245a606c7ff0e49210e2d487588fff22a444f8829115e1ffc4218c0b95de0dea604c50f0a220bb23fbc58b0fed301e028805311fa1c541d34c058d761b42601c13f0af12e8e4da8ba298031bcc3404bfd86ce101c5fe4bff86ce2ff615c83dc97f71acc3ab4b918a0a143c36847f781e21fdc457889f0e461b7436d8b9106f92fe633b86790eae1bc41ee4bf788921d6a5fac5d50ba62a325f9c6b70d991e363c680988f8303740b2478d8f1a22ac3e04bf18d521b325f7c6bd0ead2fb609e85e10af12ed6290851d0be915fe46b8bb5137115e62bc86ef0afd2fae38b84c10afd2fa602b81648f2722243c945658aca18da5aec6fd16b92f9e2c5891897cb082c1504be3844225d25f0c34d16612f7e2c28a1097bb16b41ef4bdb8e021c0c4d14a738a5e29ca5e6c07d032d2eee5dd8bcc8973125c25c405980a2013c4618059117d2f6632e8bd78d6e1b4a5dac59117692f561a687030caa08845b44ac58a6a1614562872297a70df43edc7db0519152e372854b0c352f4609d857a979f14d42a84bcd8da61b54287867709f12f2e01e811a979316ac2d48576969f1bf45a74bc78a1214142694bc5889a112c0554bb58e26177c2fa852d17692f0e2918521133e2544500875b083a2cc25e0c227043225625dfc34d14e92bd63898af4977b1c0c4d44bbb892e12642694bb98e26177c3ac85f50eaa0c64448433386820cca5dbc45f08c202aa5dac4530eb12ece426889c9763148c28e86d2975f1b6c2a84bad8a6a15aa5d5c5050da92ea636e86db17252e9e08e857a974b18145cb4ba391ae02aa5d0c67d05812e7e1218622973b08bc15a82e697371974321476391561d8c0044b9985ee0e5a3c4c89b0f112b16562854e972f1c4435b8640972b1c4430686f89643126c39a85ab16412e4e1bd8b9194f215425c7c723113e22bc42180f715de2cba41ec83d09cd055e1bd8a7d02ad295652a847a971b0d84201838c971717e43288b2916b21862400c8b310020e6a5c4c15f14fa0dea5c3c34f07d20dea5c2c34d07352e0e1f8837a949b29343914b8181e2057a5bfc06f09b12df62ff860114652dee20f835508ee29545b84b798dc215425bbc125024229225bac221161d1fde3fb884316e70df4577c6e90aa11f6e57787da96e304a4387839896df1aa436847a791461e9a3d5c8a902be1e063c087aa8f1f1e3c04c4b6d94fa057a5b5c5f90c652da6593872496cf22a44058b3095ef2bdc3ed477d8efa1f6a5b2ca5d0e492d8e38085350e4a2b142a84b618d4612b433186208fb3228c3ec4b5f848e0e32580c6570c45219e1aa841f04c62cc454c82908eef219c3bb889f0e4a1b6436d861b1602154a5adc3ed16b52d7638189aa907320e42734b5b839a11ea433c84310ce2d4a53dca7b10852d6655d87d696af04fc2be4b5580ae0a4a5a9c61b0dca154a5a8c49f0aad2d3e37f8a22969b196c3114b4b81e2154a5a4cb030ef12cbe5978722968f089c5104b458cd21b525a1c21b05252d061f58478967f020c1784b3d84be10c41cb4b3b82b2229c3d4c8630f512ce61f78b34966f102415c82ee966b0d3c53a489183b62242599c6050e2e130432c864696631c341318396965f28ac1bd4b2d8092012c1cd4b2b8e321c6c506858514292ca6328826305192c9e5158378964703c41c0484d9166213212bc36708860f7a127c24f001e095a590c50f0cf213e2068c0d1103b16b40bf4441813211043c98889103906ce0d980bf015529be30284b10cb21892530c243096e189251dc6fd0ebe1c8a3f4c7e914c224e43268933125e14ac537872316422c8c495875f127e28ec592c6b315bd2c8e3268933125e0d0c4908653127a2b8c51d4b218c9a1b4c36a867715912c7e34b893a96371a5c36a4ac9926624bc51d4a6192721934499892f0b062b24530893709821c5c29584d309b62bf458d84f90d62182c3204b1b895612b449a893b0b16195447f806f12412bf62ed85410aed2986564864d125e24cc2c28935127214ac5718a6095e71c4435b85dd0ea92b8e3588adf8d1e1b2a564c58312721934499892f118624f4327893b0a562b2449b84c30b0a134c2588934959324e4295864f1276194c49085830c9a24cc49788c3159224d42c588ff00de137425684b515be1bcc2a0854309f2007434682330c452b7e32689390a5601bc26e84b5095a24bc49988c315be1bb43048607003a13e409d85db0af52b7e32686970c4624e42958acd85361b52564c4b114c22b063468abd8c0e1882543c10d0ab929be32686fb0dfa1bfc3808703127e24f449b89270d6e130432086490c0a09dc49d865512411fa649c87e90e0224dc37f893d0dfa24fc37d886b8bbe20d635b87548fd31c8439287e9127e1d7c495893910d623fc2c5883490d714ac4358583126624bc46181e90b82) (ReplayFast.packedGroup 6 0x10cc1cc4cb78ba21d2244cc9f3113132d664c890298871a5c6214cb3864e0a4a658c69d187932be02f81cb02bd310e4ff869d003600446214cad8d2e263a655c7010a2532a634b8974994f0d3c61d4ca5887a10ec3c74ca384221862650c35106a6087c5238c62993f017c0e8815e993b0a340128290993725cc1238a18993310945a04c9785f61d1a64ac6010c6d0576024804702b9324e2068417125532461c6835f078122ce20a8417124520f624d849d0df112a641e87650ee620ac1ad88b309512f3e63f879310ba2f3c2eb4c8f8ece1f2a646cc7f0bad322e249848f0aa5322618e828c990f0724211847a990b0c8c210847899071d9c42c85d6990307240d3815898ff14dc2a84c7d81e22e1a63dc19f03421d2263cc51b0a321d1263bc35b042217f42a586c690a325444284c6987d231a2428c011003600644284c7585920c6a136c7cd04d931ce32686d498e304740ac4c6f895a19643104c6d8c320a342fb82590c852266008889890db10945ad411f8c3621bc4368a8114c60df43748b4a819f086459187fb15a21ff462382d905aa01dc03a80f1069e0a9c15282a9107220f452387750a7205ac08f80ce987b272461e4c69970e10946344c2b802230aa5f1c21917c531ae024804702b531a6567847a98a331442be4c679062239c25e837d0c6631963df87fa98c710b4217877098c317e43288618988b1a7c6224c5f8d3a1f9262ec68318b530fe4c38c3e98b7087430c4c59931a111c4c94c57839a24e262ac99f0036004400c888898a721343d14c51828617ac2bb4c4f942608744b84c4d8ee220c425f4c2d8e1a098c32885f90c6d1f960088c2c8f6302643c987e50f620ab40b983d883fb0a9c30081fc989701741474c498b0e2f3a623c32700e60b62622c96d0d3a30c60088c309887006442b4c418a72154261fc01b0032004443d4c3d803600640088882987703c41bd4c398132222c3564c378af215ec02a85410a86006c24d4c358ce630ce00487e5055930c600c801b107d30be379857696830c945a04c2d803600644d84c2b8036006442f489980362262612c25f184930a65b88895083a17443ac4c27854a2922612c25b0071308e3418618983b2eec49183eb12512eee1f683f912c52df610e8292953b1c241cb49ef8e221af432049eb943219544ab49e9929e252c52449e5836a03540a442e7880e01f417349e193c627e44788a4893bb14c436a48618eea21824ecc6bd0c161a023e0c11d0f81271619e848a9337223c2c48876930728442c4891892d30d34455837b129b28a4401492f8c0e1be21f2c36708b20f92487c36f06da13ca475c06d0a5e030a473c35106a6291a470c6fd169e09e442a489b91360f7a46ec36708b20f72461c6f107bd22ce2fe86c682f70dbc29f813702f6036a457c36d07c522b64908221127522ae1a6839891470d341cb46458c8a1bb4324489b82fa13ca44cc0191125094e17682e70d221a6c00d801104a515fe4da857e806316540184269880e09a244bc355153922563878c1c803b23cc00e488f917e223a444c8d31111220e46d888290f7233c43d489391d6277243bc8ef10ed218e47c886290bf230c42f485791ee215a42ac8fd10a921464638850907f232c41f44f991ce13e241dc8e51075207e022881e8933015424c448d91be1232261c51f098512fe28b84be897b145c25e44bf892212fa25ec491097913e647084f88037006c27c4011802213e200cc01909f100764f2801c911f243c00e488993360072441c9c5003921ee4c1801c90ef278400e486393d6007242fc92f0039215e4f4801c90ab27bc00e4851929a007241fc969003920ee4ec801c903f237400e44f389e6007224cc49900391236246801c8937126c00e4497892e007224ec49d00391dce40f87728fa7207c3e9478b903e1e2a273c85f09cd026642f80988013217c004476f91121dba3e6c89b0f991e7644d879c9063226c418453b915a14ea3b6c8ad0ed91d9e4568766902f22b440b48299156220a407c8ab10ad1f7641487dc8fdb20a43f6479591461e523c8c8af0f211f1e457880e8357218c0d540cf90c6033a3e2c86310a11dee447877a805f223c01747bf911e21da33ac8b30ce9169e45985a683fb22cc0fe46eb912e1baa3ccc8990dd51e5644a86ea8f23224c375467590f619d22d3c8550b4d14ee41f853a89cf20ec27341fd8f8a07f23bdc7c703f906ae3df81aa819f1e6406740998f2a02623b8c791013100be3bd802e80131dc4004476f8ede00223b9c77300112dde5d88bba807301245bb4031806200e2134c36704d120de28d883696c712545be4b078b0a2d8a55bc49d156d2a761f58a9c8c3b2c1c30e4a5b8ca2296a031c04700c530762c38c1c9703162c5c04b19893a2c620f8c71703e12cde34a8b368e9b193c3a641c186ce070258ec3631639016e1aa805a95b3198c56c426d809609b2098c049026109ae025826a8a77124c29d46af8a361aba254c48f09511ab628d86ac8baf14642eb45d98a321762253c48f094d01860238060897f013425f44bd809a12f209ac049026904ce02481328ebb11643ae41b38a4206ca038c04f00e1051e0288146829301440a4414580a2051213fc05304fd09f6029827c97432f7c50445eb8a4217aa2a2c49b0a8917b629085ec8bd314842f444c38932)) (q (ReplayFast.packedGroup 6 0x3dc58348d59aaa0e6a415c5530dca185a2bfc6dd0dce15fc392446993762bd44d6846910560eec484482b95ea26b457b882b11aa2c5439246c18e221b0246acaf5135a11a44da864d0686347c56e482b91aa242458a882a91ab2bd44d683bb08d120ae57a89ad113e28f4074882b044e085c1158963081e34744db89b511aa26bc4d985c50b6e15442ab87e50a7214dc2508d4088d32bd44d689470caa0884234890901d226ec57b8bb90e4a20ae454889f150228f41c0837d10561ba42a889b6977311a448489bb162b162c6934af78e021c0c37e89b9132a33144e04ae3851a28b657b872488d3251c23489ba938b1acc58548d79aca1c4458a87f908a21f8a415c3e707f634744b144a78ec620ac253457f945a1862234caf5135a195446b83e707f6258c68e89b701ee34744db859d03d226d42e285b7160e1f942bf86950a56271419e85f5037e1b441d886b508d1235e4da88d7137e19742958ae28d831b04228875691af349c2fc86ff15ea26b4110865501ee0e043fa87fb14522964521889f0c321c94341858513721bfc2ce81e9136a235c29585f50bc21fe436883b10d5233a257ac9b511ae0fdc6c589b701ee2bd44df864f1376317c3af89c10a5631c44a38221070228a444f8d750b0616142c589b917722422638c52b0c9e19a45738963044e0e043fd8a291486227c5868d75093e160c2c58d0d00de242262fcd8b136e2bd44df86ff0c9e03dc1fb872111522a041c0837b04420d344a38995171e162c1d9890895eb362c4db80f707ee31c44a3865504420e04514889f1aea160c2c2858b137626e448484c118be294439089950dfa04fc57a89c098bf197462f4c719b1626dc07b83f70cc2361448481cd0b1636444dd8c5f165e363c391834b069a11ec4548995083a1e0413b871918e20e9a6c8c6610df61c0438186fd137226544e084c104ee26ec32385910bbe30ba6c2c6611b0a1bec380870313722654260859504ee34f43234d8580de19846c589b701ee0fdc4dd859d18be36146c84c5f8ebe14ac62f4d91965e16144dc84c1154d363e4118825145222841bd86dd0e45363605a84409b1717044dd4d898c36186427e84a69b0f0bec17b86349b0b0d341d989949b071b64373865504422c9c3904ae38b6e171457187e498bf26d44e086b70e222c943aa86cb0bba317a6c0c2170456239c3b38d7f81c60dea6bec3790dce186a6bac7250dfe1c044df8d75137135ee10b8a469af3195c5524d778442187a67ac65719e935d638b8a3b138221ac4dd4d738d62182c60f4d718d62182c3214d67936a16f46b34d6f87ce1cd26b6c3e7153535ae29586d28fc72f646b287e29ad31a3c39a4bf18cd22fc26b3c5cd0fc92e9632b8ba49acb1adc3888755037e1d5a6b1c6ff0ca61c826b0cb3104c61b9c31a4d5f8e9a357651687249ab703ac5834d59869a0de26abc25f04b629226aac28502b5354e35b8b15172e1924306831504f93546374856a9a9f127c6804d3b869634ea6a6c15b1a97038407787669a93340c1cd4d4799da1aba6a2c0e9039a2db65b683809a871e3c3b8876711ce037c1bd4c1998320de26a0c66b146534fe06381309a7b1bcc3768b569a77082c1c64a91952222aa69cc509097134d63948d349a6f14d42b34d358e562a32688c61b00ae3442699c11d0af134c630586f89a5f12cc5434d2d8daa1b2c18686c298c308846304d2b8dd21b6c6124a65869a2992694c0f112d1347e2e285b71a3d349e2e089b6823f03c408f4a7b81d607342a88a7b02b1349653c8b229a3b1cd434a8d1c8ad315a462981589a3b26d42dd8d1c9a4709041554d218a1218a268fc68f0fc934762e487e4855719941554d1787360e5c3b781a50f3e04ca687c30f1a2d03b60768d0f02be1e945148a3d06fa00b45a54d1b84560df2687c025004e343a609c36d182534661b7817707bd33f65b88cfd1129345638480f71a29345e10182c095f30d1457c4d1587ee10ac4b44d13869a10ac1cc4d11893e135208fc221023e1b9c3728d0f90e20df208fc221023d1e5e31a863304c21e5c25e4d0d8a561372685cabf06f534261318b310c721efc4034b8381d22e0a683c6e30e8d33ce3428cf29a0b0da41b584968247049c0918a489a070d5c1ac87668c4b12c4680862497f7116438a8bfa9a031bcc2ae46bf8d7e1d5a67fc31704f933f63e2880895db05042a18ae08827161c5764101882604041c64cfb898a1b2a66ac9f919a933e62608a1099ef284450d84c1174933d63028a6a99e717ec62d47f38fe61d220cdc423033611ea565cacb110a1ab2678c35b0bfa1e42677c35d0a721e42676c30505f60a320cdc19b07a52cf61aa8b3c88670d54092843299d71acc3aa4ce98c6a098c4ca4ce7864610b423c4ce595961e3a671c65d19c31c6430682790c85337e55d8a3d094a088c5a94cdd841e1d9a66dc3551661336621a874687b310d41ec4cd791f627b45464cd591e2278c5464cd3865607442404cd19272104c4b9411192720404088801c999f0d944444ccd8926123c2a74ccb965a2342651c5fd19452c063028b00999331ac6458a8c998f27f44f388f51519331622784469987292c23c4cc18a821be265fc7150eb1169638b85a496772cec3914cbd9976291c5a1c05d168532ee106825b051930961cb8c25073132e604080428867) (ReplayFast.packedGroup 6 0x95c14c829717610a761a6842b1539095e4b68e071402095c34184ef09e2310c14e829f05861d744cf42c3936a0a7c4e48e0714021a0c1d582c3130d29163278e0490d31c5468f475d8c9e26d44e483eb0152029c2908523071e0d5420f84630eb62814396875f17062274454889f101a209c55d83d108f20b243a64563839a2dea161c5f9044e193c5228618853f14742918562853b1a0c161829f130e0ed414e429f8a3a148c14f89c90ac719a4550429f8bf2089c327861910de2a041fa8d59053e267a161c68307ce100420289c9130e089c14f899f1ab20b066f687fa853f1484291875d140a1c14327874d0ebe2c1214ec9c90bf21bfc327829f130e0d841f182c105360a745d842c1814e03441c6429f844e0fd430c886f15762a0444f8d590e42267c3af88dd1409095e34184ef015213c428e84e90a460a8c34f8c4518860b0c1608d0f002e081c100829f04ae25447038a010cd22a844e485630c9e1d7c50289fb154627dc2e085c713e624cc58380dd01ee0e344c345638a42148c1ed875b0ebe281212bc257140219746ab4257843a21a412b89c9064a1484291875f140a2e2c3ae899e84af19442fc821d0a3e13bc05385210a462fdc50287050e9a21944fd8a5314b2171c0bf83df04ae10744cf82631ba20e5431b8583023a158c2bc89f6853f1a0c14f8951043a382c6ab8e091401028605480a10a3a148c1a486d29c17254410e86830cba382c500486987ce100420289c9130e318443482d49c172544704c74d1576227c6b1429f853e2804703c65f1aad0a7e334829e9c0b2c143a6429f8a3a17e4341851f0dfe193c390889f1576185c24f8bb1053e135a701c9f30b16244a16ac32504320b52700c5210a462fda6ffc35902420e6a0dac5830369291652287789bfb1f1c40141938442064c6304dfb8b9a16f400d4cc58a4614843aa8a04973b263c32a8942964f06940ac42ed982a1a841764a99959e2902487ca9916510e7650f822113210e561ce86dd072922be33b86f90c9613042a242ef92a6195450542e594fa056215ac6e70db20e5a117c407056a0b9434f822f046a0bba136c26d18c50b9e55d8b0c85cb101c1728c1284a72e0c1a68b26845f0db415a840707ba0f8c0db82e5002a003c4878c15045e094a172c2b5002a003c487840706da020c03e801b088a289c30788af036e09a42338cc506320b94340422f856a0054007890f080e0db41178b9d05ce020c00d860f115e33140db80aa84a70bb435082529bf303a40e687e69bef143c39a4df5886a2a7252fc0f311cd243e2038179121e297a6f9c57f06f937c6078855099bf03bc66f4def81c23102283c6d30a0e1b326f6ca430e9937ae11288e69bd31a3435986d097af195c5eb4b11962222a26f3c6b30eb5379604082f0999f0d8c6674de3947a2dca6f0c6630c45377e34686229bbb05e41ef4ddb8cf20f725e8c68f18a9184e2a18bd0829f14d462485130a9e053c30a8613052537663c9879f0269375e510842b134d375610f820f148d374e38886450c82183458586c104f937462fc8d5d18b51e363c681d2951f2a3c1cc4dcf883a1d626e6c2bb16612d5632885f904421df45218c610c361a0c24f86d509ba0c745aa4dc78ca2371a6e5c80b10dd344e3848d129b931aec3664dc78bf21c341318b7518ca18da6e2c2b90d22370e35886809b831bcc3104dbf9a021882562c70115891dfe38d877e82fb004c0be4dbd80a601543224d578a3e148c32244a9891e12a2067c3fb019d2f3e28c8bce944b1c3c5124d2b8096355a249c4931a5535863868d60824701240914d098e1a34225fac51917e9129e24784a69aa71c446a94d4587ee351266bca0319ad314638d8c5093d323144f4477f8b2a1dfa5c1c7030e412b4e1a78b8283fb0d6c0fe41b5836a2b4a5abc71b16ad04061b2810098df18146374cab8b0a32aa470c8e116b9368638d8da09ae719746b94d798d2e35e2654c69f195127be30589ee986325b461847e5936a1f920bdc0ff02f5130e02a84c29b771bb418883190d01063e5028011031d36e62ce8d0c9b6f1bb434b8db596a218826d9c40d153536c620a8afa963714ac58d4daf87ce0fd457d89789b5b0ae41f14dab8d2a1cd26bac41f08f5337634b818694ab0dec1bc80f319b90b6e52a88a2831f281400d801910a901ee03d800d006a0b7c16d83df0186063c0bf489b837e16bc2f5417d82fa0dbc00b800d09ee226c6ba83e29b531604266857a957b12c43338abc9b4f1a4c39a4da58dee15da6d1c5f704b2191a6d0c54302821602361c6d50d861b4a6cfc4590ead36562768d949b3b151437c4d9b8eae1d540df85e89b3319ec37c41478426291a06ac0d5028d365e382842d0d561d1a6cac4f70b9d364e1b0840507bd364628584b89b1712940314d85898213626bac3110581355629786d49a83114435d87569a4f13fc5464d1f8a4614843aa46c38cee1b0a0dac4e90a3a147c68e84d2828f06d40a34d1d806e12e2615c0f701d2245256dc36115b524ce4998c2a99d31b843a247f38dfa28ec21587f28c931c5c33084c10c9133161888315041131c63898cc098bf0fcc1e94bb989f2006400d849b093221dc2ef87130b0215dc2c9814486e3006c1b84b158032004408b4af78432251257ac34d0e062da21b8c019002213e41b8883c935f)))) (q (q (q (ReplayFast.packedGroup 6 0x283c078858b0eee13042c8849f130d305660a8c2f8e061bfc37d85c5185e177c2238755089e26a435e8c378b6e3152617c7010dfe1bec5ed8a15089e2c2c60b86bd1837004400c801b10ed305637e85c1141e03c42c585c7127e2ea41f383fb15ae25e25e2c0190022006c00e496d8022093241ac0190036125a3c5cbf70e061bfc03c8a1b134a113c58b471d8032006c00888628db712c46bc411f8d6e2a8a03cc6db00f2047c2c5871c8db701e408f86db0e0227342ef86ff13a61bec41a46dd8a561b6236dc11f00f220b403c811f0bbe1e2c07886ff0db61b7437d87550d6e171c5c983f71279238e02b84d4905b1c0437f86fb17b6285432e86b70a56338456f87550db2177434e8019002221da3c5c079023e1c7637f86fb0e3a1c042e08a068e3b177c3aa85c10d6e283236cc6b70cba1b2a03cc11f00f2273c50480f10e06269437f8a1b12ae1c0436e86d9143227ac67c822106fa1fec35b865d162e1df46de864508be1f8c12c8c888db3162c38189a50dfe286c36d86dd0df625b41f383f707ea0fa449c8973137608bc1b384590b9a2ff44f945018cba2e5a1d2c64d172d0e8e1b386f882af1a3c658407992ae1bfc50d8703023e02342c7853d0a8e052c1b986d90dba1bec2608ae114fe04742f28bc5074a0e8c50c82210b96315c49c80e907ee0df40ab87fd0ff6017c02e87a903c2290c4718159031a1864416871d0a021e2c6fc832500f10e8e37d89970b9230f435e860b0c960e8c37c43a58c9a19544d38b170d6e0e943224bc58982163c29e84b10cb215742e485cb13de2c4a08fc6fd12ba2fdc37e85c1141e1bf42c58701142e16445a784c116ba1bec4c38bc5093e288432a811e97ef1bf450e4bc59ae623f46bc860516c212d40c78d0519812f0e02880550af92f0652287590eae179c5dcc6bb01552ede50485c712692ed650e85c7127d2ec649a896f08321cd46fb86950b7a22625bdca1b0e1a269213ec1ff04f92dce35b864296b326843868a0c968725bc49a8b2188322b5a58ccbc117c625022acc6f30ab2189a58ac23d0c0a299a050c0a11bf50bb605082ec86670284199422f814208ba589c0a116292be60508bb886e302841b847e381421f8a46bc0a111ad2a760508af88023028400840198142006252fc0a1186d006e050801a949302845e240bf814202fa522c0a1176d289e0508a2688a702842294a0581423052500c0a116411fe605087f893ff028458c489181422242134c0a104d11116050844481570284055406b80d612bc6c249fb9b5e27524fbc5c71439149e36b857a80cf019c257852709b927ce0508bdd0032004427c883c93af37dc39a85c70b6e24cc34a89229393182c6e2499f96b2186a4c3c65d0a56134a4b6cc3b0ffa298c5a58951893e35e2471c6d91b1121a621283e908f51f2620f84788ebb20c425e45238ee620ca290c1291a5108b600487c9045914760fa8a4889e3297c1c044ef96b20a3a274c78900c106d629f849a8153306c59140a784320e02050c0a70142147429186ca814f06d44fd851d0142148c368831d0eba193427784f109d2029c4348a050ebe1c84454882701521f942e089f30b8e24cc39a83e7080a12044c381c3171e160c5da40a989de13c4274842508f20fb42e38932814f147405085230da20c743ae846b09de13c4274899f11c6029c3af87211152209c23c83e70b8e24cc1fc8afb12d9029e05084ef0152029c278852109d2148c5028aa30eb617044fb846313e61cd4202840b130e26bc499491380c21e243b848e38a42148c589451f985e192a28ac263072906d6050851d0a4627240da895106861b42244c23b1bc906d64e4864d014213bc278851d09d2148c0da899f13f61b4418e833d12da171c4ff8933140a17044f98a010a3e2274454889f14a61e043ee8a3d09121454489859313ee2c1c07b8a31130d145665d89d711c614545a180eb1bde32bc2a884938ece329424944898a4214742fa84890e6928062c1858b176127fe28e80a10a461b44290875b090a1cd2161c3551be906d64e481b512260b0c4ff89fa8a3f1d7439242c38a3e14842c185890b160b0a4ffc51d0142148c368833d12da1d740da89130c9a13bc27884e90e4a22a444f8a81147a171c49985c113e603ac1d4898704322dca0dac64d13f62dec3ae85830e4a22a4540851d0142148c368833d12da13bc27884e9036a261c59c89b58fca095e2008734836b28c4050c6970142095c4ff81b513921a7c4b6821d13fe0c943ae86830cba28045c58a45133e1d7c54e475d8df61bf466241b593fe028432682570d0613bc2788c450eba06d432e8a00836b06d450286fd1ba2160c4fd8b7b0b82380a3aec9ff043a1934140899f0e061d7450289fb0cba2804131874d148a296c6e8886510de1cf42c18a530fba2dec1ca828f02a6244a3aecd1f0e2228043ae8dcb0e991d764cf8e0117860d544da41b58a42148c3ae40a184ae1a5c05089ff0caa1a0c28e85230da60c7419e896d043a2fdc50086ff0e9a2aec44f8725036a27ea5fbc9ff0caa0a0428f85231ba6355c50282590dfa27ec57181b58b8206d2050c2570d3e0a040504bb192262dee0f48bb4962710742158b12960b088414742578d3e095a550ca6d15a52a764348a048ebb113c3ad42c393ee27cc38d8a7e853f031c1cd425792a2) (ReplayFast.packedGroup 6 0x16cc2a24e37904e2a0469f4d7f91521c825e6ca81104e27c447489db1a7d226e09f83670efe2fac36b839f91360f7a0efc14b13f2278c4788957139e0e7c05889cf03be255c13c875f0ca623c44f189f90296358c454882715021f7469f89391c2a0414117897283bf255c47889e313f2052c0ef839f937609e43af8d63113a22a44068827150234fc64241df92ae077c13cc3ad1319077e3af865311e2278c4fc814b1ac622a44138a810fba34fc49c8e1512e608bc032c40706ce23cc13481c10f6e077c5e685bd0b9a00745e2806504f20e7c5fe4d3f87ee38d469f83531afd38d66738dbd08f637d42404e33864a258a718c4b10cc6134a717c4fd094d38b61fc8ce497d30a4c0e18be89c1b0d9c7064e2b93160fdc49b4e29846208fc00e40b1876602c2713c47b08f202dc190878c9b13172c49c4105820a03ec00e41d583aa362252fc36b14bd38966558bb397661c8a711c2cb0c3102c61d680b09c4317345e24e1f88122bea70ec40b1c371cd470ccdf70d1e385e2de8bc49bf72bec4b94c0b945228f46054a7388f211ec195878c85a734d436340b1939e02c42c1898d143a27e44f188f112ae1d7c51d88a9104e2a04539893907ee0b4c69f8ce71bf529ce2c18a1d131a28ec45487dd104e227440689571436194c3af88f311e227e40a58181190a26ec70a8a7312e538563af83f5064a381410c8ce519ce10bc1498e1381661e32642c72d069e0fa44348c8503361e3421280b708f13836706830e85ab0fd416a417988162b941ee8179057a173400d486b809e21aa5e6c01302ee2f340554e118d3a30fa707c6971bc138361d3820307b9382e3528a0505e138261fc89249c0f0fdc4914e0587ea380e1928478861f0e9c1ee830f04fd02c61d680b09c03091400e4ce5864a1202058c3b3016105c667282ac8163273c05881709bf736f40c8847b1beb0cac6314dbd838e073c3b84d3f9baa13c2169c35301c62cba066c0b70f1902c650e875f0b06263469f80b1171e24e2058c75f0b06263439188a9104e255c673889d109a23c44fc862b071e052c2ca8a110162064423d832b085e318c626879d019a2eb2058c1810ebe160c39188a9104e339c3f688f113c627e4315814b1b7a1e34056832b016211e420e842513760d9c479840b04d20f744b982a304320b4a6dec75f0e4622a44138ce715022274458842f034231ec1bb82bb0e522cbc1bc86ad01ce37544434d3f931a0fdc1f483f5127226ec4b9822f026229ce53982688263004c005801c819b34fc09880cd165d313628b8c4c9b4301240268bad11d913c627883789ad70c945714d1f89321602554caa912fa0fac4af44559a3e21ea13dc71904f611541d34bf794f20e025dec3f70701297e2a1814101b61b5c6d0452786d6150c0a0852701b502363068bbc80f31bec03c86ff0e06023432f8b4f123a26a450d88e18bbe04fc2c9857900aa1d5422383191ad520b60bb80da83cb07943ac40678b2a019a1a2c40f15ad047e008801b1b790236470808d023e02341a280790b2a2462046c3450e0201e448b859d01190d165fb834511c21c0c37d882d0bbe1d5435e8a5f027e16dc6f6c5c518a9297e2ef8ad50a8217140088a5e905b2fdc41688e09bcb1a9c60d4bf7811a0d1438189a511c21c0467c8d3d0a0109e60828bf680cf04fc260877f15da19645998beb13de1504029827b04f2179c24d80ab00ce00426e9c77f15da1964599805304f21a5c24d84b51b812fde0ef8164868b01e4380891711c2047c1a248e18dfa1c0450b8079123e23842c98a1c91c31bf45fb8079123e1c0450b8b5d027e1bf43808a1716ba19745768d7303e217142db801111c12a1e25b8a8697b314bc5ec41e58bce02aa0ecc1e503b202aa6e5c5e50ea9307e3028657183d32e60828cb894cf08f45334dbd8032223a6c4c1df0155215e00880190036215a6c2c4090e692be60088af89ad7291444887ac94e70cfc0ef8a7297871b2c060c0c10d9913165d286971af2131436c4bbd84f2191a5d4c9170e162472435c06d01550d1603c89188287070c43440798df60d140a186ff0e062ea403c865f1352177c4fd40798df601e41a28143175221ac1d78bda975301e40a183af16b927ee2278758828727ec5de86ff02862ea45064143977a1bfc38189a9068a2d3c32f85df00f21bec2c6853d178615ec0a186690a562a742da8b76998319a46b54bbd868a1bec5de886b198201e26abc6bd0c16192a5dec6fd13f62ef45078ba981e2162c5d44bbd8b820d124fdc9fb1aae1bfc5de4d5793f62d3c32f83450dfe274c1f489bf08b2111a60ac5c7124d27ee1a280790dfa052c37d89fb10d63052670cce107ee0fa44944d1f87d226c2670c9ad07e224aa60ac701182a2732662c6930c4d197e37f870114290d1637f8a1b0e06269403c8bf71982197c35b8dbd06e61bec13b8ce11ae2190c3028bc10eaa0d142f286d30d9a141c05e869f002209541504cc18cbe1adc6de8bdb162e359422f8a9d0fc5305638086ff0df62f6c50a8277182932c62e48bc4985f11641b383a6982b0fdc1f48937137211641b38ae501aa0e9a3c5c5c90b76063a03cc6fd00f230544ae87010e0625544a2844f088e1e2a589cb130ab930563c58079185e3052644c5910be9305603c878b182a1bf45a78a210e02088432a8a170b82)) (q (ReplayFast.packedGroup 6 0x10ac44d875f14ba077c50d40e587ea29d206bc14b13f2278c4788065134a255c4e78a090d56286c0b180d71c7a26347258a1913d60aec5088ba10202041c07289388203058c03289a512ae273c508857112e6105429a814b13f2278c47886ab1436190c12f825b0202039607285d51a7504064b98b1d139e1d7c4ab8065134a1c8445487dd104e22744068a53113e10ac47889f902c624e43a089bb0e5a0d5402d87f30f220474097812d0ba617ec3d8832b0e9611fc14981c304160594080806900391d0658e8b8d010638022b8c75f0e42227c55d88a90fba209c44e884d14a610ac47889e3064a08746798cd108fe368c56282931272070c12f80570e96041c0b28bf50e810aee4e7875f0e4222744588a53085631020b0c9cf0ebe254206bc14b13f2278c4788065134a255c4e78a090d56286c0b18e3d131a035c06e80fd020e0aec4f581610b56173c58385090a0a33e426a42bb8cb216ac2a240d79c7a263437786f70de6052c4fc89e311e201944d28957139e28243558a1b0ebe10ac0b18e4b143227ac390889d1152227c52988b1104e1f7455d82bb14222e8406b8973082a0e34321820b04b2096c72286a91735035e37b89a50856334464c8571127226ec06b814913ca06ec57242bb8dee10ac2a182bb0ae225cc20a8b1d1c020e322b8c325043a2fa423f42bb9162294c08e85710575392e50489cf0ebe19644a88a108d571d7c21586531ac6227445485650fba1aaa71ec06506e60ef252ecd6314ba2f820bfc3dd02fe0f8a620cae1098238f21c8c24509e90ac625a8628836f039c620417f836e05fa0cbc6e3166103ee34788988107102c07d836f02ee34641f182b905620e440cb80830b7a0062724c68f188936b61b781771b5a006229cc539172534ce13186530c7229dc25d8d329843098c6104a9984c60b0a3c1c2f705f6341c1cb4235846a1e0a233c3f701ee2a6423d408788ce0e4404e8087032d391e3788ba69c7f088c71f4ba786961bdc5d383989c7b047415d451f8ca22f842fc880314522aec5ba854d0c350aee38b83950732096437182bb0e8e1744354851e873f2fac57086d70dee0e7a124c0690491196626087170cb2181467f8e0e9b4b1bc46d2467181f619c20b1c59b02c532c62dd8cb095ff273c21586950c16371435889bb0d020d541f68afe949b0fdc5264163939e255c03289a50856058c49c8a0911e2278c4fc85830ebe1c8c44e88a9104e38dc4c68cd112e616545088565143634ec2ea8cf5143227ac072c9cf08561d7c39188a9104e33444b989f913c623c471b898d082a2c1c215875f0e4622a44138dcd01ba03d40728d2b0c85373619581cf08fd34ee3af8723113a10ac2b285351162213452982bb06ee159c1cb86a9097612fc12c825b0c8a20bc3268e3d01ea2c1a668c32507f211e2512c0f71481012e024804b072920b61f38e031165058e2cd81628ce30dbc3384741823a2892338c13b1059148e29184be872306c4233416380ca26944ab89cf08561d7c2c18a090e4622742ca8a110aca286c0b1895113d5058e0b1806514120e441de46438ebe1c8c44e8a5308560e5c69d8da2872301944d28595142237344ab89cf08561d7c2c18723113a159450d8535030222a44138cd1113e2aec458884d14a623c44f189f90c861bc41c6820b12a228646d1825904be096c72286a90c8a12ec2b38bad0ba61d041c887910ce220dc562c4a1158939161bb87470ba61b8c36f87290732186c09684a51469368e3af8723113a22c4529842b072e391415d4643934a255c4e7842b0ebe160c391889d0aca286c29a81811152209c66888b1109a294c44f89511432368c25d85671c8e26ec1aa872d05861d1c3c882590d5217dc3214e4788561d7c391889d0aca286c0c088a9104e334447889e306c20e342e6820b1c8a09646b88e169c8b1d7c391889f157622a43ee889d1162294c2158397056a0a34371857f0c360cac19187470cda12845fa4da3934a368c72289ba9b470d5439682c31b461e42722c361071a173467f860b1c2d33fe323864103fe33fa4a8c951158937364ab89cf08561d7c2c18723113a159432e8a1a8acb296452982630ca6373428a82b50ac933461f38e0319a138e61b086f88d572964529842b04c62cc46e685151ac20d5c1ac81a70d5604cc3cd879f1c721d9a721c6a51b0939061cb8399025a34aa71fc4a50c3538f644f8a3d199a227452987671a0614e41cc80c70aa1373652988b11b992d7e20a8b5e9c7710ac21289949c731e4c1958c9c9ad7098c6b5482d8a8620b2032c065143932e61138380849312d41248cb884130f6c10440658766019270ace3113a1374e03784b10cce136269fc77b0dd53376204895e990b14bc26d4065875a01925efc8251142077e3af8bde80cb26344e7875f03be286c032889b17bf1c8432689eb0c0a337244dc9cf0ebe255c47889e313f202c64548827150234fc6c44065939e1d7c0ef8a1b016228240328a3b0e422f7c6e989ea80cb26344e7875f12ae1c6447889e313f2052c44e88a9101a209c54087dd1a7e24e464289bb06ce226c70a8973045e04140324e159272102c4e7875f12ae23c44fc8e151c0a27ac20e86051a321be42de85449137273c3af89571152209c4c689e313f223c45408d3f1272052c44e880d190a26ec205889a8b67) (ReplayFast.packedGroup 6 0x27ac57182930a96017c4f08ca30bfa07ec34382d282ab010c5f38a3b113e28f445487dd104e2274458875f11e227e44ab832508fe07440e484cf051605545e78b790e8e365c3548527143619344f581610e32181467c86408517255c145829304b219344f586531436058438c860519f2191a267c74906ee1ca4267815516f1133e1458293060a194c61c42458c3a010c5f38a3b113e28f44548781104e22744588a530ebe23c43168973048a2694215839113761cb41aa843300b60b0c3a3874916e2047412c830514220f0411c84cd03a205345e744cd8ba22f9c478847f063a13341c680dd02be1d2c5e744cd8de21bdc5d38581099a133c150439186c20e42122c9730c5a0d7c1c889bb084a18b44b9835f072226ec39683ab12ae24e430e804317ce28ec44f8a3d11521f74413889d11621d7c47887470e92091423f81d1039216f42e68bc50a4e19344f5860714d5149e1498ced02aa2f3a122cbe714762274458875f0e5a1d1c35487490756255c44f8a3d11521e04478831d06560c8c12280dd19022f3a122c9730d3e1cb41d5895706be2f9c1c68b1d16be326c12289eb003a337c0628527142214d42ea8cf113c1149e38d8a5f0a4e133426486ce872324e4479822f0b9a04442de838d178a36b41c846d795f62502338cc970fdd18b603e898c8c3b010c48c4539883a10ac212890712120d9c2028d930e6a37dc2d68ddb023d01f603e89ce8a3b085c51a446780ba057a15bc32504321f3c23b41439bee050a159cc3b1bd62c8a14ac22f11e62f146d68b37010213d20b1c69505720ba20a1cbdd0b9d04de5148de2821b0d4c29c407d80861d7c48c8a0901e22f9c39187ff008624643af8be70e4622a45408c7d1376227c51e8781113a22c452980f111e2278c6f787f71be231242ab86e10a6e00b403e89a5053a344c09287f303ea320a03ec20b07ea25cc1fb893907ce23cc47889e313f2010c48c83670f6e09a4056807d1c16286410b8a4710b6318c3a48c810bad009605a80251a85019601488ab018e0192021c04314390416347818e81e7043455b408996063562041c90f1661019623c847b114602dc17b851c8087035c4f28065134a273c1a680830856035c3af806f008626ec1f4866902c62e0c2338a190c9e286c2e5893901e6022419d869f19620fa42cd88f30c161ac434086cf05460adc159852f06360074055880d01fe04dc410814302c903ce1f4859b069a10ac08684b31a5e34043778cb11ae21a3c358868104b20a8c14e8dfd0635010e06b806f0106273c3af8065134a172c082893901e619342338a190c9e286c02180890d3e32c430582b91b85022650c8373085623c44fc828112e6089c6ac87f5145e294c412829d08f211ec12c831d05ee0ca40e382a10ee209543e681f304d5010e037859b021a12cc6978d0109ba1bbc2e48cb11b8a14bc6b88089052a010a233c697157a32c2124c41b153503ce3af834d08562e0c129889d1152294c4138a8111560a7423c847b06f6031c0fa82f7038e02dc07989e083371a740ef4105939e036e1fb8d888107035c4f28a09139e01944d2875f12a210ac06b834d00de020c4dd872d07d219a40b18b8314762e8406d893901ee34541bd811d0fea294c458829d0e8e0964316846681b728244e78065134a035c3af808313760fa4037866902c628ec5d085851706254406d8a190c9e286c67c8b7f1ae6092430e40db939e26ec1f4806f06e626943af866702c628ec5d080db12e608f433840db8ebe0fa433381810e5a0d3421588f311e227e40a5819b1ab20dec10580dd020a1a5c70782750de61bd4304849d0276184c36b80da8ce3199c34b8e0f04ea181c2de85cd06e1041633384b50d2e18a2041c065134a0d3450489cf0ebe254406b80831432041449c80f71a2a0fdc597837b023a2e843fa8a2914a6227c14e8b8304b21934327846783e2286a082c9cf00ca269421588f113f2035c0a58181020a25cc1fa82271ab21fd45178a53104a22ac23d819d1c4d04160378104849312bc70b408380de26941a683731412273c3af842b11e227e40a586670106058c51d85851742092449c80f71a2a119c1bd811d0386071c3fa8a2f02ca294c412829d08f2096418e82f7054236f4121879d0236031409942498ce216f42e68bc50d26181c53c862304660072041c9cf07ee0fd449c8973010608bc124801c96d737dc70b419b8fea28bc40688250336389a57fcd6917892b163038cc494f3181c3498b9e92a3282406b895113cb0ee44c6495181ae01bc4e7875f0b0601944d28723113a294c21588f113f2052c1a688ab053a25441fb83f507d224e44b989bb020b08bc0418105003a08ec0408043166e12bc2de801092a31c8c454882708f211ec59782f7016e067407b878c91371e3c3b88d8109e121c63038dde8f63193c5b5479183ea09aa3a0c0f9094a21c42b8464381f212942b88a790aad14e607385388ae303e468d42bb8a3614641bb4163885622744548a53104e2a0414e84791ab2096418e8be482030fe423d40d781ae04044c689cf00ca26943af816314360aec4b985cb127232c457f8811114233d44f587208577058c50d89cf0ebe035c4ab8065134a10ac2e5893917be33420efc68f1789058e4e7895700ca269447889e313f2052c355410181ae273c4ab8065134a))) (q (q (ReplayFast.packedGroup 6 0xc947168293039e0182182c35514a6203445882c306361d1c1828673099e1ab43e9888c99871c6413b83a68093068c065804898c71b8c63c42b387ee03ac0e682b318c601cc0c64cb1875638ea547ca8f14bd32863848a531162341c5b845b38aae13fc0c640d981b216ca64fc011003620f264dc86b09a9325e67089249923067463d86e30731133e1aa872d099e0b0a251c4a30aad320e07b83f7148132061dc897a962b196c58a4c75881610244914707827e2faa0d0c47b08f202dc0d0406586ea01920a7c587029d13ae305870680f713ac03d4c678e1a34ca620c6ff188130863868c20989b01e463348af8e1e3902383c4f7115d01ee04e807a88cf123c23345658e0e1592526c07914990ade1fa82b685b701e416d4c418ca237425c7c079171d1b3e72186ce97831c545e04c3987ee37e2548c079152125a603c896896d301e45b44b2f80f22cba610c6511841238638a88e08a431c3c290406b8cc201aa2b1c3ed0ac530be03c8d28858b079c16241638812058a604c04d1899300e2cd8d2e846b100c11a43a38e2a0e8a455c0791155228e03c88a297db164c5f641418e3605025fac5c1196109ee1b3827a97df1c4c6e54be98e2a30ba5f2c71117dd2f7e3888d56811b1c640464ba78c2232a25cfc35f199d2e6e3728554971b101466e4b7f8b8e17142db892317fe24ca5afc0e715df0d4c1bd4adb87ee03dc540837b0dd2318c56d894b08ce155256dc0f71c6e123c2aa4a799c6e35fa3e6c5c50f9929ae0e7848088cf13c4233837a949b07345264a679a060e6252fc1cd01d605621abc89d1152294c4138a811a2611ec52083571ab127960e88190861f162c3914047808e384a06ac35f061e035456d49d793fe299a0fdc1c903f5267e1a68c3a92a3105456b490f8b6e2142430c6a318611b3e1f385c70d9d046620283610b8e2bec39a8df70b6e1a3c00c80110036094408c838c8f3b0f9c60e85c50f3a1cd22d6c41d1c760d846c983dd0e6a37dc2d6867918a919061f385c71c1219023f9cbe1129a29923e7c4050e6a37dc34787cd8b6e047a3dcc5f9064a08744cf8b288f6f0f9c1fb83f513ad1e7634a874b8b6e24ca367c7351bee1a4c2db893307f230c2320c95f1b0a37dc34a861c8c5b171c492461d8b6e30fa2a5c4d30a4f136c5e38d1c834306843c64391904e0e42267c3d1099b07e4135447d891e125430b40a9815230ea233c02d11cd0e465408cd3187632845914357833a0192189c42f0f190b4e25c84d4858b16743d6428b8b3a01bc0fa42458942153a116c3f9039e08b211cc6ed0d0108b6194847c83eb19a455341778b26300a0b0c491092a18ca0aac241022327fc15540e180de19a46dc40878bf2194462d407d8a6a16142a840278ebe009c39b846b0a8e01f44c680431232105c043841512e6040441288a117ce1c8a043c425080a26ea013c11112ae1cdc235854700fa2634021815502c2021c5f3875f0e462274454880d104e009c1d589bb134a0fac1aa8c750f91009e2358737008624640aa81610a8e01f44c68087041604444ab875f17ce1c8c45488270202060444f8a3d113a22c452988f106c20e341d580dd134a009c0e481d116f21fcc0708746820324e462b810082c304444ab873708d6151c03e81611319055608889570e6e11ac2a3807d131a010c48c89e311e225cc11c8be70ebe1c8c44e88a9113e294c45888270f0228f40b08087075605544d2839113761cb41aa805b058610cc3a3874916e20474090825903ea0c14508822d099a00a40e88bce82231cdc235854700fa2634021811102ee0f9c20a8973064a2f9c3af8cc30e4507ee0e8878e82ef07ec6fd821d02ed08fe11b87b8822311ac39b854700fa263421289bb080a07ec105873708d6151c03e898d084a26ec1b0842f085a010c48c8be70ebe1c8c454889f0f0228f40888973043608341c680dd193e37bc4f0411188d61cdc021854700fa263421289bb123207ec0aa820b050224e41178111192107ee39b846b0a8e021a024c0491bb107ce07784668283150c0a0857a82f330242888b9106260b120bbca9b1431021e316861d00861d7c5f38a3b1152209c0438417080a24e443689ba810f18743168155010d058621583ab134905563af804317ce28ec4548827039a1e04075815902be227c51e889d1162294c47889f91bde15445bc8c490dd214dc0aa89570756269421581250fe60e5c3a587470bae0c144304155839a05646578155085e318c3ce842b0269055623f87490646320443085d6810f18740218be71476227c51e889d1162294c3af88f10c5a09140aa89a508560f0401381d10392021c5bc87470e9203865e7830515de0e5a043c0ef01c205341cc83950dc60d5c3a3830513c1009e4d2842b058e24e451d889f147a22a43c088270ebe23c44f189f908fe11ec190832907d626ec2e6808701ba04440af815903e6049401c8bcf004e1fcc3708552810f0d841c68e29047e05dc68c83e30622021a0aac93900862f9c51d889f157628f445487dd0f02209c44e875f06be0eac4ab8155064a326420e842f085a26ec6c9817707ba058464f88f1179e24e46c9817702ce0eac4ab835f13c627e40bc8111003a0e341258a1913d633cc3bb84a11a6a332429b85a682c3255c47889e313f2037407780e1071a080400e824b1432) (ReplayFast.packedGroup 6 0x1284343861683830454068812b027236044a28c1503ea3202095c6fd1b021d7c32a8721113a22a444f8a531162209c54087dd15760aec0958c1500960704141845705721d1c1bb86e30dbe1ca4395872d07320e5c71f825b07c60ffc1108b750c36039c51a43e3834e206440a8a47101e04b42eb42b98dfa36043af86550e4222740958a53116222a441387dd182a0a0c22b8a590576012c15c81c1113e2aec1f186e30dbe1ca4395872d072e097c41b86ad0942221430d881704420ffa22bc5c712590f8e3af86fd0caa1c8444e88b10e9217443548d8114a622a441387dd025604e460a845705071d7c15d86550dfa0874192828d08fe0a4c12f8c91008d04ae6c081390ebe1bf432a8721113a22c415d889f157622a44138a5914a633446e683e300960ae4095874706ee1b8c36f87290e560e641cb8e3f034e097c3c9809910ba22042eb88af09c21a2c23e412b89221d7c37e86550e422274529804b1152209c6e688b10576227c55d86e30dbe1ca41cc83971c7e097c12d86ad111a222c3ba81c7025611fc0048283091e186a248c6a90ebe1bf432a8721113a22a44138cd111621d242e884578b3a14ac2fa81c30b6e11fc18e890e87c707d44b08db112f50ae637e86ab092230b20e0c04b0ebe0aec37e8ce708f6324453941399b02241c09c87c31b021bf43af8da311520704486890483831d7c37e8da3113e2aec4548827113a20343e78db112122eec481872d06aa0c1418d85f90c9e11e41648e2282731bf46c0875f0caa1c844548827117a24143e78db1196a2422068cd810e0e034409c83b312b104e637e875f038222a409c82738b8e24ea0e0c8f70e421c8c6b1864d0b06161450f85fd142504e64fe89e711ea1d7c71b83ad131d034638386fd022a36043af877f113a22a4458882715022cac068813903820fd429585c7124209cc49141c193321bf43af847908f602dc5af822706420e041bc80f90dc60d4463d83b313d1058e2e281630b8e1d2a09cc3f7177a089c4cc40d18ebe11ac1108e05177a33041f3859d0b8e33844918367038217142db8b7f1266115c15c886b02fe0f8c009813901a2346a660c75f1c0a26625dec0f717792cae59583ad0766250a595cb2b075a18b25ffc7351bee2f36347874a973b1d7c23c832513312cae45488270ebe334444e88b113320f9c53cc5c50b6e1cd457d868f18612666295859d0ebe11e423d831d038617d42db85d106ee1aa4487ce490da11dfe39087230c9a193c32a85830b0a0ecc463895b0bfa2552383c6fd022a36043af891b0e0e24143bf88a90f8624366c08c2b1b0522f6488890d117a1d7c71b87c38b8e23fa3bfc7210e46193c2c18c0f123a2cac6b984c115fa047c28489868e0f1bf43af87cf1b622424481872d07d61c1c390889d115222c4413874708f23264354831d19822402383c655075624022fec71b1ae61dfc57684c10dee15044c3808d107a12bc00841d3865a1f0c0e944cf8dfa1d7c32a8a7884db004c005888e822b04545db81150856268448a83ad13121bf43af8d7107661c844a98bcd115104562158d810e6e09b44838dd7022a25ec60a81f58dfa1d7c07b859d099e22a439087230c9e19542c289a9128a268c03784c103e9133e29583f7133223444ce875f150238dc1c08945044e19a45738960822b38ec215811484db10946c08dad075a09b44de897d08d209ee2e3892884db36046d683ad0dfa1d7c13688f513ce27f44c785c71276167429583b312b238dc45487210e46358c3268585143e09ec509426d9b0210746d683ad04da18b41d984cf0b8e248432a85fd0dfa1d7c390889d1152227c4588a8115760e041bc8d7d01f21b8c2478c790b8e24844608cc511ce37d2136c59d0dfa10743af826d01ee0fdc29583b3099e0e04514889f0e421c8c326864f0caa16144ad895504f709ec38344cf84422c642048bff0b8a243a136c41d075a261446683b312862e7426783f90ebe1bf439088a9104e38d43c48a6b0fba09b410e8325094a187603082928bfb0fd41f38b7e899f257c5c685c517fe1872136c75f0dfa1c84454882714d638d43c4875f0dfa1c8444f8abb11521f74215821d064a133c30d828d0bfa09b26d6c6fd084a36043af891b12121f3c48285c711fe30ac6c188a91b471c84391864f181e24746b987cc9b071d7c1fb852b1222243445e8a811c6e0e0448082270cd22b9c48145538aa61ba45974d818dfa1cdc2358043004e245213dc59d027e1784260827b10d6136a662c6fd0ebe33126b8c3b305dd33166628d7e9aaf08846c1861a9aa30e5c1cc826704ca00e2312c663030d049e0248188817b2db40ac8477024e02d415b832100c501c651480e9148100d625884d909a602f4038803500661892548c1cd01d22a4269dc405153534ce11087789a5f36c44b94d298e6a16b63478bf4822b10142d64103822a040c00e4c69839a03a46344d1d8252294c4268d5116e109ce3348ae681e712c4333827301e6189268dc89102c929ae1958a6a9a2b181432b8b010c420234683c041092d3316216842f104e1f7471b8cc5090134061058e0e99eb198c03484b51b7109b6216826c959f2b3c6ac4171864a0cac0b84cdd8d3a2f42667cdb112dd33266d88902998b011c14947d3893e2ac2267cd63113e2aec32985f91c7e22a43ee8827043a)) (q (ReplayFast.packedGroup 6 0x22cc57d896311921cb4338416382ba02a411d875f0dfa162c39188a9104e0734658847a82bb05740b18225015208ec3af86fd0b161c8c4548a81004e08b43168b230416089c0888272845b08b44af415d844a04e6054828104761d7c37e858b0e46227c51e88a90f7a1e0441381cd01d6297c09c847b0902057c215842d016a0a1c0ae898500fa0122159c0b51b1505763af86fd0b161c8c44f8a3d01d6322c4548781039a057411d882708f61ef4540889d116230ec63182b2850f03ac0c44163844a02a4140875f0dfa009c163813902c618b209cc23b0ebe1bf42c58723113e28f445487811502209c0e680eb08f612040ae815f085e10b405a832d0fde1fc409c8984844b1bf4013840505720b1208cc6fd16f22f3c3a440a984761d7c37e858b0e4622a45408827004e02a408c8db1044a09ee3168c7d04f5089611d875f0dfa162c391889f147a22a43c08827039a03ac436847b02ba322c4be89b30722251a08cc11907fe1d7c13d8c99044904663af81cd10da1204719894681531bf4013828707fe387c08c823b0ebe1bf42c5872311522a04413889d1162334c6738313057611e423d83250392257c464896701521dc2189c6fd004e1d7c2c58723115208ec08c82870b8e24c449688c107222492162c7351bee171c5e642879c3e046411d875f0dfa162c391889f147a22a43c08827039a03ac23d848102ba057c05a82871286253c56d42878ebe1bf42c5872311521e0407581cd02be08ec413848115020c941438b2312bd046637e80270a8e052c2028a9b02310ae611d875f0dfa162c39188a90f7a209c0e680eb08f610746c98167031108ee37e802707ce08ec1fc8a7884770f9c37e802704762ffa141c68f126508ee37e85c7004d08b60b182258b8e248a0b1c33b02c6082c3fb41f583ea0a0408a80e11b021cdc235859d0d2e16dc295866319ea27fc54d86d50d96383c31082e3061a0d2404d809d03ce01b416284db0bda15bc2ba857302ca1be41c58d05077907d60fa811501c236040c0846b0d2e14ac33189ff0d961b5454d86230c421aa4171849f044a0e1c20d422584160c74295859d080a089414d8942844b1bf43af80f7177a1f9c3fa87fd038622c453185f50aaa174467441f583ea0a0408a80e11b021d7c23586970a56171c33189ff15361b2c36a893111821fa470782e3061a22744548923069222c44138ce5015a2e74673831283eb03846c081f507fe199c2e389d7124507d66c08283022a3604112822d03e9089621581f5982a171c0e9c3b3124104e607b84670aa504560708d6d0dfa03846c0875f0272074c48085b7022a22a441388bd08f224141928cc883a704e40708d810d2e1d7c0aa86650222241410581d3177a28bc4128479063a2b720e9c7c31b0104e60708d810d2e27fc45f875f08d6109421585391212241c48283670b8e23fc3e68b8f181e1c6c37c86631c1e150c6e0804109ea08cc1e1412b81f208941c041158e46358c607891d0c0a35cc5b0811e81c30344070812b126903860688915022a3604070895302720fdc1dc89888273254c4ed88e913e21bf43af813912de0ee44c481d30e4207041ab89a083a7193457441c18766254a09cca0b12a6276c47489f10dfa1d7c09c8989044e070445487210c9a0ecc1bb8acf134107064138a8108f211ec27883211b7904e61dc895281c3034450589db11d227c408a86fd0ebe19542678721131222a44138cd1199d034607080d1127604ae2e38d8081a3038406889a7022a36040958975027236c44c783f7057104e64fe89e711ea246c6d8898f07ee1d7c71b88b9144a28bc4128b9c8257038406889a713fa279c47a891b0dfa04546c0875f07f204ac4c78357144a1c84517864d104a0dda095c0e1123604ac1dc89588257038406889a713fa279c47a891b0dfa04546c0875f0d56334450f882511421c84391864d0b0616142958a130982261c26d80691a7103866c085c7038236040fa80d1022a04e409581d307fe0ee431683e9124624a419d85c502c608ec25c80e083a70b1c1fa83ff0772190455441c183ea070408a80d1025636041f182830dfa1d7c44e88a914a622c4413804b057611e423d80b703a632443718b990f190ffe2e3892087c707d40e081151b0208b4141c5c70fd108b63af889d14a622c402582bb0dfa1d7c44e88a914a622c4413847b1922389a0fac11501a204ac09c8d8103ea0f9c1fb83f90dae0ee4556895e83eb070408a80d1025604e437e8d810ebe07d414187210e46193432785830b0a08b4295806f15ce136c4bb84c112e108b64ad822d12a90a0e44e88a914a622c4413828283eb0454068812b02721bf46c0875f03ea0f8c2ce852b0cd201bc26d83b906ee208c4128a2911421c8c2c283ff044e2ef21ffc9910982262a1bbc52b0b3a0dda1f1c6fd0ebe193c39088a9104e11e418e859d0a5619a417d41f58dfa1d7c4a788c51296167429581f50c9a193c4ad822d12aa161439188a9104e0dde23c831d05f716dc5bb422d8a56167438b8d7309822fb457e84db10a221ac34e86b90d9507d637e875f0e422274454889f1162209c55d847908f608b419081c3038e17d40fa8cb6857303dc52087f5145e294c45888250505074e05b874718f60bec0e942838ebe0aec02586fd08f211ec0e781c70f061fba0fac6df1a6a) (ReplayFast.packedGroup 6 0x49c0e48505178904e61f28409027107264ee822482eb0d9c35987150d3a101a0a1c0a901e2107426789a481db15fc5b440d984f601e407883770b0e036428b851903f502061d38299078501ee05480f1083a162c03d81cd08de11d40408447126e050c59789a306960d3c38a89b9182e1d5c20583dd0cfa0e42040c41d0096162c03d847508de07440e480a901e201e44f188f113f21c8c597889d1152227c37386e9069a0d3c1a8835314b22a0451e8b4b08822c8c016830706061dcc4198313162e286a03dc0a901e201e41b9841d08d6052c03d817507ce11c41fa83e91c561c8c4b889b9115208bc68c8a810f0221dc0ac811d0102268c38a836717fa03b46ee8de48103107468c822f10ee0204587820b166e17342de8c1a82eb01ec054841d07fe050e03c899f1452284444f87250c9a14ac2e285b7164a306a076c35717d2383414b848880f7107422380a911e603b40a183e707ee0fd41f4893912e626ec555826917fa0d9c6ee807b1789050e20e844711e61c4c05480f106e611ac0a587590eae2f042f285e70d662f1434e852902862e040ac8057023a049c1b38df70b9a106c0f68511140a030a0a1cc0b0f49049e1d383c305320a5c36a40d981e201e40258723165e363c06c848081db107422380a901e201e44d282e101da0f9c23883f707ea1c8c49c897311522a04587820b0b9a16f414a40ed815210a4213841d088e23cc38987590eae2c5c2f386a90d76286c05580ad01d90366454834f05f21e041968d8d170103562c580f100f20354238846f167503561a6858b01e22cbc4cf847505c902a606a80a901b2249407581270b0e11c43808723040a227a06cc76901ab049c054846f08e2107406a80d906be0d842e382e081b3049c054814302e903562c387010e4622a444f8781147a03541e283ed0f3a24e206ac5870abe0f9c2a3814b078e167c49c89bb07f203ac52f8d93025225cc558815f023a03644d283ab1826127c02b8be907461c5406a863d0c7e13621e3c7351bee16dc03e80eb12522fe4499417587ce107413f871508ae123c29c41438152049c2af83e70b8e10742a981750b7a1c5420f8490824f10741f180a9083a049c1e3814306c20d7c22b89ba828702a40a1841d07ce1c5413f4143878e02a40a1845787da107c4934143883a02a409389bb0152107409383c70a8e050a1e3c41d0152049c1e3841f08ae0d7c4d244578096107422b89a4878f10740548127078e1c4c50843c7883a02a409389bb083a0d842a94127888e171c1e3893707da26e2054c1270152263409380a908ce25ec38a841d182e1d5c35985c5187d119e09380a9025226341c5c5870b8e2494075831794be1e94102ca3d00f902a623385af0e2a1c042c385350abe10742a380a918ae1d643ab85d1162e1aec102811d0ad203ac49c420586be0e9c1d5820484ff1d5c42184e08153107438a87010b0e14d42a387590ba209fc054851308ea21342b4889d01d61fa213fc71506be107460b87570abe04741d383ab062e0e2c58b827e89c337dc27087348b5f119c1af841d0096115e603871508ad154e20b87571bee1cd42de84e18cee101a233c55f083a138423386f1134a107c0ba85398a8e26ec0a1c405028505d620b87350d3e05d43478d6682eb16f420b87351b260f746ed8175014217a40ca875a88cf10743ac875708ce0b8617089a489c3171c20e848f89c216dc094841f0b8e161c29a841d0b8a13c424787e50ba2379a278c40514f60b12270c92701d6133e2e285b708fb11f43ad8c550be2128e583864d164912466fb8bd10e69123e2c3841f0252225449488530f02297a23ec6b31bd9119e1b08d93080a0f742d88df70cfa101e27c8406840b09fc00b82050df216bc2a2438b840a005c6ce41278b160e2c20f841d024e0ffe4d187150eae1acc5088c170723171460d412787161074223898d083a111c0938c57082e0e42093c41d083e10841ff835f0096301c22383ab162e2f044fc89570722286c05684170dfe194c49c872501d622a43c087bd024e297a22bc5cd0eae210c35984078032327a1c8c4470e260e421ffc44713490f8e4c5844713190f1e1b084051bee1cd41ee867905d90e2e20e838b131626e420283611bee1cd45ee868f18350e2e20e838b1376263420e8713080a0e463ac87571bee17943598bc48717111c4c589b9080a37dc39a868f05db16dc60d407f865a110203dc07f0a5223cc1178407067e0bb43508d19167e01ec00e42d584320b541e38b2286ef161c2af8da118a631aa1abc36719860f0a15cc1a905710cb60cf8b2682472a34301812281db23c44fc87751066267c3fe87a90fea29641a680f100f205641c9812106261b9430080ed13c10c4e25e863a8573067c0d28568829b27d40a6427b81e2267c2c3827382520b9211dc1290ad108963ac87570bc62ee20fdc701176634da0b1c5b115290576125838c829b277c4768a8c827319f4687411981de128a054c7011c49012e3af86fd0b161c8c4548a81004e0574025827b0272012e0ae80a90ebe1bf42c58723113a294c658811900960eac468411984761d7c37e858b0e4622a4413815d0152058c6588479113a22c4140847b016e072411283210576227c51e880d14a607ec08c814d199a03bc6a58a67045a0eac4ca422d86b60a9c18d42258576))))) (q (q (q (q (ReplayFast.packedGroup 6 0x89439a81750246151c0c0823b134a2dec2c580eb004211ac38987550d7609bc06a811d03762a442318405131909be2a385330a8215442e78a3d0a0a227c0e886d484771d4c2d48b910b9d08964fc80eb039a1a0c34f869712e6286462083210c9e1c94454889f0f0228f455d8a5f02be20ac09282b282eb23cc2358181029607b407581cd0a8e030c091ca1102520c5a061c7130eae1d6442186bb0bce173c05585050a221b54061864d00ae1eac39240d595aa16046d484c90da901ee2c580d50e2a030407585c5024601ec35b87550bba05d434786dc80f7030406a81230b8a162c07581cd0042197c03d8531047616dc0bac7151836101c29a835f02ea30fa03dc5c50e2a01ec1128ceb045f16dc27c42258b8a177427c85f10475048e2e287150bbe111c67585b7080e006400d80110dee0e8468f407b8e2a01ea024c5510dd22de40e68021113a22a4406804905ea0f4206ac22517b6035409185c50b1603040e68021186e14ac11d4123818207345ed85c50b1603ac2358123162e1c4435b8d650eaa118c2ee8311045e09a634789d88247162c060802104d20d544df89b90252297c3d187a914a6048c45383950c5e1c92134c5c50b1603040e68021151e04a429582ed04771acc3478b250da2193418e8725149611da06ac0c117b603ac06a89a30b6e08ea05ec4a5017908ee46985c518aa11f45138531094508be1178535183503562e2858b01aa0d3413484050e6a1a3c2db823a84d3262c094838a84770d343748c1b187e04a4278422f8ba2177411d8c1a81ab17142c580c101d607340108a8f025214ac176868f164a1cd46c28669080a03544c5422588d606c2102c34d172506c622385df0e261d5418c8135021a01fa09ac5c50e26177c67584470abe11742db8af8818306c4060893881ab25c415b8954818306c409a871501aa03c403c858b0b9a16f43ff80c1178a02a4675875708c217a2060c5bd0b9a1c944798bc503be19345e080a901822c920d8c5c701aa03c42c587ff0fd104d606a80f10362171c2c585cd0b7a1ffc09a840b0e66053c5c982050a6a2842102c07906e611ac38983710d6633ac3ab85e708c60c2c36681d18c9a1c920d8c927133e28ac3f4414f869a0d3c4ca40d581aa263431680d581aa24e406a84171c3504d66fb8afe824f1a3c62141238e1e3472086c1b108c5035606a87150b8e1fa444f8a3d11521f7444e884d0b1614ac3da89370e020eac490810d12762b24359868f19d61b4439a86dd0ba20c74459893d029e3102086c52b159203663318b2481ab171c49380d50f7624da06ac5c70fd22274529858b004214d40948b7109e20d5449440cf96c618d4339877a80ff14ac2ef8c8880f72914112402180420f9c0e84021819e161c025807b083a11ac0108993026a06040e680d904f611cc4d581d1021a1a0c34f86970d1e1a744bc841b1442063c1b382270b422c8c03f87fd0ff625743d48a4314be1d3406a410d80f6012c0678021132604d40e6827b1356287407885870a6a1074235814b135e302c6f88b930c9a1e94425834b069e297c54089c1023a2c8c6c28127041625e413a8b46804301ec025813503a2101420a89c112f2108406785350b0e1c0407582b9039a012c03d89ed140623ec624884110961e043de8a5f02be04340c683cd02de0f2401080af00ee048c36341d1809601ec0a1c7351bee041450e413580f6012c49f804b00f627da086c1cd050d0356511811d1985033e025841d00f6035450b871b0286264c09a810c80ff03c4025807b13da280c47d8219019e0b545918d4505fe1ff402f87a900fd04d61f383f507d237dc39a89791382304c34a836713e5043603d804b143a0724025807b143a162c0a1899301e211ac50b80d50e360e3c4f68a03083a052c2e28bb50b6e043460581cd031e1e94335832d14be047409a879b024e0d2c61d8b930ffa14dc0f08a630b661db2093c52b024d050e03d804b02862872024c0eb0f0201240af414380f6012c0a181c98e6637dc082c5b70209050e2c5807b0096171c49f80eb083a050c4e083ed039a108c21080d5071e280c39a84150b8a16dc4bc818f0cd607440af80490392212c5d741d18f4a2abc51e818d18fe01dc0398cd68393162c075838f00f6012c50b8a0300ae012442588a90aae1c9424f864d0b223432024c0eb039a1e043de8a5f03120634057804881ab012c03d8a17143a01ec02589ab083e27042e3893f083a050c4c983f7069a30ec514889f0ffa078407581cd0852109c5ae858b01aa2e2408e872503921a3c34e8697031e28842ed85410c9e169451141c98b8e24fc6c285c50b6e25e45c9818d031e14dc03b80af0cd6335a0a1c361080a37dc39a85b71bb6063a09cc69f12e502a63598e20810314243518aa480f702a4078807900f6161c040846f08ea1ffc3914081815203c403d858700f202042388723113e28f4624408180f602a420e827b02861c543ac85a9029611ac025837301e214d403c85870e2a1d642e88569023a04e43ab86b3039202045e2869d0a4a049a0e4c5870a6a03c40bac34b1725020658b871506e6301c1d38081044a0f0c137829713ba1a746228c43002200643f2822710c60d3c3278b6882731c543ab875906ce2fa460381750b6204e41ef417587862fa414b871506ce02043ab86b302ea) (ReplayFast.packedGroup 6 0x1ffa255ca1b0912119e2e284668947247401089d314360d0c29586690daa1a74347846689271c544fd449188860d9c1ee4489881e36aa238c59b1ba5117606a881883cb1c4c22981e4860b10d4182442d88221cd20dcc45906ce1c542058ae50eb237740dc813f07663832068ca1b01a2101422b40d188ba274c21689a90e06286c2e08a0d004224742388a1f01a2288c0d885c5098628542c285351b6225dc2448456891f1954145895a891316dc399871d09121c94326852b1649122635988a9113e1f7451e854f093e16742958b250da213543268669063a015c5be895a88e3286c2e08489144617142db84710e3a105439986070d660ddc3408297057e1d6c18485f11bd1122622e89d3141a00846b683e488fb0d9454f44758e5a2a4a0dcc1b90bd111c62e285b71b4e1c72088c79318122174088446f8a56165c71841c5824a07140ac445d881a1172233c5b70e39117650d84578b8a16dc6b4871c8883337c149828d00be096c249442f8e261d5a216c3a913a6057c5068021075a24721ffc5c101c10f960fa8a0c87c7151c010858503ea285403f8a22855b2b2c1564191941a057e2e08a1a804b1d7c0e680e900f228ec5268b2f032222a4217842d06a22a043c08381004a057a1e6c5bf079316d458943c78cba1ac436640df81be2bba0fdc58503f50f0e3028b4c874701e42a0857715fa179402142b18cce0ac201dc03b0a1a12e21d0cae114350e4603c834f0e5a1b1a1c5c543027615f21c2c72d07a60c6c0b4816b184d07de4a68a4081930a54014831b07a61d1c33981f7019230ca1bbc2371bc10dd66cc875686e312cc255883486af0fd465c432d9426255450a87b913450b6634382d909fe187a142c2850f210c5e01483751a850c4e3968cd886071adc6cf43018bbe33aa17fc8a90fba227452c8263185a0a3c25d88e285ef04a429a889d109a15ac44a88a90f02294c1cd8b7104b6098c12f81a9181212fc02f8d4d105d0bb6381865514da2dd2172c6550e490b5605d809f0a5e1b0a167c41d11450b16581837e8573160c4c187170a7a13045708a7f037a16a42f54115822a24520cfc19f008d0ade48083e7081e10344818905069e08645b442b3869e089c1f7837885332b1463886270d46327a0dac385049608dc0da892e852f0f6c18882be852b10dc1e883010e8d0a263888b72850f161429a82870ba620e45198831025a12fc2b542878b0a14d46558567025a148a13ac9d112ca08744a44273883e336a137c24b046e126a0d3c1a7115508ee3318c84844b079c0ec804283e7088414941ed86aa107c5b841c98dea181c20341858e1a214c427880b0f7e0e6c373863a82ab089c6ac41118ad615b42d185d8820b09cc52040d5845635ea05ec04b1c0e257a025c3f907ea2492010c0bd009600841f38afb004225cc1fc8938817b00841f387350b6e0f9c72483f90589012e01083e70b8e386a024c5330df100de2a085e50af500862c580490042012c06a899300f203c450e8105030a24fc0e6803712ba0adc4bc8409138231f41a78a2f17121ffc4128725051211da01bc0490096061449f81cd02aa26ac06a899300f22874078858b11fa280c0108111144214ac3348ae712f2089c59187fd145e28a43d48a63104a227c392864f144600dc50b80bd082504460788111041605d66928174830b012402589f682ab012c02480d5132628742e280f10b1627b450188fb0042267c61781250fea1ff45178a530f520784531882511462ed42db8df10aae07340c78537170211dc0c6866b016a0bdc69340d5809601242c588fd004203544ae8a1d0b8e041449f8405082a073407589c112f20c9423b8821104620945298a3d0f4e22840f98caf02aa05d451086550e4a1c045a78037142d05d634b89ff0cc636d20aac9ed140626ac5ae8355184903561d580d4820b1714082873481ab01240258a1d0b8e24fc0e68155144217142c589ab16ba14ac33480d50d961cd436a84050b6e0c744e0818f15d61ac44128a231142193c39240d58096072450e40378cba14ac2c884c115da261c26d808d006e125a061ca890e4903062e786970a121414566862880f714bc5a2404980f6162c0618823104a28a455d87d911e6030438a8049162e1adc6b2845f08b229144dd8c7d131a0eac4ab87e30cba14bc18e8a050d9625cc3418697143227ac10e8c6c818301ec2c580c1018620943d38a5f11e622840ba89a50d6e359438181290e4a28443268c1f17de27ac54e86cd0a0e077a061c0c100f6162c0e6802108ee0c7447980c300922c5c22f87e28187008406081cd08ee0c7403d81810a8e035458b87110d6e08ec3aa4049818203ac0248823104a28f44508a1b0dfe1c9432686530c9e255c50c81230482302c4c64049818203ac0e6802108ee27e450d86ff00921a0c34f869712e6286462083210c9e1c94454889f0f021ef451e8abb14be057c3a6882b059e0acc0d1818480931bfc47989f9063a1c541c780c108d606040a581ed01d607340618459148a26ec112889f147a01f402442258dfe1c943268d54818723cc2a380c3108628442e78b070a0a31ca0bac0c100f6162c07580d5104620945148a3d11422dec50d89a50e4a267c32686530c9e26344ab8a190482048e34b8b510c510356060807b0b1603ac0e6802108ee0c745bd8a1b134a)) (q (ReplayFast.packedGroup 6 0x5942e3811a8213032438187210c9a160c02a804f154e23ca064c8d3026a1c540ba88fd002a004c00588830ebe1c64068871b019228ec6b181771335032646980a5021204d438a80a302ea23f400a80130016220c212875f013622a441388f30192233c1d6826d00422d6c55c80cd8b86217a064c8d3026a1c5447e871b11de042400a8013001605d444184250ebe1bec396889d11621d242ea871901a2365c4548a81104e20344728045069e0fa40648b8710d20f4c23c8589030603320bac3390016004c00a817510bd0a2e39a8df711e61a3c117417591a604d438c80d10e361bec08480150016004c1d483af0762233c463826d13360e7209ac109026a0db446780150016004c0ba83ef07e220fc42f85cd091216f427c4175821204d41b688cf069e0c0446980150016004c0ba83b104da0a2c2e5885e8517015400a800b00a2004c0a580e9165e160c545899a82eb042409a836d119e0d3c18088d3002a002c0098893002a0ec413680f10b162cba09ac30102120f1446980a50146014c00a800b00a2004c44181350e6e11941d3834b06be233c22a80c90516160c00a80130016220c39b86fd00aa237c472804500a22a2c4cd80430766172c0ba88c710be38dc45440c98dfa109439688df008a2cbc391889d11522034458882715020c6c23c8779059203221f0c191157104d600a800b00262154441830102120f14469805511e606444498021117e0eb41d988cf08aa231c1f08585026a23ba1f0c34f00f200540058013165e1c8c07b885f11522a046998b3911ee2c8441f43dd8b822ae2180c0150016004c00e80150026002c0c8889311a60f741f08883004222fc1d688cf002a004c00581911126234c1ee83e11106008445f885500aa014c2e283b3118e16dc27c8bdf0602034447786530b8e26bc42f43e1802a002c00988551616113c3598c1707bf171427c43dd91a61d7c46d83dd076222fa1eec8d303221d7c46d836d0dfa04241ee83af118d0f7600a80130016224c2c588cf01e20d3c14083dd11ee19541108b110e490f7600a800b0d2e27fc56c824d1bc1064600a800b002606421cec65315410db61d488d282ef0ecc46341358bbe05da084c8d3014a028c04d8ba3026a0422145c89303eb00840fa410980a2014c00a801300160d9c1d3844311060294051809b021209b40108ab90323170400e410980a2014c5f488fd002a004c0058367074e110c44186fd0ebe013c46f88e5008a010c1d683b302be233c463859902ea22a471b885f03c604220bac6fd00aa013c39087230c9a160c553413591a6014402980a3013602945d18be9026a110c47e80150026002c441801d0b82057e00a800b0026224c01081f50d9e038209ac8d30146026c0528ba3002604c409a83390802207446141358e3623bc09a85890e320344028805317d223f405280a30136005400580131106008455c815f0756231c2e1875f0ca61c9c4548827002a002c009885f039a38b441f840300260054005875f039a38b457d883e82bf0054009800b1106162446f88e5008a233c0af885f07ee00920afc0150026002c441809b014a028c01085cb157104d638c80d10df601440298be911fa237c4728045002a002c00988bf07620eb41d98883119e231c3af86530e4222a471b85c710bd04c600a813081a304d44e9836d01a226440ba815f141a03dc251893c82eb286c0c88a1f02ea0a2c261848f142a057c5838a0c851705d450d859301a226440c88a1f044e04d44e981e907ba0a2c1ce8a1b02ea04d44e981e901a2264403c88f90ba217843fc848b07620f9c2008381135226fc3fa84350e5a22c43a786a90a561ccc36843dd873a05d450d85930abe0b1c09a89d303d223e41ee85d10bc21fe41ef85310b8a171c475803101150f7e20e80d11322064450f8227026a274c0ba814b00f223e45248445015626a40a789bf05e62c3c1f7872d0fea25a440688b107a60f443a780cb03460aa435687a102650e760ba8a1b0b2604d44e988f91446177c223839d08a506460c88a15143605d409a89d30b2623e41ee85e10ff2198c58d43dd826a274c50d884502e90a2e29585f48323064406889910abe130c145895b0432286c1ee838107f6171c49e43dd8ffa298c03e428b94360a2c0ba436f80f2342a1b6c4ab12ed058e3ab875906da06541ee83e106de058a1b6c01706da058c1ef439d83ce1eb209ac39d026a387c4bb413582be286c068899107ea28340ba814b03ea288c1ce83e3094624f423389a9026a12fa233ca1b17f6119a25fc0d113220d3450a853508af03dc5c9439d88d6286c06889bf073a0b1c22b841b0947171c50d439d873a288c50d897701a226441f485c7127a170450680f7170e28a444f80d114361a7c2e08a0d02ea264403c88f907c61c9432683311122128c56e8175143623e450286c90bc616742fa44a38c9a14ac3654331866237221f1c175143623e41f18585112228541f2c6bb15450e76068899107d205d40a58a1b0b820f920dbca3d026e155c63f81b7045614720bac0d11322247450d80790946256c0af8a0d004203c42c589d3073a1c9432a8a1f15b225dc10c8d6d02e90e7644f891d02be28342c580d1132203c4251895b097e0e7409b44e18caa133e39284c9826e227a251c15f0946283225fcd6d123a162c068899101e2) (ReplayFast.packedGroup 6 0x474341839b0c3209642fb809a8b432f1c2e742c18ff6290c3be87f514a62c3425282f8826f0a0448c81ff13d628641d08a091152227c5408abb026e2e8429180f7058224e2291cb0f085b0ec44d242c1874228642a685cd161a12fc70b4137913e2aec4548a81074223c44f189f9026e24e421686830d1e1a74651861f0c3237cc5e2802b094217ec07385a1146504de44f83a101ee04da0ffc3a1050228241b9869704ae26ec1a7865906f21ff45318a9b081e104449c80f70a460f8c251849f00822ac41268a1103fe0b02291c3a10d2e095c4dd8659069e0de43fa8a53143a0ec454c89a48743088410c8657143102961a687130b0601e420e83971156096408e83a10a461bcc3a980a48593173470b40658592019232dc9a505c22f8232cc3e707de2b5c4b94657868a25ca325c0f7127210442e685bd1b4e2f12324ca8105650be6131834d00f20e6c5f081a516522c1417c80b51225079629e81350df1002e00581e4844b002c112426f801609ba0dac00b03690dc6005837083ab002c0ea46478016341a14cc00b053119160058c9e81e7002c07945b3801616ca0ecc00b03b119060058bc08667002c19944f1801613c2233c00b08cd18fe0058d048c7b002c54e44978016125a24ec00b093918ee0058b088937002c24d46358016292205fc00b017d18b60058a448c57002c51344538016114a313c00b1409183600587f88367002c0d9460b80162242222c00b088918160058ab68157002c055438587e60e12301c58b0e490c5e25e8c94814f0fec053421387de01e4109832913c9084e1a783ef00f21c8c4548a8106f2084c4138b2f190e0c5c210832108f117f63298d6a89eb01e4381887b001622245cf8715107913ce00584f517ea13cc43d846b0bfa223c37e87370086224c3db81f489e7002c23585fd111e1bf439b8043093a125c27984f517ea224c07081f50c22049c31386cf048e171c60e45fd88d617f22f4c00b0bd2223a2fec00b110617a6010889309ea2fd22f3c11b019a05dc04d45db8ba21d3a2ecc88f0b1600742e0889288a31aec228875a81a32bcc06841b98c5606e216ac62b05a90f1e1e380d086070c0c06843c38786034215cc2b901a10cb6315832c85130a24068426984d20342040c08101a1175631586c28b67345406845b1962a03422d7ccff01a10e7e1cf80d08b4b196406845a39a620342033c06701a1167e315865e8b031b6c068457d8c562d622bdc62b175115e65ec80d08ad718ac5a7455397ca034229cc6d901a114c636e80d08a532f7c06845018a020342262c4c501a1023604680d0874b0e94068406b80d60342275c4eb01a1148e5f580d08a3b272406845138b4a0342288cbd701a1143632480d089ff1b0406844f98c5634b2278c7e301a1130e6a980d089832a9406844bf9ae60342255cb1701a1128e6bc80d0891f3594068446791ae0342232cba501a1115e57680d088ab33e4068440398de03421f1cb0101a10f865f980d087bf338c06843dd93b203421cec9ef01a10db65ca80d086732e5c068430194de03420f8c1f101a10b0659980d085172b84068427184e2034213bc4c101a109b635c80d084ab1af4068422f8d6203420c8c60d01a105de13b80d082eb1c4406841358e2e0342098c65b01a1046e33080d0819b1c6406840c98cba0342052c64b01a1028e32280d08137191c06840558d6e0342029c60b01a1014630280d0808b18ac26140158cae0342009c34d14e2089c160400b80a6002c00980150672217c02a80c9071e029405188f30b82224c02288830ebe2154359868f154623bc2c28535009e233c6d88735080a118c15f82390ead013e1a683f708ad0116029868f14620054009800b11e6170444980530cd60ce442f80c90e06237c4728045119e046c028804f135e23bc0bb826d0b161c9444f87ff036e0fec145404f91e62ad40274053802a002c009801d0b6e0f7a027c64d002a002c02788f70d2e27fc58d862306860932027c64d00a6013c00a800b0c22195412a8135118d021634686ca80b308643298af480ab04c42e3805901921c0c02a8175119e1c8c4548a8102620294051809b002a002c009885f07ee28941ee405983220324381805502ea233c39188a9150204c404d80150016004c46d80590672217c02883fb161e20fc10585c5010a2cdc117405991b60324381805502ea233c39188a915020d3409880150016004c59780dd00a20334449899f00b1033646d800b002600540988175119e032402a834d165e0334028c0dd014a028c04d804f00a203dc0748ab9117e1664578419181921c0c02a8175119e1c8c4548a81002a002c00989b10322224c19c885f07e22892164c19d08f50a2e47b8345107d0646098800b002600544d880cd01921c0c02a8175119e1c8c4548a81104e0d34098804f002a002c028801315a60fc445f8b2f0b3203740b281c303d235d4441417581360294051817507c105de02780510b262bc20bac28b02ea103446d41758516008445f80c90e06015439188a9104e00540058013082e1054202885f119626c420f8cd10772231a0afcae3016a0a3a09ac343054104261a6836e80ab160c0648703014a028c04d8055009e005400580510026042444e88b10322224c2c2858b11de23cc45f85790ba2177c47e84751746057c46d81e9076e))) (q (q (ReplayFast.packedGroup 6 0x123c315863d0af103063418a0900f2009c50e8021123206dc1bd87fb14861a7c4b986970d3a077c50c8bef044e1d3402a406d8006002c4ab81370152273c1fb83f5127201b44b940a98e6a282403c89cf004e28741f3813d035e008448c81230b062e840db866906f601ec3fa86a914b2030450c864f0bf218cc25d83a3178e02a42e740c1943a19a403d86b31412273c01089190182383c15886290c12127428486130b522f12060ca1d1412273c0108919048608f4119801d028a184c2d480c0824701e44e78027143a06bc01089190ffe1c94326864f00de01ec50c86b3037228442ca81b706f61ff453185570246127c121823309ba007429286130b5200620dcc535172606de1a683b3134904f650487130e2a28445d089a50a6a081209bc00b12ae282400180f7127204dc09e84190e6906be02a811b00f504f64b98a0901ee24e403c89cf004e287409e8a19028b17342de8bc50c0e1cd42058665055602a436682330d020cd415f413d941203dc49c8735081626ec03c89cf004e28742e685bd178a089c15987fb1452290c44f80a902721c945d0854d161a12fa09cc64d0c9e05d403d4137941203dc49c800b12ae000c4e78697143204dc4dd840b1c3104de09c81198d06282403c8027143a089c15987f50ff62134521874d023605d434e80550956123c3aa863d0ba213c418a80a30d1e2f145f784bb08aa2e8469b406d8d2a1a9c70b400b8006282400580f7127201b470e89ba80db282407b8939050201e44e78027143a0d3c1f4806d143227ac1108d3316d21fec5d0854d14861c4c6bb8b0d0d060296064805500f501b603c8027143a0dcc34b866316420a042de85cd178a181c31086230082093410080a90d01002e50480790006273c0138a1d00422464005820b0442086450c89731c861a9459089bb1b2a2e1c3fa87fd14a6298c03e8a110e26198c311862900a2127c2848557178a160c01b813f0cb5002e50480790006273c0138a1d001622a45408b0f06fa2e1c5de8381134a0d2c4dd893907ce1c5422c88dd1b3e377433e8e208017282403c89cf004e2874010891900161c945d0871300da2c3c5c38bbd134a26ec49c81b9060501b603c89cf004e287400587250b0a160c01088f113f21fd43fd8a5314b2046450c806d0c82269416084ab08aa0292036ca430efa246403c80ad0a5e01b409b80c90bf21d345868e3f0d06127c26a84bb0c661aa4676866d0da21abc18e888709d207ca09bcb5508aa136a08cc079139e009c50e871300161c942c285830e42008448c86630d2e33dc03d86b30232269409f8641006e14bc0368bc50a12137208cc34d17c2098c2398bd280f71d5c3aa86cd178606fc315830b0c5a118a005c2810ca613144f54003941201e400180f10b16002c4ab807b134a0bb450c83a10d2e2c3c26487fd0c06198c53186531b6e13041f18051093e16bc209845480f7002c00189571412162c0788079074213244ab8a090c06193432989eb019a1a5c54d840309820f8c02884110b9e010431f85ab0df1002e0018a0900160ebc4d2400b8686162c078814b00f20e3c1a6800b143a01ec187860302321a5c34e869f03be28644b9864f044e2c3c3fa8a53109a22c409e8137137605f40a281af14222dc439f8894835f15042d48512828b05140dd81af091504de03c872d086a0fbc09b413d80f20f9c20089bb0e5a10d409bc2c300b6148412c811d142214342a086a90bb6144a08cc07901e2162c03d86030c9a002c50e834d068623c44f189f90d9a1aa409b8a191536095c1f3840f1376267c4b9872d086a1fd43fe852112d220344588a63024a048411683d10e9e31fc1548c8d10b6216452381190ed904de1a1807901e2162c03d86030c9a1b3435486d500162874327822f0a4a2f145598973044e2c3c3fa8a5311621cd41f3840113761cb421a805b0a421d3c08e8a110ba21504289407b868623c44f189f9113a22a444f8a81147a2c3c520820b07ce2a6c50c822712e61a7c17481b70aae2de415185fb0c2a2fc433a400b869a03c403c800b161e29041f38a9b1432089c6fd400b868628a409b889f1422180c389864d1a82002c09e864f14321a5c03d413d80aa0f842838bef03bd04de094858b0fea28a4529884d113e30a41cd8bad0c0618bc0ba40039232000c1dd895680770fec65c40039232282403c88f113f20a041d08003007628445d08535026e28644f5872508ce22744548a530fba10b41a6874105f104de50884c50c96194c583403b8e26350400583470076286434b8a9b0822120c6ca8843178a198c5d5403b8e2635040ec800b068e0ec44d283a114121844233859511d614bc036803b09aa12ec32a807905fe30b46e3872510e61534173400387420a0448c846b141201e40ff8a1913d604dc39285831742148c20880030762269409e848b083a147c25f82c8827b246420883b1134a0e8450e88f113f20c7419e860d12e604f40f889bb073e2e2c30cc68304ad07c60f88b388a4701e4140891903fe27ac09b8725174228242c183a11432287447889f9127203dc2918619137610b40f8c7f514a60b0c02d82c104b2047406481f08c3324641d08079050207fc4f581370e4a2e84504893901ee148c3fd8a430fea294c2c28583143223c44fc8401076226941a682c1019211541cf8257026a) (ReplayFast.packedGroup 6 0x282447889f9004a28740988405082a105c4dd82e112e624e462b81ed0ac6032c40483290642193c3e2805502ea04443aa81690ba206aa012c1290e061d7c2158a3b113a294c68e8ca1072a12ec35482590c62046c0514005800626341d589a5028210144dd8013139e0e1c1f38113127224640108a09050200140128a19007b19944388bf4800b000c4c683ab134a050420289bb06aa10544b98013139e0b841f38919022604dc62b8021141203b429e8703050223c44fc8a1d02461c4c01e8a190df217dc0b3847706520c840cd889d113e294c55d8433072e026412c87d1034601b400f800504520074054826a80db0e6409089e313f227846a88215184601b20d1c64f00aa14320cdc7250c9e05ee25f8bf482cf14f43818821104a294c45083990e4a0474327858f0515050648c8013139e00840988a08827b1c0c39b875f085611ec41288a114761c8432782b8826f000c4c68013139e0084504838302631cd46fb85bb03bd044e00989cf0203246401085cb141103b600989cf123200845048003131a0d8c11880ed082e044a076c003131a04c450c83630026273c48c8021141214f41d589a518ae04dc4dd80ed0df20794389864f143a1d7c2158b831152209c080847f12e60c7434f8234826f24e4001898d0262286400989cf0042282414083ed004a045c50e41318c12348a08bc003131a0d8c29e87130df203b63078bf481971c0c48c8a1113062d940f640a986aa1c0c3278725113a22a444f8a53101a209c55d839908ee1d3408e82cb08fa059c1e7403d8026273c48c80211412260c334871317ea1ccc09e40258e061d7c396886d1042209418288a10c9e2e0a009c003076a2632001c0030b76000c01280a912e605ec01e89a50026255c5fa84ed069a077c06581b881631a4c09884c08027273c4d2834d1232151c03c83430162172c49c83fb01d229043fa8a2914a6203452c889f0e4a16243348bf501b6004c12b8abd0d9a26ec50c86a90d6617e43198a1d072212f421a872d00b620bc62f812102de14ea058c3430162286432780ec8163193434b86cd17ea04dc117403d92e6273c01e83af12ad00f64e7807901620d2c37b836706d20dac4dd801d167228a444f8117007a260a08bc281034500f62e5893909662ce4514889f0ff6290c3fa8a59101a007c10c82810a8e01e42c78bf50aba00f45628a1913d61c844e2855f11e22874628872d097611542fc8b0d0e9a18dc319868704ba1cf4253816b18bd02c64e780b1050201e40cd8a29113e068c2c189830a7a1c6c5fa868f06ea1be439a8c510cf6121c36884cb0d9902c6140891900f20dcc47889e313f210742278443089618d42268a1d137602b42f5834f16720fbc3fa8a29101a227c1a3852f0346160c4c185890a7a1c6c0a0857708aa1754263855d0b9624e408b801f016105ee01289cf076205ea0d1c9570e4a194c2c089ea83372ce40dc89bb0696100422182571bb62fd20bdc0a912e6000c012817b12ae26941a681b9004a05ec4ab819b019701e43fa8a53000600944e781bb037e26ec59e80a912e60fbc3fd8ad10efa20341a6821911e2278c4fc81d90586016c21a872d04b60c6c1e982a30552032c0d181f1178a13ec2e6893902de28cc3b28a8d10fa311c00083270d12195414941f180a608bc34041d9943a05d427f805517ea366c02983dd03ca081c15f41bf8802095c6fb81de83770d340548973043200944e7800300f223c44fc865304c606ec1468327063e06e43fa8a2914a6296444f8b310736358c0d2877511761d84161873d13763084093825683771f5c51481b994ea0fec6c441b78c0e0aaa0bdc3bb139d04de3278abd143103b65fa80db8236036a009c6830d26004c50c40db86861a3c11786cc816308b41c240a9804a2ad44e74025800600942d6895708d60dcc05880a912e603b450e84ab0e6a2fd42e5841b07b609a2054c957016211ac06d89bb015228740ba80a481b714745fa40a98e6e02a46c440b191e2278c4fc80db0ebe02c46b140db826e28742dd8bf50d66036c38a8d9b0c820cfc29786d081b72fd409b8d851376036c4d2865b05c2200c3f98a2914321de40a2c6071a0104de329846b06e625cc1fa8325043203b450e85cb0e6a2fd420d86b3026e26945df82630fb504de38a8d9e81db0864192846b00f21cdc3af8043123230e46c44025800600946c480ed08d60dcc0c08137083634a209bc13717ea11ac03c80430d1e1acc334859b00de1b3403d863d0dda1bbc0bd868118060af431d413781da25cc2358079123203a409b8a1d02462864113864f06ae1fec5148a43113e1d343928683130619a43898bf5027b1acc03d4137923203a407689730ebe046450c81238d2e2af45fa411980f2193c55f835681db387c2e5893906761a7c4dd80a917ea1acc33486cc818317e403c8721113a22a452c88271502002c44d84211b0e11e2054c46b00f22874021875f18d22462012c00301b611ac00180c10d3e01b450e80a900f2010c48c88f113c627e40128d88818311ac2d680a90b5a25cc1fa846b00f223c44f189f90b9624e40368a1d0086009448c40a980f22fd425f8983008601b60ba81ae8017108c0e3847a8007000c4e7800b12ae04dc054806d01822e843418a0900f2009c50e869f0d2e25cc50c8119044e26ec076864f0956)) (q (ReplayFast.packedGroup 6 0x1b94051402780fe17e44fe80790d2e009c4a786530152271c12b89b30106000c01989110c0603ca041c8a915022ce41a2896a804f01fc2fc802713f901fe03c808313fa193c0518a59113a1c8403c808313fa193c0518a59113a03144e3875f0e4a000c501807f01da03ce2e089f081db00842c2891113ea0f94305407f9406170403f89f10b0a27d2062c0c5156a25aa062c08313fa193c03c80a310e62aec43c8a81044e0acc3a686191365020e041894f004f000c06289110cca1674013806f0a56136c02280ed140603cc1dd89c681e727c40fa83f70b8e24c2076c52b011e182c03f40dd8ebe10ac15d40c58006052c332837301ba16fc06240dd8cca27c401089c701970d0c58d40c5896211bc2cb8ac1008a14f42e183c8810701e41b986530146296444e87250b06020c48886030b12000c4f889f50cc612c42e1853d15820f32041c6970067194c03c87250b0602a44e38281018a27c404180450065020e29e8a870cc6020c0c340c58b06161400189f503d214ac3318add0bea178430640a98ca601e40628d630152227452c80a2818b11ac3af80031406171c2e0893113e200844d7891113ea23840d840a98dce17dc6b188a9150203944b5869b01522444010862513e102a63738d6311522a04072896b00f2146c44e86df0a3222c43a28a0300061a6c295859d0cc61b5419886270c16178c2fa40a38a2e146c31940358b9624fa019c6630962189426c80351b7e00cc041c4b10b361812032c34d00f21c84129836f113a22a4529882700ca0e62036ccbd0522017c3b84027896201bc07984710466090c022863b0a7a03fc2ae4013802a0144144400580a21be2001c003131a004c4e7840d1c36004c4e78003131a009c4b9800507522692013c40d15f5001600289570e06004c4e78083004e194c131806d0e4a227444f8a5315760b0c4dd82570d061a5c0438a18804f020c0028939004e2824001898d0026273c6d989eb0146284458380eb076e2462051c55f12ae1c0c1c78939141223c44f189f90b4a028c50c89eb0b06165410e872512322274454889f01d6294c3c087dd147a2aec2a88777195e07146f78c7f19e61104250831f19a901b600989cf004e28240368be68147115409a80c917921682041c00512ae004c4e78027000626342068a1d0e6a2a6c6fb86831432077c0518c4114b62e843548bee80db000c1db898c804f000c4c68013139e1034098401d84ee0e2a009c003131a34bc00e8a1d0dfa009c504801314322fd4012c6930c0e189200ec003131a009400e84050261007601280131432007438a8003131a0d7c098869717ea06d42ac892e803b007448c89bb004a004c50c800512ae26942628083112d00760128131002628640128003131a031420b8939015201b400e40c58006263412584b7158a2fd2054c025000626340098a19000a0d9429f80a900a205d437c40a9818a052c4dd8957064a23c44f18653075a2694170835504c6225c4338b31039e201c3be8cbb193a1d8c3c28060804b004c50c800512ae0c94001898d1412008448c80a9134a1c0c0658653004a26ec1708355112e219c59881c300ae1a5c5298735113a0e241c387250cc618a42c18ba1047e12d40b2813b0039009605489a5000a255c06587031412008448c80131432000c4c68361080a037407686070c12040400e80fd071a082c2fe85830e260094309410182160572076c71300062634202836118e238e42a1826f071a0a64083810b02fe007415e84ad17890376001898d080a0d8400289570196194c05489a50e0628245088ba10bfa082c1c680dd160d035e34b83e28197004c2628a18815328240108919000609e2036c2370c12383a021cac70e49004e001898d0026269402183ad1231010e00989a5008601b449c83f90e2a000c4c6835f000a255c192802118ae28240548477083a1d5c3598bf4815300144ab821d10462aec001898d17ea16ec3598d9b0b1e14f425f81170df22c340818d4e80db000c4c683ad0201010e00289570caa11ac50e875f0dfa035c3908027123222a450488270b9624e462b8e2c802711ac381806d12720fe40098a1d0086009c48c8a0918ae04f2009c06d0006263400989bb080a00144ab821d064a1fac5c58003131a10146fb8131014705d42e785a9013301543aa406d8006263400989bb080a00144ab821d064a1fac5c58003131a004c4dd840508d61c0c002838f00da010c30882c706c2041c1c68a4f02ea09fc2e58b6b0e6a116c13e84ea80db11ac1e04013802624640108a0900da020e2e58c5680db004c48c8021141200144ab86550196157c1928355043a107c04183eb071e04f422a8a1d007b03242614013800a255c1928355043a107c04183eb078a1c0c1c7865508d6000c4c688f113c627e40218175095601542478a3908c61d54179831104d2009420b893900da0e6408e80990e4a160c009805705261f543eb87d9101a2b0c55d8825007902661f5821d064a2274454889f101a209c3f68abb007901b61f5821d064a200c5298ac30f8e2aec410803d85b233cc23b81c7039e2a34398816f07a500960988b6b1bee16a42e74013882e07bc1c48164800b000c4c683b90026273c48c80211412000c4c680051432090401e40059232000c4c683ab134a0014508812913061c0c00989cf0042) (ReplayFast.packedGroup 6 0x136a17cc15d0d950bbe0b3800285db254c174c34301950b9e34e82e18d1e0b02065c66901950b66346869911310b2e0ae80c901620536079812302990b26140864d0ca60bbc0288b6102ba02c4160c0f311310af60ae80c9030e09dc2938032857712c4560878a8573194c2b5872485630a64155c07f141d0a6601089d505322ad44bc42998042275414c8993028710340a142a981e6063a14cc58b01e20a64078821900f2162c26742998c9a194c32a8a210d2e2a6c02883e703dd02161178084813305d404c41ef8c42188c24f820b17ee155a032c065131207bc4a140658482091c4a3895312820fac0fa4027804e0192036c02700d9030601380c0852b009c17c4213804e084a143c027050d067e013819e800f009c003428b804e28ca0efc02703bd05c601381708343009c0d04047804e011a13fc0270fdd09f60138e2684f3009c71b426f804e36f2121c0271a5508fe0138796847b009c6524235804e2a32119c027095108c601384e6844b009c3b64205804e1dd20ffc0270f2507ee013878e83e3009c3b84039804e00e2031c02700c507be0fa823d155107ae0788b110c0507a661588ff01e224d20f3c5851315078e1bc8381069e078a0f2c6fd16ca2a620f1c9b701ee24a20e2c935187623fa0a6cc3d0032006c00884f281bb006c4b640d182ce1352054c9030042259204bc7130262066c2bb4095837202aa048c167038a000a033c13b0eb500ce13b818709a5009e01389c7006601fc033868f0e6a0f9c06e8a0300d71c4c0988cea80cf048c0f2402780ce009c4c2840d1ad2079a019c06713ea1c2c013898509ca138c26f8097012a024428c8517006601ac4e380a91222162403f89f11a6e213444e86030c9e36cc66340a980ce009c4c2806b076e271a035c0670e16146428b807f13e2008429a85851222159c426889d02ba1c940c2800301e606ec06840338066280c4fa806b138e1d7c0548d2903c627c2054c3e700fe0372035c06713ea1c2c0138985076e0ed41d48911129e26742c48263015100ce09b813b00ce27d4068806b006622740a640338e16146428b803280d71614035414d80ce1c2c39240d180ce1934329864f129e049c31e80cb82ba1b52046c4050e69019e27284e309be025c04a80910196271c06881e9130a019c03585470042078c488814d026a09dc2ca801d0746023407086110b4a049c2d9408d83d2261406589c700d6008448884e50122025c04a84df09c603440f1814d0b2a04d413b83a3140607ac663801501da0e7404641eb8196271c06881e9130a019c4a7806b004224442728091012e025426f84e303c6053450181eb133a04d432a822104a60fd44b5869f014907ae2ca82771a7a14020f4c1eb019207a20f5c0cb138e034409a89f503c601aa0f4c1e900d6032c4e380d109ca138c26f8097012a02442a3802101c2078c48880511c1e128c0a68237003a191a0f4c0cb138e01fc4f880211222061406589c700fe27c401089111406034427284e309be025c04a809103d207ac1b28363107601a40f1814d04ee15dc1ce84d90bca12bc04641eb940601fc4f881e90b4607aa0f6c4db09b2140c00841eb9406032c02a807b0d3a1d5409b808c83d3032c4e380d109ca138c26f8097012a024437981e3029a09dc28041e38a32145c0fd40cb8196261420681e303cf37dc0f2c0f30119078e0658985081a35a2067c1310ea9001e00380ce83bf1c346a841dd8e5a0a520b8c32302e1002e1f6800a803b165400e41db8e120c4a0ecc70908e905561fa8154813f027c11241d780fe2eda001c5f50005071e0f38002838b07ac00141bf83ae000a0ddc1db000506e60ee8002836b16e400141b18b6a000a0d5c1e90005068e2c680028337164c00141878b22000a0c2c59d000505de2f9800282cf14b4001415d8a56000a0a0c5f1000504f62f080028277178c00141378bba000a098c5df0005048e2e28002822f078c00141138b8e000a088c5ef0005041e2cc80028207165c00140ff8a1e3482065c0c901950346001875f140614c4068868f0d3a0232065c027000614ac05885b70b8a0232058c22f15bd01ae03f89f080cf009c03580ed00ce032c05889f101e6023434983e304161fdc1dd891081e716dc00140ed8d46100a058c05102360c042588a610b9216ec11980b1003220ea033c9c70006009c03585b112d60fd40338a030b8203760fa89f080cf01ac01385b112d60fd4065811b0b8a17044f88021122216dc2e38931171e16144fa827700ce2fb41ce8af88197009c03580030196271c3af8a030d2e14c2065c0030236032a046c01b0032004441d406b8006009c08d85190a2e01e407680f301fe271c3af8a3b113a213445880dd18f22674370872d019a05dc2b389b313ea0d9c13b85910136115c57e808d00a620ec035864481ff03cc076851900f20eec48883af133a03fc1a685910b2e27d44f8812901e233f429a841d086a15a44d981c3080204061a1848a81ff009c08d852b06860bea079c0f3077603fa079c9110b1603ca07fc9c701da052c1ff409b826a09dc04d40ed8b8227c45018027023603b44e380211222167403785311a1a1a3c2db869d00223642076ca03004e119a062ca6518ca3082054c5190a36145c09481850ad9028e20e8083888e000a03fc5c1000500ce4268a590ace)))) (q (q (q (ReplayFast.packedGroup 6 0x10424f81bf00921552102c20b0442288409180f303f709040c741d5838201e439281d504420864510897915ae01fc5da83e7141e03dc3ff41d5838201e439288a9150207520cfcbbd0555005600a8a2108d6067c514822103ab01fc5078bbd1769067e00a8a2104420704158891f00f21f5c44f819f0e4907063298655002a2882063c1c11452227c03c80c70e4907064fb893f02cf320c15540c7871e0ac448f846b0fae070400a8a210442031c0b383f7006a283a0e0c7d71006098c1398be1138211cc1468221043228847218978818f26ac6ac87f50ff6294c3be80c70382098c3298be108e60a320e0c9ab1ab21fec3be846b0562247c00a8a210caa2f540cfc2ab02cf160c2c28a1702ba032409a8277074612fc01984db031e015c2858a690525005600a808101e6059c0c740c7935601e414080c704a6356432986551452288444f80510e461a5c2d28625142e161450740c793560d3403c89ed11f6082c1108219144225e434d819f1baa0f8c13186531ac60dbc44e80c71001067e1108a21043225e434d820b135623ec1f182630ca6358c52e88a90852109c41387dd03e2334c1958a6b0902067c14841bf86d20dac42a40a58d0601944c489a11ade0314336865100ca262411089a104c60d34507857d11d2031453287f30d521fd43fd841d060e10bc529877d0d5e281c1cd8b29160a223409780b50409002e00580a4836b1924454416782ba02c2005c00b00ca11ac17081478226106a0a2c22715e903063ab81670c59002e34f800b0676032a005c00b0ebe283c032846b03ae0604060869706021cd430386b308361a0416f8e0e818326dc005875f12a6194c507806513120fa41a78a0b044234cc0c985f916d22d243fa868314a609cc4d08715018225bc0ae830101c71acc675813b05fd03060328989136e34cc3fd877d093e160c19281f300ae0cc402280b782ba1352005c065131226dc1a7800b016e358c4548a8101ca34cc5a18a0a816f002c4db80651312254c05b8a0b00f2193c39088a915020acc5d840b7926a02dc06581b505b1009e20f8026816f0cec4b7831d00ca26241f4807911d2276c05b858304261c8c48a88a9104e1f241d989a0816f0cec4b7863d066a0c74032898911d2276c0608915016e084a060c3e903aa01bc1d989a1083e1f24410882314a628a445587c1170d02de48a858902ba06fc1908a06801701944c489b708d601e40c0800b1046209451488a10ef22e1c3908d630e46082c615864d0c9e254c2c18a0b016e0cec12440b780de01944c483e901820a841d982591342107c16d400b80ca26244db8079016e28a444f87211ac61c8c32789530b06282c071831d00160ca44b7869b0195038e032898907d211e4240815d084a070c0608003141e04ec31e400b92a626dc005818100ca26241f4846b11d20c74060847b084209fc16382488183070c0ae80cb000616a416c40b780ca262400583e9069e23a44ed8779170e00a407181c108f211ec0e180b70306030450782c90e5a0f4c3e388b51b2e09bc0a3827e8183276c474806513120304505831d170e30ac0a2865312a605740c280cb000604dc16c4145970e038c61583e9069e01e447489db0e42009c44e89a1101a051417a83ce81830fa432780c0838301944c48b8701c630ac00583e9069e107c21089a1028a29ac0e0414591d2276c0fd8a550381023e51b815a80cb023c34b81231b62023c0328a0f01fe268438a873501e6226430386b30d020ddc14b875681ff0c4c4e582cb011e36c44b780ff122a34ec4db83b912a60c94329826304e6201c3be80f302460a340a288988483181c70740ff8626272c165808f1b6225bc34b8735082e023449a89b7039a225c4a982410cca21c407f82c0812b061c04a4065811e36cc04783731396198c18882e700ca21c40a642e793960c444db84250e5a023c33182e70ebe0b2c3828db112de326441088b10e8e1aa417c4311811a0b9e34b808e8597023c34b8db305ce0b2c50742e780aa119400a8cfb0981019e306848500cd023e18a808f014b11ac1658a0f02ea026409b80fb0149023e6d8896f05ce0c4c4e58325011e2454505821d0c9e17e437f815d0622283c1988a07008a16242fe872513420c7c38a811106450cc60988713064733ac180c0f3060106e60dc8321827a000a04ac15d02620244228809500050b9e4a9832105ce032a190c32112a6023c48a8a0b0c9e1bfc6d8896f063a18f41a189cb06460cc40ae813b05c210144db833f0e4a22a4413847715d6107465f89a0867f160c2c48003140e02fc0414331839a075a191c3f9176d0c864a98a0f06220ed44e54311811e2454505864f0dfe1d7c39088a9104e0c44170408f829636c44b7815d0626272c0708a0f0642070c0dd81c701561aec047895305c210144db889713421c543168756811f19a4047432182960c4c4e580e1141e05740c280030262011409d85a91416193c6d8896f024603ec44c86b3164a1b443348953047221ac26a849f075a1ee44d0423986160c2411c86be863f22a444f87dd15763444149431593960c4e20682e08623105c202893510da26da187c16b02de0a2a182c46102761d62181c1310aed0c06091889885ff189c36840fb8d3a03ea164c2c90ebe1bf447489db131209e46bf42e18e6a37dc17042fb82ba) (ReplayFast.packedGroup 6 0xa054c0a112c2107c1aa81831042294c59889410e06209445083c508d61c84327802592ea009454d896f01520ee40a3418383060c741e280f3024601fc0898c3112de30740fa89791c921acc0ae86d084a7008407041838142258420f82530ebe25e403f825507ce11dc1f3896f0142258420f8355078a11ac38180f302461ccc0898c310406248c20d806b0d6625c42c2826d19d61d6c376868105460a5c1bb897502722c1c3928183113a20340ec426d824603cc61880a112c21c0c0a08adf0c9a19a43928b67128109560798e490e69094e0508961078a1f24124c1131839068e3278d5d161900a638981a28047008c014828e848f0d6414f40c38e06194c06181d18e06194c54141958c1a122a050c19501422e9c39a40a1848202841d4895f0762240c0788079075e2504123897517c613820cac0a1090e06544bc824907ce090405083a912be0ec448188a91502329c0e8424981420ea44af80790762240c1d789410482180c32a865312ea0574288419581420f9c12083a912be0ec448180f100f20ebc4a082470e6e10044b18ca71452227c0ca82b9049e014434b809a848f090412980a0832b1c940ca89410caa194c06b897483a310044b14195875e02861208965014209543af80150e2a03cc0918c3119d60744098858512e1028603f896f0492240c050897512ca09543318ba71536042c1f389790e2a01ec3598195171e248c2e685bd186106562c1858501fa25c2050c255048e259403c86550e4222a4540889f15760884464826d04e20954123896500f2195439088a9150234cc4b1889f1576088430889671192151c5de80e1124625e438a81951aae30641bc84a50942239c43f868b0cd631d46cf80a111b9065638a83e711ba367c35980a181420652138c255048e259403c86550e4222a4540889f15760884464802104db00ac1b9866f0179091e12383b3128100ae1bc8d7d18320d441a9802b1c5d098609b8e4884ab095412040258b7617240128c3080c7046c031425592be0eb405441d192ca13dc03c83730ebe005408987151c92248c05e86b301ee1ffc0e8807a84a7162c1d889028497104439a85bd04950946079824b8d262182124c14b048f02a4120c07f12dd080e39a820301e6048c61842078c222c6414a42038e6613dc0ba855304aa0f743aa8297040e005c1b682030a5215bc03f8544846f057400141a383462a2a112c045044719a410940b7961a127c05b421380de061417d41ef82de05a411a41d9879e1b8c1ea41c7931207d44c941bb88d224a20bec1c7037602aa087c53f0935042e010854701c207d430883e707ea32a439a40fd8262190407cc1c705dd02ce5298be0813701e40f7864d1819009e1f4802680c70644138809a805b03e4492801f11fe04a43f488a90f02227452988ab087a10ec540889f147a21241a6858902521c0c29a8b4b01e22c3c0ad8159005a2354059806281f3007c47f81290fd22274529805b12521014109401f81f2249400f83b91241007e111892b0fd222a4413889d11622034529842b0ebe03e4492814b0e060a042b280fd105a007c0878923193224a41b0810b02fa005c100823702fe16ec070410b8296092c085417d89e609440be8611024e1cd2087c14b048e042e03f80e0803f10ac41688c1125a042c1c6834b06c20d941cc8397125213cc097812d04be096c3968b4103b2076c00f85d30ed630d41ec410b86c62c741c6892307ce380a07ec14b0216043c07e885f01c208dc06b422381f206861db892481f303e4490814b07761fa44548a81104e2274458880d14a60d341b988c10e0624ac3af842b1a2604bc1128223192e24a40ee81a08447390c11142259182248c05e827c844724ec0aa8e1f124506860d081d881f31fa444e8a530446228c12d8be1109214d42c287e9113e28f444e884d118224b4381812301e601f42a7893301f2127c33584a3127612841434223885610d44958929042b1004109c12301e635a449942058802095c5ee812683c325246d9895883ab101420689ac839f04a409281f1007220c418b41bf9a06299c1cb812104b61d9a0dec0f5094a2e6c71f41898446312a0b6c0791709045e13b8a16818f2d74390409f85560ee448f8021076a2752024c66902ba1372020c6870d0a0854145402b805a00ac1c04015802a2574020804914421a5c3328735024601fc5da80f307ce283c07b818f0113181c0f74049808200544ae807f141e008448f8185141e18440ae866900de2b9c26e8979093e089c0248003024603cc5bb84b90c7a00fc0de8164809301e40dd809f022e18f4055893f0da603dc136864f0eed010600a895d009228840208227065d01262c1801512ba199409180f3031e21c40ae829b16ed010638f8583002a257403f8a0f0042161448f8a1702ba19a40378ae709ba136c4bc849f04ee0fd42fc8089076626aa00ac2ab002a010451081d5040a160c0e0858502ba17e4158807913da23ec0918bb501e60fdc07b8bbd031e1fd43fe87fb0cd629640f0877d14861d345868e3f093e13f4024868b064a0a34149826104ba015c26a84bb0c661abc44388850f12291c112806102da073c0c4404993da23ec43f887d189a20a46a34041840a070406389ab024601fc5da80f3141e26bc07b818f177a285c30387fd0e36198c7078a631582)) (q (ReplayFast.packedGroup 6 0x1fec14fc77d02a10a4630386b30d0234ec4a88377057e0a5c184875b028237a2062c3e71842031443c898b101628c420289cd04e626e2144c6830d2e1a7c0ed8a12850f01944c4415382a62a6a142c2210047008c14a427d8392194c6b0824194b209020e4c6530e06294c44e872082a70f9c2078a75004901c620283611bee1cd45ee8ddb10ad00a63298263022a00a40388152831300846f8855101d6324c4924153805203fc131865302a31a5c331815d0d96048c07986d50d8a1bb40e440ff8ca61c0c51640718b1601fc0a88a9b01fe1f5c0eb83e700e226220a8c58b0d2e198c0ae86d50d960c0433d86c48053045413186530e0600a43ea889d0c0606242c48205184221e4405807f00ca276c4c4815302da05446e3420580fe282a014c11504c6194c381838f14a629646b08a77184218e408e81290976284c10280211bae00a45054205822a296461082630ca6294c6b0841d03a20a041c789d104fa0b0c4de820506e60efa0c4c6530e061c920a9c1891bfe013425e882f1a061d9c1cd821102a60a3a13ec2630ca61c0c37385f91442274413e889d14a60ad41cd841d0252020c509427d8e4a162404a8a12848f091c68b41798d4e103c19e8178823f105401241158182247c08a890b023e1a3c13e8a31120909f60ae811f04fa09fe06480b084fb044c47f807f1856030448f86fd122a057408f868f022a242c13e89010ca626bc48b873504ae12241f38909004a061c59a872d069e0adc10c81b90fea183436a8663123617e416285490d8d09f608f868f0182247c08a82e91215030613e811f00d61acc347864d0192198c334857b008a246c2fc80c112162c2c51883be818301fc08f86b30d1e0574368831d12021cdc142890704fe1c540608ceb004a044410e831e850b01fc0ae82850a721bfc39b827f113a294c13e873507ce198c334891b12022f541398905080a2422142c285122909fe48a891f04fe19343928285981e01ac08f427f923e09f60ae8b25023f03cc091811e822b01fc08a41d98862294c40688a305fa0762138c6ff0f6109260ae8248840b263c1b0820480a3098c326865500a209360ae8123016203b60798856810b0a64507405184c6014412c864d05120a040e084a3096a03b434b80d702ba021407986d5029a006c19e8db30499056e094858702b502160ae808484c3008448d419183221272128c9170042281a125c123022624ca124c17d0005090644e8b82847b0d5421a831a8477162c03f898884272a143a742038e1210f411e82431a91038e66d897c81831acc06080e283f31a3c70841f181e630fa071c69101c503e607c875883cb0c2c3ab41dd8eba07c20edca5b0049034e3298b68813b198c0c28a9b02ba01fc36a86cb022603cc091830d187a05f443886b30162181c00182e3013a0d240558213027a011204ec663013a0b542f6823b0ae615d42b781650df20e1c0698bca8067057401941bf82ba187c3a6849f0067032401941af881e009203dc7150e26268a02ac48f02ea0154366860d00f5060e247817500aa046c0d783330d9905fe32981e482730fcc3968c5f045a0c3a050c07f13961044170408f8dee15042a18a0102fd0096012808987ce0952012c02512ca01fc4b780890b0a25c42c1815d03721834044858301422584047895f027225040ae812301e630c47248b770da20f1c33186a9018a25d209cc02512ca01fc4b780890b1604e2044c0a112c2023c4af802501122f544a087df04da032a044c0a112c2023c4af807f12de00944b289750112060c454408992ea02844b0808f12be01fc4b7802512ca1c0c392864d0496048c0798ca9124630c407b808883072a041258a25124504e61dd8902811f01fc0ed802512ca10340ee8975014225844b78139011e04a40c1408f804a259420681dd12ea1cd434181f91282195405089610e06180c44f8abb1946162c66f8a3d11521e0444e8a530272259c464808f083a143c08980f31bde30c449187670aa603ac657823d12f1023e32a8703037e0e641ca87cb069615fc12f820b050a023a0fcc025076a259209cc02512ca04e41da894083bb094439a41398142258438186530c0622a43ee889d14b22134529889f0b16259c4648cdf184204e43548129112a14542e8841d0e861d6c4bc41db804a25941db890283070af44b841398caa1c0c1318c21185a37fc25e882f037e1d9c681830704220e6c0af81ce821313dc72440f981f218aa05ec4290731009601283730482151c010813901c225e44ba8183014225840ae811301e6248c05e8e4901ee14e43278108804b00944b18b8d04a904e6012896303b600944b182410142258454d810b18ea25e409c8c8283b72e3454d4183848200944b1875f12f202844b08113124609541f38b8d144a04e607b87fd14c604e20a3c6b30d020f6c3ab413981e6048c03e8c3100d625c2012c02501530f141244025804a02844b08183083e0d54381882114a60e5c12c8825114222c4406846b0152051c4bc809904c204e20a3c35503b6077418d867303f20ab209cc0a112c2004c02a897502722e0a054c75f12f2026409b8e4904050096050896103062094450882114a6107c1aa83c508d61c0c598894101521d7c4bc80250c9e1c940a3826d81e639220a3c58300fe25bc2c289710262020c0ae80cb017e) (ReplayFast.packedGroup 6 0x1c944ae88a9113e08845408abb005500d60d8803503ee2884081815d03e201e402284d3093e0dc40d18221044e2574084805380da032a01aca1703e202a4259837100a626ac01a810480a708bc02980cd0c7e0f7c08786f8815307dc510810302ba07c426e8057040e00d45b68227015204240c7403581d200d2103c15d0f1608bc36541f78cc60aea0f8c58b055504be02b81f2817b04bc05e41e784ca09744a240a5850e26841a680a5032507762dd85c90391074609b88508393006c0e4403f8ab600fc69c41cf81e630f20d6c1ad141503be25280ef16a5072600c80110bd106b613089d0835303cc0d3c12310a100961a2802482f305e401241a5858e081a0cbc2ff0049065670f802481bb0b1c06e417d891200920b1c2c702c505c6163829682d70b1c13a4169956a00920b0ce430049057e2d8802482a70b1c6274125858e307208ecae7004903fe16e802481170b1c04540f9858e0d22071c2c7057d0366163824e819f0bc401240c5858e28fa054c6a10049028e204802480db0cec012405f8e26033a02ec05f196500e638182630ca6180c44e8a5311521f7452c884d003e162c01c828f02be33b402e81cf0a2a0e6c68180a28073098c6ff821b041a1d9c4178039056a0e5431b8129097900e610682631bfe086c3b3830701460e6c0928039064e01b2051c307103620bc01086e706aa18dc25e88950e8606a421f408d80f22b4c51586028107151454b40718352069a026c34d00f222745298b2d11521f745408263050a2dd201bc99707662522014c8ff025224da00fc029003e066c026813101061c4c3aa831902fa000c282841d04c6194c38181610a0a04c438985151c8e047401b8152809b008c06c804d011a02a413e8071085627440ea80a281531d7c0ea8d6902990236026802313820314046404d81b2008c1aa80f904fa2cc440188070f8e1efc0e88c210dbe01341e883e701fe275407180a881ff1d7c4e880a39b4e0532026c35501b203e459888070efa09f413186530bf201343af815113a101362fc86df06aa036407c8b31100e1df440187c70ca63424026802313aa038c01283eb176a028c1e940f9883e06b2051c5f901b2008c00f855f0ca61c0c1e5827d01460094071875f12a22742071c9511441028e1aa83cb1662201445b816f02d205ac2ff8601092a1b7c13182a50146175c3a789d5112e05c41378c9d148d036601183b70051028e42d885d148e07fc1938c9c8047008c014801f03361c0c0518c2100e221e443a880b116e03644c9875f153225fc4be81ab0802057400181b90ba21834245841d032e1d3a06cc0a3184221e440580230052007c0cd8713026203644bf827301f225f2051c02304c6194c4c780a3053e201a051c023014625fc00f80d913262a644be8cad04ad0366041841d0892038a051c023003e028c13e841d08563162051c75f132601ac09181f0804700a400f819b04c6194c381834d01fe008c06c81950ebe0054389813100d6028c40387bf0c7212ec1d18da50246101a051c0a31661008e1a680290296194c381838f184221e44058ccb0045065601480d913a21a5c04e40d9832a036401481ab003e066c11b87030ca6098c0d288070f7e18e402681d10dbe201445b80290356007c2e8813d0e9e183420e843b087a072424541a5805206ac1a6801f0336098c381838f19960e6c59881a5083a10ec0e4848b0c1a0cdc0edc13d0491072600f855f04c6194c38183e7081e009410c8bbf0fea1fec52c877d0c720a3414780b503b9065601481ab069a007c0cd82630e061c4c09880030a0a06546e78b30832b04c4389865302c3201c3df8639097636945e4815380d6101a06cc0290356007c0cd8a21046e0d3400f813d0c1a03644018a2902a503664f688fb005206ac1a6801f0abe052c13186530e062cc420e848b07ce0a8c1a680d9041e0de207fc34d0052007c0cd855f0296098c3298703071e072413e8b831996107444e88a914b222c4540816103a2319c36f86010ba204c409e80d90e8a0f9c6d789d50356065206cc34d06f2290410f82468187057433186d48047098c610822110f22a0440587dd00462dd2038c6530482308200fc0710186007c131875f03920a7200fc01f0512273403f8113140e24dc07b825713722a641f881f6803f05740148185069a011413186530e06007c06c8807114a05b45f087250e42158439d85850dd6272c2fc8e1481b3098c3be87bf02a230844e8401f82ba00a40c286530e0606ac001807f022603cc2e8801f135e03ec12b89b7153210d43968212818701c413186530e0603642fc8c21018621e452c880b113a0b0c390875f00fe0a1c2c28289139a095c4dc40d98052036434b807f0e6a0a1c1f381f50d2e01fc143802904c6194c0a8809d01fe10340f340d98296263c03f80e1076e2742038c071142e098c329807f141e0ab42c282b11441031634186970d3e076c5104071818a01c434f80250d06296c079812680e301fc1568071056e0c040ae80d8856f098c3298585056303fc0a8407180fe194c3818a0b0b0a1c9444e8a5314b2358420e82b1131e28c403889d104e626f2158c113135e24ea156c38f0bf2308406188730b0a2aec14380a518c10316144873500fe281c14482630ca60f9c0628a130226048c079893718360a444c58a250547))) (q (q (ReplayFast.packedGroup 6 0x12bc0798010802700ac48f4005800a075a004c11b00de018c00e863a800b007c00487e90026249c066836700522494016892b08020ebc24883b1140223fc002858b01e222b4264402d8012004c493801f005a24fc22c84aa805b00a408589248053004c49380890026013449340138fd2227c55d8009003e151c00980470c221954025802d126e00a449f8253125610040478051124a38e439a81950bee3172028c01f0a8e011c3088029127e094c495802d0012004c32a87030fd2227c55d88a90fba1fb4540889d1162294c1e2892d11820d345328b750ae2088407880e700a210ec21e805902da080c12d8a470fc220641fe8cf3064e0abc0f980af0c320b5a02cc221072604cc582828d0f3e02d40ff4051914622ac12d825f148e1dbc40c88870f3e0ff40998cf300e21ab43a786df0e56316c01ec687051500b600f801305021c0c1c787e9113a21342c28535005a24fc04c85d10ace12ec01e404b82ea04d449f802d126d011e49d802900260a041c7801f127e00b42d28936805300240ca801f02ea004c3f488a9150200240148925080a012a014c34d177e03941f3892b0892058a009c7e911522a0400f89210026008447f83b9124a0d34014893b02be0fd41bc820b163e0f0a014c0130042248447f83b9124a1fa44548a81003e151c308815504a624fc13681828027248449583bb124224ac00480df124a004c1a684010fd222a43c08a81078a151c49688c111fe07142c580f106fa2a6c1a1848b1276070c113815907fa048422e4013869a002420087e911522a0444e8a53003e107422288a306820964009837d04162a6c08d893b0542089c05c826d019d004e07883bb11fd002601483e70a8e00244928c9303ea24fc01088ff11661034494801f0fd222744548a53104e1f7402c89270e06107c1aa839707320964255848f0026118c49d82f3077224841928051043a2bac149819d008d01660148009124a324c026c021075a23fa004c929003e002449d804d12561fa44548a810ef2082c06b404d92520d3c01483e70a8e06bc3f4806d1152249c5408bbf009a0712004c029125200240d781b50fd10026494834f07ce007c49688c11256008447f87e9113a22a45408d330ae21de45af8921042e035400487af0fa201641d9892680b32034529834f00f2107c1cb826b0126076417e81730e620f42014c029125624a402c893f04aa02a449380d1124a36cc49d86fd125a1fa444e88a9113e294c3ee805b0586037c07483b711fd03a610e86550b1610cc090805d19be090a06fc3b5124103461aa8435003e24b446083ef0fd222744548a53101a2a04161823d045a29d40958b5f054a323c26640a984aa24a4054806d124902a60148089875224aa02cc01f009500a600f8547005207d449f804b81321cd46fb85a9050500a60928254803f00a4495802111fe007c02c804b0772325a025c059003e00a4495802111fe0ee4025819480b3007c014892b004223fc02c8927011223fc0ca83ad009502261d68c9680b300a449589210fd222745298273125201645f080a912490166014892b0fd2227452982731252098c45487dd0ca6007c1f3846d051a2a6c49d821d0329007e00f80291256151c0fa893f004223fc0798123126601ac112401f805224ac2a381f5127e02243f4889d14a624843298273003e24a4354805f126e1614054892515ea01640b088ac8153101439a80f30d1e092a044c7e9113e28f449380291256151c0fa893f010a008447f818501fa24dc02285850a6a0224055886b18220342044c71508be1afc3ac81370495021638a830480db0fbc1a785470fd222a454081c5166a074a014c085124a01b44948029004a0fbc1a785470fd222a454081c5166a0132042cdb3005101b60148611163e095a014c215005224841d780290fd222a4540893b124224a4036826d05660ed4492406d8052249c3f488a9150224ec02688ff125228c4492899f05660222026c3bb124100a601485830b16161447f89370762057407989270372092c00f860d0d1e2dba014c9291276193c37f806d127e02144938263003e0d543f486a9113a294c598839b083a10bc49b8029025201340d04085925202144e2849302f216a4499406d925224ec32786ff02fe249c0368085006a0ec44928115069e07aa042c93b00da0ea4492834f07de2da2036c22107522492003c5f9113e2aec71f8a3d113a29644528cf118ee328c1ad825d042214dc5a984fd03fa001c3458231110100d6136811f0e6900ae0158113127e07344ea807f141e0a644ae8343006a288434b80c2806b01fc507829912ba027c4c980790b1600ac089893f039a27540e581c313da00d41d78101135610741a680f30246190c0c780db0c9e2d940ef403580fe283c14c895d0056044c49f81cd13aa0d0c39980ca805701fc0158993013e02144ae402b80560f9c089893f07f60952015c02b141e00d414c895c806b00ac507802113aa07c403c8035144202a4514889f0e4a193c15e83af00da285a054ca210cd205745918227023901b613d89aa806b00ac507802113aa0d0c34b80ca8057151c0f8807913da23ec0ae81f7144202a401a855f02f6193c2fc8725113a22a444f8a5915022aec06f802b0442085c115822712ba1d9c036882f097a18cc35486d2815301e447d864d0cd2) (ReplayFast.packedGroup 6 0x7464d86bb03ca1b4200ec01502820034007807f01e622640988c1b0b0a04ec0088019003613d461e871502ea1d4462a86d10d96065c31e88510cc617f410e8856802b0034079800f00fe226461e80170132092c00a87150e261cd462a801f07ce161429a804f187e00d420287e5083e0d540ae80370006070c52b4015801a03cc61e81c9002e1d5435d8248801f0034007801d002a00bc136869d0d06310400680f3006f006c00880190392214424c8222802b1a74006807f01e60c0400d80110032161400a871310ed00be34e8697001a03b2013c6ff1abd007634e800d013204dc00d80110032127424c8500802f00340078017003900864d78c3e803b003400e81070601007600681dd0601005e01081850229003e09181ce801b1acc347800d0eaa1d6c39a86ed0e2a36ec34083db001e05dc59286d100ce03fc51c866901f1003e359800d0eb6003c0488452801f1a3c359800d0eaa1d6c39a86ed0d020f6c6dd8715021a08da005c00b13950036347807f0d6601ac09d8141164a1b440cb864d047202ac05d81110226001400782690d0230042cf80450dda1bd41ba873509aa127c00680c500ca0eb400e80c10a6a161c0758042801b1a3c359800f0d02181c03f806b04d201140a086d1027608e405580bb02222c9431e84d51a72003401f873507ce044c00281b30c1a193439b814902ca009a007c0170e2a04ec359868f02821b44306863d0e6a08e40cb84ed00fe02ac05d81110cfe05d40358045001e038c20283bc804f03040d68027005d003e00782011bc20b4a00bc67f02761acc34781410da2183411c819700fe01ac27b87570e6a051c0b88463002e0da4041402f814a254a013cd5b003b017c2a3815d005e1a3c59285390da2193433186690dfe011418e8239142625542fc80270276065c30680ab02a6273405d8251030a135418f849f0e4a0cb400e83ad1315009e02f875b0e6a02fc2428027000500be02f801e804f27340c28250803f03cc0918c1a803b042c0098021022a160c2c28113000a2ef43fa87fb14a6290c00f87550eb60074167807a803f057402f813b026e048c60d868f003e1b4411c886a803f05743478b250a72198c02280b71425007604c875504c601ea00ac49b0932160c2c2830310ed0006000807f12a500062a383e7003e07d4009800112aa017c35981a88003047c2028947006e1cc439786e3082e001400f85350b0a1c040108901118a252c0138959002a1c9444e889f114a0eb45298a3d128a107c05e8399072e04b400e826703ce091411a828b00e6000407a84a5045200ba01bc405128e007c29a85850e020084480802712b20054392889d075a25141aa86c70bf20076064801c804f151c1f3801f03ea004c34b812301e60a44428401f881a252200ac15d0c9e193423580b1029a004c02a801501310076079815d0162069a00ac69d03a1002611386110026151c129805901ee0fec00a85830b0a05744e6801d129200dc334806f00120d3426e864f0bf2127c162401d8c22151c12980150b0a273407b815d0b06060446c89c3044e01e41b9814b0502195406c803b0fea1fec5148a8114a629643be8a43113e06fc3908683003a2c342fc8b55094a15241c881a50376265c1b3813f0e36007c05b84bb04e218dc354873904b209743688799074e0c741a9830b03e61d9c07c8787015a018200fc71b027e0d9c02b806909a20a3c1c58b571a7a0964441808f04120e9a00ec0c904ee1b5426d831d025d005607b801d002a28ac01d401d8c22151c12980f700f22524037803b0ffa28a4531889f0e4a193c004818500921f4c4e6401580f20b92004c59500de19a425f813504ee00241d181ec8027004c025804d02fa009c510804712ba00744c9822100a201fc507801f13aa005452880f700b3044c00240278096014400f801d132627b447d8161004a270401389d4809b03cc091818e809700744c9804b07f62ed2025c051009a012c5104051808e07044ae404d80fe283c00e8993008e257410c801f069a0de43fd877d071e2da42c28a170b4a098c0a8404b80fe283c00e8993008e257410c801f069a0de45ea8585142e01fc507801d1326011c4ae86550ff6290c3be87fd14c61fd452982190296007c47d8bb501e6048c0de818f052a12fa015c3f50055009e00a8026808f011c1dd89d4808f011c510801f003a264c1c78079002a012c514889f018e1c8c326864f0b0601bc0ae804901621424154404b8226001400f801d02ce264a004c1350011011e34b80f30246063c016c1b70536030a015c3fb00530284002401f803e25744d583b30025007e4d5801f0052275401583b1123d00a600e80151325007e5da89ab003a264c015891f003e22a45408029144208841d8819f13a900a600f88a9150200744c986970e6a0f9c03f812301e6283c0c780f70c0e34041c0401f803a264c03c81c10e41007600e86970e6a048c079838703f5007600e814313a9007601a809f144201fc5078021123e0eb45ae89ab12ba195410e8325030a057400e886f15761f7444f8b2905261c9406480570b0a045c26d401d944201fc5078021123e061404f895d064a08741d68b5d1356195400e87d50efa294c45287250b0a285c0df86830e6a101409180f31382063c13984be803b057459482930192015c26e80b11a72)) (q (ReplayFast.packedGroup 6 0x23a44ed8009005a254a004c75f04f222a46b140078d2e1cd41f3800d002605343038113000a01fc4e5897f01ee027408a858b0135000600186970e6a0f9c007800d00260534303807f02261bf4691803500ca00040fa8653138623640ea8007139a002408a858b0072180c4cb889f06be1c6c51e86f90a660622004c6970e6a0034009807f07ce01940fa809c800f194c2c2817f132e0eb408980051ab60452001c07f00120034009800f00ca094c0ab814d001a004c032825311b2270c00885f90c9e00d437e866b0e6a0754649872d002e162c00589cd000600040b58603000e227c51e80268007061c075873507ce044c0ae800d0026032c334863d0d960664354813d0a96000c25d81c30c6621e443988130f7a28f40c6818918fe01dc03980750dd204e421b8234801703ac39688d9138617e437e85351892210442386c714860d741ad801b001605bc00c4017822a007c11180170089007e08a800d002601941298735192607541f3866b006a00040b5801f075a265c0bf8a990a92200c55d82ea803f0454006801300ca094c00880350042294c54c801e80431bf42fc872d004a23644e1864f0f661f54420886505d606f404384a100421534187802303160d74166879510220f5a012c35b054e097469f4023861e1d9c3c3818b05a201cc30e402182fe007e1d68996803714d439684a1094a006c0144017830a032c19a81db0c79002e46c89c30bf2193c175861704520102004c01f0d1e003c03f8735001a004c008864f07ce002402980a3002d002600680130022193c00489cb001626243af80e1081604640a581e8803f0034009800f02990026009801104a600244bf4017801a004c00885f90016094c4d6897f12920d3c110811301a6078c3fa87fb1486005a00ec00d029a004a00dc30f0033174c2d3400980261bf4004822700420452008c9d104a6282a007c00f0c9a11ac006801100fe006c32786530032049c0f089531286057454d80c309f20f9c20084110c1a21c45608947000a082c24f834f01ee0dfc3fe8a631562155c4aa85830371006e00780110c9a006c6d980250102035c00a80dc8037004400781230036195400a88508037193412640198c9e194c4ac401180fe003c326801d01b60ba434e8c4301f6006c0088019092e064424c826d0066179c0ae82231836337426b811500ae007c1da887a803f089c1a680f106fa29f40ad401d801e193c09382e8801f003c347802305d200340098115002a35a40d7840107ce1bf408980050d1e01fc518866b003a250c1438981119a08ec4be86030e5a227c51e8027003e0874003401f8d1e28c44c784870185001e301889f157628f42fc8c4101de001c677803c803b05740068013022a1bf4615801d0432029c01087f50ff628a447489db136e203452c877d113e1cb41a7805d0e4a160c2c48a070372183406186d1040a1aa42fc8193047e1a1c21c801e803b00744a94023801e00540d5800f022635a40d7868f09da008c0cd815d0372000c30686d10d6a02ac47580310115008e00783b1001a004c347807f1462044c0028d6907ce10040d780230dfa00ac01782e9128500be07b814f06f628a444f87250b0a0ba44aa402b8d1e01fc17640238056008c4c489b7177e253454c4023804600bc4be898b0b0a05fa017c0f7014e086452887f50e7a02ca015c28112f626844d1814f15ee16145b440298942129411940178722152430d401582ba09fa007c00f002a005a013c0eb18fd005e0918a31187d00560b4801507f6092a00ac015002d00862c5860301e2132200bc00f024626d200ac01506e60a040108115002e048c00d80110032037442b849d1c1d00861a780150432003400986fd08d607ac0108028802f18441b98015001a004c1d8812300fe005c62a84350fe60af2010c08d00fe0c0200fc3d118be0a940f74015824621441a180cb001f003400986fd0d3a09b4621801b0022006400a81150bb2007c0108cdd004e21441da81f9044e0d340074027801a004c37e8015022a1a74008801b0032176400f802119ba310c392881f091a09b434b8683043a15fc03f80fb05ee0af460d400f801e0512010c69d0022006c00c8499093a310c13686830bce214410e83a90afe07e40078b68803f1a74008801b003200542ec8c4304da1a0c0138c41044e21441da8c3e802b1a7400d80110032125c24c849b188609b4341807f01f600542c1858518362d5c019815d0446135466e85f910a2015c62d821d04c613ba00ac69d002a0edc61f40158d3a006c0088019092e1264621826d0d06089c013815d01920614269400f83d600aa006c0150d3a003c00680f31886006c0088019093a126401080c1003e19343278338803f03cc03f83010496356c04a801e8043003400a869d01e6004400d80190932126c621807f001e0eec04b8851076e195400b4015801e005403f8a31001a03cc091824b0602006c0088019187e13d424d849d093203dc04b801f0b0a01f41dd8a3d10a2227c3928653074900760468946802b003c0798015001a048c1748850802f03cc12583010042007a00ac07f001a0c040ae800f002a03cc04a80c11462005c1a386d50c9a00341258d5b003d005e14080ab010a0efa00ac3371809003e091800d001e03cc00a813b0022006c00c8499092e30f40e480170282) (ReplayFast.packedGroup 1 0x79800f003a00540068013001e000c34b811300fe053439a800507ce000400381f5038e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1859764 : (runProg 6 (evenMask 217) (s1859764,get4 s1859764 0) p1859764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h28 h48 h58 h60 h92 h100 h110 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1859764 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),Z4123,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u126 Z1530 126),(R u57 Z2503 57)⟩,⟨⟨Z290,Z3816,Z290,Z290⟩,Z970,(R Z1632 u28 28),(R Z2748 u125 125)⟩,⟨⟨Z472,Z3940,Z472,Z472⟩,(R u7 Z1145 7),(R u37 Z1915 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z652,Z4020,Z652,Z652⟩,(R (R Z1314 u28 28) u58 58),Z2222,Z3339⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z879,Z4157,Z879,Z879⟩,Z1555,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z322 71),Z3860,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1019,Z1729,(R u120 Z2795 120)⟩,⟨⟨Z496,Z3960,Z496,Z496⟩,Z1184,(R u101 (R u71 Z1999 71) 101),(R u60 (R (R Z3074 u28 28) u58 58) 60)⟩,⟨⟨(R u7 Z714 7),Z4041,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1379,Z2276,Z3430⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R u65 Z71 65),(R u65 Z71 65)⟩,Z905,Z1579,Z2641⟩,⟨⟨(R u71 Z370 71),Z3897,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1072 u69 69),(R u100 Z1799 100),Z2850⟩,⟨⟨Z535,Z3980,Z535,Z535⟩,Z1225,(R u121 Z2102 121),Z3225⟩,⟨⟨Z754,Z4064,Z754,Z754⟩,(R (R u92 Z1445 92) u124 124),(R u126 (R u110 Z2367 110) 126),Z3469⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3757,(R Z163 u36 36),(R Z163 u36 36)⟩,Z924,Z1598,(R u100 Z2683 100)⟩,⟨⟨Z444,Z3914,Z444,Z444⟩,Z1109,(R u37 Z1874 37),(R u57 Z2924 57)⟩,⟨⟨(R u92 Z586 92),Z4000,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u121 Z1268 121),Z2174,(R (R (R Z3288 u48 48) u56 56) u62 62)⟩,⟨⟨Z796,Z4088,Z796,Z796⟩,(R Z1497 u125 125),Z2415,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3578,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z859,(R Z4133 u48 48),Z859,Z859⟩,(R u126 Z1535 126),(R u121 Z2523 121)⟩,⟨⟨(R Z297 u69 69),Z3823,(R Z297 u69 69),(R Z297 u69 69)⟩,Z989,Z1646,(R (R Z2774 u56 56) u62 62)⟩,⟨⟨Z479,Z3944,Z479,Z479⟩,(R u71 Z1158 71),(R u110 (R u101 Z1936 101) 110),(R u57 Z3012 57)⟩,⟨⟨(R Z675 u46 46),Z4025,(R Z675 u46 46),(R Z675 u46 46)⟩,(R u92 Z1326 92),(R u60 Z2233 60),Z3353⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,Z883,Z1559,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z332 71),Z3864,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1032,(R Z1735 u36 36),Z2806⟩,⟨⟨Z503,Z3964,Z503,Z503⟩,Z1196,(R u120 Z2053 120),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z725 7),Z4045,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u92 Z1421 92),(R u110 (R u101 Z2304 101) 110),Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3713,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z909,Z1583,Z2645⟩,⟨⟨(R u1 Z392 1),Z3901,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1077,(R u100 Z1849 100),(R u120 Z2895 120)⟩,⟨⟨Z545,Z3984,Z545,Z545⟩,Z1229,Z2119,Z3234⟩,⟨⟨Z764,Z4069,Z764,Z764⟩,Z1459,(R u126 (R u110 Z2372 110) 126),Z3495⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3778,(R u100 Z182 100),(R u100 Z182 100)⟩,Z938,Z1605,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z452,Z3921,Z452,Z452⟩,Z1124,(R u101 Z1889 101),(R u57 Z2928 57)⟩,⟨⟨Z602,Z4004,Z602,Z602⟩,(R u121 Z1276 121),Z2193,Z3320⟩,⟨⟨Z803,Z4092,Z803,Z803⟩,Z1501,Z2430,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,(R Z4140 u48 48),Z868,Z868⟩,(R u126 Z1542 126),Z2541⟩,⟨⟨(R u7 Z306 7),Z3833,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z995 u28 28),(R u37 (R u1 Z1672 1) 37),(R u120 Z2783 120)⟩,⟨⟨Z483,Z3949,Z483,Z483⟩,(R u71 Z1169 71),(R u110 (R u101 Z1940 101) 110),(R u121 Z3036 121)⟩,⟨⟨Z683,Z4029,Z683,Z683⟩,Z1355,(R u100 Z2254 100),Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,Z892,Z1564,Z2613⟩,⟨⟨(R u7 Z336 7),Z3880,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1051,(R u100 Z1752 100),(R u120 Z2833 120)⟩,⟨⟨Z514,Z3969,Z514,Z514⟩,(R u120 Z1212 120),(R u120 Z2057 120),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z739 71),Z4052,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u92 Z1426 92),(R u101 Z2317 101),Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3722,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z913,Z1588,Z2651⟩,⟨⟨(R u65 Z418 65),Z3905,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1092,(R u100 Z1854 100),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z550,Z3989,Z550,Z550⟩,(R u57 Z1244 57),(R (R Z2140 u46 46) u58 58),Z3254⟩,⟨⟨Z775,Z4073,Z775,Z775⟩,Z1469,Z2382,Z3505⟩⟩,⟨⟨⟨Z188,Z3784,Z188,Z188⟩,Z947,Z1610,(R u37 Z2712 37)⟩,⟨⟨Z456,(R Z3925 u48 48),Z456,Z456⟩,Z1128,(R u101 Z1896 101),(R u121 Z2938 121)⟩,⟨⟨(R Z620 u5 5),Z4009,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1282,Z2211,Z3325⟩,⟨⟨Z810,Z4114,Z810,Z810⟩,Z1506,(R u110 Z2463 110),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3601,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,(R Z4147 u48 48),Z875,Z875⟩,(R u126 Z1546 126),(R Z2563 u58 58)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3841,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u92 Z1005 92),(R u101 (R u65 Z1698 65) 101),(R u120 Z2791 120)⟩,⟨⟨Z488,(R Z3953 u48 48),Z488,Z488⟩,(R u71 Z1175 71),(R u37 (R u7 Z1973 7) 37),(R u121 Z3040 121)⟩,⟨⟨Z705,Z4036,Z705,Z705⟩,(R Z1364 u28 28),Z2262,Z3408⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R u65 Z66 65),(R u65 Z66 65)⟩,Z901,Z1569,Z2619⟩,⟨⟨(R u71 Z361 71),Z3886,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1058,Z1763,(R u120 Z2839 120)⟩,⟨⟨Z522,(R Z3973 u48 48),Z522,Z522⟩,Z1219,(R u57 Z2074 57),Z3213⟩,⟨⟨(R u71 Z746 71),Z4057,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u92 Z1434 92),(R u110 Z2359 110),Z3455⟩⟩,⟨⟨⟨Z152,Z3752,Z152,Z152⟩,Z917,Z1592,(R u100 Z2676 100)⟩,⟨⟨(R u65 Z431 65),Z3909,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1102,(R u100 Z1868 100),(R u57 Z2920 57)⟩,⟨⟨(R Z569 u28 28),Z3993,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u57 Z1251 57),(R u110 Z2148 110),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z790,Z4083,Z790,Z790⟩,Z1473,(R Z2406 u48 48),Z3510⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3792,(R Z270 u5 5),(R Z270 u5 5)⟩,Z958,(R Z1628 u28 28),(R u101 Z2736 101)⟩,⟨⟨Z460,Z3930,Z460,Z460⟩,(R u7 Z1137 7),(R u101 (R Z1904 u69 69) 101),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z635,Z4016,Z635,Z635⟩,(R (R Z1310 u28 28) u58 58),Z2218,Z3333⟩,⟨⟨(R u1 Z823 1),(R Z4118 u48 48),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1514,(R u57 Z2490 57),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z4130,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1531,(R u57 Z2506 57)⟩,⟨⟨Z293,Z3818,Z293,Z293⟩,Z971,(R u92 Z1633 92),Z2753⟩,⟨⟨Z476,Z3941,Z476,Z476⟩,(R u7 Z1146 7),(R u101 Z1932 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z653,Z4021,Z653,Z653⟩,(R u92 Z1315 92),Z2223,Z3341⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z880,Z4161,Z880,Z880⟩,Z1556,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z327 71),Z3861,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1023,Z1730,(R u126 Z2796 126)⟩,⟨⟨Z497,Z3961,Z497,Z497⟩,Z1187,(R u101 (R u71 Z2000 71) 101),(R u60 (R (R Z3075 u28 28) u58 58) 60)⟩,⟨⟨(R u7 Z716 7),Z4042,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1381,(R u37 Z2287 37),Z3432⟩⟩,⟨⟨⟨Z87,Z3708,Z87,Z87⟩,Z906,Z1580,Z2642⟩,⟨⟨Z386,Z3898,Z386,Z386⟩,(R Z1073 u69 69),Z1817,Z2858⟩,⟨⟨Z538,Z3981,Z538,Z538⟩,(R u120 Z1226 120),(R u121 Z2106 121),Z3231⟩,⟨⟨Z758,Z4065,Z758,Z758⟩,(R (R u92 Z1446 92) u124 124),(R u110 Z2368 110),Z3472⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3763,(R Z164 u36 36),(R Z164 u36 36)⟩,Z926,Z1600,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z446,Z3918,Z446,Z446⟩,Z1113,(R u37 Z1879 37),(R u57 Z2925 57)⟩,⟨⟨(R u92 Z588 92),Z4001,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u121 Z1270 121),Z2179,Z3317⟩,⟨⟨Z797,(R Z4089 u48 48),Z797,Z797⟩,(R Z1498 u125 125),Z2418,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,Z4134,Z864,Z864⟩,(R u126 Z1536 126),(R u121 Z2525 121)⟩,⟨⟨(R Z298 u69 69),Z3824,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z991 u28 28),(R Z1656 u128 128),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z480,Z3945,Z480,Z480⟩,(R u71 Z1163 71),(R u101 Z1937 101),(R u57 Z3013 57)⟩,⟨⟨(R Z677 u46 46),Z4026,(R Z677 u46 46),(R Z677 u46 46)⟩,Z1331,(R u60 Z2239 60),Z3380⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,Z884,Z1560,Z2594⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3866,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1044 u5 5),(R u100 Z1749 100),Z2824⟩,⟨⟨Z505,Z3965,Z505,Z505⟩,Z1199,(R u120 (R u100 Z2054 100) 120),(R u57 Z3117 57)⟩,⟨⟨Z728,Z4049,Z728,Z728⟩,(R u92 Z1422 92),(R u110 (R u101 Z2307 101) 110),Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3715,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z910,Z1584,Z2646⟩,⟨⟨(R u1 Z398 1),Z3902,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1080,(R u100 Z1850 100),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z546,Z3985,Z546,Z546⟩,Z1235,Z2126,Z3235⟩,⟨⟨Z769,Z4070,Z769,Z769⟩,Z1461,(R u126 (R u110 Z2374 110) 126),Z3500⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3780,(R u100 Z183 100),(R u100 Z183 100)⟩,Z940,Z1606,Z2700⟩,⟨⟨Z453,Z3922,Z453,Z453⟩,Z1125,(R u101 Z1891 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z605,Z4006,Z605,Z605⟩,(R u121 Z1277 121),Z2194,Z3321⟩,⟨⟨Z804,Z4094,Z804,Z804⟩,Z1502,Z2432,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z869,Z4141,Z869,Z869⟩,Z1543,Z2553⟩,⟨⟨(R u7 Z314 7),Z3835,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z996 u28 28),(R u37 (R u1 Z1677 1) 37),(R u126 Z2784 126)⟩,⟨⟨Z485,Z3950,Z485,Z485⟩,(R u71 Z1171 71),(R u101 Z1941 101),(R u121 Z3037 121)⟩,⟨⟨Z684,Z4033,Z684,Z684⟩,Z1358,Z2256,Z3386⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,Z894,Z1565,Z2615⟩,⟨⟨(R u7 Z339 7),Z3881,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1053,(R u100 Z1753 100),(R u120 Z2834 120)⟩,⟨⟨Z515,Z3970,Z515,Z515⟩,Z1213,Z2064,(R u126 (R u110 Z3204 110) 126)⟩,⟨⟨(R u71 Z740 71),Z4054,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u92 Z1428 92),(R u101 Z2320 101),Z3451⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3724,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z914,Z1589,(R u60 Z2656 60)⟩,⟨⟨(R u65 Z421 65),Z3906,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1097,(R u100 Z1865 100),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z555,Z3990,Z555,Z555⟩,(R u57 Z1245 57),(R Z2141 u58 58),Z3257⟩,⟨⟨(R Z780 u48 48),Z4074,(R Z780 u48 48),(R Z780 u48 48)⟩,Z1470,Z2394,Z3506⟩⟩,⟨⟨⟨Z261,Z3786,Z261,Z261⟩,Z948,Z1615,(R u37 Z2716 37)⟩,⟨⟨Z457,(R Z3926 u48 48),Z457,Z457⟩,Z1129,(R u101 Z1898 101),(R u121 Z2942 121)⟩,⟨⟨(R Z621 u5 5),(R Z4010 u48 48),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1288,Z2213,Z3327⟩,⟨⟨Z811,Z4115,Z811,Z811⟩,Z1508,(R u110 Z2472 110),Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3608,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,(R Z4148 u48 48),Z876,Z876⟩,Z1547,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z319 71),Z3854,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u92 Z1007 92),(R u101 (R u65 Z1703 65) 101),(R u120 Z2792 120)⟩,⟨⟨Z491,Z3954,Z491,Z491⟩,Z1177,(R u37 (R u7 Z1974 7) 37),(R u121 Z3041 121)⟩,⟨⟨(R u7 Z707 7),Z4037,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1365 u28 28),(R u100 Z2264 100),Z3424⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R u65 Z68 65),(R u65 Z68 65)⟩,Z902,Z1571,Z2620⟩,⟨⟨(R u71 Z366 71),Z3892,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1060,Z1765,(R u120 Z2841 120)⟩,⟨⟨Z523,Z3974,Z523,Z523⟩,(R u120 Z1221 120),Z2086,Z3215⟩,⟨⟨(R u71 Z748 71),(R Z4058 u48 48),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u92 Z1437 92),(R u126 (R u110 Z2361 110) 126),Z3456⟩⟩,⟨⟨⟨Z153,Z3753,Z153,Z153⟩,Z919,Z1594,Z2677⟩,⟨⟨Z436,Z3910,Z436,Z436⟩,Z1103,(R u100 Z1869 100),(R u57 Z2921 57)⟩,⟨⟨(R Z570 u28 28),Z3994,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u57 Z1253 57),(R u110 Z2161 110),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z791,Z4085,Z791,Z791⟩,Z1475,Z2409,Z3512⟩⟩,⟨⟨⟨Z285,Z3801,Z285,Z285⟩,Z961,(R Z1629 u28 28),(R u101 Z2738 101)⟩,⟨⟨Z467,Z3937,Z467,Z467⟩,(R u7 Z1139 7),Z1905,Z2999⟩,⟨⟨Z637,Z4017,Z637,Z637⟩,(R (R Z1311 u28 28) u58 58),Z2219,Z3334⟩,⟨⟨(R u1 Z825 1),(R Z4119 u48 48),(R u1 Z825 1),(R u1 Z825 1)⟩,Z1517,(R u57 Z2493 57),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z4131,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u126 Z1533 126),(R u121 Z2516 121)⟩,⟨⟨(R Z295 u69 69),Z3820,(R Z295 u69 69),(R Z295 u69 69)⟩,Z973,Z1634,Z2760⟩,⟨⟨Z477,Z3942,Z477,Z477⟩,(R u7 Z1148 7),(R u110 (R u101 Z1933 101) 110),(R u57 Z3010 57)⟩,⟨⟨Z673,Z4023,Z673,Z673⟩,Z1319,(R u60 Z2226 60),Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,Z881,Z1557,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z328 71),Z3862,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1025,Z1732,(R u126 Z2797 126)⟩,⟨⟨Z499,Z3962,Z499,Z499⟩,Z1193,(R u120 (R u100 Z2049 100) 120),(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨⟨(R u7 Z722 7),(R Z4043 u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1384,(R u37 Z2294 37),Z3433⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,Z907,Z1581,Z2643⟩,⟨⟨Z387,Z3899,Z387,Z387⟩,(R Z1075 u69 69),(R u100 Z1845 100),(R u120 Z2889 120)⟩,⟨⟨Z540,Z3982,Z540,Z540⟩,(R u120 Z1227 120),Z2112,Z3232⟩,⟨⟨Z759,Z4066,Z759,Z759⟩,Z1447,(R u126 (R u110 Z2369 110) 126),Z3477⟩⟩,⟨⟨⟨Z178,Z3775,Z178,Z178⟩,Z932,Z1603,(R u120 Z2686 120)⟩,⟨⟨Z447,Z3919,Z447,Z447⟩,Z1121,(R u37 Z1880 37),(R u57 Z2926 57)⟩,⟨⟨Z594,Z4002,Z594,Z594⟩,(R u121 Z1271 121),Z2188,Z3318⟩,⟨⟨Z801,(R Z4090 u48 48),Z801,Z801⟩,(R Z1499 u125 125),Z2420,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z865,Z4135,Z865,Z865⟩,(R u126 Z1539 126),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z304 7),Z3825,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z992 u28 28),Z1659,(R u120 Z2780 120)⟩,⟨⟨Z481,Z3946,Z481,Z481⟩,(R u71 Z1165 71),(R u101 Z1938 101),(R u57 Z3014 57)⟩,⟨⟨(R Z678 u46 46),(R Z4027 u48 48),(R Z678 u46 46),(R Z678 u46 46)⟩,(R Z1339 u122 122),Z2250,Z3382⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,Z885,Z1562,Z2601⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,(R Z1046 u5 5),(R u100 Z1750 100),(R Z2829 u56 56)⟩,⟨⟨Z509,Z3966,Z509,Z509⟩,(R Z1205 u56 56),(R u100 Z2055 100),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z733 71),Z4050,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u92 Z1423 92),(R u110 (R u101 Z2311 101) 110),Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3716,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z911,Z1585,Z2647⟩,⟨⟨(R u1 Z401 1),Z3903,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1086,(R u100 Z1852 100),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z547,Z3986,Z547,Z547⟩,(R u57 Z1239 57),Z2132,Z3236⟩,⟨⟨Z770,Z4071,Z770,Z770⟩,Z1463,(R u126 (R u110 Z2375 110) 126),Z3501⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3782,(R u100 Z185 100),(R u100 Z185 100)⟩,Z943,Z1608,(R u37 Z2703 37)⟩,⟨⟨Z454,Z3923,Z454,Z454⟩,Z1126,(R u101 Z1892 101),(R u121 Z2936 121)⟩,⟨⟨Z606,Z4007,Z606,Z606⟩,(R u121 Z1279 121),Z2195,Z3322⟩,⟨⟨Z807,Z4101,Z807,Z807⟩,Z1503,Z2434,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3598,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z871,Z4142,Z871,Z871⟩,(R u126 Z1544 126),Z2560⟩,⟨⟨(R u7 Z315 7),Z3837,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u92 Z998 92),(R u37 (R u1 Z1678 1) 37),(R u126 Z2788 126)⟩,⟨⟨Z486,Z3951,Z486,Z486⟩,(R u71 Z1172 71),Z1958,(R u121 Z3038 121)⟩,⟨⟨(R u110 Z685 110),Z4034,(R u110 Z685 110),(R u110 Z685 110)⟩,(R Z1362 u28 28),(R u100 Z2258 100),Z3388⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R u65 Z64 65),(R u65 Z64 65)⟩,Z895,Z1566,Z2616⟩,⟨⟨(R u7 Z340 7),Z3882,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1054,(R u100 Z1754 100),(R u120 Z2836 120)⟩,⟨⟨Z519,Z3971,Z519,Z519⟩,(R u120 Z1215 120),(R u57 Z2067 57),(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z742 71),Z4055,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u92 Z1431 92),(R u110 Z2356 110),Z3452⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3733,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z915,Z1590,(R u60 Z2662 60)⟩,⟨⟨(R u65 Z424 65),Z3907,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1098,(R u100 Z1866 100),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z557,Z3991,Z557,Z557⟩,(R u57 Z1248 57),(R (R Z2142 u46 46) u58 58),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z785,Z4078,Z785,Z785⟩,Z1471,Z2401,Z3508⟩⟩,⟨⟨⟨Z264,Z3787,Z264,Z264⟩,Z950,Z1616,Z2722⟩,⟨⟨Z458,Z3927,Z458,Z458⟩,(R u7 Z1132 7),(R u101 Z1899 101),(R u121 Z2943 121)⟩,⟨⟨Z628,Z4011,Z628,Z628⟩,Z1305,Z2214,Z3328⟩,⟨⟨(R u1 Z814 1),Z4116,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1511,(R Z2486 u128 128),Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3610,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z877,(R Z4152 u48 48),Z877,Z877⟩,Z1553,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z320 71),Z3858,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u92 Z1011 92),(R u101 (R u65 Z1704 65) 101),(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨Z493,Z3955,Z493,Z493⟩,Z1182,(R u101 (R u71 Z1988 71) 101),(R u60 Z3058 60)⟩,⟨⟨(R u7 Z710 7),Z4039,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1366 u28 28),(R u100 Z2267 100),Z3425⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R u65 Z69 65),(R u65 Z69 65)⟩,Z903,Z1572,Z2624⟩,⟨⟨(R u71 Z367 71),Z3895,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1067,(R Z1787 u36 36),Z2843⟩,⟨⟨Z526,Z3975,Z526,Z526⟩,(R u120 Z1223 120),(R u121 Z2093 121),Z3220⟩,⟨⟨(R u71 Z749 71),Z4059,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R u92 Z1442 92) u124 124),(R u126 (R u110 Z2365 110) 126),Z3458⟩⟩,⟨⟨⟨Z155,Z3754,Z155,Z155⟩,Z921,Z1595,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z440,Z3912,Z440,Z440⟩,Z1104,(R u100 Z1870 100),(R u57 Z2922 57)⟩,⟨⟨(R Z571 u28 28),Z3998,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u57 Z1254 57),(R Z2167 u122 122),(R Z3263 u125 125)⟩,⟨⟨Z794,Z4086,Z794,Z794⟩,(R Z1495 u125 125),Z2411,Z3515⟩⟩,⟨⟨⟨Z287,Z3810,Z287,Z287⟩,Z964,Z1630,(R u101 Z2742 101)⟩,⟨⟨Z469,Z3938,Z469,Z469⟩,(R u7 Z1141 7),(R u37 Z1911 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z644,Z4018,Z644,Z644⟩,(R (R Z1312 u28 28) u58 58),Z2220,Z3335⟩,⟨⟨Z833,Z4120,Z833,Z833⟩,(R Z1524 u62 62),(R u57 Z2497 57),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3577,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z4132,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1534,(R u121 Z2519 121)⟩,⟨⟨(R Z296 u69 69),Z3821,(R Z296 u69 69),(R Z296 u69 69)⟩,Z982,(R u92 Z1643 92),Z2772⟩,⟨⟨Z478,Z3943,Z478,Z478⟩,(R u7 Z1149 7),(R u101 Z1934 101),(R u57 Z3011 57)⟩,⟨⟨(R Z674 u46 46),Z4024,(R Z674 u46 46),(R Z674 u46 46)⟩,(R u92 Z1325 92),Z2227,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,Z882,Z1558,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z331 71),Z3863,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1028,(R Z1734 u36 36),(R u126 Z2799 126)⟩,⟨⟨Z500,Z3963,Z500,Z500⟩,Z1194,(R u100 Z2050 100),(R u60 (R (R Z3078 u28 28) u58 58) 60)⟩,⟨⟨(R u7 Z723 7),Z4044,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1393,(R Z2299 u46 46),Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3712,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z908,Z1582,Z2644⟩,⟨⟨(R u1 Z389 1),Z3900,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1076,(R u100 Z1847 100),(R u120 Z2892 120)⟩,⟨⟨Z541,Z3983,Z541,Z541⟩,(R u120 Z1228 120),Z2117,Z3233⟩,⟨⟨Z761,Z4068,Z761,Z761⟩,Z1455,(R u126 (R u110 Z2371 110) 126),Z3483⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3776,(R u100 Z180 100),(R u100 Z180 100)⟩,Z935,Z1604,(R u100 Z2689 100)⟩,⟨⟨Z450,Z3920,Z450,Z450⟩,Z1123,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57)⟩,⟨⟨Z599,Z4003,Z599,Z599⟩,(R u121 Z1274 121),Z2191,Z3319⟩,⟨⟨Z802,Z4091,Z802,Z802⟩,Z1500,Z2427,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,Z4139,Z866,Z866⟩,(R u126 Z1541 126),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z305 7),Z3830,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z994 u28 28),(R u37 (R u1 Z1666 1) 37),(R u126 (R u120 Z2781 120) 126)⟩,⟨⟨Z482,Z3947,Z482,Z482⟩,(R u71 Z1167 71),(R u110 (R u101 Z1939 101) 110),(R u57 Z3015 57)⟩,⟨⟨(R u110 Z682 110),Z4028,(R u110 Z682 110),(R u110 Z682 110)⟩,Z1341,(R u100 Z2251 100),Z3384⟩⟩,⟨⟨⟨Z61,Z3644,Z61,Z61⟩,Z891,Z1563,Z2604⟩,⟨⟨(R u7 Z335 7),Z3875,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1049 u5 5),(R u100 Z1751 100),(R Z2830 u56 56)⟩,⟨⟨Z512,Z3967,Z512,Z512⟩,Z1209,(R u120 (R u100 Z2056 100) 120),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z736 71),Z4051,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u92 Z1425 92),(R u101 Z2313 101),Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3721,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z912,Z1586,(R u60 Z2649 60)⟩,⟨⟨Z410,Z3904,Z410,Z410⟩,Z1088,(R u100 Z1853 100),(R u120 Z2908 120)⟩,⟨⟨Z548,Z3988,Z548,Z548⟩,(R u57 Z1242 57),(R (R Z2138 u46 46) u58 58),Z3237⟩,⟨⟨Z772,(R Z4072 u48 48),Z772,Z772⟩,Z1468,(R u110 Z2377 110),Z3503⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3783,(R u100 Z187 100),(R u100 Z187 100)⟩,Z945,Z1609,(R u37 Z2710 37)⟩,⟨⟨Z455,Z3924,Z455,Z455⟩,Z1127,(R u101 Z1895 101),(R u121 Z2937 121)⟩,⟨⟨Z609,Z4008,Z609,Z609⟩,(R u121 Z1280 121),Z2207,Z3323⟩,⟨⟨Z808,Z4102,Z808,Z808⟩,Z1505,(R u110 Z2462 110),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3599,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z4146,Z873,Z873⟩,(R u126 Z1545 126),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z316 7),Z3839,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u92 Z1001 92),(R u101 (R u65 Z1692 65) 101),(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨Z487,Z3952,Z487,Z487⟩,(R u71 Z1174 71),(R u37 (R u7 Z1971 7) 37),(R u121 Z3039 121)⟩,⟨⟨Z699,Z4035,Z699,Z699⟩,(R Z1363 u28 28),(R u100 Z2260 100),Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R u65 Z65 65),(R u65 Z65 65)⟩,Z899,Z1568,Z2618⟩,⟨⟨(R u7 Z342 7),Z3883,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1056,Z1758,(R u120 Z2837 120)⟩,⟨⟨Z520,Z3972,Z520,Z520⟩,(R u120 Z1217 120),(R u57 Z2070 57),Z3211⟩,⟨⟨(R u71 Z745 71),Z4056,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u92 Z1432 92),(R u126 (R u110 Z2358 110) 126),Z3454⟩⟩,⟨⟨⟨Z141,Z3750,Z141,Z141⟩,Z916,Z1591,(R u120 Z2674 120)⟩,⟨⟨(R u65 Z428 65),Z3908,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1099,(R u100 Z1867 100),(R u57 Z2919 57)⟩,⟨⟨(R Z567 u28 28),(R Z3992 u48 48),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 Z1250 57),(R (R Z2143 u46 46) u58 58),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z788,Z4082,Z788,Z788⟩,Z1472,(R Z2404 u48 48),Z3509⟩⟩,⟨⟨⟨Z267,Z3789,Z267,Z267⟩,Z952,(R Z1627 u28 28),(R u101 Z2729 101)⟩,⟨⟨Z459,Z3928,Z459,Z459⟩,(R u7 Z1135 7),(R u101 Z1901 101),(R u121 Z2944 121)⟩,⟨⟨Z631,Z4012,Z631,Z631⟩,(R Z1309 u28 28),Z2217,Z3331⟩,⟨⟨(R u1 Z817 1),Z4117,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1512,Z2488,Z3564⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨Z878,Z4153,Z878,Z878⟩,Z1554,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z321 71),Z3859,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u92 Z1013 92),Z1712,(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨Z494,Z3959,Z494,Z494⟩,Z1183,(R u101 (R u71 Z1997 71) 101),(R u60 Z3069 60)⟩,⟨⟨(R u7 Z713 7),Z4040,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u92 Z1373 92),(R Z2272 u124 124),Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3699,(R u65 Z70 65),(R u65 Z70 65)⟩,Z904,Z1577,Z2636⟩,⟨⟨(R u71 Z368 71),Z3896,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1070 u69 69),(R Z1788 u36 36),Z2847⟩,⟨⟨Z529,Z3979,Z529,Z529⟩,(R u120 Z1224 120),(R u121 Z2100 121),Z3221⟩,⟨⟨(R u71 Z751 71),Z4060,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R u92 Z1444 92) u124 124),(R u110 Z2366 110),Z3465⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,Z922,Z1597,(R u120 Z2680 120)⟩,⟨⟨Z443,Z3913,Z443,Z443⟩,Z1107,(R u37 Z1873 37),(R u57 Z2923 57)⟩,⟨⟨(R Z572 u28 28),Z3999,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u121 Z1265 121),Z2170,(R u60 Z3271 60)⟩,⟨⟨Z795,Z4087,Z795,Z795⟩,(R Z1496 u125 125),Z2414,Z3519⟩⟩,⟨⟨⟨Z288,Z3813,Z288,Z288⟩,Z966,(R Z1631 u28 28),(R u101 Z2745 101)⟩,⟨⟨Z470,Z3939,Z470,Z470⟩,(R u7 Z1143 7),(R u37 Z1912 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z647 u69 69),Z4019,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1313 u58 58),Z2221,Z3337⟩,⟨⟨(R u65 Z840 65),Z4121,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1525 u62 62),(R u57 Z2499 57),Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1859764 ok1859764)
