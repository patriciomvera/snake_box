import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2374563 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 35738356228145) (lf 3277113) (lf 9518817198302440767492)) (node (lf 10537345173) (lf 62128917192721) (lf 15033491552) (lf 10537345173)) (node (lf 11476983971) (lf 1044961022799544484) (lf 15436447846) (lf 11476983971)) (node (lf 132503030849705) (lf 62129722695729) (lf 15034081376) (lf 132503030849705))) (node (node (lf 11074183301) (lf 125907571875973) (lf 3490135) (lf 11074183301)) (node (lf 84626873552489231146975240) (lf 22952001606) (lf 10201194520) (lf 84626873552489231146975240)) (node (lf 11611185285) (lf 62129454243881) (lf 16644489270) (lf 11611185285)) (node (lf 12550824099) (lf 137454121795762) (lf 126458870415456) (lf 12550824099))) (node (node (lf 110512261177481) (lf 647245) (lf 3408241) (lf 110512261177481)) (node (lf 1286173) (lf 9224371956933029675162) (lf 13892812828) (lf 1286173)) (node (lf 89464347826477860678582280) (lf 7449960491) (lf 13893107776) (lf 89464347826477860678582280)) (node (lf 35737953558553) (lf 1153061709118554334) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 1695903) (lf 15906480325) (lf 3539327) (lf 1695903)) (node (lf 53330676293661) (lf 1843297) (lf 14228455464) (lf 53330676293661)) (node (lf 11611185293) (lf 62129856929895) (lf 15436636262) (lf 11611185293)) (node (lf 35738356244535) (lf 3547567) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 1597573) (lf 1441187619047669792) (lf 3440961) (lf 1597573)) (node (lf 117108525670533) (lf 14295916691) (lf 16107233392) (lf 117108525670533)) (node (lf 1351717) (lf 1612349146718330950) (lf 102266795671606) (lf 1351717)) (node (lf 132503030833297) (lf 141303419363565) (lf 16107044943) (lf 132503030833297))) (node (node (lf 1105927) (lf 7822338331541218279556) (lf 3408225) (lf 1105927)) (node (lf 10330428900450345582600) (lf 15101239497) (lf 15302066200) (lf 10330428900450345582600)) (node (lf 1368103) (lf 136904835916005) (lf 109963645616186) (lf 1368103)) (node (lf 1499191) (lf 17114816731) (lf 15436906598) (lf 1499191))) (node (node (lf 112711552868493) (lf 1695949) (lf 3539313) (lf 112711552868493)) (node (lf 14832345243) (lf 6510321741) (lf 126454307012636) (lf 14832345243)) (node (lf 792726454291169416) (lf 9224444023324234498218) (lf 126456722931776) (lf 792726454291169416)) (node (lf 1531963) (lf 1148555359906676926) (lf 1531963) (lf 1531963))) (node (node (lf 11879456905) (lf 663631) (lf 1409159) (lf 11879456905)) (node (lf 123705863954589) (lf 1585320401323032608) (lf 131952670539816) (lf 123705863954589)) (node (lf 11879702695) (lf 140203907735787) (lf 17047249022) (lf 11879702695)) (node (lf 69823350956079) (lf 3375385) (lf 69823350956079) (lf 69823350956079)))) (node (node (node (lf 1597587) (lf 17248559295) (lf 3547567) (lf 1597587)) (node (lf 1237015) (lf 121510330785941) (lf 85772107743256) (lf 1237015)) (node (lf 11611185315) (lf 131407277777123) (lf 109963377180726) (lf 11611185315)) (node (lf 8855301943827497320592) (lf 8892402629997261095088) (lf 17046683727) (lf 8855301943827497320592))) (node (node (lf 1630343) (lf 12101532530700077023300) (lf 3514795) (lf 1630343)) (node (lf 10268893321) (lf 14295834777) (lf 139648178307096) (lf 10268893321)) (node (lf 100617059377319) (lf 136905372803301) (lf 15302344762) (lf 100617059377319)) (node (lf 1396146674501730326) (lf 25502253148) (lf 131956831289446) (lf 1396146674501730326))) (node (node (lf 9961593105864873607174) (lf 1794255) (lf 3391869) (lf 9961593105864873607174)) (node (lf 8117288054694580748428) (lf 123709890928797) (lf 11544100904) (lf 8117288054694580748428)) (node (lf 1044931881915941000) (lf 130307900350637) (lf 13422362691) (lf 1044931881915941000)) (node (lf 1581243) (lf 141303956250849) (lf 1581243) (lf 1581243))) (node (node (lf 10134659219) (lf 1712335) (lf 12886007872) (lf 10134659219)) (node (lf 8265006124671624741008) (lf 15772475619) (lf 12483657786) (lf 8265006124671624741008)) (node (lf 1450033) (lf 140203773452463) (lf 15302459464) (lf 1450033)) (node (lf 69823216705567) (lf 3391773) (lf 69823216705567) (lf 69823216705567)))) (node (node (node (lf 11074084997) (lf 1859779) (lf 3539273) (lf 11074084997)) (node (lf 100615985504407) (lf 14295802005) (lf 102264782405656) (lf 100615985504407)) (node (lf 125905692598437) (lf 1071984270166769830) (lf 123157516910646) (lf 125905692598437)) (node (lf 1466515) (lf 2056371) (lf 16107864176) (lf 1466515))) (node (node (lf 40134926082057) (lf 12101532530700077006856) (lf 3457383) (lf 40134926082057)) (node (lf 50031738724379) (lf 16711753881) (lf 102265050841116) (lf 50031738724379)) (node (lf 8486285992611741450374) (lf 136905372803241) (lf 139650460008506) (lf 8486285992611741450374)) (node (lf 104465887019158) (lf 210015244501054) (lf 139654083887216) (lf 104465887019158))) (node (node (lf 1695889) (lf 1925339) (lf 3359103) (lf 1695889)) (node (lf 12819095703) (lf 6510338139) (lf 13087604776) (lf 12819095703)) (node (lf 11879686315) (lf 1080994218402152620) (lf 1736899) (lf 11879686315)) (node (lf 1581213) (lf 1157561459784024256) (lf 1581213) (lf 1581213))) (node (node (lf 15944596496389) (lf 53331750395977) (lf 13422878792) (lf 15944596496389)) (node (lf 2886000675) (lf 125909316706469) (lf 1695916) (lf 2886000675)) (node (lf 62125695639569) (lf 1974385) (lf 139651399532616) (lf 62125695639569)) (node (lf 140200551833759) (lf 3309867) (lf 140200551833759) (lf 140200551833759))))) (node (node (node (node (lf 1106053) (lf 35737953509409) (lf 3359035) (lf 1106053)) (node (lf 10268876933) (lf 132505178546321) (lf 1867783) (lf 10268876933)) (node (lf 12013854883) (lf 1062975421309026468) (lf 16107536496) (lf 12013854883)) (node (lf 106114751766697) (lf 13577312605488510992432) (lf 1867855) (lf 106114751766697))) (node (node (lf 13221666949) (lf 125908377247941) (lf 3539287) (lf 13221666949)) (node (lf 10330428900450345598996) (lf 22952001558) (lf 13892780056) (lf 10330428900450345598996)) (node (lf 15369347237) (lf 57731273269289) (lf 139650191573046) (lf 15369347237)) (node (lf 1466517) (lf 17249018089) (lf 131956428636256) (lf 1466517))) (node (node (lf 7379382255801213173892) (lf 745551) (lf 3441009) (lf 7379382255801213173892)) (node (lf 10478164982626875818004) (lf 1810525) (lf 14228357148) (lf 10478164982626875818004)) (node (lf 89464347826477860678565896) (lf 16040960235) (lf 14228652096) (lf 89464347826477860678565896)) (node (lf 31339772715033) (lf 1153061709118554302) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 1695919) (lf 13758931085) (lf 10201653272) (lf 1695919)) (node (lf 53330676293657) (lf 1585320401457348688) (lf 123156577386536) (lf 53330676293657)) (node (lf 15906218125) (lf 69826572574823) (lf 16107724912) (lf 15906218125)) (node (lf 35738356244511) (lf 3383707) (lf 35738356244511) (lf 35738356244511)))) (node (node (node (lf 1204359) (lf 1441187619047604256) (lf 3473729) (lf 1204359)) (node (lf 14295474325) (lf 14832804051) (lf 2031623) (lf 14295474325)) (node (lf 95119098552483) (lf 1612349146718330918) (lf 105565330604086) (lf 95119098552483)) (node (lf 132504104607913) (lf 132507192107185) (lf 16107823216) (lf 132504104607913))) (node (node (lf 1122439) (lf 8412634141899923931268) (lf 3440993) (lf 1122439)) (node (lf 84122774184073) (lf 16711950549) (lf 126454038577176) (lf 84122774184073)) (node (lf 56628003282983) (lf 128108608659625) (lf 13893058618) (lf 56628003282983)) (node (lf 34638307581975) (lf 17114816699) (lf 16107995248) (lf 34638307581975))) (node (node (lf 647185) (lf 1679555) (lf 3449251) (lf 647185)) (node (lf 10805813389) (lf 53332555702301) (lf 131951865233436) (lf 10805813389)) (node (lf 1044931881915957412) (lf 1941613) (lf 131954281152576) (lf 1044931881915957412)) (node (lf 172627486793770) (lf 141304358969585) (lf 172627486793770) (lf 172627486793770))) (node (node (lf 11879587985) (lf 647239) (lf 12214255623) (lf 11879587985)) (node (lf 88521223381137) (lf 15504023779) (lf 16644374568) (lf 88521223381137)) (node (lf 12819226791) (lf 140203907735783) (lf 13422420040) (lf 12819226791)) (node (lf 69823350956063) (lf 3408153) (lf 69823350956063) (lf 69823350956063)))) (node (node (node (lf 1597603) (lf 1614019) (lf 3375433) (lf 1597603)) (node (lf 1677910035) (lf 117112149942421) (lf 92369177608216) (lf 1677910035)) (node (lf 125905692565667) (lf 131407277777063) (lf 12214460470) (lf 125905692565667)) (node (lf 1499315) (lf 9445818464107209818288) (lf 15034122336) (lf 1499315))) (node (node (lf 1122313) (lf 12101424440460528091144) (lf 3539297) (lf 1122313)) (node (lf 10268876937) (lf 16711852185) (lf 92369446043676) (lf 10268876937)) (node (lf 127005875314855) (lf 136904835899593) (lf 126456320278586) (lf 127005875314855)) (node (lf 1396149973036613654) (lf 2089087) (lf 16644882534) (lf 1396149973036613654))) (node (node (lf 1187975) (lf 1925327) (lf 3416479) (lf 1187975)) (node (lf 10805829783) (lf 121510330736797) (lf 100066832859176) (lf 10805829783)) (node (lf 1342130966160039970) (lf 132507057823917) (lf 13423370312) (lf 1342130966160039970)) (node (lf 1532077) (lf 141303956250817) (lf 1532077) (lf 1532077))) (node (node (lf 10403111059) (lf 1695943) (lf 1105987) (lf 10403111059)) (node (lf 8265006124671490523280) (lf 15504007331) (lf 12886310976) (lf 8265006124671490523280)) (node (lf 62125695688745) (lf 8855513644349823500462) (lf 126457259802696) (lf 62125695688745)) (node (lf 105015911309487) (lf 3440925) (lf 105015911309487) (lf 105015911309487)))) (node (node (node (lf 13221568645) (lf 1613893) (lf 3195211) (lf 13221568645)) (node (lf 100615985488019) (lf 121510330671253) (lf 105563317338136) (lf 100615985488019)) (node (lf 11342749829) (lf 1071983720075411622) (lf 15302311990) (lf 11342749829)) (node (lf 12550856883) (lf 1859795) (lf 2031828) (lf 12550856883))) (node (node (lf 92919001325701) (lf 13490512009) (lf 3506535) (lf 92919001325701)) (node (lf 87421711769747) (lf 123159531028632) (lf 105563585773596) (lf 87421711769747)) (node (lf 8486322024707295297670) (lf 136904835670185) (lf 13087801408) (lf 8486322024707295297670)) (node (lf 100617260679318) (lf 141304358985967) (lf 17047683198) (lf 100617260679318))) (node (node (lf 1302663) (lf 1053962173398220994) (lf 3383707) (lf 1302663)) (node (lf 14966841503) (lf 8523620447) (lf 109962437656616) (lf 14966841503)) (node (lf 11879686309) (lf 1080994218401956012) (lf 15033983072) (lf 11879686309)) (node (lf 1417373) (lf 3293443) (lf 1417373) (lf 1417373))) (node (node (lf 10268876947) (lf 62128917192781) (lf 1695879) (lf 10268876947)) (node (lf 11208532131) (lf 128108474179749) (lf 1736876) (lf 11208532131)) (node (lf 62126769446929) (lf 62129856946257) (lf 1736783) (lf 62126769446929)) (node (lf 7084410014100092207262) (lf 3359031) (lf 7084410014100092207262) (lf 7084410014100092207262))))) (node (node (node (node (lf 1204357) (lf 11806208975238511067168) (lf 3375425) (lf 1204357)) (node (lf 14295441557) (lf 8855446076609906966728) (lf 1867911) (lf 14295441557)) (node (lf 15235080355) (lf 1062977070777794724) (lf 2031788) (lf 15235080355)) (node (lf 97318390276241) (lf 13577312605488242360368) (lf 1867983) (lf 97318390276241))) (node (node (lf 13221798021) (lf 125907840311429) (lf 3318163) (lf 13221798021)) (node (lf 10330428896601853558792) (lf 22951804950) (lf 14228324376) (lf 10330428896601853558792)) (node (lf 15369281669) (lf 62129453998121) (lf 105565599039546) (lf 15369281669)) (node (lf 1351829) (lf 17181909224) (lf 16644833376) (lf 1351829))) (node (node (lf 7379454317793297612932) (lf 876623) (lf 3457393) (lf 7379454317793297612932)) (node (lf 10478164982626875768844) (lf 6510321755) (lf 123155772080156) (lf 10478164982626875768844)) (node (lf 97318121824421) (lf 16040943843) (lf 123158187999296) (lf 97318121824421)) (node (lf 35737953443865) (lf 1153061709118423230) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 927837191354318982) (lf 15906611405) (lf 10470088732) (lf 927837191354318982)) (node (lf 53330676293649) (lf 1585320401457348640) (lf 15302197288) (lf 53330676293649)) (node (lf 8707655931444491223180) (lf 62129856897071) (lf 2031683) (lf 8707655931444491223180)) (node (lf 69823350956091) (lf 3211535) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 1335431) (lf 11806208975238511067168) (lf 3506497) (lf 1335431)) (node (lf 14295408773) (lf 14295916741) (lf 2031751) (lf 14295408773)) (node (lf 11342749859) (lf 1612345848116068390) (lf 12214362166) (lf 11342749859)) (node (lf 132503030800529) (lf 132506789224625) (lf 2031695) (lf 132503030800529))) (node (node (lf 1237127) (lf 6912811079) (lf 3473761) (lf 1237127)) (node (lf 10268893333) (lf 15101239449) (lf 131951596797976) (lf 10268893333)) (node (lf 56628540153895) (lf 136905372803303) (lf 14228602938) (lf 56628540153895)) (node (lf 1396149973103861798) (lf 16846119099) (lf 2031844) (lf 1396149973103861798))) (node (node (lf 647199) (lf 1794253) (lf 3219847) (lf 647199)) (node (lf 14832378013) (lf 6510321693) (lf 16644276252) (lf 14832378013)) (node (lf 1044928033423917192) (lf 7584194667) (lf 16644571200) (lf 1044928033423917192)) (node (lf 172627486793754) (lf 141304358969569) (lf 172627486793754) (lf 172627486793754))) (node (node (lf 14027071633) (lf 778319) (lf 12214919222) (lf 14027071633)) (node (lf 123705863938193) (lf 15772459235) (lf 139649252048936) (lf 123705863938193)) (node (lf 16040452263) (lf 140203907735727) (lf 14228717640) (lf 16040452263)) (node (lf 69823216705591) (lf 3424537) (lf 69823216705591) (lf 69823216705591)))) (node (node (node (lf 873787397950718084) (lf 1630403) (lf 3424585) (lf 873787397950718084)) (node (lf 3691192343) (lf 14832804037) (lf 11543969816) (lf 3691192343)) (node (lf 15369281699) (lf 1071984270166999238) (lf 13893025846) (lf 15369281699)) (node (lf 1532083) (lf 2056419) (lf 1867988) (lf 1532083))) (node (node (lf 22541666164741) (lf 12101532526851584983048) (lf 3359079) (lf 22541666164741)) (node (lf 720660063086346376) (lf 16711950537) (lf 11544002588) (lf 720660063086346376)) (node (lf 127005875298467) (lf 136904835899561) (lf 131953878499386) (lf 127005875298467)) (node (lf 105015642742935) (lf 210015244632158) (lf 139653412798566) (lf 105015642742935))) (node (node (lf 1302673) (lf 1794243) (lf 3506557) (lf 1302673)) (node (lf 12819112095) (lf 1008927827197264028) (lf 102265856147496) (lf 12819112095)) (node (lf 837765199746654370) (lf 132507057627309) (lf 1695939) (lf 837765199746654370)) (node (lf 1532061) (lf 141303956119745) (lf 1532061) (lf 1532061))) (node (node (lf 7748434236364146507923) (lf 1827023) (lf 1597575) (lf 7748434236364146507923)) (node (lf 1335331) (lf 15772442787) (lf 1597612) (lf 1335331)) (node (lf 62126769446959) (lf 9372026984762365821102) (lf 131954818023496) (lf 62126769446959)) (node (lf 140200551866551) (lf 3424553) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 11074117765) (lf 117111747322053) (lf 3359063) (lf 11074117765)) (node (lf 711652314142883974) (lf 990909030104334484) (lf 13087473688) (lf 711652314142883974)) (node (lf 15369314469) (lf 1908841) (lf 126456051843126) (lf 15369314469)) (node (lf 12282388643) (lf 1859763) (lf 17047388286) (lf 12282388643))) (node (node (lf 110512261111941) (lf 15638012101) (lf 3285391) (lf 110512261111941)) (node (lf 981886983952629915) (lf 136354475868312) (lf 13087506460) (lf 981886983952629915)) (node (lf 1384489) (lf 8855486620552901755048) (lf 109964048269376) (lf 1384489)) (node (lf 104465886920854) (lf 141304358887615) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 1433735) (lf 14027432133) (lf 3441023) (lf 1433735)) (node (lf 35736342732825) (lf 6510338079) (lf 11274936360) (lf 35736342732825)) (node (lf 11879686285) (lf 1080994217999302828) (lf 1867843) (lf 11879686285)) (node (lf 105565599924380) (lf 3416479) (lf 105565599924380) (lf 105565599924380))) (node (node (lf 10537312403) (lf 62128917192777) (lf 1736711) (lf 10537312403)) (node (lf 12013838499) (lf 1062977070778040516) (lf 15033794656) (lf 12013838499)) (node (lf 97318524526761) (lf 62129856946225) (lf 1736911) (lf 97318524526761)) (node (lf 9371810785588751483038) (lf 3424567) (lf 9371810785588751483038) (lf 9371810785588751483038))))) (node (node (node (node (lf 1335429) (lf 1441187619047669808) (lf 3408193) (lf 1335429)) (node (lf 10537312389) (lf 14698586323) (lf 15436144742) (lf 10537312389)) (node (lf 8338730055520019054755) (lf 1892455) (lf 17047060606) (lf 8338730055520019054755)) (node (lf 132503030833321) (lf 13577312604388730732592) (lf 15436734566) (lf 132503030833321))) (node (node (lf 7231862348606289805445) (lf 125908377182341) (lf 3375457) (lf 7231862348606289805445)) (node (lf 10330428900450345598984) (lf 188022797156374) (lf 123155503644696) (lf 10330428900450345598984)) (node (lf 8412490009117514285188) (lf 132506789404901) (lf 13087752250) (lf 8412490009117514285188)) (node (lf 11946721428) (lf 17114816747) (lf 139653010145376) (lf 11946721428))) (node (node (lf 1155085) (lf 12175328519692063703106) (lf 3482023) (lf 1155085)) (node (lf 10805813403) (lf 53332555816989) (lf 15302098972) (lf 10805813403)) (node (lf 92919941079177) (lf 16846282987) (lf 15302393920) (lf 92919941079177)) (node (lf 1405158271937331240) (lf 1153061708313116862) (lf 1405158271937331240) (lf 1405158271937331240))) (node (node (lf 10805715081) (lf 8707854109071898083468) (lf 11275395112) (lf 10805715081)) (node (lf 88521357631641) (lf 1585320401457250336) (lf 126455112319016) (lf 88521357631641)) (node (lf 7449468971) (lf 69826438324327) (lf 2031811) (lf 7449468971)) (node (lf 69823350956087) (lf 3260687) (lf 69823350956087) (lf 69823350956087)))) (node (node (node (lf 1335443) (lf 1441187618644951072) (lf 3522881) (lf 1335443)) (node (lf 7822122132367603810436) (lf 14295916693) (lf 17046757502) (lf 7822122132367603810436)) (node (lf 125905424130211) (lf 13208364209916567142438) (lf 13087719478) (lf 125905424130211)) (node (lf 7084346957107568115856) (lf 9445818464107210014928) (lf 2031823) (lf 7084346957107568115856))) (node (node (lf 1368199) (lf 927851487757353094) (lf 3490145) (lf 1368199)) (node (lf 10805780631) (lf 16711852233) (lf 16644243480) (lf 10805780631)) (node (lf 100616656707747) (lf 136904835915945) (lf 123157785346106) (lf 100616656707747)) (node (lf 1396149973103861782) (lf 1144052309766652090) (lf 17047519358) (lf 1396149973103861782))) (node (node (lf 647215) (lf 1925325) (lf 3375485) (lf 647215)) (node (lf 14832345229) (lf 121510733455517) (lf 139648446742556) (lf 14832345229)) (node (lf 1044931881915957384) (lf 7584194637) (lf 139650862661696) (lf 1044931881915957384)) (node (lf 16845889723) (lf 141304358969537) (lf 16845889723) (lf 16845889723))) (node (node (lf 7674638256168252833928) (lf 909391) (lf 12483354682) (lf 7674638256168252833928)) (node (lf 8265006124671624773784) (lf 15369789603) (lf 12215222326) (lf 8265006124671624773784)) (node (lf 16040583343) (lf 140203773485287) (lf 123158724870216) (lf 16040583343)) (node (lf 69823216705583) (lf 3522841) (lf 69823216705583) (lf 69823216705583)))) (node (node (node (lf 10000343173) (lf 1728707) (lf 3457353) (lf 10000343173)) (node (lf 100615582834835) (lf 14832803989) (lf 100065759117336) (lf 100615582834835)) (node (lf 11611218085) (lf 1044962122311188646) (lf 14228570166) (lf 11611218085)) (node (lf 1466531) (lf 2056403) (lf 15436775526) (lf 1466531))) (node (node (lf 40134926016521) (lf 12101532530700077023240) (lf 3424615) (lf 40134926016521)) (node (lf 1269787) (lf 16711950489) (lf 100066027552796) (lf 1269787)) (node (lf 6715398561535624495238) (lf 128108474212521) (lf 16644522042) (lf 6715398561535624495238)) (node (lf 104465887019174) (lf 210015244632126) (lf 16644964464) (lf 104465887019174))) (node (node (lf 1433745) (lf 1925315) (lf 3539325) (lf 1433745)) (node (lf 10671579287) (lf 1826911) (lf 105564391079976) (lf 10671579287)) (node (lf 1053944579064430763) (lf 130307497500845) (lf 1736771) (lf 1053944579064430763)) (node (lf 1581229) (lf 1157564758318907584) (lf 1581229) (lf 1581229))) (node (node (lf 1220629) (lf 1958095) (lf 13422362631) (lf 1220629)) (node (lf 2885984291) (lf 8634112179769926238370) (lf 13423181896) (lf 2885984291)) (node (lf 62126769446953) (lf 9372022478413690945710) (lf 16644636744) (lf 62126769446953)) (node (lf 140200551833775) (lf 3522857) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 13221601413) (lf 125908377215173) (lf 3424599) (lf 13221601413)) (node (lf 1253401) (lf 6375923735) (lf 109961363914776) (lf 1253401)) (node (lf 125905424130181) (lf 62129454243913) (lf 131953610063926) (lf 125905424130181)) (node (lf 12282388627) (lf 1728691) (lf 15302656096) (lf 12282388627))) (node (node (lf 92919001391241) (lf 13490495625) (lf 3375473) (lf 92919001391241)) (node (lf 981886983952621714) (lf 16846151899) (lf 109961632350236) (lf 981886983952621714)) (node (lf 89464347826474012186542088) (lf 7449976939) (lf 12885549120) (lf 89464347826474012186542088)) (node (lf 35737953558569) (lf 140204578824383) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 1433759) (lf 14832771277) (lf 3506559) (lf 1433759)) (node (lf 53328528777241) (lf 1008928926708908190) (lf 13892911144) (lf 53328528777241)) (node (lf 15906250925) (lf 1957999) (lf 1867971) (lf 15906250925)) (node (lf 1564735) (lf 3449251) (lf 1564735) (lf 1564735))) (node (node (lf 14295408787) (lf 53331750363153) (lf 1736839) (lf 14295408787)) (node (lf 15235063971) (lf 1062977070778040484) (lf 1867948) (lf 15235063971)) (node (lf 132503030849709) (lf 62129722695761) (lf 15033172047) (lf 132503030849709)) (node (lf 1581121) (lf 3522871) (lf 1581121) (lf 1581121))))))
set_option maxRecDepth 524288 in
private def p2374563 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11c2334c1ed0c16177c0d74667879e0e92332c2eb0b9d198e16684c28cc3021c03e84648cbf0da41d383c0835706ac0a0465d898a076c27e465b83b2075c25a455d833211a2241c5830aba120c2e5465985de086232bc2ef0605195607182088ca703841044651842e08641d0464f84d209b4173464d84de09b41da464b832608440db464983ca18822a9c5410aa513d600484f48c8f038c107414383ca182a052c193028605040848129034e06ec03b8091014919160db81bb01b2184e038809c8c23038c06e84c48ad30bac19482fe8acf003c003808e8ac707141074375862a0c5c0b683748ac307942afc20708b2156e1b183b68a1f002428744bd801212f22aac039064a050a29dc0090a75154e00980110012119a1fcc6310c41054e2e081ae800300041fc81528aa30cb41d2453b8022004c218450f8026004422844f58026004422644d98072184225ec013002211c224ec1bf0382124a244c32905d60dbe18082ff04c208a21a6c615015105d60ba834d0b950d261b782f10691120617683a084cb0994130829c873f0e7c14e447b84260a7200ac489002911e6240850e88eb118c24e4471891a13d2234c46d09b1119e23884bc88cb11fc2a8445b890e116a226c4650899112e242844a888f123c223444588ce1112218c4690861109623c842484b711ec12d421580620852117c273045d104623d841084b711d412d40138026096a004c00904b50046008825a802b158c00a450f8ab6005224ec49d002913d62b3801489b3143c00a44bd8a76005222dc5610029113625e80148897157c00a44478ad20052222c4d9002910c627a8014884b154c00a44118aaa005212ac2550029085610a8014842f085c00a424b84960052109c2130029086610c8014800310940004247889a091a1fbc41107ed10562258414884310c42104439888e111220bc44708710f6e223841680030f6c00043e78012184a114c2130451010e0158042850b09c4142409d805a027209cc02f027104de0178136827700bc09d422b842608aa1bac27706e903fe10c80fe85ef086417b42df84ea0b7a117c215045d0dde13b8376808b00ac022405187ce0142201c45b08050626177810682ff06240bf80648c870d4c182460982320c1221ec35f07090f9e21e83e6878b09dc1398318813306e40db80990c110a8e04882a286e70f1c1e2827707320d1c0db813306e519060fb81f900c918fe13e83868c7b0bac18a441b807a106a31dc2d905410dae1b58314883f0b941efc3df083d18e61cf81a6889f0cbc1d2430d861a10d42274637814e1854107463584fe08da06ac1bb037205ac06a46338382078410286318b8606ba317c1d70a0d18b61e985be8c5704bc2e241af812a06ba1f7c33506010fb622583ec87c30f841f743e587ca0142314c2b30b750ff620483fd0359189e08b85068c4b16f40a143f588960fd22dec5bd07e9188e13e82e88c430374104461780e6185a30fc0df007202a230ec32b05fd186e09781b68c33088c181461781ae02fa30ac5bd07d9184e0c0811f029a0bfc1808261003608a2308c32504fa08da0d6c12d0359107622d841c8c1f0cd420dc11f0299060608f8227060103ce0c0806481df03bc02a80f2848f106c123460d823a069a305c2db07711826098806488a70bac17e43f188a60fc2302c1f903711806099814c8bef057c0c8421f843e0c022f0c12f033a06ea06ac0d500c90f7e1ef842a8ab3045c27f45518ab20052293c2b90562166a23bc47f0afa0192237c28900e91146293846f0029062e0c5814e8883164c2ce83cd0b3509ee13d856c87f70ed41eec5f1084d0e0e1ce8300858f0bbc180427b8aa6181423c83fb011a005404584bf010a127c0d285d3074a0aac14c856f01be0c742e9856b0aa211dc16685710bea0bbc19a83310ae60c0c26d8575069617dc1d8845107ba10a422082c705d209ec172838305020b741b283610b97014412383e5089a106a1fdc6050ba611e42a983fb0a7a075c0ec85710bc2069c1ce839f032e0e9400a83310556089c181829d04ca0d6c12c82d487f70fec28881930c0117160db81bb01b202721fdc3fb03820acc24f43fb8c021714159849f0b960f8e04a81af07c60fea303c40f041d0a361cd828d0601172e07185ca8c0b01fc0cc8601834e180427b460386620e92300c1230ae117d619483a48ba715c42e985f48bff0b942fec40d085f10c421745f988a2114c21445f58aa611e42bb85710ada17d40d3807f011a005417785f90bf70a6418045f9874615da2fbc1770a7a075c27b45f5873a06640cb8015044e0e8c18045d5876e11662ea84588b8b064c0ca85c50a210ffe1f083fe8be70cd417f45f188b611622f7c1c504190f8e1f185ed880a082221bc437089611722f5c193037117a614483a08bcf0f8c20e82a28bcb0b6c17245e381ba083a2f0c115024a00522efc45d07fb112c1fe45dd832604cc0db831706320bc40b783748bb711742ecc44b083d175e14383a08bab116c20245d3824613da2e8c2cd05c9173619885cc8b9f0d4c09182fe8b9b0d4c17f45cb855615ba2e4c4070b8f114c22845c583c214a221ac45b0869170e20285c188b60fea07fc0ff05ed16fe19c83a48b7b112c204440f87c2103a165c0ed01d2019212bc257002909ee13d82cb05d10b1e16382d905c9) (ReplayFast.packedGroup 6 0x5c4255405180a212421fdc2890c720b5e086811b042d084616680e1042105c618f827d05d210a4215822d0b8e10541d88231043605c2044c181044e022417682d3059e0022163c02d005e06ea10fc27d043d07be1d183cf007a07bc10082c705ae069c1ce8199032e119c2a181810a8d0b5e2a1808d00fe0a6423386790602151a163c1c10a360a040d38517011a01fc14c82c708d10a061ce8199032e0c0423482270a2d08ee0cc807d034d087e06f82cd04230ba42fc83b08403045c1e241ef8c02064c0d381ef0402023414c8211005e04bc10c82d684231714015814c84030f3415d414b829601a40c841f1826207dc0db41ef879a01fc15d40d7833a186a044c18101120e6c14e407380e6035a0b7c1b7037603640b741c7813618120bdc11f02a105c61a584950c1212a2061c11d043d00f601e817080a3076c24a403d807a0abc108833b04020de41d98103027a00f406181a9038e100415a82af040207640e881f3061a164c2bd847d0b2e130c0bd82db06c60b340f781f107f60a0402840c3818600f415782118a860cec333859c8187199410080c303a20c340f682b5055e07640bdc4c30b26037c10840c3876608ea02ac1d309f900f610080c303820abc28b82b50b26038c0ff8379055e064c0bd81df037206dc09781310b2a0cec08e866f00e2119404e803d004601540a885f7060905ee19d83a5056a07fc1bc83d7055e164c2be820b080e171c2ca811d0cde11fc26182cd07620d2c182817b09f51a06186866383a613ea2e5c1db09f505ee08b866f067608fc0118151029a06140bd423b86f20cec081420186760e9411d82af040108ee11d82af0b3108ee2e5867d0475172e0b881c10b96198c332c2af0a2d198e33782af056a164c07182db08fe130c10885d103be109c2f582a3883a0a8a23fc47f00fa18ac330464b8cfa140a300c117023a13fa1dec3bd0a9e0f2c2a545df87a20f542a540c38186172e08b82af09f513d623383d300290f1627981c109dd07d62a781c10a4506ce08b84948187030c0b8c2af0949030e06182af067605c40a8803d029607d41d281b3077a0f141e5859c878b00bc2a5858b0b72070428f812f026219042f58015013601921dec3cf07a616e20d9c33b074a05c40a882b501860abc01e814b03660802101c54507a6168a100c54307a616620d9c201040607040d942118b26130c16d82cd07ed06ce28b8593025e19bc16d83f708ca01f433140c386760de40d983b30186040e27a83a4818706cc157833b02e2054401e814b02520e940e883d5047e0c3408181a703ae0764108808f00e217ac2778593012a07b406185df0c15040e1ce810303320b5e180844a83670b5c0d9823b855e16720d9c33b02e2054401e814b03ea0f3c157857d0a86070428b817b805e04bc09886410cde01942f5809b011e076c218417583ae13f2061c1ed036502e60bd80c3076202e40ba41f5867601040a840d781ae0272034c14b00d205320f9c1f3016304cc0c981bb005a0cbc2e282b9016208bc3008317023604341ca865083e704cc0c981b703760364016832f089e0f14038866f0c96045c0fa85cb029e08ec1de81f302dd08ee11d822e83e70cbc0998193037600b41e2844f012e192c0db80710cde045c0fa85cb029e047406c81f300ca010411783bd0bba0d7c1e884b50a0e064c0db81df076e117c21784a90b3e037c16d85d083eb07d40ee45cb832604cc0db81bb01b203cc227832f0bba08bc27ac2b507ad130626084f4884308b416d8420884706b40d784aa864f0c9c33243ff834e005c021436786ce172a0bac34f02e906c604a822d054a108c1ff81b087c3038c30580a707c211821fbc3b907ba0b920d5c1c307c20fdc0d580a68cff0f2c1d2467d879616fa33bc22f062910de1b1843685c714dc171460785ba0b642e5438586420d941c245ef8be20ee22edc2090c2a029a010c017004205322e1c01b004a05322adc0df0ba10ef6197831882df0ef40b781fc886f156c21b830e8ac70c7c11682368a6f0f7c150453581c605dc2b145318772176c153452986620b1a24cc27d05cd0bf62b4849905f91356303843285e30bc41d044b98caa179c2024499804a08a216bc33b074908361e083c305ae077c17385fd0419114613e8325070910ee07185ee88430c2421d834d88420a82186c52d069a0c3403f808d08a10d3629b867d0a620cc419985350a52170c26a852d061a021424c8039011612e403b86770a4a071406e834d0bc519f6186852d0a620a6417781150601170e2e185368c57065c31545c38b860cd429845c38b8614c233cc105029605341578069008517ee14c83048b870c3408e852d00fe023422882ef0bf515560d685c304190c36186852c885b0cd41d24205881208121edc3db085914260e281770aa90c3629885370cf219bc28482af0a52069c1ce8199032e1144113839f06020c0c161831d06520cd41a5853309aa0ec4096822d061919ee17583168cf3048c27846258c4a083a20bc0390471063610583870872102a0b6c16b02da0f0a079c18d01e501e60c985eb0376077c094820d0616105c2054035806a01e4054467783ae13c233ac2db076919ce0e186688ce30c5c18a813782da04da321c1230c850fee1fd82e28cdf064c0d345e382ee178a336c1c3038a142a335c199032e)) (q (ReplayFast.packedGroup 6 0x109c15181b88493074c282423f80f6020c2384201826a050e0ed8504826b0acc10081430a860acc2c982b30b3a143c1598595065a0e9409a8193058e0bac18a83890ad2114c0928213012e17ac0ef82650985050e1598543056608042c982b30b3a0ae413d82b30b32130c16d80e10932109c2f881430d01080615985ca81d70ca410040af815e03aa11cc459028503ae07580b2826b0bcc09a413b801e04ea118c07f011a1942114c3a70752004a111c37103ee0f220fdc1b5078d0776075806483930f2c1e685a283230ca433d418f8752055a09ac135062d026616380d5013106260bb8450830f0e9c240417f874e0da41e4415987520c040abc2270446096c00880130425053617783a0827704d4117410f82da04e2083c4bd07aa0f3c2d34103843608e2021c0430a750226021808881e7010c079400980860022008c0430021004e021801281ab010c320409980860262061c04302fd02ce02180d48157010c2ee406580860192038c0430595018e0cd81ba80c3053c0a681170321016610d822d0461010e138858503fe061c1bc80c300c6018402c827504ee163c19a80710156047400b810703a607ec087814d0166010c081823f07920e54180410f81860cd408e8017031e018c124813b020a043c180815f0532054411f8228820f063c0618335030e0de4031825304920d6c0a5810f0275030e25184de815716142c784a309be047419a81a7073a065c0cc827304c21042038c25104a60924038858b083501c60e485850326128c26f811d034e01c409780ab082202342be40ab80fe15f2038c1ff0156064c25184df023a069c0318253037601c406181db010e055c0c484108187064c25184df023a069c0ff81dd0186008419a858e8187064c25184df023a069c02c8411011e0bbc08380c302b2010c0a440ab8326128c26f811d034e020c040807b03ba104409782ef020e06ec0ac80ab02910a8611682a08947128c2c7420782ee081a251c58b09f215f4159824904a2094c0ed84c10bc615042c2852b0afa0aac2c080e1059a048c0c384d50b0e0c840bb80610946071417e8575080e103428a85c7085e19bc1d882e90c260dec03c458b83a613e226ac18f0b090e4613e84d505d10e3e084862484e3178c2a0418f865217120c3c58500b2177c2c5827104ee163c198839100c60e3c1e98187031e173c091839d034e17ec2be41878b16163c13b82710bbe0cc41c8818709f117be0f3835c8bd3078432942fb853a0bec012823d0455178e0eb84f88bbf162c2c2835309f109ce139806304ee0e740c98197062a04ea2e2c27304ee18f22bac0dd0c65043e177810e863316a418c859e821f043c2f9455d856a07d22acc1b10ae9044e08983570c31155627181770b4514ee1a8853a8a63138c26d84d309ce124c16d822d012a14c229dc3570025143e15c81f4897b153c1e68544897316bc1e585aa88b700dc31a43e7832e15721d7c5af03ce146a1aec6550bde1012132c2cd01c2099212bc65104ae09541d7428183260a021acc359049e0d721c5c2db09710e161368606866f06fc2aa40d5858e0352130c26107cd04c6006813081870cdc061417382e60e120d8c1c30361008e1c5802282df027c0b742038bbe080a226c08b0cc10d261d38348885313e429d441b8a56143a1efc58f09790f160e9850686ef00ec307816982a205a409d423184fa0c7c11841b1825a06c21b1c34b07610c660d9857085fb07142f14261866e106a117c2c70b890806175831506ea093c1a182fc83eb00c4117406980d2010c0a6416f82de10b420041b3863e0d8c210402382be0d0c1ad4017800e005c010802302a20c040b482eb027505be058817107ae0aac23f40b182e20ce431685bf07a206cc05881f50bee11fc16d816f04c2076c1e2416f8402156c21485c7059a05bc1d8839d0696069c2fd840084c312dc0e084ba82df0b342ad84290b8e0ec41a582ff080104c6007862a816306cc2df83d10c5a0ce40b8803d07be0aec2ac8193058e08bc19c83d1016219bc08e8117026207540b78261049a0a1c167822b05390986186819304c20b0c27e84f301c6141c0f2826585b60fda130c26104ca0ebc2f4865084cb093c12b822b05120a72130c39b05ee0a740e7c24f045505be099816f063104c6163833903e60774226828904ca073c14e822b049e098412e8130839f073c16a426584b20eb407f85d6839f093c132825f026303fc1d081cf036e04c40a2837707211136109824b04aa085c16a829c816301fc0458447016211e4212844d08b6118e16d855b045a14da1ffc41d05410f7e0c9810d025e01a41ff40e584fe0394174434d87be0a9a0d9c34d08c606cc33784a500fe023431584748ab3046c046866e869b16fc01e8463069a12ac2548339023a15a417583890ced0d360b884b1092e18b424d81e70b7e0f44253803d093e0b6c305822d069a117a1c1c383034d0ffe1ff814c81b306ec06c81b68803151c0e0851a82e310040b8842d007a17e42a381c10a36156415585948ab30aec30d85590cdd186e242807f011a18ac22545f982e210b40eb84fe8bef14640e0854488ff145c0e08542831b038c13e818c837b00b401781bc880305c40f7c42d095105c601e83cf07960f340f7849f093612b425384a900a20cd408e827d059a0384108834b0ad2) (q (ReplayFast.packedGroup 6 0x19ba01ec0f3007901060e082630a4100f6020806e800300f402880010b4a02241bb85208113064c04980b7007a014400085a501c60b6c044835d07ee071416684eb099a0474060c08b034d02de01e85ac8003024c1548000812700f42cd4089807a1042034c1930c8a017c0b586130bd500f600082af0002014404f8089007a01a2044c001055e024c034c08900a2164c03482db06b6038c186835d0a2e07540ef84c30bd6174404880a98bce109a049c001055e03040284089856a0002034c1e5021100d60a98518802f12dc0d884c88003005c000852103ce01440e0850502a6101402a8208805b023403f84708003005c03480eb002e00b4186857709d6022428282510a0a01440f28039038a122c2b280dd0c42176c20284090122024c20185f107da0fd41db80350152064c03b81cd039602dc0b3834108de000407a80f701f211c4284813f044e16dc18e864281d7005c2cd40ab81da02ca044c0170b5901a62cd8051013e14140c98117034e023403f813108e1015606e8250805b092400bc0ab00a201a40758055002e0c3401681ff02de079416581ff02de079419a8519035e170408e84050c921314044808b0476069c0cb8478802f07fc016809f07660cd42168021023a06541eb802f034e0a6400b807f060214a410c402d813e0ecc0ff802d017704c404dc335023a19bc14c808d00fe0864180405581d601a4055805103ea015418681e50136098c1c5819b06520bac18a835f01760edc230840f0caa19720cdc1e50379026e0f2809b09c6099423d409b83ca07d404d832905d60c541af80bb038a079432e81098472195204dc1c503ca0b2c0e2856f0b42094c191865d032600e40e281e501ba18842ed840f012208d42f582e50376086c0b581090a5204e202ac1f500aa066c04f809b03d214c20cdc32905d60c5409b867105fe0c0414681a1033507a602a809b04c606f616580b18ade14640d885a0813702c40fa81e703d607a426985110a1a11ac28c81950072038c04d851d06520bac18a81370ad20a34180819b86860e841d6815681370b6c1168323058a0b9c210827904fe0d9a02ac1f501360ca4175831506be015205dc0dd04f6175410440558176015416d867507ba156a04dc1d50336184404d81bd09660714165409b84f60824202809b00a909ee0e2826509c5066e0ea80bb03be066c15d805504f6136c23184e684f718440ef85eb03a609ec04885010072029c16d822d07fe0fa215dc1c50372136c27184e705b608b4048834d0ab50a8601c80dd0c6d098e0ff81c104c103ae155806980d2014404f82ba813717c4305406981560144331830d03ca01a4060826301361382034c069013e0ecc2b68599004204a407583b90b2d026e1d98599013603ac2cb4275812218da131c3d10c0503060e284e0816319342bf845f01c6106a055c0510b2a0aac2cf82db076607fc05583af08020d72055c0510b2a098c27282ab0b3e0b6c2b8809f076607fc06084c703aa0c340f2835d016202ac13a40c185b603042ad81f3084e16a420e82a084c715c40288039038a0aac2cf80e305b6098c1ae851b03be17ac04880a707da10ac27f85d109010b1631d82c5083d0b9e17383db046d0e2e27184d306ef0b6c0e085ee86b7079c04a838a864f023403f801485cb064c2f581bb03be04a410485bd027d0b2e16d835c84c7079c04a83e084270094109419f83fe0adc1ad4135811a01fc23a405180a20ecc0ff8135033e014602884a5095e12ac13184a9064e1252131c3b303fe0aac1eb85f5095101461d981ff00a20d6c0cfc2b7055a166a028c4a5095e0144157849f0556129c07082cd045a0b6c29b82e4802700240098650815702ac1eb844e823f047c1654017823e005a055c4510155042e006810a8277067409d4075833e01d2130c66d06ed044e1778112803f098c00f414983260f9a01fc03f029101a61e8842c80430cd408e806900420c6413043b9863e08b421b429f83a6140211ac41908c208d414f83b8814b0fb41fa80a48903076c26340eb856a03aa23dc4b303b6134205dc1d303aa12d204dc1770abd01d604d80bb00e90086010806881d71574075445983b612ca0b4c1690b850cbe26381db09fd02ae197855d015511461e88550883710bc327441183ca14141e3c1d306190f160ea830c86ef05bc26942ed85da0bfa1adc1350b760acc09a859c860b0f1429c422186660c1417f82210cb10c661ce81a68597001c1654317833201ec0d342cb866a0dda128c1db0999082e33581a683fb17f410541bd83aa131209ac2cb0566169416582b30a9a04d40de82cb056609440fe85208597164c2a181bd026a094428b81fd83ce09920dec5cb0566050a00fc01f0455018e1948062826f0c5c18a80fb026d018e1758671062e001c07d8488805b00b4017805b00ba06f403181fc85470b1c328417d89ee06cc281410b821605240be818500c909d618c85aa83bb085c23d40e781ce077209ac13504ea09de159859c84eb16ec09ac1350a9a09c61598542826b04d413882738566164a138c5a5026b04d413982b9056615b42cb82db045a172c13884c284e704d416d85b30a4e15dc116814304a209c607085370ba1094e2d185550ac1094626682b309850806012829c826b04d42d2854d0402133407085bb03260b6c13285d103be) (ReplayFast.packedGroup 6 0x17d40454031891a00c4017819081930cd424240c785661232030c05d00a600bc015806081730034001800b03ae10c205bc00d0006002c05b80b908ce000424740bf863a00c40178323090e19ec24240b98cfa123205bc48d067200bc015818a816b11b40018149058d02ce25684e90ab2147a057c0e1017102ae01d817a81170a7c2d985970566165c2d9808b05561682045c08b0a3a02bc2a484ab038200042da85b3015614cc0f08655080a17042114097850e0a4c04b408b8b66022c2d082ab0b2d022e2cb848701160acc05d85a88117022c2a480af83ae1402045c4e7000216d404585b10796180c2d4408b800216d400284c902ee02bc0458501024616a2057c0e1074a0c7400085b505660abc25580ab0ae6071401c80a50812083a045c5b30326069c04584c900ee00042da8487079616c416680af09560bf40e28597080e102403f85c707da0ec430f85a9069608842b940af8326069c0428596807f0674097803f0131022e04585968157139c25580a982e200ca04ec0430cad025e1cd828901f2085a049c2eb0c390226113812506320c0a03cc36502560c3a01bc03702f2050203ac35706a2154a034c54b00d20cc42a3407383b612ea034c3a504e2126c03484f3077a080c0e9806b0a4901a62a180690a8d01c617785cc80d7142c334867302de135a034c54b066213cc09183530bf619ba033c0a90bc9017e0cc819708cd008e112802302a1015e071813e80ab0d84184405183261832012c3350c1100760c980690c89006e000859c8033006c0b4400f83c206b2002c08b032600140d381db001e0a74144801901f608bc15985048033076c036808b032600140ea800f053a0a1c0d382c70512007c1fd81db024e006400e805103ea009402a4051815e014405a405585120af402a80b7013a02ac068405581d2181403980d0804b022c0c981a7058e0014007829d0512007c1fd81db024e007414381d505560acc02b80d100e6181405f401f824a0152007c193058e022c0d38005001e045417c82130512017a007c08b0326069c01281db03aa0b1c002806b003e08ac126825d01ae019c063812701b2003c03c80d3013a07dc073406b855e050a02fc29d030e063c1d04055822a085a028c61701a100161458004807b064c151400583b60b4c16782d10326022c01e8051001e01d400883a700e20e84049834507920a540024051832610a41d3807107420d1417a806b0a0a014400181930566043c117813900be07dc02a406b83260b1c10c403d83b60b4c1678193030e10a2002c1f90116002c14480d5053a00f40c982d1011619bc007800503b2076c064812708de025c15e854702e204f40ed80f4807b022c144829d05a60b3c0088193074e0e841a282d1001e002c00281d900d60abc16f83c107b20a0c0ed80cf007a049c0d3406d855e141202bc06b050e0a241cb839b00ce022c0ec819303aa19bc163822f03b603340658217004a015c07880d30165015e02b806d02720554044835904ce0d24009406b80ce064c0354071874e0bc2035c08b034e076c0668201024d019e04581d9032607c407581a703b6031c06680e700e20fec08d810d053a0774237807501ee03c415e806b00ce08f410e814f036a04cc04980fd021605fc008410b87520b0207ec3d906e5024e16f82bf04b2024a07bc13d02e213cc07ac11d09290366163846f037603ec12540d78326034430b81db037206ec16380d501f6049c0a2814700dd02de1448287017d01e607d80fd036d01561e483cd05bd00ce03c803300aa04742728193024619bc046807f088a0bbc08982290bae0e8402182930cad01e6019811d08b200cc03c830d09a607841fc403586a20bb2019c03300aa047404f8035026203ac050809b011a01fc225403580aa00cc08e8079061a19f408b81db05560abc30880350212146c19a80b681730b3431140b7896e147c288851b043e0d2c14085fb034d00d605b80350bd901e60e9811c80ab0474270805500ee01e4050c1170cdd01e608e851703a60c340ed81e107f2130a02ac4e1006604742ab847d0af60ecc33e81d30b320c3402a851703b6130c0f980dd0b2e052c22082cd0142194c07a84070812103416e83f10b8e0fb421780b90762028c174837b06fe024403c40a181ba077c0f185eb0122028c1f583ed07e2171c20480b9041d01560f081af0b821014104859501c61104216403389d60474019811d00aa028410484050b8206bc29040a18a42059c08e40338b36064c08b81db034e133403b808d00fe0374238812f0bc2035c06c809103be042c01980f7014105ae0ab830282cf07841e3410f832608c43378127000a043c117414b885a165208ec11d09a104fe13e843d041904760a5850502ce04fc25a82cd09f6038c04f82af09ee188c10f842708660d2c21a840f09fe191c010811d0ad20e041be8129061614020b3c64b0a0905661ca8158829714140b381ff09a213fc33e8335032604740f8866f029604bc226416789de054c07183e303c20f120a9c505027f13ec15584fc821307841f140f980860c0a07bc615041103d62ff8208800f064c2f581bb03ee04e4007800701f6023c33740f380ca03541b883c281db0cb433f406980d204e2075c193058d02de29781e10a31024e17b83a08027096c008801281130cb41b540518236)))) (q (q (ReplayFast.packedGroup 6 0x13fa02bc05709ee141427f8333018d015e27f850500ae10b426840578a0a02fc01c815304fa015c21584150ac6032c27f405780ae13cc0a980a5059a196a052c05709e6054c05f862301be196a02bc153017e000405c850709f613440bb80b100720c9427f80a5064a00e40bb81c501c618fc02b834b072a0e9c1d48157071e0c0a052c0bf017213440e2850502a6038c2248443081e029421d81ab09dd02fe05f84fa818f0e9428240bf8a0a0acc24a40b7816e141205dc3d3079e05f428340b98a0a00040548506816f0f2c1e98507000213ca029c28900a500f603f808d007902b631380b7017202b4258859d0cde023403f8131001502de05b80b98c5e153a05bc0ad0962010405b852302120c1205bc59d015a12c405b84cf03b2153c07180f50b7502de05c80ad0962037406f80b70a9d02e62dd842d0b5d02de07c85ba815b18a42ce400789f6001c2cd402f86da00ba003c0bb000e0d2c0e9852d0b32165409180f703ae150c0ed84c3085a13840bb83210052145c1d2866f066615b405b81df0bd6024405684a5038a0a8205bc1770172129405b80e103fa02ba05cc0dd007202e2014c1e1037e0ff410340078b36001c0eb8543074a00a427081c5094a02dc29381db0ada130c108827d01761662014c0010b3a166c33e8171067616640ed80b70ada130c13e8210800f001c2ce8001018d001e063859b000e145c05f85990052052c27040298b3600a42ca40bf8b3602ee3018594800f166c1d280070b320cc42ca40078b36052c2cd81db09860e942708177017e0ec42ca82cd066603a405b856d094a001c06e803904e900a609e81d30a5a06a406984a50176076c26180c702ee02dc070802881a7074c29681c303ae150c0f08631040d031e0eb8542817f11542178457081e166c0ed83a5098602fc05b84a501520bf427040bf8b3602bc2b685270676129429a84e0806300c41c940a5874a0c7405240bb8572008a05bc0fd0b35022e00081770066141a025c04b048d013e02583e4809b03ec06c404b8af604942b5858d023a09141218241009e013402581f5024e128405f83a50176022c26e80b70906033406a80d281171284136826b0b1a031c15380950a2604c40458582817f049c25081250ad6163405f84dd016e03a42c1412785661632092c2af0b19047607a858c80f30c8403c40a9813e02a208dc2e107ad046617082d4821f0b8414240ef85c203ba083c2e105bd0056156801481fb0adc00a40f987aa005207ac2ab002903ce1e680148187046404940bb81760054136826f082610542f8842b076a030c32740d5807209ac13484d90466162410d83890219032607a81b6818f02ec00a841d0bb2109c22e864f0c9a030e0718591079e14fa05fc3350b0502ee2c683cd07aa1644000853e816f09b4135826900720c8c11b83ff082502c628284fb00cb0abc27b4063869603da00ac5a5002a09cc25340238a1e018a010c11d066a00ec1f781f50126008c069401f837e081a00ac5930b3e0abc0fa802101d2033406980cb002a007c1d08193016e0604032401f8512007c146401587760d1c2d3801500021512032c0cd01d20abc0fa811b01f200ac0cb8299034d0086157856f045a027c058842d00ca008428c812901761514083820303a20c7c18681ed086d02ee04f80010152169a058c2af0ade08b427180b100720c8c0ba8545000207142d380050c22025c0ef80b902ee15540e48602817307140528204816f065c0cc8478815304f405440b5821e00ba053c62307b6136204bc5eb0122029c1f4841d0549000e0018096803f000c00f409b800603ca045c0030135019600180ba80c3000c118405d8006095a02dc00305ad014e0018216807b000c125403780060352018c003018500be0018064805703340748300802b0f4c1d180fc8017027c2388001088e002c0e281710889002e0018001088e11c4232809f0432092c12a8215006604f4225800b007a001415582d503ba007407480cb001b0eec069400b800611a410a846508e200042238033027a08641578425036203e4074844a8007005424680c9001a002c0018031002a00bc015814f030610c2018c015016e018200ac48d001a000c0058053002a0abc212402983c20cda00ac00b001a000c01480150062014c2468445016a031c23a81b1023d00a6001800d001600a405c8466806300c4246800d0006002c00a84f507960004223403180060034005848d011611e40148467079e111c0d9803080530034001800b011611e413e8445017e014c05a81bf02ee016c107840908160fd421c8189070e0cfc018812d02e600dc02d820f081a10bc00680030016022c23c847300520e4416483850931016e00680030016022c23c848d01c60acc23a405380ba016c02984768117123402e805b00a60aac23b4031890a00c4045411f8aa2022a049c09301150076183801c80330c1c00c4007860e001a079c0f3011503b6076808a81630c1c0584017860e005a08ec307023d046e09b808a80c7018c04541158276022a087c22301150436229808a8217122404540ff83e6022a07ec375011503e6338808a81ef15a404540f58626022a078c2f3011503ae183833c81d30ca404540e78656022a06cc3070271035e18d808a81a70c5404540d18622022a067c30701fd0336175808a8197) (q (ReplayFast.packedGroup 6 0x7fc0328017001e0b3406381250172009405980730a2100c61448397056608bc147816d009a069a009c011072e0acc30080a902e201e402d85bf01aa03042488497061a078406c401180260acc006802b000a01941d083a7075603940178011011a01fc0058229055e0a5c14c803100aa003e007830c80630e940d2807701ca1914098810101d600c4091838d04cd00c60328117008e012401b81b90122139401881c5095100c601880e1059a03141f983ed014612a2018c4bf092200e411680e3012d00be063816a8023019400680e507420eac0028033014201940ff82b301ca03bc00683a1074e004c01580050cde0e9405d810d01f603f4157800b01d601140e38011005e097c12e829c805f00c4037802e80270194006802b0566004c08880bf000a0acc15783a501d6015605484a88027004c1d3822900220024005401380260d0c045402b8752175a006c02b001a0e6c002806501ca015433783a5018e033c127825902320bea02ac00500ca00ac07280790066031c0d34033861a0acc01982af0cfa003e01a809d001e005c2f4851a801f10142e0800f0a3500ce18682b3006601542488497092607840b880da80570e54015403583fe127407c4017897e005c248400d872a0014032803d001a00ae030810505de00aa019c30d0a36015401484ac80570214032864500f203a4186400d87360a7415781a7018e02ec0e780ce800b07fc032802b0326001407f82af006600d405d810d00a601e40d280fb01fa0acc07780450016071c0068395013600f414e822b049a0974083806f0169026e1ca80ed074a026c068806f0782043c1268106801b064c0e382af03ea00141d083a9020e02f4237800d074a03341df80c8819b07ec06b400d8746003201ac19301ea19bc046807f022a002a019c0c7006900ae0668033018e0a54015403380ca033401e82b300ea0104019811f055e0b0c07840cd819a0292078c57100e616aa066c06501e203340cc82b3001602341cf822701d1002e0058474819b0acc03280cd018e03a2066c0e9006b033401a40f180ca065c08680f101ea00d4074c4a900ab015428d4035805603a401a815702b2175a07ac085034d03ce02081090a21019607a806501e6001a032c0f500ca001a07cc261092d010e02182fe8037006c2a1406580ca03d42ce406581f2000407a854280af019402b40318062015a001c00300ad01c603880568143028402b4035806a015a092c5cd00ad010e02180568227044c02b412382ba015a090c16300ad04760af8056822f059402b40498092015a088c35500ad0436088805681fb058402b40fb82b6015a07bc18500ad03960ed805681ab16dc053854b01a602a425682b30b3101661a580c70605009624d84a5004a0162061c35300ad01662568331000219fc2584025804a0abc24f4025893603542498057059a038413e82e9042210ac1a58415004a016406140d5859a126c0708177094a0abc06a40db800212c433e84ad094a036615780f5093e194c2fe80ae81ab0e4424f40d38b72000403440cb8b5e00042a340c78246015a05fc35700ad00f601e80568177048402b40a783ae015a03ac07503de124a03ac07509510296186807983a6015a03ac49700ea12b419882950c86015a03ac2c300ae048c0e98093061901ce0e280e300f1019600081230b5d00f601e8001014a0f2c03981db00ca071405384cb0972074c18682c30172147c337829b052201d419340b983c217a41fe840701ee171c1b140a781c60b0c29a840d085e188c15785d280cb01cc052803d03a60c341e582c301720acc2568093092e19bc09a829100ca044c114409383c200a40318092813b00cc2494073814a00f4039809d0566124a04ec03300820a5c337407580ca0ea404e4073814a00f405482b309520cd414b8295070500f60eb8271093600f426b8073055e14f4034821f0a8e0d2c14a8024807b075c0348271093602941618547007a0b3c25d80df00ea0d2c10f80b080eb09c424d806901ee0abc29e822d014d00f60eb807501ee0abc05d81db0cde0464089803c8177142c138849b036214f2052c123022e075c05240958002038c04a40a58586029405cc2b3095102de138849a814b02942a340b1855e14f2052c00101c60abc04ac4e50ae212e40e2807982ee0e4202ac0e3009f0704084404b85b20b74116831f04fa012c0c4817306c20e1407283db08b5012e18f843f088610d420a8055009601e422d804e81270ec42e4801e80db0da4036865e81170f04036c3c301b6041a033c601012501960ce814c80b70a240c9805b034e0214098806080af13fc05f80570a0a019c1e784fb00ca12d427980b909a202dc281806d0082022c0a980e309de0abc27b832500720e3c0ea84f10052078407b834b0319019605f80570a0a019c1e784f30172134427d80b70a06054c07182cd05fa1034217806480cf015c0a980b70236196c03684ef0a0e054c05f82cd01be025416d806680db015c05b815300da046c27d80a500ae02dc281806d09e6054c05f80b909a214d4206842f09f6038c28280658c460192052c005059a12d2036c1d90a0a13ec02b80b70a06054c05f84b5059a037c03684f704fa188c10f84ff08560d2c20a80a501fe03a408684d104360c9420b40a580ae141405d815280af141402b85030c06) (ReplayFast.packedGroup 5 0x160028007000a0024053801a8013003c0058005079e0f2c2cc851700220024252800d000a019427085cb0ace130c16682fd080e16542e380c7076200740314011800a12940548542801f002c0068005013e020c03d8149001e180405380b7000202b428b809901ee00fc232400f813e001405380b7033e0f2c2cc800d00f6020c040800500ca119408680110572042c23e8557098613842b682cd04fa08b410882e3069e012a005c0a5001e0014252800f014e02dc00b80050796004c0068065010201ec232810d09860b342cc800b09c2024c2ca400b83521654177800a802f0004002859c8027003c006800501061292007c00d002e004c04381a9000a003a00bc1a9001a001403e800f8b2a027c0028065018e029c03c8543003611fc18680a9001e0272009c09f001a0014072808e801b029c0068011800a1652006c011001a04f40048005018e01e415c866f034e0c34011839d024a16640148516802300142ca80c700f20c34337800d0012001403280e5001f04f401a851709860b3405c400b85720cd4005400d80120004002859d0b2a138406380a900a20cd40d384a50a4e0e74005c02106dd00262a1800580ca001405380e500d202dc25d8009055e14f410f85470696031c0d3808900bd0026053800501620014053808d00fe119c0d281a301ca12ec05b80690012019410f854706960bbc0018187005600ba004c0a70012031c065400980f2029c004800500ca02dc186854f0016064c035400b8016069a004c00500ca0394053806906f2046c25d800909ae10b4065400981960bbc1668069016e037c157853d0072188c192821f04fa10ac02c84150205001603281ff0002001405684ed01ca133c16682770962002408685af00e2034c03982af0af10026002800100f20c3407284cf0012148c0c9800b00ae19ba005c08d00fe0172004c065059a000405684ed037e16bc06380b8800b003c006819703320acc0058195061a064c1cc839d000a01941578011058601d407180410152027400b82cf05a60024079806d00e602ca008c00d032e0664159800b011a0e7c113800d03260654002806501ca00ca007c00d032e0664159800b017602340c98195000a019401e839f055e0e8c113801901ca003a006c2b300ca03940ff800d015205c4248802509510036009800d00220a3c337401181760434029400d801a00ac0098065002200f41e5800507420e9c15783a300620a7400e810d008612a42728065006e03c2018c157006200de03282cd065d00c603280950951004e03c800d006e0012008c00d000a0acc008801300f200c40728037855e005e01a809d061a))) (q (ReplayFast.packedGroup 3 0x14004400d800a12ba004c00d0a42004c2db8009014e01e42a6830d005213ac30085ad001e166c04282270415003e00780130b6e0024053854d00f20c340068521005216b42758601034e0e743358303007604840134009814e153400480c70b59002600980110b6e003429080e5062e01e40048471061a07842cd82b10aee006400f840d085e02bc00a401989d616b40738067023a02aa008c197021a0042009c0130b59005e07280088027031c0618317002608fc23880890b35004e06381970023003c0d3400d801a003e042859a801b16b4063866e80030014000854c801700142dd4009800a1332003c1970299) (q (ReplayFast.packedGroup 1 0xc089800b000d0026004800c801f064c0ca830d000a003c0278520802300142d6400f81ba005a005c00b001e0f7a005c3a90015003e1d3800a8013) (ReplayFast.packedGroup 0 0xa166c0028009014e153400780110002031c0d3802d011a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2374563 : (runProg 5 (evenMask 217) (s2374563,get4 s2374563 0) p2374563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h22 h43 h58 h60 h62 h64 h90 h92 h94 h108 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u50 := (R u62 (R u58 (R u57 Z2951 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2952 57) 58) 62)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2374563 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1611,Z3585,(R (R u1 Z18 1) u5 5)⟩,⟨(R u90 Z478 90),Z2031,Z3926,(R u90 Z478 90)⟩,⟨(R u65 Z849 65),(R Z2591 u122 122),(R Z4012 u22 22),(R u65 Z849 65)⟩,⟨Z1215,Z2872,Z4119,Z1215⟩⟩,⟨⟨(R u65 Z69 65),Z1754,Z3722,(R u65 Z69 65)⟩,⟨Z567,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3949,Z567⟩,⟨(R u90 Z907 90),Z2654,(R Z4047 u60 60),(R u90 Z907 90)⟩,⟨(R u121 Z1279 121),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4148,(R u121 Z1279 121)⟩⟩,⟨⟨Z186,(R u37 Z1873 37),Z3827,Z186⟩,⟨Z652,Z2325,Z3970,Z652⟩,⟨Z995,(R u37 Z2716 37),Z4069,Z995⟩,⟨Z1400,(R Z3258 u123 123),Z1400,Z1400⟩⟩,⟨⟨(R u71 Z331 71),(R u101 Z1937 101),Z3886,(R u71 Z331 71)⟩,⟨Z774,Z2435,(R Z3990 u42 42),Z774⟩,⟨(R u94 Z1119 94),Z2807,Z4094,(R u94 Z1119 94)⟩,⟨Z1554,Z3339,Z1554,Z1554⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1629 u30 30) u64 64),Z3616,(R u65 Z23 65)⟩,⟨Z484,(R u121 Z2100 121),Z3932,Z484⟩,⟨Z864,(R (R Z2615 u49 49) u59 59),Z4034,Z864⟩,⟨Z1224,Z2887,Z4124,Z1224⟩⟩,⟨⟨Z88,Z1760,Z3759,Z88⟩,⟨(R Z572 u44 44),(R u108 Z2260 108),(R Z3954 u50 50),(R Z572 u44 44)⟩,⟨Z917,Z2675,Z4053,Z917⟩,⟨Z1341,(R u121 Z3143 121),(R Z4153 u50 50),Z1341⟩⟩,⟨⟨Z289,(R u101 Z1889 101),Z3832,Z289⟩,⟨(R u94 Z688 94),(R u62 Z2343 62),Z3975,(R u94 Z688 94)⟩,⟨(R Z1017 u92 92),Z2748,Z4074,(R Z1017 u92 92)⟩,⟨Z1447,(R Z3263 u123 123),Z1447,Z1447⟩⟩,⟨⟨(R u71 Z366 71),(R u37 (R u7 Z1962 7) 37),(R Z3902 u22 22),(R u71 Z366 71)⟩,⟨Z788,(R (R Z2461 u44 44) u64 64),Z3995,Z788⟩,⟨(R u71 Z1161 71),Z2834,Z4102,(R u71 Z1161 71)⟩,⟨Z1562,Z3432,Z1562,Z1562⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u94 Z1636 94),Z3620,(R u65 Z32 65)⟩,⟨Z493,Z2150,Z3939,Z493⟩,⟨(R u90 Z895 90),Z2621,Z4038,(R u90 Z895 90)⟩,⟨Z1232,Z2908,Z4130,Z1232⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1839 u44 44),Z3763,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u108 Z581 108),(R u108 Z2264 108),Z3959,(R u108 Z581 108)⟩,⟨Z948,Z2684,(R Z4059 u50 50),Z948⟩,⟨(R (R Z1365 u25 25) u59 59),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),Z4158,(R (R Z1365 u25 25) u59 59)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1895 101),Z3874,(R u7 (R Z317 u5 5) 7)⟩,⟨Z700,Z2368,(R Z3980 u22 22),Z700⟩,⟨(R Z1022 u92 92),Z2786,Z4079,(R Z1022 u92 92)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z3307,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩⟩,⟨⟨(R u65 Z415 65),(R u101 (R u71 Z1988 71) 101),Z3910,(R u65 Z415 65)⟩,⟨Z809,(R u121 Z2525 121),(R Z4001 u22 22),Z809⟩,⟨Z1182,Z2850,(R Z4108 u50 50),Z1182⟩,⟨Z1569,Z3452,Z1569,Z1569⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 (R u65 Z1704 65) 101),Z3660,(R u65 Z64 65)⟩,⟨Z525,(R u108 Z2158 108),Z3944,Z525⟩,⟨Z903,(R Z2645 u123 123),Z4043,Z903⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u121 Z2941 121),(R Z4136 u42 42),(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨Z161,(R Z1844 u44 44),Z3789,Z161⟩,⟨Z609,(R u108 Z2269 108),Z3964,Z609⟩,⟨Z966,Z2691,Z4064,Z966⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4164,(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z322 71),(R u101 Z1901 101),Z3880,(R u71 Z322 71)⟩,⟨(R u71 Z748 71),(R u43 Z2383 43),Z3986,(R u71 Z748 71)⟩,⟨(R u94 Z1104 94),(R Z2801 u126 126),(R Z4086 u42 42),(R u94 Z1104 94)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z3316 u126 126),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩⟩,⟨⟨Z451,Z2022,Z3916,Z451⟩,⟨(R u1 Z823 1),Z2577,(R Z4007 u22 22),(R u1 Z823 1)⟩,⟨Z1201,Z2859,Z4113,Z1201⟩,⟨Z1598,Z3524,Z1598,Z1598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1623,Z3589,(R u65 Z19 65)⟩,⟨(R u90 Z480 90),Z2056,(R Z3927 u50 50),(R u90 Z480 90)⟩,⟨(R u65 Z851 65),(R Z2592 u122 122),(R Z4013 u22 22),(R u65 Z851 65)⟩,⟨Z1219,(R Z2881 u64 64),(R Z4120 u50 50),Z1219⟩⟩,⟨⟨(R u65 Z70 65),Z1755,Z3724,(R u65 Z70 65)⟩,⟨(R Z569 u44 44),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3950,(R Z569 u44 44)⟩,⟨(R u90 Z908 90),Z2657,Z4049,(R u90 Z908 90)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R u108 Z3095 108),Z4149,(R u94 (R u90 Z1320 90) 94)⟩⟩,⟨⟨Z189,(R u37 Z1879 37),Z3828,Z189⟩,⟨(R Z675 u30 30),Z2329,(R Z3971 u42 42),(R Z675 u30 30)⟩,⟨Z996,(R u101 Z2729 101),(R Z4070 u42 42),Z996⟩,⟨Z1402,(R Z3259 u123 123),Z1402,Z1402⟩⟩,⟨⟨(R u71 Z332 71),(R u101 Z1938 101),Z3896,(R u71 Z332 71)⟩,⟨Z777,(R (R Z2456 u44 44) u64 64),Z3992,Z777⟩,⟨(R u94 Z1122 94),Z2811,Z4096,(R u94 Z1122 94)⟩,⟨Z1556,Z3341,Z1556,Z1556⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1630 u30 30) u64 64),Z3617,(R u65 Z25 65)⟩,⟨(R u90 Z485 90),(R u108 Z2144 108),(R Z3933 u60 60),(R u90 Z485 90)⟩,⟨Z891,(R (R Z2616 u49 49) u59 59),Z4035,Z891⟩,⟨Z1226,Z2889,Z4125,Z1226⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1761,Z3760,(R u71 (R u65 Z115 65) 71)⟩,⟨Z574,(R u108 Z2261 108),Z3955,Z574⟩,⟨Z924,Z2677,Z4055,Z924⟩,⟨Z1358,(R u121 Z3144 121),(R Z4154 u50 50),Z1358⟩⟩,⟨⟨(R u7 Z306 7),(R u101 Z1890 101),Z3861,(R u7 Z306 7)⟩,⟨(R u94 Z692 94),Z2344,Z3976,(R u94 Z692 94)⟩,⟨(R Z1018 u92 92),Z2753,Z4075,(R Z1018 u92 92)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z3295,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R u37 (R u7 Z1971 7) 37),Z3905,(R u71 Z368 71)⟩,⟨Z795,(R u121 Z2516 121),(R Z3996 u60 60),Z795⟩,⟨(R u71 Z1172 71),Z2837,Z4103,(R u71 Z1172 71)⟩,⟨Z1563,Z3433,Z1563,Z1563⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u101 (R u65 Z1692 65) 101),Z3652,(R u65 Z33 65)⟩,⟨(R u43 Z497 43),Z2152,Z3940,(R u43 Z497 43)⟩,⟨Z897,Z2627,Z4039,Z897⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2909,(R Z4133 u42 42),(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨Z141,(R Z1840 u44 44),Z3764,Z141⟩,⟨(R u108 Z587 108),(R u108 Z2265 108),Z3960,(R u108 Z587 108)⟩,⟨Z952,Z2687,Z4060,Z952⟩,⟨(R (R Z1367 u25 25) u59 59),Z3211,(R Z4159 u60 60),(R (R Z1367 u25 25) u59 59)⟩⟩,⟨⟨(R u71 Z319 71),(R u101 Z1896 101),Z3875,(R u71 Z319 71)⟩,⟨(R u71 Z736 71),Z2373,Z3982,(R u71 Z736 71)⟩,⟨(R (R Z1046 u5 5) u22 22),Z2792,Z4080,(R (R Z1046 u5 5) u22 22)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z3308,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩⟩,⟨⟨(R u65 Z424 65),(R u101 (R u71 Z1997 71) 101),Z3913,(R u65 Z424 65)⟩,⟨Z810,(R u121 Z2529 121),(R Z4002 u22 22),Z810⟩,⟨Z1189,Z2855,Z4109,Z1189⟩,⟨Z1590,Z3454,Z1590,Z1590⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1712,Z3663,(R u65 Z65 65)⟩,⟨Z531,Z2161,Z3945,Z531⟩,⟨(R u90 Z904 90),(R Z2646 u123 123),(R Z4044 u50 50),(R u90 Z904 90)⟩,⟨(R u121 Z1274 121),(R u121 Z2942 121),(R (R Z4137 u42 42) u60 60),(R u121 Z1274 121)⟩⟩,⟨⟨Z181,(R u108 Z1853 108),Z3791,Z181⟩,⟨Z626,(R u108 (R Z2271 u107 107) 108),Z3965,Z626⟩,⟨Z969,Z2693,Z4066,Z969⟩,⟨(R (R Z1391 u92 92) u123 123),Z3239,(R Z4166 u60 60),(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z327 71),(R u101 (R Z1904 u69 69) 101),Z3881,(R u71 Z327 71)⟩,⟨(R u71 Z751 71),(R u43 Z2388 43),Z3987,(R u71 Z751 71)⟩,⟨(R u94 Z1113 94),(R Z2803 u126 126),Z4090,(R u94 Z1113 94)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z3325,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩⟩,⟨⟨(R u90 Z469 90),Z2025,Z3920,(R u90 Z469 90)⟩,⟨(R u65 Z840 65),Z2583,(R (R Z4008 u22 22) u42 42),(R u65 Z840 65)⟩,⟨Z1202,Z2862,(R Z4114 u42 42),Z1202⟩,⟨Z1600,Z3572,Z1600,Z1600⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1627 u30 30),Z3614,(R u65 Z21 65)⟩,⟨(R u90 Z482 90),Z2058,(R Z3928 u50 50),(R u90 Z482 90)⟩,⟨(R u65 Z853 65),(R Z2593 u122 122),(R (R Z4014 u22 22) u60 60),(R u65 Z853 65)⟩,⟨Z1220,(R Z2884 u64 64),(R Z4121 u50 50),Z1220⟩⟩,⟨⟨(R u65 Z71 65),Z1757,Z3756,(R u65 Z71 65)⟩,⟨(R Z570 u44 44),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R Z3951 u42 42),(R Z570 u44 44)⟩,⟨(R u90 Z910 90),Z2666,Z4050,(R u90 Z910 90)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4150 u60 60),(R u94 (R u90 Z1331 90) 94)⟩⟩,⟨⟨Z191,(R u37 Z1880 37),Z3829,Z191⟩,⟨(R Z678 u30 30),(R u62 Z2332 62),Z3973,(R Z678 u30 30)⟩,⟨Z997,(R u101 Z2738 101),Z4072,Z997⟩,⟨Z1411,(R Z3260 u123 123),Z1411,Z1411⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1939 101),Z3898,(R u71 (R Z333 u69 69) 71)⟩,⟨Z778,(R (R Z2458 u44 44) u64 64),(R Z3993 u50 50),Z778⟩,⟨Z1125,Z2813,(R Z4097 u60 60),Z1125⟩,⟨Z1557,Z3384,Z1557,Z1557⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1631 u64 64),Z3618,(R u65 Z26 65)⟩,⟨(R u90 Z486 90),(R u108 Z2145 108),(R Z3934 u60 60),(R u90 Z486 90)⟩,⟨(R u90 Z892 90),(R (R Z2618 u49 49) u59 59),Z4036,(R u90 Z892 90)⟩,⟨Z1227,Z2904,(R Z4126 u60 60),Z1227⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u43 Z1773 43),Z3761,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u108 Z576 108),(R u108 Z2262 108),Z3956,(R u108 Z576 108)⟩,⟨Z926,Z2678,(R Z4056 u42 42),Z926⟩,⟨(R (R Z1363 u25 25) u59 59),(R u121 Z3150 121),(R (R Z4155 u50 50) u60 60),(R (R Z1363 u25 25) u59 59)⟩⟩,⟨⟨(R u7 Z315 7),(R u101 Z1891 101),Z3868,(R u7 Z315 7)⟩,⟨(R u94 Z694 94),(R u62 Z2345 62),(R Z3977 u60 60),(R u94 Z694 94)⟩,⟨(R Z1020 u92 92),(R u62 Z2755 62),(R Z4076 u60 60),(R Z1020 u92 92)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z3296,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R u37 (R u7 Z1973 7) 37),Z3906,(R u71 Z369 71)⟩,⟨Z799,(R u121 Z2519 121),Z3998,Z799⟩,⟨(R u71 Z1174 71),Z2841,(R Z4105 u42 42),(R u71 Z1174 71)⟩,⟨Z1566,Z3434,Z1566,Z1566⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 (R u65 Z1698 65) 101),Z3654,(R (R u65 Z34 65) u69 69)⟩,⟨(R u43 Z503 43),(R u108 Z2154 108),(R Z3941 u22 22),(R u43 Z503 43)⟩,⟨(R u90 Z899 90),(R Z2641 u123 123),Z4040,(R u90 Z899 90)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u121 Z2939 121),(R (R Z4134 u42 42) u50 50),(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨Z155,(R Z1842 u44 44),Z3784,Z155⟩,⟨(R Z593 u92 92),(R u108 Z2266 108),(R Z3961 u22 22),(R Z593 u92 92)⟩,⟨Z958,Z2688,Z4061,Z958⟩,⟨Z1384,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4161,Z1384⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1898 101),Z3878,(R u71 Z320 71)⟩,⟨(R u71 Z739 71),(R Z2379 u126 126),Z3983,(R u71 Z739 71)⟩,⟨(R Z1070 u69 69),Z2795,Z4084,(R Z1070 u69 69)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z3309,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩⟩,⟨⟨Z436,(R u101 (R u71 Z1999 71) 101),Z3914,Z436⟩,⟨Z811,(R u121 Z2532 121),(R Z4004 u22 22),Z811⟩,⟨Z1191,Z2856,Z4110,Z1191⟩,⟨Z1592,Z3510,Z1592,Z1592⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1749,Z3716,(R u65 Z67 65)⟩,⟨(R Z541 u107 107),(R Z2168 u122 122),Z3947,(R Z541 u107 107)⟩,⟨(R u90 Z905 90),Z2647,Z4045,(R u90 Z905 90)⟩,⟨(R u121 Z1276 121),(R u121 Z2943 121),(R Z4139 u42 42),(R u121 Z1276 121)⟩⟩,⟨⟨Z183,(R u108 Z1858 108),Z3823,Z183⟩,⟨(R Z649 u69 69),(R u108 (R Z2274 u107 107) 108),Z3967,(R Z649 u69 69)⟩,⟨Z970,Z2696,Z4067,Z970⟩,⟨(R (R Z1392 u92 92) u123 123),Z3246,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z328 71),(R u101 Z1932 101),Z3883,(R u71 Z328 71)⟩,⟨Z770,(R u43 Z2389 43),Z3988,Z770⟩,⟨(R u94 Z1116 94),(R Z2805 u126 126),(R Z4091 u50 50),(R u94 Z1116 94)⟩,⟨(R (R u94 Z1550 94) u126 126),Z3331,(R (R u94 Z1550 94) u126 126),(R (R u94 Z1550 94) u126 126)⟩⟩,⟨⟨(R u90 Z472 90),Z2028,(R Z3921 u42 42),(R u90 Z472 90)⟩,⟨(R u65 Z845 65),(R Z2588 u122 122),(R Z4010 u22 22),(R u65 Z845 65)⟩,⟨Z1209,Z2863,(R Z4115 u42 42),Z1209⟩,⟨Z1603,Z3575,Z1603,Z1603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1628 u30 30) u64 64),Z3615,(R u65 Z22 65)⟩,⟨(R u90 Z483 90),(R u121 Z2096 121),Z3930,(R u90 Z483 90)⟩,⟨Z859,Z2594,(R Z4016 u22 22),Z859⟩,⟨Z1221,(R Z2885 u64 64),Z4123,Z1221⟩⟩,⟨⟨Z87,Z1758,Z3758,Z87⟩,⟨(R Z571 u44 44),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3953,(R Z571 u44 44)⟩,⟨Z913,Z2674,Z4052,Z913⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),(R u121 Z3142 121),Z4152,(R (R (R u90 Z1338 90) u92 92) u122 122)⟩⟩,⟨⟨Z247,(R u37 (R Z1888 u5 5) 37),Z3830,Z247⟩,⟨(R u94 Z681 94),Z2333,(R Z3974 u50 50),(R u94 Z681 94)⟩,⟨Z999,(R u101 Z2740 101),(R Z4073 u50 50),Z999⟩,⟨(R (R Z1416 u26 26) u60 60),(R Z3262 u123 123),(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩⟩,⟨⟨(R u71 Z365 71),Z1957,Z3900,(R u71 Z365 71)⟩,⟨Z785,(R (R Z2460 u44 44) u64 64),Z3994,Z785⟩,⟨(R u7 Z1145 7),Z2817,(R Z4098 u60 60),(R u7 Z1145 7)⟩,⟨Z1560,Z3386,Z1560,Z1560⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1632 u30 30) u64 64),Z3619,(R u65 Z31 65)⟩,⟨Z488,(R u108 Z2147 108),Z3938,Z488⟩,⟨Z894,(R Z2619 u59 59),Z4037,Z894⟩,⟨Z1229,Z2906,(R Z4127 u60 60),Z1229⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1813 u107 107),Z3762,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u108 Z579 108),(R u108 Z2263 108),(R Z3957 u60 60),(R u108 Z579 108)⟩,⟨Z945,Z2682,Z4058,Z945⟩,⟨(R (R Z1364 u25 25) u59 59),(R Z3155 u126 126),(R Z4157 u50 50),(R (R Z1364 u25 25) u59 59)⟩⟩,⟨⟨(R u7 Z316 7),(R u101 Z1892 101),Z3873,(R u7 Z316 7)⟩,⟨(R u94 Z698 94),Z2362,Z3979,(R u94 Z698 94)⟩,⟨(R Z1021 u92 92),(R u62 Z2767 62),Z4078,(R Z1021 u92 92)⟩,⟨(R u94 Z1477 94),Z3297,(R u94 Z1477 94),(R u94 Z1477 94)⟩⟩,⟨⟨Z386,(R u37 (R u7 Z1974 7) 37),Z3908,Z386⟩,⟨Z807,(R u121 Z2523 121),(R Z4000 u22 22),Z807⟩,⟨(R u71 Z1175 71),Z2843,Z4107,(R u71 Z1175 71)⟩,⟨Z1568,Z3439,Z1568,Z1568⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 (R u65 Z1703 65) 101),Z3656,(R u65 Z63 65)⟩,⟨Z522,(R u108 Z2156 108),Z3943,Z522⟩,⟨(R u90 Z901 90),(R Z2644 u123 123),(R Z4041 u42 42),(R u90 Z901 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u121 Z2940 121),(R Z4135 u42 42),(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨Z160,(R Z1843 u44 44),Z3787,Z160⟩,⟨Z599,(R u108 Z2268 108),Z3963,Z599⟩,⟨Z964,Z2689,(R Z4062 u60 60),Z964⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4162 u60 60),(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1899 101),Z3879,(R u71 Z321 71)⟩,⟨(R u71 Z742 71),Z2382,Z3984,(R u71 Z742 71)⟩,⟨(R Z1073 u69 69),Z2798,(R Z4085 u42 42),(R Z1073 u69 69)⟩,⟨(R u94 (R u90 Z1537 90) 94),(R Z3314 u126 126),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩⟩,⟨⟨Z440,(R u101 (R u71 Z2000 71) 101),Z3915,Z440⟩,⟨(R u1 Z817 1),Z2537,(R Z4005 u22 22),(R u1 Z817 1)⟩,⟨Z1200,Z2858,(R Z4111 u60 60),Z1200⟩,⟨Z1597,Z3515,Z1597,Z1597⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1752,Z3719,(R u65 Z68 65)⟩,⟨Z546,(R u43 Z2188 43),Z3948,Z546⟩,⟨Z906,Z2653,Z4046,Z906⟩,⟨(R u121 Z1277 121),(R u121 Z2944 121),(R Z4147 u50 50),(R u121 Z1277 121)⟩⟩,⟨⟨Z184,(R u108 Z1859 108),Z3826,Z184⟩,⟨(R Z651 u69 69),(R u101 Z2316 101),Z3968,(R Z651 u69 69)⟩,⟨Z994,(R u37 Z2703 37),Z4068,Z994⟩,⟨Z1399,Z3252,Z1399,Z1399⟩⟩,⟨⟨(R u71 Z330 71),(R u101 Z1933 101),Z3885,(R u71 Z330 71)⟩,⟨Z771,(R Z2430 u107 107),Z3989,Z771⟩,⟨(R u94 Z1117 94),Z2806,(R Z4092 u50 50),(R u94 Z1117 94)⟩,⟨Z1553,Z3333,Z1553,Z1553⟩⟩,⟨⟨(R u90 Z476 90),Z2029,(R Z3922 u42 42),(R u90 Z476 90)⟩,⟨(R u65 Z847 65),(R Z2589 u122 122),(R (R Z4011 u22 22) u50 50),(R u65 Z847 65)⟩,⟨Z1212,Z2871,Z4118,Z1212⟩,⟨Z1606,Z3579,Z1606,Z1606⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2374563 ok2374563)
