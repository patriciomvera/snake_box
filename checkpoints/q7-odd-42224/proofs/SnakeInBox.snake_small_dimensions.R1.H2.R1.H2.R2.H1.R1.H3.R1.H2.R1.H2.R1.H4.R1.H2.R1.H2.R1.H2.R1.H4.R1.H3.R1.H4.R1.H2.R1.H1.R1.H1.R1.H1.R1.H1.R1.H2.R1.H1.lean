import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123157382692916) (lf 155653) (lf 155653)) (lf 8412526040113757855876) (lf 53331750395977) (lf 2056419)) (node (lf 11879587985) (lf 91277957943850287122169894) (lf 104576584825608357357961242) (lf 3195139)) (node (lf 101715094446217) (lf 11585104751532957843482) (lf 123710025212113) (lf 3473717)) (node (lf 35736342749209) (lf 869299194305118384) (lf 9224444023324234498218) (lf 3285391))) (node (node (node (lf 13221568645) (lf 125356808634426) (lf 13221568645) (lf 13221568645)) (lf 101716705222823) (lf 1745107) (lf 8389615723)) (node (lf 7748434236364146507923) (lf 35737416572945) (lf 53332555767837) (lf 3178765)) (node (lf 102814874558611) (lf 103916399665309) (lf 1876069) (lf 3547567)) (node (lf 106113677893785) (lf 125908377247941) (lf 15906676941) (lf 3383707))) (node (node (node (lf 900812294652502148) (lf 126458065109076) (lf 900812294652502148) (lf 900812294652502148)) (lf 129205167038635) (lf 972894631594852500) (lf 70926889492573)) (node (lf 117108257235091) (lf 3959840803) (lf 139103322218653) (lf 3473689)) (node (lf 121506840682645) (lf 1564735) (lf 1071984270166999206) (lf 3342673)) (node (lf 15235063971) (lf 119311039013061) (lf 17114718443) (lf 105563585773596))) (node (node (lf 148437157003280) (lf 97318390292645) (lf 1777877) (lf 69826975227999)) (node (lf 1237015) (lf 846777897163571364) (lf 140202833862875) (lf 3408169)) (node (lf 6375596059) (lf 864796144299262110) (lf 15638241449) (lf 3440993)) (node (lf 125905424130211) (lf 7315497029) (lf 130857723297968) (lf 126455112319016)))) (node (node (node (node (lf 1335429) (lf 1523770) (lf 1335429) (lf 1335429)) (lf 127005338427555) (lf 14027432137) (lf 1859763)) (node (lf 1543675923) (lf 11745452199) (lf 14832853147) (lf 3285391)) (node (lf 7969822190145161560200) (lf 138001528610987) (lf 1013431976446263456) (lf 3440955)) (node (lf 53328528777241) (lf 869298094524989600) (lf 68726792429645) (lf 3252619))) (node (node (node (lf 11074183301) (lf 123158187999296) (lf 11074183301) (lf 11074183301)) (lf 8560081976655523119240) (lf 1728659) (lf 8523833403)) (node (lf 29139004465171) (lf 12953460911) (lf 68725718556701) (lf 3244303)) (node (lf 981886983952621714) (lf 139100906021021) (lf 13134550210374361710628) (lf 3408201)) (node (lf 123708011454621) (lf 1026937276964839556) (lf 15906480301) (lf 92369177608216))) (node (node (node (lf 24740957888517) (lf 126458870415456) (lf 24740957888517) (lf 24740957888517)) (lf 837765199746654370) (lf 14967054535) (lf 1711436586065690716)) (node (lf 86321931657349) (lf 12550824099) (lf 139103053652125) (lf 3244315)) (node (lf 8117288054694580748428) (lf 69823350956079) (lf 57731273498697) (lf 3473749)) (node (lf 1351717) (lf 876621) (lf 17114718383) (lf 125354795368476))) (node (node (lf 1187857) (lf 8707655931444491223180) (lf 123709622493385) (lf 115457138711704186634747966)) (node (lf 86871620378770) (lf 846777897163456660) (lf 140202699612319) (lf 3522857)) (node (lf 10805829783) (lf 35738356162593) (lf 1908905) (lf 3375461)) (node (lf 99517413531813) (lf 14027432133) (lf 129757943038128) (lf 1409068)))) (node (node (node (node (lf 872488965) (lf 1835104) (lf 872488965) (lf 872488965)) (lf 26940786663433) (lf 14027432081) (lf 15638143161)) (node (lf 5570256915) (lf 16040583343) (lf 9224371956933029675162) (lf 3391749)) (node (lf 50031738724379) (lf 9224227824150620029082) (lf 6778806307) (lf 3277119)) (node (lf 53328528744465) (lf 55530236715013) (lf 13429720636300764741676) (lf 3375485))) (node (node (node (lf 1122313) (lf 116561655005256) (lf 1122313) (lf 1122313)) (lf 58826892337187) (lf 12544200349672429731908) (lf 16980599003)) (node (lf 29138736029701) (lf 12953460905) (lf 139103053766869) (lf 3490067)) (node (lf 10478164982626875768844) (lf 106115557073053) (lf 1062977070778040484) (lf 3195211)) (node (lf 8264866511433774596240) (lf 1646665) (lf 9298226494919463764140) (lf 125354526933016))) (node (node (node (lf 86321394720901) (lf 139653278580836) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 122060287819926) (lf 139105000063196)) (node (lf 99516339626117) (lf 169328347856932) (lf 9298167940976811278492) (lf 3391773)) (node (lf 8117414157133615890572) (lf 11732696719070832476190) (lf 15638257893) (lf 3277149)) (node (lf 29140078370853) (lf 1925339) (lf 16040960209) (lf 98967321215016))) (node (node (lf 3288473609) (lf 1433647) (lf 15101272265) (lf 140204511707326)) (node (lf 10330573015638421454868) (lf 12416622745) (lf 53332690051161) (lf 3391789)) (node (lf 12819095707) (lf 1441222253865320496) (lf 7449976939) (lf 3506533)) (node (lf 125906229502117) (lf 14832738501) (lf 974899) (lf 123156845821996)))) (node (node (node (node (lf 4630683653) (lf 2080894) (lf 4630683653) (lf 4630683653)) (lf 10920940888539839889416) (lf 1008921229187940496) (lf 15571026104)) (node (lf 12013707411) (lf 35737416622121) (lf 68725718605909) (lf 3547567)) (node (lf 10404369013426501148690) (lf 106115557187757) (lf 15369789603) (lf 3440961)) (node (lf 106113677910173) (lf 117111747322053) (lf 15906726061) (lf 3473789))) (node (node (node (lf 40134926082057) (lf 138551887888456) (lf 40134926082057) (lf 40134926082057)) (lf 10994736881380318601250) (lf 12544200349672429617172) (lf 17114816699)) (node (lf 46732801187861) (lf 1466419) (lf 139103322218709) (lf 3277079)) (node (lf 86322065875085) (lf 139100905971885) (lf 1892455) (lf 3342667)) (node (lf 2886000675) (lf 99135754527527676485861384) (lf 69826438291503) (lf 92369446043676))) (node (node (lf 112710479093893) (lf 11068262641749675245580) (lf 53332287332377) (lf 139104060407996)) (node (lf 7822122132367603810436) (lf 169328347742228) (lf 69825498701855) (lf 3178785)) (node (lf 4228128799) (lf 140200686117039) (lf 15638257833) (lf 3318163)) (node (lf 55528088969221) (lf 6241787981) (lf 16040730801) (lf 109962437656616))) (node (node (lf 10805715085) (lf 7449485359) (lf 6376104027) (lf 70927023841345)) (node (lf 88520954929301) (lf 864792845361676440) (lf 106390194929471084095537184) (lf 3457327)) (node (lf 14966841503) (lf 106115691421881) (lf 15906726059) (lf 3457383)) (node (lf 8412526040113757855906) (lf 14832738445) (lf 811091) (lf 139649520484396))))) (node (node (node (node (node (lf 286725) (lf 125356405981236) (lf 286725) (lf 286725)) (lf 1368103) (lf 53331750363153) (lf 2056403)) (node (lf 14027071633) (lf 11879702699) (lf 14967087323) (lf 3227907)) (node (lf 119309428007061) (lf 11585104749883086422042) (lf 1013431976714764496) (lf 3506485)) (node (lf 53328528793625) (lf 869299194305118368) (lf 1941613) (lf 3342703))) (node (node (node (lf 10000375941) (lf 138550948364346) (lf 10000375941) (lf 10000375941)) (lf 101716168335497) (lf 14698586323) (lf 8389615707)) (node (lf 1220629) (lf 106114751783085) (lf 68725987057741) (lf 3195149)) (node (lf 120409073885339) (lf 139100906021045) (lf 59930162520101) (lf 3178821)) (node (lf 123705863938201) (lf 125908377182341) (lf 15906676909) (lf 3408255))) (node (node (node (lf 900812294652559497) (lf 138552693194836) (lf 900812294652559497) (lf 900812294652559497)) (lf 102816082649251) (lf 990909030104334484) (lf 14020102025499227553884)) (node (lf 99516339626131) (lf 12550840499) (lf 139103053717709) (lf 3490073)) (node (lf 121506840682637) (lf 35738356244527) (lf 1071984270166769830) (lf 3375445)) (node (lf 11476983971) (lf 128107132035269) (lf 16040943791) (lf 109961632350236))) (node (node (lf 1302673) (lf 130303739076749) (lf 1843417) (lf 69826975096895)) (node (lf 17044108140563) (lf 846777897163571348) (lf 17114603743) (lf 3424553)) (node (lf 4228112407) (lf 1144019871287591070) (lf 15638241481) (lf 3490145)) (node (lf 99517413499043) (lf 5167947789) (lf 1071986469257216176) (lf 138549740404776)))) (node (node (node (node (lf 1335443) (lf 1572928) (lf 1335443) (lf 1335443)) (lf 95668787273890) (lf 114912724066449) (lf 1728691)) (node (lf 3422724115) (lf 12819226795) (lf 14967070931) (lf 3293443)) (node (lf 1269787) (lf 138001528610971) (lf 1013430876934635680) (lf 3522875)) (node (lf 35736342732817) (lf 1613893) (lf 68726792429613) (lf 3449251))) (node (node (node (lf 13221666949) (lf 125357211287616) (lf 13221666949) (lf 13221666949)) (lf 1400875) (lf 1744981) (lf 8255135803)) (node (lf 46732801122323) (lf 106114751766673) (lf 105180088500219139439820828) (lf 3260687)) (node (lf 1286173) (lf 106115557138605) (lf 13134568224772871192612) (lf 3457353)) (node (lf 123705863905425) (lf 21878079559) (lf 139104127590605) (lf 1245208))) (node (node (node (lf 42334217805837) (lf 139653010145376) (lf 42334217805837) (lf 42334217805837)) (lf 1053937981860438178) (lf 122060287918278) (lf 1711438235534458972)) (node (lf 99516339658901) (lf 12550824083) (lf 9298167940976811344076) (lf 3277083)) (node (lf 8117414157133615939732) (lf 69823350956063) (lf 57731273498665) (lf 3490133)) (node (lf 29139809902627) (lf 181426532859980) (lf 140203773452463) (lf 138548935098396))) (node (node (lf 1140957193) (lf 8707709976289488486540) (lf 15101272277) (lf 115457138711704186634616894)) (node (lf 1253401) (lf 106115288703145) (lf 17114587295) (lf 3195179)) (node (lf 12819112095) (lf 70922862583857) (lf 15638012073) (lf 3391845)) (node (lf 99517145063557) (lf 14832771277) (lf 1007735) (lf 102266124582956)))) (node (node (node (node (lf 4630585349) (lf 1867876) (lf 4630585349) (lf 4630585349)) (lf 26940786647049) (lf 15101206729) (lf 1900760)) (node (lf 82814444134824463330082835) (lf 8781505959783715651750) (lf 1810525) (lf 3449251)) (node (lf 32437673615379) (lf 9224227824150619963546) (lf 7181492323) (lf 3350935)) (node (lf 53330676293657) (lf 55531042086981) (lf 13429788191944845393964) (lf 3391869))) (node (node (node (lf 22541666164741) (lf 123158724870216) (lf 22541666164741) (lf 22541666164741)) (lf 58827831877675) (lf 12544200349672429731860) (lf 16980598971)) (node (lf 46730922074117) (lf 11879653521) (lf 121510733455517) (lf 3178773)) (node (lf 88521223397525) (lf 139101174472877) (lf 1044961022799544484) (lf 3244363)) (node (lf 1335331) (lf 40136939708425) (lf 1957999) (lf 126454038577176))) (node (node (node (lf 95118293082253) (lf 138553901154406) (lf 95118293082253) (lf 95118293082253)) (lf 59926672416811) (lf 122059885166742) (lf 139105000063164)) (node (lf 117108525670533) (lf 169328347856916) (lf 9298167940976408625308) (lf 3440925)) (node (lf 1302559) (lf 106115691405487) (lf 15638257893) (lf 3211615)) (node (lf 55528357437477) (lf 15705260236) (lf 16040960177) (lf 1376296))) (node (node (lf 5435957257) (lf 3288719403) (lf 15101272217) (lf 140204511576254)) (node (lf 10330573011789929414664) (lf 12953526441) (lf 70925010313305) (lf 3440941)) (node (lf 14966579355) (lf 1441222253865320480) (lf 7315742763) (lf 3539301)) (node (lf 125905692565637) (lf 15906480325) (lf 1007715) (lf 125355869110316)))) (node (node (node (node (lf 4630814725) (lf 105565599039546) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331929608) (lf 1728595) (lf 15571026104)) (node (lf 14161191059) (lf 35737416605737) (lf 51133398294557) (lf 3383707)) (node (lf 87421711769747) (lf 106115557187741) (lf 15772475619) (lf 3473729)) (node (lf 123705863954589) (lf 125908377215173) (lf 139104127639781) (lf 3506557))) (node (node (node (lf 9740205152083120300036) (lf 139651399532616) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 102816082665643) (lf 121510330671253) (lf 16846250171)) (node (lf 46732801122309) (lf 3959857203) (lf 123709890928797) (lf 3375385)) (node (lf 121506572230805) (lf 139100905971869) (lf 108203214782563847118798918) (lf 3178833)) (node (lf 87650737709102135901454371) (lf 114912455614661) (lf 1648378493627318318) (lf 94568469331996))) (node (node (lf 112711552966797) (lf 11068532859376786292772) (lf 48933972287513) (lf 2089087)) (node (lf 7822230220957885309074) (lf 103916265447589) (lf 1576312652513886238) (lf 3359011)) (node (lf 6375612447) (lf 140200686117023) (lf 15638257865) (lf 3342687)) (node (lf 55528894341157) (lf 7315529805) (lf 15906709713) (lf 116559507521576))) (node (node (lf 14026940557) (lf 4228243499) (lf 6241869851) (lf 70927023611969)) (node (lf 101715094462613) (lf 1531963) (lf 106390194929471084095471648) (lf 3375413)) (node (lf 1318945) (lf 106115691389105) (lf 16040943787) (lf 3309933)) (node (lf 8412490009117514285188) (lf 15906480269) (lf 811059) (lf 1474612))))) (node (node (node (node (node (lf 141839281831940) (lf 126455917625396) (lf 141839281831940) (lf 141839281831940)) (lf 56628003282983) (lf 1513254010118275088) (lf 2056371)) (node (lf 7674638256168252833928) (lf 12819243183) (lf 14832853203) (lf 3252619)) (node (lf 101715631349897) (lf 105015911276699) (lf 1013431976714764448) (lf 3522869)) (node (lf 53330676293663) (lf 869299194305052832) (lf 68726792478821) (lf 3482023))) (node (node (node (lf 11074117765) (lf 109964048269376) (lf 11074117765) (lf 11074117765)) (lf 128105521160359) (lf 14295916691) (lf 8389615675)) (node (lf 29138736029715) (lf 11879702701) (lf 68725987057693) (lf 3162383)) (node (lf 120409073868947) (lf 103916399599773) (lf 13134568226422340206660) (lf 3227975)) (node (lf 106113677893777) (lf 954875284611965060) (lf 16980484301) (lf 3539327))) (node (node (node (lf 1155085) (lf 139652204838996) (lf 1155085) (lf 1155085)) (lf 129205167055019) (lf 990910679573102740) (lf 1711438235534573676)) (node (lf 117108525670547) (lf 12148170915) (lf 121510330736797) (lf 3522841)) (node (lf 121506572181645) (lf 35738356244511) (lf 1071983720075411622) (lf 3391829)) (node (lf 15235113123) (lf 8560262142083443769540) (lf 17114718439) (lf 116558702215196))) (node (node (lf 1433745) (lf 6936768500368374268044) (lf 1777865) (lf 69826438225983)) (node (lf 152834129715218) (lf 828761849185206420) (lf 140202833862815) (lf 3457321)) (node (lf 6375596055) (lf 1144019321196232862) (lf 15638241449) (lf 3514795)) (node (lf 125905692565667) (lf 7315628109) (lf 130857723101360) (lf 139649252048936)))) (node (node (node (node (lf 10872832132) (lf 1638472) (lf 10872832132) (lf 10872832132)) (lf 1384489) (lf 15101206733) (lf 137454121795762)) (node (lf 1812127763) (lf 16040452267) (lf 14967070875) (lf 3326211)) (node (lf 32437673631771) (lf 7010609527555859234970) (lf 6913040483) (lf 3211583)) (node (lf 53330676293661) (lf 55530505183301) (lf 59930162339885) (lf 3187075))) (node (node (node (lf 13221798021) (lf 126456722931776) (lf 13221798021) (lf 13221798021)) (lf 32438747504683) (lf 46734814781461) (lf 17114833147)) (node (lf 29139004497941) (lf 12953460909) (lf 139103322218715) (lf 3326223)) (node (lf 51129237069845) (lf 106115557138589) (lf 13134568226422339960868) (lf 3490121)) (node (lf 123708011454609) (lf 15503794375) (lf 139104127590573) (lf 109961363914776))) (node (node (node (lf 9887797112474236461060) (lf 126459138850916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1053944579064430763) (lf 122060287918230) (lf 139105067180253)) (node (lf 117108525703317) (lf 1482805) (lf 8265136760400524181660) (lf 3326235)) (node (lf 8117414157133615939724) (lf 69823216705567) (lf 57731273269289) (lf 3539285)) (node (lf 55528088969251) (lf 1794253) (lf 1144045712696983726) (lf 139648446742556))) (node (node (lf 3288473613) (lf 8707709974640019669132) (lf 14564368585) (lf 140203773386943)) (node (lf 48930482233365) (lf 12953526453) (lf 1144037465621479582) (lf 3244331)) (node (lf 14966595743) (lf 70922862469153) (lf 15638012073) (lf 3424613)) (node (lf 125905424130181) (lf 15906513101) (lf 974947) (lf 109962706092076)))) (node (node (node (node (lf 1409392645) (lf 1884262) (lf 1409392645) (lf 1409392645)) (lf 57727649128457) (lf 14027399313) (lf 1900728)) (node (lf 10134659219) (lf 1450033) (lf 53332555817045) (lf 3482023)) (node (lf 10404224882845128286226) (lf 9224218816401005428890) (lf 15504023779) (lf 3375425)) (node (lf 53330676293649) (lf 55531042021381) (lf 15906726117) (lf 3416479))) (node (node (node (lf 40133852209157) (lf 125357748158536) (lf 40133852209157) (lf 40133852209157)) (lf 10994736874783114616866) (lf 12544182333624451366932) (lf 17114816747)) (node (lf 46732801155093) (lf 12953460881) (lf 139103053766813) (lf 3211543)) (node (lf 88521223397517) (lf 139101174472861) (lf 1062975421309026468) (lf 3260747)) (node (lf 2617548835) (lf 44535120437257) (lf 69826438324327) (lf 138548666662936))) (node (node (node (lf 112710479126669) (lf 139654889193596) (lf 112710479126669) (lf 112710479126669)) (lf 59926672416805) (lf 1777753) (lf 139104999932092)) (node (lf 117110136348821) (lf 1387137825643986964) (lf 1826911) (lf 3490077)) (node (lf 2214846491) (lf 106115691405471) (lf 1908967) (lf 3244383)) (node (lf 29139809902597) (lf 1679437) (lf 16040927441) (lf 102265856147496))) (node (node (lf 5436219409) (lf 3288719399) (lf 14564270233) (lf 140203706269886)) (node (lf 10330573015638421454856) (lf 12953526425) (lf 70925010313249) (lf 3457325)) (node (lf 12819095703) (lf 11806492703664705503264) (lf 7449960491) (lf 3359079)) (node (lf 125906229436549) (lf 13758931085) (lf 1007699) (lf 126455380754476)))) (node (node (node (node (lf 78582687194285503361908741) (lf 109963645616186) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920940892388331913224) (lf 6107603027) (lf 2056315)) (node (lf 10403111059) (lf 26941055115281) (lf 68725718605853) (lf 3227913)) (node (lf 102815008792731) (lf 139101174472891) (lf 15504007331) (lf 3506497)) (node (lf 123705863954585) (lf 117111478853765) (lf 139104127639725) (lf 3539325))) (node (node (node (lf 110511187370117) (lf 123159530176596) (lf 110511187370117) (lf 110511187370117)) (lf 129204361732267) (lf 990910679573217476) (lf 16846119099)) (node (lf 83418980732527781374738436) (lf 3557187619) (lf 139103322218701) (lf 3408153)) (node (lf 88521223348365) (lf 139100905906333) (lf 108203214782563847118798886) (lf 3211601)) (node (lf 11476967587) (lf 119311039013063) (lf 1648386740300103726) (lf 98966515908636))) (node (node (lf 918828891648401540) (lf 11068532857727317475340) (lf 53332287234073) (lf 70927023792191)) (node (lf 7822230218758660702340) (lf 103916265447573) (lf 1576329145188302878) (lf 3326247)) (node (lf 2080595991) (lf 140200551866543) (lf 15638257833) (lf 3375457)) (node (lf 55528894275589) (lf 5436448781) (lf 15906709681) (lf 123156577386536))) (node (node (lf 10805715081) (lf 4228243495) (lf 6376087579) (lf 70926889394241)) (node (lf 101715631349911) (lf 11585104751532957909034) (lf 106390194929471083827036192) (lf 3391797)) (node (lf 18144022470681) (lf 106115691389089) (lf 15772442795) (lf 3342701)) (node (lf 8412526037914533249156) (lf 8707854109071898083468) (lf 679987) (lf 109963242962996))))) (node (node (node (node (node (lf 1204357) (lf 139650057355316) (lf 1204357) (lf 1204357)) (lf 1324114368627277863) (lf 1513262256791060496) (lf 1859795)) (node (lf 1204243) (lf 16040468655) (lf 16846135515) (lf 3260675)) (node (lf 7969822190145161576596) (lf 105015911211163) (lf 1013431976714698912) (lf 3359035)) (node (lf 35736342732825) (lf 869299194036617376) (lf 68726792478765) (lf 3359091))) (node (node (node (lf 13221601413) (lf 116561118134336) (lf 13221601413) (lf 13221601413)) (lf 101716705222821) (lf 1794259) (lf 8523833451)) (node (lf 46730922074131) (lf 11879702697) (lf 68725718556749) (lf 3211535)) (node (lf 981871590655615122) (lf 139100906021037) (lf 13134568226422340206628) (lf 3375433)) (node (lf 123705863938193) (lf 1026932878649892996) (lf 16980484269) (lf 85772107743256))) (node (node (node (lf 24740957921293) (lf 125359358771296) (lf 24740957921293) (lf 24740957921293)) (lf 129205167022243) (lf 14967054547) (lf 1711438235534573660)) (node (lf 117110136283283) (lf 12148170899) (lf 139103053717661) (lf 3195163)) (node (lf 6936696433977169445004) (lf 69823350956091) (lf 1908841) (lf 3424597)) (node (lf 8338730055520019054755) (lf 8560262142083443769480) (lf 16040911023) (lf 123155772080156))) (node (node (lf 11678236816) (lf 8707709976289488486564) (lf 1777817) (lf 115457138711704186634747998)) (node (lf 10268893331) (lf 846776247694688404) (lf 17114587355) (lf 3506473)) (node (lf 6375858207) (lf 1581121) (lf 1908937) (lf 3539297)) (node (lf 125906229436579) (lf 7315496973) (lf 130857454665904) (lf 98967589650476)))) (node (node (node (node (lf 1089541) (lf 1736788) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 123709085556881) (lf 8523800679)) (node (lf 3422773267) (lf 12819226791) (lf 16846119067) (lf 3350935)) (node (lf 32437539397651) (lf 9224227824150620029098) (lf 7181475939) (lf 3244351)) (node (lf 35736342700049) (lf 55531042054213) (lf 68726792233005) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 138551351017536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 32438613270563) (lf 51133264076821) (lf 16980599019)) (node (lf 46731190542357) (lf 11879686289) (lf 123709890977949) (lf 3358995)) (node (lf 10478164982626875818004) (lf 139101174472885) (lf 1062977070778040516) (lf 3162443)) (node (lf 7084274890716363292816) (lf 15436677319) (lf 139104127393965) (lf 116558433779736))) (node (node (node (lf 9887797121270329483268) (lf 138553766936676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053944579064422562) (lf 118761350283414) (lf 139104127525053)) (node (lf 117108257235077) (lf 1387137825643986964) (lf 9298167940976811344028) (lf 3375389)) (node (lf 8117414155484147122316) (lf 11732696719620923834398) (lf 57731139051561) (lf 3359067)) (node (lf 55528894275619) (lf 1925325) (lf 16040960233) (lf 94569274638376))) (node (node (lf 2214731785) (lf 8707709976289488437388) (lf 14564368537) (lf 140204511707358)) (node (lf 10330320810210796666888) (lf 12416622761) (lf 1843297) (lf 3309867)) (node (lf 10671579287) (lf 1441187619047604256) (lf 1925227) (lf 3457381)) (node (lf 99517413499013) (lf 14027432077) (lf 974931) (lf 116559775957036)))) (node (node (node (node (lf 4630618117) (lf 2064508) (lf 4630618117) (lf 4630618117)) (lf 10920688686960707141640) (lf 15101206673) (lf 1769656)) (node (lf 10403094675) (lf 35737416622125) (lf 68725987057755) (lf 3514795)) (node (lf 10404368998033204142098) (lf 106115557187765) (lf 15772459235) (lf 3408193)) (node (lf 87046201075363972919820304) (lf 11953940561512800755716) (lf 16980484331) (lf 3441021))) (node (node (node (lf 22541666230281) (lf 126457259802696) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380184383522) (lf 12544200348022960848916) (lf 17114816731)) (node (lf 29139004465157) (lf 7084346957107568115856) (lf 123709890928845) (lf 3227927)) (node (lf 121506840682651) (lf 103915996946589) (lf 1062977070777794724) (lf 3293515)) (node (lf 2885984291) (lf 57729259970569) (lf 69826438324271) (lf 139648178307096))) (node (node (lf 95118293049477) (lf 59926672416781) (lf 53332287332425) (lf 1139548160517701820)) (node (lf 6641530511650192507012) (lf 1387137825643986964) (lf 69825498701915) (lf 3522845)) (node (lf 2214846487) (lf 140200686117051) (lf 15638257865) (lf 3277151)) (node (lf 55528894308389) (lf 5436448837) (lf 16040927409) (lf 105564391079976))) (node (node (lf 9731940489) (lf 4228259887) (lf 1794139) (lf 70927023841377)) (node (lf 10330573015638421438472) (lf 12416524441) (lf 106389051217826615441096736) (lf 3522861)) (node (lf 14966579351) (lf 1441222253865205792) (lf 16040960235) (lf 3408231)) (node (lf 6641602578041397330052) (lf 15906611405) (lf 1007667) (lf 138550008840236)))) (node (node (node (node (lf 10000343173) (lf 123157785346106) (lf 10000343173) (lf 10000343173)) (lf 101716168335525) (lf 5704933395) (lf 8523849851)) (node (lf 12013723795) (lf 35737416605713) (lf 68725987057749) (lf 3326217)) (node (lf 120407194837147) (lf 103916399665325) (lf 15772442787) (lf 3522881)) (node (lf 123708011454623) (lf 125907571875973) (lf 16980484325) (lf 3359103))) (node (node (node (lf 756688309946753156) (lf 125358553464916) (lf 756688309946753156) (lf 756688309946753156)) (lf 102815948431523) (lf 990910679573217428) (lf 2072701)) (node (lf 86321931657363) (lf 3557187603) (lf 123709890863261) (lf 3424537)) (node (lf 103914654638229) (lf 7084401006900703232156) (lf 1071984270166999238) (lf 3244369)) (node (lf 12013838499) (lf 128107668906183) (lf 16040943847) (lf 1277980))) (node (node (lf 253969) (lf 11068532859376786243596) (lf 15101272277) (lf 70927023726655)) (node (lf 7822230220957885309060) (lf 101716973625493) (lf 15101321435) (lf 3375401)) (node (lf 4228112411) (lf 140200551866527) (lf 1908965) (lf 3408225)) (node (lf 99517145063587) (lf 6241755205) (lf 130857723298000) (lf 125355600674856))) (node (node (lf 11879456905) (lf 7449600047) (lf 6107586587) (lf 3162371)) (node (lf 119307817394325) (lf 11585104751532957909018) (lf 106390194929469984315408416) (lf 3424565)) (node (lf 35736342749213) (lf 106115557171377) (lf 16846250155) (lf 3211631)) (node (lf 8412526040113556504708) (lf 1712209) (lf 13651140118577370775602) (lf 116560312827956))))))
set_option maxRecDepth 524288 in
private def p1724140 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fca20ac415113d27d630f866a93e70c644f8c357070927be2ab85c50bcd27b62e085990bc910b62fc842d0a5127ae073844c93d3160c29b46ff8c3e1bfa4f3c5e70bd20fdc4f2c57707a5278e0ba806693c31214241844a93bf0fc41f583c48a03076c0e887de89cb140427287230bc9134e32385f50861133e26983cd099d24fe2f885ef13911bfe37f893f0c8d277607084d50899276e28a85170b9927662bd824a93af0aec16b49d58f2e190a4e9c61f0cee19aa33fc78d0cfe001234ec7890d3927462e2853e939f155430c49cd85de0ba24e5c55d0c29272616989c7914a10ca30dc5690c352716252864693870bac17449c1815a26d239cc739079526fe22c80b51369229e161831f05cd1bf622c80b5093e03dc45386fc937b159c2388612937703d44ac83769373159c30c49b7892619524dac0f711520b4a4d9c49f086526c62b384710c35261e2fa84328e8b0e3c4c346fd8dfa1d144d7c2d511db17f421946e591da1b924d6c649125b24b421949ab88ca11324b2c4630c2d23f615582a300cd23c6321876f91fa1dba3c5c46b0c2d1b1622e89648d8723c436146bf8f161afa34cc6990d891a9e3538060859f0aec0eb82cf135322a407b49a788c2184a4d2c2f51101268e17b88809343180c28583e908791a5634a86e4933f0bc430b499d881217a2141c2830499266e17682e093330bb44cbc5670c2921e643c821c8dc71e2c371499583e20b9a4c9c5510a612646057896490f321e4371498f892610e2399c733079526360c383729317229c3a2498990fa1f924c3c50d0a4905be22c819301e1027604e816e930b12844bc498388ce184a4c0c5290bf210d24bfc56712fb1194309497988ae25e24bdc40d0a1525e61c7843892ef18b440c497587d217a24b9c2f512e3119c30b4965831225924b7c38b087125b62af896b88c6184a4b4c4710ac7158c309496788b6259601c80f692c711cc30b4961866619624afc0b508691d462d786588e6b1d44344c3cb0d121cd24aec05b04dd05be0b7812892b71d94361495990f21afa4abc2bb114121ae317886a92ab149c2f9864492a724f432983f11235254633e8193116e1912100c0b505b107e60fc80090401049e04b8489024d253e18b82c305c11ace03083510d561e0438840bd800a02f433f878d0d6522f619788bc929b0cbc32a41ed83da0e8c29944df89be109c22542a7854e019a4a5c0cf0881241630086708e5f18b44824723856a0aa40334397872e1cbc3c6872292930aec16849478a1a149a4a2c78f0d01250e30f864492830aec16b88930c8924fe3c58796927b196449dc6551273165c49bc5a5123101be038806f06e924d631482fc926717c42fb866a926317cc2fb892f8a5221ce43982d0925b1e5c3a3c78b0e8d24ae2fb864687370e6c2974929883a126421b47318e620f2a36ac31f06211a5e34b86d486bf0d741af8066924f138c339469b8d361c1c17f4925847e0c52491c0cd098e108421f48f586a623d2490c311062a244e0b5891284b30ca432a423984b2097c2b98238923f159c309491d8c5a195248dc62f123318c41e9491786b20d6c0334915914a10d2489c28b00cd244646e8376921f1454297490d83c60b9a368c7950da1242e1bb850391ba0b620d7c583092619420b6c5030a1605b40d7490987e60fc432849078c5a1942482c5c50ce1240e30f858b0c892406312864691ff17d432348e984be23a432248fd8f0a1e6247dc39b0a6523e616a88f790e614a247ac35500cd23ce3b787850e9123c63b2879a91df0a140b5806691db1a5438048eb88ea186a36bc6990dad23a63cc86f58f0a1bd23b5c7950ed5239e0ef82e091cb0b1417048e38b4e194a470c4a90c911b1e3c786c68de31e5437848df86de0b3c46ec8630e2d1bae3c786ea9117222c36848db8826142a3b6c78b0ed923662a9861291af1e7c3ae48d58a3214ca469c51f0c1923460b98126919f01841e586a70f1e1cc2466c8371197155430948c98a321832463c55f0a61231625d843e918711ac460c55f0c2522fe1f98658917711ac45d48bd8c5a194a45dc4b9087d22e62af8614916f221c1bb47638eca1d8a3c9c4f90f261e543af48b18842113a063c2c7018e0b8a38fc71f116219aa3cfc7a10f3d22d6319860c916705bc04e80e891631a643d248af8842118422547058d321c12456c421089522ae2e8850691531bf4453c7950d7922963a58702914712a4323478785ea18522ffc7870bfd1ab60e485308d1f018434786ac91430744168489f80a6021244ec2f310f5226e2d181f10a6122660eb82d0912f064c1b948958576192416988938d261e5a3a5c6970e9521f62b4887c91230aec169488f84de09ac0de824e911b221c1b9488b8f2a1c5a444c19306e6191c443c717110b1e543c9488388c2185a440c46f0c2d21fe20b850690fb0bbc30a47758f421dd20fdc007001607ea43dc5690c2921e63c5871890ef04c40978049021e043443ac00500c21a043c786a68d0b0014341c6850d0521ce38088718f0a1dba437c42708a5130e34c871e896312c426183d290db1e543a2486b895a12f41e9486980c601941b04867800a0f2c34187890e65219625c86508d271a4c37f48638f2a1bf2430c325060e09aa42fc1a70336019a42ec2ef0c31216e25a885989920f4a42bc39b0879) (ReplayFast.packedGroup 6 0x11e3d58941081216b4023804b0abe227a025c04b1011018e29487730ee21c143a582d50bfa257a025c5670576287438187010abe21c43a580b5101a1cac40940478b5a02d416687e903a2080437d87030e021c1c3a586f510e2018c0a48809102624f43958335101a1efc2ed86910b06011c02582150a4e14b42f9850f0a220e4c399839505761a14071810f060508562a58215102a232c22a8471059e06244084691927a1944317861512320dfc4ce404b83a2080438086f50e06011c12f825b0096012407145db883a126c51a84331022115446d414983a2080438088710e061d2c05a882b0e562804309406380c624f42cf86510c0218bc30a852f12320dfc4ba40638b3e1964328833f0c0218bc31885310a5e246401683f507d207dc2ef85e900160a1c15b80dd00c604a40a445ad816a16b42af8a25103620ac15d81d70ace0b5441287030e02116c3a588711461038e05a82bb045e08b411987330e721a14347841f021e038c34845ad816a16b45078333103620ac15d81d70c26287422a87030e021d2c4388a31144116b605a85ad0cb219444b0833d0c02206c3e0852f0c260aec1c58455143a1c0c3a584390942118c4144409816a10242ed855f113e080438187010e9621c437b829b0fe6159c3f6872b88b628c237bc0b50abe227c10088630e2e1c0434a85470dee08741b8819300720d0439583470ace2072395c89f04021c0434a8547043a00e44bb8567113e080438086951076249c52145db816a157c2ed85a70ca225dc35488210ace075c40e86ad840222a44b346a991220d1c35445db8a8e02d40c385a70cb20cf43e4872b0ace08043e187030e02116c1c7874b10e22602204c0b50d5a176c14a829b08121fac44f87f311221c0c38086130e9621c422a8a3108ca1fb2204c6ad016a207c50f88210b4e075c32885e9040218bc318870307a6256c20489671039287e05a889110c61c5c1b98347143d207e2d386590ca20cf431786311481176e35680b50dee064c2ed8821103e075c30984710402207438080390a9e291634a821c8bb702d4448870110c61a5438b8371068e25dc32885a70c2611942ed8a42913f074444f4a438fe2211c41981d10072153c10e46ad8d5a0a542cf85e90ca2180431786310a5e0fa41e94a41946e0f4c20685e88d5b02d43568193148225ac40f4a41816a2244431871706e20d1c51fc9771223167c32846f78dee20840eb890a8d5b1bdc51f85ad0ca2242c30086ac8def244444846a991ba0dca1d5c6f70e9e0eac16a853b0d521c0251fc7eb147b07444854a3b86920d2c345494192821fea503c50d0a96149a4f8c0af0942281c4c84941928227c43d54a078d7a21b44bc49f1927a0ce419d87e90f7e0a6c5038187015e0ddc38c86bf12ce27c24a0c9410ff528e60e98526946f064c0c387c6946b116405784a10865264e28a899294570e3c2944403880610045154a3388ca158a518c54f071e2602517c5a30abe1782516c4630a1528ae26b84d9119d28a601b819101ed011e14e804704bd176e23185db0c25289e2d283d2944b169c4b04a23883e10ca510c4651049287e4bb85a70ca1287605a82d29437118c465455b8ab625f250cc6010cdd285e16281e305c1285619e8a0e94270034508c2c701860b8a507c6550cb218bc31885af07a5176e2ed850a941b155430a4a0b85360dc2504c8cb108125064a0880a940f02bc22a829b030e0ddc38c86bf01ee00e4500c465101927ce26a867293e3247c4064941865e0bb432c86150bba0e223d0c2ed0c2d1e560e9821c8f1f0cbc17682e28f1b105c2854789847e1b241e94785859628041e94425884a10f23c0c63d09211de628b860c8ecb0b2c3acc2c900191d3e15e82bf0d091c8631e872106211cde31c830e85470c6415182ab0e6323d4033811d06191c96244863d0e4a1cb616483148887182c221472b8f72075c3e447258c7a003439082cb06291c86092800c8e2716641e946f98c4a2502346c7130d191b7638986dc8d9b1c4c366469f8e261a7a1e5c759079500163ac80048d0f1e0434346b78f121ada37bc7890e491ba63c787308d031e3c34046a38f1e1a8a030c78d00c11b6e39086e88d631c8437b401d8f2a0072348c7650d211abe3b2872c85031e1414046a98f0a1de2352c7850e5512063d0848083771e840dd40938f42024a240c74f09010f2e39b83ca85031be414041bb8db606ea049c6af01251a46358809280c31a94030468b8d52018200ec6910039001634580048d0f1a1c002468d8d1a00124d0c9f313e1264622b8990896f12dc4d049f3855a27ca4ecc28d13b1049e09d8126928b261c32343ad875a14fa355c6ab00c11ad600289450d691a0634080048e171c843854a0585fe0b4437d87078f421c1a477c08111dd17fe2fd82d4855f1e842ff42a5855e0a9403346c98c760c3a341c0050d061b22243c487090619ca476c8ed05a5280e1fb83f904d524b64968646940318ec120830e93ff170433849fd8f52075c3d849fb87d60fdc2f249f98c7615dc33844e589ca19d448b89f7856a105c2f249f1863627c431c835706360aa4391811d061a0c4416489d90ce11b6603086a50f1a1b621b2c06500c60d92482c61f0c8d0e5e1cb83ca8d571e0435543138b8a24144e8430d862618141864415855a069420a489f83ae)) (q (ReplayFast.packedGroup 6 0x28460f589cc928b1efc50882e105c6077c37b404b8926128402587be90eb251416b43698516092a139c3590b9219c20dbc19506d20bf40db827310e9254e2cf89530ca6180429a4aeb83262b6a574c541077e1512573c4e10c6e19ca1d4c49f0c8d008601083a8928b1c0c349874b0f2e2512031c45b0a9e018a572c007001607f2571c0b9015a1eba570c4a50f25271630f89c48dab0b0c36a4adf9222124c4e44a5f8842117c25c8a5e95bb0aec3128a0495b700e422e80f6957f18f41e948e585160a3c0e341e783ce239246dc7e903a21f4a234c46911b523de31085850c89144621a85f90a49143e2878510893b127455f45ff887a10fc1c580a30bfe14a22e5c5cb06b219c229ec43f087a028c1c588f705b109e613b84ff09f201d40b3868a84eb09e413a853c815302a4169490f85a217ec29445518aa2243a56cc1d70a5928862a88a2095af13242d2865695a7069456943ad8b7e146c1d64ad58b7e146c2a04ad38332019a568c4610c312b3e2108461087d2b3631085870c891d5e0c9867d06ed13763ab84dc91ff2214436849f0cfa23fc4d94acb8ad2184a564c17701d1231625d88c5035210f428580d307d20e9a558c2d31562191a563c2ad0b4614bc29885e903e60fa41d24ac58aaa0c4a4f3c6130ace15541d78a6a87770eec2f149d1832601f622c849f09f100fe2388413078a0f1c010803f00fa01fc52685090906279a189c5c5062627442a1851d051e082a46bc66b11ae13e2276c42108c222bc4588a9902ee10fc24184ec9587029c05986808c3711cc30d4ac185ee25c255fc6230c8d2af6323864507ca125c3994abb8abe260a498c54f03ae0e3c49881cc9573154c30c4ab7854206541bb4ab58aaa269a559c0ad030e26a64d482d89563028c249843e955f0b6416880b10e9d2ab6236891e95571a9c34586810e9e029416949c7816a271c3ce87970e0a1d1c47649c7816a24ac3238a1d0bea271a031c38f00c510b60eb852d126210b248ac91505b12aa61a4834b119d1e4e3c98646954f1e7c4e94aa58e0a0b42551c37312b203d2550c26f04ca15e41274a6594ca1e6a54fc3a708790566051843e81db1e443ce879f09861c1439a8975154207540e580ed05a617c43a7868b147605641b940ed814a03b43428a9e95430b6416880b101da1d3c54fca3b06e52a7643182d891d70bc447548d58abe235254dc1c905cd2a66227844b02ee02540744a919522225a350c465075d013603086a100992a5e0708450873b0e744a548a9815a22a2356c5f90a55177e05a86ac850f157c29783e90bd2177c14385cc952b17a42ef828713b5281e0eb8a069527139c33744758ace11d2548c8dd05a511d623a861291530b6445486c481bf12d42648a8681b7036c00380de951f18bc3294a8d91e610c2545c4231501018e05a80629317061c219898b01e12a2615786fa90d721ac32c4a878c5e0f4a542c59f0ca6254c300852e92c70bc44b14a838e320dba540c59707a529fe2af852e94fb0bb445c487990f20dda53dc039077129e64048625102d29de0c2837290bb15b442e4a75832626fa0f4c2ef03d129ce1c7854f12f223cc29642b385120aca538c2cb02420c42159c1c304950a9e15982a694df184c2aa8567075d225e33d889694db118c535c4e3089611443018429124e05d407441e983d20b0c18f82e080c7075c03185fb0bf2245416a4a69825e04c40af804f0d461a9a533c2ed12c9018e0eb806294cb256c3b180f113ba13e2531c9f1109d29860b480e894bf10f421f8a5d80560e9a45bc8b70c95287e1768a1e94b71afc3b04a59855a0cc41c24a5185da29523ccca390b1610b643887990c89076644982d0839b115c24f86470f2e1db43a38791071e153c4bc8a51146a10c42c485850bfa17bc20f842d0e7207340ec868c94af0d34449890094ab0ab419583889473162c51c4a53886a262c0794a51871e153c527c5250bf210c2526c41308e2142a525c2ff011a1b3617e82ff0ae6045c3668738949302bc0c38966946b107424c8a350c8d287e1958a1e9427284c3dd46f78dee1efa523c33701860b9a520c459093e2904321417d821a05f409749b388b226ca444c49f1111290e442864694831e5c3a38438946b1e5c3a3843094630a6c4a84a218a2a226a50fc38307120aac48b416582ae059427c499d8b8218d433745118e661444342498d8a2e14d24bac29906920dc21cac76b10da0e540ec89808ef7039407a45918b220f2e1e5877a8b6f16dc33447358542063c1bb44ab8e6a12aa3e3c7eb0f8d2586163800c92730cbc4a689390cb1250601981d90439086e02b802e836b08740da821a8aeb15d411a43938726164a14ec29d0439246620985068fe7167c3f948218e9e1cca40fc2bd057e07543428a3a903b00dc0c780f6903706341b947eb81861bde068800c89370d1c5054495892a13e223cc3d907ae10e2088c41d0222126c23c84808db306041a2837288f3107423c84328d6b107c0adc6b501c905660ac815b0cd5065e36c81968d230b040e642158c52136410a41cd839a144421682ae808f011c3e94651826210e4022838b005d176e05a86a88b5b160c3284409866a1ee2023c047102d0d3615d8a1c859f1c5c1b84215869a19aa0a4c38b07f9011e023880e821f237416840e3868e2632025c33b0ca9) (ReplayFast.packedGroup 6 0x236c3e98aad134a20343d58039042e087410185470a9a2b5440a423d9032245c0f3c63513fd027624280c315e612ec40884b30c7e026c24982b5070a0e241a082f30fa6089433b8819134217045568a7903ce19242c1842108c217942f0807b0aaa051c1d7809d089d0896061838905e61f4c17a83850682121457984bb0c7e124c0a181e7134211842768aad1615079e3ce87050f221c1c4048a790576255c17e82d10fd208ac0e4859904cd050e48089050e4a2022061c48515a6066439181a9102204ec09b8143034a18fc24981e7079e0f44265824510120aec480879d0e0a030c1be88828187170c1e7838105a2089411e85790186236a112c1c90b860a4c13287e911b6076c112881315f6145c47d424591ea0914186424d8ace15a44068adb0fa507f605a85670ad220344b387d283cf1214579880f03421eac0d4881108b22b4c0cc87230276124c4e341bf8bca17842b38418827719dc40c83590b9209cc243863513f60f4a061c5e50bc215ac20c409b8282026c09d81fd1342079c2bc857f0186194c40b40c38276050404d81fd1342079c2be857901861fec40487e90146124c31f8893037e09344098561082907f606187fb013607f440b8819014627a41e883cf102e030c3fd813b01361fa40518493049e132c06980c5087600340de824711aa20244498812849f04ec2bd857901861fec04d87e9097627dc4078a3305e60bd43e981bf0f562024123824f075a236c10043ad8e0221c41d64a338186026c0a0838907060ac447a81bf101127a624989ab102226be25784bf07a526ae33b89050f3a1c1444e88db05b1139643689ae85070ac41c440c381361fa405184930256030a126c9a103ce0f3c1e885790af6139426541e7849a0a0c14583848277026c3f480a3092604ac09d80c381a20354061800d1356205c162880f05da079c1708945102607243e9858b14ce204453989e392fe20324d5c4b509922a1c4a6413b813604ec15882a9056a1cc440481bf090b07f440b41bf8ff6236c3f480a30926224c0a288130b0606fc2af84850a6e14bc01481c103ed121601583f114660e920dfc43b15e6145c53f413b8ff6026c3f4813b0146124c0df8485101e131c06980c508762bcc40b800d0a3e1cb440488931026165429a48938b16076c0a2472d8c761cb2242c09b0fd20504051849303fa205c1c482f311b60b6438186930e961e5c24288130b16051432488090c3e1c964d08818890b157c3098455086610e42fa838b13d219221d6c3ad1026145c2af85950a610eb62c58063140e20341d6881483fb12d426481fd151e0f4a0dfc0a30276026c01481bf028212141278388890b0704005802907120bcc17a81f901ba157c20ac43b0a5d093e01482f303ed07fe165800c837f07243fd84930b060fdc0fe8817028a202439283d30c76165418a81bf03fd07f61fb89e2828b1894449409b828a028c24982ad082a026c40481fd0b06169c40b8a79049e09940e484850ff6224e4eb88930c911216061830983c60032127c5a7102e160c0a0822b049e29443fd424f89260aec324879114b21c1c1a082fc83fb026c20a82ad02820514135826f037a00340618a5907120a2c179824f03fa15ec517409b882a0ab40a0814513421214135826f047e0034061809b059608ec11f82ad14b20e2418482f303fa28bc4ed860c890b206405185830b4e0fdc2d18599102e204c1e9861f0e4a120c2598485095e08fc4078811001a19dc05f80950f5629041c789ab101910561568141028a002406880c901a600a400f87fb0f56203c13782650b4616644098a5907120a2c179824f0fa623d4031841510192c5e31e812306211b262bc86c8962b18cc3298ad78c662a062d2859707a612d432a494d929a194c56b89e3896a2a0203fc38907060a1403f89e29627041c0ba872293d710a44f54b118d561ae40724aa78a1a1f4c3f4854b0f31213e44b8aa70e2902c63d8884f0fbe03b43234001800200cc05880e501dd2abe3828aae961f07540e58684961b150c29f86010a3a172c1054a838dc62a0a456caf3087d1e562a7879482ef10844568a9902ee2bc400380e89617232c1d74b098b521c4a2dfc2410b3216fc2c048bb8ad20be23c0c1230f011b9605786e4850f16841434889884222ea315c67d111104463158110948f0834023473186361cc23c4c2c90f11274633e89d0807f159c01f4a358c4628d2390c7650e41049631e81248e8b15243a24a2f855a28ba2abc2c7148d0eb62ab83ac8aa3167c2a847f38b4e1fca55fc63b157d262e19c88e28dcb12a44c5461b8dca0b4217bc2f70c351da61578768960f090418a459d8b3a194a582c76f0c911a3622c867d089b127c4e343698e320dd2044c353062a06f412540198072117456d80f5003202243464125824a0b2c005800707a21c841b48314877f114c1df844c84d3093c1344b03866a132432c4b01815e261257fc9db0a5d2af61928121029d0e4647b8abc871b0e341c8886695fb187c33b866695f717842f383ed0106106257cc38907020d645694a4f8c921e5c3a3876d149d2bde0ed82d695eb112433744d390da22142694af3898a12cc1e94af1888210fc1f883a690eb116415d80b5093e21d22dcc60f069216e433448e7858a239a508c0d114212bbe19082e295db18cc16183230621))) (q (q (ReplayFast.packedGroup 6 0x203a022c025102e1fa40518007056a01a400c89a1070a202453c83410576224437d87010d261c1c438879705fa0bfc119822d045e042c0a6805500f6016440981db0089016602e83d300b2160c03fc55f0bd1016602c864880bb16542e085e480b318dc02c866d0abe179a02cc4910a0e108c408849f101d011640b87e90a42162c449847b008a16c42bb85e70a8e14b429383df0a1a233c40a811313de0e3440640458bca17a42e28547128e2052012c0191279001e02c8129023620240038917103218a402c837b0682009405180190576224437d870705fe042c0a6802300ba0f3c1fd83ef0bca17a404e85550b99001e3f4802500b2046c40480a300320e1414a82b10e461f4c003800b0012064440b82ed0ff6011446d82d910261c0434a807f020e033423487ab101a11ac01c88d9043a153440a407f8fd2009402c811b10120e1400380190e4600240c8881714f20ac417687fb008a204c28c88db00fe053402e83f507f629fa083c2f501b901fe40880a305b21a4c3cb87030e96256c37d870705761c8c0a982b10fa6042c09c811f02e62b741818233045a01fc40c8677120a1be424f849709460bd42af8583101e233c3d5839b14521174406407f8e46054c1b3865b0cea01fc1a785d30bb20f4c38683d507fa1ba41c583a11252203a022c38505621f4c3918295014600640e9858b03ee01140a68173020e1be4380869510e2281c40a824b102219dc0c188188497141448c8103101a1eac01c879483ef162c1c282b10fa6074c14a80a304be1bcc34988910251064632c809b0b4a0f4c02e811f0299001e15887d30e460a543f4802500b2046c40480a300320bb417a87fb0f56236c0c882d910261c0c380874b0dea21c4003800d01a6008c407814d0e56047c4068a4d102207dc40b86590136289a0fbc49f1125001e01287e90032001c04b814d008a017412f83fb0b162c0c40b41918abe064400681f7012e053402e83f507f614da0c8c0290056008c29b814d0b2a168408f83d28237016401287e9003223d458a88170236204c0c883848493127c21c41918e460aa408e8731029a008c02e83cf07ea0fec1258519037a14d208dc0a3023604a617687fa8237162c47a81db05b21c0437a8385052a0aa412d822b0e61016602c880911ea0e0a02cc0590711041e15d8af680b3042440c8629004a1fa400c829505621c8c3e9838302e205e40a68045004601741fa83fb07de2c0c2838817102219dc08380591025041e2c581d311d101662af8a950a5d009600c814b004a01640b8838280b31c8c1c440258032052c01288f5023a1c8c1c24025804a00640a883fb1606205c404801902a200941f783fb00b20fd4022814b0fd2041c08d8171001a0e1414a82b10fa60bb43fd895711b61c0437a825f0b16204c2af85190a5d041e3918067070a027614885e4804b00640a5810b02a21fa402e8007004a0274391838507120d0448b88f5103220240948629091e041c40b82ed044a1fec46d8adc820f254c4a688130ff6076c15d8a04813b00640a88027004a052c022811d023e05c41e988090fd20e141c1829505621f4c04d881705da1fec46d82bb11421c0437a825f0b06162c4c688128137165c32c407f8b8219d200cc09b00321fec04e84bf035201fc39182ad056a041c176838280ff02740d4801900fe1fea04ec0190ff6027440c82ed0211060e2e2867482132be408481990e45027600c87fb013604ac04e87d305d6270c0f5813b1289027640884850c3e19dc04e880f00321fec24282ed0c2a22e42b38813028b0734406413b858a258209bc66b04fe199a063c191006e03d204ec4bb10222bcc00c87fb090a18fc04d8493013a05ec0cc8ad3034a04dc39182710b86091409d8a79028a206417682e907020b8c063828b051e182430582c5001a00b40f58441030618142c0418388aa15bc2c185990b2a204c3258aa70f3620543b1879315d213fc201880c828b18d4139410987120e0c15a8916813b2bcc00c87fb013602741768a5107120b8c304860505860b1430a82490bba175c2c0410786f605c41748147004a0172061c3ff0a8e0e2c1e18a7b10190276154807f85da0e2200cc09d0186121404d8493101e041c309807f135e204408484850186203c249809b020e1e1c3d5822508aa0a0c1c283410032060c4048a57028a19dc40c418391ea014c0a3886109120fdc1e941458682030c24284930136041c3c387ab016a18fc4d08917101229e402982bb1122051c37d810b0d35006605a87d30c7e124c09587e911b627a410088190df61c0c4d0870712b61d2c4048a79087210cc15d814505fa0f8420e841f0b0e08bc4b5897d0e721b34408880d03060062141c0b509261c8c156837b0fd227a440c89a1090e20241e9889307e20fdc40984eb0a5e093e30086728213203c24280c30926026c08387870f5602d403f838907061c8c156835b13d22062083c2250fa618fc2a385670abe2034409838f00c61eac17a838907061c8c1568b1306aa1fa422a8a790b16293a03fc0c3090a203c11287d30c7e026c1e783d10996093c2b3855f101a204c03187ab05ea11cc083807f0211093e1e7863f07a225ac265422585e60a0a10bc0631025080e2c5838f149d0276242849309762bcc408809d047a19dc48282250f3a0a5415882ad0db6) (ReplayFast.packedGroup 6 0x20643148ad305220a3c145837d035220440d087ab03321c8c00c8051102a01042c1893b102e19dc322879d0e0a220c1a6880e808318a440886590bca178440b855f0ace15a433b881308322a9c02d826a804b001c0d4881103421eac0cc8723034a2b4c0bd8019004a202402080450392026c3f48a25102e0bb43fd82bb05a21c0c4ad80c30cee20642e48273047a18dc1e985a900aa02740fe880e81870064003817b034206a456981990e460094020804501361fa40e48809144a29e417687fb0576205c16886930f2e1c0c4ad88110f56069443a8645101e160c061828d04d604f456740c3902217942f086110ace093420c80a307d2111204ec2f30b9209cc51785e1155a180c57285550c220ebc074844e8137006400381a103522b4c0cc8723004a010402287ab04a20724404827110220bb417987fb0fa607e415d855f013a2a142f0881714f216cc2e485c705a2206440a86fb0e061a4c33b860f0f3e256c3cb80890c8a2b34480821515fa203c2c78497119e13c451480a3159d01160038041004a20240d4881103421eac0cc8723034a2b4c00c80450ff60aec04d87e905e61f4c46d809d0cb2205c53c82d10e061c0434986af10e21e5c06180dd01a6204a06ec58b140e191440a86770b962062069c55f0a6e17a430983e907821062061c6010186162c46388128187180c32286490cee127c2798819101e17242f285e10186184421e409d85e61f4c40482bb102205ec2c1893b102e29e416887030d26256c3cb86450c9219dc24f8819101e17245568273101a2bec3018adb0c22056204dc025101201143fd82bb008200645128a790032289440b8007035220440cc8723034a2b4c17987d30136204c0eb82d10e021a4c4388797013a160c5038649102a127c2aa85c7101e2ab457d409d84ce257414681be813728bc2d1828d04cd022624f8a56808b0bb4020402f8032196404d89371299009600381990e460e040038ad3008620640038ad303321c8c01282ed0ff60bcc46d802f061a090c0d28245035220440d087ab02f6006402283d30c7a1c844908b150572182c40b82d10f0219dc38184d50ec601f440780d3159d011600381a903321c8c5698025034a00bc122830d0566090c4ec8051102a0bcc3e982ed0ff620440d087ab0032011440980550c22159c4068063101e02242f28ad7102e19dc30f8aa681130fbc1f4814f084a01de069800c80ab179c1f685e080a315542a185e715f60ef430940458abe16842f0402f800e2b4c0cc8723004a06a44088019024600bc0208659102e010c40c861f0cee0bcc02885e10abe155402240519032187c2e1828d0b8e0f4c40a8aa710260a1c3008609061d010e31c82728083001c0cc8723070100be00381350242048c0998ad303321c8c01287e9035220440d081a502f6006402083d30b4216941f9881710261eac1c082ed05e61fec46d81f900a2010c017800d04860c3c300861d0c72071c40c82090cee2a9c40a40438f5600c402186fd101e11b422240518592110c006880f005e00c437e40418b0618ec36485970b2a0ae41618817102609cc3fd81db103219dc0ec8942804b08ec1868123026a007e584826a800f001c52c801f000e0ab400c88f500a6053443081231611007e00c8007144a0ab44048a79004a1fec15d801f02a2052c029810b070a0d040b882ff00ce1c24148869305a2089451787d303ae204a00fc0070032289440b880914f200943fd82bb01460104448805100a60ab41c2891710321bec383834105fa0bfc02d80230d261e5c380887104a2089417a87d30f5601544088a4d101a01dc00f8089101e0e940318813145e168c2af829115fd0226526846b0a0a29bc0bc8067051e0a445178813118a281c30385451029007e40682bb0146224437d8707070a0d0417e822b0e061d2c4ad812b0b06190413381c90112203c062846b001a14140f281c102f22314033860309160a4400f408980720aec17f845b0bbe272421c80f302aa10741f08a4a80ef04ac322814307ca15cc23d84ab00c6164202ac6770c8a050c1f28573093e125c2c8880f155a14842308421153d014637d8707029a042c17f834114b1010600382ad071100965288006803f16041e9400780321fa400382b5003e052c0858025103204244d0838510120d040208817044a0bb43e987fb03a22b72022c815154e204a020c01912ee1952012c0070032007c0a8805502960ad432d8025102e026c1c283d302460d92012c0070032007c0a8807b145a196c0038019003e054402a814b056a1fa44088225070a0e241b2830b060a0bb417a81230ff61eac1e988db00821e7456787050402203a00fc007056a0e241768025102e1fec02288190fd2028c00382b500320e141b28051029a025c091830706160c1400f8411082e0f4c40880410f3a1c1416c82f311b5010633b8903120a204c24f8517101e1084306401f8ff6028c15a8085013a040400f881301ba003403b8aad008101de28c81e10446071a028c7fb008a001c15a838506ca206401288170fd2028c00c805500a204e403b807b013a204c083807f0b0616544a183d30f3a049431e87650e0a0034044831505b2070c46d85610451041e40c8677145a204204ec1db05b21a4c3cb89030cee2044285822505ea293423587d30f560176406805980c6)) (q (ReplayFast.packedGroup 6 0x232c30980eb155a157c11f424d8972043a125c24b0fb215243f0424b8a9e152c41b424594d6204211fc3af02ef10840bb844e847b140444f87ce846f2b2422542338a8e25aa114c001103108962af89a6842f116c10b41fd816a05ba015c43d005610fa087c43d087e242452e4001821e000440b410f821e118440780b508c6204422a85ef0bd607f2000c60f102a00043e989cb021e118440780b508ca2034231881100021f4c22a85ef0be20bcc405867b0326176c404863315be085c40942238ca6169c3f44217809e07620fec677093e24b20fbc80b000e1efa0f2c8cb1029078622c845b1065043e000860f102a1f4c2ae8612813302643ac40ed8dfe0b42062c51b0c7616fa000c0010c1e2ad440a4051884e1e02000c0010c1e17bc2f880c5105a209c465845508c61194414882500c620ac063882f0aa20e2c02840c7816a127c49f40c58c1e205430780c5102e156c40780b50aaa203403188130a2a2b1c4b58811093e26aa062c20d102a156c0628333066a203446d87bf0aaa25ac4548810818b156c406880f0aaa2a1410b40018c1e000440a40b1830e2702000c00114362042028c95f009f1d343828a1c808b17c430d821c8003183c063845508b2282402880c708b201142498229032619ec2f880ad1522198c00082d3069207440ea87030d261a5c3b18719026213ec39a83dd14d100062f880ad1522198c1a580c708ba064c33d82d5021e1c0c14d82a112b61a5c3b1813109f60f74202873f0e7a1adc3518001009d011630780c708aa117402881930cf61084466860f008a10f421f838b0732028c3548809157e232c16685ed0be2050c429884d05aa1c0443885ad0a550146063867b01d603b405884930946125c02886930e321e5c39a8975112e0d2c40988f7119d01de56780c500ed01462f882d105a6075c02840b18c7e08342f585f10c8e02c43ce81d7154903b6063845908ba19ec30785eb03c2210441b80ed08422414249804483c3031c22a8367041a03ac16682f91571031e0c9867b0c1e03ac2f585f1044607240eb80c703c207940fb895106ee160c38b886305a6028c0288993046507de0f080c7044607440eb81930cf6183c0fe88530fea08cc05186a910120c9c0fb41fd83c2088c0eb81fd156a20fa0fec1d103ae07244c987f30b461fda0f2c1e1018e088c0e881d70392183c0758213044a028c028823303ca264c3f981fc83cb088c0eb80c703c2084c11280a30c1e03ac02881e504672b3c420405181462b3c02841e5839219ec4c98583028a07943ce4225832617c44da41e1844617c40f0821314e907862f881e10e2e218c50e41e18cf6064c1bb40c78926031c11181930be202b40f0420f8cf617ac3c986470cc62232063c4930446064c2f880c703c326d416982130449031e11181d5039607840c9867b014a031c44b83770696198c10984f90ece1a640ad80f4818f072c0ea81d10e2e1c6438d871d10c61afc3b184ff09f219fc00286870cc6198426c873b0dde1ae407280c701ea2aac01c820f0426101414083c9046d07860c9867b0bd617c4354834703c2029438a871d0e0e1d8c17f84f908fa1a1c26c86cb022d088e0c9867b0446043a114c817101e131c3df42258cf61c0c34987630e3213e43318374821f17c408783768447088c0c9867b0be20b4438186930ec61c6444b866309f20f6427e422385420a640c9867b0be20b44381869312b61d8c38c88970696198c51d806109fa1adc39d840515b600e4052877a842b1adc072420b91c61fba104c6330ca907f6567884283ef18cc3f9865683cb1c1426185f1112e0b4439a8975069607540e58aaa83c30d1c1b941d9871e257a0e3c31d0ca5070e1ec88ce8137026c16c41c1961e1d3c05582d28343070c105419183a20b620c1c32305c505ce14d875682e306543474159804609ba0aac0e108a505464788744829f0a7c467414d8586266a094c2bb01bb075c4398a0680a70bbc4734051907e02d43d8401f80a20c9411f8053003e0a8c094401f847e0c940a6801f01ba0c320a6c051064a08fc02981298b5209aa00fc051064a08fc029801f0b5209b200fc8ef052a0d040288129064a014c0f1801f061605340a38493097e028c408880b0cfa1fec04e82ce81bb04741524051864a0024028823f00a60f4c396811d01ba00240288712828b19e44a14143909a075c402413d8e021a4c438879712a904d6031880c8253007c31988168237183c286821d128200dc1d58a3a8227018c41d410981561a02083c49302a1014e0048051064a016c0298788803f0b2411f8325061e0c540b880530012014400f4101847e0024028832502021e24186805b023a007e152801e8203014c08088ef020e05c41524107847e00240288325029a1cb426283d28203014c11f800900a20c9400f4053847e002402883250592016c02983d311ea0d7c28f872d0c7605c41b188e50522098c2c040dd854a09aa069c62d0187194c1fb8654816f1f743f184a108110276431888512560b4a04dc0b70e9d014619281230c7a1d94492404588da215a020c0b3072900be0538a22804b0d5c39b401985d20b8416286f6800f001c0d481a5102200941be88f5122e202440c8629003200bc40b8677110622e443e8615101e204c3e98567028900663fd8007034a009447a8809122e) (ReplayFast.packedGroup 6 0x1fa400f800d001e2adc33d861f093e191c3ce84c312ea1c1434581c10115032e4cf87fb0cf60eb4404835507861fa201ec4670196115c4068109007a1fec17889b8807b205c24f861f0cf6191c3c8879d0f3e130c0bf813710120f6405087e9003e003401e881303ae2adc045410988ae203408487fb07de060a084c56711d5032e065839f02120fbe1d6839e819719ec0658817093e27d43d1813b910a2412065c67b03061fec06582f106760ba417182c3027620240f7862907de1fa2084c1090ff6032c17882c315dd042640b849f0c3e0d241a5867b0f26065451d86a70116072c0ea8b0f0e9e04241fdc41f1391060e33d83a50fd20cf41fd818310110fee33d86290cd605fc3d243ef8e3e282a0f9c1ef05cd00f601e81f2879701cc27f40bf8796164a050c0bf014104b60968430830b157c5424171830a05c21d3c88d1209009e01383a6830718cc47140a185960282073c2c30305028607380a087db194c32a858309262a3456c439f868e2022050c429014100b6578802d0881086e15e82bf017907ce1cf81f304350f7e25480150f3a24121e4c2bb07910e8619387e687370dcc38a87170f3e218c49982d087231d3c1c841b78cf62714054c79d002b130c38280a88007074414d867b0742065435386eb00061e7456689030735000e00187050d62005416c417f8cf605fa0c5c1d10a06282a0bfc347036d02a60bf809b81360afc054417f92ea05fc1b9818b06ed0f76286854b147108e619182e0802b005411c439b8cf60e6c4ba861f120a191425184970b22233c0ca83a087b3187c33d849f0c8e1e7426181d10742065404541b78576130c382870b036e0dca1e8c4d709290f26544894887870cf41e0c8e30b4e18bc31888590cb10ef619388e2875b18cc19483ab9502194a16ac63305a90ea6431886d11d90e9614d83710e2a1c5c3cf8863126622821d1c18d15c10e8614d837683170a8451d417f82fe062c345409b961e026a1cdc34b14ed026e04d82d0872b0fc41ca41b7929222441b881d5036d0e660c284f8872b15442cf83a5005a264a1bec76f0a590d8e0eb838f12290d7e3d287a30e0a1dac48740c783a2153c3cc858b0bf6031a1adc29b14790d560e883548117187c33d849f0c8e1e7438287910f3e0b4416c808b057a02ec34086850d4e28ec26c89d2836f02ac0db43559292237424d434f914a0b6218ac1930cfa17ac22c849f0c56198c3c940a182420282175c2eb0ce50c2e31a83078c6e0f4a182c3a312950c0e275867485d713ac03342cf8c7229c2158c66f089214fa13fc6371525086e064821a8003000413f8ac10f550a4e28d805507a509fe15882cf04fe20341d787d308ce185c30985470abe204c0eb829307160e3c4078421116203ec22042d5864e194a167c47505610ace2f5867d07510ac600087aa854b18b433842a388ce273a149c5ed0be224ba0dbc185036d0a1e40c860f102909fe2aa800113061eaa122c55d0ada0eba114c1811555085e0b386b283fb2a6422041d98c6a1de209ec3ff0bc904d61d083d2818f04f416840b78b2e289a027c04f1075000605b8001016325944084001800202dc30b84551106205c063880e800302dc43d8001016e185c22a824501620cd440787bf016a128449f40459402185a000c00112ee18fc02280b70c2e115407585f10fae220c2328827104a02d449f8039092612844df86550f8205ec27a8329148d044e3a288f303b102c60fe800112ee02dc30a82930225013e3f2885100c62112022c0b70c2e0114230813503fa118c2f785f1107a013c058413588ca09fa058c83d03b2211a022c0b710f604d405b861708aa18540fe811304520914022868d101d01162f785f1050e01143ef82170fb501160c985470be200e44df80b1008a210c3f787c50c5a0cf414942878bde17c43ec8831106a20dc41c80b51392037424982868527194c32a85cf0b2e289c241866e84c720e447187ec848b02dc4414229816e265a089c0b70c2e00043f2885111061194089884483fb02dc45c4135941a02de07585ef0be208a405b8293016a2874381874b03fa26cc09a8245052617bc05a85f1143a1c0c3a581fd1366087a0fec0b7045203ac0fe813504c60916308855d075e0912131c1fd043f25ac40841fd816e0bcc07582cd117602dc11482f30be20a4c2f780b508b2272424981350c26087c3508817120e202c2f785f1143a1c0c3a5895b03fa038440681d91026166c2d583d304bf139c437421f816e08a42f88293143a17bc381874b08b204d44af838b043e17c450e87030e9617bc40681d91025087e28a8533043e09aa09ac56d12f902de11f822901d60b342f785f104c6115430882f9026a1f6c4b580b513921f74249849f0fc602dc48e413584c6184412f829312fa04d44094293847e203a12fc0eb059a0be4131861108aa08fc11485ef0be2203c05a89c912d6124c12f8817093e204212fc29309ce097a149c62d0caa0de433942878b06241a141c29506dd0a06316866e808b074414d804484ff118c419426b8b8a1502131c7d30c2608fc131880f1026018c2b3880c84c708fc11480eb0bde17c42b188d9075e203401c880f016a287422d87031392256c3a5849301e60384227842704be205c4d9824484bf241c2cd85ab07a5076622d81d8816317c4058423f88c2)))) (q (q (q (ReplayFast.packedGroup 6 0x1ed40f8c32106ea1f2a0b7c0cf02de01320dbc2c3047105be1a3880902de0bbc40b87d3064618cc0c2822303a6204a0b7c2c303920b841918816819f033c080c65b06ce10ac1aa40cf809a033c037861f05de18ac1a4834b02021f4a09dc01f0ded040622c8193093e19ec482879d0f2e130c34c87470e6a1d5c0178213162203d2067c61f009a0724037862b08b2064c24f861f0cf60d1c1a4834b10120b0c08082e509fe028c47f892d0e2e1af420f875702de01d4588406f8cb60d9c0db404d8cb60d9c215806f102e196c1b381b70cb60d9c21583a7093e187c0ad87fb0cf6064c22c813b020213fc0268075076901364e8867b08b2127c0c984ff06960d2430f80cf0c8e1e743cb84c30d321ac43a38757005e0a6c51d86a70d3a1adc072816f01ea02bc0598ac300761004201804d0b0e08c412e40cf8fd20d1c40482c3063e0b840f88813032619ec22c834b0692033a09dc49f0cf608ec09d875e8477127c30f867b04760ed632388870ead08ee33d8459093e064c27f83ff05de1f4c1a3880906960d2432d829505420a6c3f480cf063e204c2af823a874f196c1b383a7036d08ee0f885a31136178c133823b13b5086e059821a8203127c30f867b14861d7a067c68f0e82127c30f83d109fe033c46784050b0a0e3c0808642819f162406789d4874f187c315439d94060fe44fd828d111d01be4088355036e01bc191880907370e54039c4a1015e0d1c039439586761efa1bac4a1015e01ce0c984590cf60e52037c1b70326116433d835500de0e6c1a0834710122bb40858371015e12841ba812f05361b4c36886bf0e8e1d7c07b807308710e6e0c984590cf60dc405784a1072b206c1da80cc86e30e6c1ca40cd8e3a1d8c0c984590cf603341b8439987561ee21cac3ab0f7d01be0378347072a20221b4c19314520a8435f836881371ee43e7801f0fd501be0db806f092624f2037c19308b219ec1d3839d076a01bc1cc809a876b1c6438e86bf0ec60f2c07b43a7872a202433d8193112e116431488d709b21c743b18371073b02bc1ce43a580a60bbc4e682e303d625821cec223073718c43178a270f7e216c32c439994b603da066c67b09b2033446b875f10da261a1b8c45909fe0f4438a87170e321e7c43686bf08b203dc21c847906e10e563198222809b0044026437586ee222c0974371876a0dc2067c3d707b6033a1b8c4050e7a1cec37480610c4e16da1aac15b0ff501ce009807280a312d40284305815e1af435f86d110da1c64098843906ee0dcc4ba8735002e0f8c14d8a6885ab037c1d5407388b210e427f80f700e611e41da840500761a7c3a0415b82b6202a12cc63304b1056e0ad880e829f2b340a7415b82b62042169c4db0ccd0ae630f86790e2a1c5c3cf8885013a19a40a28499094e16d42c881dd038109e625483a68483187c33c86fb0d261e7c38c87970cd20dcc4ba8735028a24140c086a707ca15c424c86e882b7056c0db868d102d086e01980f68383218c04e82d3093220820adc15b101d05fe48883950aa105c614d81d10a060dba08bc41d083e045a0adc8110cf606dc05a84590326176c404863302b60d2c0bf83270652070438b86bd06ee05bc07b807114761adc0b887be8383116405a88630752080424984a10f7624440ed87c882ff056c1a581b70cf6064c2ed88090c66116405a89b707521c5c35e875f06ee05fc0b74171894205c20adc1b70326116405a867b06e62a4438a87170e3217dc2fe82bd057e1e7c431886d0d7e19ac4af820102de136400d815a836f000c3d5419590c613920bfc2790d6e05c607280c1857e0302001c003103104262b48ad082031e5c067c76d0e8e1ab421840039582000a066c4d90731030605583fa813706541ba807509fd00f6233899e8007204440587d3007a000c3fd801585e2220a001c0150006205c0db87be800700f4066812b002a19ec215846701d61084567849301360d041a3834b06920e7c40b8af30142187c323863b0f3a130c3828003064a0404120800d061e0c1415c88991025000e3f488db1142000c10d82d8813700f40668acf08ce10842208015092619ec40b8af30c3e24142b787910f3a1e7c26189f50cd2282c4ba837106e613542d987e902e20a5445785990f0616ec29c83af0ace0eea00ac7d308ce267c3fd8467002a00f204cc51d0381005649187bf084219ec00a877301360e7c084881303ca075c319850d0a9614a429e838b0962110406080cf0132234c00641098c661084182810909622b3c060809911920032084c6330a2e1de40e081fe8137248c3df867b031a079449187bf06e61c5c431809b0dda1c5438380150f4a1dcc21085390212135445789eb075e0e7400681b302fe0704404862905760d5417e86690b7215d20e0c2c9116905fe28c851f102612c40eb854b0bfd04261d2839b0cd61fa40eb86290fe60b5440440bf87b602fa01ec80b0fa600f433d8467101e05fc40b861f036e04220bfc17f133e1fea0c1c1bd001905fe0c6867b01721aa41ad8809026f1fa431983bc8197032c1e087e681bf037c49e412191962012065c33b067a1f9a045c2cb02422c1c1e9403d901e1efc233803d09aa27ac26c867b0196205c30f808b02131fec1788619137220342af81cd1025022e40b849f0c3e19ec323879d098605fc4ba880907b2) (ReplayFast.packedGroup 6 0x15a44b540058fa60064002896900320014238842b004200fa002c01912da011c00c8005011e022c050880900ae1f0c05f87ed067a02ea05fc019106a075c10086fb0e0e18a41a382bb05fa0bfc05a8171045a06040c786ab0d96045c1e4850d017d015e00c8005011e022c023883503ae080437d870701422024314834705760bf417f870110e202d431f8187021a015c46f829905421a3c3be8a1b03ae20dc125850d025214a42b983928143011c00c8005011618fc319805b0f86061c02b8263064e1fb202bc0470032022c047883503ae08043808695016a0a6c0b8835b0cbe286c0eb80b5106e092c08d404780320014047808b016a116c031803912da028440482bb136a061c3e484c1142a022c00c8005011e02d401c845b00c610ac4b680a110120aec4da817b01d618fc0c387c90982011c11e823300ad0286319805b01421f24193823d1565023e00c896d0116023c40640bb8c7e098c05d87ec817f286c41b408f800a031c4018019019220241a386290c7e033406587e70f7a02fc04740bb8176246a066c3470c520e3c2a7803908b60064277829b03a61e5436f86e10dce1b8c436876b0d5e1c64395852d07720dbc3488ac30b1a063c39e8406817f0e3c2a7803908b60d9c09580af14920cfc35d86bd0d820944383886d0ed61a9421a811101be0ee42fe80bf0ae60bf2064c38f0a9e116c319805b0f7a02bc52486bd10da1dac21c81af0a21031e40980c906e20e3c22d80af1492031c35e85a710da263c32c40c986760ce43df80c7871e153c22d80af14921af4436876b1302074c3f440bb897a1d42055ca4912b2038a04ec341073e18cc1618aed061e195432980c3091215e41e9408b803200140c5896d011611cc465880d102a153440981d7071e143429487730e0a0b644a480b91012016c3df408b8032062c4b687ad0032001421587b113fa153c1c7808b0e0221c4294850d0139022e16c894915c6022c40440a18ca619540618597095a0f4a04eca1b0f65023e2d3886b11c5022e3d3805b8982096202bc0390402177c380836d1489001640b87d3000a26f400c402194de104c238856713620f141e381050042277c5264005800a015c0e5880d00c600644b680b50cf2023c4264057800a0064231896b14de151c2aa855f101a00644b284630c3e19e402d881303ae0e3c063835f0116124c04e84d500ae27d204ec45101fa1412045c61f01da191c2fd87970eda14a202bc1d70cf20e7c40a87e90a1a0f7c29487bf0eda068c0508325003e1e5c006890500ae0324083405b8c3e19e43d989fd0f6214341c785290ee61db4382879705a20b6448285fd085e27f43d8854f071e0d8c2168a35017602ac2c485850a1e1ccc294874f0ed100163e981cb000901063f483370586007c0b7805b05be18f409184af0296069c4904005831603ac00c8005007f11c4537803e800b00644b6818b01d600641b3800505f22592002c019008225ac4b28547000a204a02dc05b0f7d00161d7880d102a19e41c780cd0032118c26f81010f7e016c002880880b70c843f4801f02de07bc16f800d03be2af402d808a80830ebc33c8341073e204c40a880d019e1fa423184df12ca045418f87bf003e05bc0f782df013a0032002c67908b60e3c51a8039019e152c0e1879f13ea135454b854b0a1a001405980410d7a03ca0e1c0390cf21c5439387910e6a1b644ba83b9120a23dc0e140058cf228d430f801909de1c1c3cf89f50cd216e426a85b50896106c52982af014e0b0434080050ea61bbc26d823502c20c0208ac45b0cf20452096c187015e04b445141cb8aaa25ac00c41c185e21eaa0c5c0190f56258c3fd4115830e12a41828a4881371f3c04d88a6813b077c3c2805b1579023e04782410316287410082bd03aa0ae41b989750e6a08a2047c61f003213bc1a4834b013a129c24c808f054228ec554868f0b6a144c3ad81cb016a187c0e0408f813a1264253834b0692187c0478115031e28ec554868f0a261d6c0f581cb83aa072c587874f1556107c54441eb816a187c00c84ef03830b6437d879f05a5045604e8499069602d430f801909de0ddc48587150e2e07543cf88630cce28743a7875509b5023e04e84a70b6a1994047409d816a187c323809d0f3a1c5c3828735143a207c100408f86960d241a380b507be187c0e0818f15521a9c24c841d0d8e191c3c8879d09021c1408a808f143907061bb890b0e2e07540e041df895e12fc045c08b0c760f4a0b7c7bf0aae1bdc453412d8d8603c2080c18704f1037e29285110bf617e409682fe819f240c2c587970eda1d12066c9030b16074c1be408d8932191a039c7d506421ee2037c06f03be07ac006406f8f9e07bc184401990220064080404d811a2c4200cc16f019e0064177806f009a1f8c06f80cd0676202403987b881bf013400c82ef00de07c44048073019e1f8c3dc80df073107c600c806f02de0bbc02680cf0fc618cc1ba8398809b01bc0b780cf009a03341188808819b0c8c0f8404d80de0134404807306e208ea026c06f0cf611640b7804d03920b0c17380a306d208ec44b80cd09420dc211dc0cf102d08c61cd8816803308c440480cf00de01cc00c8395102d0066118806f101201cc02681c905c20b1c00c423991721ec2118c16f019e01340e483670cb6000c16181b705c2)) (q (ReplayFast.packedGroup 6 0x221401a86470c96134c31083e10d11022e01387b90fca0b3c037809a8103009c1d2403f858601944ca8851007e211a032c7f90fe200fe31c8926806b188c046402d81720b62002c97f000900ae4d882ef007d009e190831f0f75001601680a901d6196c002802708c200ac2308114804f033443e8005800a089400280a901d60d9c01382f91171009e002802d0cb6167c0c288b905b6264c1438116800b1f4c05480eb06ce009c0458027000a00b4054836700ca02040c9867b006a202404887ff00020422048c0ab0bb6031201ac065010219ec01a4081908e20f40318800804f001405480eb0cb6009c230802b91960402013c005013200b4054880d004e2024015867b102100ae406880f01560e541b84027807218cc19188e31022064c0734005805a02a4075836708c625ac4658547005602b40028081013a009a040c0a9013200b4032803901022024314883f0ffe21040eb81070576143409480e30df61c04383869510e224d417f82190a5215cc048847f03720e32056c0010c1e0482040c0390c7e18cc02d80810002001441f87c5030e02b43f7832701bd020640180c90ffd01963fe883100020012015c02d08c6259432d810d0196045a013c4211112297c25c810f005610f41e784b707e6009c1f48659027e035c0b6833f00162b94032808104d1032e210888914be12e421e82dd117d031606280ca8213196c0ad87fe820f075c4a440cb81961ef2073c813015a1fa2063c339141d02b614d8a830f29028605689a8813b18cc23588650222093204cc02d015203ac32d83471012028404e8565018e03344b5842109da0ebc28a809903da07fc45a409d815200b41a38809014203ac32d8367013a039c23082f912ca2ae4080c3af09d9039e31980e70002183c0bf880481cf001432d83670ffe25b40ad40a181d6028406380cd01ab1184067cb0b02ed033608d87fa818f18fc17780e6814303ac1b3809d01421ff40008005011620c2050c0eb013a0d9c050867b0cba0dac04580050ffe20fc3ed883d03ae153c01c805b043a031c3e240a181d602741b3803501170be444140358c66196c1b3808b0002056c002805b12d620fc3ed87c50a8e00e40c38035077a1fba045c6330142022a063c0ad153a1b82045c7e70116238a050c0a1032603163e888030a9e00e401a40a18fa2200c400854f007200d402d81870f790276191809c811f114c459849080ef163c2c38738806b074c06a402d902e00b4054803500ee023c0628809068e04241778811112e02843fd40c58aca19e4075865b08c2108408484ed05de0ebc28a81ed1022064c3fd880d08ba03343df80c50eca1832062c63b15e60402052c5a10a5d023e03b8035005a02a406280c710120d1c21088110326225c38c86bf0fa620345758039014610fc249845d041e023a050c679014a0282063c0eb0cb60d9c21084ed075e154c28a89cf05f20b0c306863b0c7a04d422082df0a6503162308034814b061c05686a881430aec1a380010c3e19e438a87170e0e1e7c431888505fe27d444881451202058423e80a5020d01de01a88c3005900d601a80a9101e05c4002403592da00b640b881302961184210802d0152187c33c80eb030620341d780a11022064c22e80cd0f7e01dc067803506e501de408861f06960d241cf80770fd2162c0ed80c712a101de062801f15e601da01ac717006a218c44283911561031e063829f0f3a2abc34540cd815a129453280cc819f0004067402d805a205a06ac29b10f100b60168812819f1174047c1930cf2023a016c14b015203ac016846103060ebc4e787d305de1fea016c80d0152083430f814b01d60d9c230842103060ebc05089cf05f2033c016408f909e2774551402d841a20443df8555029e03543f488ad088200b419b859915aa009c047826c819f00e430f881108ba033c4ee8180831711ac465418388c205da0c0c1870c3e19e455189bb01ea0a8435e88850c8a23dc24e85891551052e0a58117101e205c0548171862a20420a7c58b1461052e32d8117021b286c14340e38c52038a054c7ab157602a2080c6030c7618f409a843c8153204c08687ab0ff602a4000865b06ce0bdc00140a9821a1eac08087fb0152053c23380010cb60d9c00180a11196052c429414f815204343d581010ff61f4c1b380010cb6000c233854b03ae143440b814f0972202429e86290836038a0a7c8170c6612e4432853d0223169454540a9821a1eac3fd80010cb60d9c00182f710261eac23381e5021a1fec3e9850d0a96075c3d581010002196c1b3800308ce044430f8679092612ec32380a90f7d052e441888901f622c2080c1010237000408bc005101d0456210888912d6091454c4111884214f2086c1c1021a0444237865b06ce1e2c08a800281cf039c40b4115939e0a1a088c2cd02030404407410d859a040444187ae820f0f9436641018ff60704002865b020104163a282550a5104063d582a3050d01360ae804c81cf0d041cf8aed058618cc19181b701ce0c3c014809703050106020881081db0a5c0a7404180821efa071c0010791037e1058842819f19f41d140cd8cee2712063c679120502fe1968006817718cc0e340a188c629ba013c3f5004d023e14481a081170c8c1d04057830e02bc0784047844e17a200cc2bb1011001600c80050043) (ReplayFast.packedGroup 6 0x3ac22a845908b6185c30982f90ada09145368832807f169426489068077030c01f4021801200843fd8341068600ea020c41d086500fe4f28652807700144bb8927102225fc397819300220a94339804b101a20542e485c109ce13ac01c854d07a6019c069806906760ce43df87e9015e264414d86bd0d821b4434a81b510ed00260048816806b139c02840218682002401a80210856202440b87fb064619cc338891d0186139c2e0885b099900d649380218c5a18e44114009800a00d400488070d1a212c1b3842b01d625b4010820d05f226c4027402180421f9201ac00900570074013c7fb0d1a204200fc2a70ad217a2004c0051032002433e801d1021004643e87d28013002440483450686004431a86370c3a0f4c1ea801d1022064c22c849f0c8e1e743cd84c30ec60ddc27f829507fe01d4030873b10fa1f4c0b984050fd207342d4807f10250076075801388c6279a008c00510320d04008867d002d004600488090682249c31288110326116424f89f30f2500260028009003e0dac33e8341000a03ac00e884b005620ec43e845b0fca00e400887cd015e12a452486bd10da10e41c7803a802321f43f282c306422c5c5388311061e08ac013800d002600443fc4027823a090c12381c507a6019c42f860d097e21fc223897a8023034400882e710a207242c5879504b61bc4370401d8cfa0d0400b401b891a2342009c0d103e5004606881f505cd00260048193000a007c1a0801a8013002425480af0022004c1bb801d116e1c5c2c585870da221b44428131006a228c02485f5130e10dc22d83968027004414d829f001212a405782fb000a00fc01a88a30c96017c2fa825700ee058c098869f004e1b4c22d86bf0e8e03bc0098436807f09dc25480af0f3a1b5c097815f0d650076253858f116d002600483770e2e221401a871d0ec6001400e800906ee1c5c44280110682001400d861d0c721914425858b007725b4428401d88b2127c03e808d02ce137200dc819002f249c408400980220a6c13b829f052a094417d8005002e002422c801b006a2b3415986470c96017c2f9858f04aa058c0b389d101221d743b3875f014e02cc3ba869909a603d403b86e90d3e1b743bf803b0b7a0edc1d9853b04a6081c04c401b8f361d8c10b807c8013014c16182fb068210ac075803f13122044188830f0d6601940a981630146049c04b80410012090c12380d900ce048c09c813307a6103c042803101de1af443688850c8e192c2fa8583029210da00bc05304ee0a5412882c305f60d0421580eb0926127c24c84a7007e2624188830f0d66054c0b18065012e01b4408801708aa19c44ec828d0012019c06c81a70f19005e4088acd05860c4404b80a3061e08ac085829504a210ac07580f10d761af4378886d002e160c12a82570ce22764146857b001206cc03380d9162e04e409983d3081e0ff4042838b006210d400e841f10cd005e56680a30c8a17dc2fa8093086a01bc00b801b04b901be43381b30ded01b61618053007e0c44128898900ca025c051830f085603ac3ce869901e203bc22d80310ce22764146857b0012019c06c8b17027204cc1e980850816103c41940658586014c01f830f00ca06f417340658586014c01f8041061d017e01a80ed0b1e192a029c2fb10fa01ca020c9d90ce100fe31c8988803f18e440c40118682007c01f8717002209dc1bb403f815e001447f806e80230bec00f84a9015e0d04002801108b201bc38b8377007e1e7436b812f0262057c03686b2807f00141a0801f015e0bec008845900de1c5c1bb82950d7a116c22a84a90586228c495864b0c3a17cc2fa8621007e0a84359806502be058c18f812f01de0c3c36786d304260844019822b01261d1c04c83e1086d00fe254864b0b0600d4057812b05f60d0421580eb00a6010418f86d5007e042c09786d30e8e10dc34487330e221a741a8805f02c603bc009c013007501be25486d1110a04bc451810b0c3a1b543fc89270fe1014e3e7885d0fd9010618f86d5012e03640378158802312a4057801106ee1c5c4368885130e228a008c4a9015e01043ce87970d321b5c3a380f7026210e4038801107c629a2020c4a9015e228c32589870e9a1a6436b80f7026201c400883e714d1009e09685f50dc9007e1a0800501d6007c13e827704f60ddc38a87170e321c7435f876300a6022c01380a311fe259c408802b1019009e442886d004e0b0c0208459093e13fc10d8647005e192c1ed85f30c422a6c04c401f868202040438167012201040028065003e0b7c0f189650f8d007e0b7801f0f7d024647f875f00f9021e002834100a6022c04082fb012211641a880410d661c3c39a80370d6e1c6435f80ef01ca021c3f4813b0f7d0246002834100a6022c04082fb01221aca029c02703d20bbc0298a1314221eea048c81d12b21cd2040c02705860d0400280a3014e02cc040808b0122058c0b3804100fa1d9c261837708b201f43af8885093e192c3b386990eba1e4c30e85f30c42134c18780f50456084c10883e1013300d449581bb10cd010601382c300820b8a048c00505f61acc051802705f60d04002808101161cd438b8885006a024422c842f0c8e192c310803f06a21ba4386403f8b1200fa048c0050682028c040808b054200dc05382fb13760d4410a870e811b))) (q (q (ReplayFast.packedGroup 6 0x431282bb11c20abc2c2858901d1023655680d480e316bc19982ad073a289200fc06f00e20294046899d0c0218dc1e9801f04420152059c2bb0165031e06387e882032ab441d40f59016269c01040ef90a20014415409f9062127c41c408581ea10844588085030603bc04f81d9026903ee15687e881f319dc30f87430e8e1e7c3cb87610cd2190c27f85b30b0604f2074c41f083a219a04bc097071102e61f083db0771020604080e9017103be230842103f9023e1978b010e9221c4056808f0e8902a603680a88167076c47c40ad8a1a152451540a9815210840774067816602b403340f7855a2a84132828b070102fe3fd80bf0f7d027642a897707621484230809d0842043a066c365019903d631b89e100a102be0528099089502ae05580af11fa245c1c040ef814a112a076c26f04ce01e448940e9815602bc03340e781322302072c625112901a618c8069070202bc47a40e38136267a070c52f0a620e2c0e4834f0871037e199818481af02640f240d380121eaa068c0a51339033e17680b080270f34009400b86ae002a066c4ef0361032e27784d0819313bc26640c589de133a061c509102102e62838810816706ac40840af835a2042056c19d102102ae0cf88108153117c40840a7882e2042052c4e3102102862068810813b12e4408409b88e6204204cc4631021025e0d4881080fb01f44084065863201a40cc8ad311fa0d4c1c0404384e60192015c6370055002e021800b15a62682048c0b909522722012c2ed029a0d5c01286390121024e176861d0c4a202418b814d06ae0094048c3810ce206f413089d8811f160c0e486530c0a266a046c06f0cdd00ae48b802b00cd022e074817502d20e12043c46703c902162308237089d02062e483590ce901fe25480b900fe0b5c38186930e961e5c4c3864880ff17dc2fe89ac803f007c40a404f809e205201fc539007d01f60c5881480eb283440a40738a72092a038c55d102901be2e2881480db14e41d740418aaa205200dc4990081002e31c86710ce6002c4ec830f061a0b2c00d400b80160b2400d831080d70ccc2ce406987120e0c15588f480bf0c6c03481a515a623d402f406987060e2415a88f480cb245c1754061802a0042012c2c30049017e154838080b703fc30b405783120282001c001084e112c26f84e70005014e08180fb089d012e02583dc809f15542e28b0c8097162c58240498666238a023c0f9012a298201dc01905a100be162890c804f11642264021800a211400487b6803f1564135401d847e00244074013826a0292008caad08c223040674009800a2064008801d000a0024013881712ee155446580490b8a283401d822104fe0a4c158400980260044017800906ce155446580490b8a25fc43e827f00762b1430e862d0c7218d4224862b1072011c1e98675144201541478869056d004e008801d005e061c00480eb0aaa17144bf887d002609fc419803b149218d435f83d30e320a0c02a4011803a00bc0c3836701d625fc010801105f222e400f87e1106e20140a185de803f0784406801f0fa220044f88802802300844bf83af003a00bc002801112ee012c4c5880d009e1f8442689f11091013e4088813015e061c004850d13e22614125838f0f9e1d343a484c310e204141b7404b800a25dc4bf81e1015e04ac215855f11722a1451f859f05b6012c29b85310e9a24243038699099a015c2738154808f298c3f1402192fe0ebc00e81e1005e21f402780530042203440a801f800202bc0c38009102212841d487170eee0dbc409850d130a152413a801f0e99008600289770ad221ec00e897f03c200bc057812b085628fc023849309ce109c1d484530d7a0082029c87d0ff5011e51f84cd0b3e24241f580470a6d013e00e8027102d012e51f859f0a6e124c4b7403f88a60efc1d7402f8f7e012c008803f06ce00144bb804f01d60b3401784b509920eb41e985c10b2e267433884eb10d20d8420c82850bc900fe008800512ee0d9c12c8907007e165c1e9827f084e139c24885c90ce6047c1b0404f8982241c02d803f0b2e013c1e9819b09c22b9c140829106c1013e2608907007e165c1e984e111560a02017c465005d012e008804b0f7a00fc027800512ee0d9c16a832900a612d432783d30b822674338817910d20d8414281be80a700144bb80eb120e165c1e9827f0b8a173c30986a100a3109c273808e809f012c00887bd0982241c01f859707a6138414085c90ba2217c283404b8f7e0044002897706760eaa008c011102d00ae2748672802300440154049919615542e285430a82112450c402f8c26185c2b682f88023205c008801d005e19f4408402f92fe07840048811101a064c24f803906e62a8c38b871d10da02343b1802f0d720594072403b919615542e28af50625004e43e80130fb900d615d89c88043038402b401f815e1a6407b80af030e1a6436b8057025e04c4035804c8013001440c8021001200141a089770ce60a9405a803510120d34381892709ce13ac4ad8811032617242e0897f00ce0f4c40684110b4a259c00f403586ce00841668009009200141a089770ce6135415280b5006a249c27384eb102200ec19487bf09420ea435e875f09ee0ffc2e0897f07a620342d286c5003f007c3e94035924e28dc01a832901a6194c4fc83d28093) (ReplayFast.packedGroup 6 0x151c22d8015000e003c405800901f6007400f87fb00d21f2405a8809095202441d48a1d136a039420e87290df605ec05c85910e0e0e1c2b983411269000602085690a8e011422d8015001e202c1c7802500c602d401480fb003e01a43dc8001101100a605a850d071e076c2c588f90bfa044a012c00f1016008e06787fa803f003c40580fb020a025a00ec00f1016002407d806900321fea00ac617013201940088015003a21ec3f1401d90f6003c4058015003a007c3fd832f00ea10ac290800b1272008c1cc808f132e1f62011c32f0012181431786310c9a1e3c17083d3024200a458180d8803f003c4058017016a01d4286800f1016076c4cb861510f6151c3ec838f015a02cc3b888090e96017c58087b8803b00540058022802b002c3d580150089005e09b804900d618c403883d2802b005400b800f017e202a00bc00f1016005403a87fb1106203c0478816802b018c008c883101d003e001800b11060082005c007000a25cc40540079032000e0058003007a1fea001c01d000e18b400a881312fe003c00880730006075c00b89e3071e02b43b98705020e0b4401688090bfa0fb419487be8023021c005400792fe203400780030022205c003880b002a204c33e89310fa500760058ac10fa5005e001897f0022115c40640159576002a007cac10015000e407800b08de000c46088128007203c005846f03ca143400a87fb12fe01b43098547110223040758011000e202c00b81d70842014c0018acf15e21104007838b07e214a41e9877303ce130c382834105a20b6401d82bd057e02f4095818d01560dbc14d8136802f002c4d187d2802325fc0588011000e007410682f9003e005c04d81e500da04c200fc09b03ca01b400887fb000e000c068801f01420f4a00fc09b03ca230400e80110ff6007c03388ef05220d742f280190b060374409401f814a030a00ec0250162001c405801d03ca026c00f87a8804b02c4003880b003a01b4012809b015e0294301866f08a2184c2ea80fd018500963d480991595008e43d87a88023038c005c007002202a2003c97f101a002c13f80070ff60bb430a85cf0045002e00387fb14fa0bb4011881300ea1e8443e83b11106026440780b70015008e00387fb117a0bb403a87a114fa21f41d8881311060264407800b805e205a003c03f0016204c2af80070b4217a420883e90a5e1804021400780961704183804b0b820f4c2e483b1008e002c01f88130abe00ac00385e90106029c03d802309ce19ca011c2f3004a01b417a8379030a008c028825f018a12240458095028d001e1d8804705e6002c01f8813004a01b417a859f09ce19cc1bc80e70046014400380c48097002c01f88130abe012c2f040259182013c037802508920c2c337404b8b2a09fc1e9401385e61f4a005c04705e60bd401f837b056a1c8c07d837f0552079c015800b1012012c409818500aa1ea43f183d309d6168446084550abe079c33a824f0bb214c4009852f0392203c1c583f1129202d404087030e96092202ac29503a2153401d87010d2a087401c87aa809701bc181404780ca00fe44e803f05ea004440787d300c61eaa01fc89d1106203c3e9806312e21eaa017c0730f4211540048093093e012c10187d8804b01bc0208054804711840424009805e008c00482ed00b6045c0044023807e00bc00482ed0206048c01287eb00c2203c051807d0f4e008c00682c70196072402387ad130a1d2443880ad00e9011e4cc8008804700bc00482ed0206048c0848023129e03da01fc02500120bb411c800905da185c01780ff022d009600482ed132e01e403e806100120bb430a880f004a040c01780a300ea03ec08d838102f60d0402380c7102e027c01f40c780d604dc08a822300e2050431880c8807f183c22c86770c3e03e446b89b309aa106c01f407980120bb403c810300c2203c01780a300fa031c0658605019a25e43a4807501f6046c43887450702160c07640cd8926127c32a8816818f072403c8061101e0e3c00482ed00fa116401780a300ea02b43b8874b12f2092424980c7102d01e64098a7d0011009600482ed004a019645c8812804b01f4017800902060bb409180eb10fa265c012807501f6046c0368381008e019412f8359122e020c03c8111021e042c1e9406582d61fac06640258012040c1768061101e01f403280250fca1f344f8883a815302a4405402f8012040c01782ed05c60b1c174810900190026030880f1016002401e87aa8197040c4cd40ab959e118406583f1088102a6069880e80fb01f409480ab101e118448f80a880fb02ac03e880e815702ac08e812c8263180c057412d838202c208ec009101502ae09482ed020602ac08e4129819e0494094880a80d718bc03541299106185c04d8020824b0bc4092812780220082092c2ed1015037e06f87e880e301c43f440ab81561fa2034c0690fd103de07b87e881db03b43f4406580ca1fa2005c2510015048e50b87e880d701ac3f4412184a207ea017c02f0fd1012602487e8823f0944092411d943e1fa208dca550fd1045e52887e8822b28943f4411193da1fa2087c88f0fd1043612881f8821716a43f4410983de1fa2082c3310fd1040e19587e881d300dc14e40018c4a12a421c874d0e8e1c143cb89d70002148c47040018e8e1e5c3a181cf03ba)) (q (ReplayFast.packedGroup 4 0x1af401880330d2e1d2c23b811f01e21944097800d02ba04640d98682801f00140c484590942001c00082ed0ff60bcc4048019069a00d44df83a90df61c0c2fa85f9006600dc35e869701e204bc0be86b5002e1c1c280822f05fa06ec13e804c801300140c4880f08b2000417687fb00162b8c25080070006157c06f859f150a07440c8837f032a015c07087030bc21af401b89db0d2e03c4138804d025d001e0098000800b25fc07380110fa6204c003800500121fec02e800b01a90016005800301ce003c00a880b01de0014010809d020100564bf880d002a000417687fb01ce001c005881301aa016200ac0110fa5003e06b80110002000c00781250ff50046000800b000615a417980f4801f039c003800b043e159c00780d5101d003e28082010e0221c4007887107ba204a007c7d9015a1f7a003c00b0f55000605880010016003c40588b90f62220c4078015000e187c0228677113a07343d44001802201d400a8065000e000433b861f008a127c00e87fb0012162c0a8401d893e19dc05a89790e8e1e5c482401b8cee009a000c0110c2a011422d8015001e202c2a3855f0ad2010400087df0072007401180b50a0226a410087030e02256c3a5869501e6006c10c80e902ae0814347819700ee01fa00ec0450ad2157c00087df0072) (q (ReplayFast.packedGroup 2 0xd9c3d5881903ee1efc18d83351012205c33b8088800f203c00082ed0ff600140058003000e1eac40c801b102d001e00587ab00020bb43fd800b15c6203c004800f001200140c4880f08b2002c00082ed0256036c3fd8ae30942001c17982fb026e0c7410480bb021a14040c883f7032a015c06087030192) (ReplayFast.packedGroup 1 0x1800b0002049c40540018016000404682250003000417687fb000a002c001880f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724140 : (runProg 6 (evenMask 217) (s1724140,get4 s1724140 0) p1724140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h43 h58 h91 h107 h120 h122 h123 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3905 u27 27) u91 91)
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u103 := (R (R Z4040 u27 27) u91 91)
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4027,(R u1 Z5 1),(R u1 Z5 1)⟩,Z916,Z2022,(R u121 Z2939 121)⟩,⟨(R u71 Z368 71),Z1151,Z2299,Z3319⟩,⟨Z586,(R Z1471 u30 30),Z2463,Z3568⟩,⟨Z764,(R Z1654 u128 128),Z2748,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4059,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1001,(R u121 (R u107 Z2093 107) 121),(R u57 Z3110 57)⟩,⟨Z436,Z1199,Z2342,Z3372⟩,⟨Z631,Z1532,Z2541,Z3620⟩,⟨Z796,Z1755,(R u120 Z2791 120),Z3881⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4135,(R Z191 u67 67),(R Z191 u67 67)⟩,Z1058,(R Z2167 u122 122),Z3172⟩,⟨Z470,(R u57 Z1253 57),Z2371,Z3436⟩,⟨Z691,Z1553,(R Z2642 u123 123),Z3696⟩,⟨(R u65 Z847 65),Z1855,(R u120 Z2834 120),Z3965⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1103,(R u124 (R u107 Z2252 107) 124),Z3228⟩,⟨Z493,(R Z1336 u122 122),Z2411,Z3509⟩,⟨(R u7 Z720 7),(R Z1600 u91 91),(R u120 Z2686 120),Z3760⟩,⟨Z894,(R u37 Z1911 37),(R (R u120 Z2907 120) u128 128),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4034 u27 27) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,Z956,(R u120 Z2049 120),(R u121 Z2943 121)⟩,⟨(R u1 Z389 1),(R u71 Z1167 71),(R u101 Z2311 101),Z3324⟩,⟨Z598,Z1488,(R Z2486 u128 128),Z3593⟩,⟨Z771,(R Z1658 u128 128),Z2770,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4072,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1019,(R u121 (R u107 Z2106 107) 121),(R u57 Z3118 57)⟩,⟨Z446,(R u120 Z1217 120),Z2348,Z3385⟩,⟨(R Z651 u69 69),Z1536,(R Z2565 u58 58),Z3653⟩,⟨Z800,(R Z1763 u97 97),(R u120 Z2795 120),Z3940⟩⟩,⟨⟨⟨Z264,Z4148,Z264,Z264⟩,(R Z1070 u69 69),(R u107 Z2201 107),(R (R Z3183 u30 30) u58 58)⟩,⟨Z477,(R u121 Z1279 121),Z2375,Z3445⟩,⟨Z700,Z1562,Z2650,Z3712⟩,⟨Z864,(R u37 Z1876 37),(R u120 Z2841 120),Z3974⟩⟩,⟨⟨Z334,Z1125,Z2260,Z3233⟩,⟨(R (R Z540 u67 67) u91 91),(R Z1340 u122 122),Z2424,Z3515⟩,⟨(R u71 Z736 71),Z1614,(R u124 (R u120 Z2691 120) 124),Z3775⟩,⟨Z901,(R u101 Z1932 101),(R (R u120 Z2911 120) u128 128),(R (R Z4000 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4043 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,Z976,(R u120 Z2053 120),(R u124 Z3098 124)⟩,⟨(R u1 Z405 1),(R u71 Z1175 71),Z2325,Z3330⟩,⟨Z609,Z1496,(R u57 Z2497 57),Z3610⟩,⟨Z776,Z1728,(R Z2776 u56 56),Z3873⟩⟩,⟨⟨⟨Z141,Z4105,Z141,Z141⟩,Z1030,(R Z2138 u58 58),(R u121 Z3137 121)⟩,⟨Z454,(R u120 Z1226 120),Z2361,Z3408⟩,⟨(R Z678 u30 30),Z1540,(R Z2589 u122 122),Z3663⟩,⟨Z806,Z1818,Z2804,Z3954⟩⟩,⟨⟨⟨Z284,Z4157,Z284,Z284⟩,Z1076,(R (R u107 Z2221 107) u123 123),(R (R Z3205 u122 122) u128 128)⟩,⟨Z483,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2379,Z3452⟩,⟨Z704,(R Z1579 u27 27),(R u120 Z2674 120),Z3746⟩,⟨Z875,(R u101 Z1901 101),(R u120 Z2888 120),Z3981⟩⟩,⟨⟨(R u7 Z340 7),Z1129,(R u124 Z2266 124),(R (R Z3259 u123 123) u128 128)⟩,⟨(R Z569 u28 28),(R u124 Z1436 124),Z2436,Z3528⟩,⟨(R u71 Z745 71),(R (R Z1628 u28 28) u30 30),(R u37 Z2703 37),Z3782⟩,⟨Z908,(R u101 Z1936 101),(R u57 Z2922 57),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4049 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z994 u28 28),(R Z2059 u103 103),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u65 Z421 65),Z1187,Z2335,Z3339⟩,⟨(R Z625 u5 5),Z1528,(R u121 Z2523 121),Z3616⟩,⟨Z787,Z1749,(R u120 Z2783 120),Z3877⟩⟩,⟨⟨⟨Z161,Z4112,Z161,Z161⟩,(R Z1049 u5 5),(R Z2143 u58 58),(R u121 Z3144 121)⟩,⟨Z459,Z1235,Z2367,Z3427⟩,⟨Z683,Z1544,Z2594,Z3670⟩,⟨(R u1 Z823 1),Z1844,Z2824,Z3960⟩⟩,⟨⟨Z291,(R Z1097 u30 30),Z2236,(R (R Z3210 u122 122) u128 128)⟩,⟨Z488,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2392,Z3469⟩,⟨(R u7 Z713 7),Z1588,(R u120 Z2680 120),Z3756⟩,⟨Z880,(R u37 Z1907 37),(R u120 Z2895 120),Z3987⟩⟩,⟨⟨(R u71 Z362 71),(R u7 Z1139 7),(R u37 Z2278 37),Z3268⟩,⟨Z573,(R Z1441 u91 91),Z2458,Z3540⟩,⟨(R u71 Z751 71),Z1633,(R u101 Z2736 101),Z3789⟩,⟨Z912,(R u101 Z1940 101),(R u57 Z2926 57),Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4028,(R u1 Z6 1),(R u1 Z6 1)⟩,Z917,Z2029,(R u121 Z2940 121)⟩,⟨(R u71 Z369 71),(R u71 Z1158 71),(R u101 Z2304 101),Z3321⟩,⟨Z588,(R Z1472 u30 30),(R Z2482 u128 128),Z3569⟩,⟨Z765,(R Z1655 u128 128),Z2753,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4063,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1004,(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨Z440,Z1210,Z2343,Z3373⟩,⟨Z635,Z1533,Z2548,Z3632⟩,⟨Z797,Z1758,(R u120 Z2792 120),Z3882⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4138,(R Z192 u67 67),(R Z192 u67 67)⟩,Z1060,(R Z2168 u122 122),(R Z3179 u58 58)⟩,⟨Z472,(R u121 Z1268 121),Z2372,Z3437⟩,⟨Z693,Z1555,(R Z2645 u123 123),Z3707⟩,⟨(R u65 Z849 65),Z1856,(R u120 Z2836 120),Z3968⟩⟩,⟨⟨(R u71 Z320 71),Z1121,(R u124 (R u107 Z2255 107) 124),Z3230⟩,⟨Z494,(R Z1337 u122 122),(R u107 Z2414 107),Z3510⟩,⟨(R u7 Z722 7),(R Z1604 u91 91),(R u124 Z2687 124),Z3762⟩,⟨Z895,(R u37 Z1912 37),(R u120 Z2908 120),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4035 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z964 u67 67) u91 91),Z2050,(R u121 Z2944 121)⟩,⟨(R u1 Z395 1),(R u71 Z1169 71),(R u101 Z2313 101),Z3325⟩,⟨Z599,Z1489,(R Z2487 u128 128),Z3596⟩,⟨Z772,Z1712,Z2771,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4073,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1023,Z2117,(R u57 Z3124 57)⟩,⟨Z450,Z1222,Z2351,Z3386⟩,⟨Z652,Z1537,(R Z2566 u58 58),Z3656⟩,⟨Z802,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),Z2796,(R (R Z3943 u27 27) u91 91)⟩⟩,⟨⟨⟨Z267,Z4152,Z267,Z267⟩,(R Z1072 u69 69),(R (R u107 Z2217 107) u123 123),(R (R Z3184 u30 30) u58 58)⟩,⟨Z478,(R u121 Z1280 121),Z2376,Z3446⟩,⟨Z701,Z1563,Z2651,Z3713⟩,⟨Z866,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2850,Z3978⟩⟩,⟨⟨(R u7 Z335 7),Z1126,(R u124 Z2261 124),Z3234⟩,⟨Z546,Z1431,(R u107 Z2427 107),Z3519⟩,⟨(R u71 Z739 71),Z1615,(R u120 Z2692 120),Z3776⟩,⟨Z904,(R u101 Z1933 101),(R u57 Z2919 57),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4044 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,Z982,(R u120 Z2054 120),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨Z410,Z1177,Z2329,Z3333⟩,⟨Z611,Z1497,(R u57 Z2499 57),Z3613⟩,⟨Z777,Z1729,(R Z2777 u56 56),Z3874⟩⟩,⟨⟨⟨Z155,Z4107,Z155,Z155⟩,Z1032,(R Z2140 u58 58),(R u121 Z3138 121)⟩,⟨Z455,(R u120 Z1227 120),Z2362,Z3412⟩,⟨Z679,Z1541,(R Z2591 u122 122),Z3665⟩,⟨Z811,Z1822,Z2806,Z3955⟩⟩,⟨⟨⟨Z287,Z4160,Z287,Z287⟩,Z1080,(R (R u107 Z2222 107) u123 123),(R (R Z3206 u122 122) u128 128)⟩,⟨Z484,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2381,Z3454⟩,⟨Z705,Z1581,(R u124 Z2675 124),Z3752⟩,⟨Z877,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2889 120),(R (R Z3982 u27 27) u91 91)⟩⟩,⟨⟨(R u7 Z341 7),(R u7 Z1132 7),(R u124 Z2268 124),(R (R Z3260 u123 123) u128 128)⟩,⟨(R Z570 u28 28),(R u124 Z1438 124),Z2447,Z3530⟩,⟨(R u71 Z746 71),(R (R Z1629 u28 28) u30 30),(R u37 Z2710 37),Z3783⟩,⟨Z909,(R u101 Z1937 101),(R u57 Z2923 57),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4050,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z995 u28 28),Z2064,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨(R u65 Z422 65),Z1193,Z2336,Z3341⟩,⟨Z626,Z1529,(R u121 Z2525 121),Z3617⟩,⟨Z788,Z1752,Z2784,Z3878⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4113,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1051,Z2161,(R u121 Z3149 121)⟩,⟨Z460,(R u57 Z1242 57),Z2368,Z3432⟩,⟨Z685,Z1545,Z2615,Z3689⟩,⟨Z833,Z1845,(R (R Z2829 u39 39) u56 56),Z3961⟩⟩,⟨⟨Z293,(R Z1098 u30 30),Z2238,Z3211⟩,⟨Z489,Z1325,(R (R Z2404 u39 39) u43 43),Z3477⟩,⟨(R u7 Z714 7),Z1589,(R u124 Z2681 124),Z3757⟩,⟨Z882,(R u37 Z1908 37),(R u120 Z2897 120),Z3990⟩⟩,⟨⟨(R u71 Z364 71),(R u7 Z1143 7),(R u37 Z2285 37),Z3274⟩,⟨Z575,Z1447,Z2459,Z3563⟩,⟨Z758,Z1637,(R u101 Z2742 101),Z3816⟩,⟨Z913,(R u101 Z1941 101),(R u57 Z2927 57),(R (R Z4017 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4029,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z924,(R (R Z2034 u39 39) u56 56),(R u121 Z2941 121)⟩,⟨Z386,(R u71 Z1163 71),(R u101 Z2307 101),Z3322⟩,⟨Z589,Z1485,(R Z2484 u128 128),Z3570⟩,⟨Z768,(R Z1656 u128 128),Z2758,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4067,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1005,(R u121 Z2100 121),(R u57 Z3112 57)⟩,⟨Z443,(R u120 Z1212 120),Z2345,Z3382⟩,⟨Z644,Z1534,(R Z2562 u58 58),Z3645⟩,⟨Z798,(R Z1760 u97 97),(R u120 Z2793 120),Z3886⟩⟩,⟨⟨⟨Z247,Z4139,Z247,Z247⟩,Z1064,(R Z2169 u122 122),(R (R Z3180 u30 30) u58 58)⟩,⟨Z473,(R u121 Z1270 121),Z2373,Z3439⟩,⟨Z696,Z1556,(R Z2646 u123 123),Z3708⟩,⟨(R u65 Z856 65),Z1865,(R u120 Z2837 120),Z3971⟩⟩,⟨⟨(R u71 Z321 71),Z1123,(R u124 (R u107 Z2257 107) 124),Z3231⟩,⟨(R (R (R Z519 u3 3) u27 27) u43 43),(R Z1338 u122 122),Z2418,Z3512⟩,⟨(R u7 Z723 7),(R Z1605 u91 91),(R u124 Z2688 124),Z3763⟩,⟨Z897,(R u37 Z1913 37),(R (R u120 Z2909 120) u128 128),Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z4038 u27 27) u91 91),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z970,(R u120 Z2051 120),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u1 Z398 1),(R u71 Z1171 71),(R u101 Z2317 101),Z3327⟩,⟨Z602,Z1494,(R u57 Z2490 57),Z3608⟩,⟨Z774,Z1724,Z2772,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1025,Z2126,(R u121 Z3132 121)⟩,⟨Z452,(R u120 Z1223 120),Z2358,Z3390⟩,⟨Z659,Z1538,(R Z2567 u58 58),Z3658⟩,⟨Z804,(R u107 Z1799 107),Z2797,Z3948⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4153,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1073 u69 69),(R (R u107 Z2219 107) u123 123),Z3192⟩,⟨Z479,Z1288,Z2377,Z3449⟩,⟨Z702,Z1569,Z2657,Z3715⟩,⟨Z868,(R u101 Z1891 101),(R Z2858 u103 103),Z3979⟩⟩,⟨⟨(R u7 Z337 7),Z1127,(R u124 Z2263 124),Z3257⟩,⟨Z559,(R u124 Z1433 124),(R Z2432 u103 103),Z3521⟩,⟨(R u71 Z740 71),Z1626,(R u124 Z2693 124),Z3778⟩,⟨Z906,(R u101 Z1934 101),(R u57 Z2920 57),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4045 u27 27) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,Z989,(R u120 Z2056 120),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R u65 Z415 65),Z1182,Z2330,Z3335⟩,⟨(R Z620 u5 5),Z1498,(R u121 Z2516 121),Z3614⟩,⟨Z778,Z1732,(R u120 Z2780 120),Z3875⟩⟩,⟨⟨⟨Z156,Z4108,Z156,Z156⟩,(R Z1046 u5 5),(R Z2141 u58 58),(R u121 Z3142 121)⟩,⟨Z456,(R u120 Z1228 120),Z2365,Z3424⟩,⟨Z680,Z1542,(R Z2592 u122 122),Z3666⟩,⟨(R u1 Z814 1),Z1831,Z2817,Z3958⟩⟩,⟨⟨⟨Z288,Z4167,Z288,Z288⟩,Z1089,Z2223,(R (R Z3207 u122 122) u128 128)⟩,⟨Z485,(R (R Z1312 u28 28) u58 58),Z2382,Z3456⟩,⟨(R u7 Z707 7),Z1582,(R u124 (R u120 Z2678 120) 124),Z3753⟩,⟨Z878,Z1905,(R u120 Z2891 120),Z3983⟩⟩,⟨⟨(R u7 Z344 7),(R u7 Z1135 7),(R u124 Z2269 124),(R (R Z3262 u123 123) u128 128)⟩,⟨(R Z571 u28 28),(R u124 Z1439 124),Z2451,Z3531⟩,⟨(R u71 Z748 71),(R Z1631 u28 28),(R u37 Z2716 37),Z3784⟩,⟨Z910,(R u101 Z1938 101),(R u57 Z2924 57),Z4012⟩⟩⟩,⟨⟨⟨⟨Z61,Z4053,Z61,Z61⟩,(R Z996 u28 28),(R u57 Z2070 57),Z3105⟩,⟨(R u65 Z424 65),Z1194,Z2339,Z3353⟩,⟨Z628,Z1530,(R u121 Z2529 121),Z3618⟩,⟨Z791,Z1753,Z2788,Z3879⟩⟩,⟨⟨⟨Z182,Z4133,Z182,Z182⟩,Z1053,(R Z2164 u122 122),(R u121 Z3150 121)⟩,⟨Z462,(R u57 Z1244 57),Z2369,Z3433⟩,⟨Z689,Z1546,Z2616,Z3690⟩,⟨(R u65 Z843 65),Z1849,(R (R Z2830 u39 39) u56 56),Z3962⟩⟩,⟨⟨(R Z296 u69 69),(R Z1101 u30 30),Z2241,Z3218⟩,⟨Z490,Z1326,(R (R Z2408 u39 39) u43 43),Z3506⟩,⟨(R u7 Z716 7),Z1594,(R u124 Z2682 124),Z3758⟩,⟨Z884,(R u37 Z1909 37),(R u120 Z2898 120),Z3992⟩⟩,⟨⟨(R u71 Z365 71),(R u7 Z1146 7),(R u37 Z2291 37),Z3280⟩,⟨Z578,(R Z1469 u30 30),Z2460,Z3564⟩,⟨Z759,Z1638,(R u101 Z2745 101),Z3817⟩,⟨Z914,Z1957,(R u57 Z2928 57),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4033,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z942 u3 3) u27 27),(R (R Z2035 u39 39) u56 56),(R u121 Z2942 121)⟩,⟨Z387,(R u71 Z1165 71),(R u101 Z2310 101),Z3323⟩,⟨Z595,Z1487,(R Z2485 u128 128),Z3589⟩,⟨Z770,(R Z1657 u128 128),Z2762,Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1007,(R u121 (R u107 Z2102 107) 121),(R u57 Z3116 57)⟩,⟨Z444,(R u120 Z1215 120),Z2346,Z3384⟩,⟨(R Z647 u69 69),Z1535,(R Z2563 u58 58),Z3652⟩,⟨Z799,(R Z1761 u97 97),(R u120 Z2794 120),Z3939⟩⟩,⟨⟨⟨Z261,Z4147,Z261,Z261⟩,Z1067,(R u107 Z2197 107),(R (R Z3181 u30 30) u58 58)⟩,⟨Z476,(R u121 Z1271 121),Z2374,Z3443⟩,⟨Z699,Z1557,Z2647,Z3710⟩,⟨Z859,Z1869,(R u120 Z2839 120),Z3973⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1124,(R u124 (R u107 Z2259 107) 124),Z3232⟩,⟨(R u107 Z523 107),(R Z1339 u122 122),(R u107 Z2420 107),Z3514⟩,⟨(R u7 Z725 7),Z1606,(R u124 (R u120 Z2690 120) 124),Z3764⟩,⟨Z899,(R u37 Z1915 37),(R (R u120 Z2910 120) u128 128),Z3999⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4041 u27 27) u91 91),Z35,Z35⟩,Z973,Z2052,(R u57 Z3010 57)⟩,⟨(R u1 Z404 1),(R u71 Z1172 71),(R u101 Z2322 101),Z3328⟩,⟨Z605,Z1495,(R u57 Z2493 57),Z3609⟩,⟨Z775,Z1726,Z2773,Z3868⟩⟩,⟨⟨⟨Z87,Z4077,Z87,Z87⟩,Z1028,Z2130,(R u121 Z3136 121)⟩,⟨Z453,(R u120 Z1224 120),Z2359,Z3401⟩,⟨(R Z675 u30 30),Z1539,(R Z2588 u122 122),Z3661⟩,⟨Z805,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2799,Z3951⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4156,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1075 u69 69),(R (R u107 Z2220 107) u123 123),Z3204⟩,⟨Z481,(R (R Z1309 u28 28) u30 30),Z2378,Z3451⟩,⟨Z703,(R Z1578 u27 27),Z2663,Z3733⟩,⟨Z873,(R u101 Z1892 101),(R u120 Z2886 120),Z3980⟩⟩,⟨⟨(R u7 Z339 7),Z1128,(R u124 Z2265 124),(R (R Z3258 u123 123) u128 128)⟩,⟨(R Z567 u28 28),(R u124 Z1435 124),Z2435,Z3524⟩,⟨(R u71 Z742 71),(R (R Z1627 u28 28) u30 30),Z2700,Z3780⟩,⟨Z907,(R u101 Z1935 101),(R u57 Z2921 57),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4048 u27 27) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z991 u28 28),(R u120 Z2057 120),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R u65 Z418 65),Z1184,Z2332,Z3337⟩,⟨(R Z621 u5 5),Z1527,(R u121 Z2519 121),Z3615⟩,⟨Z782,(R Z1735 u33 33),(R u120 Z2781 120),Z3876⟩⟩,⟨⟨⟨Z158,Z4109,Z158,Z158⟩,(R Z1048 u5 5),(R Z2142 u58 58),(R u121 Z3143 121)⟩,⟨Z457,Z1229,Z2366,Z3425⟩,⟨Z682,Z1543,(R Z2593 u122 122),Z3668⟩,⟨(R u1 Z817 1),Z1834,Z2821,Z3959⟩⟩,⟨⟨Z290,Z1092,Z2234,(R Z3209 u122 122)⟩,⟨Z487,(R (R Z1313 u30 30) u58 58),Z2385,Z3458⟩,⟨(R u7 Z710 7),Z1583,(R u120 Z2679 120),Z3754⟩,⟨Z879,(R u37 Z1906 37),(R u120 Z2892 120),Z3984⟩⟩,⟨⟨(R u71 Z361 71),(R u7 Z1137 7),Z2276,Z3267⟩,⟨(R Z572 u28 28),(R u124 Z1440 124),Z2457,Z3534⟩,⟨(R u71 Z749 71),(R (R Z1632 u28 28) u30 30),(R u101 Z2729 101),Z3786⟩,⟨Z911,(R u101 Z1939 101),(R u57 Z2925 57),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4058,(R u65 Z63 65),(R u65 Z63 65)⟩,Z998,(R u57 Z2074 57),(R u57 Z3106 57)⟩,⟨(R u65 Z427 65),Z1196,Z2341,Z3359⟩,⟨Z629,Z1531,(R u121 Z2532 121),Z3619⟩,⟨Z794,Z1754,(R u120 Z2790 120),Z3880⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4134,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1054,(R Z2166 u122 122),Z3158⟩,⟨Z467,(R u57 Z1245 57),Z2370,Z3434⟩,⟨Z690,Z1547,(R Z2641 u123 123),Z3691⟩,⟨(R u65 Z845 65),Z1852,(R u120 Z2833 120),(R (R Z3963 u27 27) u91 91)⟩⟩,⟨⟨(R u7 Z304 7),(R Z1102 u30 30),(R u107 Z2250 107),Z3220⟩,⟨Z492,Z1328,(R u107 Z2409 107),Z3508⟩,⟨(R u7 Z719 7),Z1595,(R u124 (R u120 Z2684 120) 124),Z3759⟩,⟨Z892,(R u37 Z1910 37),(R (R u120 Z2906 120) u128 128),Z3993⟩⟩,⟨⟨(R u71 Z366 71),(R u7 Z1149 7),(R u37 Z2294 37),Z3317⟩,⟨Z585,(R Z1470 u30 30),Z2461,Z3566⟩,⟨Z761,Z1643,(R u101 Z2746 101),Z3820⟩,⟨Z915,Z2011,(R (R u57 Z2929 57) u58 58),Z4025⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724140 ok1724140)
