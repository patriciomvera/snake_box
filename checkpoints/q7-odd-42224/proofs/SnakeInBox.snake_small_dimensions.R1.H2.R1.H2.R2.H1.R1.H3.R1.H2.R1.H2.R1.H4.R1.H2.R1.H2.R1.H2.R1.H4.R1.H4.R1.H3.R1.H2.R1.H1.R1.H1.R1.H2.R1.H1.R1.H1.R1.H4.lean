import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2475756 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8523833403) (lf 155653) (lf 155653)) (lf 87045020344130017658339344) (lf 102816351084699) (lf 53332555816989)) (node (node (lf 918820095555379332) (lf 3227927) (lf 918820095555379332) (lf 918820095555379332)) (lf 56628540137507) (lf 12953575609) (lf 53332622835744)) (node (node (lf 954846693886673028) (lf 3277149) (lf 954846693886673028) (lf 954846693886673028)) (lf 59927477755949) (lf 876635) (lf 7047028777)) (node (node (lf 981871590655615122) (lf 105565330604086) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953460909) (lf 50583239688212) (lf 140203773485287))) (node (node (node (lf 4630683653) (lf 69826438225983) (lf 4630683653) (lf 4630683653)) (lf 8265006124671624773776) (lf 11658900736126696767516) (lf 123709890977949)) (node (node (lf 5435957257) (lf 3326245) (lf 5435957257) (lf 5435957257)) (lf 1035927981128999074) (lf 117111747322053) (lf 15504023779)) (node (node (lf 118207768879251) (lf 3187075) (lf 118207768879251) (lf 118207768879251)) (lf 792728653582860428) (lf 14832771277) (lf 7449960547)) (node (node (lf 86322065875085) (lf 117660629778496) (lf 86322065875085) (lf 86322065875085)) (lf 12550824099) (lf 47834326425623) (lf 974947))) (node (node (node (lf 40133852209157) (lf 16980385985) (lf 40133852209157) (lf 40133852209157)) (lf 15235113123) (lf 69823216705567) (lf 9298167940976811278492)) (node (node (lf 1812111379) (lf 3195197) (lf 1812111379) (lf 1812111379)) (lf 97318121808009) (lf 56630687899719) (lf 134706081079493)) (node (node (lf 13745371906056) (lf 126454307012636) (lf 13745371906056) (lf 13745371906056)) (lf 11879702699) (lf 114912724066449) (lf 68726792233005)) (node (node (lf 4228112411) (lf 126458199326806) (lf 4228112411) (lf 4228112411)) (lf 105015642841255) (lf 123709622509781) (lf 2023603))) (node (node (node (lf 110512261177481) (lf 3326217) (lf 110512261177481) (lf 110512261177481)) (lf 95119098552453) (lf 140200551866543) (lf 140202833862871)) (node (node (lf 15944596496403) (lf 3342663) (lf 15944596496403) (lf 15944596496403)) (lf 129204227498147) (lf 468418346611163144) (lf 9076870068535266394310)) (node (node (lf 7969822190145161576584) (lf 117659287601196) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 26941055115281) (lf 12470404365078758055954) (lf 139104127590605)) (node (lf 8191210140627843104918) (lf 106115288604825) (lf 8255152219) (lf 8523800631)))) (node (node (node (node (lf 1204357) (lf 68727664902236) (lf 1204357) (lf 1204357)) (lf 123705863954589) (lf 102816283967642) (lf 68725987057749)) (node (node (lf 385055) (lf 3244315) (lf 385055) (lf 385055)) (lf 10847144912193109418018) (lf 12953526433) (lf 15101321377)) (node (node (lf 47830433718291) (lf 3318163) (lf 47830433718291) (lf 47830433718291)) (lf 2213825486369090469900) (lf 1925339) (lf 15638257865)) (node (node (lf 33537319477275) (lf 125356540198966) (lf 33537319477275) (lf 33537319477275)) (lf 11879653521) (lf 117112149942421) (lf 1144045712696983726))) (node (node (node (lf 11074084997) (lf 572024230268092478) (lf 11074084997) (lf 11074084997)) (lf 6644080675) (lf 35738356244527) (lf 123709890928845)) (node (node (lf 2951695242168969035784) (lf 3326247) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 22542605918217) (lf 117111478853765) (lf 15504007331)) (node (node (lf 100615985488019) (lf 1245208) (lf 100615985488019) (lf 100615985488019)) (lf 1062944631225090188) (lf 13758931085) (lf 15906726115)) (node (node (lf 720662262378037388) (lf 116561655005256) (lf 720662262378037388) (lf 720662262378037388)) (lf 34638307680279) (lf 531472590289027094) (lf 1007699))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (lf 55528088969251) (lf 96114251527134608856825886) (lf 53332690034775)) (node (node (lf 3422740499) (lf 3326269) (lf 3422740499) (lf 3422740499)) (lf 8560081976655523119240) (lf 127008023060679) (lf 9003056068993060733092)) (node (node (lf 84122774184073) (lf 100066832859176) (lf 84122774184073) (lf 84122774184073)) (lf 11745452199) (lf 15101206729) (lf 15906726117)) (node (node (lf 6375858207) (lf 138553766936676) (lf 6375858207) (lf 6375858207)) (lf 135802505322663) (lf 119311441666201) (lf 1108019663920054450))) (node (node (node (lf 900812294115631236) (lf 3162383) (lf 900812294115631236) (lf 900812294115631236)) (lf 774711505958748292) (lf 9371810785588751483038) (lf 122610245099679)) (node (node (lf 46731190542357) (lf 3260747) (lf 46731190542357) (lf 46731190542357)) (lf 129205167022243) (lf 114912455614601) (lf 9076870068535266164902)) (node (node (lf 10404368998033204142098) (lf 1490998) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11215841098488869093392) (lf 14698602707) (lf 1957999)) (node (lf 53328528793625) (lf 105565532782744) (lf 6376087579) (lf 17114783975)))) (node (node (node (node (lf 1089541) (lf 68726725247036) (lf 1089541) (lf 1089541)) (lf 106113677893785) (lf 68723839311931) (lf 68725987057693)) (node (node (lf 1433759) (lf 3277089) (lf 1433759) (lf 1433759)) (lf 100617059377319) (lf 55530505183301) (lf 8302034753247350751392)) (node (node (lf 30238650327059) (lf 3195245) (lf 30238650327059) (lf 30238650327059)) (lf 97318390292645) (lf 6241787981) (lf 15638241449)) (node (node (lf 2213753419977885646860) (lf 116560715481146) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 3691405347) (lf 121510330671253) (lf 1958065))) (node (node (node (lf 13221601413) (lf 1148553160883421374) (lf 13221601413) (lf 13221601413)) (lf 3615787041520735256611) (lf 35738356211743) (lf 139103322218653)) (node (node (lf 11879456905) (lf 3178801) (lf 11879456905) (lf 11879456905)) (lf 468396903785332744) (lf 125907840311429) (lf 59930162520101)) (node (node (lf 963857191877664914) (lf 92369446043676) (lf 963857191877664914) (lf 963857191877664914)) (lf 3288719399) (lf 8707854109071898083468) (lf 1071986469458690218)) (node (node (lf 990878240020267148) (lf 139651399532616) (lf 990878240020267148) (lf 990878240020267148)) (lf 531458844581576742) (lf 119311441649815) (lf 679987))) (node (node (node (lf 9740205152083120300036) (lf 3260675) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 55528088969221) (lf 106115691405471) (lf 53332690001951)) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (lf 1400875) (lf 1646665) (lf 61029808365639)) (node (node (lf 119307280490633) (lf 117659019165736) (lf 119307280490633) (lf 119307280490633)) (lf 16040452263) (lf 1008921229187940496) (lf 130307900350637)) (node (node (lf 12819112095) (lf 139654889193596) (lf 12819112095) (lf 12819112095)) (lf 9076653869361651925158) (lf 123709622395033) (lf 138554908639444))) (node (node (node (lf 86321394720901) (lf 3293455) (lf 86321394720901) (lf 86321394720901)) (lf 1026915284316102788) (lf 35738356260897) (lf 1144037465621446814)) (node (node (lf 10182981046450943836164) (lf 3211601) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1417261) (lf 119310502109321) (lf 57731273498697)) (node (node (lf 102815008792731) (lf 1736788) (lf 102815008792731) (lf 102815008792731)) (lf 11879702701) (lf 1744981) (lf 1648378493627318318)) (node (lf 53328528777241) (lf 2287666513556575436826) (lf 14832853147) (lf 16577781943)))) (node (node (node (node (lf 1409392645) (lf 139104597410012) (lf 1409392645) (lf 1409392645)) (lf 123708011454621) (lf 68723839311917) (lf 105180088500219139439820828)) (node (node (lf 3288473613) (lf 3195173) (lf 3288473613) (lf 3288473613)) (lf 127005875298467) (lf 55531042086981) (lf 6778806307)) (node (node (lf 10256777031044749778962) (lf 3285391) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 130303739125925) (lf 7315628109) (lf 1925227)) (node (node (lf 3394471143134332092428) (lf 126456320278586) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 11289668611578869858322) (lf 9002984002601856041108) (lf 1908945))) (node (node (node (lf 7231862348606289805445) (lf 2089153) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15235063971) (lf 34638576148527) (lf 139103053652125)) (node (node (lf 14027202705) (lf 3326257) (lf 14027202705) (lf 14027202705)) (lf 92919941079177) (lf 1026932878649892996) (lf 468429893160960036)) (node (node (lf 18143619768341) (lf 102265050841116) (lf 18143619768341) (lf 18143619768341)) (lf 7449468971) (lf 53331750363153) (lf 68726792478765)) (node (node (lf 2214846487) (lf 126458065109076) (lf 2214846487) (lf 2214846487)) (lf 4353710854812276670486) (lf 9076798002144061571222) (lf 2007251))) (node (node (node (lf 110511187370117) (lf 3350935) (lf 110511187370117) (lf 110511187370117)) (lf 10773348923200854310916) (lf 140200686117047) (lf 12913153249393756520478)) (node (node (lf 12013723795) (lf 3342661) (lf 12013723795) (lf 12013723795)) (lf 10994736881380318601250) (lf 44535120437257) (lf 4353900032388126785574)) (node (node (lf 6789122479188201341064) (lf 100067101294636) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 26941189365801) (lf 5704933395) (lf 15906676909)) (node (lf 14966579355) (lf 9076653868811560468630) (lf 1008925627771322520) (lf 974935))) (node (node (node (lf 112711552868493) (lf 3227925) (lf 112711552868493) (lf 112711552868493)) (lf 30239724216359) (lf 35738289143840) (lf 53332690051105)) (node (node (lf 86321931657349) (lf 3293523) (lf 86321931657349) (lf 86321931657349)) (lf 33538393350181) (lf 8560262138234951729288) (lf 57731273269289)) (node (node (lf 120409073885339) (lf 1884262) (lf 120409073885339) (lf 120409073885339)) (lf 106114751766697) (lf 50583239802948) (lf 16040943791)) (node (lf 35736342700049) (lf 4501275802401721630746) (lf 999920078253867162) (lf 8389615707))))) (node (node (node (node (node (lf 286725) (lf 8255266875) (lf 286725) (lf 286725)) (lf 87046200935750735069642768) (lf 104466155454634) (lf 68725718605909)) (node (node (lf 918828891648401540) (lf 3277079) (lf 918828891648401540) (lf 918828891648401540)) (lf 56628540203047) (lf 12953575601) (lf 53332488618016)) (node (node (lf 954848892909928580) (lf 3162463) (lf 954848892909928580) (lf 954848892909928580)) (lf 33538124849165) (lf 181426532859980) (lf 15638257893)) (node (node (lf 981886983952629915) (lf 109963377180726) (lf 981886983952629915) (lf 981886983952629915)) (lf 11879686289) (lf 121510599237843) (lf 131407411994799))) (node (node (node (lf 4630814725) (lf 572024230805094494) (lf 4630814725) (lf 4630814725)) (lf 1335331) (lf 11658900734477227884572) (lf 139103053766869)) (node (node (lf 3288604689) (lf 3211559) (lf 3288604689) (lf 3288604689)) (lf 1035927981531660455) (lf 125907840344261) (lf 15772459235)) (node (node (lf 100615985504407) (lf 3219847) (lf 100615985504407) (lf 100615985504407)) (lf 1062946280693907620) (lf 15906513101) (lf 8255299691)) (node (node (lf 121506572230805) (lf 125357211287616) (lf 121506572230805) (lf 121506572230805)) (lf 12550824083) (lf 52232641372183) (lf 974931))) (node (node (node (lf 40134925950981) (lf 1843393) (lf 40134925950981) (lf 40134925950981)) (lf 8338730055520019054755) (lf 69823216672815) (lf 9298154428528259072156)) (node (node (lf 3422724115) (lf 3244349) (lf 3422724115) (lf 3422724115)) (lf 128105521160357) (lf 179226167279687) (lf 9003074085041039229124)) (node (node (lf 17593863946248) (lf 138548935098396) (lf 17593863946248) (lf 17593863946248)) (lf 11879702695) (lf 15101206733) (lf 13429788191944845590604)) (node (node (lf 6375596059) (lf 138552827412566) (lf 6375596059) (lf 6375596059)) (lf 105015642841239) (lf 119311441764553) (lf 1859795))) (node (node (node (lf 110512261243017) (lf 3178765) (lf 110512261243017) (lf 110512261243017)) (lf 125905692598437) (lf 140200551866527) (lf 123710025162911)) (node (node (lf 46730922074131) (lf 3162443) (lf 46730922074131) (lf 46730922074131)) (lf 129205167038635) (lf 468418346611146760) (lf 9076870068535266394278)) (node (node (lf 7969822190145161560200) (lf 125355869110316) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737416605713) (lf 14430150867) (lf 139104127590573)) (node (lf 1318945) (lf 105565532897448) (lf 6241869851) (lf 7986798679)))) (node (node (node (node (lf 1335429) (lf 68727664902204) (lf 1335429) (lf 1335429)) (lf 106113677910169) (lf 855786745484361882) (lf 53332555767837)) (node (node (lf 148437157003280) (lf 3277083) (lf 148437157003280) (lf 148437157003280)) (lf 96218610196643) (lf 869299194036617376) (lf 15101305049)) (node (node (lf 30238650343447) (lf 3342687) (lf 30238650343447) (lf 30238650343447)) (lf 3984766962290204688420) (lf 15705260236) (lf 15638257833)) (node (node (lf 51129505521691) (lf 138550679928886) (lf 51129505521691) (lf 51129505521691)) (lf 12953460881) (lf 121510599237829) (lf 1958125))) (node (node (node (lf 13221568645) (lf 572022031244836926) (lf 13221568645) (lf 13221568645)) (lf 2886000675) (lf 35738356244511) (lf 139103322218709)) (node (node (lf 9731940489) (lf 3195179) (lf 9731940489) (lf 9731940489)) (lf 26940786663433) (lf 125907571875973) (lf 15772442787)) (node (node (lf 118209782145171) (lf 116558433779736) (lf 118209782145171) (lf 118209782145171)) (lf 1062946280693858444) (lf 15906611405) (lf 15906726059)) (node (node (lf 8117288054694580748428) (lf 125357748158536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 30239992635415) (lf 531476438915268630) (lf 1007667))) (node (node (node (lf 40134926082057) (lf 3195139) (lf 40134926082057) (lf 40134926082057)) (lf 55528357404707) (lf 96114251522628260181950494) (lf 69825498701915)) (node (node (lf 5570224147) (lf 3162431) (lf 5570224147) (lf 5570224147)) (lf 8560118005452542083208) (lf 14362935495) (lf 9003074083391570215076)) (node (node (lf 101715094462613) (lf 102265856147496) (lf 101715094462613) (lf 101715094462613)) (lf 12819226795) (lf 123709085524113) (lf 16980484331)) (node (node (lf 3468267126628559306774) (lf 139653278580836) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 135802505322647) (lf 123709622493385) (lf 16980549861))) (node (node (node (lf 9887797112474236461060) (lf 3211535) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1026915284316102818) (lf 9371810785588483047582) (lf 1144037465621479638)) (node (node (lf 46730922074117) (lf 3293515) (lf 46730922074117) (lf 46730922074117)) (lf 1053937981860438178) (lf 128107668906183) (lf 9076870067985174806694)) (node (node (lf 10404369013426501156891) (lf 1523770) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11215908654132681342992) (lf 14430134419) (lf 69826438324327)) (node (lf 53330676293663) (lf 1531963) (lf 4501428942933745877018) (lf 17114783959)))) (node (node (node (node (lf 1409359877) (lf 16980549853) (lf 1409359877) (lf 1409359877)) (lf 123705863938201) (lf 68723570860077) (lf 68725718556749)) (node (node (lf 11678236816) (lf 3293473) (lf 11678236816) (lf 11678236816)) (lf 127005338443943) (lf 55531042054213) (lf 1859683)) (node (node (lf 47832446984211) (lf 3309933) (lf 47832446984211) (lf 47832446984211)) (lf 97318390292621) (lf 7315529805) (lf 128108474212521)) (node (node (lf 3394345040695296950284) (lf 117660227125306) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 3691405331) (lf 9003002018649834406084) (lf 1941737))) (node (node (node (lf 11074183301) (lf 2089213) (lf 11074183301) (lf 11074183301)) (lf 11208532131) (lf 69823350956087) (lf 139103053717709)) (node (node (lf 14026940553) (lf 3211569) (lf 14026940553) (lf 14026940553)) (lf 468400752277372936) (lf 125908377182341) (lf 59930162274341)) (node (node (lf 963870386419859607) (lf 94568469331996) (lf 963870386419859607) (lf 963870386419859607)) (lf 4228259887) (lf 1712209) (lf 1941613)) (node (node (lf 990879889489035404) (lf 117661971955796) (lf 990879889489035404) (lf 990879889489035404)) (lf 531458844581576726) (lf 122609976533143) (lf 549504032302579762))) (node (node (node (lf 84122371432581) (lf 3285391) (lf 84122371432581) (lf 84122371432581)) (lf 55528357404677) (lf 140200686117051) (lf 69825498701855)) (node (node (lf 10403094675) (lf 3178821) (lf 10403094675) (lf 10403094675)) (lf 32438613270563) (lf 44535120453701) (lf 61029808136231)) (node (node (lf 119309428007061) (lf 126455112319016) (lf 119309428007061) (lf 119309428007061)) (lf 16040583343) (lf 1728595) (lf 139104127639725)) (node (lf 14966595743) (lf 9076653869361651925142) (lf 1008925627905638600) (lf 2023543))) (node (node (node (lf 95117487743109) (lf 3326223) (lf 95117487743109) (lf 95117487743109)) (lf 1368103) (lf 35738356162593) (lf 1144036915530088606)) (node (node (lf 86321931657363) (lf 3342673) (lf 86321931657363) (lf 86321931657363)) (lf 26941055131685) (lf 8560262142083443769540) (lf 57731273498665)) (node (node (lf 120407194837147) (lf 1753174) (lf 120407194837147) (lf 120407194837147)) (lf 106114751783081) (lf 51132995624981) (lf 1648386740300103726)) (node (lf 35736342732817) (lf 4501284810151336230954) (lf 14967070931) (lf 16577650871)))) (node (node (node (node (lf 2483134469) (lf 2089087) (lf 2483134469) (lf 2483134469)) (lf 106113677861009) (lf 68723839311901) (lf 105181121531399715726917660)) (node (node (lf 5435957261) (lf 3227941) (lf 5435957261) (lf 5435957261)) (lf 127005875364007) (lf 55531042021381) (lf 7181492323)) (node (node (lf 10256777044239291965458) (lf 3309935) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 130303739125901) (lf 6241755149) (lf 7449976939)) (node (node (lf 88521223397525) (lf 138550948364346) (lf 88521223397525) (lf 88521223397525)) (lf 12550856883) (lf 9003002017000365523092) (lf 1908913))) (node (node (node (lf 1122313) (lf 17114603713) (lf 1122313) (lf 1122313)) (lf 11476983971) (lf 34638576148511) (lf 9298167940976811344076)) (node (node (lf 7674638256168252833928) (lf 3195187) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318121824393) (lf 1026937276696404100) (lf 486444291670442020)) (node (node (lf 13745439023113) (lf 109961632350236) (lf 13745439023113) (lf 13745439023113)) (lf 4228243495) (lf 1513254010118275088) (lf 68726792429645)) (node (node (lf 4228128799) (lf 138552693194836) (lf 4228128799) (lf 4228128799)) (lf 101717107957927) (lf 9076770979996205891734) (lf 2007219))) (node (node (node (lf 110512261111941) (lf 3178761) (lf 110512261111941) (lf 110512261111941)) (lf 95119098552483) (lf 105015911309487) (lf 12913288357382577635358)) (node (node (lf 12013756563) (lf 3211591) (lf 12013756563) (lf 12013756563)) (lf 96218878664867) (lf 468418346611163204) (lf 4353927054535982366758)) (node (node (lf 7969714099905612644488) (lf 102266124582956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737416622125) (lf 6107619411) (lf 16980484301)) (node (lf 12819095703) (lf 106115288719529) (lf 1794139) (lf 974903))) (node (node (node (lf 95118293049477) (lf 3277077) (lf 95118293049477) (lf 95118293049477)) (lf 56628003282983) (lf 292768064666468384) (lf 53332689952801)) (node (node (lf 117108525703317) (lf 3342675) (lf 117108525703317) (lf 117108525703317)) (lf 26941055082509) (lf 8560262142083443769480) (lf 7047258185)) (node (node (lf 102815008776339) (lf 2064508) (lf 102815008776339) (lf 102815008776339)) (lf 97318390276241) (lf 50583239802900) (lf 17114718439)) (node (lf 53328528744465) (lf 4501284809600976371738) (lf 1810525) (lf 8389615675))))) (node (node (node (node (node (lf 286739) (lf 2072701) (lf 286739) (lf 286739)) (lf 88521357631641) (lf 104466155454618) (lf 68725718605853)) (node (node (lf 918828892453707908) (lf 3326231) (lf 918828892453707908) (lf 918828892453707908)) (lf 10846928735012546469922) (lf 12953575585) (lf 15101321437)) (node (node (lf 1237015) (lf 3211615) (lf 1237015) (lf 1237015)) (lf 59927477723173) (lf 1794253) (lf 128108608659657)) (node (node (lf 981886983952621714) (lf 116560447045686) (lf 981886983952621714) (lf 981886983952621714)) (lf 106114751733905) (lf 119311307530437) (lf 140203773485231))) (node (node (node (lf 9463472261) (lf 572024230805094462) (lf 9463472261) (lf 9463472261)) (lf 2617548835) (lf 1564735) (lf 121510733455517)) (node (node (lf 5436088337) (lf 3227943) (lf 5436088337) (lf 5436088337)) (lf 1035927981531652258) (lf 112713432342661) (lf 15369789603)) (node (node (lf 118208171548823) (lf 92369177608216) (lf 118208171548823) (lf 118208171548823)) (lf 8707655931444491223180) (lf 14832738501) (lf 7449960491)) (node (node (lf 121506572230797) (lf 138551351017536) (lf 121506572230797) (lf 121506572230797)) (lf 1499191) (lf 531476438915366982) (lf 974899))) (node (node (node (lf 22541666230281) (lf 139654889996480) (lf 22541666230281) (lf 22541666230281)) (lf 1351717) (lf 69823216672799) (lf 9298167940976408625308)) (node (node (lf 5570207763) (lf 3277117) (lf 5570207763) (lf 5570207763)) (lf 6789194545579406164104) (lf 179227241021511) (lf 9003074085041039229092)) (node (node (lf 17593863929864) (lf 94569274638376) (lf 17593863929864) (lf 17593863929864)) (lf 12819243183) (lf 123709085556881) (lf 13429720636300764741676)) (node (node (lf 4228112407) (lf 139652339056726) (lf 4228112407) (lf 4228112407)) (lf 100617327796375) (lf 119311441764505) (lf 1859763))) (node (node (node (lf 756688309946753156) (lf 3195149) (lf 756688309946753156) (lf 756688309946753156)) (lf 125905424130181) (lf 140200551833775) (lf 140202833862815)) (node (node (lf 46731190509587) (lf 3195211) (lf 46731190509587) (lf 46731190509587)) (lf 102816082649251) (lf 119310502125765) (lf 8781695141208057757862)) (node (node (lf 1269787) (lf 126455380754476) (lf 1269787) (lf 1269787)) (lf 35737416572945) (lf 14698586323) (lf 130307497500845)) (node (lf 35736342749213) (lf 105565532897432) (lf 6376087635) (lf 7986798647)))) (node (node (node (node (lf 1335443) (lf 68727664771132) (lf 1335443) (lf 1335443)) (lf 123705863954585) (lf 35738222026797) (lf 68725987057741)) (node (node (lf 1302673) (lf 3326235) (lf 1302673) (lf 1302673)) (lf 100616656707747) (lf 1613893) (lf 15101305041)) (node (node (lf 47830836387863) (lf 3195235) (lf 47830836387863) (lf 47830836387863)) (lf 3984766962290204688396) (lf 1679437) (lf 128108608430249)) (node (node (lf 33537319477269) (lf 105565599039546) (lf 33537319477269) (lf 33537319477269)) (lf 1466419) (lf 119311307415701) (lf 1958121))) (node (node (node (lf 10000375941) (lf 17114718399) (lf 10000375941) (lf 10000375941)) (lf 3422871587) (lf 69823350956091) (lf 123709890928797)) (node (node (lf 10805715085) (lf 3309867) (lf 10805715085) (lf 10805715085)) (lf 26940786647049) (lf 125908377247941) (lf 1053968771944571042)) (node (node (lf 118209782210711) (lf 125354526933016) (lf 118209782210711) (lf 118209782210711)) (lf 1433647) (lf 14832738445) (lf 16040943787)) (node (node (lf 990879889489084564) (lf 126457259802696) (lf 990879889489084564) (lf 990879889489084564)) (lf 34638307581975) (lf 119311441748167) (lf 811091))) (node (node (node (lf 9740061028098951421956) (lf 3227907) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 24741763391493) (lf 106115691405495) (lf 53332690034719)) (node (node (lf 5570256915) (lf 3211583) (lf 5570256915) (lf 5570256915)) (lf 8560118009301034123400) (lf 15436677319) (lf 9003074085041038983332)) (node (node (lf 88520954929289) (lf 109962437656616) (lf 88520954929289) (lf 88520954929289)) (lf 16040452267) (lf 14027399313) (lf 15906726061)) (node (node (lf 10805829787) (lf 138553901154406) (lf 10805829787) (lf 10805829787)) (lf 135801968320663) (lf 123709622493337) (lf 16980549845))) (node (node (node (lf 9887797121270329483268) (lf 3244303) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1026913085091496068) (lf 1581121) (lf 1008928926708973726)) (node (node (lf 46731190509573) (lf 3342667) (lf 46731190509573) (lf 46731190509573)) (lf 1053944579064430763) (lf 119310502125705) (lf 1908841)) (node (node (lf 10404369013426501148690) (lf 1572928) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 97318524526761) (lf 14698569875) (lf 69826438324271)) (node (lf 18143888220177) (lf 34638710399027) (lf 14967087323) (lf 17114783927)))) (node (node (node (node (lf 2483101701) (lf 16980484317) (lf 2483101701) (lf 2483101701)) (lf 106113677893777) (lf 68723570860061) (lf 68725718556701)) (node (node (lf 1187857) (lf 3326241) (lf 1187857) (lf 1187857)) (lf 127005875314855) (lf 46734143692805) (lf 6913040483)) (node (node (lf 47832447049751) (lf 3211631) (lf 47832447049751) (lf 47832447049751)) (lf 130304007577771) (lf 6241755205) (lf 15638012073)) (node (node (lf 3394471143134332141588) (lf 123157785346106) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 3959840803) (lf 8117540287063797563540) (lf 1941713))) (node (node (node (lf 13221666949) (lf 17114833121) (lf 13221666949) (lf 13221666949)) (lf 11476967587) (lf 69823350956079) (lf 121510330736797)) (node (node (lf 11879587985) (lf 3260721) (lf 11879587985) (lf 11879587985)) (lf 468400752277356552) (lf 1026937276964864197) (lf 486445941139456068)) (node (node (lf 963870386419851410) (lf 1277980) (lf 963870386419851410) (lf 963870386419851410)) (lf 7449485359) (lf 53331750395977) (lf 68726792478821)) (node (node (lf 1302559) (lf 123159530176596) (lf 1302559) (lf 1302559)) (lf 531454995955236886) (lf 9076798002144061571270) (lf 2023669))) (node (node (node (lf 92918464454789) (lf 3293443) (lf 92918464454789) (lf 92918464454789)) (lf 10773096719422698307588) (lf 106115691372719) (lf 69825364451415)) (node (node (lf 14161191059) (lf 3195205) (lf 14161191059) (lf 14161191059)) (lf 58827831877675) (lf 40136939708425) (lf 4353927054535982596166)) (node (node (lf 119309428072601) (lf 138549740404776) (lf 119309428072601) (lf 119309428072601)) (lf 8781505959783715651750) (lf 5839167571) (lf 16980484325)) (node (lf 10671579287) (lf 9076626847213796245654) (lf 1008925627905638552) (lf 1040503))) (node (node (node (lf 95118293082253) (lf 3178773) (lf 95118293082253) (lf 95118293082253)) (lf 30239321546787) (lf 35738221944865) (lf 1843297)) (node (node (lf 117108257235091) (lf 3227987) (lf 117108257235091) (lf 117108257235091)) (lf 59926672416811) (lf 7969930299079227113608) (lf 7047274569)) (node (node (lf 102814874558611) (lf 1835104) (lf 102814874558611) (lf 102814874558611)) (lf 11879702697) (lf 46734814781461) (lf 16040943847)) (node (lf 53328528777233) (lf 4501284810151336230938) (lf 14967070875) (lf 8523849851)))) (node (node (node (node (lf 4630618117) (lf 69827243663455) (lf 4630618117) (lf 4630618117)) (lf 123705863905425) (lf 68723570745373) (lf 105181121517887267174711324)) (node (node (lf 2214731785) (lf 3260709) (lf 2214731785) (lf 2214731785)) (lf 819750800968704162) (lf 11953868503918762827780) (lf 6913024035)) (node (node (lf 87421443301523) (lf 3342703) (lf 87421443301523) (lf 87421443301523)) (lf 97318390243469) (lf 3984911095072614285324) (lf 7315742819)) (node (node (lf 88521223397517) (lf 139650460008506) (lf 88521223397517) (lf 88521223397517)) (lf 12282388643) (lf 9003002018649834291348) (lf 1071986469257216176))) (node (node (node (lf 13745036271621) (lf 2072801) (lf 13745036271621) (lf 13745036271621)) (lf 12013854883) (lf 69823216705591) (lf 8265136760400524181660)) (node (node (lf 1204243) (lf 3309875) (lf 1204243) (lf 1204243)) (lf 128105521160359) (lf 1026937276964839556) (lf 486445941139210276)) (node (node (lf 18143619768329) (lf 116558702215196) (lf 18143619768329) (lf 18143619768329)) (lf 7449468967) (lf 1513262256791060496) (lf 68726792429613)) (node (node (lf 6375612447) (lf 139652204838996) (lf 6375612447) (lf 6375612447)) (lf 105015777091751) (lf 9076798002144061472918) (lf 2023651))) (node (node (node (lf 92919001391241) (lf 3211529) (lf 92919001391241) (lf 92919001391241)) (lf 125905424130211) (lf 105015911309471) (lf 123710025195735)) (node (node (lf 7748434236364146507923) (lf 3227975) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816082665643) (lf 360328107062231048) (lf 4353927053985891008550)) (node (node (lf 7969822190145161576596) (lf 109962706092076) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737416622121) (lf 5839151123) (lf 16980484269)) (node (lf 14966579351) (lf 106115288719513) (lf 6376104027) (lf 8523800679))) (node (node (node (lf 112710479093893) (lf 3326229) (lf 112710479093893) (lf 112710479093893)) (lf 56628540153895) (lf 35738289045536) (lf 53332622934096)) (node (node (lf 117108257235077) (lf 3195229) (lf 117108257235077) (lf 117108257235077)) (lf 59926672416805) (lf 8560262142083443753096) (lf 7047258153)) (node (node (lf 120409073901723) (lf 2080894) (lf 120409073901723) (lf 120409073901723)) (lf 11879686313) (lf 46734747664404) (lf 16040911023)) (node (lf 53330676293657) (lf 105015911276699) (lf 53332555817045) (lf 8523833451))))) (node (node (node (node (node (lf 141839281831940) (lf 68726792364093) (lf 141839281831940) (lf 141839281831940)) (lf 106113677910173) (lf 104466155389082) (lf 53332555767885)) (node (node (lf 253969) (lf 3195163) (lf 253969) (lf 253969)) (lf 10847144907794660253730) (lf 12953526449) (lf 15101321425)) (node (node (lf 30238247673875) (lf 3277151) (lf 30238247673875) (lf 30238247673875)) (lf 59927477723149) (lf 1925325) (lf 128108608659625)) (node (node (lf 1286173) (lf 117659958689846) (lf 1286173) (lf 1286173)) (lf 12953460905) (lf 121510330785989) (lf 140203773452463))) (node (node (node (lf 10000343173) (lf 572024230804963390) (lf 10000343173) (lf 10000343173)) (lf 3422855203) (lf 35738356244535) (lf 139103053766813)) (node (node (lf 5436219409) (lf 3309863) (lf 5436219409) (lf 5436219409)) (lf 1384489) (lf 125908377215173) (lf 15772475619)) (node (node (lf 118209782161559) (lf 94568200896536) (lf 118209782161559) (lf 118209782161559)) (lf 1062946280693907596) (lf 15906480325) (lf 4501501009324950700074)) (node (node (lf 121506840682637) (lf 139650862661696) (lf 121506840682637) (lf 121506840682637)) (lf 34638307680295) (lf 531476438915366934) (lf 1007715))) (node (node (node (lf 40133852274697) (lf 3162371) (lf 40133852274697) (lf 40133852274697)) (lf 24741763391523) (lf 96111964126363120197550110) (lf 1826911)) (node (node (lf 1812127763) (lf 3309885) (lf 1812127763) (lf 1812127763)) (lf 8560118009301034123428) (lf 179227241136199) (lf 8707908163813707907236)) (node (node (lf 88520954929301) (lf 1376296) (lf 88520954929301) (lf 88520954929301)) (lf 16040468655) (lf 14027432081) (lf 13429788191944845393964)) (node (node (lf 6375596055) (lf 126459138850916) (lf 6375596055) (lf 6375596055)) (lf 105015642742935) (lf 123709622509721) (lf 1728691))) (node (node (node (lf 900803498022609028) (lf 3326221) (lf 900803498022609028) (lf 900803498022609028)) (lf 125905692565637) (lf 140200551833759) (lf 140202699612375)) (node (node (lf 15944596496389) (lf 3244363) (lf 15944596496389) (lf 15944596496389)) (lf 129205167055019) (lf 110514274869385) (lf 9076843046387410583718)) (node (node (lf 32437539397651) (lf 138550008840236) (lf 32437539397651) (lf 32437539397651)) (lf 11215908654132681343016) (lf 14295916691) (lf 139104127393965)) (node (lf 35736342749209) (lf 101717040758936) (lf 8255168603) (lf 7986667575)))) (node (node (node (node (lf 10872832132) (lf 563017030879117372) (lf 10872832132) (lf 10872832132)) (lf 88521223381137) (lf 35738222026781) (lf 53332555702301)) (node (node (lf 1433745) (lf 3178785) (lf 1433745) (lf 1433745)) (lf 127004935774371) (lf 46734412161093) (lf 15101272225)) (node (node (lf 47832447000599) (lf 3178861) (lf 47832447000599) (lf 47832447000599)) (lf 3984766962290204639244) (lf 5436448837) (lf 15638241481)) (node (node (lf 51131384569877) (lf 109963645616186) (lf 51131384569877) (lf 51131384569877)) (lf 3959873587) (lf 134705007206597) (lf 1958097))) (node (node (node (lf 11074117765) (lf 17114587327) (lf 11074117765) (lf 11074117765)) (lf 6644097059) (lf 35738356211759) (lf 123709890863261)) (node (node (lf 10805715081) (lf 3326251) (lf 10805715081) (lf 10805715081)) (lf 468400752277372964) (lf 117111747289221) (lf 1876069)) (node (node (lf 819742003801809042) (lf 138548666662936) (lf 819742003801809042) (lf 819742003801809042)) (lf 3288719403) (lf 15906480269) (lf 15772442795)) (node (node (lf 990879889489084556) (lf 138551887888456) (lf 990879889489084556) (lf 990879889489084556)) (lf 279253416822489110) (lf 122610110881943) (lf 811059))) (node (node (node (lf 9740205143287027277828) (lf 3252619) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 55528357437477) (lf 106115691405487) (lf 69825498701911)) (node (node (lf 3025491222364862709779) (lf 3277119) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8560118009301034107016) (lf 15436792007) (lf 1892455)) (node (node (lf 119307817394327) (lf 116559507521576) (lf 119307817394327) (lf 119307817394327)) (lf 12819226791) (lf 15101206673) (lf 139104127639781)) (node (node (lf 10805829783) (lf 139653412798566) (lf 10805829783) (lf 10805829783)) (lf 7010591510958326464662) (lf 119311307448473) (lf 16443547861))) (node (node (node (lf 9887797121271134789636) (lf 3260687) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1026915284114751620) (lf 35738356260913) (lf 1144037465621479582)) (node (node (lf 10182728842672787832836) (lf 3178833) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1053944579064422562) (lf 128106595147913) (lf 7047274597)) (node (node (lf 87421711769747) (lf 1638472) (lf 87421711769747) (lf 87421711769747)) (lf 106114751783085) (lf 981902380739747986) (lf 69826438291503)) (node (lf 35736342732825) (lf 34638710399019) (lf 14832853203) (lf 16577781975)))) (node (node (node (node (lf 4630585349) (lf 139104664527069) (lf 4630585349) (lf 4630585349)) (lf 123705863938193) (lf 35738221912093) (lf 68725718491165)) (node (node (lf 2214731789) (lf 3178789) (lf 2214731789) (lf 2214731789)) (lf 100617059360931) (lf 55530236715013) (lf 7181475939)) (node (node (lf 10256632915856673923090) (lf 3244399) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 95119232770189) (lf 7315497029) (lf 1049465172316979368)) (node (node (lf 3394471143134332141580) (lf 125356808634426) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 3959840787) (lf 9003002018649834406036) (lf 1941681))) (node (node (node (lf 13221798021) (lf 2089185) (lf 13221798021) (lf 13221798021)) (lf 12013838499) (lf 69823350956063) (lf 139103053717661)) (node (node (lf 14027071633) (lf 3309873) (lf 14027071633) (lf 14027071633)) (lf 97318121824421) (lf 954875284611965060) (lf 486445941139456036)) (node (node (lf 1253401) (lf 100066027552796) (lf 1253401) (lf 1253401)) (lf 4228243499) (lf 53331750395921) (lf 59930565189677)) (node (node (lf 2214846491) (lf 125358553464916) (lf 2214846491) (lf 2214846491)) (lf 531458844581478422) (lf 8191327264458147414166) (lf 2007267))) (node (node (node (lf 92919001325701) (lf 3326211) (lf 92919001325701) (lf 92919001325701)) (lf 88255274378863047984037892) (lf 106115691372703) (lf 69825364418591)) (node (node (lf 10403111059) (lf 3227973) (lf 10403111059) (lf 10403111059)) (lf 10994736874783114616866) (lf 44535120453641) (lf 4353927054535982596134)) (node (node (lf 119309428007049) (lf 1409068) (lf 119309428007049) (lf 119309428007049)) (lf 1450033) (lf 6107603027) (lf 15906676941)) (node (lf 12819095707) (lf 9076653869361651826838) (lf 1008925627905540248) (lf 974951))) (node (node (node (lf 112710479126669) (lf 3195157) (lf 112710479126669) (lf 112710479126669)) (lf 56627600613411) (lf 35738289143856) (lf 53332690051153)) (node (node (lf 117108525670547) (lf 3277139) (lf 117108525670547) (lf 117108525670547)) (lf 33538124898341) (lf 8560226109437932765320) (lf 7047274537)) (node (node (lf 120407060603027) (lf 1867876) (lf 120407060603027) (lf 120407060603027)) (lf 12953460911) (lf 51132995510293) (lf 17114718443)) (node (lf 53330676293661) (lf 4501284810151336165402) (lf 14698569883) (lf 8389615723)))) (node (node (node (node (lf 2483200005) (lf 69827243663423) (lf 2483200005) (lf 2483200005)) (lf 123708011454617) (lf 11658630518499585654812) (lf 123709890978005)) (node (node (lf 3288473609) (lf 3309861) (lf 3288473609) (lf 3288473609)) (lf 1035923583082487970) (lf 11953940561512800755716) (lf 13060772241828668530722)) (node (node (lf 100615582834835) (lf 3252619) (lf 100615582834835) (lf 100615582834835)) (lf 130303739076749) (lf 14027432133) (lf 7315742763)) (node (node (lf 121506840682651) (lf 116561118134336) (lf 121506840682651) (lf 121506840682651)) (lf 12282388627) (lf 1761367) (lf 1007735))) (node (node (node (lf 22541666164741) (lf 2072769) (lf 22541666164741) (lf 22541666164741)) (lf 15235080355) (lf 69823216705583) (lf 9298167940976811344028)) (node (node (lf 1543675923) (lf 3178813) (lf 1543675923) (lf 1543675923)) (lf 128104447402121) (lf 1630279) (lf 125909316706469)) (node (node (lf 17593863946260) (lf 117658213859356) (lf 17593863946260) (lf 17593863946260)) (lf 7449600047) (lf 14027432137) (lf 59930162339885)) (node (node (lf 2080595991) (lf 125358687682646) (lf 2080595991) (lf 2080595991)) (lf 105015777091735) (lf 9076798001593970114710) (lf 2023635))) (node (node (node (lf 110511187435657) (lf 3227913) (lf 110511187435657) (lf 110511187435657)) (lf 125905692565667) (lf 140200551866551) (lf 140202833862875)) (node (node (lf 1220629) (lf 3260743) (lf 1220629) (lf 1220629)) (lf 102815948431523) (lf 468414498119122952) (lf 131407143297191)) (node (node (lf 7969822186296669536392) (lf 116559775957036) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737416605737) (lf 6107586579) (lf 15906480301)) (node (lf 14966841503) (lf 101717107875993) (lf 6241869907) (lf 8523800663))) (node (node (node (lf 112711552966797) (lf 3211543) (lf 112711552966797) (lf 112711552966797)) (lf 30239724199971) (lf 35738154827808) (lf 53332622934048)) (node (node (lf 117108525670533) (lf 3244381) (lf 117108525670533) (lf 117108525670533)) (lf 33538393350157) (lf 745549) (lf 57731139051561)) (node (node (lf 120409073868947) (lf 102266795671606) (lf 120409073868947) (lf 120409073868947)) (lf 106114751766673) (lf 414377900465750036) (lf 17114718383)) (node (lf 53330676293649) (lf 105015911211163) (lf 68725987057755) (lf 8523833435))))))
set_option maxRecDepth 524288 in
private def p2475756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eee09381609773155426085a8976f017405d46438a0e190a5dac39b08092ece4068bb18f5215e2366c6cd0f6e1b1a5d7c5550b512eb6284863a8c8b1c3c361463f8c8a141431f4aff80b62bfa5d5c7f510192ea608285b8974f041432385b8974b1cb41754ba38f9609943624ba184b60b7c1904b9f85be090a5cec7b50f6e0a4c3be86e297370e245ccc06105992b863da87b715c12e5e2ad86490b492e563fa8826972301d45c84b938f762aec5628b91841e06ca423c921108e001a46bc91f11ad2e3e03182cc971b12342bc485f923e217a5c5c1ad035217bc296863a94cf0f6c5334b898b7616f42b4866e970f1fec5c2c611101923b64768502970709cc1ec4b818e6620625bfc7bf0b252df631b859696f7158c2e1859696f3188c2fc4b778a72138252fc3d507a60d3c52f459d8e5a1e72276c7b50f7216e427685be8b2b16543dc859c96eb041409f4b7380c613e25b8c69b0d3a27ba5b7c6090af52db63d4857a96d7042c08389f69687124c5a14b6984e60aca5b3c10f0fce0eca5b2c4c10db12d8e1bf836f01252d860f8868290d721ac0454b5f8d2a1b525aec35f08fd2d6e29d808b11de24844344b59824203725abc767163d2d5614a83d096a707dc23f4b518aaa15ea5a7c7030d892d360748b34969712fc3704b4982560f525a3c40f1689239e4738502968b07bc23c4b438d2a1ad25a0c1270b752cfe0fe813e962f035c58b4b3d8c162ce259dc6b90f5a15f259cc4930b012cde09383d2966b07c45984b33891a1602598c04b02892cbe09383df07a52cb638386c4965705341624b29851a0f42593c4ad0d952c9612682b49647103423b48e99202214e281885311d12c8613986d8963f01fc1954b1d84f210e41d84b1b84fa1b6258cc34904760bba58bc1d503092c560258140962712ac3644aed8d421c1c5764b1195ea099416586c50d92149c01584b69433083450c4b0f824e0f52586c6a10fde132438286e694131f945044b0b8b1212da584c6b70f4e202a583c6f304fa0aba582c27d0df20ac257cc62315f109c61cd844d080909ae135800b04e1034e06985f103012c0e045844b160321bc48c88ce95ff09941654afd83a602d40494afb895a164a57cc5650b352bde35084a70e0a1b2257ac7cf04ca12cc3644af38eea1a9c3704af18246024a577c5650b252bb612e86c495d710cc4134ae986ea024a573c7f510112b963a48ae38d461b0a570c2950dcd2b7e07e859891c7016425484f886ef0e2c1bb809290932124471850295bb049c26485ba95b71a5435b4ad99246212a56bc4cf0e1a132a56ac7f510152b4e04f809d08f90aa6154822505092b4638d87210d692b3e0ec85f50cdd2b362aa85a69597137c05084da90571ec42be482990561e7c4144ac990020fca563c7a50f56209a562c7bb00ea2aea561c351068e0b32560c7e1087a0eca55fc76b10452af62a985b895772aac55cca9901252aae16e8aaa956f0d3c1664ab5894e1b0a559c4c90b7d2ac60ba8a42955f1d741914aad91ca140a555c45b08052aa63f683d2954f05c40f04aa588c2118c0494aa38c121602550c2df08112a7e2128404953b03ec31b87cd0ac6165a54dc39b153305c422e840494d3113c5344a978c9e209a541c405081207445414a9586da024a549c7f312e52a4622f83d2951f0a4422d83ce861f0c24187871f05b12a363e1859695170b3411982ce951311341e94a878522024a542c37d04c60b3a541c34b01252a0612e82ca94ff1a843614a7d8ec61b1253dc7550d8929e63f6846707a529de14a82ca91bf246446f4a7589921fbc2dd4a738fea1cf44054a71882e11fa537c7fb101929b63e784a70d9129ae146839d07a929a6228809294cf0a4452eca5d08aa29963e083d694c70a341ce83ce94c30d1452fc1d10125297622a83ce94b70dcc14882cc94b30dcc049426f859e0b34119826e94af15942cb451f89f613e428f84bc94ab1f3c3e186a5148e1662443c923110d294e1318713059129462e780f502bd293e30585809157248c4554a4d87c225b2525c54909f5292634a86ef0d71291e07a800e948b15542be4a438ace0372520c70f12ed28fe21e8826947b022c281886b1246239251dc3d107aa076c09845858f8616143644a39886611da51bc6d3055d28d62b185ba9467182c518c1f70cfd28be13e86f7055d28b60ea80d7025d28ae327867e945307bc23f4a278c8e208a512c5630b71288e31b8818944309f436b4a1f8ac616d250ec0f50ace165a50dc6151019286610e8092942f1bdc4d64a1581160144434892110b5284e3f286d70f5e0ed2508c075065521ce4708859811621644394a0f8c2219fa506c0750175282e11d82a4941309f41d84a07891a15f24eec7e513b928163ac86c494070cac193823505dd28060fe847893ff07dc23c49fd8ada1f224fdc69513f3093c35b49f7800e022c425892310d5213e003884d909e21324fac5690b7d27ce31186330a1527c608283b293df001c281884d123e239a321c5090c85215e003885910ad27b63fd8411101527ae05189e981160da443489211161279e1ff832693cb085c104809293c71c2c14a82cc93c3263c4cb8991092615e24efc235001d277613e86d70f5e0ec24edc7e7021e16a24ecc1150ca210c44ebc5a70f620eca4eac6010c9219fa4e9c4a70b25) (ReplayFast.packedGroup 6 0x33945b5886b0ca607a40e54ce5888a110c4354ce384921ada670c1c5027d337e02281f9028933760fa868299b7103c4ff461b998a186a66cc2af002a0aca591c42d1645335e19a882499ab012c1584cd38bfa19fa668c69d0db1333e29d8682999b144428785809997001c4634cc98a2e1602663c03f00460ad2662c57b0a2a15f230dc8531202186a661c50f0d050ce65048338998332a432c4cbf906625f265ec1e7197710ac23c4cb986ba10a423b4cb78ec632d63e58818996725b4420c84112e932c64828658995f0d940fc847c995b079c0e3813e995720f44ba4ca98aae17742bd4ca78c9e046a652c83f12d9328e2ab85fd0c9617aa650c64f12e5327e2aa855915b32b6408d4c9d90d221ac469884b0ab215ec2be8515093d326e0dd81bd104d326658689788aeb0e542ba4c899002194c644457584921a642ba87b2992f1d8c40c4c95891a00e2649c7690dc52f661398bd8992310b44134c8f80160402646c5570bfa15ea645c3d509020f62644c441104d19162518644990f128c38286c2990b1d3c40c4b47885a2d1a641c84910c5320625f87690dc131fe21a843710a931f629d884911dd31ee3b0874f0a1531e6400842d152d31de4ab873313f131d6074860b0af531ce1a7829e98e3200454b4c6f89261ae2636c85718d717f430388ec98d314e429a8c5e952f1f7c54b4c6790aa23742624c658fca318e13e86f318c31a5436c4c5f8c96194c51e4c5d808a07ec0a24c5b807e0ac2067c559020e033a62cc75b0a15315e2ac857a98ab1d9c3a9850a8673200441283fb06721c94629c08b12361dc2628c5b90ad2142a627c4bf0b6d313626486e118971f0c2da4b2386be2c8a624c43d0fc20e3c5608c4707612af63238abc988f09e46234889911205a2623c27516d5311624a8580988709d412382b0988321cc2634c3f8d921b1429384b6987b093c15a4c3b8fc20ec20cac61103ee065261cc1d501ae04d261bc075064130d63fa8b9508f211dc40681bd0bba1964051885912152a363db8a8c952b0dec54a4c3387360b7c12d828d04861ef41ea83d10246116c049805d06f60b12618c0f5023e04740ac8a8f185f0174049436f889a0f74617848b06de2d8c0918c2c985f0de41f0848a985b0e6c1e783d30fe2100c16f829e98570e8c614cbe50a15309e1ff8483064d30962db85b90fde1332611c7cf0d461f22481c3a31205308602f854d0175274e3e789d296b303d45ac4c1f8a56149c2cd4c1d921a101260dc17108ba101a60cc39b08be100a60bc0550175305634b87b2981b1f042024b0b8c96193c476885310e2215c34c87b2955b1f3c365411d8746159c08e817b01b9248e534809302e2101a488c5f1122224861d08408923f058c0ac85c5026924663dd87c70b352446007890d07461022372c6e50f7a1ba2486c17f001d2426171850a92070e840074257908e213c44b88e70e76095a47ec74d0a1523ee3f38c0c91a300d458548c991a2232245cc8d1117122be46888ae9153234445448a191a2228244ac8d111292236468888c910b2344442487d91a221f2433c8d110cd218646888608ac324242b045039212140a045c9090115001e48480069127242444948519232214244ec919113922f648f88bc914b247c452489b923e226a440c91f110121e648f887891bb247c46e486d924621b234fc9230d3d23e64918aac9097248c42548f79246244247ac92311f9235649188d49183248c4604877924621da432c92310c921a649088689197248446548eb9242240a34fc90d0d3d158647c8560917b23d42b048bb91f61582438c8f70ac1140e4758502873322f41cc486d91760e62045c871011521a6434808a90ab21b4045400790aa001a428c851000d2f1e1ef8bc695770e6c55d49d98fce27624fdc6f313f52e6e38a8b9a8d8f1c1c3634b798aca2de2471c5cf11c52b6e3778ada95570e6c5554a8f87362a3a560c38f15812a163888a8494b70f6c52d4b9d8e162e7257bc7cf15ed2be63e68af894170d245054ba5869a2e92069c1a301a5304e34a86d698232db44064c0f8fde13243704c0d8aaa043c2d34b7389922dca605c88310df21bc0454ad9800e2b6443f4c098ab21eca425c84b000d301e02a82c4980b1fd45ff4c0384fa0ac2600c0a105692ffe304880894c302d45304bfd8d4a090a5fdc7af0d6d2fe609583d297ef0e0c1b8809297eb0b7c2014a0d80be28325f9c2e1048521360b48007109a22225f8c647104d2396281877111ca248c48a48b58ba215243484891916a24644484bef80ba2edc0b1852d005a02125f6c7f3025a0f4a5f5c52b0a5a0c9a5f4c1270b6d2f9e1cd8be585c6100a5f1c7590d992f8611e87c897bf195c32a8a3c97bb15d42bc488f911e022a5edc10516292f663b486ea97af022c100888f90d2248444745bd8eb2098c36645b78b6e1efc2de4899924622625eac7ef099216f25e9c10502b92f4642488d296031124580808a90df24644374bcf8b461b624cec5f1080926564ca899d0c9e264a506c54d14192f3603a81a8979715542bc45758f5a15d435c46c784c61a843634bc98bf62eaa5e3c3d307a2048c5434bc585220f425e1c42517831da44124bbf8bde17b42da4bbd820a169a50bc45708aa024a4a9ca170e021bd44a94a17942e253252cc38514b1119e23284670125)) (q (ReplayFast.packedGroup 6 0x23bc29d4ea986960baa2f4c5e902d93a9e3f08ce510d63a9632988269d470e7c50b809302520f4a750c063059d075603082ce826307540984e9f81f6173c2ca4e9d873a0a641ea4e9b82ba009c0b04e9980160a7a74bc61516a13a561ce800e9d270024006826c9d230b1c05882ca9d1f1fd45c24b49873e2d22532c26504ba003a1e7ca65079d3a3626087df0c9e1b543d3882295d71f545754e8b853a1fc414f46e98fde1c3426486e89d130d2c1a782429d0f2db44044e858fee1cd440546018c02192c33f4d4b8d2e352a1ebc3e1070a0dcc50b809302460f5a741c11f14a138d609387f30b8a28d2302c6051c693a060c6818f0d0539fe300864b0cf936863f88da09cfb211c469849c94ef0f7c53b4e7b81fa003a73cc3df0246058273bc163039e057a73ac3330d0619fc05381c910a939ce45288549ce30cd419886d69cdf1c0c35087cb0d8539b631c875b10310bbe19583210e9a0bba735c7750d4e303a734c7750d4e1b8a730c6271cc1399e1be8b1e9ccb170c50f4b0d8d422c346c28c0e9cc71a843ac82630d8e1b1419580310f9e14a425b4e618c72142a6cec4c91b392ad63e78ab49cbf028404e86809cb7353c2d248b1885e10c442c88691162396c2ff860d11da0da472ec7f70e72202a72dc8691162203440887f70ff228f43a083689cb3256c39e89969caf023c0334e55898216aa729c1fb0285394613c827513ed393e0ee812e9c9b07f4725c6090cfd39263d885a89c8f1cd412489ee9c8b1f940878bb89c87043c0a14e4181c603ac4254d459a8a050a71fcd95076938f62878a3c9c7703ec2ca4e398f7e166271bc5ff1c6b1fe44064e33901a202c28c8e318bfe239a717c42503c6122a716c47708fe37142178e2b83fe28f2714c36503fe11fa713c1dd0269389632886491479388e70686b48dbb09cc36e4e21886a387e21b8a3c9c3b159c0074e1b804e00cc1654e19805600dc1654e1781ee03fc0074e1583e2283a709c0bf022d384644081169c1f16e41ea834f03be11a2706c7a71011382e3e187bd1681382624686b49c0f106423b4e05873a1fc414c83d88f271e4c40c4e038b7616d40ee8e0181a204ba6ffc5b70b762e243e381df17d937666ec86c29bfb21a4431806a9be31ff46f84dfb8aaa16926fccac7076137de06481169beb158c2c94df390521ff462f4df18ffe28f26f7c1050b6d37b63d686d49bd71a9c3e44de981fa1664015815e9bcf188c2cb4de58ffe208a6f1c4a915bd37860878b670f62169a6efc48d0eaa1b326eec4bf0b55376e3d887a31a31376601b84b69baf130436a4dd583fa11f258dc4c11635374e29286cc9ba3097c133800e9b9f1a843734dcd820a191c6124dcb8f8e165a6e4c04b09c529ee3888a7a9b8f173c2cc4dc58862370e0f584789b830ed41d88851038a220c08c4dbf882225aa6dec16102be083c0814dbb9096236c2614db7869236da5fac3a117e936e61d18175080936de11d82ea95d30e245744db59002266a544c39b151136ce2618db191ba239a5d3c13f174e19fa439c873098536be13d8a3c9b5b073c0974dab8a9213f26d4c5931b4f165c01a84b881b3036409a4da5807e039c0a24da38f5620926d0c3dd142e0f441e9829b15e1358639b8d609b3f156c2ae89ee9b3b1fcc0938a349b370ba41214d99873a365e1cf800e9b2b0e441c9884a9b27043c1db4b1b8df22c6c3d78a0896371f9458d4d918f9e129c3648d8f8f6e1f0c2cc4d8d84fa0aca6c5c7df0c9e208a640c7df0b4a32044114d8986c22daa6c3c73d13f136161a8829c9b070fd40638d8187e60fd438f8169111a23b26bfc0e903de2cc26bec603101935ee095856b14e935e639087b29aef18242aa87df0c9e2dbc2d381390cfd10ee1c7843d141110e621d843910a935d63ab8d738e92142a421c84312e935c630a8baa9adf21643a087390c0623b26b6c083036535ae2098baa9ad3037c5224d678ff63596304880c9ac70dfc5084d618d2e27e26afc033001d35760dc81c70cfd06de21581b708f1356e19e8335055d35663fd84151435355e12c82b0836f06dc1fa4d55866a23926a9c6970d69354634d87b2963b0e3c58e4d4f8f5a1b6244bc847112d3536157827307a1352e4738699109d352625f85be9a8f18245d54d45875a0aca6a1c35d086a11da6a0c7f10d520a643714d33871e34ca69fc71b147922de435808b109622dc1b58d089a7b046c0a14d3b882225b269cc38f141134de2168b949a6b10f44124d33887a0fea698c8b706d534be3a28d2d8a06244a695c0a3028934a62ab85789a4f1db44124d2586ca07e423f48e983d2042c0a1461991d21862554c4591551348e0df83f49a43012c2704d1f966205142c0803f093d338e34c8ce296671ccc4038b330d95347635087050d89281e06f8a0695671fbc5594b259a36213c01f8b249a37091c13a82ae9a330ec462383b2912f225c12c4d1783f2215268ac4c30db1344e35286ca9a231c3c25b4d0f807e094415a4d0d80f600e2685c1e708f1342615a82250565341e1af89669a0b07c409f4d03867a0aca680c07f0a612e0e5c182b299ff1da439841ed808a07b40a24cfd8ef625e267dc7cb12ed33e63aa897699ef1f645664cf58dfa25da679c75512c533c6591895699df1d8c4ab4ced820a0f4a675c1fd08fd33a63ed896899cf) (ReplayFast.packedGroup 6 0x196a727ce4f0b69401e34185dd0cb5281613186a1140940163cf8b849fe7158c7f950038d421d6455a5001835206cc2f881849fff2b3c2dc4f6b8ac63daa7fec99d0a153fee32388289ff30984164802b004e1652570c70d09922b82776c7071dd93fde2c980350b2d3bb63508a6515fe3bb27fac0b301720b327f9c5c313a53fc62fd88189fdf15a47944cf38956003a4b3ccf30eb2259a7f6c6a71e553fae25385949fd319fc28886809fcf26ec76389429fcb15ac1df4fe387360f527f0c42708ed2cbe3f9839b165d3f7e1398105079d3f76003889f04a93f6e26085a49fb301ec0d84fd7891a1af27eac61710213f4e4288ea990f603c20c7cea9080906360c7818d0cfd3f464428c6a9f9f06a401280689df70f4477d83ce9f9b193c5194fcb84760a727e4c1050b553f1e3088fc5883a2eaa7e1c11f07a93f063d386d69f7f09ec1594b378fe62cda7dec7bd04853eee2138cda9f7315dc35c4fb7809e217c42a4fb5884a2802625cc4b0dd50efe0ba8db9077e03727d9c1ff10b13ec63048faf89262eca7d6c27d075d3eae1308f529f531cf456d45a18b421b627d3c5c5143d38be3278a971c5e19fa7d2c1050b7d3e8e08283ae9f431fec209880a9f3f1fcc50f4f9d817e0ed27cdc36314793e6647c835b1f2f0d8c4354f95903611aa7c9c393020e0ed261dc38f18753e46313850a9f1f3b4477580929f1b18244084f8b92ee1bf44a34f8997ee1d7c1934f8586860a8a550cbf7064d0ede3d583b0875f0edc3d283ae9243002c55082df12423de44bb4c1b85be306c5fb82df00162a847c24f878fe20a64702814b07a13e164908f5c9f071f7c4b947a18f5e1e841d84f81884a2fd27bfc635036524864908bf49efb0a3c5cf4f7b864e0c8439982450d6d3de612f8f6d06513dde1d082df080610240eb892100162a847bacbf71eb92c9e12f8765164d3dce3fa8a969ee33dc423e4f6d8ea23db27b8c1fd1251248616f800b15420e8403f80750a1629a455286ab1242075c55d846b1d120d4c18f87309edf315440c4f6d8eca142a7b5c593034616627b4c4a901fe16625bbc04916ed3d9e37c827d09821f9c50486d90db61eb441085a4987710f461d4bad8a0e2eb2550c17912062a8262bc0e318ad3d9642588a305113d8e22784069ec336cc36a4f5f89662462600c0a718013d7647e83269eb7191c2128b949eb30ba44904f5782f206ba7aac17103513d4e03d832a9ea3209c19f88229e9f022c48d4f4d889e3d2e1738402901f1cf44074d118d961b142928d109e931d243624f4785ba0c827a2c17908093d0e39584029e83085403881b29e7f02fc0a14f3d8e96142a79dc86f1106046a79cc6f31b0d3cde39d860d10213cd63fa8e8515aa203439d85ff14793cce76883d104860d2c2344f3187ba0f4a447c88f04053cbe5638a08973f0e84354825b173d3cb67638596987b1bfc61e4f118812077c7884c9384e6324a47ec75f11f93cae171874d0eea1cc2794c1790bf13c9e3e78d8f0d853c9655a84a70b9e363a791c0451ca53ba60238b769cc71edc7314c3386fa30ca56ec7f315b9033e07180ce9b371aac6cd48b188de22c2769c7df1da5275e3f389d69bc31f9c6f04d938fce364a618c3df186137b63f18dec9cc71f0c7744c338e06398a588c3df18652bfe57f8b1095bb172456e4ef187b63bc25c3c415170d3c86209896a9ccf1d7c7334b0d8e0a2c3278fc7f91af9033e1c980ce832b106c0ca4c0786f6301a77ac7cf1de90f163e083c496871bc45a14eb78e263ada758c7131d613b063f68ec096831fcc5a04b4f8d422d3a53dc7cb14f5366e1d08d9a99471ffc6514c878d42321a322c7570c892d662b58b5896931fcc5a44ee18fe63b82735c7091cd539be3aa8e6e990b1f2c6424cf38eba33ca08ec0f502393c763da87bd006200bc3654f1b8f7a3c661a583530e613c5e0ff88549e2b08ec14f4f138bf615e2788c34b08d53c3e16e84029e1b04140f1815c98df1a543788c6e987f1ed43de8c3e9e1702bc0344f0985c61022783c4a70b3134160878d04863301cc004803700520c4418c8405017614c40cf81809e0b16cc2d784f49e07077c2f9866e9d53113c204823505d530760bf83a3001a00242848c1d1d5210226f6cded0b513c063de87b50d89373e14a87f11b9d3bfe1c281d49dfb11341cd83d0980f09846034efb8fe604c277cc5bf09d616e26d9c64f0c9636ca57fc71315fd3bde38986c29deb129c571c71315c53bce07b800e9b9f1c1c6e743c58f8e0f142df4ef194b60a441b98ef100520b1a778c08f00ce296a777ca1717da024a776ce9100ce0b2a775c39b0522116c1e84ee98b26165c01a80d1001d3b9e1c28055059d3b960748b3c9dc71aa414786e298c31bc46304ee18ad604ac2df4edf8a7207fc3414edd8a721a0276dc17503612d96378869516c93b667428e329daf14e42714ed58922125c4f74ed38c9e2a5c3d485a49da30f540ed83d09d9f00d425b4ecd8fea208a765c105175d3b2603881a89d8f18d4312850a9d8b16642cb852509713b0e0f886110d053b06148846507a13afe163802905993af61bd80551d7709841674b29873a2ca26a7cd4f0b513ae62a684f69d6f016c25584f69d6b25ec20989568263035c0984eb38fba10d43b788249d63016c757c265059d3ab620c8a729d57))) (q (q (ReplayFast.packedGroup 6 0x427e42a8c7f21270d7423e4e9d9cde149484d45838f9a188c31985832125340e2fd8bac9947193c76f867d0cfe14d423a81eb08e22a5c76988291be2135c68145ad8b5a328c74e897ca11b270c63c899a9947328c2d686cf12fa25ec4b887f50b8a25cc3278f731b16422c5d58ad50bfe183438d9096a1172e2c238907320f303ec81f4fcf92c231e44ad4ca392fa16b46518e9d92d625c42e28c7912e5355663c8950994716b41cd8a99194625c2678c94f194717143e686370ce220643a5875b0a1605e45bc4bad8eba20624afc09312be2e443138639108f3fb42854813928e33c44b545ad92fa15c42e9812710262eb484f88130fe215c42e981270b5a1eec8408fcf02ae211a409c5710ba6049c5d685ad1d3a1f2c3f885710ba6049c3dc86cf10263814212896f12d63e2c4bb88010926209c41286470c962b442df84bf1aaa136a409ce9d0f961fc42b885d3024e1eec84087b90d9e204c6c180dd097e0594651896f12d63e2c4bb8801085a124c413882509b62b446aac5350cf6355423e4813801e1f2c2cf86cf1026251c6a19078902742b403d881303653a763f885710ba6049c3dd9081175a3a72795c66f0b7d3a763e587bb0f6e049c74e8f7704d6422a74ec7bb024e32540ac908d1571341e0ba800e992b1ee43dd83bf001e1f2c3dd87b70ae22ae40389089036609ac31386391e56142a2d6c5710ba6049c2d68bad82a603cc07c800f0b631fc474e45ad8b6205540ab85ad213e211e2b885d3024e211c7bb8e05084a2e2c6a384771a0e25525c5c97b0832255a423d0990fe215c45c585d3024e251c1cd857112de003c4bd87010c12106455c895700e22e440d48bad0be2142c2928039048a099c85389768b5b15c42e981270fe2325442386a9073a0a6470284250f9216b43758769104a37ae400896a908f16c40aa85710ba6049c3f88847073e15ac6f580dd02ee142c31c81b30a5e2062856c96b081a255a423cc950ae2174c3f88137108e251c856838d001e25ac2168b23159211dc4ab82d106ae01ec3ae8326a15b167c2b886cf1a8642ac83cd02d12ee25bc4b58493100210b4644882708ee11e4051867b20f142ae35087c90ad231ec40c8639213542a631c8fe580fa06ca64ac5b102aa15c42e981270fe20e6c7f28c950d523ddc84587c904d616b4381904e992b325400750a789262f7459c4c9587362ae403881b30bf6189c31c850b0d4e325401b8e6f1e5609aa7f2c39b1fc9429624a8578a147317c51e90a183d619fa2d8c5b11f9e0e6c84fd099213b36fc4bd50999a8e25ea7e7c5710ba6049c3f8909507aa0f4c0ac829b05323f3c234857108ba2e2c049887580a6003a2d8c5710ba6049c3f8813721321f1c1cf839d073616c4423c94712de15c40c387011cda426c4b5840d1002003c4bb89570022124c3ae88190bf615e459c855901de15d442388749e273c4c40c45b1928e25bc2b885d30e0225ac400842d104e11e4323867b03c616c42df509b9cde1d5425b8037169d42663f8909507aa0f4c0ac829b053242642348fcf811a075c7e7509988ba024c846c0530156423400750979ea223944115095829e41fa2b7c39b0fe23ddc55d909100ea083c5c881a90c4e18e40ba856f212737ac285509181e641425c5c39b023e05d406e90811715423e2b28f28a11b05d40d44ab18736047c5584c958fe21f2455c855300a601c464a8578a1170a641218e051b360ffc8415089841e422255cd085157142260298071210f06cc01c8639096942163f8829b08b60f62841ce61035942060aa907f841e297a6c1c56b025603745678ee09a47348c6c14fff873e15ac0958fff01b9413e354904e9477003451d4f839f0625f22d8c4bf0b62138401d8158a0fb05d406e507b89be2b2c0264de9824e17146f4800e95ff1eec3e2829515fe366283ccc4109b541de26384dea0eb158c3e685b90c8e165c839c5fb0cfd41c6059879ca0df03e4029906d841e056a835c48d0f3a14cc26d4adf8f9e2b7a52ec3dd20be0a6c52e5069941a2aea833c00b096d41961ef82951c3636641ea506387be0a541e74adf89662b7a1ebc29507ad418625982671559417e10d820b012541760938a889a1b03e46864a7d8f96098c53e505b8b8a2a72617c15d02c604946175059841e024a82bc625204d41563cf8d64a0a72ba44f147878f0e2b5a71dc6371c7528361c1820f1419414607c800ea09f0a64373504d88ce2f1a540c28d150108860478220a097308c813504780be411a824c05f0125411e10781629c37015c1ef8295079e0f5481b8e1b14c2056257fc70715fd411602b8e9b02be298401982c4a0871a1c3ce50418e36355281fcb911575273e4e787dd0fbe270256bc6eb15ae1b8a81ec70b0ef61b9281dc37b0ece284281cc74f0d9540de14a8ebf1b3113962cb84e50b3540d638386a115ea36643e4503382f2142a818c51509b53f9e2b889f31fcd40be81386c8a05b1c0437e89aaa057145c3068808a05314ec33e5027895a142a812c6a50f91408e25687650d992a461cd8a90a04300ec27a4a3b853228ea80fc105028540762548594a0370e6c3e45019895203fc2ca49b5936a18c449e5017838a050a808c5fb0355273e80889cea02b109423c501384e610941e750118fc62712807c233053940363bd86e2a01707f40a150099216) (ReplayFast.packedGroup 6 0x433a3cbc5550c9e2a5c41487fd0ffe1dbc3cb815698ab255c74e893482a7034c0a98bcd128e0c7c5c84bcd8c6e1f345d64b91946e3f3a18fc6370f9a03ec40c8e6d0e960c7c2128995a066101218fc9730c9e2a5c76988290ffa1ffc0ab81e3206606b20abc47d1fd206841ae84c111c9054e069815702a605ce6aa894a82a7174c2688583074a04dc51b8fcf178210942168437132a264c4c88cf7047217ec6f5908107b20f4c0a98bcd03662e440d68297046608ec11f807f012605cc62a850b063e0c8a6f5c7b517592f362fd813702a605540d981ad00f601fc00780bd02ee142c08b87191fa12f064b9864f18f22a5c414899913221ea43fe87ff0ede33dc0d0879783d607fc3cb4a37964625aa0abc0d30ba613442c183a5026e055c5068425128e27844b84a0d880a2a8420181790f6a0ba44face6d0a1527864b98a970c9e15543fe87ff105233dc0d081eb03fe1e5c3b789788f2f37c44378cc51106384a0abc9471532034c2e984d10b06055c394829f20920f3c2128796902f42440ac48138ede28f23cbc9732122193c54b81590ffa1ffc0f181a08e53116c1e783490805068623e8fe90d020d9463e415781a6174c0ab8a99155606821dfc175179a024a0d0ca0d0125055e2c180d302ae1ed43e590cf084a25e44ab89731f1625dc1af864f1da6093c51b882882af054c2c185d3074a04dc0d084051b72100c0bc815712e225cc11c85fb10321cac62c4239886e193c5a88cf70cfe384c0ff888118fd055e268813702ad06862688137084a06841df815792f225c44ab8973001e1bdc85f835f0c9e004423e882903d607fc3b786d302ad06862a984d112f2255c4b986f706be193c23e81eb03fe169441486d30ede33640abcfb7056505463aa870f0d89034e2c187f30b9213340ab80d30f761f1c1ce839b0b7e204c8578151079e0a7c048866f0c4e2eb20a8c647084a37ac41340d382ae160c2e484cd0fe60f541e9834f053e034c8578947001a205a069c9470fe6055c1ea858307a60d3c14f823f04663c542e48953099a034c409846903be16fc3dc872881a71fcc84a83d507a60d3c13985c9099a3ddc54c840901262b3c2df87b9047205440d080d310321e5c3ca80ba8473056401d82b306be255a0abc5830b9213343f9815302aa055c3e3839f073a0e6c2df8813215e2b3c86581a882af251c0a985830b9213346c18157047242bc40bc7f31542109422e893305be27d4204423982ae05540a985830b9213342e287f3218a204c11c87b70f721f2c2df8647159e06b484185fb102e0b8439887691052208c21687a913c108e63f9823907b208cc11d823f0e531f242b48c5510320c8c730831f8f221cc211ccd830fe610941de908904720c7c23481df03ae16fc84187c317e50c7e1a583451d120c8c3e187290b7e2b3c841423984be08e411a831f0f9220642a985fb1cc2278439888011781431626687f31eee2a841de80770f721f2c2df826b159e366c8414aa187b208ec201407795321fcc1de845b01262a846cd90831cc205e403b81b2954309ac11c82350f9215a455081b3190a01de03b850a9543002c31c8e61096e43320abc1530b0617242668d8302ae254c2e287f31542003c85790c50f7216fc49a864703ee19fc3058970a1b342c486bccdb12d543163f990c493eb2b3c4fa8180a18b433c212845d08b624cc0498073218a00e486b84b50ece149440c50d78ec643565fb832aa18b24cc1228267126a25c44b790c512ed24ce49990d392ae400620b89349543054c2c185c9099a360c0ab81550b8a1fcc8008aa115321ee42df8acf0cde434631381aca00305540a987f32002204c865c07b001d4006844900107b2024414f5089a002075c0d44aa1899a360c3f98a99219e116c550800f099a024c8448071035200e4567817907fe12c42df850b0f861d3c86586c495432a8400750cf87b2100c1a4829e954300bc01b81a903662b3c0bc83ff0c7216fc28587c3219a09ac3a98aa0a19b1d3c36190cb8f1a1cc2864c35315ad431e3278cf6a18b182c853493388ee11e41af81f7126526ce3fa8b951ee626544d984111ac9430e8468fcf1d5a26fc63c89969f1f10446b3458392da160c4ba4b9f87be0a543f88417081e255c4b58b9f07363f8c7c7811f180e003a2c1c58307be0a543f8897d21860f7c14a87f1024e2d242d8800f0e16386a861c9730c9e31e476e896b0f522ef47f150bb8c9e33dc63c81051fc625aa76ec64f052a1fc454b8823084a1da41e887c515ad160e2c1896c9bef07d476e458392ea1b3c1d281370b0613442e485cf12fa251c4b989710c9e155485f8cf7098a236c47088dd110a37dc86181eb03fe42ec6a18c66a18719fc7f485fd11f137de3fe8d8b152e1c8421b8df70f6543060fb847f1fd21a041b28b5a9b8710dc6e150bf8c9e37ea85ec64f152e3b4c5e5867d0ffa1ffc262850f1b6142ee2aa81eb08e2384c54b8c8d198a16b63fe88e68b0716b42c190b992fa42de4bd8935216b1844859c41b175542c6216896a8b0716b42c1897d215f25ac8578934927324fc63c8938a15f10b466d45838b5a1fc41cd8947126a160c4ab8e9d882e0d7c5a94583967a25c43e6858317592cf64b7870103ee25f42b8860b1dbe19fc329909f167a25dc3e58e9d196d2cf63058b3d214e03940768249109d)) (q (ReplayFast.packedGroup 6 0xbc424c8849121e2114402874699a7192c66946698d2a1bbc36c44ed8d9a1b247b6866909d9445e3e586c8a22b049c3f98b410b6e1f1c0078f0304660f62889c79d0eba21126b9c7f3006e00bc27e85330d021a0c32385fb0b721f0c3dc85691ae609ac55d8185036135ce36185231ae5404636486c5091a128c7b6857901064042888c6ed0db21e9c34a8827085a1c3c4cb4e99884a28da034c1270fe613345a08b890b6e1f1c048808d040a3c0c0ad83d91d3201a2069c0d312f9443e48a8772a21b157405f85a8a217089436c510984b62a5416250df8c9e437a110c1d1044211a2883c40f1269441602b8e5506da0984881c2910589034e0698974a20311e423b80a306b6223a879cae91d61205e49c8816a1d7212c451828481a7034c4b650138b4a1ea43d6882720261b6272ac05701f224e40ac8817840a024a2c1c1f70c9e13042d58b970b4a3b4c3d4855d086e362c08b876b10fe3fa447c40d3902e160c87980d3020a049c4a1cca112f225bc72a897281a7205c06985831286174c87590e79782387c558c3df01f624e45478ab121ce117404950e787be24e453190fb040a439a70fce1f12f143d6650899921ea209c216898f1caa264a87ac7a91002169c4c950f38b9e25c255fc435014e37c455f8a3ca1e317144b950eb8c9e250c4b94e1f92de24d44b984c10dea07dc746876b0ede3b4c5cb8df71fd2387a6c1c5fb1461250e2e28970927301741078158902f24e44a185c91fa225cc3278817020a33da40bd0f501a6018c2e483df102e360c8758159040a083c87d83c914c243b638a82cca1d7018c1ef9091051a1c541658a8104b6430a6c1c06307be2a3c6c1909102b243a610290589b072a3c1468a6308ba43ca40bc3df14d6205a4a1c9390ae2034c1ef8583099a174c3f9812714d6250c32385bf1dc21f1c0078d831fa324d44bd841b0c162eaa6c1c0f921d1250e06983df0ae2174c3f9812714d624e42c184cd220242747e88d8321d6182430590ed1285360e1cf8d829fa3049c1ef90f121623f42880cb2f084a43fe5ca897a9fa32e545198942927324e40828fd10b92431c4b950fda18e270249ccfd10b9224e484ad09521df07dc49a509592e6193c84a493981a63f440318939084a10b44b583df079e2a6c6dc90fb041e056407c90ee9273034c7e8806307be24e40ac80f301f243f438a800f15160a341ab82cb04b642b423b50fd81a60f7c7e880631272056407c80f3151e2a6c87790f39736024a49cc93901a63f4403183df041e081487d83c91d721c548794eb9951e024a49ccfd10b92034c2c18eb9073643d44b9864f146624e287ac39d073e034c03183df21ea41440ac50f581a6018c1ef820f040a43ec38a90f4a1f72a1c1e750f587360f04879c469068a0b3275cc5c9099e018c1ef83d307aa0a341a7881712e6193c879815901be28cc49c845d0126291424687151d7143ce32781e3212b43d433f4817a12a205a7e8c5710ba6049c3f9858301a63f4487980df21fa0e6c85890faa1fb15c42c180d31fa20f7c87980df0ba6049c3f983d3084a43ee26690fb21ea15ea87dc5530f522fc42df50f38b06034c7e885710ba6049c3f984cd07be43cc3e3839f073a16fc32390f521d543e64128eb30ed6317a87bc7a7103a1b5a879c0d307be15c42e981270fe60f5414682730b0613346c18fd1001e015c0ac81e314be02544bc896f0dea43cc87ac60b126943ce33f86830c8e192c32985350b7e154c2bc84d30db21b6c34d88129fa315c42e9812707be3f44878c0f301f23a543f983d521df0a340074fd18ae2174c09384cd1fa243a41cf839d21db003c1ef805702b2078c107820501260a4480a83ce93332664648c801192143ae33f81e321cd3f4609387f307be43a43e3839f073a0e6c2df800f215a2b3c02b807b02b206c41028fd0a1d3049c3f983df07aa42546c1828d21cf056402b800ea1cb130485f50e38ed631a2870c67908f1437e6a38609219943563ac90d498e70e6c7f18c7307a543761cd840307a2436e1a48f14946f0e6c51b40d381a625b285cc67d193638460528bd681a7034c4ba4d5188ee11e41b2888e81a7034c85c80d30b060e9409b897d12f2251c4bd86f71aa225cc3278f73086e433c4b885cf12de13042d28b770b5615747088c7ea19f182411c4d5192f225ec3fa8eb3030e04dc3f981270b8a17244b884cd12de351c3048dbf17163b7c7bb90cd0c8e192c32985bf1dc221ac2a9800f10ee2dbc2bc801101de123c0618d51147943365ca84710cfd432e19f86da9c5739747158b5ca18b37c43d940d381a625b2841c883022d42066c586d10f6540ce10281a89fa3189c3374fcf8f96384e3aa881881a725d44be80d3024e04142c1897912e6193c2d58cf7098225c42e7896e81a7034c4ba4aa1813a223a51bca0d219d034e069897c82a72a8486740d38b060e9406981530f760e6c0b98a37215d2f064b98b9198f225aa51bc137146e18dc5d68b90946f174c51b84d1178210b47e789931322340c11c4153928e054c0698583026e384c2e7895312e6193c4a08437086a25e44b789351d1a13046fb81f70ed62e5c7dbc8591fd223b24a0c64f152e3b4c41487fd0ffe055c0fb89411d13130449d4e1392e2355662a8973215e42fc4bc8bf58c9e33dc1d28797084a08e45fa85fb1bd6) (q (ReplayFast.packedGroup 6 0x42744b989e112f5243e48787bb1b05160e27680690d9e034c3e6890f178113b6034858301f6052c36780d309da3a641cd87f3024e158c7f18c730b720a5c78a8bf489db251c2c1806901f603f407a814b047e25cc32787cd09da24d40fb8b5d08f2003c7c08956847f0e6c3f981270ac63f8c007823f157d3c1e34a8f389367129c38784f28b07052c034858301a60e6c6c189b31d3325cc4bd8935083627824d9c0d30736360c4b9864f12f627848458f728b07251c0a5839b01a6360c03483a5026e0c7c4b9864f1366350c6e189350b0643024d9c14b0736034c6c18069063e25cc32787cd09db24d40fb90731ae501a64d9806902962f0406981270fe637fc36784cd097e049c3f990af01f203cc0078d9907a60f544b58947069e09cc11f823316461bdc23489570db2081434a8161148225dc27384ec93673c1c0a580d3074a26cc74c897093670e6c36789b29e0f25c406986cf02963c1c1cd8069074a04dc4b989470c9e2b3485f8a33020a1e5c49a842501f203cc506800e9e0f0e6c4d9c7f3024e37fc6398fe307a61334006800b052e117404990491b790ef684690df077a26ca74cc13712e625ec8678f7280d3052c0698e990d9e034c4b58c79215e01a44b94e9992e20e6c6c189730c9e2b345198105126a057410280ae80d3049c0348d8302be382e02c8d98815f0e6c0af815d0e5202bc0494d838fe6049c0af815d015e297a0a5c14b12d9243e093890e84d71c3c792414b84d6052c6c1897112d603ec2168dafa1ae24d26c1c14b04d61b3c069897112d610b463c89730fe6049c2b1890f0b721f3451bc64721fd243e3f98a350ac613342dc85970b3217b4273866f03a6056a0a5c26b01a625c4487814b01f603f407a8935001e28dc62ad0b512f528de0fb87cd18aa25cc327867f0bf628dc6b9c4171adb20646aac75d12ad31563e6839b0fe6158c3e485b904822fd65678408921f251c1358971121e041409389730c9e169c2a987a9152e2fd44bd89e10836422c49a4bf592e6193c4b880d30f9a13bc2cb8d831269243e4a386f704d625c41cd80d3121e25ec5fa89730c9e278420d90cd171624d42fd903e97eb1b3c3f98a350ac612fc26685b90c8e2e5421283d904e61b6434a893d12ed243e4a3826b12e20e6c36780d317ea0c7c4878c5498a3105c5ae4bf58f9a1fcc7ff8a350ac61f2426685b90b2e16642f686330952003c355850a957f1f343e44a3783ee193c23f8dc308f21a047f489d5157d27863fa864f175618342ff8eb31d9a370c3b58a3d03fe11fc4a0c0a70d0124f63e78f0689df034c2778970921f2aac13586cf01a625cc327890f02a62f9c6f58d8313e624f2487c64f0d9e109422e8941152e3b4c41490490ffa1ffc0ab81e302b513a63f9806909d228da277c39b153a0c7a135c96d04d6052c06f80d309de251c4b58801085a2c8c63c882712ae25cc32387f30b721ee42a98b6f0af6340c4bd44ef928e09ac0a580df01a604dc48784ef126a25cc3058a330fe62af42bd490f8736052c06f86cf01a60e9409b80f901e6003c7bb895706be2ef4506890f084a25cc87289e0977b25ec5c58d46921f1fcc37b839b191a283454c8425171211f425f81eb03fe243c3d387a90ffa1b646628dae921f209c32390f90b72154c66248738bf63f3a135c26b12d916de2a987a917e216e20a9c39b02a513a622e845b01264124836426b84d6193c2aa8bbd04d604dc27484ef8c9e167c3678fd1215e28cc1cd8d55126113a6135864f0d9e0e9409b90bf19ee31e486f84e90f821ed44a3896b12f61e5c5fa823912ae17ec7e7881912ee1ccc4fd44e984d6437c63c864f19ee42fc36783a5026e251c4b5897b1d321e5a135c26b12e50ef6216899284d7034c3f98127128e1bdc135893503ee182c51986010d06191c2dc85b70aa612fc2bd857901ca03b42878b710db21b5413b876b13dd09ae0698127155e251c37b87f31ffe1b3c034826b012202340da820502b600ec02c800f09de21cc25f84e9121e0ef41ec827305661b6436d835706be1a543b4879d12ae1d644bb43bd801e2abc3f983bd08ba077c4b585b916461f0c4ab824305c2314403f9088921f1bdc122823305620ad41ec827b06ca0d7c212845d12ae25ac12f880112ee20944138a490ed6126462f48738fe63ffc093815b00b200ec2688b411c1616dc88a87b90aa615a45678f0320220f644bb82730d2a0acc36c836506ba21ca277c03b09a2049c3f986cf09de2d042db8647159e3c0c1ec82731e2a0acc205836506ba21cc888426b81a61b3c0348127155e251c37b87f31ffe2e2425f826b1ada083c049890f07b209cc14b86d9001e1a4c3d38695148225dc25586cd17c6445c399897b1716202a6b6c15b00be13bc82484e900b2003c14b83d9068a0d4c3ce88450eb620543ae8d6c84d7034c09389470dee1fcc5c486cf00d22abc7ff82452226056c0f1820f19a6024c196826b1ae625ac400842d16462094413847d08f2255c3b4876b06ae0d9484e8c5f0eba181c88cc79d0a661a0a6b9c0930fe6116c6b983d9052e003a135c4bf128e1bdc520870f0d2a1b543b5826aa22700ec277904909d20ac415a827306ae0d7c1ec895706a6444a557c7f30f8e0e6c2dc896b0c8e3242487c1e3084a29841a5845b08f242b4557909c84d709141358a4915b6) (ReplayFast.packedGroup 6 0x2664091811f020a03ec1ef8163041e024c1488eeb21ea3254861910906da0b14130800e933303ec1ef815f02ba24e402b8d9914bd19a61ef89730c9e25e44b8897b1836351c4b78dbf1716018c7758f770cd242440919047012519a61ef8a6b2122057a081c06901a61fcc08190b68297294473d40af92da052c057426f8c9e169c3d48edc84431c1c5328a768297034c03480b712e6193c0a5839b192225aa0a5c2950fe20f7c1ea8ed107a2047c0a5805700ba003c04986a92191052e1ef87f1052a3b4482940b7852a1fc41ef81271692418c5359045001d02be05b87cb0f9a1ed43dd806907be034c057897713c2049c55c83d5097e09cc33440af816e1ed403480d3020625cc32784cf0f9a1ed41ef8c79015e018c0a58105024633dc4c88eeb0442024a0a5c7b50f7641fc0b040af98f233ec32787cd0f760f7c0a589b9133226b487e8493020a2a646b480ae82971ed41ef87bb0f9a1bbc1378b93020a13041e9898f08ba116c0498e55015e01740798dbc82070f7c0a580f3194502de08180b70fe6133c03480d31526193c49a8d3703ee018c4e34a93952602da5bec0630e53129c38984f8820702dc5be81030fe62f0403480630f820f7c3948a99079a1c545e6cae90599040e3f9806907be040a5bec0b70fe6133c03483df01a62df40318bf512ee1c4c27c8a8119e52df605b87f300d20f7c4bc896f18e625ca57ec0fb16f91ca603483df01a608fa137ccf70b5613044d4423f8f822a640b0872920b102de03480d3047e018c13780b7099e25cc49a864f03ee271e34085330e2a13ea110c715171102de03483df04de049c069823f00c605841108273016e2ae425f86698cd225e2110cfe304420f3a137c069047e018c05b86af07be034c5fa8ca3138e03ec31b8e3b179a411c73b81630b2e2a3425484a101261f1c2b2800f05223bac5e3850b1e6629841a58353048a09bc39886ed0e663f5c71d49c787be018c5fa897312e2193c85d8cf7051a0a4408286bf9caa003a11fc0b700d20f7c06984cd1572040e4bc896f12e61bbc260864f172502de03480d3138e35c408184cf12ee018c1ef8713150213ec27c84ab001e366408f8161016e297a081c3df01a6052c4bb83df00c6049c0b086bf044229840818eb114a208fa35fc3df00c6049c0b083d3079e1f1c6cc82910b722bf475841038e260f7c031812702c20e6c5978a5f14c202dc75882cf09fa040c35f80d50f9135c603483df01a6133455c89731a6f193c70f49c780d2034c4e38c9512ed328e1ef8127029629ac8284c9587be018c5fa87131502003c07c8e7721e52fd608f80f302bd271e03483df01a6133455c8bf5137e271c4d58c738c9e306e37a84c117252fd6069806907be133455c8bc10e220f7c1cd8eeb1532024c574805d041e2a2c167816104ca047c0074b939f92404a5c4c54d09f52ae60938dfe955f106c6b8406992ea01a44b640779cbe0aca034c07700d22abc84e8c55213224d407d8970955f3154274890f81f624d2274cc55126a03e40798971001e3ddc5de406980d213a45e0406989d201dc034890f01f603f407a87cd12f20e6c49a800f12e607dc7c3864f0cfe10942fd8d7308f1243e274807700d2243c4f0d09512e1257e5198934921f25c407c80f312f225cc32787f1073642fc25f800f1f0e1aa414c84250dd61da441444e980ee01a43f984e901fa03d42b18d99001e2afc2dbc6a912f113a609387f300ee037c03480d309d225c485780f901e6003c4bc8e05084a25ac40088270c8e16e45ea855309de25ba274c971024e1fcc03480d30b6e25e427489348b6f0e6c09387f300ee037c03480d301f203cc0078a0d084a25e4487896f0b6e13be2be857b092617ec7e7897680ef251c03b90d900ee24d45e0807701a61fcc09384ef213a42644b885630b72191c4b58d3712f513be0698a9d12e2034c0938aaf00ee42bc09387f300d2034c4bc896b100210b4591882712ae191c2dc8bd50f72154c4b790ab12ee1d742498f1280ef01a403b81f701a63154277864f0cfe28cc2fd89710f9a35cc2cb8b5d0aca15be7b7895689df07dc4bc89730fe2049c274907512e113a6519860b0c8e16e45ea855312de15e424684931cde25da11cc56315bd01de49a80770c9e08e44bd87f521be3dcc7a88971084a10dc2748be71d8e41e2274c97b1716255c56a84e917550c7e04a8aba8473167c327839b00d2034c1d28137063e25e42778971159a255c082835f1572083c2b7815b08ee02ac0d985fb047115be107815b00be02ac4b781b30e0217ec65144ef80d2167c1cd831f12f2193c069856f020a33dc277456f95560bc41cd8a9912be02bc60d859f0ade2aec107815b00be325203bc0771269243e093839b15ba2f5456785839e06101203bc39b00d2034c4bc89730fe2049c7ff8d8300ee25ec3fa85831b86350c6b28ad5175625c42fd85ff0a32158c2cb8e2b1726255a2c1c39b210a2e2c60d800f00f641bc04984ed82e240ca274c5ff0a3238aa03bc39b15321fcc0938fff09d22a745c490850992024c107815b0156014c0d4800f159e38147bb85b90f7201da034c06912e9052e3f981271bfe360c0af8e0b099901a64b684ed00d2052c069858301fa243c5e0440f881e25aa487c7f3024e158c6cc8e0f07a5160e276806902961b3c0698583121e))))) (q (q (q (ReplayFast.packedGroup 6 0x24fc4a6c1ff06c611f240ec7fd103a3d82274c7c109d1250e25f86d88a3f147c01b84f8924309444f047298f561ebc1c8839317f6209435c871b1da913a61c687c717520eca1e5c4c917aa041458d43bd9dbe26b443583b31b2a1ec48524157928e0f2c1e6806907c605cc4b88729077a25cc274864f19ee3c340ab4729879a10cc1e58069026e250c490902d12de25cc4bb8d690c9e2a5c394894c93730cf41d84943886601a409b84d11b0633cc33489c0924310cc4b9896f0c9e21cc4a143cb928e271c1e68069079625c409b859f0cd210cc0b9892112f2132458d8105146e2f52490d02d12de25ec4dc8976879704dc2cf866912e20f2c3578bbd12f625e46a38b0d124242721e5c59f086604dc1e587ef0d4225bc3808b4a879710cc4a983ca938f271c4a34b9390fe04620a8c7cb02a1271e1e6859f086605cc09b8669138e25e43f784c9163604145ea8a750c8e1f0c563882917b20ec258dc7ef075e0ecc13987ab158e209432387691895160e5ea8a75159e1f1c2c149c7879a2c6c4b8859f086604dc81683cb17261edc3dc87ef12de40b421989c69a6f03e47ec4b93879a2c6c09b859f0cd225bc8168433026e2e4a58dc1370b3e19a43e58069163605444bc40b780b202da58dc96f163634b631c8fce96371f2c2cf84330e02426c1e5415189921fbc38286a117ea054249fcadb149212643a3cd2d0e8d24ee079826e8343209c41487a90ffa1ffc3b781a103d634da0b9c97512da251c0348dff0b8a173c0b9893b127e25a20abc64f0866055a49fc9730c9e10cc0fb815795d61ea43fe87ff0b4a055c414493b926e24c449f893b0866193c58d8c7793b23b4c54b8ac710521ff43ff8c77076137fe6ff89749c3f0d940f9847c9c230d7c20b84769bff37fc4b64943904e3cbc56388290cfa1ff43ff83b10a6a250a6ffcdff128d383e0f58fb29bff05cc85b81731bfd382e5d888249bff0f342198069026e37fc2cf85d309a233cc4b84dff879a10cc499813712e617244b8896f126a2cf438083ca879b01a44b4417392ea25b41e6806902e633c26cbc64f1b2d33c64b490f10c9e365c4bd4c7784f229440ff815682e70f3407d85c50ae218dc63b817319e208140b881ac98ef01a41e685c50b9e03ec6ff86370f9a25cc3278fcf1f1625dc57587a7175a31dc40c4e05806212e26ffc6370f9a260c38088191f9e2eb4399875b0e9626244ac850b049e3f5c57c43cd879a25d255cca4915710f364a383cd12d936f633f8e110cf909be1d1826e879b01a41e68d9b886625a2137c12104dd365e3fa8aea937318246b443cd92da0f344dc89710b92360e26886cf152625ca4dcc9b912e135263b48ffa937326e4651c70112dd26e603483cd12d2174c3f7813713721edc65187d116971abc5de896f12f60bc43fa8bff172a209432587690e3634bc29a848f0e062d2c26d4ca38f721edc3f781870f9625bc4e3c9771ad2181c2fe8ca304e609e46a486e30dce1da425f89c710513526367878d0dd612fc4e38aeb10521ff44724ca387620ebc56381050c8e35244e349b9879a26e40c38137177a25bc4bd82f10fea18245ff8b95104a35a4399864b0e3625dc6978703169e14346518a7e9ae30e8c1374d0383a211aa4dcc96f00d20f344b486cf030e04dc4dc8b9392ee2e4c4ab8d031ad3124c8538b390af2092412885591977214443d80ee93730f34736909a879b01a409b8cbb09a217241e68cf30e5226e269bc1ff10b237c4635867d1a1b143c2bc4cf38e522a4a1e6c3cd138132ee4a9806912d2174c2cf81370795328e13384b687970f2c4bc49ad9dbe35744358855135a22040008118992b0d7c7034c7382f243425fac6e70dc208cc6c24bcf814a223a5e0c27d0dee3cbc7d687a1179d250605189409727124c1278d61214e1ae430385fd0f4e1e844a188249573124c35e90a70d7214642fe87a70d2e1a643d088e7104a0cf4452828695631da413986e4952742fc54b84c50ffa1ffc85e88db0c0e23e253bc07b210d294657588290ffa314a4f0c49b0d71271e24984db09be19ec33b847d055a429a4d6c84b1b2a15641d980bf0af52666329864b09261ae485387a70d2e181c33c882511f211f46ad836510d525363d587fd0ffe181c41483b1128709e447247978f66207c36b47298c9e2a5c7698ac70f5228242d3879713090f3609b83cd0b92261c4a886698dee10cc1e543cd930625342198953079709f45048fad13ba0e4c563876f0ca6046443f88831b2a21bc1b28cd884df15ac83e423f9d8a00dc2cc406980d225f20cfcc6f1395040e046846881a707ac65d40b7895602be1338d0c80d325d44b6806901a602bc05b83df12e6040c082826e82070a543f883df20c616c41ea90451b2d02be05790b7015e040c03480d30cd21ed43df823f01f6165c2cc85fb0c4a067c02b80631d8a409c1e58105023e0f3487a800f04ba366a1e5cab121ce42743278bab1385067e3df87b501f6165c26783df17ea057c73b8163020a0f2c1e6819f181a43d43948f69001e4424861423f815e040c03483df01a608fc02e80631782250c0828a8f0126081422e815d14c6424211fc0af020625cc327823f020a33dc4b8423f815e040c334806907be034c11f8bc08cd302bc081806907be034c3348999020a048c4d6805d00c6024c77590f4935b) (ReplayFast.packedGroup 6 0x209a394c42508de3532334cdc51f3238b2034c06912f9160e6e28e5d1f3638b229bc0fd14a911ae0248e5080d301a44ba426f84b60a3c16442578d4640e2034c06912d9055e3e685651bcd02be42b88ba80d311ac034866900d202bc2358cf102ae25ec4b48d0312f610cc85a893501f61fd42b182a7083236fc5c5826f1eee003c008805704c201ec56f803912ee1234254896f0df62bac3258a9d104a1ebc1c883930e522b4412b86b488d701a40ab80af0a6e11ac4b484330b061d8e4ff89348b0702bc29b858288d71f342c18935081e105c4ab8d730c4618cc285875305c60df4193832304b609840078081023a11ac61545838f9a2bf431b8565103239b479e45378b0602bc2e2806912d225cc0fb85368b0724d405780fb0b8a01a44b489730c6e1f3429b8c7903c625ac40c8e6d0e9631cc28541119b4e37d2057c9710222055c034896d02aa25a4057858312e502be057896882ab2abc4bd40af977a0a9c09b897b126a18246a381551b7e1ec41c9893b1eee15e40078cbb091a015c0578976822325c4088896c879b1dac39343cb8dde2d7a1dbc6fb214d05562198583196a27846e68d69102d04461e6843302aa20140ab82a700d204dc2c1897302220bc41db85fb0c1637ac49a84b512ee0f2c1c88393071e2b1c4b586790ec611e40088ccb08450f2e4b9843307620ecc082887318d622144508a5102322fec0028001017e09542be849312de29dc323881d079529de414833d14ed2946044865314ed21ce3fe869715d62af43d943b785e210cc1538cb5076e25dc40b87ab0726209465d81f71359205e21989e1196a0ec46e681f708fa2d2c34143b7996a0bc421982a7096a24d40fb847d135a1a0c4128b4b076d160e219864f14a237e2088c43312ae25340ab81371b5e2d5c303887312ee377c1d883b30b0602fc2ac81110afa123440b89790e1a2dca40bc695050643122c1c1050b3e255c2198ab9215a160c4bc8281102e126c1298a489bbf10cc3d58ac721f2191c1e5c3cb12f12d5e2cf843312ae25346b48137196a37341c98cbb16ae25da6e6c3b11b9a0eca65dc7b1072215ec2bc849b19752d5e6d7859f086637bc4ab8157026e1f2c3898ddf157210345ab8fcf14f639b431386a30a15377e56083b316ae1ec46ef8578996b194c85049ad88fa1a0c19a89ac96970cc44d64ab988ee37141b1835b18160462528c4330c9e14dc70589d9217e20a40ff84c1067a294253bcc6b1172383c23e894106d127860ff847d077b029c341415592e225b41e68e2b079a10cc6ff82f102ae0a9c0aa893503ee182c519847d13c21a0a0aac5c912de167c1e684331bfe055c1538069026e12d44bb8493157209141de896b0ec6015c07c8a77029e05521dec6fb092610cc4008c3b19122bac4128225067a2b441de8c6918d6138c56988588ec73ddc5a5800e896b1d8c1318cb50c4e18e425a850a9bff0f346ff8e2b8ba613444b98e0b8866193c54990bf10522b1c36983b09bff0f342e48daf82ae36bc2cf8433054e04dc6ff895712de25dc2498ab90496094c40b8559017e15f26ffc13708660ebc1d987ab104a0cf456386530c960e443d7895712de25dc39486fb077a124c35a8ad10c0e0c1417e8e2c8e5325bc4bb86fb0e5136be2198daf1bdf255c6b489349b5f167c09b81871b5e21cc2198d5d1bde37341d887b107220e4c2bc857b0042205a6f7c1ff1dbe11f41b1895c9b9b37342bd87a917f62094441833d10dd373605f811910fe220c43b886f01de0cf40108e0a9b5f10cc2cf83af07661eac1c88ac7104a194c19e81371f9e17ec1de896e96af099412e896b1276003a0aac26100ae01ec01c815514ed205e42b88511096220c08c8089010e357475387fd18d512d63518a7a82ab055440b84b506da2d5a55cc6fb1571365e1318f009b070db47a34d6983ee105c23c415782ae25d263bc0f51cf5315637c84c11cb517ae2ad85ea97b33734413415782ae25b25eac40317b21022354c6a907422afa499c1f7108f106c23c466992d225ec6cb897282af055c4a345378c9e10cc57587ab0f521ff43ff83b113b216944148681067a1b4c0b9c77111ca247429b885882af0f340ab81370cd210cc4b9864f18ed055e4a3884702ae05cc0348932953b0ecc6e68b94926725a462a81370cd210cc2b1893512f625e43f789331f16340c5c58dbf172a24ec7bb86470ca6003c1e585b50b7200444b784bf020a2ddc1d783b307263942499c97b0fea03ec2b187cf15be165c2fd8bd5175636fc49d8f77001d211e423894688d7023c235484780d2055c0b9813712d210cc3348d69153a07dc23c87cd12f236bc4998d730c4618cc4234d69953a24d23a3c5130e8d19a62198bc10cd1340e3fa8433175643845754cf389561b32625cdf110492fee2aa855902312f660eb818097ab2e2c4064ba9874627f25a5c0f3074605d46dc840905c60b7468181a9035a01fc7c84b3d8e96316258dc3a302ea3c242854a3784fa1bdc36d8a13097e37ba49fc27d1825055e4b6806902ae07dc49f8949129e10cc305847d08f228cc341841713c3194c4d689c786620cd44e0cda3076126b605389e8927f055c62a817302ae0f3409b89710866061c4998a330c8e193c4b9866912f20f2c59e415782ae24d240ec6950dde192c52484930932207441290f90ed6)) (q (ReplayFast.packedGroup 6 0x251c034892903fa26544bd81a1048a10942168433086a10dc4b58969073610142018165067224d454c829b12ae001c09f81450076005453b85fb1f9e25dc1258c9f09de25bc50a809501260dd41a487150591001e40d846d034209144ca897b0476251c212842d12d610cc4b4806912520e6c2028165067224d414d8957159e07f466980e301d6108c2fd86070ae63f3c4bb824b1a96213c00383990b5a1eca211c0eb01c609144a38425085a25ac21989690536255c1cd840502f2100c21a81fd103619fc341864f0b3a25cc4b78edf18d231fc38c884f0c72092c67d429b873610145f3829a867307f4074860b0326293c00e8a76853705e455d903b0a1508ee236881b00d224a40fe899512f60684122823b157a24d414d847d13ea2b841ab82ad06ca255c4b4875d028a050c19580e300ea0ce455d8873191225aa14dc81b08da26544bd8069125207f411d8935054e0fa455e81a1085a10d421b89ad0536038c0828f23028631fc43582ad109e230423f8247084520760fe8479103a27d60fe8a0105f211f230dc61b13ea1a0a40ec1fd08fa05145698b3f0c16181c39488270ca6207259fcb6d0c3529de0fe8c6a935b07f455e8437086a10cc2168b31167e31740a28c7f10d60ab446b8881118211fc5a5824f0492108c3058a76932b206c23680690fea182449481fd132a26b4625499597da11b440d8069100a06841228425085a10cc4b5896907d22abc5de899512692fb6236881b00d224a40fe86090fea20140d0824517562b9c5578bbd1b7e106449a8d7712e62fb4625cc4b0c352fb67bb8733084a10cc4b4839b0fe60f4c5f6812b17ee3d4c0074c59806212da4cac39b17ce399c4ca4c4b8c121fd40fe882715ce20946ea89e10d061c6c1ae851318bd068640d846d0ae20682570c36506ba2b8255ec0eb15792eb616e8f5c971b099c86a4b3b8ad604ac2dc41a183422112571c04b0e020ad24d6c4191401186e65a89ac8b03186c5b64575828a15d42c04ae19a322a4c3d58ea69527365468c4a0d8fe60f624fac7a91a1a1ca240ec72919ae27a23adc70f0f391ca640087fd0ffe108c374c8c911d912d613b8e40834325d467881a103fa12d449a80e90aef182c52781450aeb005c63544b592ea33c40d0894703fa01a425a896f0e2a15d42128433085a10dc21a896912d60e6c6dc8403080a2b3c0bc859d0bf63f3c4bb857712e61754098864f217e283434084bf001e14cc02d84fa8aef17ec1cd8a9912de251c3f986e915c225e45248577093604fc0a28105142a0f6404a8a868dd318e43a588188b3b0e6c54c8ae90e2a19fc341864f0a6625cc2ce86390a162b843ad879d069a1e222cec74b0b3915d64a3896f0e2a25d4402847908fa15d42fd8fcf12ee20744bc8a9312e61ca43748999975a42b2394c7b70e523524607481d88f2334c56d881d06021a04414871b0e8d1ba638a8ccb103239b45d689790e961e2c28586e9181e05e46db87c5081115d64ba847d06ae11e44a38715100a32d433f86830c8e193c29989730aea25dc40e89791cd61ca431c896b100210344d646398c7227d2394c4c90fde1edc3dc8ae10dce2acc4b482731f4518e63138fee8aeb1c543e587551f9e1e7431c86270ed2142c4128ae30f522e3225ac97503fa12d42128433085a10d44b4896b0aea0e6c4ba867f0d060edc63489770e321f2c7e78e6d1ff912d64ba81fd08fa12d42bac5fb1f9e25dc24986fb0d722cec34c869701d6038c63644b586ae25d465a8683076e3b7c299853512ee33e438884b50f3a255c3b4835b1895068667889750476068214dc425086610b44b4896b07360f3c506840307a60d24745423b83fa03a43058c751afe07b47e68a33027e160462b8cb50d06154c4b7909f12e6191c082850f11ae23744408ab31a3e130c08d8c6312f1068603482a707d233c44ba88050aea1edc3dd87b50f9625dc7c5823b0c0e068430381fd19a610942198437086a25a439483d31c52041451e8b3f0d2e3ee20d0cdd5133206841ae836512de2a4c4bc89730e12303c3b48df3104908ee62b83b712de07f433f864f12e61a0c2998935054e0ce42128433085a25a44b58bed0e5243741e88403080a36e45ae8e6b04760a6c0bc8957001e024c2858c5906322d5a2bac97519e207f403482a707d215d42fd82a707d2353423e8425086610b44b4896b0736100c2028bad10323bec3a58db69a9b0d7c6b6457598ae07f433f864f12e624d41538339084a10cc216896912d61fcc1cd840507a639b486e8179020a142c0a18e6b009625ba19cc1fd0cfe193c3418533196a334c40284791baa27841ab835f06ba427c4ab886f10d622043ae888b118a05a42118801104a1da43ce857502360e3c19c45758dda07f459f81431c82012c2ba8d03948225ba678c0691251332e5c08ada9333124c4cc86b90f4e209a0d0c81d034123ce42c8c5f11e640a265dc33b0dad329e3b4879c98d7160434181450142333426c853b00a221844794c0b9cba3e6a5afce5f02852d5e55d838314212d2e64e80050236193c5228fe9093d2bf6139803b05912af601f814495731d4c1718322953b189c7ab4a77996a327c2bd4a518d461b124ffc6390ecf1d9c40c49ad935a2092439c873152e209408d8335181521ce30387fd1be231ac19a8885194e20a240bc7ff0c96) (q (ReplayFast.packedGroup 6 0x8ec0c08947086a10dc219835f175611fc3018aa115aa2f3c4b787011bf213841598d0911521304144423b925624a411d840a88473ddc4ac41bd8fea1f5449586750379102e3ea8bab0bf62e5423c864703c622d211dcaaf216208ec5e4892916aa24aa11dc92b0cea08bc216896b086624a4495818112d21f5472e87f51756184c30185fb155e10d421b84250cea0e6c4a3823b06be2d74658897315421bdc09387f3170508ee3ea8435086e19d44a3893506be2d741098aa1116a191c6fd8823212e1b4c37b82b2830325ec11d8181054e24ac33a82038fea2abc101423b92f606044958675045f1fd43ea8aaf08ee11e41b1835b1936223a0c0c155125224ac212842d086608ec117818112fe256c1ef8759150a1b7414dc0571b3106064958929085a10cc11d822f084a0554388881b053625643ac826306fa2f8c0c08aaf126e399c195807b096d06061be87590e2217442a480630f3a108c52983510dbe28641528789099e282c00683a11eee1424321840b116a198c0c0429b884a15cc1cd842507be08a435787d51756180c3098ad50e661b7414d89268dbb0f7c3888263150a3c0402e8bc6853725744b28d2f0e3a1b7211dc4250faa262c4cd839b07be2cbc2b98229138626bc14d89cc845f10b44b58433125224ac4b48425054e0e6c1ef8b2f0ae608a421a84331756180c56a87d512e625bc4bc8df90dba08ec454822f05093b7665388229c17128c70542038faa080a763c7150f3905560aa89709a533c447944c6f92f213244b94b4385e22e2a4b0c37d12ad224620d897a903b180c69441559d8a05521bacb4305fa31ba101c82508ee11e419a80a319360da4448820282ab05544948375125619d44bd881d0fea1f540de896086eb0dd4762c83d12550dd6494892b06ea17ec4bd8bab103b20745c5492b8faa206c2368069000e24aa755ca7312f515ce1cd857286eb25dc4b88eab085a24a44b5897b0fea0dd45aa4cb191f232c484b4b5592ae24d41098f7716a93aae756897a9d33184c6974e8b88b627926f0c64f1bc139ee250850a9cb71dac41244f99fd23aac3404065894e13e427980b300ca00a40138d909c371aa470d4e498c8e13a2720c04709c138ee39584089c57188c2854e1b957e0e8c0074e0b8eae1b32702cad5175614642ee90409bff17fc6fcc7410e7223b26f9c07f0e5137be0a1847d021a0d741b28deb90d223bc29e4de984e60eba6f3c7570d85378e38d869b0da937560878dd481c71f840714dcd9b9a165a5ecc80117b22b026efcb9f0b2937567248b668b5b10941e981050b5937367fb8ef29b5f208436b4dab8ab6169a6d3c73b1c41368e2ee855b0b49367635984de9a03150c3af8d009a0f125c26f4ab1821e341c55883ae9b031a8c7a44d7f973e12e429383248a6f129c3898a6d0a6e36426b9c7131501354607e901c9a9b12cc6a641f386ca07ca6a6c0fd0b2935263508703169e1b0c5de8d1f806e003a2b9c5d107be018c59782290ae51b7621284c1175e0ce408288210dba0f3a428c851210511ae021846a9a2f018c02b8ec49a1b14646c0492f8e761ad23f8c9c3024e24ba397c7f1052a0f62120c72f04821ab2683c7e11b462d9a67cc12b1ae106e60dc8c9b0f560eca0e1c1c3037e2b1c1d94b3f8e0e2cfa605c35b18150c662828318946f1f9451b4ca98f9e32a2678c7f11c3524fe3f8893e8de71f943794cd78fda413251dc7f114752dce3868b72989b1fcc6264c358f9630d2593c7cf164d302e20c8c0a8b0710642c14319811a0c622c0c7f50b012f063ef8bc099970e747994c558fc63152654c7f12069327e2b18de8927f1c1c832479f8f3e43da379c6f3127d325e3ef90be99271f2c84d43d78fe20f5a51dc39d14752dce2e48b7282df0e7c0b743398fc60ce263ac5cf1bc531b63f18b6498d7170c6ce45858f9e1612631c41b200931361ee905c940b1c0c5024c4b8e06400a61ac627192d2c9e3528b2696771fcc59d42578f96095a5f6c39b21092a463f68a90977b1fc482749678d5e259a5cfc5291c090d261a48fca96ab424431c4b4b973e25e259fc6a114f915fe3d6857e961f3f942854ae18f9631ec40c401d803a01b2567c12d012507ce0f9847e93d736541d9429b85363f7c11d49618fea2094003867512c211dc19a8c3492c32eac30186130fea2e54412847708f2195c19a8c0b13d5249e4938b2f12c12a666568ca9147929de3f889788b031ff43ff87a90b0106f60de88269437286c31c4a4b91f2228a50dc62f0a152856309873b101127f63f98b0e93eb003c48189fc935b188479449959e5201fc285487380a602ea436cd251a8621ac4368227045a0ac240ec41b1b7e24d47bb8213212218e4310862f0c0e142c00782e300f63d740d4817117ed1d760f38d168e5327940d746399eee06cc0d6807b1a0d186e02582b28c0f18843178b1a837b350c23c81bd1aa116b6238814282df04a40b780dc83ab1c5457481d5012516763f78c4c8ae7133c21144ef80ba058a211c71514950dd620d8a1a867315547ed429b98361bd426088211bd908ee60d86f50982208436d42298fe22d520d0c027006a36aa003c00712e9038e61d8c931049001e40d846d00d206844ca89290476001c0fe847913ea207407480e301d6186c7ee86070ae6089c11487290f65001e40d846d0476) (ReplayFast.packedGroup 6 0x202a205c837081625d2252c45f07a1102e5008087800e021c4be439987d20f4a1c1c83512e90cd63738978862b155c2bd4087810e08ee419897a810f001c4be883712ea3e3c41b897504760e94402842512d6021c1cd841b17163064202893517ce2aec7bb817902ea142c1c1800f0617151c3af831914210ab60dd8ce0804f201420d8dbf1716306449a839b15562aec5f38f7700ea36e47a289e50a16003c31785450c7200d40138531062a02ea11dc805084a08ec2378471083636fc5c5893512d23ddc6dc800f106e25d43048e4b0d06191c29982ad0ae204dc3f587e912e617542678979021e2f2c7228143091a40844b742ad971601ec418878b0ef61e444bc8fab0656251c1228a2e847720dc4b4842f086208ec4ba42898de625da043c1fd19d60ccc04381c91c95021e30480070896021c467423b83fa18243418ceb1e3e20345d980a70fee38f2118c7d91bf5079e309814080370c34185801b00d506863968db682831d04408413d8e762042043cf1f101a20445d987f70a2e214a003c7d5010e001c23b84790146079c09e8288800f42c411d897b010e1f54003847903ce11dc051813d8fea2eac56a88250c06184c19a8d3e800f0a245578437086a0a240438bab0c0617ec56a83eb055a05040f181f9000e0e6442c8df8800f07e421b84350512021c5d586130c061f5456a87f5000e19d451e886f01163a1438e871b120e208c6608555148a1ecc09e894682830a241568087175617ec21984250faa001c0a0823101be25a449a895707363d140d0807f17ce142a156c435086e021c5d586030c260ab472e840b03f228f2205c0871756184c3018c0b08fd0ab604387d515aa1ccc5d586130c061fd421a8437000e0ab40fc8a3d0e36255c25289348733037c1cac935063b18e44ab42ad810e1f5456a8733000e11fc118835701be24d44ab8f771f561b940074141886a10dc11d808708fe2d741b18955175635bc56a413d886a1d7446b813d162a050400b849e827b10d43ae88d7086e10cc09e810910da0e643808003093d0aae6a586b88463021c5d586130faa2b5423f8145013e10d421b80070cea16044f48c7f157a2cc415682ab11ae35f451e8e850e3a1c7c64e849f105608c2169c39505a62b2215ecb4712d50a2e1458242825320746a586b91c8e1ad2043c7d5000e021c41e8890810f1f5400381290476021c18e87d5000e15c44a38b8b0fa21f544bd89350fea0af4399874d0ebe202428585fb063e3ca43238b9515d610944b4839b1e890c7e0bc8f77063d0af67bb87f506fa1f5425287691f56003c1d181750c0e1b9429480df01a2191c8218b9515d610942058969181a0af41ec45299eee0df400786e501aa3ca458d8d010a863b1c25d44a59eee0df43ea882510461094219864712d20e6c5f38f450a1618bc6808e6700fe00dc193800f05ba05d44f28528810f1f540038087025320f484e40878faa001c41e897b17160c742b887d10faa0a9c0038977126a3ddc043896f02520914136803300f60684310862f0a160b8c7f68f5d12f20d5c1c18b07157625a20d0c639036208244f2817917ee2eb2094cf7708da04dc15383e90faa001c0d08425086625a41cd8be71e8a142c3178d010ebe2c7c252837117ee003c0948c2c83433ddc3fa87d5000e2e5432381a10e661d343af88090a1617ec0bc8f29063f1f0c3e387bf13ea3d14204807b06961ca20d0c7d50fea20943b48b950c8e3ddc00381a112f20c7c06f86e5001e01ec195837117ee27947aa41a18a923ddc3848fed0f3a0dc45fb89e502e214a4007807b035e06a434581a08a53181c37281af01aa265218fc7d50fea20945ca8eb30ed61b72043c7d50fea0c744bb8a15054e3e2c00386750926012c40e84e3010e10cc21b843512d20c7c6f540878faa1fd45ca882515a223e447889050a7a021c0fc8def0cb10c763ea8007103615c4236823b213a2e2c448831d045e251c131852912690c763ea823b17161d6484e8007103611b414487f5126a3ddc18e852912de15cc38189791d66190c5ca88250ed61b7406f86e5001e01ec5c68171041206a2372c3a302ea181c31c821715051b763ea80070cea337c656886f1532241c3098b511981190e2198b5712d115ce02587010eb21f545f18f01091a138c26f8533097e15cc41287690f3a0d5c15982730da616b637289788ae711b409b82a707d210cc4b4839b0b5914a67bb87590e1e2f8c25584a3001e2c6c1d181750c0e3d142b68b571a510c7611d8b8b213a0a2449a8f770faa1fd42368137054e0fa43ac8007048a099c00781750c0e0c7429488250ed215cc4b7870100962b8c158836508ea2af40a2814301be311c31c8db91d1625a22b9c5490eb514a60ba83a3084a102c20380df062e3b6a18ec31d06e21ca2205c425086611c4606896919da04fa144c97b04771f5441e8006845f251c5c587110eb2098c1be832b17c6080e2948c58837b376436241819d8a25ec5578181037a08bc494892b175617ec5aa90b0830308bc0c0892902aa24ac33a8931128a084c5d582030bf610942168433129625247bb839b17ce3d142858d010a5212c400780f3036508be557892b0cea08bc4958929030208ec4a3835f0cea10942198437086a42c4144897312d22d74550839b024e1fcc4b783d90e022da2144c92b0cea)))) (q (q (ReplayFast.packedGroup 6 0x25e2576caed12f129d657b8978941729d44bc4293852625e236fc6df12f10a3e147897885330a644bc44c9899225e23bec77d12f11e063c089788eeb1dd44bc47838f0625e214ac29512f11fa63f489788fdf1fbc4bc470b8e1625e2383c70712f11c3638689788e2f1b3c38b47058e0a25e2384c70912f1278e3678a0a85471b3c151429f8d9e0a7a152c6cf05491bae37589788dc71b8c4bc46e18dc225e2356c6cf0d591a9e35389788d431a844bc44cf8d9e133a3c4c6cf0f110a8636782a0899b1b3c266470393c625e2301c70312f10c56301831498070abc04f82b0960b012c60148eb80962b8c58288eb05612d7e0fd8b5e985b2b6c01186b4982f1b4c1da4bf983f61a0a0c0c00703011e563cc87950d892f2604e84e0977711341cd8402829f417c0a78a6696fb173c5be4bad80c60f841674b898b922eea5c1c7cd10312dfe02b8eae83370a340cd4b6d8ac617142cb4a238f9a288a5b4c70f15692d863fc85ff101100a601480ba947f200451f491d8ee22474325865302e62394306868303f621625abc73315cd2d5672e8cb0965b185420a8baa91d70cc462048358c161f6c0748145027e293c6468b6d0cfe20d426c80a10216005c287849f11a623ac43488490cb6110c69348358c162d822f1c835126506de37e8ac483171fec2088427071e1f6c1d983f5036e11e4405880d018e178c0c58d0c963f10f43f0838f0fea30ec13a83fb104a1c9416b88ab122a1dc2583cf6d1a252b264068dff10152b1639e824f16112af6180830515c52abe0fd80450d06029c15a4a718e021f6413e84c118aa1c7c5cb86db0ca21ebc34e869b0f420ed419f811314e12a863508b2c8297018c2e283df0fe6049c535814b02bd2a6e3898cf2953309947734a938e1640dc1144a7d8ad604842dd4a7196ee28f443585351096010c2704a518aba156c6cf8ed5125d291600c80bf109d04661da83b1038a0462517c71114f9286e3da8b7e9433051c0688dac942325ec20a893493e31f644b949e7887a2f624f2c8011a69276e3fd87b2939b011c72949ad81d6311230dc6f90c35266e460841e932b1fdc39a880892cb10b420889638fea1f545ca88251c0a11da252c7ed09492576405880d0a32378c697495b8f76113c787495990221834473494b83ee29c24a2c7ed07a22e6c233492b81d23412493c2e9080523a63f4900c919f169c2d2811518cd22d64118829066637c237fc6ff1b0d223e146910890db04fc0a1801301e2031442bc0c30f65112e0fe867f039221bc467890710aa21e442f88dd10d61a0c41a80070cb61f6442b84110896043c09f81430026365407883b50aba276c26b84c504fa014242bc811101a20f628987f7147920d60fe841b0c2233ac19986051022203470a86830a261fdc0e480a7147920ae3fa841b03e618146d3880a8f0f0a4c3c3481d884e34e23bdce851cba258a1f9c80d10221fec72c42f58ff6202c1f981b708ee0cbc17a89e88ebb17147b5475b88e22f5a394c70f171101a610e905f00d11c7e3ec84c10dea1b6238ec1bb202d146e28d830c8dcf145435a46e59e9e1dca36ecc6f12dd1b062188d0a8ccb10bc1ad8e068cbf001c4b84607808e02a22bac5650a1515162cc90570b2d13ae3a88a5088170e7c5fc437b8e2a098c2538be286d3409c6f3430b852a40f20cdc25d058d009e47387f91c65001e003802712f902c632688f8804f20cc013897b0816106c49a40278816009c84e4087898e3672013c40b0ae20c2c5c587d11eee009c4ba8087128e13ac22f8a9b158a36e45c6800e810f066c013c97b08162e2c7bb830b0ae21f443dc87bb010e009c1b4860706f6003c4a3807b0a8a099c332840306420ca455280b10d8200e21b4c65f13590c7e17c83010d6d0c2e2058b8b1eee0c7c4ba8369128e13ac1cd8aab08be306454d8be7012636e47a28bf7001e0c2c28544eb810e07f44bd8609026e25a43ed8f71195e2af4341835d1bb62a4c2bc88f110d6143c29d804b11d10da618f819b92ea25ec2058b8b1eee021c2b8846d026e0da46dc819b001e0e343e087c707360f944b487db16ce0ec41d98f711c9a25cc139810506ae191c27485bf1d7e13ac2ec4369854e25ec0fe840b17163ddc178808708da04dc230845f154a0f944b480951ee215d406f80eb06d2041408789731ae2003c75e8c070e160a921b4c7db075e27ac19888b306d115d63048574863f25ec2058b8b1eee021c18f8607001e00441bd8947004e25a43ed8caf1a320e34205831f1eee181c00780270a8a19944b487db00f600440438403081211842318aa513ca025431c8d190bf61eac404873317ee279a332c2dd05c6279450d45458022037c01a8544804f117c0134545810e25a43ed8cdf1a32376c1c983910af6331442b85fb0c0623b438c8d010a150dee7bb8607001e01ec1308d8313ca0dec5528abb0126066c4b4866502e20e343ed89f103c10dee130807b06f6284460b8c370e5615142854659836202b40d645238aa61f220cdcf771b72100c7a28405001e0b74171850b02e201ec049837b1f56148c2938c1703360152321ce0d0d6d181e0ba86071b722c6c2308df2863f197c310831f1e51015602a82610071102e003840b12f9175667d897a8b0316fc77c84cc8ae71f9c6ea453d80c213da294cf1f0f4e1a5434d880d1d32) (ReplayFast.packedGroup 6 0x316e1288c5a8dbf1b7c3ce4f4780c626c2779c71314d92f162838ef295a31fcc50b8bc51ddd0ce6260869509260ce45d78c6d0daa2b2c0e3833d15a21b9227ec7150a9213f279ccb89024e01a452f4f3380d2024a797c70b052a3202795c33d0dc93c9647c910e9e2b047c079893902de024a110c93f023e08826ebc6f51bad3c4e10b80929e2310a451e4f0f94d2100a786c42d1ad128c63238a310cc13c0e32788ce9df3094c24b86b89de7142431e4eed8fde13245df4b4588362d12773c7d517291a2e34581629dc7152427d4d8984fa012c37c861b188609341ac8d889ae3023c2a842f59ae211e405182f480c30184164482d905a1e7232cc1790cb13b6e35087751b022b943a48731195a39ac11a8d1e9d8f1a843e784a713a61914572850a843f049c1ee821f02c225fc02f8a17166d3b162fa866e9d171f3c6c0902e93a7159430f89d29c9f129c7f98ae51d1534662b187ef099234643848e4e9d5f237c4834ea5990a3a86696850a98371fbc2b18c1a9d332f4424e452385c21d4c19144bd891a12f42bc87cb0a45235646a849c9d1718a430f850a9ceb06044b84e6f92e2251c0c08263215939ae004800d04d139a668082951692132a733c6471dc225a2428ca171e6106fe0df88509cb31ebc1d586d889eb152c27a45f38be61f222fbc5f70f91394e3048c109c9f15242e5865d0992321c73d84f28223158c0884e4d8e0a1a8455a4c1b899234625ecc1570b2e19bc31542f588220bd241ac1f110692c163f08bd8919f1f7460d475b8fce233a0ddc1bb0eb506e60dd81b88df31be458243698a0a0da20e1c7e103852cae1f08b2a8e070f8438145378b9e14da722c7e31fb536b638a8e44976b07445da44ef87c213ba6a8c5c91b5927963f089e4947f1f8451f49b58c4a423a034c08f00d116f638885bc92eb173c6a848458c5626d233ac6751089174e33a85d28bb319d42ec46418cea190231ec6750c7918ee33a863a8baf19d42eb45518cea1542337c6750cdd19b633a866c8ce319d4338466b8cea19aa31fc6750c7d1a463488974843b08744ba4209841225d2106c20d12e9197632e89748c4318844ba461f8c3e25d210fc21f12e917062e089748d1f1a3c4ba45c78b8e25d22e8c5d112e91a3634689748a9f153c4ba454b8a9625d22a4c54912e9198e33189748d131a244ba46878d0e25d2330c66112e91a1634289748a87150c4ba46298c5225d2317c62f12e920de41b89748c5b18b44ba4213842625d210bc21712e918c631889748d171a2c4ba45cd8b9a25d2315c62b12e920ee41d8974843308644ba45cb8b9625d26e9c52b1ba51d863e587611881392e3f784c90669391e3e78263154134863808d209c8b0e1c5c74e319cea183471849599d0a256271ec5350c1a1a0a303c5390c0d38e61568ea49c67208433f4e1b975617fc3068dc31815038e21e80e29c1b129c2e78a549c0b1ed471c4dff897e0cd26b8c4111fc12cae82f82911656299a381cd710e052ed60e68bb48cb3196454181ac9bf71c547504df3873e3f0a194c2e30ea20ca2592ca771df9011659282b3008a2152596c7690dd52c4e3898b1293b70e3c4ed44ef843613ba1a1c343201d079e3fa838f082610f45968ac115aa3c7c0f38d229bdf086c623430b87be0c2c67880630995379e14a83db070e2e6c50b8a929bc71f3c38887490d46308c6c086c30ace097468f4dd9867e1dca6eac2e7012514de25387cf0a6e2df412e8265099e003c2b180f50b313646352800e971f0f845c745858f9e129c6c885850b35373e35087c89b5b132453e4da78eaa2d3a6d0c70b0b59367e2e18a0a9b3b01740b04d87a0be05826bec5b714ee0e743e4414b8296133471a4d7b94d210126b8ca9300ba285a6b7c3e10907120c52c8d4982460f3a6a0c3df045134fe0878ac097870a645ce8bc307a10a2e1d082e5051534e615882f905652f5600682df1eee2f5269ac64f0cea37840878443088a16ac2d38b5f18ce154c26885d70b2534a653b83d89a4f158c3f787c899a31844408497f9b32049c1ee8e9a926f130c668442392fe108c49b4d1d8ca6326c33f4d198b8616d2032c5c300c92d063f98b41024e171c795453d8e2a153429e49798e1629dc14a83348d9f393c2dd42418d9e09023c3c78712f12a86550897895272a4c4bc48e991d225e22c0c6cf0b010c2e18589789a1b386c4bc40e381c625e2579caf312f12ac655889788e5f1cbc4bc459d8b3a25e2685cd4912f134167718978845308a44bc4d019b9e25e259fcb3f12f109be13789788d531aa44bc4cfb8d9e4372110c22112f1054e367815297eb2fd44bc415182a225e2649cc9312f131ae635897897db2fb44bc45b18b6225e21ebc3d712f128ee51d897895ff2bfc4bc4cf3a06e25e2502ca0512f133c68298978939f1b3c4e74ceda0c625e252eca5d12f129fe53f8978995332a44bc4bbd977a25e25b9cb7312f133866788978927f24fc4bc4ad795ae25e2662c6cf1f09330636790da9897312c4bc4cb19dda25e2656cfed12f12ace5598978993b3df44bc4add95ba25e2619cc3312f1303e6078978961b2c344bc4c879cd625e2640ce6912f12d3e5a7897898b339bc4bc4c55990225e2623cda112f131166bd89789883321c4bc4c379a3a25e25cecd4112f12bde5ce897892a71b3c4a946c78d8e)) (q (ReplayFast.packedGroup 6 0x5343f842b7898225ba0cfc02d07be0adc0cf81270fe62d241678a6b1abd067e0cf87d10792047c277419f856e0f7c4ba8a59059a1c541ef802d04ba0f5c41c848310861f441e48105048a25cc4368f03033d21b686389b08fa30adc24185711b5a174c42146ada18e25f2277c00f056e120c1eb87d7005a0f7c0198973059e04140918bb914b243b44b742b7890615c401683d705220a3415b811f0246049c68f8093099e1ab40168291056e0a3408f8d5f09dd1ab63e88842856f120c16786ad056d1f4629e85d28d5b0a34848844d12d6210c41f8a111ace25ea15bc02d0522417c1ef82b70915120e3e88971090600b41eb83df029621b43568033059e04140918a59059a09cc4b982bb12dd120e01683df0466120c545497588ae3522356c6ad001d21b61eb814b099e1ab452d905f07be173c4718e79001e296454547d18e2a1f421e4c3df07911f464b887d1108320e44be47d187ae133471a896f12e6210c1eb83df1e051e5e6a78f2b1bd91ab608f80f5059d116663885cc8793299c6c342cf87be299c82f8158857f00b41ef82b900ba285c1e7429b8e2225da06ac0630ba20582016c29b005a0f24148905f08b2035415f82cf138911661ef81271b3a2b42167c3df19ae11641c2848a857f035401683c90522417c14d83df057e1ab41ef8aa91e8e058215fc0d507ae1f5c01683c9052213bc82f828d04e60a6c1ef84d10dea0aec0828aa902c23a6c02e82bf001e285c5e380f5137a30fc19c89ca8577130437a87d71a9d03561eb87d7005a0f2414884ef04e60f7c3e882bb020a048c0a48a59059e1bb406a854b8982353a06ac3c905220aec01684ef023e0a3400780fd005a0f2414884ef057605241ef812314b20b3c376905f01260f5c3e8828d04e603546fd89a881ab047c08287d701be04dc6a78acd218e2d4432388410bf61a442a5800f0f2e03e406a42bb87920a4482f83df005a058415d87f180ba285c24547d1805a0f24148905f05360f7c3e8816100ba2b444b947d187920a4482f83df0d5b048c1e38a59091513be82f83df09de2bc40ae43c987be35bc162805d142e2cac245414f8c8e3b82016c02d1085035674b8e88805b1fc41eb814f05360f7c1c38077107220fc50b845700ba0b14167828d078e0f24388879902b22edc0168a47099a174c3e8800f01aa3b845a085090d5a17ca3f8c3df070e37ea336c5ed0cd91e5e08287d70fe226bc260871f0f5a16a214dc3df05360e1c1628b2b0782122a390c61518211c0e6cc8c4687af0f5c38145858e26161237fc5170a26136a31cc21d041a024a2f5c0f31b722a942308463041e0efa147c5b7051e392a2d0c7cd0f960552262c4ef14d108c63fe8d78831310cc4b1417382fa101a08ac6a10b5a1b848078f0080ef0f842d2404d898a25ec08a896f0fb61fd46c5804d088a110c0b981890c1225c430685ff0bf624d43b4843d12d610cc212864f00ee1a04299853919ca28f443b88c10e421dac38d880b083e08c4494810f10d908c638c896d042203ec5be81b3035a251c0bc81710e023584285837712ee14bc301879c80ef13144bd811512de1f6c3fa8d8b009a11142218173031218244b8860d0bfe17ec49a87690c9e0ea4219896d087a25ac21281e30462397c7b081fb125203ec5be8639128e255c7b38701187a01dc4bb86030f2d08c63b483a90fea110c222843d086633945eb8a3d1182043c390876b0e360ed44058797083e1c2c30189470dfe25da0c4c04d08861114219864f0fb62b9c33f89d70cfa1c6c5eb8535021e36ac51e41738fea193c3088a0f1d1e37dc573867d03121c6c29a85eb14790456262897b09a208c44b8811512ee1fd40268443088a193c3ed8d8b182e17ec30885ff0c1a24d40b9844312ea23920b9c7db0c9e01341d481730dde16841d686d30b5525d621e896b0ed20ea438c876b0e121e5c1da810f125225d474f80fb1cf6240c32c4c17932a2b9c4eb873b11e508c63fa804d0886111432787db0aaa18241d48c97210208c44eb8c6696fb29342d2c3870915045635784d1098a25ec2b881150d421c145be8ab50bf62d5a08ac4c512f61fd4026864f0b3e1f6c26785a5022a043c1d485ab182e362a2d2c04d0c9e1f6c2d24b7d894e1f3c262897b0b3e1f6c3508705156a1ccc5738611126a3a7c69a8928962706b401681ae958f099458949d79ed219fa3cbc273075a37742d6475b8e361dc2368c61d0cfd169613e86f702e616841d4c7b10752169a2d0c5a1076905ce32787ad02e616922d0c5a10f2d13160268433194905ce3d386d11b1504564b88929128e25bc5be89768137018c2e78162809b378432787db13ae2a5c4148ac7022a044c3d487ff0ffa1da41d885a504e60cf425f86d30b5a05cc376867d013621a4045875b1be2216c453851509c611ac0268003050d026e32787db152e1ffc41487fd13ae045456383b1067a1ea42d286d302e619f41398769097e16b437684c51cbe138c28a88e4812f025c04d86809ed3029433e44c58c9e2a5c41487a90ffa169426288dd122e1dc203bc64f00ee3d8632789409eaf17ec76f862a9b1b0d946c64b2587b60a545924937821e042c42a8b6b11ba24da7aac0bf023621fc43b80f09ea736544f583b1020e09d44254f4f874635ec0bd80928aff03b424d857f12413d261bf80730655) (q (ReplayFast.packedGroup 6 0xc2c4b786f1067102d603489710172048c05a80928173048c08f81050296167c1ef810300c61c4c1108a81099e003c13280b9150e0b2a081c7d90b3e132c4b78bb91a0103b64b887ed0d5902d60a587d912e215542cf83df026e05544bb897d0fda3b0477587c5071a25ac3c386950f661fec11d40ad84c2255a034c3df01da298c1e7829100d224d40b790e92122045a034c14b01da33b43f1859f07be0f3c1398a63015a040c02e8167022e01a40af80b50fda0f4c1cf800f12e2174c75889770dde1a5436b87691062191c51941038206059e06f80ad12e2182c0a58b5112e1040e1ef80ed21f602b40a58ced0fc60f3c1398a630b3e045c08181d3059e1fb466b87c50f760e7c418800f0ed2015c0af85d3158e25dc3778c12822f0f7c0a5859f02cd02b60a580ed19da1f8c1ef8a63015a003c1cf80f507a61fb44be806905822e42034c05d00d20562056c1f7029603b467687e307be0f3c139805701fa05640af85cf12de1bd408b81b521f602b40df8b6512ed06fe2598265007106d63f686f5029613043f181d310621da436d41178296275467687e307be25f4034864f1d1a43ec7f48df70ede1dac0da8a3c8207052c67687e307be103c5488bb500d243ea076c3df02060a4414680ed022e05bc0c3840f21a62a4415f800903a105be1ef89350906395470b8093001e159c0b7411781da040c14682910296167c1ef8117126a43a4848816782ba056403185d2822f0f7c09b8187081e434c54882bf00ae13ba076c103052a0a340a583df03be119c241811712e2155430581670af2182c0fb8cc303ee182c2aa857b13aa03b40728b7082cf0f7c081828d03be119c241811712e2182c14a8273029625c42aa84670b3e133c38f896f0af2123429e411787be040c14681df08ce120c02e8a9112d60a541398425029604dc1d28117001e004407e815f0b9e25bc15d834502ce06fc34e871e868b1c7c197c7af0f4e0fd208bc3df02060a340ef8467090607dc02e8095152225ac0a58295078209cc2128137074a02f407a8a431d0605944b782bb068a194408b888310de11ec19783f10f560fda1a2ca0f0475077e0a58103052a1f8c1e08291005a0b3c1f981d18296040c14a87e3051a0a441ef800f068a015c07e845d1e660562081c14b0206116c23281de8207040c0e8802d07be0f54007839f1be61f4c3f682cf07e703d452181d7012611a40348c3087ab052c1ef8a6b0b621f4c3f682cf12fa0d1422e809300ba01a40b085cf1e0625ba1a2c14b03bf2e444be410383a2052c2cf83df026e040c85690d315222a3c22e90e907aa25f4049800f00ba24e40b080fb0ba635cc0aa410387be04dc081845b08ca0d2c207909d12fa24d42d081df001e42441cf8df30f7e03744ff81770a161d4c78d41df873a29ac12d8fbc820700b41ef8137057e0d1484e83d5001e0e74535825b0f7a1efc5f98e6103be1fb408141df88ce024c4be81d703be16844ff85f90a150f561ef8df30f7e3c521a2c18707be3ddc22e848301250afe0a5859f07be04dc883893512d62d2c5488b1108ba273c007809300ba01a461884ee83a30f7c02b81d1068a0f1413082bf1caa024c883845d12d50f161ef90ad21a62a3c72a4345811e301c72a90d283a30f7c0a581d10fda2a4423383d50f761f1c822859f068a2e6c2e943458016301c02b800901fa056453082c504ca347c2cd85fb07e608ea0e8c3df208a015c212814b0b3e3e0c167897d01fa05640e880690126116c22c896a829725cc09387f3078a17240a584cd052a0f7c5358b49001e1c2c67042cf92e206044be414b829625cc16783c50b8a25c43b18934829725cc09387f307be29ac0078973024e03543f883df0296395487786be829725cc02b83c50b8a052c3f883df026e0a442328345058a09943e8c15512f91afe3f889730d7e052a3b1c0d50c161fc44b987d1078a17140c081270fe61d8c2df8a3112f91d8e4b987c70ad61fcc1ef812714d6003c4fe82911caa03540a584250fe21f443b146bf8fa240521e2c973078a052c0f184250fe21f4423c43c5829625cc09383df02c23a6c031805d1b3227f414882950d7e024a06ac14b12e61fcc09383df0b8e0f146cc89fd05220a543318a5f0126035435fc1df099a2fa2331c05d043a05821e2c9730b8e052c3f9812707be3a6c822821d0782297a0a5c9730fe6049c1ef8b370f8e052c2e38d990b723a6c331821d21f5052e4b9812719da0f7c1e7829104e62cdc3f9840b0fe229ac43686950fae1bbc36c84bf078a191c35f8973024e33b40a5897090db21b44b983df166e1eec3e28d99158e25da436c7f112e6049c676814b07be0f3c1488b370fe6102c53584cd078a191c4b886bf8d7e257a3e8c7d10fe300b44b647d187be1fcc0938a6b0fa20fac88390ad059e441400747d192d60f7c3f9812714d604dc5978a911dd63f8c22e8093052a01740a5848309df061c869897d150a0552241c935212224e21ebc52b0a150f26603888f001d02e675880b91d6d0db6146839d07be3bac17287bd0f6a1efc121825d1a2d0b3e1cf83df13fa15ac1488f1485830e7c54782c10126037422e87bf07a50b060bd8eb8857f0db4881419f80ae3aea0a6c3df073a0a3412e8bfd03360d04574837d02463b441e787b508ba3604176402d87be067c15f802d0582) (ReplayFast.packedGroup 6 0x24a449a897112f6416c4b9478792aa2544492893120b6253a3b1c1ff03d61f5c435872308ed1d4e2bc85590aae27ba391c33f19751c1619d82848de31bec35fc6950d721ad418282fd08fd02c634a8c610daa0cf462f87730dca02c448a46ad8b82279a104c2091e251a9e4d3804d134119ce0ae8f0b02bd198e12e820c8b4f01344b4454f92d201344b945278b36149c2ca42c585260b1229ec7f304b5038e40080e28a4f158c2eb44fb8742249a27acd0f1ca113be2278404894b0d2420143f185262e3a0f4c1e9088a0fc2241cd2315810ea66c983a9076911a637e87db04fa1bcc6328f930986236c7a9884b1b2a0cfc12483b5180624da233c4a70e0a29fa232c7ad14a111662b185c10b2d103e2e589d287e71c8c6bc43f18216070c32981ca802f1274010801702890f7e003815487ab31cc07c8902879f076476243c98df61f6c0268c5f0886192c41288e7067a1dbc46e8f930762131c1c8884f1daa010426f43c78cf228f43b58ecc878b2654404873b11d90f0e35283a10f910f063dd8dca87132f4424f437d8fee1fe4473436d8f5a15641a2c92f02510ce6009801f05610c2e1c98f9c85db191c34842cb8fb61bdc51042c18726302215fc8f710d50aee3018a7e851f184c66442618e023352034c5550ba2023c02f8069140e058a076c2950e1a03b20e8c5630b86074212dc39d2049090e36a86d9067a0a12117c2990b6e1c2472542218ede09ec21a8eb30f3e20a210ec70d051d08363528ef283bf10b423c41d58c961ffc6698f512171074e3e58dce83a313245058a1f03ba19ba0dfc62315dd06d62aa864f18a906ae065810f1179060e095816f8b8228d20b3c39b1dfa040e77d8c0c81db0f6c22b8a1714b22e6205cc6a70e6102d638a80ec810b0df46fd40698126412410e84f502c212fc7654057816a04dc02b815512fa01a441b4057816a25dc034814b0b3e0f7c02b80fd01ea03ec00780b902ce048c0a3888f12ae434c081808516521fb40a6897c810b153c2e6838901762fbc04286910a0a20bc339410380d202d44bb80b907be015c07e80f5001e059c091888f12ae03ec869839d19ae25f4049810314e625ec31587cd0f25059e05c805701fa03d4007839d01f601a42e680b512ee0f7c331816119ae08344be888f12ae434c0a6ca73029332ac4bd40b980ae03f407a800f073a088c05a89770296167c1ef83a5054e00ec031805d029225bc66b85b11f0625f434a86f10982233c32a8c610daa137c3b7876b0922292c142405780d217341ef80b900ba015c0498123041a057202bc0b900ae018c03485cd016a0f7c1488167029a05bc00785671be61ed468b416f81222a54148839d04b60b6c1218d7f1b1d059e02b80630b9a0f7c109862d02ba165408f8b9f001e12e40d5836d0a0a2c5a0a6c9570172015c0b3897d016a25dc03490d3029a3aaa0b3c29107be1fb47608df31d29053602b80630b9a1f3431585950972045e2938818817301a42e680b512ee052c2cf802d07be057c73b8163023e084c10e80930522045c007839d111e335c4ab90d312fa29cc4bd87cd0c5616542cb8a8d091a1efc05c8eeb19960d4c1228a4915ad045e1ef80690b9a39dc0b1821d0126084c0af811f016a25dc00581171a3e0984702859512ae434c77585fb0c5625ac4bd87fb101d045e1ef80690b9a39dc0b1821d01260a4457482c481731f1c3df8bc6816b02d402b80090d5e01a41ef829b150a045c091820d1d360f142e68837059d02d635780b5023e048c14d8116816b02d405c814b0b3e24fc26786af00d20f7c153829b029a003c1cf80ed02ce17343e780f50ace290c0ae85970582084c106861f0305059e4b88181195608ba076c0630ba23b8a05cc81b0d5e01a41ef813700ba198c2e68971030213bc14d814d090502d603483df12fa1fb405a828d001e0e7c08f8a7919ae0f4c02e821d0906061c2a78ae9150a02e404280ba81731abc14d8ae90eae20b205ac06907be25f43f68df3001e0e74535825d0d4a059c7608cd7094a2ff4389805d043a03b4176872b0a0e02e44b885cd184605bc556406980d2047c09180b50e22045a0b7c8d102c5059e1ef839d04ba3a4466b411787be2ba40a68b7f001d02d6034812307be045c049805d016a059c67840b5829602d44be864f0fb201a408283df0b4e31e43d4896b104e0e6c212816e822f052c05a897d00d2048c08f83df022e31e44b5839b08b605be6a08f030e2a25ba08bc14b0b3e0f7c081806300ae132c4b7800f1e062ef2081c29107be2f3205ac0b500d2048c08f814b0b3e0f7c3f6811702de024c2338cd705222ca43dd87c7001e015c07e8e191586166c336810282df045c0a580690246167c185816780ba25dc0a580b500d2047c2cf83df099e059c4b78c6d04e60e24166416780ba0f7c2e788e309f6003c1468ff4822f1c540a587d90dda206c4bb8069024604142cf83df12de0c2c5748c6d098209cc6f685ab0ed2191c3288103012a01743cb82c50e36091456d41038fda119c41840ed8246047c1ef805d079102d64b88069026e02e40aa80b5078e040a05ac06902960414076811f07be2ca400780b5011e04dc0348971029602e40aa897d12ee1f64091859f07be0c2c26786ef067225bc29e803703a9040e4be8069029602e44bb87d90246167c1ef83c3128a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17442e584d8828325b433284190d5a38dc0a046ad92da19a420c87db08661fd456a8ee714722eac23c8c9b0e82177460546a792ee1bec4b74669906e25f22c1c4191c6e19940a0c5830c1a050232fc1270f6a1eec1ee8f3115523ce402f8a168c9b3d14614461d8b32165c24685fb1c4503be5a88bcb004203ba2f3caa5106117963ea8657104d17867a889d710d5177e08d8ad911061a7413b88df1a2916ae5f189568ac339a414a8cb08abf1f842228ce51ca238fa280c62f0a1513664b884d3800e24a2248c38112ad11ee84881a8874f17ec3088e9f12690dd670b8934861f320c03640b7900a106c5c58935016e3ddc2f5800e861b424449a42f388c2100a142c9d71ea223ca0c8c6a7130105362b186ac821b011c27080a5028503562608e450b56156c0868a3c812f03545ae86fb0d2a025c6368089029a11fc1b1876304963ea40a4414d811211e441b819081ab03541ba847e81ab02242688b5d08f203544b9808909a213340a687eb0cc2197c116c5c1143d05364be80890299035626680d5106e25a40c8c43312f903560c880d5125106464a889251c6a253a061c7370e7e23e204bc6fb1df102260448d69045a0d6c044841703ee1f5c37d8c510abe125c2488695012e0bcc6e18dc50392070434084d318c21b540618adb0e6e23e448a8dd88187092c17d828521d6064445180c3018a0fcc47c40978fae1bec34a847b0a02025a179c6950df61f5c2af8497045a0d6c1b18855114a21ac04481f718a20bcc1d388591216105c2488a3d0e6e2b6c12582fb050a213c33484330cb61a0426986d507e60314066819085e71a5437d87d7045a0d8c1ad8859121602240fb8c510abe318463686d709a6193434088210cb508b64a580888193015c494409789a61b52044c6fb012e0d6c044824f04f60aba044c7d70df6157c249830d012e0d6c34a872308fa07f40448497045a1e1c494814b12d20a0c1d783b1019236545c9422d8fae1bec04b835b0d2a1c8c70340978abe124424986950df61f5c04b86d50dae134c26a85df045a228c3bd868308f60bcc30e890110a61cdc56d824b050a0c3c368830308fa02a43cf886a861f1dec23f8dc51f2d0bce39e84191612160c1258284845b1f5c37d855f0d2a025c36a84d509a61b5c18684970922124c18782f3114e229445484d90f6608b442580c90ac223b423d81eb1e2d11ee23d86828ac31a542f044d98d2a13642b088f90196178639b872715b60bdc72e900b0f250bce3eb86fb0d2a157c2498491061a025c36a84d3061e13542ef86d7092e0e9c3d984d911f21cdc3938adb05ee0bcc72e8ceb0f250c3e47a830f11f21fdc3fe861d0d0619f40f58e0f2011177e1af8c3c89b317942ef867c874f08b46ca8284861f179c2f0867c8163192c6f240978abe125c24886fb0fae025c1278d6106be0abc61e86d304ee012426c80b10d0207ac3bd86e5147a37f44558b230ffe209c238830e812f157c24883a7061a124c04b864d03fa1e4a326c55f0a0211f436884788a031f5c37d86f10a021a543b988a50c9a1b94410881f086619fc34085df09a61ecc630822d048519363eb86fb0d2a19343cf867f0d0217842ef84d30f6608b46304773922e31fc3b946f19dbe14e423dc5dd0d01025e2af8491074e124c04b86d108f623e442989150ef624043b9847d0c3a1bc223dc55f09260c343eb86fb09220e9c04b86d1092e1a5439b876b15b6092c181847b114624143bd847d0f3e21ac32d87d28f3f0724218868109a6090a3bdc1eb03fe21aa23dc76b11ea212c30e8edf08f611c40f58e0f10aa242c452865b0f3e19f223dc67f08fa072442c9008812f157c24883a7092611ec39b87d70df61a542af849309220e9c23d87250ed60c3424b8adb0496025c43288f50c3a3b7c00d87d903d61dec33f47d99dbe212c3b5885910aa242c452865b0cfe19f4239879f89a6090c6ca89eb01960fca04bc8a3120a1e7c32d886b012e0d8c0ff87d38a72397c054479f8fae07ac6e2824309a61a043bdc1c908f111ee47c885308f6245448083630ee6187485143a785e21abc39e8ead08322d843bd8f24861b157c24886950df61f5c2608c6d0daa2e5c19e830d1e0e1cf42c1841915b6256412588a504850c363eb86fb18da1a5426086d5067a2e5c2af849109261f4c6b087d70df61a542af84930922130436a8b9718da0cf43e9873715b6092c24b830d0da21f6432883a711ea212c30e855d1dbe0fcc1c98762874f0cf4451886b050a3b7c0ff861d08fa23fc1d3879f109d1f6626087d71c8a16ac2ae884b21d627641d6894d10d51f4e47c885311da24544808e0f0ee618747198ed28da30c0417c8ada861b1f5c37d8c6d0d2a130436a833d172e157c24b849109260c341b18669044a2b6c39b885311da38944808e0f0da119a63eb84c10daa0cf45cb876313b219a4435884b1b2a1e7e2ae83f28ec71f5c26086d5067a090c87588a70aba022c2d481c71fb50c363eb86fb18da1a5426086d5067a2e5c2af84970922124c23d87370e4a2b6c186824b0ec643ac2ae83f30f2f03242d4476393b211fc0ff8dfc88f723e442988ed122a240470787730c3a11ec378cedf1c41157e34a86fb0fae1ae435a825304960bf4182873d0e6e1cfc37881f703fa1d8c47c884b0abe17f43c984c1172d17f62fe85788f27) (ReplayFast.packedGroup 6 0xc944ab4327864e255a03fc07f12ad01e603c895688431d944ab43238646255a195c32b12ad0e063a6895686ff1d7c4ab426784ce255a1b0c37f12ad0d665048fad020a313c72c43218c122f74551404f8c12265424c8fb110222ecc7148f1f004e31f4359849b11f2217c341877b009e0d7415a42ff883206da126c6270cb1091e2268cfa808b1f6c13e86f71f26006c17f80450562300c6ad803f126e3eb41da8d950641011613e8f93049a091c42588db008a1e841d786d9021e130a022c24704fa3e4c126884b067e0c841da810b16d60d840224321867e233446d80070f5e0e3c36c84c311f620840e4844885ff09f402586f91b12186c621824d1f5a0d841ac884f0e3a215217ec04b04c20acc69c82fd10150b762af83ae85b315cc25f8ab085971aac5f942b781fe01f47bf420b87c202441058c2e83ff17140ff425985ba255a0ffc563143a3fdc00741c58642255a09acc39026a02346bd416193863c1c4df413984fa30ec09c897c81472f5c04e80a3056504e640e80bf907225b205bc55717f62214476401b803609644b6401b8272006c05b85c7017e10cc4be8661146d03460b080d102c502de144825903fe133c00d813904fa1bdc3ed896d038a05040c585d10a9202fc4b589b3086625c44be82cb016e14a212cc01b108508e63e787c318ea38320ffc01b03fe210c4d2801b106e02fc21989d0838b07144b941ff803632aa0e2c2b70db5044e3f5897c81f72c1c4ab40bf8dee2772058cb3d1031006e13e86f70fb6284c16586db13ba071434e80b1085e006c53881130b4602fc1b2847310d213e205fccd90566213c72f885480371bdc4ee80b1085e109c21982cb0d361a743d387af04fa284c0e287db0db61bcc09c8137017e006c20c87d2817f10bc219827d017e11cc3bd82af19b2226412c40bf84fa03ec437808b10b2241c441889f11c202fc08c84c30002135c6ab40fb81f6363200dc35f12963364159801b03fe03ee0508049017e3abc261401b90de022c4348907115a244c42d886305b2013c26b80bf08e2006c27f865b0cfa146428d401b8e86006a05fd0070d0102c6165869b0f4e1bdc4ee827d142607143ed86db01f60e0469c80bf055e300c199830105fe21bc42c88c511c208e402680b10876208c26188ed18d2135428e860f0c1a108211cc6f713ba09f405f82af0666300c07d83811426071458084130fe102fe37b827d01f60e0469c82cb0d3a284c3ed86db027204dc12680bf14e2044c2d1884b10ba397c02740bf87020934165869d0f5e09f43ed8139026e370437b827d142602fc2a2828905961eb409c896d12e60e9c5b789710b8a08e22a2c27d0dee284c05f80bd070203ec178828913ba109416587ad027225b44b9800f107e0e9c75a8b6f083a25ac4b8893509f61f3c2e2854487031bdc4ee827d1426071436a8245194a0e0236ac2af18060ccc3ec43818ffa25b414489570eb21bdc4ee842504fa284c08281390fb60e0419187ff0422358c41c897d08763b344b586470da91ffe165869b0f5a1e9c37987db027224d43088809107225f402680b11d9a25cc6978647146e145c2e2857912e11b5616e86d48ffb0e9c4d240fb85120b2c3d3813901f61fc64b683a7907e25ea07dcd65170a20342fd8971126a1f3c07d8b6d12e629c44b784a7074d1f4e4058e37101a38a428c8a3c827324a409c827d0dee043c509413992520a24357827d0dee1f6c7c98a1305961b6c4ee869d0dee09f43e98333021604e426188db11c2212c42c803f067234aa09cc333021609f437b86f91b121fc409c87d908e62cc23f8c0a316620ce444b47d9811634c23e9c61b19b236ea09cc13b02720ce46a2833316d51e2e1828301055d1dd626487ef066a303c1398769138108a661d882504e62cb2076c0ed04511dc63e681be85eb0e3c213841105e9126624c8bb114291b7634f87f51c362b24707847e8d3f1fd4759843512c5160e2ee86188aab32dc4ab44838fe608b2106c5630ace38742658a6504190f2e3ac895687133c7c4068811176630443fb851700420e221d6c7d70795051e02b89688223044422c8543028e1a421d5c7111b2d098e0c5896a83971c4c1318bac82e711440b941c3838618346b541c3882610f41c787fb1f4238dc24141b98ca611146ae81c30372072a118c65316ee21620bec6fd12ee1f6413e86a10dba167c3768273074a23a465183ab02fa25c43c38c4b0322160c4ab417d8dba15541d58ca30fb209f435086fd0e021f6c376827504f209cc3f887f504622b045d78cf7097e191c32b85ad066a319c3b4877d0eea1e2c3da87bf012a209453f8645012610cc246850b131a2f2c0be85fb0bf10eae13e86a104e61bb447486dd0fa6210a118c7f50fb60eb41d588250f6608c43b8869f12291fc613e86ed0d4209cc474897c8fb325ec13e86a104e61bb447486dd19561f4e026897c8f3f32644b746dd84fa1b743f789728dbb09cc13e87010dda33d435086dd06690e2e1c5879c8f2732043ba87ef099616b23c3c5cb1d8d1dce61a895684bf097c4ab45458ac603ec2a243d7927a3fac2b283d68ec716dc007455184c6255a059c5511fea023c05986f195160a9236acaa701251b463eb8fc084532bfc11446ad9c0e0d8c20c8e5d220221643028df91faa23b2052c0a517910bb60f182ec8ccb)) (q (ReplayFast.packedGroup 6 0xa4c27f80f90322069c1cd896d01760ff4491834712d102ee284850701f2014c0388f410c761a34345848701750d1e3b48783068e006c4c6848a840b0e843e0877f106213fc3c2896d0a12141c41d89230c763d020d3c293073611b43a787bb0f8e0e840d38815032203e409b83d5215218c41c1850b190a1f420d3c19101f2069c1028637079f246401881b2840b06440d380f9215200941cd87c70f820e3409b820512fa19b40aa8969009a10cc4b984e9076617240828c93099a16fa102c833034f11b41028292804b0a4c1cd844508da1d3c222846d032203e41d1839b0f8a04dc1ea90a90a1600942d783e30e96288c419897d02aa1c445d1402583220f5407c90a90a1600ac0298025036606a42768631079e069c049444592da111442143fd87fa29a2222c39b032225b43238187026e32944b4897b19d220e44be83cf0fea2e545898f51088a17ec6de48158c5a17346e645af82c605642d78e2689631eec3e286c3096206f23bfcaa507fb0ff47644685880223f2336c7e112d1069e283808f080217c43e087bb0f8a1e144e581a70e6219b440a875d0c750a4e03d80f9032206cc0d485f1080213b447e41a7811e1a144e54191a1d2069c0c8886c840b0e6c3a7419184220e6c3a7821112da1eec73681911cc2069c07c87c50a1605e40d8802f14f60a4a0d3c1a7040a1dfc149c83305251dfe0d381910f76179e696850b0c4e384a102c21112d9069e108896d040a08441cd81a70e9e01ec41741a785260814109820f21d2078c1cd87c10efe179c41481a70bda2552414c2930736084c0f1899f129220a24cfd0e9040a084c0c881e30736142c03e89558ef225265a189488ef3096447e42938322084c10280f90f8e1eec09b897d02aa3cb42e28671136a142c25786351231064687482130422078c3bc8191133e22ac149896d16860e6c455894988fe11e41af8363129222c44aa42938f821f14149870b0dc521b603d886c933f43a417387c50ef21d2c3984191832225f441990e905ce1de43e2873104220e6c4cf486d815a21b24cfc3810e9f25a40a0897a832343a417387c50ef21cc439985090426084409b81910e9e35d40aa89a5180a267a3a7c74f02aa25b20c8c509040a084c40d866f21d20b9c3e287790e6208441cd87c70f821eec63a84cd1f4e1d2c40d8733070206445a18969009a2b544e147798ef243a24e5c7850bcd271629c83c88dbb106436e49c18826359a4dece990d69047e08f86729367158c2e1893c81f7129c20780fa9363084c49a49a7812a29a206ccc390812101c0ed80d8934317ec308890f0b29256e3f7895a841b340438386a119522bd4106499b8c5a24d21b6c29705b62ff2190c609064215e4128836c8433086449a498d87c2251a36ac41514dd0b8617086d482ff0b7c1d08f0f06c20c8a0bdc22118bd01e61d18403080a09640bf817b0126157c4718079065526066d186190a2240c24bac3cb169d2116422845892bf158c6cf41cb86f2072a4adc21d1aa2003a027c6fd000e013a4acc56b03a5200e4018c1492af0d747df4069811a01a24a6c4191589251629c826115c60cc43ec493f8fea289a49cc7bb080924de1b7839b1bdd24c64cd8ce4916725043ec436b8dee09f43ed8d5b0562300c157803f06d624dc71f88b2925f35c43ce4927827225aa07dc25f01f511a637e846904fa316a492c41916b9245e2e585490f9e1c3c25389b3081e245c572850b099e1d5c62049178f9e393a489c2e311f90df676c8f3706f9242e1e585ab0d863c9c0198a54837718243fa864f1a8e2a5c33f89d71ea210740dd490986fe142a2a3c5470c7520a60bc85eb0f4220a4007490789f20e0417183248873213c21c46f18de20b32438c0c510e124066ec87050dad23fe35582e10e61177e3888d808af735742ef40e58ab203942bd43ab8756255a0e5c1cb12ad1936326895691fb3dd44ab419f833e255a042c08512ad0bc61788eb48bd717ac4ab47678ece255a291c52312ad23ee830895691ef3d244ab48f59576255a194c32912ad23a65ea895691c72a544ab48df85e239aa468ce4712ad1b1e3638956919b2f944ab426f84de255a45ecc9d12ad22ae65689569147312c4ab489f9866255a44cc95b12ad223e517895685970b2c4ab405580aa255a436cd8312ad13ae27589568b7b16f44ab437b86f6255a42ecf0912ad068617881a090b72cfc4ab48379572255a417cb8d12ad20b617890ac905334dc4ab481fa1aa255a1dfc3bf12ad207658d8956901f41a44ab47ffa046255a3fed03f12ad1fae50289568fa73e244ab47a19eee255a3b2cff912ad1d7e47e89568eb33db44ab47519eba255a3a6cf7b12ad0c6618c89568e87301c4ab418f85e2063a36dcb2712ad1b567bc89568d370bc460e46599d7a255a177c2ef12ad183e1788db68b8f37444ab45a39212255a2afcc2b12ad15165b189568a53309c4ab451d97d6255a1b7c36f12ad146e5d0895689ff0bc45d244f997ee255a26bcbe712ad1356555895689372a144ab447394a6255a03ac07512ad01ce039895686370c6c4ab4317862e255a16dc2db12ad0c46188895686270c4c4ab437186e2255a171c2e312ad0b86170895688931d444ab407b80f6255a16fc2df12ad0de61bc895684d30bc4134408385e2020a175c2f105d5109e5018956864b) (ReplayFast.packedGroup 6 0x106c49a8971000e24a46df84190f42424430488ed10fa01ac077800f00f613b4179832d061243a40d942f380f627840088e0f10b21a0c23e8cb50a660d5c4be82f321d221cc0494309809e36fc20c841b126a1e844b880070c1223b443e80ef001e24a48488805065a0322077c929126a02f449d80ef12e50326874807b09da06a404984f902f2151c439406b92e2001c49487a12122004421284711e8a2334341867f0a1614cc0e4807f09da01ac1968435085e43a41df809312fa25a418e800f183214940298873062200e2035c859012a024c12c87d2809f25c4304880d0fee38dc7c68bb30a2e23b4064804f12d237142178e2d1c1e0ef442c404f92e2001c4948057128e25c406486091c6e20343fb8f8d1766145c47c833108fe1dec19f8337067638a44768867182200840fb806b091a1ccc0278977071234bc38083090da2091430186cc866318245d9851706be013c69740c98c12203471b8f8d17661eac3fb851708f211dc47c8331000e1dec1ae8947019225a2198c3b106621dea179c25905e50c3e3028e851e6e0c3a211c9610e16067a1fec0ad00710fde33c858281730b8c05c43f58ad2406a1eac7731a5a177c28543cf873605821ccc66112f90e2e3098741101109b613682ee869f15942e6861f0b2d0d0e7a28934868306cc49a42d59c5a0d7451e42bb8efa0d3c2d64233889223ea0e8c12b0ac617dc2f980dd0b1a2cea0dfc343125e403a032c0650e021bdc67a81d112da08cc0df883f135d08ce37686f719ea07441198787194508ce1198ca2853b04843394233854e1bb44be86f719ea074453a86a104660e94026821312e61fbc5fa423391461a843e78645094e2b942858565156a1ccc4b48a771f4208be80d896a83a301944b68843074e25c467a86f70e0225f4376896f03a208bc25f8c9718dd08be53b86090d421f545de86e10ed208cc4b9822f1d9a191c770800f04ce13fc6b58bbb12d508ce3fa81b4845f29dc35086e10ed22ef43fa87d517fe1ccc3668ecd0956053c00741d18d420a9c4b48213009a25cc3f78bf503a1084e4b4804d18dd07463fa86a10faa0a9c37083350efa09cc14e823d12d2013461d8bff12e625ac3998151186d06062a6838a82a31edc3ba8e4b084a129205dc5b71cc5019637e897712fa019405d815103021bdc380896f037f1f3c233875512f5060637e86f70e021bb415389710302074410981bf135e1f2c16a42138baa3b6a0e8c96b213a31e465541bf8302001c49486a114ee0e6c0df880f16861d8462c87cb1c2612ac2fd84bc837f24d480088910aaa1d840e985ef0a1505464be86f70d4202ec53b80650dda20143fa815112e2001c0c08891168642744948935115606d410987a121220aec18e415192fa1bdc35080bb14ee01942cf87010dda1f3c0a884cb15e60da4285856520360e620bec7f51b1505463e784670e66228c20c8ad4817725a4032897d009a05244be843300ca05f467a8d9312522014219804d02fa1bdc380846d0dda0a9c1f180bb12e2060420c841b213a25bc3328935075e084c3d0909117a502ee2e68ec712dd01964be86fd0dee1c04236806502a205f42198973037e02ec4d585631f46367a0dfc97d00ca05444b986f708661c04376896f0d421f543ba412d8c4a24d2032c9730dee29dc37e870108da019409687cb0f3e31646d38233006e347c6cc8958825b29dc4be80bb13561f342b18cab0b86367c60d822f03a231140968bd9037e00d4007406592fa1bdc53b86fd0e0211b403280bb135627242b18add0b8608bc68c892d188a07442f1800f1dda406449a40658dee1bb415383410ac6328c2648add00c90e664b2898e86831bdc3808971000e24a44b7832f94ee13246a88add0f7215a46ba8d0a82a325f437e86f70e021bb41538983130e26243f784c90d422c340a88bf5131629b44b881810822106420d842285ab316464985050a4a02c2114c7bf0f86200411442d38bf618b48598934829b1f6c0a642b787b62b42149c7cf0c522bea0e7c43d1609069e34e910a832320042ed82d3104e191c5bc816507ea0cbc1fb83970d6a0b5476a416194ee1cbc1cc413387be25c206cc1cf1432116409940bf92e20f7c4b640bb93460f7c4db409d8d2e1cdc35b402b925225c4003896c804b0d04175401187420e8c0078011107e069c4b6401181761f0407c8191004a069c00887bb0f8e0e8440a839b19d20f3c2fd89b5056e142c38c838d030e04dc4be80bf035210040b0848d0056162c0ad810501b23e9c25f896905260ecc0dc84431b7a31a426e8683013a2f5a149c7bb0f8e31d44b741618eba153a05fc0f903220a4c01281a700221eec3e38c75074220544b683fd00ee25f43e0839b079e26d415b850b0f8a00bc01881a50b32101c2e2872b0e5a0d242658aad0dd625a4026816112a100460d3819101f200441fe896c8023004405dc1a7017d004607c8191004a02ec1ea85fb034e0a4c1d0839b12da01dc4a3801105771884280401192fa25ec3fa897112d200443dd804d17fe351c4b987330e7a0c0439c8741060a25dc15d86ed0dee2c3425842bb9a360abc3a9827d091a0aea1eac7c71e522c3a05dc0bb034e0816421896c817702ec07c8191052600940d3820512fa142428387c50c7606b4200873107071ccc1a3c97b0fea2ffc4b840bb8742))) (q (q (ReplayFast.packedGroup 6 0x77423b450d82ea003a01cc07b007114060ba885c89db0f5467d44e980b203e40b144dd81e6003a0f0c45d02e20782252c4a50a15061e0c3863c897b061c32044b1830e18fa040c187010106a60d48934835f06bc49a41b1836224d20d6c1ad1269085e10b8934894b18bc49a44998c4224d2103c207126901d603a893480f701ec49a41a3834624d207cc0f9126903fe07f8934842b085449a420f841e24d2108c2111269123e31b893481e703cc49a40f781ee24d203fc07f1269121e31a893482f305e449a41a5834a24d20b8c171126906760ce893482ef05dc49a417582ea24d223dc81b0ce911de40d866e88df206c3354467903619c2231c81b0f111186418897c88bf1e044be445388c225f2222c46312f9102e333897c87ff114c4be43fb8eee25f21efccfd12f90f5622f897c877f1fa44be43ab8fda25f21d4c5c314490e2668e85e086b31f941ac41bb8fbe06ea088c5cd022106e63f081b886db0e745e143698e0223aa1afc695185906ce3f381b283a30e7c0e843538faa208a1a5c443138d0cee20d8cd0823f002408f43318fc6152a18ec7cf12150c66309849882f705ec2b043178fc6375a188c6031db505fe12f817e86131f3442242f38aae17f20b3c44d02cd0ba63fa882485cf1e9472c40fb8f9e03ea170c50905c10b9612f836c81db0f6c07642d5874223a210fc5d1043d01560398054859f00b477842338d4608ca161c70f1c150a7e1e583aa84d329dc797424d8fde354211dc7cb1b4d08261328a9a83b71fcc20541b3821e0ea20bdc14b1a02167c265411f81ea047a0aac2e30e6103be104893481a3001c4b8875911f501f67428dc500f903263e18589155902363e686330ecd00466df841b002224d203ecf371c6e0b52038c8010faa356c21f882480a71f3c2838368803b013c4b88007125225ec00e896b00e2014c153805712d23eec49a883312fa0f7c2d08e6f07a9014e00e896b009e25ec0298cbf00cb1f546484053809e25ec0388971000e014c2fd855501dd014e027897b128e019400e896b00a6441c0388971011a0d5c23a835d08de1a0c6aa88330a6625f41ef87d510021abc03e88250e321da46348d030f3901964198064811b00744b58053220e251c0388971009e25ec00389291aaa20cc4be83df0faa1684400842d1c2601f441289e108fa1c64351876903c61cc447f82d1212202342bc87b107f605940d4807b062e3442046c6af000e168424686c318b229040bd848f12dd01f63b98ea080e30074416805380a60b3a035c96900ae251a00ec971000e007403e402f811a238c03980ad06550076035804f12f601c400e825919de15540478371064e1474191802f01010076027897b0f9625c40358935146607dc0388cef0aaa007413380c90c7a17c42f780d106560d5c23e8425080a1f143cd86c481a3099c323803100e63c7436586cd01261f143508405154a076c4be8581194101c6027897b200220cc167401d8d5e25c4035893503ee013c4bd8007125233bc2aa8071019218f4481899d1222109416f847d001e0d5c00e832b00ae216c04082a501560a6c16440c98aaa33bc2968dd30f360caa038c06b009e25ec4b88555178a097c2a8800f07460074285850d0a4a20cc4a38971126a28cc0fb860b009e25ec003892912fa01943ea86010c9e31644b9829f044204840388425086628344b44071996a278451e8df11cb500761d18947126a182c0fb8683146603941f580071252176c4ce85f10ada10944f0847d06ba20cc4be8cb50c9e21bc43489731116218c090816d01ba037c5278193199a0072035c971009e25ec003892900d6034406481b31a5a43a454e850b15c231ec35187cb1a5a00446888071080636e44ef40718d4643a40088155081201c40eb878d0f22024c61081bc836734b43e58007125200440d9834b06a6384c3138c7b00e2142a0d9c4031e8a0b9c285415587fe0ba423d40d180d625c400389290022013c4bd823b01a202340b881b3080a0554552897c847725c400389290022023c0d9815512fa2a942018db905ca003a0d9cd2d01061e843b9881d001d03464b8800712520044027897b012601d405580c901a210240bc81a515c10346027897b0f9625c4003892921d201ac00881b32122003c175824d127631ec75286a312e617ec5e5848d04ae1b0c1348ef70586174c06841b3809e25ec3e582e90bcd03be0aa8cbe819325c4003807d82aa014c4be407188121cc40ba86ab001d01ae4b8800712520044027897b01f20934035807d005e01c4018850b04ae05544be8aa5080a100c0b88dd480d7013c4bd8971000e24a400880f9049a13b4029897d07be168463d8d2d0a161a8c0358f191e9501ae351800b001243a4049806b1a3e1b0c3cd879910e501ae3518d810f2a1e6c43940538476013e4b880070c12013c3d187d519d227c4494897d16de15e482a8c6301be12346df8419126a33e460c839b11ea117c3d087fd001e01d4029864d0072148418c404f900a25c4003804f1b7e106c20c893512521e8484880ef001e01ec0d984ed05e601ac2ed87a1212201ec276877921d2032418e42f38c122654417897681df24a449a8609127617ac077897312fa21dc3fa8d1d0c9e17820d9c04f12e2182424c8977083624d400389291b7e10643d0909100f613b4417406b809e) (ReplayFast.packedGroup 6 0x462142cd1d05090ac6690867d098e192c6d841c58a6619ec76e408b9a3a158c51a85b90c8e208c7a889d7011623cc48d84d1099a1d6a0c3c5090a0e12f441f85090a0e12f43a581870bf61c644b681f7038a1a8c5b4896f1dbe1a0c33f8535197e18046348e21212507162848507097a2014233896c834f161c2598d992095046e08d884f098209dc0d382b08217012c083810b021e0ac41b48d071ca101ce200807312d6071400389711aaa32fc5a382fa880301cc4b581c5105a32ac0fe8479085a32fa1c6c41714510c262198cbe80e70e6c4b481c5197e10cc039428989860eb20e6c1790a1507164bd835706122d0c448807b000e25c407f909d038a0d040d881cd02f21a120e2c00712e225ec1ab8309112242745a180ad128e0e6c4b487c5025a121c068850b11560e041718cff051102b603d80ff0f8e1eec05689610656071460f83810802142c09681b086af240c4b5818b1b3225a2184c35712f60c241cd8969086619a44bd830906ae0e6c4b4842f08661b04236874f000e25c43e281fd0bc638dc67580ff071a25dc068812d1ebd0e367428f3711f228f44828941013e390c32d435792f60c24003897112d610a465e89ed0ff620342fd851906ae2e1c71b80ff1ebe24644bb848d09523a144b786a7147a011c76b435792f625ac184842d0cd10c2600389710f8e1eec5a28479140203fc0f1899b1ebe3fdc48c86650b2101ce03983a3001e0e345b38973000e25c41ab847903fa07bc07f830886af201403983a3001e1f1465f80891f9e001c4b88623091e105c0684073800e25c41d2838d074208dc674896b16ce25cc03981fd08fa11e41ab8dbf213a103429189f30aaa119e0448cbe80e70e341d98105097617044008e49104d00a6039852b0a4200a4195442184ce108447b44038a0e18ea07cc07b01f20d020acca5d07ba03cc1cf8159068202ac62343f184b2100a0c8c92b1069052e1f8905e82070e6c14881031dd5030e6ef8340811325ec3ea813302961a9c4bb896f01121ccc6aa8b3d017625ac416842d03210226655896f0f9a030c4b9864f18f225ac1e78cab0faa07dc3008df70d023fa42338533082e3144044894b1b86251c1ab88b50e16329a061c96f19560bec0fb860101864364233ccab0faa054c04685fb0c463d5c33f86830a1614d438c88ab18be388434a8e7108f9030e4b78cab03ee18042b187cd08da31440448d691e1a251c212843312d625a405d839b00ae09a40b08d270a1604ac34987630c66030c7fb43cf891e206217dc48f1705075e2c8854682e711b42128433079e25a20a5c14b1955055e3e6890f02ae15ba0a5c1330f9a052c49481fd12ee05cc4b5842d19b611e4247899882e707f4268857102e6075c04681530bf6188c247868303ba142c30086ef0d2a1c643a386b506be09062878e9883af07f43e681d70bf618cc311848f0d0607742858601129635a417d8719014e1cfc71041d78b862dec6fa80df091a04fc082895f0dde1afa0b9c1fd0f9a25cc3278a2b009a1a047f485fb12d20e6c0a985bf10322cf40bc8b7908ce10120a9c7cd1ad9052e09987cd0b9e05cc2ea81f7029625cc327804d12d2015c4a3867f18a217ec6b6414b82661f342cf85630bc2157c1cd814b0fe6049c1d48abf0482054c20481d70a4917862b18c7503ba306c12687ef12061d8c2f9455f826625a421987cd0ac631d42cf85cf0baa07dc1f58479082e023423e8d5506ae2e0c31182d50a16003c41b80f5048a371c246855e8bab1f34247890f0a9602c20b9c13312d610b42e787cd02e6336c2b1848f121e165a2e9cd69195516fe4a58d691ec20d6c21b8b5a8b6f3bb40ee455f8a1604cc23685b7149226fc4cb8121023a157c7ca84771e360ea22dbc24d1156264a2c8cb9f068110d62c88ece85f7105c56d847908fe092c1298435086e0d8c17d8855032e0664060884e8b5f106c73a45a1883220422c6c3810a150e661cc8113045905ce4b58c7112e50246284809105d605ca2c5c5b717c107764af81dd183516263ea83531ea237dc629431f8a1205e434d8d7b081208541758c8f0359045e0bc82708177188c2b287cd0bb614144b7858912ee02ec3538da912d20e6c65580890b161a4c06185d700ae251c5c089f8818711b42e085c5125207f408b8425086e10d40b08105027e273406f886b0b36030c704411783fa280418f847c817725dc3118565086632ac0268973017625bc04487ef1ad21aa40bc869b022e003c07f8af8817725dc655804d12e6188c3e685c30ee2123405d86950dde2e0435a40bb8b86188c2c680bb12bd163631185650f9a162c4b48cab042601344b987ef16f6349c2e18e0301fa240a2c5ca7720351626655801d0c463f3a275c7cf0aa21ffc275850b0b12188c2aa45898aa21f3c4ba85510ffe1f3c275850b0aca11b42de83cb053e25841bd84b30d8a0f0c4b784cd001e243434985890ed21e7423d861f0d0e17e22c4c7d512f61fd418b82e9104625cc2198e668977158c2e0811307320ea461244b980ea06ba08bcb9f036200d425d84b90f9a045a2c1c647020a2aca2c0c07506810c4e0d78313080d15b64878b6c8ac303fc70e45578982137a2a6c61f14ad152e0968a568a8f243c4cd85948a5b0b7c16a8179081111861ea84608a4b17d423b446788ba119a28bc5bb03bb)) (q (ReplayFast.packedGroup 6 0x32fc252897b08321cf400e85710282025c268896901821a543778fa91016204412987f90fee18344de40c1818224a204bc419125207f43a7896f012e03020b0c4a512d9015665f8054815b0e8c2804099808e28f202ac97b12da026400389710cd207f400c82a712ee178c056896901821a5437787d700aa42744b58ceb08f23a1471b837d197a39c443c88a51e6e23e451e8915013e2404232814480ab01cc25e852b07aa06541ba851d080a142c29084af00a903061d585e3000e25c438583df04d20a543718d050b5a1edc3e18375018225bc12084e4818312fc0fe8073026e134437d8e3d1dd2132c060909d12d611e47428e37197a3c42060c3ab07aa11842d98160815b001c4b88073026e258415383a505ea0f944b584bd0a560dd41b4807501821a5437782a50e9a1d0c17180ac818301d438588ab0cb202b62908241036102664bd896d003219a44bb801d034a24a40568147054e0cec39a873b083638dc476888d083638dc5c381f70c2224cc6e2847f116202640cc8197018205b2056c6ef054e051c17a80ad12d6121c09688ab0a15069600e892903da0a9c0d28147083607dc23f8933066618446e283bd13d106961078929067606920f6c929054e07b430881f708362d4c4998a0f1dbe0ccc116c1c913d107b60f6820f8e6625840a3818b12d602b4243812d0a160fec171822c83db24a419d89ed121e07b42fd80ad921e25ac03e80ad120507b67118811091a36fc008852b041e01d402a852103510696487814712de062c2e7806312d6098c25e8487025a07b428587bb0b1e140442e800f034a0ff2131c90f078201f2120c487025a142a116c3270e6201d43e2852a83db12f448785cf0c3a1f1c70e852b0952015200cccbf003106561ea83428173117c05c407d841e08b200cc94712f600644b6807d0bc619a203ec01912da19a44bb81fd05fe001c4b8813707d201f4085909d12d6349471b8e851e6e32f4292410b875601cc09b852b09da10a41ea851d020a10140a18179026200ec025850b12de15042508f05183501f60fe82ff000e25c4039896904c612f4206852b012a01d403e8375032a1ccc39a873b100e1a0c33f847d09f214cc195879d048a042c4b78c7d0e121924234410b8dfa012c0858142832b0bfc37e81fd000e338c0ca81b709f20914128832b120e07041bf85fb0a1605e40d841c196c21a0c4ca82411c4506de5b086430d7a1adc306869717a2005a0cac1fd0dfa001c0258b310286041c08582511fa5034e30881f10d0626540748b4d06320c540f68c7c8033251c4bd896d0b7219a44bb842f125219a44bb81b7003210c484e896b1c523a1479b8e371972034c51e40198c2207dc20d89330c0a265423f8e291e6e0d7451e81c1032a065c00c830e836f2d0c0db4431921e0e6c1ea820f0a3a101423381cc885f0f8c131842f1251098e1318968885f175421786fd129a083c2df442f8c22106c4b48933132a04f47148605086210bc51e45d5802238a403e89688b7f243c37e894d097a10342958075035205d443a891e841f083c29545b992da164600e86688b0f01d4610455f803a25b219cc69504fa319416083388ab33e844b545479ab225aa017c02f001d129602b874e89331264252452b881a0da40494525997228f209ec617027910c60f28431108d148e06f83408a4312f4286422d881a0da41168340868b1eb42ac892106890cc61d5839b07aa10a41e8810504e60cc228ec3d509ad14660d4840500f6240a014c075068206a40bc81750c76147401482df001d14461bc83db09150c4e0b8831283af266c2e6890f03ad141e2b185c5039d12f61d0852c863705e425c81af14d20c6c20342dd8f7605e416e82151af511ae23582b485bb1eec44c81790972111209dc4bd0a0e394409d82dc8a0f39441a582b2897b31745b78c491262376a1a5c34b0fb112ee3fa85ff0c960a1223ec76900360f7a233c48700fe0d02232c003000a03c2229c215091505463848150888b35ec0b8809288570854049442987560f541e9441783fa28047d08e3708fe0ccc21587390e823e6a206c44504ed0da622983f086730da4261427782e21012116c0750125046e3e787eb128d02962e08a1b045901260248947081a25ec3eb833912de1bd42608f7305d2209c3b4876b0ede195c08d89770d2a100456580a5091a124c4b885cd0a8e211c102411b826e1c44421896d0d5a16f44b083cb20d50126024840d12f50126024892904ee1bdc3eb85e517823dcc17488270ed61dbc32a841712de1304690804b0aae143c5ef88f911ce029c086887f198e042408d4417922e1364102404984ee1abc3eb8137081a25ec5e08f7305d2209c4b487690c8e210c4b68c95079601244b78a410a92245c3ce85af1cea13e44d88dbf03c3048c0f040498fae1bdc64a88270cae1954174876f0ed63dcc260895d083601245e7847d06ca2f7c37f851115cd012627084db00922f7c37f851515cd103654b8caa84ef25dc34a8a970dee1f5c655897b05d2209c3b5876f0c8e1954200840d12de13046368acb04ee125c76a84650f2e1eca206ccab12f6152410281330cca0b4c70f8caf0d2226c449444018cae19545ef88590e761b9c1e243398b3e133c4a38a9701690c2e37b827d06160ce41b484c30db21ebc34e8dc086d3236c4708d95110a) (q (ReplayFast.packedGroup 6 0x1bbc26784f3091a292435a87330e6a1cec3ce876905d21b5c41182250caa292c38240a592ee346437786950fe6167c38a85cb0a92134400c89290faa02744b08cab12da01cc1698109014a00644bb889115aa1814742813d0e66239c3ce88dd0ed20a22084c96b02d60bb403240a581b2109426b80a5097e1b6413983d90eca04ac296800e81b300643ea87f5013a0ba441387690c8e1a440778291049902962e58e6509e6197473d4099908605246558099014a04344948571008d029604e80a50fde1c2c2b185c100321f543fa8109117a25b44b482d315d610cc32382e9184a1da40828e631bd21b8a052c019125213342b185c10fea25b44b482d315d610cc3238b45143e029461287b5173e28b406c81ae821b1c2c2658019125225cc4b6896908662ac2084c96b12d2062c4b640998032210c0a487d5013a25846558099052a042426589791b421f143b482e9084a084c69481310809042604e870b12c2170414a80190faa1fd404e896d12ca25ac45e8222813324a42b88099008f25cc4bb86ef00321f5434a87f512da25bc75984c1062e1dac0ee898115ce203439d804710421954200885303f22b4c0868acb10f6051408484651da9011e00c89770d2a0c5c3b584c10fea1f543778eb3172a391406a84710aba156c0238acb10a6051424b8ea88133067c00c87d5099a1fd42e087f3146a3e7c08286470cba0d4c5ca8f510ed6084c2128019125202744bb896d12de10dc04c84d70a1601fc233851b06e902660f78891027a050c3028098842700644b5842d12d9067e4bb86ef00321f5434a84cd0fea1a3c3448f9f033e084c212845d08b625cc174882701261dbc3b580950801093622d81de84470b4c3b2800f02562cec0b98bf083bb07bc0ee4213833e24a44b981e3003225dc34a809d12da25bc2608c6d062e09cc3b4876b03ba03bc0efc25906a9077600c89770dde2244423813d0c0a11fc71080a71c81067e0f1801902d725b44b5909d03bd05a62c08a68816f00dc4b8408583b63d6c7704037928e02741348491049e182400c87f50faa25dc0998037010a134424983b71f5e17645ff82450e661cd439d832b0646347459c857905e62f2c16880c5003e154c1e288f9111a2284464892912e609541c48ee50446191c0b4841f00f63094699800f025625a2042c0190266093c1348037010a25bc04e84910e2a24a405b8de712d102de30480190fea1f544bb8bff0e661cd439d82851b660eb43b4876f0f3a317c2998bf8810b25bc304801912ee24a46a38ae703ba07a439a8c57010a25dc304801915ce1cd418c8d47009a0e943fa87d5013a25cc10984bb02d6098c1e2408592ee182400c83190fea1f5404e86950dde12ec14283c51b66223445788c9075a1b640b4841f0ede0a0416b8d32806f09a4127860900321fd43ea8977013a04dc016803712de1bec24983b717fe1ac439a873b12d234745e58b390af20bcc160801f0f6202dc1e288f91fba218446d8389044a41ec1dc8daf098d00de01683e1013a124400c87d512ee1c540318dad010a25a40cf8a8b04e601340078973049a172401b86951286147a134c0bf0031098e464841e84a72efc28b85b4849f006409987f08497024c12c840684830d34231409787c2025a0a5ce7f147900d65268b730b92256c01a814a847f0064114c08912d9083e3f08ce51729025e108809683bb03a40f8857682d710f451f8ac10452160a067c85313de222c0b580ce82a30e943dd8150838310f458e89e5102e239204ec09d003225dc0ee841d14e506de71a8972813b027400c81dd12ee3ab4102419992ee1bbc6f386a6813b08fc494801903ba1fd44bb873d0faa2ffc57385ff0c1a027412786fd13f6358484b88e70c9e19e433b88dd036e131c690409d83ba083c11f89770e7a3e844b58947013a064e22683db0325040e0818170813b25dc0ee873d003208fc4948ad50faa3e844b58ae70c1a17fc3fa8bff12e225a402681e912e6066412081c112de0274125825305f20c0c17b826305061a5c393876d04d227da141c1fb0c0d09a67c98107050e2734739426380321f544bb909704c627ba04ec0190faa25dc35b809d0d7a1a6484b8ed504c70f2408389cc848325dc39e801915aa2b9c30685ff0faa3e843fa8bff0d2a3ea41af86b504960bdc1e6885311f23a644f7888b1f26041c0b58283139a339a0ccc01912d201344b989770dde0704353403792ee1bbc353895b033200dc5b9423f83ba083c00c87f512ee1cf43ea8bff12e2243c11f824f0dfa2b6c57385fb0bfe18346b086bd212e123432790f10b2908fe3fa8bff12e2243c1088947005a25a47d0804d12d625cc2e284c500ed083e00c86dd12d9077600c80890fe107062b187ef0992170c0ee869b0d9d064e08181710b49031e0d588e680db1bf476181f1141e184436a8da5166a317409f8d5d03821cec29d88f110ca221c0368193018e17a2105c12d0bea06b20f6c4930641069651e886b11aa354a0cec19d080d06663868bac832f171411f8d170416058c52c82c520bd052e031870d0296058a0cac105021e257c4b94171840e10aa0b6c94f005a26120a5ce7714b2052a060c3ff07560f6c7758271073605c42228a5908a5026e0068c8e8033210400c4097921e026a00cc01912d9015655b86f08033015400c866912ee) (ReplayFast.packedGroup 6 0x1db417440c38032011c0f487f50faa00dc1c789e51582030c39283f3020e34cc0d58888804700dc4bb88c3118a235c42986971aa61adc011849c822325dc4ca80a50187006402389e5187628fc19e891c816f25a400c87d5001225dc02386fd08da013405b843b04fa1bcc2348c5b1f2609843b580a5049217fc30689ee816f002404e80c3016e0dd425e896a818700643ea8977008e07a437e809d087a279461d8ac1147e2c7440b8275020e247458f87350d2e213412886b6816f25ac2368009026e0a9c04e80b70bf6046205bc491016e081c10a800d012629a41bf838104b2073420340b787ce04c204bc03712ee352c73e86b4801b081c10a854514d2024c12c819d064d00260998929012e027410883dd005a0dbc05b890f0922122c22a8a1708ae01d41a081a9025a0614004800d04d902de04e809704220dbc1ee8019016e1f742368037008e26ec4c884910916109450b809500ea30844d4819f19120ba45ca8bd70ed638f462f40979252025c01b811c812f24a405b81090032011c0888969009a243c10880470032251c4c68973012e17142b184cd02c6345c06187b504a50446084897b016e25a409c811112d5047608e8970816f02dc0848929013a08441ee802d121e24dc248848b08aa285c22b8075068206a40968b17030a16c474982ee816f02dc099c109125204763e6848f013a08444878341023a2e7c57c856e823b123c2e78156816f24a408e8969008e006402680b7121e08444a3898d12e6025c2e28563185e2bdc0cb40b7816e011a08ec11d125104c60b4848a825301d4534411d92f625a4084846d121e011c00c87f504221f5408881190bf618340d6816512d634cc4f28725038104664bb804700321f545738995014a1cec0e04111921e084404e846d07d602942fd8394814b00643fa80470faa02744bb880d15ce265420f873b118a23040528852821325c401bc571006e093a04fc881013e213a077c4bd001e240c0ba8d7b00ea03ba069c21b14bd00d64a38973006a25ba04fc27507220462032c4bd001d00de04f8037008e25dc03280d3125101964948037008e18244bb80190faa1bf4573873b0e6a1fd44068571026602740f6806509760a1455783c518be2324038841e81df08540d440a58c960e2204fc037003215c4099809f12d900de2b88037008d027e00c8977008e1fd4304880d15ce1cec39a8733013a124404f83dd1c5e029420a80d992e631344b540a587ba011c00c87d50fea182468e8977026e15c4099809d0422122c2128a17102e025403a83c510920cac44a88ef048a08041db8cce813f04dc04f8969008e182400c87d512ee1bf42bf8ae70e761cd4026804712ee04dc00c87f5014a07b419c40bf808e00640c68e810c96300463e40a5808e18244bb80190fea25cc0f68285064225bc323848d18de1c242e484f30f1e167204fc04700321f544bb87f50c1234744068ae70e761cd42b88133013a25a404f841f0876070204fc0470c1200642b88133118a231c42988930c96334c4eb820080ff1eec44c844480d30c4c2a240658dfa094435886b3068a04a442b857c80930f7410c85d1043e13a44b980690e05011e4218019017e210c04e813d1336011c48789b10b9a04c400c8205100a02941ca85490211011e0248131003225dc37e8205054e04f43fa8805108615c404e892900fe17042e583e912e6011c4b7804b00ca027c4b48433021e2d9c65785e5075e050c1c9847509e9027e51d80d880ff210c09e809d02620814494899b00ca044403f809f0b2a030c5cf80ef03620dc412c81790ea1027e04e811c80ff01cc4cd84bd06ea027c2ca821709521434541406592ee012409e8131040a15c400c89290dfa266c3fa809d15aa350c5d58e851a4a1ccc39d861900ca176c2ee896b15d63b9c4b48425086e135c6f5850b00fe150c298848d1cf637244b7413d82620124421801912ee05ac4b68ad5027a1cd46a181f30c0a25dc00c8a3d10560794423419f8faa10fc0b9c76f05d103664cd8d3b06ea25ac04f80d901dd05ae20d896c8263210c11f411d897a0dd2047c08f0101044669d896a81b309645f6845b0262101a04fc341035a01ec28640498092251a04cc7d5175628a44c04065803225dc20889ed085a01945a38bab0e760fdc23c4049813201242e6806309fa12a404e89610e2a25dc0a4801910861f5405a84bf091a027c4b680d904de003c07a84a1028e0bd44b588ab12060474285861f14ae243457b8f950809036634a86ef1492091459082c88093027c04c8149040a044406c816b00321fd40a389730866012206cc11101b205ae00c8189028d044620d80a481b300643ea84cd05a603643238d9b172903662b185cd1f4e30943da8110814b26c40eb409f81320e94421814712d902660a48019108602744b0809909a2152438a809f01b225b4052810d925225cc4b4843305b102962b880a481b31c542a484d1013a25842b88d1912da029600c89770dde1a543ea87f512d22bac21982e90ed21dac3ce873310121ad41af85dd0a2a3a6204fc0990e2a172c2a48019108624a404e8961029232ac1d280a5040a01cc4b9810d052a25944b582d3117a1d94007809f01b205d454f409f803225944b5809d112207bc5a28a290d3e05cc21b89e9020a027c0a1410d80321f543fa89770d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b9c4ca8d1d0e661cec4b4801709223194379876f003e1344011871703ea07140a5401f808e00643ea8db30509005e4bb8001008e184400c8ae70e761fd43ea8d1d132a2e1c37e82a712d225ac02689730ac617143f7808b020a005c4b785890c8e192c2da83c511f212fc5bb823119ca09e41d74017808e00643ea81510bc10026002896912f600244bb8001008e184400c8ae70e761fd43ea898d170e25ac0dc8995009a25cc4a38017003e008c0f181f500ee109440b881305d1008e4bb8001008e184400c8ae70e761f544ca8601141e1a0c47c853918d233940b9401f92ee1a5402380190faa25bc1428dad1b662c8200bc5c5008e00643ea809d084622f43f7800f0242022a004c9770df61bbc02380190b4e00d2002c96d107e24a4002897b002e25dc00c8047000218447618ae7132a144c00440178032011c00081f1013a25ec4a38611170e0f6c5738a2b12d6059c39989730736113414682b703b600ba002c96d107e25ec01b89710002011c308801912ee001457387350e76007c4b4892912ee1bbc00c87d5008e000430887f503e21a0c5078601138a0f1445088e711ae011c00081f112ee1a5401b809d003236cc63e80170db2028435c8225028a039c12a401f801224a200ac04309bd00264bb8047003200043ea8e8f0dfa18443fa8037013a07c40368da50d06180468e80e113de09244a280be800b0004023861100321fd44bb892903e200143418ae70a6a1cd470a89c512d1001600080470c2200640f88e1514560012000c0010032002440282288013000400c847b008d00163238014800320fc000400396ea2a22000c97b006e25c40018005013a00643ea800912ee011c15387f5074a11b400f8491004620244ca80a50e661cec0cf8001050a19fc33e84d10e2e0712000c3a5008e0064327864b18be25cc0fd800080470274004804700321f5423683a5003e12443fa80370bfe1834011884910c600f45ca8f51007e01bc0208e9900961c7451e894105050106023860d0bfe140c45689770d2a1bf400c87f50faa02745248245049227bc16b86b5017a1ccc403832b064601ec00782df12d60e5c1fc80cd0f6500fe4bb80470dfa027401f8d0f0e3a22ca01ec3a5008e0064327867912e600063f980008047011c30685ff12ee1a5400c87d50fea1cd4742876b007a0f3417483370045000600c80470ca6193c01b88531092140c44188d3114e0004020804b16623d540a140418032011c32789730c8e25dc34a87d50dfa00dc6d9896f093a1b641d48a4904f60aa480f401f80321f544bb80470fea007c40489951a3a1cec02083531ea2275c6294041803225dc02386fd013a191c327864b002a239c02582b111ba021c4a2401f80321f544bb80470dfa1fd401b85ff0c1a010439a86971d0a338c35b8251003e2e547a8802319120fb44018097009602a47b2884b015e0acc7b0886a8153032c0628b14812f25dc37e804719c600dc04b81a501963c8a011c9770dfa027420f88bf0046232c025871d088d007e00c80470c8e193c33c801f002a236c0258b311e7e212a020c0470c1a17fc00c87d50fea239c46e9097003f006402386470c9e19dc2638d21002b25cc60d896e8003000401f8d3c800b000c04e80190fea002402387d512ee04dc4a38199000a00544b58c89033e00f40208ae70e76007c023809d0032192c40b867f084a078c288404180321f540048047128e066404e8137002a25ac01e819f191217fc306801e807b25dc34a80190fea1f5439a8e850ed60f341f782e8803f25dc34a80190faa002402383db074a027401b8a3d10a6140c04a81fb10f6229c50b8511040e43ec082813f139a2d7c2328db3048500561ed844d02061442002c09d07b60de400c87d514ee0a54549870b06da3afc50b848519e60dd400780750352035c6454003821225ec4b48019008e25dc00480b70faa11b401b80030d2a00540028ae7014a1cec21e8ac113b6205c063401592ee1bbc34a80190fea1f5404e87351d0a1dac1e68adb06be1b5c4f2822b04aa107c44e88c4800b011c30685ff12ee1a5400c804d0fea1f5401b885311ce23e446b88dd015200f43d983910726213c00284970082007c524400592ee1bbc00c8047009a00dc261801705ce292400a8142800711b400480b70032011c4bb87f50faa027408885fb0bfe183406180030df600143998735212e19e408380df027e06544b7410792d622ac0068467039a06b201ec1ab10e204fa002c97700061bec02381110bfe030c3068019009a1fd401b809d15aa107c46188c51182232446b889b10a61a5c00280a9002e00f435d40a9808e00640fd8679041d001600c87d512ee00dc04e849d0d760954002822711761eca001c047022217fc061860d003225dc02687f50faa00dc08e8735100e425c47386770cf2235c46e84c70006005c77483c8800723b445c88a91142239c00c87d50fea25dc84b810700061ebc35c803d802a007e00f8144800700643ea8003088626e4174400380060064023897703d21f5404e8f35050e0d9c01e83b5015229140a241078032011c4bb87f50faa00dc04e810704aa00141138b0a820f00644bb87d50d720aac3d78699020e3e4c14384430765047600c804703d201343ea809d15aa107c46188c51182008c46e8853098e3ba44378ce50233) (ReplayFast.packedGroup 6 0x25cc69f862b003e25ac65980bb016108de494801f037e349c0398cb283af005c14681d7001225a4026801f037e08dc6938972846f237c11b8d1f01cd0a360eb8969009a02dc0df870b018e007c00789730fde349c1d180e312d5075e0eb8016801332ac4b4804d12e61fbc00442898e02012c26f42879c3a007c096854b001e175c0bb840b0bf1032e2c680ca850b16dc08e420b82ea30320e2c1c50cf906be2b28179041617e20d3c179035d00060d3800084eb3644000419188420002002c005032109be275800084db0b0c000405380a60002135c293000108ce119800084d3245c00042678a7a0002064c0c9000109967af800084c70cbc000417f82fe0002130c5df00010836106800084bf0c74000425d9366000207dc0fb0001096e170800084b30b94000425784ce000212ac5510001072e0e58000847308e400042518b8e0002127c6c70001093614f8000849323ec00042438ffe000211fc25f000108ee1eb8000845f24f4000422b800a225a114c25b0001089e1e18000844b155400042238cc600020e9c1d30001087e726800084333f3c0004217881e000208ac1150001084e7458000841f16140004209800a0a6a102c329000107ee5bf800083eb14dc00041ef95ca00020f6cde300010796734800083bb2da400041db9ba600020ecc7610001075e11d8000839b340400041c1954200020dfc6a1000106f65768000837330dc00041b1800a20d20d5cb0d000106967f58000833b3264000419b833600020ccc6030001065e5fe8000832b227c000418d9aea00020c5c729000106264478000830b0824000417b800a25720b9ca99000105ae825800082d3344c00041678b7a00020b2c37b0001055e0de8000829b3604000414b9a9a00020a2c82f000104f640f8000826709ac000413184ae0002090cadf0001047e8138000823b3fcc000411b92ce0002088cef50001043636d800082133c04000410794da0002081ca65000103b6758800081cf316400040e1956a000206ccb330001035e322800081a3001469740cd8b560002065caad0001031e57a8000818b126c00040c388e6000205fc749000102e63648000816f097400040af84ca0002054c70f0001029625580008143001424f409d800a1d1204bc7570001022e2568000811312cc00040878d8a0002037c6cd000101b6352800080cb1a8c00040478796000201fc755000100f63e58000806f128c0004035894e0002013c7130001007e3e78000802f007c4bd801712da009c02b8035000229dc35087cf0c060f7c5ce86e10dc631dc01b84cb0ac6049c2e28adf0ce60eec69340378002180c3e784a71c9a173c57283d6806b00044b6805714ee1a843e7860300a625944b5803f0622142a016c1d908ed009e4b6892900e600d4013800114ee1a843e7860307be1b8469380370995009e000803512da24a403986a10dba00b40138917099625e201aca77001300d4004401792f6007c01e8841108600043e7801714ee011c2538e4d0b9e26845ab4047800225cc32787f50d42132c1a987690c061b82020c0010f9e149a01fc0010f9e159480d403d80021f3c0178841004f000430186a100a624a44a38a770f9e1fd43ea8035006e25bc025870105fa09cc3c983350dc6142c25f84cb0ed2176c2b2901b1a42137c2cf882512d61104209850f004e2d5201bc0010c061a840298a770f9e129c7268ae50e66142c7d08565045d00d6000860312521a843e788a3079625d44b78a7f048a012c380848d04c2137c1398dfe805f000407683db02f5007e00f897a8047171414e401f803e24a44b4802f0e9e008c334874f006e00d400083bf0d421f3c30183cb07be25d402981bf0dc5008e000896d0f9e10cc01185cd03160b4c4b1896b1a9a287420d8064805f2104017896910863f1c000804d12e617142b18adf0fde1f3c487856d0a9617ec243850b1ad625ac4818c22805f00bc42040378002393453a85cf0892097c63b83d6806b00043e787ea805f25a4421802380021a843e7804d12e6158c2e28adf0046073c4b589031a4d008e4518000803f25ec00f80010d421f3c4b689690e9e01cc0c5896b00460efc3e485670aca03443ac800f01721b6c2854023800204dc4b6896903161d3c4b580350312106c017899b004600dc301810c806b000435087cf0e0e2bd427588d1117a003c1df8ba90eb1009e000880b1cba1ccc3a0802714fe23742469076803f007c01a89691082210c00086a10c06014c3e78b871f8e01344b583cb115625cc47d817f0a161fbc4fa4035854e00d201bc0010f9e17042b1814d1fee25ac481802c806b25a44208843005f0004350860300a61f3c02689730ac61fbc071896b0622142c0968d270786240c1ba8f5e805b000435087cf1a4d008e000840f0eb2393200fc01f108200247e38842803f25a44208843000200243508603009a070c4a3897312d6158c3f7801980021f3c57a89030f91002608d8000800b1abc000c005008e006400090b50111001601b897112da002400283a712ee0f7402380190faa00043fa8611003e008c4b9864f1e062b9c39a873b0509008e02380010b3e2e1c06c401f8002011c00c87f5013a24dc4b584151709005e01683dd0b8a31ac093811f0b62327a004c96d107e0274002897b0002011c30880190fea1f544bb8009054e)) (q (ReplayFast.packedGroup 6 0x4640038b25012625ec1f580010faa1fd43048d1d17fe359426c8929128e25bc6bb8abd0e02012c20f88c301b6237412284c7128a138200ac093002a25ea034c1031d21005600087d50fea182468e8069002a1364494894712d625bc38080db048a2b8c0388aaf0fb104663ea8001000e1c2453b81bf023225c44bd87f517fe01a40da873302521c240df897318de303c5de8769001e053c4114129814a095c03741198062024c4bd87090faa29dc0df87f517fe06d43998709037e25cc6378c0f033a2ef43b488230c8e3b8400780a500de095c0d08bba80d318246b5896a801301a42458a6900ea14a425c4007801232ac0034115883239d206dc0010332124405ac04703a5001e0048669000e25ec00085af023225b200acae70e66036a003c0070029010e25e839501f2137200ac0090cd1001e05a812f023200044b88ce912da1d3c4b4897b12de04a44a380071cea10cc09287f50e0200440cc804715d620943b480150086167c265811505760fc2021c1bf12e61fbc371827307620ebc1c98d95038e2e4a00ac04703321254021801509c612fc299811506e21e7200ac495002904be0048119000225c44b6874f12d225ec3328129024a1fd44d8854911562bac32384990d2101a61b08a6900d104a6269896c816b02d408c874f0329049684e8e74816b002408c800112e21c2c4b6874f000e24a412a804700c6152405a89610dbe0b2208cc009108503de0bc8519025206a2073c1db0c75002600080090abd038e05c8087091a1ccc3048bb117fd00260048840812b00dc03740098002157c41f8008812700044b84009801200c6000855e8013153c018800880f318243fa813708da1f545ff81d51bf2225404a400980f2039c049800912f61fd409b859f08da1f54000897112d218246a38bff1f8e0c0439c8741060a07540cc80e31bf2425c473896f112a23742638095128e1c041578279046102563ea87f51a3a084409b846d00ee0e1c2128a6905d202543b482012231039e03c8093001225ec1f587d500021fd47e389710c120e2c6a38bff1a3a0c0439c8307125225a40cc80e312de2af414189ad128e0e1c067c0cf0c96071466940cf91f228f40678ce5072209fc1d840e3833206fc264819d190e142c01b80d70a7e09b427b82b902a1024e004875f0a9e01e407387ef0b3e0024049897b07d604dc3fa80db08da1f54000897112d225bc4a386091a3a038c072870101b611b43ea8001037e066424881d3048a2fd425f8b77069611ac15740e3800225c43ea81d501c5039e004875f00f2167c004809312f6036c1f5846d0faa00044b8892912d225bc4a380b10c12351c62b89ad03d21c04071813b0c96275a06dc00104aa0de40dc824e81270b540d5825506f2093c19180370b450026004803180020e0a004c0090062153c03c8569012614242828001037e25ec7e381790332055c3dd8939031e1024227806f20ce0baa018c54f001214142cf85690126036c03c803108da176c1f580010962038e3ea800112e225ec4b4896f128e351c3fa8701068e107c46188c1119223742638b770dfe3394753811911d9036e000870b06f20f8406d4093837e17243848c0f099206745058351024a41240c5809280f301e44b540db849e07ec25b407992d21fbc0df819901c500c63ea897b0fde00c403c85690a0a00040df81990922055c0e98899047e095c807890d0dc617e43b4893e801300041c1800101ce036c07380090be217b42f785050d36153c3f787d512d2066409784c9030a054407b412f800206fc2ec8c2502ae04bc2288938830b061410e800e81cf153c00080e7001217bc3f78031039d039e0008009096217b42f7854f001a141400081bf0fde00c41f380790bb230940cc849102ae122c03f84511c0200a2004c0010706002200bc179063608541038a690495002600080090a9e005c3dd80db000225ec7e3831f02f213ba06dc97112f625a40f3896a802f1f540008505037e005c3f781bf0ad21f2428280010e1607040de8157015e003c607890301b61da42fc864710463b346da40098a9e000400487b90f6a00c407381cf80f217640e741d3819a06e6101832a81cf00c43da800105ba01e4058c971125225bc5a6894680f306fc38484c9033a2fd41a48491064500c62848001037e1c2c12a8379049e0cac19182030062303c0ce821d069a2c64007825500f23d3c2408efe8013153c00480010a0a06fc00bc0170332055a00bc7ef037e1c242648bf50371002612a81c08003005c0eb800914ee02c400080e68163005c0eb8009003e02c2004ca770012007c2b286231afa074c1cf820d001d03de0df80f6841b03f413241d7841a075a11bc01f091e15b2106c0171956153c00b820d00121714142823681ef0cd42c580f6846f158c0e7c969039e25aa106c0090b8a158c090820c843f123c112421792d225ac026850712e508360df87ef1a1907661198909049103de0df83351b0a1b82004c0171956005c01f800901ee083400f883f128e25b40e8ce9d079d03de00f80f7021a0e7414c823f059615d46be40f7837e35541248a771c3a003c1cf81d2805b0e7c2b180f702563b8401680dc81ff022407f804081ef007c007812d01ee074402040098012075e65f80168013005c0eb8009046e24a44b4828d043e085c0ec8f3c851b) (q (ReplayFast.packedGroup 6 0x48401c83dd00be1fcc0938d9901a500e6000825d0ac607d401a80390226007c63b8227018100e600f86110fea2eac4048c77083a1ccc11f8168800725ec00180091252009e70a89730c9e2102002c971125200144b4400392f6167c00484d100720e940138003000218444948971128e1f5c07481f10dee369409f8c570af5000e0138039001225c41ed87f3125207c40748b87000625aa01cc0090b3e009c4948971036225a2013c00904ba037c2e185630c22009c12e80df0b86158c49480a903e2011c5d387bd01c1009e30889291f8e07c40898ba6804b007c01a85cb133603ec2ca85610b2500264218009004a00e44bd8211026e009c02f89730376210202fc3dd0fe6049c5c485c900be25fc428402780021824013896904fa2104024c0010dee2eac3c58ae6804f084401389468073002401c800907ba0844248848b0b0e285a01cc1cb018212f418680ef014a016401c4045851e0342012c025000201241ee8045054e08444b8801f006a173c4878e05034a152c274815d02c6091c2438b1700be020c0d44037815200da02dc3dd10820844626844d022e11bc24581e106ed012602282a712e20304108801f006a173c487825d1b8e06942a587c70ace121c28581351e9a056c02f8444808b084402283a507ba05b400f80350b9e243c6e38e0509d205740b187c71c3a048c02f9049052e285c1e84045842202a4013894f006f007c01a85cf121e04cc0f7823a804f000405483e100c601dc1c38054804b08444b8801f006a173c4878239045e119c2a5856704a2032a004c97b00920094004896b05e2359a012c025001201244bd80010fae182401384d108da24a44a3896b0dee1fec5ff8733006e09145578841033e322402287d910b22a8c1478cc711b20282022c0010c121bdc3eb8aaf033e32243ec886b096a0aba01bc001004e124405480cd06460cac0948109091a366466080751796285c4b983d902562b3c16d800e804f009c1bc825507b60b1c77f8291142e05c4288402580120124012897b1e4235943fd896a804b002402480c112f60de400086090fae09540138969125225ac1c78c570ff62ffc399832300de04244f1848d01862f2c551857909e2139c4b980eb0aa616ec2da81050c8e0ed41d989d7050210e2004c009006e045c054804500b6142c04b853f177608d427f80250f39016e226839b09f63d347a18bbb00b61112022c117089a0e6c136850b04e213ec7a18175001e029403740378012012401b800112d224a40228946806f00dc05780b7004e003c4818175031e3d3471d84450812016e27f8180806f016c013857101ce25ec02d80270ae21824030806d00160a2c04d8171068200dc041850b1dfe120427d406180b609b4013850b00c201941b9838501c61eec2224037806e01bc399852f0a463a1a030c001004e142c03f87bb1e9a0a94030844480b71a6c081800102f21a6c284802700d202440078a5900b60b24152860f1ec501a60bc8509004e01b414583a1088a0e14030860f0811002602485710012113408b84d70ebe001e285800d000d00264bd8001009201a41f384d108da25a4494894700361da400b8009048a0daa00bc001042a003404a8a690ebe005c150823d133900262b880d70ebe0024136863a81af18241f5846d0bb603dc06f8e531d0e107c147871b0dd1025610a820702e229a42a281de80d30de412a809500fe12f4034407f8002009c07187c5012605e403f4049809225c203fc4091af6278c0304069800209541bc8027113201a403f409584aa009c1bf809480d30a940304049809225ec034806d003e036406d8559089a045c27d80d70a15036e39981dc81b301b411f80a9020d01c61d5822880d300d400f837500e2166c243812d0a16019403440718f861594034c18d03b9013e01a837500e2121c096875f0a1601940ee4049809211b40278069023a0974243812d0346142c7ac80c1800225a4493894680d3153c060404f80d2013c060c00112d224a44a38973027209f400d810f03663c8c7d68651067e2c02049c0650a1501c600f859b0f8615940ec8e1c8093088c024807106ea00a47f3812d031a0442038c07104460dd401485fb090e04b428581110e66156457380c080e30f6c111802706f2095407682c7020e3bfc00782910f7a3a8a014c223006a007c01440698a9e013e1ba825c8093088c1ba825d0063153c4204029841e166c0578e1c800f11341cd84d504e209dc22281750a8a00a40c88100800300c40038001008725b400e8caa806320fc00340158c2a3a1c06c8720800f0054003800112f625b40278668802b001c0008015005f25ec2d7896c802b0054003800112f625b40188125022a26c445584990085001e420802f002a001c000897112f618547e2800112e224dc2a3402f9082210c3ea802f000225c44bd8015000e1fd43048bff17561ccc4bd87f5000225c410883dd14ee06fc0cc81b506da25cc0938c4d12d6104c24880db0916095c50b8455001e01d41cf80f30ad603740bb81590806109a017c02f108100e612b8038805f25ec3ea8015000e00044b88049002a001c00089710fea1c2453b81bf04c606d44b94015800200ac420800109b225b44218001000e00c408c801501620a5438581cd005e0b3c1ed84cb0f763bbc0f28068802b00c408c80150062) (ReplayFast.packedGroup 6 0x167c00a87f30ac60bec11487c9168e0e342e9896b06b60d8c21b80bb02d6024c0378633015e010400780df017a3cec09f4021843e09bc15e40058006000400b89290fba1fd40068269099a25bc37a800507d2001c1698eb3128e012c01389730982233c2ab8d210cae143c6f58cdf06ca07e48868021056a3424492822a804f007c3f9816f004e1162002c0011252003413487dd12de1bd43fa88050ae2005c016800705a62d0c7598e5d10161d040028973098202641b18bdf01a90016000820904d2133400f87f30ac6120c2e081831fee19740078275000900b6000820904d225bc37a84cd003e011c0b3824d04aa258401e848d0112021c0078693030625cc2ab8afd0e3d006e023801f015200f40274017800600ac00b897b1956000c00b897b000e25a4219803f07ca0bec6b4801b02a6251c04681871c55006e104816712c203140b280891cae00d200bc00112520034134896f0dea005c00d89730982001c4b484330ae5006e00087f50b82001c4b48aeb128e10cc3238358802f0004001800d04d225bc37a880507ca005c4b9874f003300040b380c5091a00ec2ab401780060034402874f0002158c2e0826b041209a4266801f008e093412a80871c061534049400d8006201423d400792da000e0018842800b02dc1094003908220fc002800d000225ec3048bab15ce1ccc00189c1083a25ac02d8969000e251c13e8048800f082403c400380021f744bd8609000625bc57387330ae204dc266846d0922005c00383dd005a0214626896b1ab208442458a1708aa115c03a8145001e096c21340078002251c3ee87f50c121bd468e8ae712d2013400d827d0ede1dac00380e5003214e466e40198002006c3b7827d0fba0d2c42a8cd9013d001e00087dd0fea182468e81d5014638f40684005800a0034001897b12de24a43048bab15ce001c20e89c1157a25ac0c98946800f0004006800312de24a44bd86090fba1bd400c89ad18ae1fd468e8ae70e6600142b8846d002e02c44a38007009625ac0cf88b6803314e45fc4007889a045c26b8006802f000c1c38030800b00043ee800d0ae2000c4bd896912de24a41a387f50c12351c00281e9135a1ccc00b8209070e00c41c582f106021ce41838283019d003641f897100320034000800307ba133471a802d800225bc7818972801b00cc0068018804f037c5ed400d8002000c4bd896f1252251c4a987f50096003417e827b004e17ec016848d0072037c0204039800218342ff87f50fba31745988e39078d00b6000804b0512138c369867706a5009e5738abd175500364bd8929004e011c00640278002000c2668e1503e2009c32381430ac61fcc7d2400d80021f74001896f12f61fd4494800d12d6067c01689730982155c0be864f1dd240ac3b580d4805b007c001856304ce00043f984cd06ea00e4243812d0a16024c119802d001d00f6036823f010d00e61ba80010fe6158c26680ff0082003c0458d99005a04ac77080930bea0372006c44d09ae045c0bf800d0a160dd4233403392e200cc00c40358002007c12a8167018a011c130808900ce118c8384033800208241ed838703361f7400184cd12f625bc7818973010a003c0b980c70f8a0ada00cc83f003200cc01a897b12e2251c2a780c10c223a3c00f85630b8a2b9c20e81210e66240c0bf8c77001e07fc2cc8b59030e022c2f8850a806b00cc00c8001000613344bd8971128e25a42a780c1003e1714487856d04fa006c2b1854b04a617ec24387690a161ef402480bf02a900ce00c8017802e000c000897b128e25a44b7892900363b0c70a876f21c5005e1f380010006254c236897b128e25a44b7892901821fd400d827d03d21da43b782fd0c36124400b87d9134e122a00cc01912e100c612a8209016900664bd87f50a9e08241c3801907c207ec01886111d1e2b9c20e873304aa090c19580c500ba0202018c0010b8a0f8409b8563000625bc37a801f0fba11b448782110ada152c2cc8163185e17ec243850b091a00ec1968d1d0e32138c6348dbc803300041c38209003e24a400c8ec31f8e14cc02382550f3a0c8c1308240803300044b48003041200c40e1896b070e007c00c837500da02dc1d0828b00a602e41098171086a069c0bc8445080a02ac2408054803300044b48003041200c40e1896b070e153c2b1801f003200cc2fd8487025a2b9c059850b0e66019413081ef0f3a031c05b8d1f09fe240c0ba8408806700041c3800301fe240c019821500ce3c3c4f182cc806700041c385a5068201540558a688033082400f8481091200cc243812d0a1607bc032826109f600641058d1e8067000c02080ff035e06b4045850b02ea13ec007403180020e1c001804702ce09541958089064601d44f180670591000e41f8002802b00d401e8563023a09743f986230c66024c28587c9026200cc6cc40039086000c4bd40098b9e00d401c4003802a000c0048031008a107420a897312d60e6c1b781e320be283c3278368808b18445d58840806300c400ac01512f500e6054825e802b000c004803900021f5c2e481370012018402283dd00be1fcc093865f0436297c3e28d9900b2057c06f8033002a25c2022c59f09a2251c42080010fae18443fa8bab101225a44b8841d00361dac1858c8d0089018600488411f8e072a01cc5c90ac6)))) (q (q (ReplayFast.packedGroup 5 0x244bd848f04310056004801512f60894004897b002e004e00c80130042001c00d83091ad100860028019000e002408d801f128e015c1048167031200f4045809318ee188c5b6854f197d006e0358004803300244bd40158012087c4bd4013801225ec0028007046e32fc4a38973009a051a006c08f0649002600280030012243c006896d0c2207dc20d8b53108e0cec3418a0f1c52203471b835d039220f2006c0050012243c402800d0023000c002802512d90036001801b12d90026001800d0012004474e896c8023001400180010fae1bdc402803712da133420c8925192a00847148e371cba07ac4b78011147a130413d90ca8023000c00281b70e9d002600087d7001a1bdc0038019001207dc20d8b85108e07cc19d8a0f1c7a1e9c3fb872303920afc04e4009801a002400080050fae1bdc00c84c1172e2ddc0038015002636fc008807d0a561034243812d00ea244c28540138002130437b87d702f6004c3d486511c89005600087d70dee2e5c3fa817d04423dcc327817b0ed610dc2388fb68013003415380010006001400484cd12e638d42b185c5002a085c1f18121097a008c007402780060014012c4a5128d0036006894700060014402816080431d0430685a0801b001c006801b883618440fb893308fe1a0c0538333045a283a006c00d002a007c4b98019128e000426086f5008e08244b0816704aa123404384db0d2614cc653831680330014004896e802b00040028009099a011c00f81130ac617140908a7d0a961664007811f07f623fa009c00109821bd43eb817b0f4e1fdc18b871f04f61b92002c0030056008400d8007003224a40008003002a001c20c8805003e15c43eb800500e607f4500874f028238dc5ae847f082e0eac4a3835b06c625ac0f68b030896397438e82ad039217ec3068e310026037c014885f10f203c4028804101fe02f406a811f04ea0fd44b94015802a00860028668802b005400dc97b000a32fa00ac007002a00662f18928802b24a40018001043e25ec00a802512de0014266839912e6130437a800700e600644a383e90042012c69082890662255c2878dbf12d6349465e8dea8033000400186f5005a0f9400c40159252000c003800500e607f400a894707d2006c4b7804b0286041401083ab02160f4c6df8fb4804300044a3896901821be4295840d048a01d409e4015808e007c002820904aa059c0b2814d007a022408f8375050d0016001802b003e00144bd8cab007e001c00a894703a232ac10f8153002f061c4f94015925200144bd8cab000e07f401f801f002e082400a89731fe228aa00ac929004201cc0fe801f074a) (ReplayFast.packedGroup 3 0x384472e86691756185c7104015800a00044878605003e011c11f817b01921fd4038400d800a000c000801101fa001c009835701ea003c153890f074a05040608047047e0b7c086819705463314006401380260014008800701ea03f400f8947004e08240078047007900460088009000e05241698668802300040018005003e00242e685970aa616542468a1d0296003c1e0845904d2004437b82a7000e1f5c0a4896f12e6391426086470b52136c08285330ce61a441f181e30c72249412c40118022004e0048caa8023251c0028009003e0d3c1048011000a00242e6801f04be0954130811e8013004c00380151d3a)) (q (ReplayFast.packedGroup 2 0x400180430012003433480010016001c4bd81250b5e240c296400d801a095c007400d801219a40018001000a00240038125005e003c4d8807b01f2081424c40098006157c000c005000200444878007001232ac4488269099a004c37b80f501fa1f5c0a4800f12de07cc302800d12d238d44b984c1002a) (q (ReplayFast.packedGroup 1 0xc0218007001600040048007003a19a40018001000a04940178175015a26c4079849903590026000800300860024003800b80022d0c73a85908013) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475756 : (runProg 6 (evenMask 217) (s2475756,get4 s2475756 0) p2475756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h44 h58 h60 h64 h90 h94 h120 h125 h128 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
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
  have good : Claims4 f s2475756 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z3118 57),(R u1 Z5 1),(R u1 Z5 1)⟩,Z779,Z1490,Z2333⟩,⟨⟨(R Z295 u69 69),Z3425,(R Z295 u69 69),(R Z295 u69 69)⟩,Z932,(R u128 Z1639 128),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z490 u90 90),Z3746,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1091,(R u37 Z1885 37),(R u60 Z2667 60)⟩,⟨⟨(R Z647 u69 69),Z4035,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u120 Z1223 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2843⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3231,(R u1 Z44 1),(R u1 Z44 1)⟩,Z808,(R Z1523 u26 26),Z2359⟩,⟨⟨(R u7 Z341 7),Z3496,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z967 u67 67),Z1749,(R u121 Z2516 121)⟩,⟨⟨Z523,Z3866,Z523,Z523⟩,(R Z1123 u94 94),(R u101 Z1933 101),(R u37 Z2712 37)⟩,⟨⟨Z683,Z4071,Z683,Z683⟩,(R u121 Z1279 121),Z2185,(R u57 Z2920 57)⟩⟩,⟨⟨⟨Z156,(R u128 Z3306 128),Z156,Z156⟩,(R u65 Z856 65),Z1569,Z2379⟩,⟨⟨(R u1 Z392 1),Z3599,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1008,Z1773,Z2584⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z3975,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u71 Z1158 71),Z2050,Z2773⟩,⟨⟨(R u7 Z719 7),Z4142,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1378,Z2250,(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z186,Z3359,Z186,Z186⟩,Z902,Z1594,Z2414⟩,⟨⟨Z441,Z3651,Z441,Z441⟩,Z1056,(R (R Z1843 u44 44) u164 164),Z2641⟩,⟨⟨Z597,Z4009,Z597,Z597⟩,Z1194,(R Z2086 u33 33),Z2796⟩,⟨Z754,Z1437,(R u37 Z2284 37),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u65 Z21 65),(R u65 Z21 65)⟩,Z788,(R (R Z1498 u94 94) u125 125),Z2341⟩,⟨⟨(R u7 Z314 7),Z3445,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z943 u3 3),(R u128 Z1651 128),(R u128 Z2471 128)⟩,⟨⟨Z497,Z3756,Z497,Z497⟩,(R Z1097 u150 150),(R u101 Z1901 101),(R u120 Z2679 120)⟩,⟨⟨Z655,Z4044,Z655,Z655⟩,(R u120 Z1227 120),Z2152,(R Z2858 u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3235 u64 64) u191 191),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z821 1),Z1555,Z2366⟩,⟨⟨(R Z360 u136 136),Z3506,(R Z360 u136 136),(R Z360 u136 136)⟩,Z973,Z1753,(R u121 Z2529 121)⟩,⟨⟨Z531,(R (R Z3942 u26 26) u90 90),Z531,Z531⟩,(R Z1127 u94 94),(R u101 Z1938 101),(R u101 Z2732 101)⟩,⟨⟨(R Z699 u94 94),Z4105,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1353,(R (R Z2194 u44 44) u171 171),(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z160,Z3318,Z160,Z160⟩,Z868,Z1577,Z2383⟩,⟨⟨(R u1 Z401 1),Z3604,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1019,Z1799,Z2591⟩,⟨⟨Z574,Z3982,Z574,Z574⟩,(R u71 Z1167 71),(R u120 Z2054 120),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z725 7),Z4156,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1385,Z2258,(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3382,(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z911 u90 90),Z1603,Z2421⟩,⟨⟨Z453,Z3666,Z453,Z453⟩,Z1067,Z1851,Z2645⟩,⟨⟨(R Z621 u5 5),(R (R Z4017 u26 26) u90 90),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1205 u56 56),(R u121 Z2102 121),Z2806⟩,⟨Z765,(R (R Z1446 u90 90) u124 124),(R u37 Z2291 37),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z3184 u58 58) u64 64) u190 190),Z35,Z35⟩,Z796,Z1504,Z2345⟩,⟨⟨(R u71 Z330 71),Z3472,(R u71 Z330 71),(R u71 Z330 71)⟩,Z948,Z1724,Z2483⟩,⟨⟨Z505,Z3811,Z505,Z505⟩,Z1103,(R u37 Z1907 37),(R u120 Z2686 120)⟩,⟨⟨(R Z673 u142 142),Z4056,(R Z673 u142 142),(R Z673 u142 142)⟩,(R u57 Z1250 57),Z2161,(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3263 u125 125),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z833 u145 145),Z1559,Z2371⟩,⟨⟨(R u71 Z366 71),Z3545,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z994 u28 28) u148 148),Z1757,Z2548⟩,⟨⟨(R Z541 u67 67),Z3960,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u7 Z1135 7),Z1957,(R Z2748 u125 125)⟩,⟨⟨(R Z703 u94 94),Z4113,(R Z703 u94 94),(R Z703 u94 94)⟩,(R (R Z1363 u28 28) u155 155),Z2205,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3323,(R Z164 u3 3),(R Z164 u3 3)⟩,Z880,Z1582,Z2389⟩,⟨⟨(R u65 Z415 65),Z3613,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1023,Z1818,Z2606⟩,⟨⟨Z587,Z3991,Z587,Z587⟩,(R u71 Z1174 71),(R Z2059 u103 103),Z2786⟩,⟨⟨(R u71 Z739 71),Z4167,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1389,Z2267,(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨⟨Z284,Z3388,Z284,Z284⟩,(R Z916 u90 90),Z1609,(R Z2433 u103 103)⟩,⟨⟨(R Z465 u26 26),Z3690,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1076,Z1859,Z2650⟩,⟨⟨Z628,(R (R Z4025 u26 26) u90 90),Z628,Z628⟩,(R u120 Z1212 120),Z2117,(R (R Z2829 u39 39) u56 56)⟩,⟨Z771,(R Z1468 u157 157),(R u101 Z2311 101),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z3209 u94 94) u125 125),(R u1 Z40 1),(R u1 Z40 1)⟩,Z800,Z1515,Z2351⟩,⟨⟨(R u7 Z337 7),Z3489,(R u7 Z337 7),(R u7 Z337 7)⟩,Z958,Z1729,(R u57 Z2497 57)⟩,⟨⟨(R Z515 u3 3),Z3823,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1109,(R u37 Z1913 37),Z2700⟩,⟨⟨(R Z678 u142 142),Z4060,(R Z678 u142 142),(R Z678 u142 142)⟩,(R Z1256 u26 26),Z2167,(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨⟨Z87,(R u128 (R u120 Z3299 120) 128),Z87,Z87⟩,(R u65 Z847 65),Z1564,Z2375⟩,⟨⟨(R u71 Z370 71),Z3551,(R u71 Z370 71),(R u71 Z370 71)⟩,Z999,(R Z1761 u97 97),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z547,Z3964,Z547,Z547⟩,(R u7 Z1145 7),Z2029,Z2762⟩,⟨⟨(R u7 Z710 7),Z4135,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1367 u155 155),Z2219,(R u121 Z2933 121)⟩⟩,⟨⟨⟨Z182,Z3328,Z182,Z182⟩,(R Z889 u26 26),Z1586,(R Z2404 u39 39)⟩,⟨⟨(R u65 Z427 65),Z3641,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1049 u5 5),Z1831,(R Z2618 u179 179)⟩,⟨⟨Z593,Z4000,Z593,Z593⟩,Z1183,(R u57 Z2074 57),(R u120 Z2792 120)⟩,⟨(R u71 Z746 71),Z1393,(R Z2275 u124 124),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨Z289,Z3415,Z289,Z289⟩,Z922,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2439⟩,⟨⟨Z477,Z3704,Z477,Z477⟩,Z1087,Z1868,Z2657⟩,⟨⟨Z635,(R (R Z4029 u26 26) u90 90),Z635,Z635⟩,Z1219,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2836 120)⟩,⟨Z775,(R Z1472 u157 157),(R Z2325 u125 125),(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3123 57),(R u1 Z6 1),(R u1 Z6 1)⟩,Z780,(R (R Z1495 u94 94) u125 125),Z2335⟩,⟨⟨(R Z296 u69 69),Z3427,(R Z296 u69 69),(R Z296 u69 69)⟩,Z935,(R u128 Z1641 128),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z491 u90 90),Z3750,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1093,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2674 120)⟩,⟨⟨(R Z649 u69 69),Z4038,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u120 Z1224 120),Z2144,Z2845⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3232 u64 64) u191 191),(R u1 Z45 1),(R u1 Z45 1)⟩,Z811,(R Z1525 u26 26),Z2361⟩,⟨⟨(R u7 Z342 7),Z3500,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z968 u67 67),Z1750,(R u121 Z2519 121)⟩,⟨⟨Z525,Z3868,Z525,Z525⟩,(R Z1124 u94 94),(R u101 Z1934 101),(R u37 Z2714 37)⟩,⟨⟨Z685,Z4073,Z685,Z685⟩,(R u121 Z1280 121),Z2188,(R u57 Z2921 57)⟩⟩,⟨⟨⟨Z157,(R u128 (R u120 Z3310 120) 128),Z157,Z157⟩,Z859,Z1571,Z2380⟩,⟨⟨(R u1 Z395 1),Z3601,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1011,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2588⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z3978,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u71 Z1161 71),(R u120 Z2051 120),(R Z2774 u56 56)⟩,⟨⟨(R u7 Z720 7),Z4145,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1379,Z2251,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z187,Z3372,Z187,Z187⟩,Z903,Z1595,Z2415⟩,⟨⟨Z444,Z3661,Z444,Z444⟩,Z1058,(R (R Z1844 u44 44) u164 164),Z2642⟩,⟨⟨Z598,Z4011,Z598,Z598⟩,Z1196,(R u121 Z2093 121),Z2797⟩,⟨Z758,(R (R Z1442 u90 90) u124 124),(R u37 Z2285 37),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u65 Z22 65),(R u65 Z22 65)⟩,Z790,(R Z1499 u125 125),Z2342⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3446,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z944,(R Z1653 u94 94),(R u128 Z2473 128)⟩,⟨⟨Z499,Z3757,Z499,Z499⟩,(R Z1098 u150 150),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2680 120)⟩,⟨⟨Z656,Z4048,Z656,Z656⟩,(R u120 Z1228 120),Z2154,(R u128 (R u120 Z2887 120) 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3236 u64 64) u191 191),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z823 1),Z1556,Z2367⟩,⟨⟨(R u71 Z361 71),Z3519,(R u71 Z361 71),(R u71 Z361 71)⟩,Z976,Z1754,(R u121 Z2532 121)⟩,⟨⟨Z535,Z3951,Z535,Z535⟩,(R Z1128 u94 94),(R u101 Z1939 101),(R u101 Z2736 101)⟩,⟨⟨Z700,Z4108,Z700,Z700⟩,Z1355,(R (R Z2195 u44 44) u171 171),(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z161,Z3319,Z161,Z161⟩,Z871,Z1579,Z2385⟩,⟨⟨(R u1 Z402 1),Z3606,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1020,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2592⟩,⟨⟨Z575,Z3983,Z575,Z575⟩,(R u71 Z1169 71),Z2055,(R u120 Z2781 120)⟩,⟨⟨(R Z728 u143 143),Z4157,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1386,Z2260,(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3384,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z912 u90 90),Z1604,(R Z2429 u103 103)⟩,⟨⟨Z455,Z3668,Z455,Z455⟩,(R Z1072 u69 69),Z1852,Z2646⟩,⟨⟨(R Z623 u5 5),(R (R Z4018 u26 26) u90 90),(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1206 u56 56),(R u121 Z2106 121),Z2817⟩,⟨Z768,Z1447,(R Z2299 u173 173),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u128 Z3196 128),(R u1 Z37 1),(R u1 Z37 1)⟩,Z797,Z1509,Z2346⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3473,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z950,Z1726,Z2488⟩,⟨⟨Z509,Z3816,Z509,Z509⟩,Z1105,(R u37 Z1908 37),Z2689⟩,⟨⟨(R Z674 u142 142),Z4057,(R Z674 u142 142),(R Z674 u142 142)⟩,(R u57 Z1251 57),Z2164,(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 (R u120 Z3292 120) 128),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z840 65),Z1560,Z2372⟩,⟨⟨(R u71 Z367 71),Z3546,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z995 u28 28) u148 148),Z1758,Z2560⟩,⟨⟨(R Z544 u67 67),Z3961,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u7 Z1137 7),Z2011,Z2753⟩,⟨⟨(R Z704 u94 94),Z4132,(R Z704 u94 94),(R Z704 u94 94)⟩,(R (R Z1364 u28 28) u155 155),Z2214,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩⟩,⟨⟨⟨Z178,Z3324,Z178,Z178⟩,Z883,Z1583,Z2392⟩,⟨⟨(R u65 Z418 65),Z3632,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1028,Z1819,Z2613⟩,⟨⟨Z588,Z3994,Z588,Z588⟩,(R u71 Z1175 71),Z2064,Z2788⟩,⟨(R u71 Z740 71),Z1390,(R Z2270 u124 124),Z2999⟩⟩,⟨⟨⟨Z285,Z3390,Z285,Z285⟩,Z917,Z1614,(R Z2434 u103 103)⟩,⟨⟨Z467,Z3696,Z467,Z467⟩,Z1077,Z1865,Z2651⟩,⟨⟨Z629,(R (R Z4026 u26 26) u90 90),Z629,Z629⟩,Z1213,Z2124,(R (R Z2830 u39 39) u56 56)⟩,⟨Z772,(R Z1469 u157 157),(R u101 Z2313 101),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3211,(R u1 Z41 1),(R u1 Z41 1)⟩,Z801,Z1516,Z2353⟩,⟨⟨(R u7 Z338 7),Z3491,(R u7 Z338 7),(R u7 Z338 7)⟩,Z961,Z1732,(R u57 Z2499 57)⟩,⟨⟨(R Z519 u3 3),Z3824,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1112,(R u37 Z1914 37),(R u37 Z2703 37)⟩,⟨⟨Z679,Z4063,Z679,Z679⟩,(R u121 Z1274 121),Z2168,(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨⟨Z141,(R u128 Z3300 128),Z141,Z141⟩,(R u65 Z849 65),Z1565,Z2376⟩,⟨⟨Z386,Z3555,Z386,Z386⟩,Z1002,(R Z1762 u97 97),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z548,Z3968,Z548,Z548⟩,(R u7 Z1146 7),(R (R Z2034 u39 39) u56 56),Z2770⟩,⟨⟨(R u7 Z713 7),Z4138,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1369,Z2220,(R u121 Z2934 121)⟩⟩,⟨⟨⟨Z183,Z3351,Z183,Z183⟩,Z891,Z1590,(R Z2408 u39 39)⟩,⟨⟨(R u65 Z430 65),Z3644,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1050,(R (R Z1839 u44 44) u164 164),(R Z2619 u179 179)⟩,⟨⟨Z594,Z4001,Z594,Z594⟩,Z1184,(R u57 Z2076 57),(R u120 Z2793 120)⟩,⟨(R u71 Z748 71),Z1425,Z2276,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨Z290,Z3417,Z290,Z290⟩,Z924,(R (R Z1630 u64 64) u160 160),Z2444⟩,⟨⟨Z479,Z3706,Z479,Z479⟩,Z1088,Z1869,(R u60 Z2661 60)⟩,⟨⟨Z637,(R (R Z4032 u26 26) u90 90),Z637,Z637⟩,Z1220,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2837 120)⟩,⟨Z776,(R Z1473 u157 157),Z2329,(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3158,(R u1 Z15 1),(R u1 Z15 1)⟩,Z785,(R (R Z1496 u94 94) u125 125),Z2339⟩,⟨⟨(R Z298 u69 69),Z3430,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z938 u3 3),(R u128 Z1642 128),(R u128 Z2464 128)⟩,⟨⟨Z493,Z3752,Z493,Z493⟩,Z1094,(R u101 Z1891 101),Z2676⟩,⟨⟨(R Z651 u69 69),Z4041,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1225,Z2145,Z2847⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3233 u64 64) u191 191),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z814 1),Z1553,Z2362⟩,⟨⟨(R u7 Z343 7),Z3501,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z969 u67 67),Z1751,(R u121 Z2523 121)⟩,⟨⟨Z526,Z3940,Z526,Z526⟩,Z1125,(R u101 Z1936 101),(R u37 Z2716 37)⟩,⟨⟨Z687,Z4077,Z687,Z687⟩,Z1341,(R (R Z2191 u44 44) u171 171),(R u57 Z2922 57)⟩⟩,⟨⟨⟨Z158,(R u128 (R Z3313 u124 124) 128),Z158,Z158⟩,Z864,Z1572,Z2381⟩,⟨⟨(R u1 Z396 1),Z3602,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1017,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2589⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z3980,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u71 Z1163 71),Z2052,(R Z2776 u56 56)⟩,⟨⟨(R u7 Z722 7),Z4146,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1381,Z2253,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3373,(R Z188 u67 67),(R Z188 u67 67)⟩,Z906,Z1597,Z2418⟩,⟨⟨Z447,Z3663,Z447,Z447⟩,Z1060,Z1846,Z2643⟩,⟨⟨Z599,Z4012,Z599,Z599⟩,Z1199,(R u121 Z2096 121),Z2798⟩,⟨Z761,(R (R Z1443 u90 90) u124 124),(R u37 Z2287 37),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u65 Z31 65),(R u65 Z31 65)⟩,Z791,Z1502,Z2343⟩,⟨⟨(R u71 Z320 71),Z3449,(R u71 Z320 71),(R u71 Z320 71)⟩,Z945,Z1712,(R u128 Z2475 128)⟩,⟨⟨Z500,Z3767,Z500,Z500⟩,(R Z1100 u150 150),Z1905,Z2683⟩,⟨⟨Z664,Z4050,Z664,Z664⟩,Z1235,Z2158,(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3246 128),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z825 1),Z1557,Z2368⟩,⟨⟨(R u71 Z362 71),Z3524,(R u71 Z362 71),(R u71 Z362 71)⟩,Z982,Z1755,(R Z2537 u97 97)⟩,⟨⟨Z538,Z3954,Z538,Z538⟩,Z1129,(R u101 Z1940 101),(R u101 Z2742 101)⟩,⟨⟨(R Z701 u94 94),Z4109,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1358,Z2198,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3321,(R Z162 u3 3),(R Z162 u3 3)⟩,Z876,Z1580,Z2386⟩,⟨⟨(R u1 Z405 1),Z3608,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1021,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2593⟩,⟨⟨Z577,Z3987,Z577,Z577⟩,(R u71 Z1171 71),(R u120 Z2056 120),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z733 71),Z4160,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1387,Z2262,(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3385,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z914 u90 90),Z1606,(R Z2430 u103 103)⟩,⟨⟨Z458,Z3670,Z458,Z458⟩,(R Z1073 u69 69),Z1853,Z2647⟩,⟨⟨(R Z625 u5 5),(R (R Z4019 u26 26) u90 90),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1209,(R u121 Z2109 121),Z2821⟩,⟨Z769,Z1448,(R u101 Z2304 101),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u128 Z3198 128),(R u1 Z38 1),(R u1 Z38 1)⟩,Z798,Z1510,Z2348⟩,⟨⟨Z334,Z3475,Z334,Z334⟩,Z952,Z1727,(R u57 Z2490 57)⟩,⟨⟨Z512,Z3820,Z512,Z512⟩,Z1106,(R u37 Z1910 37),(R u120 Z2692 120)⟩,⟨⟨(R Z675 u142 142),Z4058,(R Z675 u142 142),(R Z675 u142 142)⟩,(R u57 Z1253 57),Z2165,(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 Z3293 128),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z843 65),Z1562,Z2373⟩,⟨⟨(R u71 Z368 71),Z3548,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z996 u28 28) u148 148),(R Z1759 u97 97),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z545 u67 67),(R (R Z3962 u26 26) u90 90),(R Z545 u67 67),(R Z545 u67 67)⟩,(R u7 Z1139 7),Z2022,Z2758⟩,⟨⟨Z705,Z4133,Z705,Z705⟩,(R (R Z1365 u28 28) u155 155),Z2217,(R u121 Z2930 121)⟩⟩,⟨⟨⟨Z179,Z3325,Z179,Z179⟩,(R Z885 u26 26),Z1584,Z2394⟩,⟨⟨(R u65 Z422 65),Z3633,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1032,Z1822,(R Z2615 u179 179)⟩,⟨⟨Z591,Z3997,Z591,Z591⟩,Z1177,(R u57 Z2067 57),(R u120 Z2790 120)⟩,⟨(R u71 Z742 71),Z1391,(R Z2272 u124 124),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨Z287,Z3412,Z287,Z287⟩,Z919,Z1620,Z2435⟩,⟨⟨Z470,Z3701,Z470,Z470⟩,Z1080,Z1866,(R u60 Z2655 60)⟩,⟨⟨Z631,(R (R Z4027 u26 26) u90 90),Z631,Z631⟩,(R u120 Z1215 120),Z2126,(R u120 Z2833 120)⟩,⟨Z773,(R Z1470 u157 157),(R u101 Z2317 101),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3225,(R u1 Z42 1),(R u1 Z42 1)⟩,Z802,Z1520,Z2354⟩,⟨⟨(R u7 Z339 7),Z3493,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z964 u67 67),(R Z1734 u33 33),(R u57 Z2503 57)⟩,⟨⟨Z520,Z3825,Z520,Z520⟩,Z1114,(R Z1931 u166 166),(R u37 Z2706 37)⟩,⟨⟨Z680,Z4064,Z680,Z680⟩,(R u121 Z1276 121),Z2169,(R u120 Z2908 120)⟩⟩,⟨⟨⟨Z152,(R u128 (R u120 Z3304 120) 128),Z152,Z152⟩,(R u65 Z851 65),Z1566,Z2377⟩,⟨⟨Z387,Z3560,Z387,Z387⟩,Z1005,(R Z1763 u97 97),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z551,Z3971,Z551,Z551⟩,(R u7 Z1148 7),(R (R Z2035 u39 39) u56 56),Z2771⟩,⟨⟨(R u7 Z714 7),Z4139,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1372,Z2221,(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z184,Z3352,Z184,Z184⟩,Z894,Z1591,Z2409⟩,⟨⟨Z436,Z3645,Z436,Z436⟩,Z1051,(R (R Z1840 u44 44) u164 164),(R Z2620 u179 179)⟩,⟨⟨Z595,Z4005,Z595,Z595⟩,Z1187,(R u57 Z2080 57),(R u120 Z2794 120)⟩,⟨(R u71 Z749 71),Z1426,(R u37 Z2278 37),(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z291,Z3420,Z291,Z291⟩,Z926,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z481,Z3743,Z481,Z481⟩,Z1089,Z1870,(R u60 Z2662 60)⟩,⟨⟨Z641,(R (R Z4033 u26 26) u90 90),Z641,Z641⟩,(R u120 Z1221 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2839 120)⟩,⟨Z777,Z1485,Z2330,(R u57 Z3116 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3178,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z787,(R (R Z1497 u94 94) u125 125),Z2340⟩,⟨⟨(R u7 Z304 7),Z3443,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z940 u3 3),(R u128 Z1650 128),(R u128 Z2469 128)⟩,⟨⟨Z496,Z3754,Z496,Z496⟩,Z1096,(R u101 Z1892 101),Z2677⟩,⟨⟨Z652,Z4042,Z652,Z652⟩,(R u120 Z1226 120),Z2148,Z2850⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3234 u64 64) u191 191),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z819 1),Z1554,Z2365⟩,⟨⟨(R u7 Z344 7),Z3505,(R u7 Z344 7),(R u7 Z344 7)⟩,Z970,Z1752,(R u121 Z2525 121)⟩,⟨⟨Z529,Z3941,Z529,Z529⟩,(R Z1126 u94 94),(R u101 Z1937 101),(R Z2722 u181 181)⟩,⟨⟨Z693,Z4078,Z693,Z693⟩,Z1352,(R (R Z2193 u44 44) u171 171),(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z159,Z3317,Z159,Z159⟩,Z865,Z1574,Z2382⟩,⟨⟨(R u1 Z398 1),Z3603,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1018,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2590⟩,⟨⟨Z573,(R (R Z3981 u26 26) u90 90),Z573,Z573⟩,(R u71 Z1165 71),(R u120 Z2053 120),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z723 7),Z4153,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1384,Z2256,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3380,(R Z189 u67 67),(R Z189 u67 67)⟩,Z909,Z1598,Z2420⟩,⟨⟨Z451,Z3665,Z451,Z451⟩,Z1064,Z1848,Z2644⟩,⟨⟨Z605,Z4015,Z605,Z605⟩,(R Z1204 u56 56),(R u121 Z2100 121),Z2799⟩,⟨Z764,(R (R Z1444 u90 90) u124 124),(R u37 Z2290 37),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z3183 u58 58) u190 190),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z795,Z1503,Z2344⟩,⟨⟨(R u71 Z321 71),Z3469,(R u71 Z321 71),(R u71 Z321 71)⟩,Z947,Z1723,(R u128 Z2480 128)⟩,⟨⟨Z503,Z3810,Z503,Z503⟩,(R Z1102 u150 150),(R u37 Z1906 37),(R u120 Z2685 120)⟩,⟨⟨Z671,Z4053,Z671,Z671⟩,(R u57 Z1248 57),Z2160,(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3247 128),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z827 1),Z1558,Z2370⟩,⟨⟨(R u71 Z365 71),Z3525,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z992 u28 28) u148 148),Z1756,Z2541⟩,⟨⟨(R Z540 u67 67),Z3958,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u7 Z1132 7),(R u101 Z1941 101),(R u101 Z2745 101)⟩,⟨⟨(R Z702 u94 94),Z4112,(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R Z1362 u28 28) u155 155),Z2203,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3322,(R Z163 u3 3),(R Z163 u3 3)⟩,Z877,Z1581,Z2388⟩,⟨⟨(R Z410 u137 137),Z3610,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1022,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2594⟩,⟨⟨Z579,Z3990,Z579,Z579⟩,(R u71 Z1172 71),(R u120 Z2057 120),Z2784⟩,⟨⟨(R u71 Z736 71),Z4161,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1388,Z2264,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3386,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z915 u90 90),Z1608,(R Z2432 u103 103)⟩,⟨⟨(R Z461 u26 26),Z3689,(R Z461 u26 26),(R Z461 u26 26)⟩,(R Z1075 u69 69),Z1854,(R u60 Z2649 60)⟩,⟨⟨Z626,(R (R Z4022 u26 26) u90 90),Z626,Z626⟩,Z1210,(R Z2112 u97 97),Z2824⟩,⟨Z770,Z1449,(R u101 Z2307 101),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3201,(R u1 Z39 1),(R u1 Z39 1)⟩,Z799,Z1514,Z2349⟩,⟨⟨(R u7 Z336 7),Z3488,(R u7 Z336 7),(R u7 Z336 7)⟩,Z954,Z1728,(R u57 Z2493 57)⟩,⟨⟨(R Z514 u3 3),Z3821,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1108,(R u37 Z1911 37),(R Z2697 u124 124)⟩,⟨⟨(R Z676 u142 142),Z4059,(R Z676 u142 142),(R Z676 u142 142)⟩,(R u57 Z1254 57),Z2166,(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 (R u120 Z3298 120) 128),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z845 65),Z1563,Z2374⟩,⟨⟨(R u71 Z369 71),Z3550,(R u71 Z369 71),(R u71 Z369 71)⟩,Z997,(R Z1760 u97 97),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z546,Z3963,Z546,Z546⟩,(R u7 Z1143 7),Z2026,Z2760⟩,⟨⟨(R u7 Z707 7),Z4134,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1366 u28 28) u155 155),Z2218,(R u121 Z2932 121)⟩⟩,⟨⟨⟨Z181,Z3327,Z181,Z181⟩,Z887,Z1585,Z2401⟩,⟨⟨(R u65 Z424 65),Z3635,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1046 u5 5),Z1825,(R Z2616 u179 179)⟩,⟨⟨Z592,(R (R Z3999 u26 26) u90 90),Z592,Z592⟩,Z1182,(R u57 Z2070 57),(R u120 Z2791 120)⟩,⟨(R u71 Z745 71),Z1392,(R Z2274 u124 124),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨Z288,Z3413,Z288,Z288⟩,Z921,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2437⟩,⟨⟨Z473,Z3703,Z473,Z473⟩,Z1081,Z1867,(R u60 Z2656 60)⟩,⟨⟨Z632,(R (R Z4028 u26 26) u90 90),Z632,Z632⟩,(R u120 Z1217 120),Z2135,(R u120 Z2834 120)⟩,⟨Z774,(R Z1471 u157 157),(R u101 Z2320 101),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3226,(R u1 Z43 1),(R u1 Z43 1)⟩,Z803,(R Z1521 u26 26),Z2356⟩,⟨⟨(R u7 Z340 7),Z3495,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z966 u67 67),(R Z1735 u33 33),(R Z2511 u33 33)⟩,⟨⟨Z522,Z3854,Z522,Z522⟩,Z1121,(R u101 Z1932 101),(R u37 Z2710 37)⟩,⟨⟨Z682,Z4070,Z682,Z682⟩,(R u121 Z1277 121),Z2170,(R u57 Z2919 57)⟩⟩,⟨⟨⟨Z155,(R u128 (R u120 Z3305 120) 128),Z155,Z155⟩,(R u65 Z853 65),Z1568,Z2378⟩,⟨⟨(R u1 Z389 1),Z3598,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1006,Z1765,Z2577⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z3972,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u7 Z1149 7),(R u120 Z2049 120),Z2772⟩,⟨⟨(R u7 Z716 7),Z4141,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1373,Z2222,(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z185,Z3353,Z185,Z185⟩,Z897,Z1592,Z2411⟩,⟨⟨Z440,Z3647,Z440,Z440⟩,Z1054,(R (R Z1842 u44 44) u164 164),Z2639⟩,⟨⟨Z596,Z4008,Z596,Z596⟩,Z1193,(R u57 Z2083 57),(R u120 Z2795 120)⟩,⟨(R u71 Z751 71),Z1428,(R u37 Z2281 37),(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z293,Z3424,Z293,Z293⟩,Z928,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z484,Z3745,Z484,Z484⟩,Z1090,(R u37 Z1875 37),Z2663⟩,⟨⟨Z644,Z4034,Z644,Z644⟩,Z1222,(R (R Z2142 u58 58) u170 170),(R u120 Z2841 120)⟩,⟨Z778,Z1487,Z2332,(R u57 Z3117 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475756 ok2475756)
