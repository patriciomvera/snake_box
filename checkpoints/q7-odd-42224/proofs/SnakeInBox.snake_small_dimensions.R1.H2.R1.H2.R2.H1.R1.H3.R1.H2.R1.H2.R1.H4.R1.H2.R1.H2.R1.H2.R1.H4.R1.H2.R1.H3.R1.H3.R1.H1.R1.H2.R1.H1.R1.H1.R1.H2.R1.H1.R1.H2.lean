import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2425682 : Store4 := (node (node (node (node (node (lf 155653) (lf 7449468971) (lf 68725718556749) (lf 9445881521099733975230)) (node (lf 14027202705) (lf 12819325087) (lf 15772459235) (lf 3178845)) (node (lf 4228112407) (lf 1794253) (lf 16040960235) (lf 139653010145376)) (node (lf 56628003282983) (lf 9076798001593970114710) (lf 2056439) (lf 56628003282983))) (node (node (lf 1613957) (lf 3288702993) (lf 139103322218653) (lf 3178765)) (node (lf 14295441541) (lf 17181425840) (lf 130307766132901) (lf 109961363914776)) (node (lf 53328528793625) (lf 13758931085) (lf 8389500973) (lf 53328528793625)) (node (lf 3837138962656239321096) (lf 48933972287513) (lf 7986798679) (lf 3837138962656239321096))) (node (node (lf 110512261177481) (lf 12550824099) (lf 123710025195735) (lf 3227943)) (node (lf 14429708439) (lf 117111747322053) (lf 9076843046387410583718) (lf 138549740404776)) (node (lf 15100813457) (lf 123159329734856) (lf 7449960551) (lf 15100813457)) (node (lf 1044931881915957384) (lf 1008925627905638600) (lf 8255135803) (lf 1044931881915957384))) (node (node (lf 148437157003280) (lf 1126004372998078634) (lf 123710025212065) (lf 3227973)) (node (lf 102815008792731) (lf 15436677319) (lf 860233) (lf 123157785346106)) (node (lf 55528357437477) (lf 414379549934633028) (lf 7315529777) (lf 55528357437477)) (node (lf 1053937981860438178) (lf 14698569883) (lf 68726725247036) (lf 1053937981860438178)))) (node (node (node (lf 1335429) (lf 16040468655) (lf 105181121517887267174711324) (lf 17249067261)) (node (lf 369322658980085779) (lf 17114325167) (lf 1053968771944571042) (lf 3342687)) (node (lf 10805829783) (lf 1679437) (lf 15772442795) (lf 10805829783)) (node (lf 127004935774371) (lf 5973401685) (lf 2056419) (lf 127004935774371))) (node (node (lf 40133852209157) (lf 11879702701) (lf 139103053652125) (lf 3244303)) (node (lf 116558702723204) (lf 17181311136) (lf 1044961022799544484) (lf 139648178307096)) (node (lf 53328528744465) (lf 1712209) (lf 59930162339885) (lf 53328528744465)) (node (lf 97318121824421) (lf 6510288921) (lf 16577781975) (lf 97318121824421))) (node (node (lf 24740957888517) (lf 16577454247) (lf 140202833862815) (lf 3309867)) (node (lf 48380189523976) (lf 125908377247941) (lf 7047274597) (lf 1523770)) (node (lf 6644080675) (lf 6107603027) (lf 7449927727) (lf 6644080675)) (node (lf 58827831877675) (lf 1794139) (lf 16980598971) (lf 58827831877675))) (node (node (lf 11678236816) (lf 33539064438813) (lf 9445746397716005126304) (lf 3260743)) (node (lf 981886983952621714) (lf 3837319128084159971396) (lf 128108608659657) (lf 139650460008506)) (node (lf 95119098552483) (lf 14832804037) (lf 59380607877168) (lf 95119098552483)) (node (lf 59926672416805) (lf 53332555817045) (lf 140754468946140) (lf 59926672416805)))) (node (node (node (lf 4630814725) (lf 16040452263) (lf 139103053766869) (lf 3162371)) (node (lf 1728659) (lf 140200551866543) (lf 55531981545509) (lf 3211631)) (node (lf 12819095707) (lf 6241755205) (lf 8389501035) (lf 12819095707)) (node (lf 15503515811) (lf 53332287348761) (lf 1859763) (lf 15503515811))) (node (node (lf 40134926016521) (lf 11879686289) (lf 69825498701915) (lf 3227927)) (node (lf 47830836387863) (lf 55531042054213) (lf 61029808365639) (lf 117658213859356)) (node (lf 10805829785) (lf 6510223433) (lf 130307900350637) (lf 10805829785)) (node (lf 128104984289447) (lf 119311441764505) (lf 8523849851) (lf 128104984289447))) (node (node (lf 95117487743109) (lf 135251876954262) (lf 1144036915530088606) (lf 3244349)) (node (lf 10268893321) (lf 1026932878649892996) (lf 7047274537) (lf 1835104)) (node (lf 11476983971) (lf 14430150867) (lf 131407411994799) (lf 11476983971)) (node (lf 10994736881380318601250) (lf 4501428942933745877018) (lf 16846250171) (lf 10994736881380318601250))) (node (node (lf 5435957257) (lf 1423171021246398492) (lf 6913040483) (lf 3244363)) (node (lf 88521223397517) (lf 128107668906183) (lf 128108541542600) (lf 138551887888456)) (node (lf 125905692598437) (lf 4353854988144777773078) (lf 974899) (lf 125905692598437)) (node (lf 3984766962290204639244) (lf 51133398294557) (lf 69827243663423) (lf 3984766962290204639244)))) (node (node (node (lf 13221568645) (lf 3288719405) (lf 139103322218709) (lf 3252619)) (node (lf 14295441555) (lf 17248542897) (lf 468429893160960036) (lf 3252619)) (node (lf 8191210140627843104918) (lf 14832771277) (lf 8389501029) (lf 8191210140627843104918)) (node (lf 26940786663461) (lf 53332287332425) (lf 974951) (lf 26940786663461))) (node (node (lf 110511187370117) (lf 3959840787) (lf 69825364451415) (lf 3211553)) (node (lf 10671562903) (lf 55531042021381) (lf 4353927054535982366758) (lf 1376296)) (node (lf 15100813469) (lf 12396644407632368042000) (lf 130307497500845) (lf 15100813469)) (node (lf 128104447385737) (lf 123709622493385) (lf 8523833451) (lf 128104447385737))) (node (node (lf 112711552966797) (lf 4501284810151336230938) (lf 436900847076180048) (lf 3277119)) (node (lf 972865490711134344) (lf 179227241021511) (lf 7047258185) (lf 2080894)) (node (lf 24741763391523) (lf 14430134419) (lf 139654017663150) (lf 24741763391523)) (node (lf 129204227498147) (lf 14832853147) (lf 68727664902236) (lf 129204227498147))) (node (node (lf 2951695242168969035784) (lf 69823216705567) (lf 6913024035) (lf 3178833)) (node (lf 2214846487) (lf 7969930299079227113608) (lf 7449976939) (lf 139652204838996)) (node (lf 1026915284316102818) (lf 8191327264458147414166) (lf 811091) (lf 1026915284316102818)) (node (lf 1433647) (lf 53332555767837) (lf 572024230804963390) (lf 1433647))))) (node (node (node (node (lf 286739) (lf 4228243495) (lf 51132995575837) (lf 9445881521099197104318)) (node (lf 7674638256168252833928) (lf 1564847) (lf 15369789603) (lf 3211615)) (node (lf 6375596055) (lf 1925325) (lf 15906726115) (lf 126459138850916)) (node (lf 1324083581899038754) (lf 1777753) (lf 2023651) (lf 1324083581899038754))) (node (node (lf 13221798021) (lf 3288670225) (lf 139103053717709) (lf 3326221)) (node (lf 14295474309) (lf 17181425824) (lf 1062977070778040516) (lf 116558433779736)) (node (lf 18143888220177) (lf 15906611405) (lf 7315497005) (lf 18143888220177)) (node (lf 468396903785332744) (lf 5973385241) (lf 17114783975) (lf 468396903785332744))) (node (node (lf 110512261243017) (lf 12550824083) (lf 140202833862875) (lf 3326247)) (node (lf 963857191877664914) (lf 125907840344261) (lf 9076870067985174806694) (lf 1409068)) (node (lf 8264866511433774596240) (lf 123159329734800) (lf 8523735147) (lf 8264866511433774596240)) (node (lf 1044931881915941000) (lf 1008925627905638552) (lf 17114833147) (lf 1044931881915941000))) (node (node (lf 1302673) (lf 1126004372998078618) (lf 141302345474257) (lf 3342661)) (node (lf 102814874558611) (lf 15436792007) (lf 860201) (lf 125356808634426)) (node (lf 55528088969221) (lf 50583441154130) (lf 60480388137040) (lf 55528088969221)) (node (lf 1053944579064422562) (lf 16846119067) (lf 141304224768221) (lf 1053944579064422562)))) (node (node (node (lf 1335443) (lf 11745452199) (lf 123709890978005) (lf 17249067233)) (node (lf 1237139) (lf 17114325151) (lf 1876069) (lf 3195235)) (node (lf 12819112095) (lf 5436448837) (lf 9224444023324234498218) (lf 12819112095)) (node (lf 11745435815) (lf 48934106603545) (lf 2056403) (lf 11745435815))) (node (node (lf 40134925950981) (lf 11879702697) (lf 8265136760400524181660) (lf 3260687)) (node (lf 1237015) (lf 1613893) (lf 1062975421309026468) (lf 92369446043676)) (node (lf 10625473221738958618640) (lf 53331750395977) (lf 68726792233005) (lf 10625473221738958618640)) (node (lf 92919941079177) (lf 5973286937) (lf 2023655) (lf 92919941079177))) (node (node (lf 42334217805837) (lf 104465551376534) (lf 140202699579551) (lf 3178801)) (node (lf 396334361072549896) (lf 125907840311429) (lf 57731273498697) (lf 1638472)) (node (lf 3615787041520735256611) (lf 5704933395) (lf 8523735087) (lf 3615787041520735256611)) (node (lf 58827831861283) (lf 6376104027) (lf 17114816747) (lf 58827831861283))) (node (node (lf 1187857) (lf 68723570860077) (lf 9445746397715736690848) (lf 3342663)) (node (lf 1286173) (lf 3837319124235667931144) (lf 128108608659625) (lf 116561655005256)) (node (lf 125905424130211) (lf 990910679573217476) (lf 1007735) (lf 125905424130211)) (node (lf 59927477755949) (lf 68725987057755) (lf 139105000063196) (lf 59927477755949)))) (node (node (node (lf 306264566675865605) (lf 16040583343) (lf 121510733455517) (lf 3187075)) (node (lf 10403111059) (lf 140200551866527) (lf 59930162274341) (lf 3285391)) (node (lf 14966579355) (lf 7315497029) (lf 7315742765) (lf 14966579355)) (node (lf 15503581351) (lf 5973401673) (lf 1728691) (lf 15503581351))) (node (node (lf 40134926082057) (lf 11879653521) (lf 69825498701911) (lf 3277079)) (node (lf 1252017190694215698) (lf 46734143692805) (lf 4353927054535982596166) (lf 126454307012636)) (node (lf 15100813471) (lf 53331750363153) (lf 139104127639725) (lf 15100813471)) (node (lf 128104447402121) (lf 123709622509769) (lf 8389615723) (lf 128104447402121))) (node (node (lf 95118293082253) (lf 135252682260630) (lf 1843297) (lf 3277117)) (node (lf 14563877015) (lf 1630279) (lf 7047274569) (lf 1867876)) (node (lf 15235113123) (lf 14698586323) (lf 140203773452463) (lf 15235113123)) (node (lf 96218878664867) (lf 14967087323) (lf 16846119099) (lf 96218878664867))) (node (node (lf 3288604689) (lf 1423205656064000028) (lf 7181475939) (lf 3260747)) (node (lf 14832345243) (lf 128107132035269) (lf 128108541313192) (lf 139651399532616)) (node (lf 125905424130181) (lf 4353827965996922093590) (lf 1007715) (lf 125905424130181)) (node (lf 1062946280693907620) (lf 68725718605853) (lf 69826438225983) (lf 1062946280693907620)))) (node (node (node (lf 1155205) (lf 3288719401) (lf 123709890928797) (lf 3285391)) (node (lf 14295474323) (lf 17248542881) (lf 486445941139210276) (lf 3187075)) (node (lf 1318945) (lf 15906513101) (lf 7315693645) (lf 1318945)) (node (lf 26940786663433) (lf 6510288981) (lf 974935) (lf 26940786663433))) (node (node (lf 110512261111941) (lf 1532083) (lf 69825364418591) (lf 3326241)) (node (lf 14429659287) (lf 11953868503918762827780) (lf 128108608413863) (lf 102265856147496)) (node (lf 10805780625) (lf 123709085556937) (lf 139104127393965) (lf 10805780625)) (node (lf 792726454291169416) (lf 123709622493337) (lf 8523833435) (lf 792726454291169416))) (node (node (lf 918828892453707908) (lf 4501275802401721630746) (lf 436900847076180000) (lf 3350935)) (node (lf 32437673631771) (lf 179227241136199) (lf 7047258153) (lf 109963645616186)) (node (lf 55528088969251) (lf 14698569875) (lf 139654017630382) (lf 55528088969251)) (node (lf 129205167038635) (lf 14967070931) (lf 68727664902204) (lf 129205167038635))) (node (node (lf 11879456905) (lf 1432179320012783646) (lf 7181459491) (lf 3211601)) (node (lf 4228128799) (lf 8560226109437932765320) (lf 7449960547) (lf 125358687682646)) (node (lf 1026915284316102788) (lf 9076798002144061571222) (lf 811059) (lf 1026915284316102788)) (node (lf 4228259887) (lf 68725987057741) (lf 572024230268092478) (lf 4228259887))))) (node (node (node (node (lf 141839281831940) (lf 7449468967) (lf 68725718556701) (lf 9445881518900173848766)) (node (lf 1204243) (lf 1564831) (lf 15504007331) (lf 3277151)) (node (lf 6375858207) (lf 1925339) (lf 15906726059) (lf 139653278580836)) (node (lf 1324114368627269666) (lf 53332287348821) (lf 2023635) (lf 1324114368627269666))) (node (node (lf 1122313) (lf 11215841098488869093392) (lf 121510330736797) (lf 3162383)) (node (lf 85772108710020) (lf 140750240481440) (lf 1062977070778040484) (lf 117657945423896)) (node (lf 53328528777241) (lf 14832738445) (lf 68726792429645) (lf 53328528777241)) (node (lf 468400752277372936) (lf 6510288969) (lf 17114783959) (lf 468400752277372936))) (node (node (lf 900803498022609028) (lf 12819259559) (lf 140202833862871) (lf 3195179)) (node (lf 1253401) (lf 125908377215173) (lf 1908841) (lf 102266124582956)) (node (lf 2617548835) (lf 1728595) (lf 7449960495) (lf 2617548835)) (node (lf 32438747504683) (lf 1008925627905540248) (lf 16980599019) (lf 32438747504683))) (node (node (lf 1433745) (lf 1126004372998013082) (lf 8302034753247350751392) (lf 3211591)) (node (lf 120409073885339) (lf 1646665) (lf 7047028777) (lf 126456320278586)) (node (lf 55528357404677) (lf 48384216547396) (lf 60480388137008) (lf 55528357404677)) (node (lf 1417261) (lf 9224371956933029675162) (lf 1153060609606910172) (lf 1417261)))) (node (node (node (lf 10872832132) (lf 16040452267) (lf 139103322218715) (lf 17249050849)) (node (lf 1269907) (lf 12819325103) (lf 59930162520133) (lf 3178861)) (node (lf 14966595743) (lf 6241787981) (lf 1941613) (lf 14966595743)) (node (lf 15503532199) (lf 53332287348809) (lf 2056371) (lf 15503532199))) (node (node (lf 22541666230281) (lf 11879686313) (lf 1826911) (lf 3326223)) (node (lf 17044108140563) (lf 46734412161093) (lf 1062977070777794724) (lf 1277980)) (node (lf 10625756950164884652048) (lf 5436448841) (lf 110016824868412175078228012) (lf 10625756950164884652048)) (node (lf 128104447402149) (lf 123709622509781) (lf 2023639) (lf 128104447402149))) (node (node (lf 9887797112474236461060) (lf 135252682358950) (lf 1008928926708973726) (lf 3211569)) (node (lf 48380659310600) (lf 125908377182341) (lf 860263) (lf 1736788)) (node (lf 11208532131) (lf 6107619411) (lf 13503584176538450182190) (lf 11208532131)) (node (lf 10994520702001000833058) (lf 6241869907) (lf 17114816731) (lf 10994520702001000833058))) (node (node (lf 2214731785) (lf 68723570860061) (lf 9445746396616225063072) (lf 3162443)) (node (lf 51131384602653) (lf 3837319128084159971336) (lf 128108608430249) (lf 117661166649416)) (node (lf 125905692565667) (lf 1761367) (lf 974947) (lf 125905692565667)) (node (lf 3984766962290204688420) (lf 53332555816989) (lf 140754468831452) (lf 3984766962290204688420)))) (node (node (node (lf 1122437) (lf 8781505959783715651750) (lf 139103053766813) (lf 3195139)) (node (lf 14161240211) (lf 17114325167) (lf 486445941139456068) (lf 3309935)) (node (lf 12819095703) (lf 7315628109) (lf 68726792478821) (lf 12819095703)) (node (lf 1035923583082487970) (lf 48934106505241) (lf 1126035161941164210) (lf 1035923583082487970))) (node (node (lf 92918464454789) (lf 797232803100295312) (lf 53332690001951) (lf 3195163)) (node (lf 1252047977422446610) (lf 55530236715013) (lf 4353927054535982596134) (lf 139648446742556)) (node (lf 10805813401) (lf 5436416017) (lf 139104127590605) (lf 10805813401)) (node (lf 97318121808009) (lf 123709622509721) (lf 8389615707) (lf 97318121808009))) (node (node (lf 112710479126669) (lf 1107989973884518550) (lf 53332690051105) (lf 3326269)) (node (lf 88520954929289) (lf 56630687899719) (lf 7047274537) (lf 1884262)) (node (lf 8338730055520019054755) (lf 14295916691) (lf 139654017663206) (lf 8338730055520019054755)) (node (lf 102816082665643) (lf 14832853203) (lf 2072701) (lf 102816082665643))) (node (node (lf 5436088337) (lf 1564735) (lf 6778806307) (lf 3293515)) (node (lf 990879889489084556) (lf 128107668971721) (lf 128108407095464) (lf 117661971955796)) (node (lf 125905692565637) (lf 4353854988144777674774) (lf 1007699) (lf 125905692565637)) (node (lf 1062946280693907596) (lf 53332555767885) (lf 572024230805094494) (lf 1062946280693907596)))) (node (node (node (lf 13221601413) (lf 26941055115281) (lf 139103322218701) (lf 3326211)) (node (lf 10537345157) (lf 17248428193) (lf 130307766132963) (lf 3219847)) (node (lf 18144022470681) (lf 14832738501) (lf 7315693613) (lf 18144022470681)) (node (lf 26940786647049) (lf 53332287332377) (lf 8523800679) (lf 26940786647049))) (node (node (lf 92919001391241) (lf 1466531) (lf 12913153249393756520478) (lf 3178789)) (node (lf 10671546515) (lf 11953940561512800755716) (lf 9076870068535266394310) (lf 109962437656616)) (node (lf 123705863905425) (lf 114912724066449) (lf 1135037413930598604) (lf 123705863905425)) (node (lf 1044931881915957412) (lf 119311307448473) (lf 8523833403) (lf 1044931881915957412))) (node (node (lf 385041) (lf 4501284809600976371738) (lf 436900846807679008) (lf 3178821)) (node (lf 50031738724379) (lf 127008023060679) (lf 7047258185) (lf 116560715481146)) (node (lf 55528357404707) (lf 981902380739747986) (lf 7449976913) (lf 55528357404707)) (node (lf 129205167022243) (lf 16846151899) (lf 68727664771132) (lf 129205167022243))) (node (node (lf 14026940553) (lf 1564859) (lf 13060772241828668530722) (lf 3244369)) (node (lf 6375612447) (lf 8560262142083443753096) (lf 7449960491) (lf 138552827412566)) (node (lf 1368103) (lf 9076770979996205891734) (lf 679987) (lf 1368103)) (node (lf 7449485359) (lf 53332555702301) (lf 572022031244836926) (lf 7449485359))))) (node (node (node (node (lf 1204357) (lf 7449600047) (lf 68725718491165) (lf 9408965512754617893054)) (node (lf 1812127763) (lf 2089151) (lf 15772442787) (lf 3318163)) (node (lf 10805829787) (lf 15705260236) (lf 16040943787) (lf 139654889193596)) (node (lf 11342766243) (lf 48934106603593) (lf 2023603) (lf 11342766243))) (node (node (lf 22541666164741) (lf 97318524526761) (lf 139103053717661) (lf 3211535)) (node (lf 116558434287748) (lf 140750240481440) (lf 8707908163813707907236) (lf 123155503644696)) (node (lf 53328528777233) (lf 8707854109071898083468) (lf 68726792429613) (lf 53328528777233)) (node (lf 468400752277356552) (lf 53332287234073) (lf 2089207) (lf 468400752277356552))) (node (node (lf 900812294115631236) (lf 12819161239) (lf 123710025162911) (lf 3260715)) (node (lf 48380659310614) (lf 125907571875973) (lf 7047274597) (lf 139649520484396)) (node (lf 3422855203) (lf 5839167571) (lf 8523735143) (lf 3422855203)) (node (lf 32438613270563) (lf 1008925627771322520) (lf 16980599003) (lf 32438613270563))) (node (node (lf 1433759) (lf 1126002723126591642) (lf 9445746397716005191840) (lf 3227975)) (node (lf 981871590655615122) (lf 44535120437257) (lf 7047028777) (lf 138550948364346)) (node (lf 10773348923200854310916) (lf 50583441154116) (lf 60480119504944) (lf 10773348923200854310916)) (node (lf 33538393350181) (lf 1810525) (lf 140754468946156) (lf 33538393350181)))) (node (node (node (lf 4630585349) (lf 12819226791) (lf 123709890977949) (lf 141304291885280)) (node (lf 1466515) (lf 17114325179) (lf 59930162520101) (lf 3195245)) (node (lf 10671579287) (lf 7315529805) (lf 7315742821) (lf 10671579287)) (node (lf 11745419427) (lf 6510288983) (lf 1859795) (lf 11745419427))) (node (node (lf 40133852274697) (lf 97318390276241) (lf 53332690034775) (lf 3211543)) (node (lf 47830433718291) (lf 55530505183301) (lf 1892455) (lf 109961632350236)) (node (lf 10805829789) (lf 6510223437) (lf 139104127639781) (lf 10805829789)) (node (lf 97318121824393) (lf 119311441764553) (lf 2056315) (lf 97318121824393))) (node (node (lf 9887797121271134789636) (lf 135252682358934) (lf 1144037465621479582) (lf 3195197)) (node (lf 10805780631) (lf 954875284611965060) (lf 7047274569) (lf 1753174)) (node (lf 11476967587) (lf 5839151123) (lf 140203773485287) (lf 11476967587)) (node (lf 10994736874783114616866) (lf 6241869851) (lf 17114816699) (lf 10994736874783114616866))) (node (node (lf 3288473609) (lf 68723570745373) (lf 1859683) (lf 3195211)) (node (lf 10805813403) (lf 3837319128084159954952) (lf 128108474212521) (lf 125357748158536)) (node (lf 95119098552453) (lf 4353854988144777773126) (lf 974931) (lf 95119098552453)) (node (lf 3984712917445207425036) (lf 68725718605909) (lf 2089087) (lf 3984712917445207425036)))) (node (node (node (lf 11074084997) (lf 1450033) (lf 123709890928845) (lf 3227907)) (node (lf 10537345171) (lf 17114325151) (lf 486445941139456036) (lf 3342703)) (node (lf 14966579351) (lf 3984911095072614285324) (lf 59930565189677) (lf 14966579351)) (node (lf 1384489) (lf 5973401625) (lf 1040503) (lf 1384489))) (node (node (lf 110510650499205) (lf 3959840803) (lf 69825498701855) (lf 3178785)) (node (lf 10268893331) (lf 55531042086981) (lf 4353900032388126785574) (lf 94569274638376)) (node (lf 10805813393) (lf 6510223377) (lf 139104127590573) (lf 10805813393)) (node (lf 128104984289445) (lf 119311441666201) (lf 8389615675) (lf 128104984289445))) (node (node (lf 95118293049477) (lf 1531963) (lf 53332555735073) (lf 3211583)) (node (lf 119307817394327) (lf 179226167279687) (lf 860261) (lf 2064508)) (node (lf 1351717) (lf 14698602707) (lf 131407344877742) (lf 1351717)) (node (lf 102815948431523) (lf 16846135515) (lf 68726792364093) (lf 102815948431523))) (node (node (lf 5436219409) (lf 69823216705583) (lf 7181492323) (lf 3342667)) (node (lf 2214846491) (lf 8560262142083443769540) (lf 1925227) (lf 138552693194836)) (node (lf 774711505958748292) (lf 9076798002144061571270) (lf 1007667) (lf 774711505958748292)) (node (lf 1062946280693858444) (lf 68725987057749) (lf 572024230805094462) (lf 1062946280693858444)))) (node (node (node (lf 1351813) (lf 3288703017) (lf 123709890863261) (lf 3350935)) (node (lf 14295474329) (lf 12752126112) (lf 128108474425541) (lf 1245208)) (node (lf 53328528793629) (lf 15906480325) (lf 8389501005) (lf 53328528793629)) (node (lf 468400752277372964) (lf 5973385289) (lf 8523800663) (lf 468400752277372964))) (node (node (lf 110511187435657) (lf 1466515) (lf 12913288357932669026334) (lf 3211559)) (node (lf 14429642899) (lf 11953940565911115702276) (lf 9076870068535266394278) (lf 117659019165736)) (node (lf 15100813465) (lf 123709085524113) (lf 1957999) (lf 15100813465)) (node (lf 1044928033423917192) (lf 123709622395033) (lf 8255266875) (lf 1044928033423917192))) (node (node (lf 385055) (lf 855786745484361882) (lf 436899747296051232) (lf 3195205)) (node (lf 10404368998033204142098) (lf 14362935495) (lf 7047258153) (lf 117660227125306)) (node (lf 24741763391493) (lf 1744981) (lf 7449976881) (lf 24741763391493)) (node (lf 837765199746654370) (lf 14967070875) (lf 563017030879117372) (lf 837765199746654370))) (node (node (lf 11879587985) (lf 12819325103) (lf 15504023779) (lf 3342673)) (node (lf 2080595991) (lf 181426532859980) (lf 4501501009324950700074) (lf 139652339056726)) (node (lf 56627600613411) (lf 9076798002144061472918) (lf 549504032302579762) (lf 56627600613411)) (node (lf 4228243499) (lf 68725987057693) (lf 9445881521099734106302) (lf 4228243499))))))
set_option maxRecDepth 524288 in
private def p2425682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x215e01984e5034d215601381a290a70d2c1b147bb824a048409482730c4a189a3cdc51d0f750e9e1978728856714342b440498bd217b42e285c70a760c1a015c033074e1e6a009c049056600ac0af801290a31a1421e484f86520bf2426c2b306cd212e10f85688f8718b416d431f8952129418f82ce8f67018c11a474f84fa1c7414f82290fb602e4352471d845a0a7a352c23b0496093c2c085ab04c2075c0ca469d8ba60f9234dc69b0e3a1a8234dc39307561a9234cc3a9074a1a82347c37906f616a4170468b848609040064035806a020a343c4730afd19d62c3874e8cdf11d42bf465b874a1f0a002c65b0009195632d86548c87196c321463b8cb618ea311c65b0c450bfe34382fe8c831a6432046318d3218c2333c6990ccd11f634e847c8cbf1a7433746158d3a1852327c69d0d1d18a634e865e8c4b1a7432740618d36018223ec68b08f90bfe33a82fe80c31894030461d8c520182002c61d00090e661cc87b290930e243e2475184761d42253c4eb094d1dfe264877e8edb08ec3b6437f8512182c224860306fe11a2423c3290acd21162a384710969210e3f085dc908316a416e84bc907f13e42fa426584ca01823bec0050efa18ba41dc5f70aca086c41d483d869615fa41dc5f50aca0414111862b8c5609ea30ac615000920e601a81ba906f151c2fb48358ac615a42a182230e5120ce1fb85d88c1f114c307483189060552417c0bf049d20b60eb826090571744130482983b20552413c42d06ed20962d985110bb1208e2d680c1049d20862c68600903f02ec1bc481d847617440ed8260903716c42ec46a7887610e43944693890612aa2c2c58500c118de055879e8257018409585858c4a1a6c31b437f865214fc2b3437986f216141bf465989d2128a315c65900c10996349862a84bf09942c6825e87b30e6c1d186a687af0f5c1ec826290331b8437484330dbd205e13a82a4902b0a2403482290549129e0b8847f094d204e05585fa9023093c12680b90eb5203e0c5824c901b007c054480b84ea14fc2fb480987aa0f4c1bb471f8a7e1c7a403c285050601a239ec2330e79201605d80d88c0b00f404146038c0a160430148038476098a400c57506c11ffe1a383728ffb0cc42b4479180761e423fdc5b10bb91fe6055842d06f51fde0eb81548feb01040e047f3869a10bc1b747f18b6217e2308c69b0c220012330c6990cc11fbe2db87ed87fe177233bc67705fd1fae28685ea8fd316141b5474586660bb2107c251049e083c3a247e78156031a3f2c58104991f8e1fb83628fc315d41b147df85621efa3eec18702291f6e118822900d1192e112864b00c11f66092845e8faf0e9c3e147d5874e1eca380c60d0e01189e31380608fa70b543e8c47109651f3e08980e88f9b018433c869b0c491f2e0c6824c8f7313243dc47c987f20d8a3e3c31b063217b23e2c34706c51f0e198845e8f8302fc12846718ce20bfa3dfc47109291ef605d837c8f770ac426c849a8f43024c3d047b988e2147424b47b7893215e41b247b58176093a3d9c1250f591ec615583668f5f0e843d6c03301991eae2e186d88f5303540dd47a7830e09323d2c2c9095519ce0af81a68c370bfc30d86728f47162c16083af06d51e8608780e88f3f00cc1d580c88f3b15cc24b40198f1605cc0df84a509520c7c00c82ce8f37139419882ec8f3302ec128466d88fe16a416e84e9098118862cf85b10ec905ee24b85730bb50136197833705fe0134336869b0c4105e611d827d04c500260bc800902f51e5e1ec80e68f2b04ec11982a68cb318ac34986588f2714642ed479182e606fa03fc07f00d11e3e164836a8f1b11fc16284e909511e2e0b982cd09511e2605c80688f0f0d4c1b547858902128a3c1c07f041201a2309c6130cda0bfa3c0c547086615aa3bfc471092d1df634e86148ef70cdc2b4477985c613b416f47778b62176a2fec11307be113a2fdc34706e115ae2fe856b0bf515c62b885770bf11da611687688edb07543b64775858a128a3b9c5470ac51dc62c485ea8edf0b741c0466f8cde0bfa3b6c28d04c11dae2d3824e8ed305a40dd476787ee0d9a140c5c90b9e1c1a13fc27f05011d9621985f88ec716b4367428b8b8a171c183428985120a2c0344761838205340e1475f87ee117a3aec27d049d1d6e0c580688eb311fc2514757831a06fa334c6930cd11d5616e85a906f91d4e2db85dc8ea3093c3a7c58104c51d3616284a88e97061c11e82508e930a1c2d385fe85030a04034474383161d0c14187478b0e094a3a2c10b00d11d0e141824a8e8308ac0c581c08e7f0ffc13785270bc11cf611580688e7714742b4473988e2132424c473789061cba39ac2dd098118d634e86348e6714dc2f3473187f20e6c1b346458d3a1912397c09900191cb61a3838906c9191e34986468e57121c2ca472980c20bfc313869d0cdd04561268251022a030a393c35106f91c9623f84eb097d1c8e2a385648e4310cc22d471f885a17d238ec3970dd91c6e1a883768e3310142ee462d8cd6187e030861f0c591c5e1ff845a8e2b0aac1b241e383ee07d40a781e28c33001403086150d3a189a30bc0050c32185a389c00505fe185c34c86708e2316dc2ed464b8c4a1a6c325470f82720a92386c32f07fa117a385c38f07521a92384c2c506d51c0e26b84cd0e05) (ReplayFast.packedGroup 6 0x17e4013843d068e1cb405788aa80070e8c2c286270c3a1ebc06380cd0c5218c4013849111420af40018672892311cc24884968ed700cc175469587561baa2bdc5430bed11f6143876a80eb00b411180cd028a069403a85670a8e11f227ec03305d903fe2db85d907de15bc44c80fe8397216c0e5812109f915be200856d8a3e17622a2c22300ea15a227ec36707d21ca4309821b1152197407b447b86c620d41a483d18c2619720e5c3e9117d03fe1d180cd005a009c3d783d101fe0bfc32f86130d2a199433d865d06720af42b1856906ca1cb410d819b0ade15e416b84b70a9903fe1d180cd005a031c3d784fd046e11ec0e584ff0a8a03fc0308679067215a40ce819b029503fe08080ff04b913f61d180cd005a009c06387af111e086c45086e5020203fc308865d0cf20af419c83650ac615f427e40f78c9e0af2044c3a3116a22dc10d82230b0a03e407b879f0192009c0ce84971102126c2bd856d0af2022445548c386920d8a45fc6130cba20d63d780cd06ce009c15e43d18746165c44987af019a1eec01683d1106922662db85190bb20fdc1f78401113222d623a88b4916f0e8c2b4856500ea22dc07c80f70f3e032419c8027117d230628685d70f6212aa45fc67d0c2e08e41a58088916f04b42c286390a8a197a44cc3a30f5e031c0668027005a223c10d819d092e220424d856d0af21ca437288aa911f15a42b283390cfa19ec33c86170cbe02b42a28060911b11fc27484a49113012435c487b8bd217b443c85c710c714d4183476f8b521dba339c72d016918f6013867282cf18f40b3481584ea0a8a1bfc37f102920fe14382a290330b5c25b47cd804e058c0d34145834e05140d245fd830a0692248c15b0bfa1242024c0490dad1f1e2a285648f77165c45147239102223c28d865e8dcb0e8c33fc0ad018d18d628d850f092619dc002834b06c917f611c861689f315942b4820507a31f3419c404980921b3202ec42d0bf1012634f85fd074601742f485890b02170c2e285c70f560c1c2cb85ed00921f1c28685350d8a1b8c10f816109c61c8c2b28857033e125c372853f0db605f42bc887b09860b4c16e82f10dbe11b440c836e843b08740d34123805a048c06640df8b3617ea02ec8b70b2e0e8c27185bd1126017445186270c3e1a241e883a309c6165c44988a300ba189c1f480df04ea17b428688bd10c5037e1d1859709c6228c2de889300ba189c444883f0afa0fa40928635111a13e406f88990f7609621e8c3d104ea17b4286867f117b085c15243d18bf217dc448843d0a860d1c1e8467f8c3e19fc31385bd0ad2159418683390a861ebc32f80dd0b0922ee361853b117314cc18348b78f5617a22fec5fd0d9122d60ad84968bfb17f434f48b3824e117a458c56910c60cdc31348af8c2a185c31385450ce113f627e825c915b00cc0d147018c121c02186c30d06160d9a455c6770c26001432e82370cde0af2454c21b0066227619881a5040a159a327c0270022069a1e8c3d10cbd13e60018001047222721e8c36306220d9202ec3a30b2e00b4066807500e601742718569034a159c0d384f90a8e05141e8857d04720d940c280110c2a18fa1e8c1450b7a0f4423e864f09221854008815f06ce0c54296447d8c7e06121e8c14506960d942bf8185092611f431f40dd869203741f8889107a1222e448843c91130e8c06680270f5e018432e862709c616f42cb888d11162124444872c907f0fa41b183f508ae115441a883f0cbd17f62fe88a78c121b62452c5370bd5227627183a307d2189c30e88a10c2a199c019879f06620bbc176834b015e0ab416d889d0afd183630686d0914716f444f887d018d22461a483cb06c522361f4888c8bfb224430685fc80f304a403c45fd8b2e0e8c44984e30da2226c2de83e910b6189c44686d311321b0c2fe86ad073204941fc8849111517f629b86d10bde21e42f5858b0b02171c183830900b2197c07a85430bfa1e842fa837b08661b3a3bec77d016921f62de810310f9228603086270cba18541a5836306ca0c4415e489f81f603f42fc45858b0a04b244ec4770cbd22461d185970b7a224430686d1078e0f0c44d82e506da138c449888a80f300b4111833700f1222e06380cd07d2216c013862704ca18a44468633111602d244dc5bd086e21f2448c3a30b2e183436883c7024a048409484e30d5a224c31385bd07d2223436988910d86226610f8863112f144c44ac5230cbd218e2b48565065e218a449c5bd04ee152c2fb488d911a15f411b823906ca0ae430a489190f214dc2f585890b8e0c1c161805909460bd4193488d8922220444687b68923056c0b18615069615fc2488364911f220424d888d856e197a445c34b06c60d94444c3f505791dc63b884aa910f146c338488584ea0a7a441c5470b3a17d2440c50f08e6125a1f4c34907d20d8a43fc5430a1e159243ec2790bf11966161865890f7125c0cf846f02fa12fa43cc5c50a5e17aa43bc2a905460a143ed47238bda17a428687230f5521d61a387c890e70b4c29f84bc90e314d4297830690df058424b47c9873a1f22436c5bd0ec921ae2de883690d312f426082110ab1219e10f851d0ff92196104855690c7150c32f47658b3e1d9241bc59d106d218630e866705b1217e194856890bb10c421b872890b700b442cc1290199)) (q (ReplayFast.packedGroup 6 0x174c07282628a0b141441548cd84ca18cc05a47f7848212140b487f68d3b039434e488f8b1e128a433c02d11bd1c7e1fb87fa8b8316a438f41cb870a072a272c4e510cd03762e080dc9073168444747918b1e244200cc79100311fbe13687ee8fa7086c46644c7898e1f4a3efc22f1071132e26587de807713bc01d47bd8b5a1ef232cc47f0cb1037e1c480de8f8316b43e0490d8b5a2432476c5d111d924ce0a8819492630f4c228492f8b060c7a496c1db04cd24ae29985e692531b2c47786ce924f133c16a888f911e0dca40bc18d0b56205a47bc23311ed249629b81f6922b09f411d824c907305bc41c49038b5a024a39ac4ed0b56063416e8735098208cc115891485e30e04178837a8e6b063427689030e691f1621984310f891e462778790920716442c1818d09da240a491c1a9053d248628e82190ac91e1616284ef0f09247e051891d8136003248dc2cd09561dc424089198822108c18348858d922214435481789d6205a48bc52f0bcd24562c881bf900e208c034407b80f601140df49138476062c146824c92230dac010808b0019243e21485ec91df133c2a388ee8fbb002c3ee490d86b202fc1c0490b86661172484c021059d1ffe05587fe89ff15040e484fe920f04941ff845e920b06f400b81c08fbb08f43ee47a7847a1e9a3ddc7bb06e5043e36b826b0d85024e049810e920709340e08041100d1c7e16e88410e3e0dda480c5470dc100ee01d8173038523fe2d8883691fb09f415048fb8a32206a422c59d108902f611f80bc91f3146441940bd900e01a405e824e91ef01040e1410f821e030a47ac23d03220942023c04701b123ce00a80d891e310141c5407b837a01ec0df47c1847e1f023a3c17302d60032125c747049523be16a859f086612cc2b985f480ff041c03f48ed8ba60c1a12cc26904b10f961ad808d07c90d961b2857909290fb61f6843108b523ae19884588c9f11cc3274253846608ac40380690172094a1d8c0bb0b5a0ec439348e984660a7a473c5b10f2523761f988dc91cb0fb421884588a2f16ac28b46118c22197415d46c58a3a1b12471c0b901b12386320861c8e330ac43964071826e04bc034406f80de01c42b4410d850e169c15182a1021a1e0a341c2dd0e3110fe341843e91bf04a406548dd8b6a1772410c27502360a7a217c435085e1ca2086c109021a208246dc8c70929233626888cc91b314442d985da91af152c2a1872891ab005400f81be91a70cc4267877291a3049438b48cf82fa12e2465c031066a232a466c5490acd232e26782d505d902ce1a7863101652326263859d0a8e1f42422c4c710891f4e2cf85470fa5231e2b985d89043208412748c5847a16ac0c88254917f0cc422e48b7906e15cc259486f90de128a44cc5b91131221e287888691570d441b548a98a8e20dc2b585b910b922662dd8728911f15e425948738b7617d21d3c337074d21be01182ce90bf0cc42728566907f14742b2483d8b8e10442f44835843e215a416c16d02ea003240bc47f0981205633282d683c3082c0f047f9848220b23f1c24301c6098a0f0c15103c11f1e2ae82e88ebb08ec3ae47c585ae1ebe33386708c5b12d425981810c591e2606387f908b518b631682d685a30dac01082d0804f009c0664517900e093412781930f1104b628b812c8e3316b405d87268e1f08f411f800c8c3302c405786188dd310cc22c46e18b3e10cc2fa466f8b3e0dbc43985f48c7712542bc83608baf14842ed4469817e0d643aa438b87161f121bfc39d066e04a43af41cb868e1f8a001c4e30005022613587fa800b10144214003800a000c44480890b6220fc37440898dba21dc04486c4825b11cc43740898a42087c2ec856907ee0ca43708469085a20fc3748597102a1fc2002c69f0d9a222400180890b6e17741fb840107de15142ed85110a421b0c00286d905460aa411882888113222400185b7074615bc2a286ad04d61b0c0e586d106fe1b6404485d70a220e8c461800481130e8c13586c30a8a1ab42db81cb0da20dfc36c863b025a150c044412d8aca04b42fb437f850e0dfc387463b8b2e166c36c86cf050e11143878469042e217a0e5c56f07ee176428885190395040e07c810308b50dfe10b823106fd08de11b866e8c7308e441e4205840a07f40cf45458b6e09b438c412d842e205a07fc473092903f63cf80f90f5d02261d185b70bb210041f783f70bb609b407f863b0cbe184c04485450cca18e433d86910cba04b402f80fd01f2037c3cf80c905ae0ce401385630ad20af42a6819b06ca16643ddc579096d059e30881668ce7086c3e3464f8ce211d430b400380061b2223dc7e10bb10736239887f0a86086c0e684fe84ef16ac2428191097d000e001869e83430ae40b187b680eb06140d0400391121b342db856f0006176c2ee8511080a0fdc1f786d10c161b64002c3a30b2e224c32f807504ed000e2db856f000619cc28c85d7106a1b4430586d90b2e224c1d1836306ce1eec23d834906961ca40398677005a193c0a28004906b0e8c0e54673800609b42db85d907ee1b4430586d90c7716dc2ec83ef07ee15bc13b854501fd000e13685b70ade14442ec83f70da2182c36c85971126150c2b285f50bee088c0828002892301cc06642778cbe1a0c33b863b07461eec2cb8729025a09dc3d780c7019a) (ReplayFast.packedGroup 6 0x1b52275c4eb0da913b627686d48b5716ac36a44e989d21b520cac4af0329130e26186d4897f12fc36a44c189821b5225ec4bd0da9155625785548e0712bc381455b895e156a23fc47f0da90b8e25782e289e312bc27842e1895e0b82279c4af09e5230e1f788c293cb171c2f446538ca609c2412c3f71049278e26b85668f9f04a422f471184da1c42046c08d0f9d0d761ae854c8baf16dc2eb49e1808602ec402874311711e5e2e4876d11721d3a109c3050222164428582130ab6097c033879691cb09f411d8260824f0cdc1118568823f0cc4472838d08660ff422e8127023e235c4db856681af22e406b874293bf010c0e149cd87f227324eec8d7136e1592402c3b71009276e15482a3046209fa4ecc27d1299275e28c847a93ab16d41f585d890971484425463d843e18f22ebc26b0bad274e20288fa93a309bc3bb49cf80d60ce24e6c11f08b51f661fc87d88093175402449cb85520a8c142873c93931014424417b89be05ea06dc27901b51a4e49f869282f705840bd499d89de26720afc15902be1c4a3e7c3df0f9d099610d822304c9011e47980468ef31b5c13686ac8b37166c3674009801205343bc49c78a020c1a23ac59f08e927162a481810971270e11181a49383088c10d8728937f14844dec26f0bc114562d985150bb126ee330867c937310cc1ba4847908e0bea4bfc54112fd24f626b893c83bb0774130408f811a023c19049ad843e26b24dbc5f50ad607ec44c417b8a4e05ea4dac109018526ce13585270e2125a607d896893630d4c18349a18a622682417c23f105d26be16484aa918f231c24b49a58ae6256a2abc3f51349141e0ad8614841b141c1068556935b136c0b0819e925b169c3d3419d833a032a190c5d112590076190801c90df21bc25249ab8daa0b74367472187221c822b8c36b04b30b041834087810e031a06dc5bd01b610dc2b882588913162c2e285c7091126462e9859492ff11dc25944cf899e134435e491d82fa211234bc9611239190e1e5834d06dd008e011800c8a13162c2e885d309130b241b5435d8c861a5a0a9c50902a6122204ac09506b923562d5897e8a2716ac46a44ff8a2613fa4bcc5a712f126060b689908d6f16b435b49358a8624d2225c5a5089523be2ce88ee916f167445b49738b5625ca46ac4eb11a9249e2d0892689ff16fc27f4003832e000a355c5ab13010c8e19186aa8d070ebc34147a589061e921bdc5ad06f50f6622983d892f708ec4bd49418b5625023ccc4e303491a262b28567061e0ce2292c4010a4a17622fec5ad0f3117ce0a285fc887b1a2421e44b7896e134c16a85f309711ee60b087b88f9716ac3e5401d803a0b3a1bdc359017e0dea2f1c20d03c501262f18048896b080c25a49a98b9217a24d3c53303b607ca4d2c2b706cd268e1fa832f08bd268624084a4933f14ec2f543158b7610c42fc431186220c521ecc3a907b21a8a39bc0a10e6d22de2a388b692eb12044ba46af8d5e1ac23e8c4c90fa10e36219838d11d50446130811104cd267616384ac91df151c477499b91ae22642fb49998ad617e42dd88d682230444073449982c612624cbc4770969259629188d6862b0c5424d494980e6259224cc2b9093123be25a857311051d5e04c898688eb11d41b844b789a60b5425b46b389d61d1c3ab44b7929212da357c6b311de1aba4cac10106e10d761f0835c92cb01dc22e415184760542117c1690376089c11780689267062c0dd44b786de15d42bc85f912ca12da3adc75b0495242e11d8261049a082c499415182a2242a4c9c2d50d5d264629b869282a309540a8826092170954130820b0329037e21980de824f049c485498f8a7e217a4c6c44f070123d62d588f4931717242f34989812e0274006469d86a61a724bdc5ab03260a3412a4941890a25ea3cac9410db1112e3ca844b0c01261e050800c803316440c680190e1d261601084a892e308fc4b848d5831a23543878250930706341254981831a094a225c44b00d125fe0c6825303810b36166897d82ea12aa45cc13b026201a235bc0bb0eb91aae35588b90d6d25ee0c884c092f30a244084977807e01a246ac18d11a9006627580188d2b0e8c34a477989861de425f410d8c12170c08649758a5e12aa482c18d120a1c3a4b9c4eb08fe1e2c387859492e30d642ca42c985920c1a4b7c4830b2925b604580a48e9302ac065410d821a1d224b5c62f016922e620a88b892d304040654967815625960be896384ea092a4aec35112b901ee275807a92c300841b5407b88fe1d1c00c807a90d311fc43c886887bb0f742ca495f8536093a4aec3af0e11256e26d849691670cdc45949598156092a4abc5211035255616a836e92a7147c20385e092a30cdc4a7c12708b9240e12689030495253609a829e9297049422d48e191c2061223ac5751105052e23a814a929302ac1ba4947816e09423dac5ad0f692516158849a928716b438d42138426156a4a0c59f0d9d209e464888305a6209a3fbc1890fed03be13e81d704be03bc0eb825f01c21f6c14f47a582da14e43d2493f8a6214e4183493d8a32126a49dc5e7064617a23a2c0310e8924e62e385ea926f088c10d885c926b15742a5845f08b204a442e49118b7610c42fa855d08b1237e13585da83df0d141b1404d809a07ba26ec4dd06cb0ac41cf83649057))) (q (q (ReplayFast.packedGroup 6 0x3644f3803f100e1ed2069c35308161c22045c5a906a2258a036c3d10575015631482ba809301b42c24031868e0e1c1b1400b8b8e1714183886305d61eac024800b032e022c01885810b1a1b3402a80d3015602ec06f86ce81a7094412782830911015643182eb0f56022c02486cd0736002c2e485af0b02162c2c685890d3e015435683f907320494398838b08b61b2c06382ab0d9e10b405582f10945015634f86cd07361354184859d032e1754214890f11120a6c4af8071049a02ac0fc8547110605f4433899710b9012600581970116218c2e385c90b0216342ea828b05d6196436686cb0736034c3568429121e015434f80490066046c3a4895e80ab145c02a80e881a7022c36688630b86171c2c5858d0b120e6434f851700c60fe439888490556034c36740e980c604dc44480f5012e03a2069c0d3094512260a68194801712241454007800e002c0bb4869902e06343e082de8e4b063439244898d72022c366886305d61eac018817302d600342d785810b1a0e6c43484eb09de1222434c86305d61eac2e185af0b02162425182ab063a0b0c36584e106620ba416988691252220c3eac42d12191ece27086bc894b201c12742eb8c1a27fa165c141100d01760ab88348063022c2e385c5060e162443884ab058612943d582cb09d6172436485970d961b3426288930d720e7c15585af0b02162c3ea86cf00621ecc4c0833500ba0bac01280330d3e0ed4504405d85a61f0c1c0827900b926062c0858b05d20bbc169803306fa0ed434f40319126226c19882e905de00c43e147d58d9a0aac39642cb8b8e1714183858910e212ac16186cb01161b343d584a5073e0b2c2d785810b1a12223d9c0ab01761e7c34f44898d9620dc27982750f4e093c432800d017e1b3a1f1c5810b1a27da069c5fd09761ef2033c0670f65022e2e385c50b120b24507808b0d722834250828b084617b400f8a130c1a034c006891f01321ab43ea869e81a717142e382c90516108c0458a0d09420d7c1f1848902ae284c4c086c3043e215c34f80d311e928362e285c705922832509c5c50b8e0b2450688630d9613a4045835f07c5218e2e385c510c5022e2e285c70592162404588710945284607580a4811717142e382c90b12022c507c8710955022e0b9816b035a16042c6800d01160942506c5c70b8a162443184a287c71eac2e385c50b5e0c1c36684230bda1834279854712ba1b8436743dd867e0be21edc3db07b90f861f083e30b2915262a482190acd210e1cd83f71085207e1da881e94170cfc0a0846a85ef0b741d982f6941304fc06c477589d211fc3ba496385ba258a4ffc41d0bd927162cb85f4937310642f444b78b3a12da432c59d10c926961dc89fe92ab16844aa459f89a22712085c59f1371041e0858106834704ec0d146d18772269234ec4130d39114e03288b88783114c1e043c788a60f1a1e1c4530785050e22981428857114c21543c588a60f121a1c45306850d062298340889f114c227444d88a61132235c46b0da1119623286d088cf119c368446d88da1b4209ec13d0da105060a086d0826704cc368444188821b42207c40f0da1103620686d08817102c368413f827e1b421d6c3ad0da10ed61da86d087670ecc36843bf877e1b42231c4630da10cfe19f86d088c311843684447888e1b42224c4490da1110e22186d0888b11143684417882e1b4220fc41f0da1107620e86d086770cec368441b88361b42210c4210da10eee1dd86d088331064368460b8c161b4209cc1390da10ee61dc86d0940f14bc3ba4a058a6a19624d2c58b0b8a171c4ff44c18b520b7426044fd89ce0eac27e47a98a3226942ec4751811e20b44d041099172062c3d48742820f04240838750928f08fc4a34a038b5624522efc52704de10142ef49bb86160aec4dd833891bf16dc46f45c189da1702500c13b0a2d23f623f8594808f02e40234755875e1d5203fc5c911fa09f40bc82a3045601fa4ffc9190ae127f6297878493f700f406c49f98e7a0a7a4fbc807102127d645c80d893e712142d5823d0b2927c613f826293df0a6439e88cf8172092a432c547099a0b54467886490170a7c13180e10e791816405824c834708cc30241118346079c0d240ef8016075c077811093db0b9443049eb8b5609524f4c3510b5216524f3c70f017623ca4c6c437113e116a4b1c3af06ed249e10f85648f7b16b43de80bb076a2632432c2d509a6151c49380ab12c622da2efc7e10bbd12be1068260842712bc10946d5895e21920a9c4af02a50836257820c8013002436a47cb8f961b5240bc8170da91abe25786ae921712bc48546b38d661b520a8c4af02a11a0e34186d492f725ec36a48f591ea1b52355c6ab0da91c9639286d48033006436a4905920a1b524c1c9830da925ce4b986d49283250436a48d591aa1b52289c5130da921a643486d480f701ec36a47358e6a1b523b7c76f0da91fde3fb86d48b83170436a484190821b523acc7590da9231646286d48cdf19bc36a45178a2e1b52234c4690da9196632c86d4911b223436a427784ee1b52253c4a70da91e363c686d48cdb19b436a47558eaa1b520c9c1930da912ee25d86d48313062436a419183221b5216ec2dd0da9154e2a986d48a9f153c36a45518aa21b52242c4850da906360c686d48b47168c36a45a98b52) (ReplayFast.packedGroup 6 0x6c4115414d8c1a053206bc1090352053c05b824b04fa09d411f847d01ae00244e5822b0c1e1e0445341a9803605ac06b810900b61cf40e0800909e20efc14f8275050e09f411587810db1053e0d6800c8213042413e828704ea002436c886b0d9105362f2841d081a0c1a084c01b031622e44914035806a1d0445c814d029e06b4006823f016e036423e81a90212092a0d4c6f9001209d413e82988213006c0d4817d08fa00243da82a70dea06cc08484b8835b007c00d414f829a006c00f872e829b006c0a687610e7a016e14288ce806b002400d84c5036e08cc4f084ef05c6007c36683bd0132016c17c8329006a06b40a7800d0036055c0048169037209d413e8215048e147436382498b32151c36242478e0a21ac37142158efe1dcc38241b982760a7a0a7c8070686003418c87e90f4d00d600489e105c60ef417c8099027e0cfc403803508c61fa40a741ad850e169c0a7c7a70019016e04c83bd09de278400d81ad036e0aac011870f05e60b040a78169048e016c143892c80b72784004801b02ae016c09d88b907c6201c10a853f04c21ce438286fb0dc6068e2de86e080b7027c02d81a30371091e004813f11c60da404f846d08ca016c305845103460c1440380690aaa0852119c01b035a002412382b104660922158c009047e02dc125847d04ea09f437c829990d61b72123c24701320926004801b001a05ac27842478012006c119c17309e106ae3a189f4807b006c0d5803d100e092a0e1c6af0d69042602183bf01b1006e00d8109139506ce26681af8bbe1b62084c80f021100d615388e30e79006e0d7801b006a062c45c8247038606cc11986fe848f02ec4fd84ca846725e414388e88367070c00d8035031622e40d781b3046611f432c80d88367070c0048599003600d40c588b9030e05f40d782e509a60e4c12380ab08fa0364479803d03660034403881101321be449782b10e09091e1c982d509a616643dd41c3806a062c12385ef0012006c01a818b1172061c0be81af01b223cc021803d0366201c40881c3001a026449784b68387070c00480d18b32134c06841c38492006c01a818b117206bc14c80d911c6070a14cc043007a132c37642498bde002400d8035031622e40c3817d035e0b9412480d911e600f40d9880709962044006858301320c7c2fe4249806a062c123c8b9046702e40e1c24713f106ee01e81b9900e0a7a01ac9ef037206ea00dc0d70706002400d83b50c160efc1dd860d006a0a7c13a880704fa00f40dd81c3030e1314129822b131206c437588650df106c64e481b1116e1ad2115c6ff10d61b7a0d8c9c9132500d600d860d07760efc30583b5070606bc004873d046627bc14c80b9102205f40d8822b0b0600d44c2892e806b002425b85fd0e32144c382401b835e182400d823313de132c0c387570781006e004860905c2035c0d7829f100e0a14143803d0c1e06ec0e18187049213c4005801b001a02442ca849d093e1dc404c83c107021ef200dc021003600d41a0831b06321dc2304c00913c20b8c1de8043070606bc3328217046627bc4bc817d030e06c430486ff0dea262426685470d62211c1fc87b08c13002426686090c1d19964f080430012035c14f89df03760a1c26284ef02fa183c2fe86098bbe229a2fec6ff108a1bea2efc43311dd144e43280088973183411544b78dde2114379424587a61132115c7b5070611f4125860f02fa0eec37c86f70dd61bd42d884b7106d06be0d7822b03760424122829e84a71c1c37888650df908ae0d7823d047e16342c3859100121cf41298131050a06c447184b9089612a4115444b80421c3a115c989130e0e0c115873d045a085c05480210da61b0c36686ad0896177c30486d68897133422586010bfe0b8c224853f108e0f0225cc58704a606c42c8870f004212a436c858704a605f400488450da506be2c381b9035e094a0dcc03d100e042414f40d185aa0e4c25c4009831a1aac00481bb007a201c068898280131aac004803d0372241428b40098a26055c0c685ab0be21f2c2fe8275050e19940b48485001214fc3ca88d5098a144c39286d30db21b162fb879d0b7a1b12332c18d0be216ac12880b709f517c611e823f09f7007c00644b186aa0032235c13d067e11aa16cc4b105b21b8433285b90cbd12c62f8857f096213ec3d782d8901f08ac45c44b1886615e41b7857309621b820e2c1c9038a1ca23e3c4331291050630689cb028204cc39e82a08e9b095c0014049818e012406447498c362142342c61b0d091c960c68a028933145445a85d90ae6125424c82b70e250146118805103ed1ace0b188548d0300b44e1465980861bca314c27d02f2253448145e389de1d32265c5ad100e203c0df42b185aa11c415884b30f8e132a229c453041d170e20c85e48973151c41c88b712ce12e22d7c19f02fa12fa289c513016e1aca29ec5210ac9122629089d088171484271821f0ff910260058916870316b420683d306ae20241c080bb078d0b9e20e85e48283201c0a089ca834f135c28e8161043e069c24d856900de003c17389ba870f0b7c25e436384da2372180c5e303e90bc618083050a79041e13e89db0542041c3ed42eb82660504034429b8812184c340428b8b4a111430041f993b60a840a0827e81d316ac392404780c6011a06fc0bb027e)) (q (ReplayFast.packedGroup 6 0x1e943614477905a1b0a238c71d0d8511b63ed86c288d71a9436144678e9e1b0a231c81d0d8511463b686c2889b1da4361405380a61b0a0e9c1d30d8508a611486c283b7076c36141d983b21b0a225c5330d85111e29886c280af015c36141d783ae1b0a116c22d0d8505de0f28176846b079411a41e383c61b0a0fac1f50d85016602c86c2887f14e436144358a761b0a0f9c1f30d8507de0fb86c2846314dc361416f82de1b0a0bac1750d85087611886c283d300b410e41a584fa242a088c033044e069408881e90bb50c961da8466850b121c414422f864a1b0a0eac1d50d85061e293877e808316b411e87a7030e132c1428041045d1076309868d0a590fae2dc857a87c7023c34f43e18d861f6c15243df8d9a0b14069893f09550f5e34986c28767143429b83b2878304ac4d143b3924e1b0a1cbc21f107d033e40382a08033033c00c439584420bca086c10d0d510e4e1dc8708870f229436141b586a20d5425882df0e8e06d21c2c87b081224621c1c4190bd507f62b481fd0ac50e062cc87d082e313bc0b889de86eb13442a38331066e0cbc0f5837311de15ac2fa81810ae615d42dc88990966197c144881486e713442a38331066e0cbc21984370c5a11dc42e87c50b3d05b60b686c2864b002c39942dd82e21b0a16cc3a70ac50a6623b84fe803300643e540e981d216ac0c680190c090a2621a899484b310cc37081eb0ad615dc2ba82d906dd03ee28d850f09c6165c198803305de124c42b855f126e088c45f856b01f626da109c3eb122227520d9c3fb0ad903664618685111502961d680a4811f0ea4047860d07060ea41cb86cf07461b341d586cb011e10644ae86d309ae22ac15586d1018a179428681b301b21efc2d441b38da210642f2850d0d9e257436984d711560aac3df89aa81b3106445586d106a20ddc393844101b2112c4d2872b0365023e1d586cb07461b341cb86cf0752023c084c6d90c160a242e585cd060e105c3d1408f8dae0e8c36683970d9e0d441d586cb0706023c08486d30e120f9c3fd4109811e239c36b408f8dae16c41d186cd072e1b3c1a883ab0d960ea41c1808f0d921de4087841b0272257436981090b521d5416e8377088e11043d080f500a6016448f8069060e12140c885510985042636680a586a216b4413408f8bde1b5c1d186cd072e1b3c1a883ab0d960ea41c180a50da6034c384841b082e1ab4183826f0ba21b0c3a8893f03b6023c10984e8814b1b5c2d883a30d9a0e5c36783ab0d960ea41c180a504de1ab4084873507460ea40d386b8821304e420d85970a8e17d441b842d04ea1a74232833b060e17440ee80a30fc60032052c6d7072e1b3c1d186cd07561b2c1c186c3014a0964361822d0dae16c42f7883704ea16b4489810884b314642d8859706a21d543fb881b07ce0a62052c6d70a320ea41cb86cf07461b341d586cb09ae095c2d8859706a20e0c06286b910360f9c19285a905ba0ddc21684410bf209d440e80a506760c1a052c2dd08d2207418382590f460be43fc8015123e0292192c547107505fe05a877d0c6611e40bf866910310c164be86c2860721dc361407b90d2063403d42b18a321ff2119c2330ac9078648f86ac83870fdc42989d5093106be32d86ec82a717a4495891880ff043436c407182820434004823b00fe09f439285c911ca05e4038890302a60c940f08303060a14bc43c848107ce10ac1b98785038624a435482b10de5054e004827d047617240bc890302fa239408687250282054c3818373035e17f21b9c27d047617240bc807f00e216b4411882f07c2039a192c8a5045a05c44928325047609f44d383d7060d0d361e882be81630b544aa8375069a02c43944343875a1c6a0f5c43110e5079e0f581e70efd0d0610384b4863f08843bd416b82d606d20d1c54703450c6e29185628633087c39d407180e209f411d880a862716b40dc42f3866a15a215dc3e90e2507762e8824103b90a2e092878885130ecc222828b14160a22158c1250cb50a7609987830541044e1ef811308990a663c885c081a70ee406942538576003c06642498ac607f4325424781da031a119c49501fe11c42a6422b8b6616d433840778aca01dc2b1422789ce22b210ac00b11f9082e45c806592ee201201ac347077e019438a8034810304fc1df80df05460aa41438285100e0204235893108d901c6472823b053a01c4105862883bf16f413a8837019f063427680ce83830c4c18782ee837713d41c3407780ee192a0dcc23d12dd06de30689b8836b120c2f141b3884e1a5a0d8c06b100d06b62d8890083571a042c241a9872a0b54321837312aa197c058843e833306642b2416988221e1a0a7c347070a10cc337414d84d6239a09ec2eb054d042614f82a10c1e0baa06cc96112d9035e11d891501ab240c33a40cf850a201c39e87f4807b0b7c261403580d225dc09e83dd01b20b4c3ff401b844e24ca004c01b001206d401e80d50375002600d8109001202ec2d687c10e9613ea004c01b01ae06ac05b84fb0212016c39e81c1003605ac0b4803501ae06ac05b84c506be00240ab80cf101a0a7c4ec8275050e091c12486d881af042402d873d0382131401a800900360e0c0d4814f047e02dc4a38743049611f42c18581012e09d413e855b01ae0efc27881710942077c285814d04a6) (ReplayFast.packedGroup 6 0xce2106c29d054507e62a983ab0ada161c106413d8dae1ae4369813d02c2149c2a9877f0a9a237c1cb853f050e15ac1d586c8827b04f436982870a32135c2a9824f0c1607e438886ba83f3154c0fc413d8da6137c2a98519050e093c30587110d920eac228813c849f154c2bd41958172016c0ca823d049d182e09c82a48c13237c36446078a9a14e42a7856a8c0b1514364457b842e11b42b284490af5180e2a9813f050e0a8a149c293052201a214bc29710450bc620289bc83e70bc40f946018a7e129a2ffc28f090516d620283a313ad16963d585a485d70bac2f045a58e0226e2253c3ab0b4911161d580ef01c60032175c8db0bb2145415b85b50b6e129a126c00904fa11c406a82ea8267272c061c2870aa6002426d813305d6062c3a1824d0a1608fc18b8445018517f611d89130bde04dc47445c189b6154c09c8287054e1cf4224856d0aaa163429c86d50f95140e09c8553051e0a8a280c28f08c5110e2b682a5089211b2217c351022e028c2e389f3001906a600f81a8878309d4403806b0782266a120c5030a022102077c24101dd06a621a81a88843110c18b4303884217a2165c30305961702095c3a901060cc43eb82ad08b204a4217812a841b0eac2aa82610ada08342a640498092227c06345f9899a151c29e45ef93e2038403440cb92b2032a2f1c0cf0ba309b43f640cf860604bc09b846d019d173e09b80688b830a84151822905d50a4e1d582930b990a461d582910b811736070826287bf1b3439b80d307be05b40f282cd0e5d10c627e845905b610c43d745cb871e1ba2195c28709b615aa06dc0db096e22cc45888970c4d012e195804a887f112439e433d888a15b2041c03305dd01460ba843f00a100de01b833d0105170e1438553054d17060ea826081ab08ec0c580d51225015e029805704fe120c006824301c627c2185c30b00d916fe05584b48b6717ac2e281e28b5302ac462436986d224222d3c44509c20d0a2d2c4db089d168e34a839f0d4116862a6856a87fb0a5c14a8068862f136c143856c819b1a7c09280cc822f12d408b808a809714a41fe804b055e0c5a2c1c0e502f1075e21485ec82ab075c0aa80ee8673014c07a430f82c2137c2cb83a303d2068428e879b043e26b418c879d116a0c3c19c84f90cfa227c37286168b03165c44d84df0a3a087c44983e9116112be05184b0889f0a3c2b54267851e12bc1a640ef83ae03bc0728266869b0eac147857680530d34394802910b10df61be8117822e113a2bdc53f0aa90c860718320812b165404a826282ab16240aa41a980b207da0a1c2d512fe06a2075c0eb028510ae075842a815303ac05440e781d6039a07ac0f50d59108621086ac883f107c356440f881e1ab2097c12f0d59014e02986ac80af015c35640f381e61ab204ec09d0d59028e05186ac826f04dc3564427884e1ab204bc0970d59026e04d86ac80b301643564425884a1ab2214c4290d59039607286ac81c3038435640f181e21ab2071c0e30d59113e2f7844e8ab717bc2ad45598bde15622bbc6070db115b630086d88ad717fc36c45558c061b62224c4490db1154e30586d88a9f153c36c429185221b62149c2930db10a5614a86d8852f0a5c36c45518aa61b62143c2870db10a3e14786d88a9b168c36c453b8b9a1b6229cc5cb0db113862d286d889b7169c36c43ab8b9e1b62095c12b0b09071613481c481f70eac07d41a98b4206a21bac59d06e90dce2ce837289b3138c493444180161102177c4e105dd0ac626c82b08633136c18c439789b60e5a06bc27d01ad14de1c787c68a6716c42fb453187561eb21cec39d0fb1063e0b6818e81df090407740df877e037a297c481140d0e861d0884c83e312040f84513881a144a296c173133914ae2d6882e8887110c36c44a188461282289c60d13c90bee4d582fa861f0c2c187849a86af0d5c2754445888a1b62285c58d0fc913fe200852b0bb113ee2a1853c89e320ac35643eb80d61fc41f586a6872310cc1c8866e83e3111c16641c583e207b402581c4882b105435644eb84762642209c4130d59110643885c287cb11041f244d1882e1e3a1b2c193097d0c161638304864b110419241c98da60d9436541c7838e072438944c98b1a179220dc5b1083513160b087a8883714844194387858a034c0ec4135826a1ab204fc09f0d590d76094806f01990816005838680f7002403d41b5902e13ac23f89730f1606d20e9c41b0d59063e0c781d3106104e609c86ac830b14740b089ad040a04b445a835d030912e6136875285df0cc41d282ee896f165c44944b586a21d520b8c22d02e112ce09f846682571f0c015812a80c716fc343403580c600d2253c2710caa19da243c5ef0c1d066e18188b9050608a41504181899216642a3884506ea07ac0c089e30ee6088c0cd850f0a3622a44b4872887af119c11d8a0083b305b41eb40af815e031a0bfc48703b2142a081c10302fd12762e2849c8083010436143df87be1b0a0b8c1710d85079649f86c28037006c361415382a61b0a087c1e5021d12864cf86c283f307e4361430186021b0a166c2cd0d85014602886c2820f041c361406783ca019a077c0ef0d85001e0f28006893f129c361449d92561b0a24cc7970d850a1614286c2890b2684361432186421b0a241c7f90d8511f63ef86c288f3)))) (q (q (q (ReplayFast.packedGroup 6 0xcc2cb80c90a6202ac07c807d0b0a224c36440d784460bca03ec25704fa08ec41d82550a9605f40d54043816e00bc3698519002216c43bb881b04da03b434f86d309be00442cb8197001e023c063853101561b6c41d827d01ae151c0c9846a806f03bc2c585d30ae100be35c802f00fa010c00780110da61d5c01b891d089901f603e80b6805f002401780b7801e023202bc8ed00ad023636b860d083220f445d85ec80fb1b4c00885190b62003c126881b0f261b241f3826d027211c413a8807106e02340c680b7075a0784232807d089902960ea897b051a024c12f402f8da600442d88793001e1a7c1f1806d005e0eb405280b784da16ac3ee81e0805f003c01780a5849a1b22017c6cb0da600442cb851910360f9c2d88793001e09b409c802f08ca10b43f8807584ea11c2017c0110b2e1b4c25b851909ae003c19485691146192c017849080db1b2c36980110b62131c05286ce80cf20241be83768097127414b85c71176075c183403783121132007c6d300ce039c1af81a701ce0d7c00885970da6019c05b804b006e13140b0813d062224f4096851d116a1ee410f84e5042601b432f800f0c7e01d2073c067006e04f400886d3109613140b083110a3a05ec13587b90b621b2436688f9128a0c3c1f7869f0e4619ec11d89cf0a2d02de01b80670da600443dc83e3029a1b2407386cd0b56280c3ae8191016e261a073c3e307360e7c1c486cb01be1b3a05fc5b1106e09d414f82170bf1019e35c8011006e16c43698793006e09ac3648725002200dc2d886d30f26079c2fc404b802204f4369854b124100de36980370dae012c03386b902c21e6c0d34067806e1b5c0a0804b85ca004409e85970da614741d2833111a60c7c18c81fd0ad2158c35c82170a7e150c03386cd001206342d58725052a1b2444d80bf0612012c157842705d20b441b687c2817f21744cc882108b9019e369851d09b900de36980370dae019c0d386d30c1a1b2c008830f01021a7a033c6b90dae00dc0a0404d80ce0a9a01bc0110da603fc3dc86d70d9600dc366804d0d9e021c3418351096a045c1d780bf08222584508404d8da600443dc8161027a165c28e8433071e1e744e2854b0eca039c4ad4037843e1b4c0b08011027a14741cd83e9006e160445a812d09360bfc26c831f06320ae4324854b11ae21740e889cd009903fe3658011027a165c369851d0d721b5c03880090d921a7c1f185bd1136224c18f861d0c8203fc0ae81650306211439a88610d9e186408540ff8022002434f813d0da614743bf849709da1cd42d5846f0af20e4436740e7863e15e41b7828910c103964208241098208442ac4087875e11a4217405f81aa0c8a01bc3f50a520922008c6d302a604cc07380c507c600dc1ff81250022137c01385b50a32196c131401182a604cc01b80e7018a0f8c0c286d3024a0ffc32d89d7002100de099815301ce03141f186d3030a135c28c8187032e070c45a89d50d9a136c093803705ca020c19882b100560abc27a82b503fa158c04289c100be0f9c28a4085824214c202fc53f05a627044578541010a1f0c4a084bd001a0db42c783c512c100de06283e30d96017c36483ab04760394280817905260c1c222821d00a604dc01b405f8a32135c4ea88b5038616dc0d980870242094c0b1805f01fe19fc308405f82c6017c45a865f0e2601b434880ad033a08ca043c4d70a3216dc2ec81b3024e275445a81c302de058c0f98055043619cc2b287130402081c11c808704b907ce094845703fa0156394862700aa03fa0c3c18501ce1ae406283e3050e11c408d812f026e1f9c3ad416f8a32135c4ea8253054a220409481fd0e5103c6078825e81cf054c0c281330da6039c34f816f032e1fbc36483ab09b60a820b7c16f09be146417582a882df0fdc15440e7830e1a7c0a985d5030a1ae411683e10d920a3c23888b902620a440ea868b0486097c0b781f301cd0f860a987ef0265061e0c383978d3e0aa604f86cc830f1b4c0a9818502660fdc09e851905d5054e0c381530dad0a860d283d6833701641934153830a229c3d58152830f1b5c366819b030e04cc1ec87ab114e0fe40868317085a252a0cdc6d7030a229c150821d055211b20c3c8a7033606163698187072e0f840c286d687c3229c3d5851d09b214fc19543978d720e5c0c3813307a20f8c34f8125018e02ac143898287a3002435c4397830e1b4c03f86d7072e061626f852703090e5e03f86d70d72175c18586c8854b231c22b8252841b0a3c1d5854d089e083429f853d042e0a94191c12f0b9d06160c284d885470a1c15142a987fa04bc15142a185420aa409b83fc830f04cc369807f0dae061c39f89b302c21b2435c830b851e0eac26d85fc85770fe442982ba8547229c15142d1878a0b4215bc3e708bd092615b863a802314644ea84d70752236c4638515002201b4131832f025204841248568852f179c19185e881cb0a3c072426393aa117c28a830b11b5094e1d489d5118e126c24b83fb08e60f4412940e581ca098a14ac58f06a200f2032c0bb11e61c3c3da8297052a019219ec553062e10fc2e1420d8aa21682099c133050e1eac2a982a3041a155423085e883f3154c0fc843f0c150ce62a9844908c20f8209ec4d70da504ce2a9813302790a76270833c849f175c364408d811a) (ReplayFast.packedGroup 6 0x1b2414781f8805f003c23f83ad0a1227a2016c00f01a607943ba40118916003e007804b0d99003e029800f005e004402186d709321b24016806303461b3a031c0110da60ec416988c8805b003c02186d7005a126436486d300121ae426f802f0022165c02d86cf071e018c08f86ca808700bc0088067008606b43674043805e00b41b687ef0085019e016802f002216c400783d70ba21b22031c02f0022165c44d80c5005a0b9436784b7071e10cc4a88011005e10cc430861d021602cc1b7405b8176026447a898680a7012c36680530d3e016c01783a90da600440168125004e137c1f6870d030216ac03188b500ce22fc045865a80cf00bc01681250d9602dc05780c70b7e1b3a031c6d3002200bc01681250752060438685970a1a03ec3658063086609642ae845c80c700bc00886cf13560d441d7811700ce24e202dc02f001e1a7c1d4802d024a004436983ed00a6165c35c8071027a1b24386889b096e01b4238805b108a151c0be80770a16143428785eb074e0ada02dc02d005e003c2d5818d0f961e9c125823f136a0304006847d01d5014e36b802f005a0ffc046402d80961b3404e802f07520044369805303021b4c031813d0022165c04e802f0752014c056889b00b622d425b8127005a187c470866b0d66185403584330c320d3c1b8406b805e004416d86cf0056021c365405b815a018c09e809d00a61754369850f0a3600442cb802f075212dc44d85bd001e00b432286250cbe07ac488855f079a0f3c3e682370c2a073c139823904b5014e00885970da602740178063001e04f42ea804b015a16f425b889b00a6151c1c0888303d601dc28d850f0f8a217414d81290fad014e0088597005e018c007813d015a226c25b85bd00a60db443686e104ea14fc02d806b11760f2445885370c9501ae2d58063001e109c2f585890b1a162c2e285c70f960c1c0dd805905820c9c1b580a301360bd413b800c80b7018c00880ad0b7a00bc2cb86d3013a0ea421380530dc2150c29f886d04ea10cc1b685ab113612dc2ea804b0a1a146c2ae85eb126a11742c4858d053604a43e587f313da06ea029c0110b2e00bc031800f027a02b444d84b704ae014c286806b11761afc03b83c9010e150c45886bd0c9601bc02d406b80c6003c056825700a6112c21a850d0022165c04e802f075204f444d84b7031a01ac017800f0022192c45883c9060d01ae035812900de201c065405380c6109c00785eb0b1a1714064822d0f960a0c02988068193018c00784270bd6171c2e2858d060e1afc02c87a309ea032410e8229037d03262f585c50b1216ac18083650b6501b601780110b2e09d4403831500d902b6031800f0159014e02981e281170044017842d0866115429886cf01161b2a02fc27d00be11c205bc04b0da6193c308849480d304bc09b846d04fe01a40ea80f103e90276025839680b700bc19883a50da60bb417782db055e1eba025c05b0022165c369802f0736135c1f4809d07f204943e4873111661f84386857d0572263402588d70bee18ac10181fb03fe21fc2b282bb0926052a04ec0110b2e1b4c017839b09ae003c03180ad113616f41f4805b0aae02dc025833702520d7422e80c7110e123c21986310139012e00885970da600bc1cd84d71136224c1f4804b001e192c43f8728816f1b4c0088597005e0e6c26b85571136224c2de83e900b6220439187b70e520e9c317812906ba1174063848d0866027631c80b480c7003c0178011090e033a025c0110da600bc1cd84d700b6068400783e900c6012c04e80ad8d9208ec13e85c908c6200c2e684830b06038c236800d03520c1a025c04b005e003c0088487020e1b9a04ec3f910a6049443a894b015a031c21b896a80c700442cb86d3005e0e6c26b805b03020fa40d08893113600b439180ad02b618d41a58239024e018c2ab8728805b18fc313802d044617ca02dc69f07a21a7c02d800f013a126436480110b2e1b4c017839b09ae226c44981a107f222cc42983e90c4e02b62838722813b012c36b405b8d3e00442cb86d3005e0e6c007813508ce1b2444d889307d20f0414f821d08da08a402d817d108a16ac0c880bd00fb0274006406d80d6266a025c02f002216c447c86d280871b3c35b86c8805f00bc366807d002216c4369804b09be14940218139005e14643c9881b116a0f9c1f780ad0e9a1b4c02584df002201f428c806d0086165c0e4803581be02743678389006a1c3c28b40ad801e194c00780110da6191c0e6861a80af015c23680e101e9015e02c805680971ae4369804b0a3200440218139001e11c412686c903be1374365404b8086003c05686c10c1a012a056c1410dad010e01780430d99023600888fb0da5010e021807d801e015636b80498c1a0b2a021c01113a61b4a01bc12311461ca2017c037013e00ba01bc0370da6003c046851900221b241368776806f003c259802f802202dc2d8802f0da6165c007851900860ee402a81d30d3e0f8c01b86c9096e01b403e80ab009101f647a81e080db1b4c26f80110a8e1dfc0cc8844806f09f4231803703c1015617286d30a3200442d8835f0eee206c136840707e61a7c36984df116a03b4008859707c620ec12380270246152c2a18713015a0152021c0b70da6146400885b1005e137c021869f07c61b2c03685ab01ae)) (q (ReplayFast.packedGroup 6 0x103c20f881b0112214c1d08307038213dc25b80f510ae15842af822309fa17d42fb86a704f21f0a088c15b00cd03d60198129028e05240a2857f04460d2407e872880b300b4392827d04761b5c34f86b90d9616c42738057022205f431b89ea80af069c13e8139023e118c183841f00b2015c07a81f7003e038c0534047803a04e400c8047035603b42cb802d0dae1ae436485b100060f9c40d80890a1a06d442481b6808f06ac36b85b1034e09f411d801901da0b941f1869f0d72066c27f819f0a1a141440d830707de011c19d82f70d9e138c10f84fb0c7a184c0bd872c833f165c2d8827d034e066c27f80190d7203b417285ab01ee06b41a3866f087603bc0ab84e30a42087c0f484f9033d066e231811f060e107c023833b0335061e036805a803b06c400e81b10e4a06ac36b802d07b20fdc0c3401d83561b5c01683d907ee06a400e81878d3e1ae436581cb030d06de07680f70d9e26ac42089410a7e00343ea85f4836b02340b38062836306ac36b80ed0b2e16ac07b85b11066053c28681ad81da03dc36789ab1082250429f85f5085a2434006808d00dd06ae01686cc83530fdc04486c8834f08ec13e84f080f7002c03d82e6834318344c589a9081a027a0cec60d00160c0a00ec81b0a1a007204bc09700190666207841f060d05ee32e808a82ef0f54215416f859e05dc0654169801617ac01680f701e20c7406b414b87360fdc4008832820f002c49d80fb801603fc2f48415060d02ce330808a80bb054c34f805d0d9501de00585eb01ee019c18e8368803b00b40b2822d003a052a015c69f0d9600ac35c401d803a07da02dc6cd0d3e1b2c1cc86b8805b00b40b4805b0c1a05ea02dc10701f602cc1f3807700b61b3c1c686ca816700b405981698b56002c03b835313e6042c11f89868167002c2f580b300f60c1a07dc02d00ee00f41de80ed01f203ec0b483068283154c1d5828f088501de03b802d0b4a01dc083c02d0282002c0b788a70d720cac10f84e30a7e217c0aa81070d95063e0c88133050a0c1a0c4c00b084e17aa03bc02d031200b42d5814101ee063c0cc850d0b2e027c10f84e3079201dc3648893113622c20ccc00b02de1ae20c7c141001605bc083818d8d3e03dc35c86cb030a0aac41a815700cd05060058141018a08f40c88133050a26c44f9414181ee054c0a085ab0962003411f810a830f0cc440d851f0a2210c202ec6b900ba061a0a6c8a70299062600581b6830f01440c286cb0d720aac10f83310566019a0c2c6b90d3e020c365418389ce1daa028c4e30f65003e028800e80530f7c0074011802200a20c0c4d1001d05ee220800e82eb07c400741738626003a0b8c305001d05be0da800e82db0e1c007416b831e003a0b3c175001d059616e800e80330064007416393fa003a0b0c171001d057639b800e82b711dc00741558766003a0a9c231001d0536117800e8297127c0074141859a003a09ec011083904ce0b6800e825f0e4c007412d840a003a094c01102cd049e1c2800e81d303a4007411f83ca003a08ec87b001d045e0dc800e822705ac007410b842a003a083c775001d03fe204800e8017002c00740d381a6003a07dc52f001d03e6502800e81ef11fc00740f18eb2003a077c88d001d03b6274800e81d719b400740e783b2003a070c52d001d037e242800e81af21bc00740cb92ea003a064c95d001d031623c800e8183223c00740b79236003a01dc03b001d02ce43c800e815f230400740ad802203da052c0111141027e438800e813b111c007409b8952003a04cc173001d0236163800e8117004415e408780220afa03dc535001d01be251800e80cf12ac0074063895a003a029c481001d011e161800e807b0b14007402f89de003a016c6d7005e00b404c80a1001a0644501824e805b01b436b83d70d9200b4033803d077604fc2e1804708d900f63f7809e805b003c02d83d70d921b5c2d5847f007a00b404c80a105be00340b6823d0322063c1428559098500f62db84870bc500be007806d0d7216ac23f84e3005e00f410f85d70a7a1b2429f823b0756129c1a689e90aa6044c0bc403d801e00bc143869f00da1ae42d5847f006e1b2401e8553005a181c365804b060e0b2423c81e5061212ac0f081570a621c441b18857023a14444e0404b8aa614ec210403d8d3e1fbc01e86cb03c216a43cf403d801e1e340b681e0806f003c11d83ab00ee17fc0258594805f003c34f806d0d72138c2d5847f0b6200dc10f85d712ae14f436483e70a7e08ec02986cb0222102c0be802f007900de2cb869f00da0f8c35c85ab00c600b4365806f0d92224c01b81e10a621e7c451823d0322161405581b104a900de44984b90e220d8c2038511006d01be007802d0d961a7c03686b90b5611fc13e846300de0b7c0528559098605f4113815700ee07944d7407786a613aa037c00f06a20d5c1d684d1060d018e00885970b621a7c03683e30d72138c1af82130366018c36580830662241c03786c91136224c01485430a22158a037c00f047607840b6819102a9018e007859709c616ac23f877500c614340f286cf024e0d4c27584330c421b2413c89dc80db003c00c807a80d714ec29c830680cf003c3c6816d0ead018e007847f0eea13a40724053801e11fc3c684e902ae16ba025c1e506aa0b3400640438d72) (ReplayFast.packedGroup 6 0x1d4a016c00f003a1b5c01282e50d3e1ae436485b7073615bc1f4800709aa20941cd86130cba00b404580ad004e04844e0402d87361d9a012c02f045a05940de88f70316201c1918470801f003c00e80230dae0b9434f80590d71008e13e830b01aa0c8c24389ca801f001c00e835f073609f40d3805f08c6009408f83070d8201a400784d500460a02012c0070b320e6c1fb805f04ae0b9434f86b9008e1c7c2d8898d039609c43288667106e0b5c1bf859f0c55007600e86cc8047121c2a38375117a159a00ec0130dae00740f04021800e0dd43b9401d800e1ae401085210c1209f40d381dd060e1094064821f0bf2136c1d5801c8043001c01e80c501ce0d4c0d384130d92032436781a309b601ac08b401d800e05e4049815080330c1c35d827d08c5005e02983068027044c0f0400f847611440bc85ef01c6003c0534007802e0064011802d00120094003801d0042183403d813f00a2002c36480130656153c02e401384d200b436686cb073e002435c807b0016165c009803310a600e42f2840d060e00d401886ce8073087c286809f02aa15a41e48543065a071c0af81ec806b002401680bb076a23d4479816e8067224c00583e708060fc42f2850d013e05541ca83250a86235c36786a710fa17ea010c05100161b3435c86cb0d92087c01988a7131e0caa00ec007025a0f9c0a6815302d201242d5802d0d9a1b2c1cd8331071a1b3c05d807708b223d40b3842d001a243425d8946800f002401680ed003a001c01a813f077e183401c803f067e0bf401080a8807316ac07b8807054e08d40c98209097d00d600e80f9004a002400585ab005a03dc36686b90d92087c2718033114e0cac2a783170a7e0c1c1e983db02aa1322019c3f907360fa406d40238032005c004802d033a04d401282a30066008c366859700a20e6c00586b90d961b2410f83e90662224c44d85670ad2150c29187eb0e5219c41f387450cce0e3416d4023802e0064019802302a6056c03b4033833a00b436680ed004a04d42d580f7020e1b2445385bd0b2e053c36781b700722012012c00b0b5600b407b823b0d6e09f404a401780321a7c016800b00da005c012803500660a1c4538607062e10b4030804b00f60c1a030c6951296016e1fc86cc8067014401686950d9a016c0d086b902461b2c364821f006603f425b8799028a238201ac019005a16ac34f869502a60534024812d02d204941e383e7018e02ac22d8721085a06bc34783790b2612ec1284025803203e401a8287114e181c012805d80960c1a01ac019002e0074172802d0d3e01b401286cd03421ae41d1859702461b2410f84e30c7a12dc06e88a3014a01840ac8679038a25943444025802e03b4016869f07b2033401286cd0e620e741fc838b05560ca417d401d81f216ac01680f702a60124096817102ee1c3c08540178032005c00e819d00da03dc02e818c803b0674036812d082a10a4011801d047a063a011c5ab047e0244085401d801a059c18380cb0556061200bc01901f2005c45380fa802f0064036802d0b561a7c0ce83d9003a001c00b823d032203ac08a40078b5608fc003810b01de0d6c04f4017803200b40ce83d90d3e007407680f70046087c271800d011a01bc04d850d01ca005c2b483c3109d008e03686b8803b03e4076819d0b5600b407b8153029a04b407880ef02e20f9c20a82ab0266008c387830702160c841a2835906c21bd436e85bd07210016202847b015e001200cc019003a1b5c01686cd080a151436489bf07ad007600e80350aa6140c067824f0dad00d600c801d005a1b3436b80b5050e04d42d5807d053d00762cb801d003204d4004802d0b561b3436b86b90d9616c4273839f006a15bc03286cf0112087c29e85d70a420e5427d854b0d921a9c409875c811304d403286cf0b6200b436685970ade0f5c36484b701120a7c13a83eb100d02262d5807d845201f2032c0bb076a23d44798096806b007436586d70032002435c84870816033a00ec01901121b5c09a80650b3603b400e8287005a1b3405980b5006901961db8064816b0fdc1cd852108f502ce09a85ab053e01f610e8517017a08f403e40898dae165c00c802d0d9a00d401686cd0b62121c41980638a42033a00cc0190dad00762d580f70aa20d9200cc01d00320a1c01686cd080a018c2a988490d9e0a741d5860480c700b43668405030e1a7c092802d07c61b34424894b018e1b3c21680ab03de1dba00cc01d003201b414385ab0d3e1b2c35c80630816139c01686cd07ee00cc32d8121008e1b242db88330a2204ac10d889c808f08ec1d581a70a020a4c0bc8307001e111200cc01d050e16ac00c81ab008e018e02585530c0e04e42a9802d0d720c1c271841f000608340a04047805a0f6400c80ed05ca1a7c35c84e300b2011c36485b70ade20cc286851107ee03b4172876707d2212415586710d9e018c33080eb02ae022c0be8854808f0eac0d3804702f1016627183f70a4218f442585d9065e08ac059814a808f047c0da8444803b007402386d700da06ac01684050b461a7c36586b90742139c019879f01fa23c4429877d016a05141328632808f007436b85b10b2e00b4366869f080a206c28688f10359007600e804700b204e42cb802d0d9a1b5c1f1869f0d921b2c2d880e90d72139c019800307ce))) (q (q (ReplayFast.packedGroup 6 0x841af83f710660f1c22c850d085a03041bb4021810e198c3308623009e01e4042861c80030004298879f10b60484466401b800a002434c800d050e1b5c365869f0662241c01186c90bae0594116829f023604dc191875f00361b340518044802b001c34f80050d960cc41d284cd0a4215243048563063e275414783ab0a7e15042bb842d117e116409083fb0e51004606b831d00dd003600a800d000e16742a3839b03d6133400286cb0662234c2b380110d3e008401283d08043001c2a384cd000a1b2c1988567042e04b41f3845f0236126444240118a1a001436583310736002c2ea839d0bd60f9c214841511d60044183843706ce13dc1568729043204f200ac00d002a106c36b4015801a001c2ce854703d613341cd80050dae1b2c2d883f70ade14cc4128331131a197c2b3875f0c9a07ec4e080730449004619987ce801b1b3400a8007000a1a64008800d099e002c365869f0d72151c041802509e60554155812d00de1284014400d800e01c400580050d961b2426985bd066224a41a88173106e1dcc13a850d0a56003404c80b680231b340088015800e001417083b11251004600a8005000e133c2ce86d70d961a7c1f186b9030a16c41988213110610dc0d980210fa614440084015800a002434c8487000e001436b86cb0d3e0cc4469890700c500160168015000a1834040402d802a00140058009005a229c0a6828706560c5c0178031048a0472018c0bb04160844125402f82620132016c015000e00bc00480050d9a1ae4016839b0062046c09a83f906ea117a017c005006600b600386cf071e002435c84cd005e1264012c0070a8e00ea00ac005002a183403d851301fe0c1a00cc30d063500560028015021a009400280150032229c0058125062e10b41ec805b08b500960028015114e049a00cc8a7020d00560038019005a00542ce83d90d9e10cc26681a3110615cc2dc85bb08ea1e0408083410c560e9c4a74019805a0054003859d07b2151c26681eb00321b3c21981a30bbe1e0437084750406040413d85b905b2225432b4019800e0f64002812d004a0f9c20a84290d9e068c2e58375003100b634f801507b200f401b8005025a0f9c01c802d0d7100de01b803d800e151c266803d00761ae201ec0070b3a151c0f584cd0b5a001403886c903be226c25b82990a561e9c16c800d0a1a038201dc375043e159a01bc007000a002c0a9812d082a10a400b8171006e0034183823d02d6156c0bf40378b5a002c4b84015800a00540198007099a1c2c01b4039800e04944a5837308bd00de00385470d3e1b3c35c83750866055422e8125031100ce01e800b06a203242d684110846005c18385950be2032a00ac005002a01c4017c0070d9e068c36440298822005a00ac16312320322002c0050dad003e061833c800b005400780050c05003e00a8005027e003c014848908ce1814366402986be001400784890051007e00384050b6220dc441881b020a144428f83a311e2036200ac005003e005400786cd004f10142a984b90d3e1b24478828f07560a74367401f802a003c013801f002a00141b680070b6223fc40d85110a3e220c08283e301b21b32013c69f0d9e23c4366401f802a003c20286cc802b001c01382e3000a034c007802f002a0f9c20b830700d612e44df86c902ea0a3c34581db04c1005600285530772034c01e800f025e1fa42c7858b06aa284400a801f07ba0be403383fd0676271c2b5402f800e009c171800501a6003c01783e7082e001c2d883070bba20dc4ab826d04ea118c364402f8772034c01e812f06aa284400a82f906760c1c2448174804f00141dc80d306a2060408480070b6203241f3803d060e206c44180530a1a1484216837b0221001600286d6802700cc0034005800a004c0078027005e09bc13686cf0d920e3c11d8467023622e438b8433052100be42186cc804f0574013826f04da1b24233823b117205ac3ab402787fe1fec26d87ed0bc216dc29080370d91001636b8013004e003c01885ad017604ec10785910e1e007c366839b0009009e05080310b5a02ec387845280271b5c009800f0e161fbc34f800711a21b3c364842d086608ec1d584db04cd004e36b836d001e0b94009802f000e0ffc34f83e30d9a1ae42cc812509aa009c0638853020500be009800f0d9a00b41378842805b00bc1168165008200ec47b800d047e132a009c5ad001e0ebc1a883ff0d3e0f8c145400f8dae003c0098039005a140c127402d805a001c01fc21f0bf100e6003800f002600b426a83bf019e154c2d88007019e154c09c8547106e09d4441829f085a085c236856701720ca408c80f308c900b601680390bae010a01cc02d027202fc003402d82c21ae2009c6d7001e004c0168035800e135410f85210bf214f430485530c0100b6016813907c61b3402b80030d920f9c20f81990b6e13dc2b7803509b60a1c2a9806b067215b201ac007110620dc082884901b100b601e83b903a605b4257836a8027001c00786b9005a004c36685c10b6214842fc8883106e206c1108219020a18ac1f7840105321ca2016c0250d71003e00782a9005a02d436b403389b60eac0d240318b5a02ec40283b7007e279c252402d800e003c0b08135019e121c26d8287003b0a7c114819508d9003e36b801d07ee00b400786c9021e) (ReplayFast.packedGroup 4 0x9d406887630029000e003800909aa065c00080050006151c2798055043e159428686d7001618341c185e5002201ec20680168007001c00480050b62000c44184390876001c1b6869b09aa1664365869f05aa232c27e897f0b3e189c196865e8007001c00481970b62220c216800509e6175400082e10d9e006c2d6801d068604e402b8003083e0664029809d01ad00260048007000a0344365400d800e16c42a385990a66220c46e88d912a60032009c08f0b461a8a006c1050e91002600086b90026003400480070a8e001436584d30d9e00041f1801b03421b242de801f0d9a20dc4e281050532222c44880190d09007e00583ad08320e0c1a88961013e0f94508401b80361b5a006c0070002004c36786b900921b5c2d8801d027e003200ec0070002012436b85b1000a0b8434f8883003e10b436683ad1285004e0ce86d70026006e00385210b6217e441b88831036086411081050796187c21e4013833a1b5c2d88139000e1ae4006c075106d0006006807f001a006c0098000802b00540034013800e136c14380050dae1b2c35c840b00261b243f78015826a0072000c0050d32000436b86cb0d3e0cc44834001800e001434c801b09e6003426d82e10dae1b2c34f86b90056061400a83310fa60b5415580470d9e1b242db81b30002)) (q (ReplayFast.packedGroup 3 0xb84365869f001a0024290826f137e0bc42ed89530d9a15d42d381430d9d0026003800d000600040258005023e004435c84f3000e1a7c00286cb099a00242cc855305c2009c36685a70d9e0b544bf859f09fa060c19a832d055602c4037842d0b120c5a008c2870aa608b406182a6801b001c34f80050d96000400185c10d7213cc01a8007050e154c305821708da215c22481570aaa037c36a4009800e0b8434d85a70025000e00080030012001c00282e10d961b5c0d086c90b7a001c06888830d9e10b440f4009800e000c0048001007e16c400286cb09661b24008826d000e03440064011800e065c00286cb106e) (ReplayFast.packedGroup 1 0x10006180c0018009000e00040258553000a1b5c005807b013e003c00b838309e6035a004c007099a001400080030b32)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425682 : (runProg 6 (evenMask 217) (s2425682,get4 s2425682 0) p2425682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h32 h56 h58 h60 h64 h74 h90 h92 h94 h96 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u91 := (R (R (R Z4017 u26 26) u27 27) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2425682 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u7 Z1145 7),Z2346,Z3260⟩,⟨(R u71 Z370 71),(R u96 Z1582 96),(R u121 Z2519 121),Z3742⟩,⟨(R u7 Z722 7),(R u101 Z1891 101),(R u101 Z2729 101),Z4152⟩,⟨Z924,Z2222,(R u121 Z2935 121),Z924⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u56 Z1198 56),Z2371,Z3372⟩,⟨(R u74 Z481 74),(R u96 (R (R Z1654 u92 92) u94 94) 96),Z2580,Z3948⟩,⟨Z765,(R u101 Z1938 101),(R u56 Z2768 56),Z765⟩,⟨(R Z993 u148 148),Z2238,(R u57 Z3013 57),(R Z993 u148 148)⟩⟩,⟨⟨Z186,(R u121 Z1279 121),Z2409,Z3501⟩,⟨(R u91 Z538 91),Z1749,Z2644,Z3997⟩,⟨(R u96 Z804 96),(R (R Z2058 u103 103) u120 120),(R u56 Z2807 56),(R u96 Z804 96)⟩,⟨(R Z1021 u92 92),(R Z2270 u124 124),(R u57 Z3124 57),(R Z1021 u92 92)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1495 u94 94),Z2465,Z3635⟩,⟨Z628,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u60 (R u56 Z2664 56) 60),Z4058⟩,⟨Z877,(R (R Z2138 u58 58) u170 170),(R u56 Z2875 56),Z877⟩,⟨(R Z1072 u69 69),(R u101 Z2320 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1165 71),Z2354,(R u96 Z3294 96)⟩,⟨(R (R Z410 u10 10) u137 137),(R u96 Z1588 96),(R Z2537 u97 97),Z3757⟩,⟨(R u71 Z736 71),Z1905,(R u101 Z2745 101),(R u71 Z736 71)⟩,⟨Z947,(R u60 Z2226 60),(R u121 Z2939 121),Z947⟩⟩,⟨⟨Z156,(R u96 Z1210 96),Z2375,Z3385⟩,⟨(R (R u74 Z491 74) u90 90),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R Z2591 u122 122),Z3959⟩,⟨Z776,Z2011,Z2772,Z776⟩,⟨Z997,(R u60 Z2242 60),(R u121 Z3039 121),Z997⟩⟩,⟨⟨Z264,(R u91 Z1385 91),Z2418,Z3524⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1755,(R u60 Z2649 60),(R (R Z4018 u26 26) u90 90)⟩,⟨(R u1 Z821 1),(R u57 Z2070 57),(R u56 Z2813 56),(R u1 Z821 1)⟩,⟨Z1032,Z2276,(R u121 Z3138 121),Z1032⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1508,Z2485,Z3647⟩,⟨(R Z651 u69 69),(R Z1839 u164 164),Z2676,Z4064⟩,⟨Z891,(R u74 Z2161 74),(R (R (R u56 Z2885 56) u64 64) u184 184),Z891⟩,⟨Z1089,Z2330,(R (R Z3207 u94 94) u122 122),Z1089⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1174 71),Z2361,Z3317⟩,⟨(R u74 (R u65 Z422 65) 74),Z1594,Z2551,Z3820⟩,⟨(R u71 Z745 71),(R u37 Z1910 37),(R u56 Z2755 56),(R u71 Z745 71)⟩,⟨(R u91 Z958 91),Z2230,(R u121 Z2943 121),(R u91 Z958 91)⟩⟩,⟨⟨Z160,(R u96 Z1222 96),Z2385,Z3425⟩,⟨Z500,Z1726,Z2606,Z3972⟩,⟨(R u96 Z790 96),(R u56 Z2028 56),Z2786,(R u96 Z790 96)⟩,⟨Z1003,Z2253,(R u57 Z3106 57),Z1003⟩⟩,⟨⟨Z285,(R (R u91 Z1391 91) u92 92),(R Z2434 u103 103),Z3601⟩,⟨(R u74 Z574 74),(R Z1761 u97 97),(R u56 Z2654 56),(R (R Z4027 u26 26) u90 90)⟩,⟨(R u65 Z849 65),(R u121 Z2093 121),Z2845,(R u65 Z849 65)⟩,⟨(R Z1049 u5 5),(R Z2299 u173 173),(R u121 Z3149 121),(R Z1049 u5 5)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1521 u26 26) u32 32),(R u57 Z2490 57),Z3665⟩,⟨Z680,Z1852,(R (R Z2694 u120 120) u124 124),Z4112⟩,⟨Z903,(R Z2193 u171 171),(R u57 Z2922 57),Z903⟩,⟨(R Z1102 u150 150),Z2336,Z3226,(R Z1102 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u56 Z1186 56),Z2367,Z3322⟩,⟨(R u74 Z470 74),(R u96 Z1641 96),(R (R Z2565 u58 58) u178 178),Z3854⟩,⟨Z754,(R u101 Z1933 101),(R u56 Z2764 56),Z754⟩,⟨Z971,Z2234,(R u60 (R u57 Z3001 57) 60),Z971⟩⟩,⟨⟨Z182,(R u57 Z1254 57),Z2394,Z3470⟩,⟨(R u91 Z525 91),Z1732,(R Z2619 u179 179),(R (R Z3981 u26 26) u90 90)⟩,⟨(R u96 Z800 96),(R Z2033 u39 39),Z2798,(R u96 Z800 96)⟩,⟨Z1012,Z2260,(R u57 Z3116 57),Z1012⟩⟩,⟨⟨Z293,(R Z1470 u157 157),(R (R Z2456 u64 64) u176 176),Z3610⟩,⟨(R Z597 u92 92),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u56 Z2659 56),(R (R Z4033 u26 26) u90 90)⟩,⟨Z865,(R u121 Z2106 121),(R (R Z2856 u103 103) u120 120),Z865⟩,⟨Z1056,(R u101 Z2311 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1056⟩⟩,⟨⟨(R Z360 u136 136),Z1569,(R u57 Z2503 57),Z3689⟩,⟨(R u7 Z710 7),Z1866,(R u37 Z2703 37),Z4139⟩,⟨(R Z912 u90 90),Z2218,(R u57 Z2926 57),(R Z912 u90 90)⟩,⟨Z1129,Z2342,(R (R Z3234 u64 64) u191 191),Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1146 7),Z2347,Z3261⟩,⟨Z386,(R u96 (R u91 Z1584 91) 96),(R u121 Z2523 121),Z3752⟩,⟨(R u7 Z723 7),(R u101 Z1892 101),(R u101 Z2732 101),Z4153⟩,⟨(R (R Z938 u3 3) u27 27),Z2223,(R u121 Z2936 121),(R (R Z938 u3 3) u27 27)⟩⟩,⟨⟨(R u65 Z71 65),(R u56 Z1201 56),Z2372,Z3380⟩,⟨(R u74 Z484 74),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R Z2588 u122 122),Z3951⟩,⟨Z769,(R u101 Z1939 101),(R u56 Z2769 56),Z769⟩,⟨(R (R Z994 u28 28) u148 148),(R u60 Z2239 60),(R u121 Z3036 121),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨Z187,(R u121 Z1280 121),Z2411,Z3506⟩,⟨(R Z541 u67 67),Z1750,Z2646,(R (R Z3999 u26 26) u90 90)⟩,⟨Z806,(R (R Z2061 u103 103) u120 120),(R u56 Z2808 56),Z806⟩,⟨(R Z1022 u92 92),(R Z2272 u124 124),(R u121 Z3132 121),(R Z1022 u92 92)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1496 u94 94),Z2475,Z3641⟩,⟨Z631,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u60 (R u56 Z2665 56) 60),Z4059⟩,⟨Z880,(R (R (R Z2140 u10 10) u58 58) u170 170),(R (R (R u56 Z2880 56) u64 64) u184 184),Z880⟩,⟨(R Z1075 u69 69),(R u101 Z2322 101),Z3187,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1167 71),Z2356,(R u96 Z3300 96)⟩,⟨(R u74 (R u65 Z415 65) 74),(R u96 Z1589 96),Z2541,Z3767⟩,⟨(R u71 Z739 71),(R u37 Z1906 37),Z2748,(R u71 Z739 71)⟩,⟨(R u91 Z948 91),Z2227,(R u121 Z2940 121),(R u91 Z948 91)⟩⟩,⟨⟨Z157,(R u96 Z1213 96),Z2377,Z3386⟩,⟨Z493,Z1712,(R Z2592 u122 122),Z3960⟩,⟨(R Z779 u32 32),Z2022,Z2773,(R Z779 u32 32)⟩,⟨Z999,(R u60 Z2243 60),(R u121 (R u91 Z3040 91) 121),Z999⟩⟩,⟨⟨Z267,(R (R u91 Z1388 91) u92 92),Z2427,Z3545⟩,⟨(R (R Z571 u28 28) u140 140),Z1757,Z2650,(R (R Z4022 u26 26) u90 90)⟩,⟨(R Z833 u145 145),(R u57 Z2074 57),(R u56 Z2815 56),(R Z833 u145 145)⟩,⟨Z1041,(R u37 Z2278 37),(R u121 Z3142 121),Z1041⟩⟩,⟨⟨Z334,Z1509,Z2486,Z3651⟩,⟨Z652,(R Z1842 u164 164),Z2677,Z4105⟩,⟨Z894,(R Z2164 u122 122),(R u57 Z2919 57),Z894⟩,⟨Z1091,Z2332,(R (R Z3209 u94 94) u122 122),Z1091⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),(R u71 Z1175 71),Z2362,Z3318⟩,⟨(R u65 Z424 65),Z1595,Z2560,Z3823⟩,⟨(R u71 Z746 71),(R u37 Z1911 37),(R u56 Z2757 56),(R u71 Z746 71)⟩,⟨(R u91 Z961 91),(R u60 Z2231 60),(R u121 Z2944 121),(R u91 Z961 91)⟩⟩,⟨⟨Z161,(R u96 Z1225 96),Z2388,Z3427⟩,⟨(R (R Z514 u3 3) u27 27),Z1727,(R Z2615 u179 179),Z3975⟩,⟨(R u96 Z794 96),Z2029,Z2788,(R u96 Z794 96)⟩,⟨Z1006,Z2254,(R u57 Z3110 57),Z1006⟩⟩,⟨⟨Z287,(R (R u91 Z1392 91) u92 92),Z2435,Z3602⟩,⟨(R u74 Z576 74),Z1765,(R u60 Z2655 60),(R (R Z4028 u26 26) u90 90)⟩,⟨(R u65 Z856 65),(R u121 Z2096 121),Z2850,(R u65 Z856 65)⟩,⟨Z1050,(R u101 Z2304 101),(R u121 Z3150 121),Z1050⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1526 u26 26) u32 32),(R u57 Z2493 57),Z3666⟩,⟨(R u74 Z685 74),Z1856,(R (R Z2698 u120 120) u124 124),Z4113⟩,⟨Z906,(R Z2194 u171 171),(R u57 Z2923 57),Z906⟩,⟨(R Z1124 u94 94),Z2339,Z3231,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u56 Z1189 56),Z2368,Z3324⟩,⟨(R u74 Z473 74),(R u96 Z1642 96),(R (R Z2567 u58 58) u178 178),Z3866⟩,⟨Z758,(R u101 Z1934 101),(R u56 Z2765 56),Z758⟩,⟨Z976,(R u60 Z2235 60),(R u60 (R u57 Z3002 57) 60),Z976⟩⟩,⟨⟨Z183,(R u121 (R u91 Z1274 91) 121),Z2401,Z3475⟩,⟨(R u91 Z529 91),(R Z1734 u33 33),Z2630,Z3983⟩,⟨(R u96 Z801 96),Z2048,Z2799,(R u96 Z801 96)⟩,⟨(R Z1017 u92 92),Z2262,(R u57 Z3117 57),(R Z1017 u92 92)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1472 u157 157),(R (R Z2458 u64 64) u176 176),Z3613⟩,⟨Z602,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u56 Z2660 56),Z4053⟩,⟨Z868,(R u121 Z2109 121),(R (R Z2857 u103 103) u120 120),Z868⟩,⟨Z1058,(R u101 Z2313 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1058⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1574 u27 27) u32 32),(R u57 Z2506 57),Z3690⟩,⟨(R u7 Z713 7),Z1867,(R u37 Z2712 37),Z4141⟩,⟨(R Z916 u90 90),Z2219,(R u57 Z2927 57),(R Z916 u90 90)⟩,⟨(R u7 Z1137 7),Z2343,(R (R Z3235 u64 64) u191 191),(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u7 Z1148 7),Z2348,Z3262⟩,⟨Z387,(R u96 (R u91 Z1585 91) 96),(R u121 Z2529 121),Z3754⟩,⟨(R u7 Z725 7),(R u101 Z1901 101),(R u101 Z2736 101),Z4157⟩,⟨(R (R Z943 u3 3) u27 27),Z2224,(R u121 Z2937 121),(R (R Z943 u3 3) u27 27)⟩⟩,⟨⟨Z141,(R Z1203 u32 32),Z2373,Z3382⟩,⟨(R (R u74 Z487 74) u90 90),(R u96 (R Z1656 u94 94) 96),(R Z2589 u122 122),Z3952⟩,⟨Z771,(R u101 Z1940 101),Z2770,Z771⟩,⟨(R (R Z995 u28 28) u148 148),(R u60 Z2240 60),(R u121 Z3037 121),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R Z189 u67 67),(R u91 Z1378 91),Z2414,Z3519⟩,⟨Z546,Z1752,Z2647,Z4001⟩,⟨(R u1 Z814 1),Z2064,(R u56 Z2810 56),(R u1 Z814 1)⟩,⟨Z1025,(R Z2274 u124 124),(R u121 Z3136 121),Z1025⟩⟩,⟨⟨(R u71 Z321 71),(R Z1497 u94 94),Z2483,Z3644⟩,⟨Z635,Z1818,(R u56 Z2666 56),Z4060⟩,⟨Z883,(R (R (R Z2141 u10 10) u58 58) u170 170),(R (R (R u56 Z2881 56) u64 64) u184 184),Z883⟩,⟨Z1076,Z2325,(R Z3205 u122 122),Z1076⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1171 71),Z2358,(R u96 Z3306 96)⟩,⟨(R u74 (R u65 Z418 65) 74),(R u91 Z1590 91),Z2547,Z3810⟩,⟨(R u71 Z740 71),(R u37 Z1907 37),Z2753,(R u71 Z740 71)⟩,⟨(R u91 Z952 91),Z2228,(R u121 Z2941 121),(R u91 Z952 91)⟩⟩,⟨⟨Z158,(R u96 Z1219 96),Z2382,Z3390⟩,⟨Z494,Z1723,(R Z2593 u122 122),(R (R Z3962 u26 26) u90 90)⟩,⟨(R Z782 u32 32),(R u56 Z2023 56),Z2778,(R Z782 u32 32)⟩,⟨Z1000,Z2250,(R u121 (R u91 Z3041 91) 121),Z1000⟩⟩,⟨⟨(R Z269 u5 5),(R (R u91 Z1389 91) u92 92),(R Z2430 u103 103),Z3546⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1758,(R u60 (R u56 Z2652 56) 60),(R (R Z4025 u26 26) u90 90)⟩,⟨(R u65 Z840 65),(R u57 Z2076 57),(R Z2832 u39 39),(R u65 Z840 65)⟩,⟨(R Z1044 u5 5),(R u37 Z2281 37),(R u121 Z3143 121),(R Z1044 u5 5)⟩⟩,⟨⟨(R u7 Z339 7),Z1510,Z2487,Z3661⟩,⟨Z668,(R Z1843 u164 164),Z2683,Z4106⟩,⟨Z897,Z2170,(R u57 Z2920 57),Z897⟩,⟨(R Z1098 u150 150),Z2333,(R (R Z3210 u94 94) u122 122),(R Z1098 u150 150)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1177,Z2365,Z3319⟩,⟨(R u65 Z431 65),(R u91 Z1597 91),(R (R Z2562 u58 58) u178 178),Z3824⟩,⟨(R u71 Z748 71),(R u37 Z1913 37),Z2758,(R u71 Z748 71)⟩,⟨(R Z966 u67 67),Z2232,(R (R u121 Z2945 121) u122 122),(R Z966 u67 67)⟩⟩,⟨⟨Z179,(R Z1231 u120 120),Z2389,Z3443⟩,⟨(R (R Z519 u3 3) u27 27),Z1728,(R Z2616 u179 179),Z3979⟩,⟨(R u96 Z796 96),(R u56 Z2030 56),Z2796,(R u96 Z796 96)⟩,⟨Z1008,Z2256,(R u57 Z3111 57),Z1008⟩⟩,⟨⟨Z288,(R u91 Z1393 91),Z2439,Z3604⟩,⟨Z577,Z1773,(R u60 Z2656 60),(R (R Z4029 u26 26) u90 90)⟩,⟨Z859,(R u121 Z2100 121),(R (R Z2853 u103 103) u120 120),Z859⟩,⟨Z1051,(R u101 Z2307 101),Z3158,Z1051⟩⟩,⟨⟨(R u7 Z343 7),Z1553,(R u57 Z2497 57),Z3668⟩,⟨(R Z702 u94 94),Z1861,(R (R Z2699 u120 120) u124 124),Z4132⟩,⟨Z909,(R Z2195 u171 171),(R u57 Z2924 57),Z909⟩,⟨(R Z1126 u94 94),Z2340,(R (R Z3232 u64 64) u191 191),(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1194,Z2369,Z3327⟩,⟨(R u74 Z477 74),(R u96 Z1652 96),Z2568,Z3868⟩,⟨Z759,(R u101 Z1936 101),(R u56 Z2766 56),Z759⟩,⟨Z982,Z2236,(R u57 Z3010 57),Z982⟩⟩,⟨⟨Z184,(R u121 (R u91 Z1276 91) 121),(R Z2404 u39 39),Z3488⟩,⟨(R u91 Z531 91),(R Z1735 u33 33),Z2641,Z3987⟩,⟨Z802,Z2050,(R Z2800 u120 120),Z802⟩,⟨(R Z1018 u92 92),Z2264,(R u57 Z3118 57),(R Z1018 u92 92)⟩⟩,⟨⟨(R u7 Z305 7),(R Z1473 u157 157),(R (R Z2460 u64 64) u176 176),Z3632⟩,⟨Z609,Z1799,(R u60 Z2661 60),Z4056⟩,⟨Z871,(R Z2112 u97 97),(R u56 Z2862 56),Z871⟩,⟨Z1067,(R u101 Z2316 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z1067⟩⟩,⟨⟨(R u71 Z367 71),(R u96 (R u91 Z1580 91) 96),(R Z2511 u33 33),Z3691⟩,⟨(R u7 Z714 7),Z1870,(R u37 Z2716 37),Z4145⟩,⟨Z917,Z2220,(R u57 Z2928 57),Z917⟩,⟨(R u7 Z1139 7),Z2344,(R (R Z3236 u64 64) u191 191),(R u7 Z1139 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1149 7),Z2349,Z3263⟩,⟨(R u1 Z398 1),(R u96 (R u91 Z1586 91) 96),(R u121 Z2532 121),Z3756⟩,⟨(R u71 Z733 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2742 101),Z4167⟩,⟨(R u91 Z945 91),Z2225,(R u121 Z2938 121),(R u91 Z945 91)⟩⟩,⟨⟨Z155,Z1209,Z2374,Z3384⟩,⟨(R (R u74 Z490 74) u90 90),(R u96 (R Z1657 u92 92) 96),Z2590,Z3953⟩,⟨Z773,Z1957,Z2771,Z773⟩,⟨(R (R Z996 u28 28) u148 148),Z2241,(R u121 (R u91 Z3038 91) 121),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R Z190 u67 67),(R u91 Z1384 91),Z2415,Z3522⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1754,(R u56 Z2648 56),Z4016⟩,⟨(R u1 Z819 1),(R u57 Z2067 57),(R u56 Z2811 56),(R u1 Z819 1)⟩,⟨Z1028,(R Z2275 u124 124),(R u121 Z3137 121),Z1028⟩⟩,⟨⟨(R u71 Z330 71),(R Z1498 u94 94),Z2484,Z3645⟩,⟨(R Z647 u69 69),Z1831,(R u60 Z2667 60),Z4063⟩,⟨(R Z889 u26 26),(R (R (R Z2143 u10 10) u58 58) u170 170),(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z889 u26 26)⟩,⟨Z1087,Z2329,(R (R Z3206 u94 94) u122 122),Z1087⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1172 71),Z2359,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u74 (R u65 Z421 65) 74),(R u91 Z1592 91),Z2548,Z3811⟩,⟨(R u71 Z742 71),(R u37 Z1908 37),(R u56 Z2754 56),(R u71 Z742 71)⟩,⟨(R u91 Z954 91),(R u60 Z2229 60),(R u121 Z2942 121),(R u91 Z954 91)⟩⟩,⟨⟨Z159,Z1220,Z2383,Z3424⟩,⟨Z497,Z1724,Z2594,Z3968⟩,⟨(R u96 Z787 96),(R u56 Z2025 56),Z2784,(R u96 Z787 96)⟩,⟨Z1002,Z2251,Z3105,Z1002⟩⟩,⟨⟨(R Z272 u5 5),(R (R u91 Z1390 91) u92 92),(R Z2432 u103 103),Z3599⟩,⟨(R u74 Z573 74),(R Z1760 u97 97),(R u56 Z2653 56),(R (R Z4026 u26 26) u90 90)⟩,⟨(R u65 Z843 65),(R u57 Z2080 57),Z2843,(R u65 Z843 65)⟩,⟨(R Z1046 u5 5),(R u37 Z2285 37),(R u121 Z3144 121),(R Z1046 u5 5)⟩⟩,⟨⟨(R u7 Z340 7),Z1520,Z2488,Z3663⟩,⟨(R u74 Z679 74),(R Z1844 u164 164),Z2689,Z4108⟩,⟨Z902,(R Z2191 u171 171),(R u57 Z2921 57),Z902⟩,⟨(R Z1099 u150 150),Z2335,Z3211,(R Z1099 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1182,Z2366,Z3321⟩,⟨(R u74 Z467 74),(R u91 Z1598 91),(R (R Z2563 u58 58) u178 178),Z3825⟩,⟨(R u71 Z749 71),(R Z1931 u166 166),Z2760,(R u71 Z749 71)⟩,⟨Z970,(R u60 Z2233 60),(R u60 (R u57 Z3000 57) 60),Z970⟩⟩,⟨⟨Z180,(R u57 Z1253 57),Z2392,Z3469⟩,⟨(R u91 Z522 91),Z1729,(R Z2618 u179 179),Z3980⟩,⟨(R u96 Z798 96),(R u56 Z2031 56),Z2797,(R u96 Z798 96)⟩,⟨Z1009,Z2258,(R u57 Z3112 57),Z1009⟩⟩,⟨⟨Z290,Z1447,Z2450,Z3608⟩,⟨Z579,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u60 (R u56 Z2658 56) 60),(R (R Z4032 u26 26) u90 90)⟩,⟨Z864,(R u121 Z2102 121),(R (R Z2855 u103 103) u120 120),Z864⟩,⟨Z1054,(R u101 Z2310 101),Z3178,Z1054⟩⟩,⟨⟨(R u7 Z344 7),Z1568,(R u57 Z2499 57),Z3670⟩,⟨(R u7 Z707 7),Z1865,Z2700,Z4138⟩,⟨(R Z911 u90 90),Z2217,(R u57 Z2925 57),(R Z911 u90 90)⟩,⟨(R Z1128 u94 94),Z2341,(R (R Z3233 u64 64) u191 191),(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u56 Z1195 56),Z2370,Z3328⟩,⟨(R u74 Z479 74),(R u96 (R (R Z1653 u92 92) u94 94) 96),Z2570,(R (R Z3942 u26 26) u90 90)⟩,⟨Z762,(R u101 Z1937 101),(R u56 Z2767 56),Z762⟩,⟨(R (R Z992 u28 28) u148 148),(R u60 Z2237 60),(R u57 Z3011 57),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨Z185,(R u121 (R u91 Z1277 91) 121),(R Z2406 u39 39),Z3500⟩,⟨(R u91 Z535 91),(R Z1737 u33 33),Z2642,Z3991⟩,⟨(R u96 Z803 96),Z2055,Z2806,(R u96 Z803 96)⟩,⟨(R Z1020 u92 92),Z2267,(R u57 Z3123 57),(R Z1020 u92 92)⟩⟩,⟨⟨(R u7 Z314 7),(R Z1494 u94 94),(R (R Z2461 u64 64) u176 176),Z3633⟩,⟨(R Z621 u5 5),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u60 Z2662 60),Z4057⟩,⟨Z876,Z2117,(R u56 Z2863 56),Z876⟩,⟨(R Z1070 u69 69),(R u101 Z2317 101),(R (R Z3183 u58 58) u190 190),(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z368 71),(R u96 Z1581 96),(R u121 Z2516 121),Z3696⟩,⟨(R u7 Z716 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2722 u181 181),Z4146⟩,⟨Z921,Z2221,(R (R (R u57 Z2929 57) u58 58) u185 185),Z921⟩,⟨(R u7 Z1143 7),Z2345,Z3259,(R u7 Z1143 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425682 ok2425682)
