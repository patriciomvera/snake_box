import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2483658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (lf 11068262641749675245580) (lf 5839167571) (lf 132507192107241)) (node (node (lf 647199) (lf 109961632350236) (lf 647199) (lf 647199)) (lf 34638576050203) (lf 51132995575837) (lf 1153061708313116862)) (node (node (lf 7895918115861830975622) (lf 125357211287616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1153027620231053472) (lf 6778806307) (lf 3211559)) (node (node (lf 53330676293657) (lf 125359358771296) (lf 53330676293657) (lf 53330676293657)) (lf 12175328519692063703106) (lf 1941613) (lf 3424599))) (node (node (node (lf 872488965) (lf 12885426183) (lf 872488965) (lf 872488965)) (lf 12819243183) (lf 14832804037) (lf 9445818464107209818288)) (node (node (lf 3288473609) (lf 109962706092076) (lf 3288473609) (lf 3288473609)) (lf 2072769) (lf 9298167940976811344028) (lf 3187075)) (node (node (lf 17044376608787) (lf 15302418532) (lf 17044376608787) (lf 17044376608787)) (lf 55531042021381) (lf 15571132612) (lf 3391803)) (node (lf 2886000675) (lf 7315497029) (lf 68726792233005) (lf 3490145))) (node (node (node (lf 1237127) (lf 15435874311) (lf 1237127) (lf 1237127)) (lf 11879702701) (lf 123709622493385) (lf 139653413519542)) (node (node (lf 10109185075051814371347) (lf 12214460470) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 69823216705583) (lf 140202833862875) (lf 3211529)) (node (node (lf 1279072873654468620) (lf 131954818023496) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 1630279) (lf 62129454243941) (lf 3227975)) (node (lf 12282355879) (lf 778319) (lf 8855504637150434525356) (lf 3441003))) (node (node (node (lf 13490135177) (lf 10201194520) (lf 13490135177) (lf 13490135177)) (lf 3959840787) (lf 14967087323) (lf 208915598770268)) (node (node (lf 1745029) (lf 116560715481146) (lf 1745029) (lf 1745029)) (lf 140200551866527) (lf 123710025212065) (lf 3326231)) (node (node (lf 12819112095) (lf 16913129596) (lf 12819112095) (lf 12819112095)) (lf 12101532526851584983048) (lf 132506789388489) (lf 3178833)) (node (lf 58827831877675) (lf 62128917192721) (lf 132507192058031) (lf 3506547)))) (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (lf 15906250925) (lf 5839151123) (lf 141303419363505)) (node (node (lf 1302673) (lf 117658213859356) (lf 1302673) (lf 1302673)) (lf 11585104751532957843482) (lf 105181121517887267174711324) (lf 141304358904033)) (node (node (lf 1677910025) (lf 139650862661696) (lf 1677910025) (lf 1677910025)) (lf 811075) (lf 1876069) (lf 3326247)) (node (node (lf 123705863954585) (lf 139653010145376) (lf 123705863954585) (lf 123705863954585)) (lf 1925325) (lf 68726792478821) (lf 3359067))) (node (node (node (lf 4630814725) (lf 13422878792) (lf 4630814725) (lf 4630814725)) (lf 12819226791) (lf 1540282755446358086) (lf 1007699)) (node (node (lf 82209907429036952849055752) (lf 117659287601196) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 2072749) (lf 53332690034775) (lf 3252619)) (node (node (lf 50031738724379) (lf 16107724912) (lf 50031738724379) (lf 50031738724379)) (lf 125907840344261) (lf 61029942616135) (lf 3350935)) (node (lf 11409866915) (lf 14832771277) (lf 132507057873069) (lf 3391845))) (node (node (node (lf 13745036271621) (lf 16912449543) (lf 13745036271621) (lf 13745036271621)) (lf 12953460909) (lf 1008925627905638600) (lf 8389615707)) (node (node (lf 1253523) (lf 123157516910646) (lf 1253523) (lf 1253523)) (lf 96111964126363120197550110) (lf 140202833862815) (lf 3162383)) (node (node (lf 1810589) (lf 14228774996) (lf 1810589) (lf 1810589)) (lf 98531217821735768159698950) (lf 62129454243913) (lf 3408201)) (node (lf 11879637129) (lf 1827023) (lf 62129856929895) (lf 3244399))) (node (node (node (lf 24740957888517) (lf 123155503644696) (lf 24740957888517) (lf 24740957888517)) (lf 4228309015) (lf 68725987057755) (lf 2089087)) (node (node (lf 47832447000599) (lf 126456320278586) (lf 47832447000599) (lf 47832447000599)) (lf 9371810785588751483038) (lf 141302345474265) (lf 3195163)) (node (node (lf 14966579351) (lf 123159530176596) (lf 14966579351) (lf 14966579351)) (lf 119310502109321) (lf 1080992019110461640) (lf 3293521)) (node (lf 102815948431523) (lf 123709085556937) (lf 9372022478413690945710) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 10200743943) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 51132995625029) (lf 132507057856689)) (node (node (lf 1433735) (lf 131951865233436) (lf 1433735) (lf 1433735)) (lf 1581243) (lf 139103053766869) (lf 141304224686273)) (node (node (lf 14563877015) (lf 1695939) (lf 14563877015) (lf 14563877015)) (lf 46734412161093) (lf 13134568226422340206660) (lf 3457325)) (node (node (lf 106113677861009) (lf 139653278580836) (lf 106113677861009) (lf 106113677861009)) (lf 1925315) (lf 62129722662989) (lf 3244383))) (node (node (node (lf 1155205) (lf 14227767303) (lf 1155205) (lf 1155205)) (lf 35737416622125) (lf 122610110881943) (lf 679987)) (node (node (lf 11879587985) (lf 131952938975276) (lf 11879587985) (lf 11879587985)) (lf 35738356244527) (lf 53332690001951) (lf 3416479)) (node (node (lf 120409073901723) (lf 17047249022) (lf 120409073901723) (lf 120409073901723)) (lf 125907571875973) (lf 13208337187768711561254) (lf 3506497)) (node (lf 1368103) (lf 13758931085) (lf 132507057823949) (lf 3539301))) (node (node (node (lf 9739988966106397196292) (lf 85772107743256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16174817457) (lf 6241869907) (lf 8523833403)) (node (node (lf 10537345157) (lf 138550679928886) (lf 10537345157) (lf 10537345157)) (lf 140200686117051) (lf 53332555735073) (lf 3293455)) (node (node (lf 6375612447) (lf 15034081376) (lf 6375612447) (lf 6375612447)) (lf 8486466157489704943750) (lf 7047258185) (lf 3195211)) (node (lf 11812520072) (lf 62127843418185) (lf 69826572574767) (lf 3342703))) (node (node (node (lf 86321394720901) (lf 138548666662936) (lf 86321394720901) (lf 86321394720901)) (lf 105015642742935) (lf 68725718605853) (lf 1720444884832075870)) (node (node (lf 84023517438318590189256710) (lf 12885450816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4362592289) (lf 9445746397716005191888) (lf 3440925)) (node (node (lf 35736342749213) (lf 138552693194836) (lf 35736342749213) (lf 35736342749213)) (lf 8560226109437932765320) (lf 7449960547) (lf 3375445)) (node (lf 1053944579064430763) (lf 132505178579089) (lf 62129856946225) (lf 3539321)))) (node (node (node (node (lf 1597587) (lf 11543830572) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 1531274456545771588) (lf 141303419314353)) (node (node (lf 927837191354318982) (lf 102266124582956) (lf 927837191354318982) (lf 927837191354318982)) (lf 1532061) (lf 139103322218701) (lf 1157564759124345024)) (node (node (lf 10805780617) (lf 14362894422) (lf 10805780617) (lf 10805780617)) (lf 46734143692805) (lf 13134568226422339960868) (lf 3408183)) (node (node (lf 7084274890716363292816) (lf 138554572243056) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 6241787981) (lf 62129722466349) (lf 3342687))) (node (node (node (lf 188423) (lf 15033171975) (lf 188423) (lf 188423)) (lf 62126769446957) (lf 123709622509781) (lf 2089143)) (node (node (lf 1812127763) (lf 105565330604086) (lf 1812127763) (lf 1812127763)) (lf 69823350956087) (lf 105784551419033653416149022) (lf 3522821)) (node (node (lf 51129505521691) (lf 117661166649416) (lf 51129505521691) (lf 51129505521691)) (lf 7822338331541218279556) (lf 131407143297191) (lf 3195205)) (node (lf 10847144907794593103878) (lf 8707854109071898083468) (lf 132507057627309) (lf 3457383))) (node (node (node (lf 13490004101) (lf 105563317338136) (lf 13490004101) (lf 13490004101)) (lf 3959873587) (lf 8255168603) (lf 1711436586065690716)) (node (node (lf 14295441541) (lf 13087752250) (lf 14295441541) (lf 14295441541)) (lf 140200686117039) (lf 1585320401457250336) (lf 3522835)) (node (node (lf 6375596055) (lf 15436734566) (lf 6375596055) (lf 6375596055)) (lf 57729796874311) (lf 15638257893) (lf 3342667)) (node (lf 15570698376) (lf 62127843418129) (lf 110621361578709332567638062) (lf 3457393))) (node (node (node (lf 918828892453707908) (lf 102265050841116) (lf 918828892453707908) (lf 918828892453707908)) (lf 532535) (lf 68725987057741) (lf 14093884496544365527102)) (node (node (lf 100615985504407) (lf 13893107776) (lf 100615985504407) (lf 100615985504407)) (lf 17248559295) (lf 9445746397715736690848) (lf 3178785)) (node (node (lf 53328528777241) (lf 126458199326806) (lf 53328528777241) (lf 53328528777241)) (lf 647245) (lf 16040960235) (lf 3490133)) (node (lf 26941055082509) (lf 132506252353681) (lf 13577312605488510992432) (lf 3391869))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (lf 11068532859376786292748) (lf 6107603027) (lf 141303419363565)) (node (node (lf 647215) (lf 10469629980) (lf 647215) (lf 647215)) (lf 11584834533905444192282) (lf 68725718556701) (lf 141304359002353)) (node (node (lf 7896026205551422750854) (lf 126456722931776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 565315) (lf 7181492323) (lf 3227943)) (node (node (lf 53330676293649) (lf 126458870415456) (lf 53330676293649) (lf 53330676293649)) (lf 1695949) (lf 62129722712165) (lf 3473751))) (node (node (node (lf 2483101701) (lf 12886007872) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 120960776315076) (lf 9445818464106941382832)) (node (node (lf 5435957257) (lf 11543371820) (lf 5435957257) (lf 5435957257)) (lf 12953428125) (lf 9298154428528259072156) (lf 3195139)) (node (node (lf 32437673631771) (lf 15435874371) (lf 32437673631771) (lf 32437673631771)) (lf 97926090784102505085681668) (lf 15839568068) (lf 3440955)) (node (lf 3422871587) (lf 7315628109) (lf 110016382146554406048989228) (lf 3514795))) (node (node (node (lf 1368199) (lf 15436144742) (lf 1368199) (lf 1368199)) (lf 12953460911) (lf 123709622493337) (lf 3080296)) (node (node (lf 1237139) (lf 13893025846) (lf 1237139) (lf 1237139)) (lf 69823216705567) (lf 123710025195679) (lf 3293449)) (node (node (lf 1279072873855819788) (lf 138551887888456) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 56630687899719) (lf 7047274597) (lf 3293511)) (node (lf 15503581351) (lf 909391) (lf 9298240007368015970476) (lf 3457387))) (node (node (node (lf 7379382255801213173892) (lf 13892780056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1499191) (lf 122060556427418) (lf 17249050861)) (node (node (lf 954848893111255172) (lf 117660227125306) (lf 954848893111255172) (lf 954848893111255172)) (lf 140200551833775) (lf 123710025179297) (lf 3408153)) (node (node (lf 14966595743) (lf 17046683727) (lf 14966595743) (lf 14966595743)) (lf 12101532530700077023240) (lf 16175145189) (lf 3211601)) (node (lf 10994736874783114616866) (lf 101553310987325458780586000) (lf 140203907735727) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 3441023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1062946280693907596) (lf 6107586579) (lf 132507191877809)) (node (node (lf 1433745) (lf 123155772080156) (lf 1433745) (lf 1433745)) (lf 11585104749883086422042) (lf 123709890978005) (lf 141304358904001)) (node (node (lf 1261025489527685128) (lf 13422362691) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1614019) (lf 59930162520133) (lf 3195179)) (node (node (lf 123708011454623) (lf 126459138850916) (lf 123708011454623) (lf 123708011454623)) (lf 1794255) (lf 59930565189677) (lf 3195229))) (node (node (node (lf 9592613182895642705925) (lf 1695751) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 16040452263) (lf 1540282755446358038) (lf 1007667)) (node (node (lf 10805715081) (lf 123156845821996) (lf 10805715081) (lf 10805715081)) (lf 2072733) (lf 69825498701915) (lf 3285391)) (node (node (lf 50031738707987) (lf 16912449603) (lf 50031738707987) (lf 50031738707987)) (lf 112713432342661) (lf 61029942616103) (lf 3375425)) (node (lf 55528357404707) (lf 15906513101) (lf 139104127639781) (lf 3424613))) (node (node (node (lf 40133315338245) (lf 16912539772) (lf 40133315338245) (lf 40133315338245)) (lf 11879686289) (lf 977398781112287384) (lf 8389615675)) (node (node (lf 14295441555) (lf 125356540198966) (lf 14295441555) (lf 14295441555)) (lf 106115691405495) (lf 9371950412022486253726) (lf 3211535)) (node (node (lf 1302559) (lf 14362001487) (lf 1302559) (lf 1302559)) (lf 127008023060679) (lf 7047274569) (lf 3457353)) (node (lf 15637815463) (lf 1958095) (lf 69826572574827) (lf 3260783))) (node (node (node (lf 42334217805837) (lf 125354526933016) (lf 42334217805837) (lf 42334217805837)) (lf 3691307031) (lf 53332555816989) (lf 69827243663455)) (node (node (lf 47832446984211) (lf 131953878499386) (lf 47832446984211) (lf 47832446984211)) (lf 9371806279240076607646) (lf 123709890961569) (lf 3277083)) (node (node (lf 14966841503) (lf 125358553464916) (lf 14966841503) (lf 14966841503)) (lf 128107668971721) (lf 1925227) (lf 3342673)) (node (lf 102816082649251) (lf 132505178579145) (lf 1974385) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 10201653272) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 1531274456545771588) (lf 141303419347121)) (node (node (lf 1433759) (lf 138548935098396) (lf 1433759) (lf 1433759)) (lf 12953542829) (lf 123709890928845) (lf 141304224555201)) (node (node (lf 88520954929289) (lf 14227767363) (lf 88520954929289) (lf 88520954929289)) (lf 55530505183301) (lf 13134568226422340206628) (lf 3522861)) (node (node (lf 123705863905425) (lf 131956831289446) (lf 123705863905425) (lf 123705863905425)) (lf 1925339) (lf 62129722662957) (lf 3277151))) (node (node (node (lf 13221601413) (lf 14228185172) (lf 13221601413) (lf 13221601413)) (lf 62125695688749) (lf 122609976533143) (lf 1666398938913718322)) (node (node (lf 14027071633) (lf 138550008840236) (lf 14027071633) (lf 14027071633)) (lf 35738356244511) (lf 69825498701855) (lf 3449251)) (node (node (lf 837756402579759250) (lf 13422420040) (lf 837756402579759250) (lf 837756402579759250)) (lf 125908377247941) (lf 13208364209916567142438) (lf 3522881)) (node (lf 56628540137507) (lf 15906611405) (lf 132507057823917) (lf 3359079))) (node (node (node (lf 9740205138888510980100) (lf 94568200896536) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16174686353) (lf 8255152219) (lf 8255266875)) (node (node (lf 1286297) (lf 139650191573046) (lf 1286297) (lf 1286297)) (lf 106115691372719) (lf 1585320401457348688) (lf 3326223)) (node (node (lf 2080595991) (lf 15301640271) (lf 2080595991) (lf 2080595991)) (lf 1646665) (lf 7584161865) (lf 3244363)) (node (lf 15570698406) (lf 44535388905489) (lf 69826438324327) (lf 3375473))) (node (node (node (lf 95117487743109) (lf 139648178307096) (lf 95117487743109) (lf 95117487743109)) (lf 12819292327) (lf 53332555767885) (lf 1720444884832075838)) (node (node (lf 84023517546408279781031942) (lf 13087801408) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1441187619047604256) (lf 8302034753247350751392) (lf 3473693)) (node (node (lf 53328528793629) (lf 139652204838996) (lf 53328528793629) (lf 53328528793629)) (lf 8560262138234951729288) (lf 8255299691) (lf 3391829)) (node (lf 1417261) (lf 132506252353737) (lf 62129856913489) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 12214255623) (lf 1597603) (lf 1597603)) (lf 7449600047) (lf 186923151433796) (lf 9445818464107210014928)) (node (node (lf 1187857) (lf 105564659515436) (lf 1187857) (lf 1187857)) (lf 2072763) (lf 139103322218653) (lf 1157564759124213952)) (node (node (lf 14563877001) (lf 15033172035) (lf 14563877001) (lf 14563877001)) (lf 55530236715013) (lf 129757943210180) (lf 3424567)) (node (node (lf 8265006124671624773776) (lf 139654083887216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7315529805) (lf 68726792429645) (lf 3375457))) (node (node (node (lf 319495) (lf 15033491552) (lf 319495) (lf 319495)) (lf 62125695672337) (lf 123709622509769) (lf 1892567)) (node (node (lf 3422740499) (lf 12214362166) (lf 3422740499) (lf 3422740499)) (lf 69823350956079) (lf 105785658228184424664121374) (lf 3547567)) (node (node (lf 1279039888305635340) (lf 123158724870216) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 8412634141899923931268) (lf 15503777959) (lf 3227973)) (node (lf 11745419427) (lf 1695823) (lf 139104127590605) (lf 3506535))) (node (node (node (lf 10268844169) (lf 10201096216) (lf 10268844169) (lf 10268844169)) (lf 3691405347) (lf 6376087579) (lf 208915598884972)) (node (node (lf 1745049) (lf 109963645616186) (lf 1745049) (lf 1745049)) (lf 140200686117023) (lf 1585320401323032608) (lf 3211543)) (node (node (lf 6375858207) (lf 16107044943) (lf 6375858207) (lf 6375858207)) (lf 44535120453641) (lf 132506789404873) (lf 3440973)) (node (lf 1400875) (lf 62128917192777) (lf 132507192090855) (lf 3482023))) (node (node (node (lf 253969) (lf 105563585773596) (lf 253969) (lf 253969)) (lf 450585) (lf 53332555702301) (lf 17114718399)) (node (node (lf 118208171548823) (lf 116561118134336) (lf 118208171548823) (lf 118208171548823)) (lf 141300197744817) (lf 9445746396616225063072) (lf 3359011)) (node (node (lf 35736342732817) (lf 131955757547606) (lf 35736342732817) (lf 35736342732817)) (lf 745551) (lf 15906726059) (lf 3539285)) (node (lf 59926672416805) (lf 8265082710607389065360) (lf 111225344864161882050265136) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (lf 11068532859376786243596) (lf 5704933395) (lf 132507192107217)) (node (node (lf 9961593105864873607174) (lf 13892812828) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11585104751532957909034) (lf 68725718491165) (lf 141304359002337)) (node (node (lf 1253401) (lf 131954281152576) (lf 1253401) (lf 1253401)) (lf 581699) (lf 6913024035) (lf 3260711)) (node (node (lf 87045020344130017658339344) (lf 131956428636256) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1679555) (lf 68727060930667) (lf 3490135))) (node (node (node (lf 4630585349) (lf 1597575) (lf 4630585349) (lf 4630585349)) (lf 11745452199) (lf 1761367) (lf 9445818463007429755056)) (node (node (lf 5436088337) (lf 13892943916) (lf 5436088337) (lf 5436088337)) (lf 16980123821) (lf 9298167940976408625308) (lf 3219847)) (node (node (lf 32437539397651) (lf 15436636262) (lf 32437539397651) (lf 32437539397651)) (lf 97926681079912863791333380) (lf 129757943210180) (lf 3522875)) (node (lf 87650737709102135901454371) (lf 100344827939109294114897932) (lf 132507057873125) (lf 3228003))) (node (node (node (lf 1630343) (lf 16107044871) (lf 1630343) (lf 1630343)) (lf 16174686383) (lf 119311307448473) (lf 8523849851)) (node (node (lf 1269907) (lf 116560447045686) (lf 1269907) (lf 1269907)) (lf 69823216672815) (lf 140202833862871) (lf 3326217)) (node (node (lf 1286285) (lf 139651399532616) (lf 1286285) (lf 1286285)) (lf 98530627489893313900199942) (lf 57731273498697) (lf 3342663)) (node (lf 15503646887) (lf 1712335) (lf 9298226494919463764140) (lf 3309933))) (node (node (node (lf 24740957921293) (lf 116558433779736) (lf 24740957921293) (lf 24740957921293)) (lf 4228309043) (lf 1810525) (lf 17249050845)) (node (node (lf 1237015) (lf 123157785346106) (lf 1237015) (lf 1237015)) (lf 140200551833759) (lf 123710025113761) (lf 3490073)) (node (node (lf 12819095707) (lf 17047347326) (lf 12819095707) (lf 12819095707)) (lf 12101532530700077006856) (lf 15638241481) (lf 3244369)) (node (lf 10994736881380318601250) (lf 101553901283135817486237712) (lf 8855513644349823500462) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 102157552558725185994768402) (lf 141303419347177)) (node (node (lf 1695889) (lf 125354795368476) (lf 1695889) (lf 1695889)) (lf 12819325099) (lf 139103322218715) (lf 141304358772929)) (node (node (lf 10805780631) (lf 13423370312) (lf 10805780631) (lf 10805780631)) (lf 1630403) (lf 59930430971973) (lf 3391789)) (node (node (lf 123705863938201) (lf 131956697071716) (lf 123705863938201) (lf 123705863938201)) (lf 1925327) (lf 68726792478765) (lf 3277149))) (node (node (node (lf 1122437) (lf 1105999) (lf 1122437) (lf 1122437)) (lf 16040583343) (lf 1540278906820018198) (lf 811091)) (node (node (lf 11879456905) (lf 125355869110316) (lf 11879456905) (lf 11879456905)) (lf 1135012671697289372) (lf 53332690034719) (lf 3326211)) (node (node (lf 10404368998033204142098) (lf 16913031292) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 125908377215173) (lf 13208364209916567371846) (lf 3408193)) (node (lf 55528357404677) (lf 14832738501) (lf 139104127639725) (lf 3457381))) (node (node (node (lf 40133852209157) (lf 17046683655) (lf 40133852209157) (lf 40133852209157)) (lf 16174686381) (lf 1794139) (lf 8523833451)) (node (node (lf 1286291) (lf 126456051843126) (lf 1286291) (lf 1286291)) (lf 106115691405487) (lf 1843297) (lf 3244303)) (node (node (lf 2214846487) (lf 14362992726) (lf 2214846487) (lf 2214846487)) (lf 7896134315035445444742) (lf 7584161893) (lf 3490121)) (node (lf 15637733513) (lf 1712209) (lf 69826572574823) (lf 3285391))) (node (node (node (lf 9887797112474236461060) (lf 126454038577176) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 34638307581975) (lf 68725718605909) (lf 69827243663423)) (node (node (lf 47832447049751) (lf 138550948364346) (lf 47832447049751) (lf 47832447049751)) (lf 1581121) (lf 123709890896033) (lf 3326235)) (node (node (lf 8191210140627843104918) (lf 126458065109076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8560262142083443769540) (lf 7449976939) (lf 3195219)) (node (lf 129204361715875) (lf 132506252353741) (lf 62129856946281) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 10470088732) (lf 1335431) (lf 1335431)) (lf 7449468971) (lf 186923151433810) (lf 132507057660081)) (node (node (lf 1695903) (lf 139648446742556) (lf 1695903) (lf 1695903)) (lf 12953542813) (lf 139103322218709) (lf 141303419248833)) (node (node (lf 119307817394327) (lf 14228676692) (lf 119307817394327) (lf 119307817394327)) (lf 42336097181701) (lf 107598382910851810972958756) (lf 3178801)) (node (node (lf 123708011454617) (lf 138553901154406) (lf 123708011454617) (lf 123708011454617)) (lf 1053962173398220994) (lf 68727060930637) (lf 3293535))) (node (node (node (lf 1613957) (lf 14362001415) (lf 1613957) (lf 1613957)) (lf 62126769446959) (lf 14430036119) (lf 2089191)) (node (node (lf 14027202705) (lf 139649520484396) (lf 14027202705) (lf 14027202705)) (lf 69823350956091) (lf 69825364451415) (lf 3482023)) (node (node (lf 1286173) (lf 13893173320) (lf 1286173) (lf 1286173)) (lf 125908377182341) (lf 13208364209366475784230) (lf 3547567)) (node (lf 56628540203047) (lf 14832738445) (lf 139104396091597) (lf 3408231))) (node (node (node (lf 9731907717) (lf 100065759117336) (lf 9731907717) (lf 9731907717)) (lf 132504104607889) (lf 6241869851) (lf 8255135803)) (node (node (lf 14295474329) (lf 105565599039546) (lf 14295474329) (lf 14295474329)) (lf 106115691372703) (lf 1585320401457348640) (lf 3490065)) (node (node (lf 6375596059) (lf 15302516836) (lf 6375596059) (lf 6375596059)) (lf 44535120453701) (lf 132506789404901) (lf 3260747)) (node (lf 15570616456) (lf 62128917192781) (lf 69826438291503) (lf 3408241))) (node (node (node (lf 774704907479523460) (lf 94568469331996) (lf 774704907479523460) (lf 774704907479523460)) (lf 12282290327) (lf 68725987057749) (lf 1720444884831944766)) (node (node (lf 100615582834835) (lf 109964048269376) (lf 100615582834835) (lf 100615582834835)) (lf 12953575601) (lf 9445746397716005191840) (lf 3490077)) (node (node (lf 53330676293663) (lf 123159664394326) (lf 53330676293663) (lf 53330676293663)) (lf 8560262142083443769480) (lf 7449960491) (lf 3424597)) (node (lf 26941055131685) (lf 123709085524113) (lf 62129856913457) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 12214919222) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702699) (lf 14832836821) (lf 9445818464107210014896)) (node (node (lf 5435957261) (lf 11543273516) (lf 5435957261) (lf 5435957261)) (lf 1581229) (lf 139103053717709) (lf 1157564758318907584)) (node (node (lf 972865490711134344) (lf 15033983072) (lf 972865490711134344) (lf 972865490711134344)) (lf 55531042086981) (lf 15839592677) (lf 3473719)) (node (node (lf 1335331) (lf 139654889193596) (lf 1335331) (lf 1335331)) (lf 5436448781) (lf 68726792429613) (lf 3408225))) (node (node (node (lf 581639) (lf 15301640199) (lf 581639) (lf 581639)) (lf 62126769446929) (lf 123709622509721) (lf 1892535)) (node (node (lf 3422773267) (lf 13087719478) (lf 3422773267) (lf 3422773267)) (lf 69823350956063) (lf 105785658223678075989245982) (lf 3383707)) (node (node (lf 1279072873855819802) (lf 125357748158536) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 8412670170696942895236) (lf 1071984270166769830) (lf 3162439)) (node (lf 12282290339) (lf 663631) (lf 139104127590573) (lf 3539303))) (node (node (node (lf 110511187435657) (lf 13087473688) (lf 110511187435657) (lf 110511187435657)) (lf 3691405331) (lf 6107586587) (lf 208915598884956)) (node (node (lf 1286277) (lf 12482895930) (lf 1286277) (lf 1286277)) (lf 105015911309487) (lf 123710025212121) (lf 3227927)) (node (node (lf 10805829787) (lf 16107823216) (lf 10805829787) (lf 10805829787)) (lf 57729796874309) (lf 16175145191) (lf 3457357)) (node (lf 32438747504683) (lf 53331750363153) (lf 140203907735787) (lf 3359091))) (node (node (node (lf 385041) (lf 10469531676) (lf 385041) (lf 385041)) (lf 532505) (lf 68725987057693) (lf 17114587327)) (node (node (lf 118209782161559) (lf 117660629778496) (lf 118209782161559) (lf 118209782161559)) (lf 12953460897) (lf 6913040483) (lf 3326245)) (node (node (lf 53328528777233) (lf 138552827412566) (lf 53328528777233) (lf 53328528777233)) (lf 876623) (lf 16040943787) (lf 3359063)) (node (lf 59926672416781) (lf 8855378520966094717072) (lf 13577312605488242360368) (lf 3441021))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (lf 11879686315) (lf 6107619411) (lf 132507192107185)) (node (node (lf 1187975) (lf 116558702215196) (lf 1187975) (lf 1187975)) (lf 11585104751532957909018) (lf 105181121531399715726917660) (lf 141304359002305)) (node (node (lf 2214797335) (lf 138551351017536) (lf 2214797335) (lf 2214797335)) (lf 680003) (lf 106993846205060452603936802) (lf 3309863)) (node (node (lf 106113677910169) (lf 138553498501216) (lf 106113677910169) (lf 106113677910169)) (lf 1794253) (lf 62129722712109) (lf 3539287))) (node (node (node (lf 4630618117) (lf 13422362631) (lf 4630618117) (lf 4630618117)) (lf 12819226795) (lf 52232641372183) (lf 1007715)) (node (node (lf 5436219409) (lf 116559775957036) (lf 5436219409) (lf 5436219409)) (lf 1417373) (lf 1826911) (lf 3227907)) (node (node (lf 50029725442067) (lf 16107044931) (lf 50029725442067) (lf 50029725442067)) (lf 117111747322053) (lf 1892455) (lf 3277119)) (node (lf 11476983971) (lf 14027432133) (lf 139104396091627) (lf 3375461))) (node (node (node (lf 1122313) (lf 16107233392) (lf 1122313) (lf 1122313)) (lf 132504104607919) (lf 123709622395033) (lf 8389615723)) (node (node (lf 10537345171) (lf 117659958689846) (lf 10537345171) (lf 10537345171)) (lf 69823216672799) (lf 123710025162911) (lf 3326221)) (node (node (lf 14832345229) (lf 14227767375) (lf 14832345229) (lf 14832345229)) (lf 98531217785703672605851654) (lf 7584161895) (lf 3375433)) (node (lf 8486322024707295297670) (lf 1695943) (lf 1957999) (lf 3211631))) (node (node (node (lf 42333143965709) (lf 117657945423896) (lf 42333143965709) (lf 42333143965709)) (lf 4228309031) (lf 53332555817045) (lf 140754468831452)) (node (node (lf 47830433718291) (lf 125356808634426) (lf 47830433718291) (lf 47830433718291)) (lf 7084410014100092207262) (lf 123709890961617) (lf 3522841)) (node (node (lf 12819095703) (lf 117661971955796) (lf 12819095703) (lf 12819095703)) (lf 110514274869385) (lf 16175145161) (lf 3260753)) (node (lf 96218878664867) (lf 101553901350691461298487312) (lf 9372026984762365821102) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 1744981) (lf 132507057856721)) (node (node (lf 1302663) (lf 126454307012636) (lf 1302663) (lf 1302663)) (lf 104466155389082) (lf 123709890977949) (lf 141304224686305)) (node (node (lf 10268893321) (lf 1597519) (lf 10268893321) (lf 10268893321)) (lf 1613893) (lf 59930162274341) (lf 3440941)) (node (node (lf 123708011454621) (lf 138553766936676) (lf 123708011454621) (lf 123708011454621)) (lf 1794243) (lf 68727060930661) (lf 3211615))) (node (node (node (lf 13221568645) (lf 1695879) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 1540282755446259734) (lf 811059)) (node (node (lf 14026940553) (lf 126455380754476) (lf 14026940553) (lf 14026940553)) (lf 1564735) (lf 69825498701911) (lf 3350935)) (node (node (lf 10404369013426501148690) (lf 17046683715) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 117111478853765) (lf 13208364209916567371814) (lf 3440961)) (node (lf 1315106069256880132) (lf 15906480325) (lf 139104396091621) (lf 3506533))) (node (node (node (lf 40133852274697) (lf 17046757502) (lf 40133852274697) (lf 40133852274697)) (lf 12953460881) (lf 6376104027) (lf 8523833435)) (node (node (lf 1745043) (lf 131953610063926) (lf 1745043) (lf 1745043)) (lf 106115691405471) (lf 53332690051153) (lf 3260687)) (node (node (lf 4228128799) (lf 15033172047) (lf 4228128799) (lf 4228128799)) (lf 8486430125394151096454) (lf 62129454227529) (lf 3162443)) (node (lf 15637815433) (lf 53331750395977) (lf 62129856897071) (lf 3309935))) (node (node (node (lf 9887797121270329483268) (lf 131951596797976) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11437260579116744491030) (lf 51133398294557) (lf 69826438225983)) (node (node (lf 84022336846697872777953286) (lf 139650460008506) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4362592305) (lf 123709622460577) (lf 3391773)) (node (node (lf 1318945) (lf 131955623329876) (lf 1318945) (lf 1318945)) (lf 7969930299079227113608) (lf 7315742763) (lf 3227987)) (node (lf 837765199746654370) (lf 123709085556881) (lf 62129856946257) (lf 3506553)))) (node (node (node (node (lf 1335443) (lf 11543085063) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 186922681647172) (lf 141303419314385)) (node (node (lf 1695919) (lf 100067101294636) (lf 1695919) (lf 1695919)) (lf 1532077) (lf 123709890928797) (lf 1157564759124345056)) (node (node (lf 119307280507017) (lf 14362001475) (lf 119307280507017) (lf 119307280507017)) (lf 55531042054213) (lf 13134550210374361710628) (lf 3359031)) (node (node (lf 123708011454609) (lf 139653412798566) (lf 123708011454609) (lf 123708011454609)) (lf 5436448837) (lf 68727060930605) (lf 3318163))) (node (node (node (lf 73735) (lf 14362402902) (lf 73735) (lf 73735)) (lf 35737416605713) (lf 999917878962077846) (lf 2089175)) (node (node (lf 7674638256168252833928) (lf 102266795671606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738356211743) (lf 69825364418591) (lf 3514795)) (node (node (lf 18143888236557) (lf 116561655005256) (lf 18143888236557) (lf 18143888236557)) (lf 8412670172896167502018) (lf 16040911015) (lf 3178821)) (node (lf 10846928735012479320070) (lf 15906480269) (lf 139104396091565) (lf 3424615))) (node (node (node (lf 10268778629) (lf 102264782405656) (lf 10268778629) (lf 10268778629)) (lf 8855301943827497320592) (lf 6376087635) (lf 2072701)) (node (node (lf 1253509) (lf 12482797626) (lf 1253509) (lf 1253509)) (lf 140200686117047) (lf 12986944728738600452128) (lf 3391763)) (node (node (lf 4228112407) (lf 15435874383) (lf 4228112407) (lf 4228112407)) (lf 40136939708425) (lf 128108608659657) (lf 3293515)) (node (lf 127555161342088) (lf 53331750395921) (lf 110620845065368920025317422) (lf 3441009))) (node (node (node (lf 918820095555379332) (lf 100066027552796) (lf 918820095555379332) (lf 918820095555379332)) (lf 104465886920854) (lf 53332555767837) (lf 1720444884026638398)) (node (node (lf 118207768879251) (lf 12885549120) (lf 118207768879251) (lf 118207768879251)) (lf 12953575585) (lf 9445746397716005126304) (lf 3522845)) (node (node (lf 18143888220177) (lf 125358687682646) (lf 18143888220177) (lf 18143888220177)) (lf 8560262142083443753096) (lf 109412288176133265261609002) (lf 3473749)) (node (lf 59926403964965) (lf 132505178546321) (lf 13577312605488510992464) (lf 3375485)))) (node (node (node (node (lf 1089541) (lf 12483354682) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 14564368581) (lf 8892402629997261095088)) (node (node (lf 2214731785) (lf 13087637548) (lf 2214731785) (lf 2214731785)) (lf 1581213) (lf 8265136760400524181660) (lf 3162371)) (node (node (lf 1269787) (lf 15301640259) (lf 1269787) (lf 1269787)) (lf 46734412128261) (lf 129757943210180) (lf 3359035)) (node (lf 2617548835) (lf 6241755205) (lf 59930162339885) (lf 3440993))) (node (node (node (lf 1122439) (lf 15301927012) (lf 1122439) (lf 1122439)) (lf 11215908654132681342992) (lf 119311441666201) (lf 1761463)) (node (node (lf 5570256915) (lf 109963377180726) (lf 5570256915) (lf 5570256915)) (lf 69823216705591) (lf 123710025195735) (lf 3178761)) (node (node (lf 10478164982626875817996) (lf 126457259802696) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 8412670172895966150788) (lf 1908841) (lf 3211591)) (node (lf 15503515811) (lf 647239) (lf 139104127393965) (lf 3359083))) (node (node (node (lf 13490069641) (lf 109961363914776) (lf 13490069641) (lf 13490069641)) (lf 3959840803) (lf 104576584825608357357961242) (lf 1711436586065690716)) (node (node (lf 1745053) (lf 13893058618) (lf 1745053) (lf 1745053)) (lf 105015911309471) (lf 123710025212113) (lf 3277079)) (node (node (lf 10805829783) (lf 16912449615) (lf 10805829783) (lf 10805829783)) (lf 12101532530700077023300) (lf 15638257865) (lf 3490125)) (node (lf 32438613270563) (lf 62127843385361) (lf 140203907735783) (lf 3391859))) (node (node (node (lf 647185) (lf 13087506460) (lf 647185) (lf 647185)) (lf 1531963) (lf 68725718556749) (lf 140203773386943)) (node (node (lf 6715326495144419672198) (lf 123158187999296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 17248559281) (lf 7181475939) (lf 3162407)) (node (node (lf 53330676293661) (lf 139652339056726) (lf 53330676293661) (lf 53330676293661)) (lf 876635) (lf 130857723322538) (lf 3408215)) (node (lf 59926403915789) (lf 8855446076609906966672) (lf 13577312604388730732592) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p2483658 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26c0128047003e0bb409a80db03b22afc5188a77019200740de8ac1088e2b265628ac784f22312562ca71158709e44644ac194ee032408e8a31043e095c00e851d034e18542d78375055a0f1c04c8161051d2afe4aa896b14e22604223811d0312026410f81d4957b29c44c04abb89062ae6325865c956f082428e4aab8eea1fac3784a3f8142012c0248023004a00840238a3f15552ace42a863910e52aae42c885f1556159c2af856510d62acc14e8852956721b428a886e95572aac150829110e2215c32581d904a221bc2cb8a8b840a2a2c32d4aab9542214a51fc0e50146027c025809b004a011c00f8a3f15562acc47a4ab5955a2402559c82311f223cc52f8a7111fe111c08e81890192026400e8ab1848206ec0e84aaf837a0742556c4fd0a86145a555c29d147d2aa600e8aa786160c341b94aa5870624441e283c7067e0dc2551c7790c861ade35b87ee954309240ec4a9f859e02623d6c7ad0fb61dda51fc0a30142012c0118025004228fc47a88a10a322a7a524c1c11491146629f82a10a32250a54fc04b1142028404f80230042280254ec01d153706f413b46f58dea2a663d18800947f039405180a1013e026c01180250042011c51f4a9789fa2a5628b87a98f522a4e35887e70c852a46110816101312a3e185830d070a24441ff836e951b233c28a88cc94a325bc28a896c94930b4c13b4a41878a0f1c1ba4a3f947e2a0444d4a3f948228fc5288a491046297c47c870d11fe111c08e81890132075410f81d88def1aec37b4a498a7e159c2af8a488fab1dcc3fd87d494a3290451f8a3b01b60a845288a3d12e211f42ce8661040a2a2e3ff87db0e2129461508a6b130e1c365288a588a33146450385970bfe081438687d494030a844a18a0114d62a2606d8936950f26cc3d44a85865a1482541c24301312a0651d88ab14e2297253fc7fb0f5129f649485151249292652489050a2a240a524c2a1149129ee3d486b10faa17fa524ca7b0a3316741028a490a3129ee4ca8515133129e64c18515130929ae2ce848314d6081253bc30b0a4129062b280db0a3a1604102870f0e221acc35a87750de6050c5208a5f147a0a8423e8970948328c42b281d9043e29642418a7704ae0a8417e8a41130d29de12885af120d28fe06d8a3f14e225aa531ca63083529d6358879d09b529ce1ba8373074e0cfa538ca5908ee298a537c401082d29b61008a6b82861c443ed86f294d30d2c1ba4a678a7e157c28b84fd10d929963fa86e88e1b1fec3864a6389b6287650e877294c32984124824d1209298644d82511161297e06d88fa94bb036c4534a5b84920742528c47714a1296623b841a94af1fd43854a55882e294e4e287e694a31dd435986f1028528ae03e80050e1628b4515470580f601f4024826b0e09293e48a801c949b0fcc1ba4a4b9066252404c451589fa164c2a082050a2a29263878a478fd61eaa522c8d9103e0072521ca31147f260451f8a41888e047251fc901032a260251ec0db12d223ec51dc447032a047251cc6b30eea106a51bc251120128d6128861c940f281c49e4a3384a2075a518c56503a928be1288622945b0dfc09481e494571d44374807f00f6001c001812f145307841c04705800a000c00080ef036e1b7c3e68704900b20141794a278ce2289650a879a94470afc33a4a21810a0e0436587f50ea11e863d187a0943f13543fc8a1d8ff61e7250dc9d30fa9286650a87d2940f158c4a04805940e20123dbc7eb0f6d285e23b817f09a92856403880494271fac4054a118fd61fa2507c52f141b27343f24a0b895e135238dc7eb0e35282640587818fd61e02503c8070e5528162c0865a940718cc32e87dd13db201c3fb43f187e2177c4f6853f127e150c500c93d13fb243406d80d70a4227f428e49ff890619724fec3af067127be0c9809893db0fc42ef8829126a178c2e38639117e09ec13c885f11ea09444f682db013227bc32149fb8fba18ca4f6c9ed060127e60c3809893ef1004241841493eb09440c3830093e7021402986c90fe61afa4f7c25300b61f9435e87b3127e07440d8852f09fa27bc0ec49f183520072369c7450d5f021435786d293df158c49e49ed830e064404c49eb88fa13524f4c1b103a1279e02d885e93cb069c0e349e3849a074a4f0c1b113bf09440e949dd85b6094404c805b03b1276e187841693b316cc28e49d7880218ca4eac6b70ef1274e3fd87f893a306c40e949cf8f4e273640387b28e2f201c38b49cb8ac6094c0ec80af0c4927260a1813d00d2049409186a98016021435187f50d951a9e00586a90d4d271e3ed87ac8e671aec39949c58ff61dca1f8c639117e0fc413c88f49387022404582e69383002c1c086a70fc61d4a1f8c3f113770a844a149af8726128a1f8c639117e1a041578829126a24344dd88f505b60b64168809911b6095412c864b1382190c3f287e70d7a1ac438f87f9050a0a1c32d865d03b6047c2c084650c4226bc23183f10729270629f89bf8c4626f605781d8937718e44dcc279117d1ab600586af0d5926de325865a936b1fe44d9c7fb0fcd26c6126861c8e2b1b243f98714935f17742bf49ad862e104a1c8c391003926ae0da85cf0a5d26a61ea847b09b5269e1968422934b268c4c585471319268e2a6854313252686465854d119d267e40e82791045) (q (ReplayFast.packedGroup 6 0x4ec37886b30eea2a244148935121a29c4537893b127210f4528400781a6115421f844701b60a0405180a1013e012403f807b0046009401080070006000448a88871116222426b8a6f11261dcc3ba82790d621acc077879d0e1e0a6c15486db09b2136c43c88750d4a113c23982010ea228a248ac43f088e04ec37786f10d621acc3ce8775122a25a44b384d9095e298e13c8973140318e4462491594e21c1222ac04701b60a0404f8023004a008400f8455104a010c0228815146204ec41f8a730de2157c35988430f562ab222ac01f01ca036c06482810142027c0108455110e245400e813b0dde1ac439682f304f20abc54d88c488ab007c02380e501b61af4064811d0502028c050809f0136008c012802108aa280413f801f01ca0a04050809f009201f403d8023004a00840028003000204ec37786f10de61ac435986b50e5a1dd43888a6f01e21b6c17986a504f20abc38581e514c6246431f88bc94c7032400e8a9b14830a5c44b46bd92221af222ac0c9023a1154500c87f003a145404c81611536236613c88768a2b06ec51881d103aa223412082450abe21d44488515111d1156064813b14e21bbc37886b10d661cb43ba8a6f05e6115413c82af11b22a7445b445582761bbc358872d05e609e415782b508aa232431c898888ab04740c4809908aa231c31b88d28dd314fc321456f91e628ec2b746bd9482159453c456f954e159c54742cd859a2a7a28cc4af0ce911560e0827688330a74450851914010b760e082dd04ed079610082050ade0792140c04908aa027c35e88510142008c01080df10ca10643b987750d621acc396870f05320a9c14f885710a62164140820089af11d4531445581a6115222dc2af05e51156023809b0096027c05180e50d7a012403d888101b6221c20c87730d621e7422a827910f62ac41508a6d11251156442881510fe039400f8003000203bc43b86db0d4a1ba409684551116111c08e80c90312007404c8a9b037a08840e8445588b6115426b4ab190f628ec4454aa587e6111c27d44198d7a012403d80250006000453780f10db61a94374812d08ba115420c4a978cea2a3650a87f694fb0b6416d809894db11d426d4a3f8b7a147237ac7fb0ddd1af602580490046009435e885f0dea14fc2af856510da2a5c43546f580921af437a801f1026217451f804703aa033c00e81bd14bb09e442a4a2d8b5e147237ac0490d7a219451680250096217c04f80a3147e29c4434843b10ce100420b87750d661c3c37880a1004600840238a5d14ee214c10286f50286160423284830cce21c252ec27914ba2152516c6bd0092009404f80a3147e219453888690096217c17681350142026c03e807b0046008402380050006000413c80ef10aa1b6c35286e90e1629741f98a7710a61bd453e8465028629b43778a2d0d6204bc396828185020bca53ec4f109f6058c0cc46f58d121a3c4398871090619140a186f50cb929de12681d894bb21bc0ea81c510da151c31c88730b9a17f4515c7d713e31acc3f486428f670ebc1d686668e0b111c21f896914de25d21ffca4106e60dd419483fe8d7b28ac29f8a3f05da1c140258023004a011c4f88043105228c42b3855f107e211c42184fd155a1e9c35e87b30a5e17344cf8639109d27c6515853f01ca028c04f804b01360094023801f13e2243449a80db126e29c449d8a51087a295449c4a51823a06240648099003a06ec0e8821d035127c65158a3f0146028404f8023004a0084023801f0ace157c2b280db14ba111c5608a5115922b2c0e88207019227c252ec04701ca28ac2b280db0abe14fc51f80a3013e026c0118025003e04740648a5d14ee29f454b892494fb036c08e80c9003a29e453e82ed026a066c0b08a9b159129de4aa892114ee007453ec1891562026252eca2b0aca157c2b380a1004600940108a5d124229f444f4a5d81ca011c08e8021004a008c04f80a1014628fc51585670abe159406d8a510312032404d801f003a297453c809903760744110827704f22a3444b4a7987060f141e3833f06dd297651f80e50136011c4aa80990376074413c822104ee232a528ca7714f229c45288a5c94f329e44554a77957a25aa515c0a3013e012c0128047003e28ac4128043008a20a451880db106629cc5388447107528ae07280a3013e012c04d8025008e007c53b8aa501b624dc5388a2b1276228421e893903b210041268ab7082e250449e87730a9a2a4a515ca3f0096028c050809f009201ec01180250042000c0008a71127610f449c8401082e1dd435986f10e1e050c100848114561a9436d827901dd2a9649a890d023a032406d801d126e075453881bb159a24ea53bca3f0e0a0394051809f0136008c0128047003e29dc06d81d503b209345528447087e2adc55f8279159e25a44c289750a9a29562008a550c852b3e538896f118a15340e2864312da1fb44e38aac954b076406d8aa5156e2afa562c6450b3a196a53bca3f0e0a0394051809f0136008c0128047003e29dc06d8aa5088e2b040ea8ac5019200740de8ac6958b2b14565c0c9037a0072552c50901b62a9408e80c9154e00740ea81bb15962b360c480989597142400e8a73037e0d045668a71159625b2566c9831597150c27e8aad139f273c2984ac1922a29c448e4a77947e047c07280a3013e) (ReplayFast.packedGroup 6 0x654393470b8d061c2a358c5430d6127960308a30836f00ec0db41b9807606e2206c3070819141e18485068bb30f0c2ec43e5877a0f92192c3030649175e1e185d6897b0f0425e44b9878212e225dc3c109750c8e181832280a700dc0294051806e01421a4c03d06910d1e01e8346868b00f41a243e3877a0f8a1f3c3bd07cd03ce01c80f281e300e4078471187921c4219cc30b0671018e01f806287fb0f141fe43fb878a0fea080c0410201040e020810281ff010407f4225844a27922f2c3cb0bc9071e02181c6866f0c2c19b433b86160cea19ec30b0679179e1e585e689970f242654351861a0d421a6c30d069917a61e585e8869f0c341a74119807e04625a4c2d70d160c025a3c5cd013d1fae20087e98c7e25da3b9c7e90fce1fac3fd87fd0ee62ade550865c9427284c3214aa586962ada367c6cf01091c9e34a8aa485931c9c16446a38ab21482005c6a300152d162b1861c952312bc4a64a138b9a1fa450986728e4b1cd4392471f900e1c7a4d9c0b115211fe63fc89b315dd2d0e576864296831f9c3bcc54b0c851ade3bc86b70dd12cfe305868093f7201c4fd47518702175c3a887f50f8d2cf656d8b3b942a1f9259cc057023914563f486450a292cde57c83b5166b00c403c4b338aa62a4a598c0fd086d207e46f881e965f18e44844b2d95261962595c3a907661882594c041008609da593c54312012c964da865e9647158c3124b2185a21a0258fc56311212c762a98642963712dc25a8a208df3134c1aa8428830b02140c286c90fe61be228fc5b30a3d2c661e483c509f12c5e4da865c8e4f1c9c04246cf8f9a1b3a58ac4af15b52c1e47288ef095e238a541ca83160d0cfe185833e962704d42514b1180be02da587c6450cb92c363f487eb0ffa1982585c40108292c262b18524960f188c31283b30af20e52582c5470aa624fa581c63f12712c06030811c95ff0eb41d4836c95fb18f44364afb85aa0b4c04c4a8386160c341b642e5849e2a0a171c2e305ca0262534c06114d12be602d80b6935f0e244d74af78ac62bd62d2851c95e70f2c1e2862295e318e442a4aef8a8e190a54cc77915321982576c7e90fce1fac3fd87fd0ee62bae32e862908252ba6200842c95cf16742cb898c95cb1984549ca930ff112962b0851a894312941c384a095c701640ea481f903e026228ac5150cb92b8631f88fc95bf094c0ebc05f03ad2b7620384a908512b6e32286748d3f1fcc34f800a8e771f8c39d4ad98a9a190a56bc7e90fd61f5a56ac5b50ccd29d653a87f8823302ac016811900c52b4e4e687f68afb15f43104ad18c962b3e23e865c959b09f443947598eb20e02565c2a112112b262488462958311d4200864b15172a2c5584abf8ac6264255ec401062e105c3d68510956f01841b94ab188ea1052550c6290829275e18b89d6953f0c3c54ec5810a452a5e2008a8f882a2a2e3bc87a310021972543c65f1503008420a4715868614c211fc23f0e2a0212372ca990dc91b9e2c7865a8d771aec37346cb8d96021253dc4fd0a5929e610e81f094e30aa445a4a6d8c862a1c3584a6b94a61052533c5550a39297e1ed84da8ea71d4c1c04a518802104a4ebc4fd0a211f7627e8401082e275c3b888070fb9290e18b8a6e947b11dc51dc31708351d5612886248227044c0e846ab87021aac3aa4a29866214824fcc70d03aa147429083af005e0ce24f7c18913dd27b632582bf152e196a48ac55903a51eae28986270cb51df6403877c8eeb064412783008e4f1b3c3e687268e9f15342c7872d8c8626d432d471182c602c404c470f865a155c290470d866a1482385c5dd0e0b169c30d46f393da1c7a377c24501311af62d2851a8d6b159c312424784aa091c04c46a18d421d3c1c046b38b9a12bc33b46b189fa144a352c3e10bfd15be322865a8a2b1fac3fe44d78ada15c42884455880210aa20cc36101460d7a140c631082d027e27e852e8097194414240498c5619d2011c5e3048a188a010c7fd000f1fac3ba40018502028c050809f0096012401180250042011c003885f0002216422a887108322a8414f885310a204ec37986b50e2208142cb886f04a2076222ac049000e000403ec2a110b100060248007004a008c05080a30096217c03e88710002106629f85670aca21bc435858f14f6299a000c049000e0084011809f01420a04000813b10a20a9c429807d10e20a6442b864b1516167443581e58b021472077c751070101f6003804900420a0404f800102760016155885080031bcc35a87110dde1ac43968049000e0084011809f014201f403d800500060004179827901de215436d86a50c721c2c43982b510ae079400fc29710a5001e14080e50146028404f804b0136008c0128021008e007c00380d308aa23d420c888088ab036c22a8815104620cc3868a3b1075115606d845514be221c51e813b0dde0a8435889710f3a11f426d445581b6115428a856f0e1a21ec26b82a1112515be5588705155604ea28ac0db0ade047435e80c9003a1acc386887b0a2a27e2359c56f0192007406d86bd023a2ac447f829d0542061c5408987013229ac0dd8a4288ab036c266844714762ac42b7811d0d7a04ec0c480c90de2026400e86b303761eac52181d5155a157c481400785020394051809f0096026c0128021008e007c00380d31102))) (q (q (ReplayFast.packedGroup 6 0x2f9601681d497c705e44f54be193a619825efc1b10a652eee5dd879c95a72b4c2b74bdd8a920d0c1b14bdb8f421be42094bd98a82173453d4b478a822d1a5ebc30f0a21116e0b7845a97ab148428e85bb067103fe06180fe97a70eb419f4bd1921e189c2964bcf8186040a5e6c3db09b1287650e8412978b19345e24bcb880210a25e4c35f0a5a2f1e4e6874696bf160c5af4bc58c9e28825e1c62d0a5921fe1f0887e978327342964bbf8c4a186c11185e8977b164c2fc4bbb938a10525dcc4af09a52ede4e2877e8f5b14443d68412976b158c5164bb3916e192c4684a8189062a0455d4bb188021014298800b0e7e0d12377c2530ddd2ebe187836e82bf057c07f4bad87e60dda19dc42304bb00d419d425b84b60974005473986461ce43604bab853e21e250cc671143217da50dc56f143617e25d4c4af0ce12e9e32d8a1b0bed2e9620d8b57062228825d1c48314722aea5d0c5110c5a104a513ca2709a52e7644780dd173915c62b889fa86d713dc1b584f496cb04a45b24a3994721ff25cfc7fd000e104a5cec88f019a1e920a6c14d02b213523b6c4b90bae1db43c9450184be14043ab4b9b84c210143ab47c58c5a14c22d1c2bf0ce50e062d183810f892e66426892f14412e5e14f829d10e92e5644580cd01ba1f325c9c3bd0782134a5c8c3070606104a5c7c953123e20f45104b8d8b9214b25c5c56106712e264b0801b002200643e54b87894e19d23efc9490fbd2e162d78666917b2e0c45e4b81913e16d448245bf8b6e16fc5c04b838b5e16ec5c0c95d0036004400c801c917b26344aa85b50036004445e4b7f836214ba5bec8910b5e22325bdc17d09b50f562ff83d507c21b2a243cb67082a0e7c2434b79819a03743e14b7785420aac43d4b75895a13525b9c399072e106a3f1c7590d421ab439b825f0fc60c925b8c3bd078213621d0c3a108350e7e20a839f082d121e355878d090d2dbe2b8867096db100c094846f16ce117a5b5c3070606105a5b4c94f0d1e256a343c68712121a0c48246878d0e1a444cd4b678806113c20a4b658806119c255845e829f053c0a8867496c70f0c1e0867096ab0c1c18489fa923319442598b5487ab17fc2fc83d512312d8632882c10ba219ca5afc5910ea52d7615a867496b70ad44964b598b9a19c23b4c3e30ed21c1a5abc40308ce10525aac2c30ce9129619484a496a7047c253846296a328642fc47df80221f7a44fc8f9113d20ce0088832969f0aec15e86b8969b29fc3a447b18f62145a5a5c651056a146256fc5790bc92a9e06181009507230c00d801100321f02527c4770829277632885189263005c00780e2925b194448749298ce22824214492584461792490c3170a2d24761ee83cf0a0924662e580ee922311dc0bf84da921f1734339490d8d721d041a348f389fa14c241bc011106d141625584b3144106960ef8505034922f600c8796913f006c00c80110f7d21fe1ea8a2090bb28543394837803600645224833803600643d147df80361f7a417c4a709a91aa60ee86a8905b1dc43cd86d38836136c18783cd06ed0d261df86d3069120a611c85fe904b148428e83af067102a603283dd015120561fc868909f5204e11a85851441201e0f481bd03511fee21b863b069d017602e83f7016d1fd602a80b68fe713fc4fd47e38a0227ea3f0c6610cb611c424286470ea51f7e00c87d88fb70b644ee401d908e00723e6c83b0f991f2e42587ca8f87204c3e147c1903a1f023dfc8230f7d1f664198a4e8f7320dc3dc47a590861e923d1c8150f451e5e41f87968f2b213c3ca478b90321e2a3c4c8290f110e5641783948e5320b4394430d808a0c32112c04304490d461e38350869b0f1c1a6434f878e0d3a3c2c82f0f090d261df8348868f0efc1a34345877e0d121a4c30506910d1e1828346868b0c141a24395904a0e5200dc01b072900460088394803300641ca401d925200723e6c91d00391f2e496801c8f87217400e47c1917a00723dfc8f300391ee648c801c8f4b249400e47a390fe00723cbc92100391e56498801c8f17227c00e4789921a00723c2c91100391ca6487801c871f0e3c00e430d861a00721c2c38500390c2e185801c8e131ca438446fd8e521bf2376c7290dd91b8639486e08d8f1ca436346c58e521b121c0c797070102163cb80848ed31e5c3b446c38f2e1b0a3b7c7970f291d0e3cb87428edb1f343e547678f9a1d9a283c7e30a0d10363f1840c8e071f8c38146dd8fc61b723a0c7e30e811b5e3fa86d681df1fd4077400b8fea002a39ec7f50f151ce63fa87388d931fcc36446ff8fe61bfa39ac7f30e79030639a80c080571cd401547138e6a1c4a3abc7fb0ead1b363fd86cc8e431fec39046d18f461b42054c7a301511d7e3d187848e9b1e8c3a646d98fb61b6236ac7db0da91d763ed87d88eb71f6c3dc474b8fb61d2a37dc8070df5117e403845e834b201c0d246338fc218ca3abc7df0c6515de3e085768df71efc2bb46d98f8615da283c7a50a0d117e3c4845e881b1dbc20646d78eda10321d2c75b07491b563ae83a48da31d7c1d243818eae0e020d2c6fb0349030636c80c08d9b1b5c06040a98daa02a2042c6d101091b2636480848d731b34042402b8d7200aa539caf3150527e600889f88ea30f0c3a849f3954e29ca01bc03713e528c62b38ade8e4f) (ReplayFast.packedGroup 6 0x18342f388c3053a329a2f3c5b312aa16042f389590a86324a306c95d07760e2c2d685b90b0218345484c938e5a19145f1c63912c92bce16b868095232bcc3f389d315212bce12683cb078a1ba4311460d92ba0eec2d98955071616b42dc860d15e61f9c5f188c30c86154413d893514ee01844314be392aa0714649895895e7274c2c08a91852e26dc46f43bb92ba0eec5488af30cc62582579c8f90c1a184c2c08af30fce274c2b789650c723262579c8f917c624d41e386430a9609e45794be39812326a548c60d0c2616041e386910d161a544b0896512a20a440ec88df0ade1fdc3fe8801142a28443d08a911942256430488c30c760afc4ee894c952325441c5838d07060184431827b11860a7c419863f15222f8a579c9590c12230a1ddc95d071a0e0c1dd88f915e60a842e24c558c7e230a1ddc3bb18aa326613c88c298ab06f413e8c9910c50eee4ae838d07060eec62a85c49947158c4ef4c559946158c5798c5511f132a6196836c98ab09f44fc886313ca29b606d8824877725741c5838d117a0a6c1dd482b8a8629b21ddc2a10bce25642c08097012a329c461863912ca0ba41dd8277126a18fc2b381d500c22a9a1ddc54309fa20ac1dd8097012a19a417482770c7e03944a683430c861f943f3877d139a2f0c53f842d11e6174c3588511080e10240cf8c54994f09e447c4af38ac609445794ca5831e13da651c6130c1a074a650c7791269327e2a18c9d93e21ff42b74c9b84fa218a590c3c907962c8264cc0c901ae1e1264bc55d0a33071428c45e78aba1462111c2230bcd325632784ab0ce217bc26943ab8c460eac30e49b5936a2b12649c5430c85324623a8b2c991f16942ee8620991b154418b8c14991711d420d4c8980c22092643ca931589321604287ce98b7167462d4c83938a274c60c4b8b8a4614741d68b8a98e71b3c36f80f298cf120c54b4bb18b6216945c445b98b7216a45c4448796d6121a37cc307176114661e383cb0a79055e23a86450cba1fdc50a8ba90efa100425784290ffa001c20988010f421be428c821b08aa055c1e1803909aa134c05286b90e820d1c1cb86c90ec217341f247e386061f8a5d2cb911749121e1e08486976318b45d84c558606319a48ec3c1123917461e185d090ff0ef443f44a9878212a258dc3c116352db632a8b6c8a0b0f04282469f86061a7a5eac00f17a92e664b18b98815305f405449f995c627e25b2c65516c9069612f81a4989f181c63949d78a8a275a5c1c56518a92de62b28c4e894b16c42524349807a0d222dfc0d316f116b62d685be906f16ac5c1435191be20da022c04506a10d3e022834e971b089c116857e8e8b100c20286ad0e8a1d641a28b8c98af120c62b4c8188c2132a63fc0c302392fc627e840106860c5c2988bf1082d31f6126861e8867022402d8103023910c6219843106dd31ee2a4834317871df44e68bc3085931e61278c1e97af16045eb4ae38aca2b8a63bc593046617e263ac7b7101624b24edc62d13b614821a6c045069902b6056806303a90156127805503b131ce10485790b8531c601a8520951b2a3449648f38a8a23ca304c1c50a7a18240e946fb83c21bea637c30f0a4131b632286729243151427e892098d70f740c184da8e2b151427e871498d309ac2984c6786260c6c4e04c65895e1464314842898c700d419c4c618c8a19c262dc31718b518ce216875f0c6515de2e481e10aed317e2008483150d0426084842e98bb1d7c3d74c5b8cbe1ff40038a471741316644482a311512bae4e289d315d529d60bc847d14e91f163e2842c98af192c5434c5580b20cc41b84c538b2e15ba29ac4fd139a191451086b90b12174c37d87030a6a31460d081b68bab0aec2ea8672989f01640ec4c4d88022eee0bf84771775312e23a84af0c8a1ff43cf880b0cb2134c2f78ba8988f17342a08c46820f12bc0834c49857e2772623c58f14352a662418a99082931162418a8e98770aac43b4107880231140838c3b1561311623a84d50f3a310e4e28b0a984b30944044c4191fa08e44544c3f91f608e44534c3d920608e44574c3b976e115261cc809186f274c32c4c35857e24b2619c423019e0c2a613c645095e309a618c0070ffa11d45874c2f89fa15042894c2d84ce243a5ddcbbb09a930ae257877d142a115413485188dcb1b940854c298af217a2613c47d02f2287a612c9d31589308e12c82bf04dd2b4e2c785cd15a613f42a0852e9843274c55d4c1f80be076242ec6450b9a15bc50d87f705de217260ec02f067d02b60e980ad03a9306e0bf864508fa287a567c645159d20ce442883298332a8432c4c178c8e162432d4c15882e18b42884c1388d612ac26a4c1187b6134a607c31709062d0a5fac47117e91a7e34f87370645303607c811c98170c5c20b4c0980c20762603c69507e6188a5f7cbef0cb530162b38622980728342994a7594ea1982600c6470b1a196a409c58f0add16560458062847b08f42ca881297ff19d451284d496a32d443394bfd901229fc2884bfb921e17345a84bf9942a243a5a6c511169a0d7a5fbc5cd11d52fd6324865c97e7165433044a9896212a45104bf18eb61dda5f7c6270a212fb62cb866096ff171c5bf4beb85760af451045858b0a191c32d45d18ba2172c5104be988022a2e23a8a8a97cf191450fca1f0cb9)) (q (ReplayFast.packedGroup 6 0x32a63f287ef142a1e8465480d31936286c5a58a1711c132a63f787a10fce274c0698c9b053632944b88ca7959e221a652c7ef0f42285c650c1571125326e4b38a171111326631f8c9781b61122649c979115e262c32187e50fce28544e98b4b158a23a414d89948b731df44e684290c5218b433a85b90a612d7650a8b5c98ab14fc32187e5142a159c5fb84af160e2d6c4bd48df9652237c13b4bf78a7e159c32187e5142a19d433b865117ed2d763288b5c97c7055c4ca4bdb911e2e7e1a18880970300e401e842e969b032406b87be964328ec2a88aa296331e8452f4afb8fca190a548c3c903a105c60b8817b0d7129f63a18706921b0efc4864a1d807200f45748834943722245a58878941312bc20081571126250c4c7817f08ee0c5c50e84d493df12bc4ee8a0908a926ce3228c6693631004404880f138a1d7c5ed4965818e03443dc496186c2106402849518022006c4a841878322061c04c49598aba26c24aac31716990ca6194852092a300643e1494d8022006400d8796929306f40ea419b8116066a49acb9f161d22962ae85df0a7916ae2d58522893b127445248f991f226342a8894091f3154c2a6893c91bf070404c48c38022006400d87b8914b0064008801b0f990cd619a8333110b0e54431c01900360c2a3edc01b0f111bbe48285a717011b664c089d71305179e07285b983621466157827685cb1e6425e407780ee0b9228ac0770ddd004603b8010803301dc00c401b80ee006a1f0c07715f50f2603b89b285c701dc17143c780ee29f2123c077048d0f1603b89ee859b01dc166439980ee1f6a04cc07701310a5601a842284bb108c3d9825c812b271c288408d89aa0e6426c407780ee02343218aef0aa6256449a83c5118609e414a88f8811b0a5447c87e5142a023413c88c317c6237c47c807716b60252046c08d053625821e2c55f0a310e362e586d887070f845bd435181ca09da14ac08d05422582046c08d07060f141c1835111f20a5446f43838fce274c1c1895106a223e44428ad107190f163f389d300ee0d4447c864b0cb6165c15188a481ff192c3a7408d811a259403b8aef01fd0e0e1c18949011a25941a888f90d1a0f1443184430b710f16046896506a223e42f3827b11850e3614888de870702344b28637129a01dc31a89590a8e190c3f389c508020d4447c89d30706237c590868d156225421c1c64b1576221432e808d12ca0d4447c83c50792119423a89510d1a329207fc63512b1023604680ff01b6252207fc35101fe23e2136ca93157502361a888f9011a252407fc0ff0fce274c5878483053e221207fc3830719025631e8958811b0e3403b83c7012a0f240468515126a154c32187e713a6286c4ac826d129a18fc07f84368a2b0f1c1e2856519510eee28a8642811b0e3403b85eb0cd2195c0468697087211044a689350aa609b432189590fce274c50d438d95222552046c64500ee0d4447c838d011a324c4aa8c5512a216e458c843d088e11944a6893508020eea649c35111f20a4446f80d3110a2aec3fe8a110707190c29f8382811b0d4447c829f011931563228c0f8b1e1534648408d871a218c322888504f6230c622840101192c661e283c9032a13da1c6c949071a253462a80db04f6218a548c0770d3719143a7438d8c8a01dc1c689590d361f9c4e98a1b0e9e255250dc6450ab22816502851c8d3701dc3218ad90aa625543878934871b01dc577826d126a01dc2e68645078a0f243f287e7142a274c5d4895108821a6c278426d80ee17342a3864506862bbc3f289cd142a31ec299890f01ca06c413682af04ee230a1c1c35111f2195c03b85eb071a0e0c28e829d0b850d461a88c988717173450d4351871a0e2c1c18a9106a218e44b280770c7a0a5c4ac88a50a8e173411c859714352a4603b863d0c7225644b2854716b6273e4f8880a92bb0d0c21448338b2e196a402c62916b11a6e2328b0e8c1b201449643cb880212bc5dd43bb862e163c105c4130042196204bc0e5085d01de1dd895d078a0f2c03b861f012e218c13e860c812f025c4b083cb078a0eec4ae80770c36082c34a868911f2259434d8443088e24d41e583c50776257430f8383049a229413c88c3192e25642a58c8712aa14943c2c0d706711a6e47c83c707921a6c4a6843701fa326234dc96112ca19141c5838d0706034c41980db18ce2522105c09707960f141dd895d00ee186c30f820b118609e4306c25111f1082e17f86390d35025e1e583c50776257403b861b0c3e1a44341868f12a208bc4b288f907160e341c1827911860a6c15588df10660ad40bf82f30e5628545a5808d8c7e253203bc3bb12ba025c1c683c50796183403b8961011a1a3c310827d10c609340e580c901ae0a6c3c281f1035102364ae8a9112ba18344a8853f07160e341c1827d10c6159c49a86430fce271406980db106628f44a440778c1a32644ae853f07760e2c046838d0706158c2b38955126a18e44b289cf190e22941538833181e252406d80e1019e018c03b878503a2069c1054af383061aba548c56312a9273e29f8563049a255464388a48c1b0eec4ae83c5079623e42b1855d0ace09444aa89590c421a2c3488965194225843f389d3053a2b1445245e787920f2c57945b9832a2c622d6c4fd0686273c4eb43bb92ba0eec1c585ad0b72) (ReplayFast.packedGroup 6 0xc742cf86d48dbf1b7c4878bb51209247603086db8a7e0752295c53f0aa2154c4808a2d12090f5e47e8259057e194441088f111ee041438b871f142a2d94143804b123219cc09281dd03be07841eb879d0f3e271450886430a56308c07886db001603bc18f8a588a5714ac36fc63b12050f5e092891911fa0afc3288477104223c447b8105123a308c07886db0dbe03bc36783d716f5247633a882111e223dc0d8891d11ea018431d8903121e24142b381d4923b11dc48e84db02fa02145d28707138a2d040dc4a3b8a8629ea398c5f30e62272613c88fa8e6317cc37a8b77053611dc46a87310ca223f4200880598561dc420a4731887e23d45bb829b08ee235415f873116422402398c43f0192035c3df8bd5176a14fc2ac89050c862014481472b8aa2190a37ac2790be51bc61e183c10ced17ce0cd88b9118a297c5e2829b06a230ec0bf8477116e19445ff84af118e12cc2f988cb0de20bcc397873114221e8432184db0a7e15442a183cd117e29a446646f1819211dc0bf88c11176206c1188239046e1b243b080d70f8206744e486f10dea001c3ce8a591476136c18e83e48be70a6c1a88c3b02fe22dc3288baf05e61cac3978731142a28443d086730c86136c2f98b4a94bf066c52f8bc58552225a52fc19b117222ec40d8c3b02fe11dc14d8351116e19445ff84af118e10fc45f8a5f1196154418b86430fca1fc43f387ef142a1ccc53f87a10ce60bcc26b84db0462247252fcc3b02fe2ebc17987310f42297c5a54baf84722d2e5da88ce963312bc6084af390fe175c3a887d107ae1aba504c5cd189524462e88bc50ce520ee06b801c8dd3169c3ef449d8922127235bc17515e502563bb862701291ace456831711410d4615c82b5116d066e06d819b12e6066c4c480d3112a11dc3598061128a0d442a586430fce271431f8b0b12fd1ace0cd80c91312034c44a84770c7e25fc20080d7082a1e544e281bd0fce1ba40ea43518c7a265a16ec3cd175d066e31e819b11fe240c16e806111ea326457042dd833623fc064863f01ae23f43df81bd03aa14fc60d419b81b618f40cd80c90c7e018402382dd0d660d446588cbf12da24fc2a88c9301a60aa450442dd8c7e018402b882519720734069810f04ee0abc35b8983130a0b7441d8aee900b1f9450a892c8d6f1adc2578bdb12da313444746b792f2259c49c897b11122bbc0bf847716321fba359c98312d224ec4ba89810a860d0c18b864306c21d2c3f64351995e262a0cdc0db0c7a1adc064819b0c7e011406b8cb50a7e159c2b283510f9a26144c08983037a17340e881a915de08bc10387ed11561d745de4351808a035c65a85650ace14fc48883510c862d2c4b64351895e032432187e50efa28545a5896f0fb21acc40281bd055e0d425a5c7e5142a2d2c3f787a1095e285c0698ca5053621e265ac0c906e627cc4f289490662010c1854c4b939a2854297862716b1244602283530192252c41a891712f2259c4bb84fd0a86034c321888901ae1f943f387ef02fe11dc4f987b9139a27143d0841b0ace067420a84db072e0c843a2897a83371adc064863f1222260c4b4893b12ea152c20083430c86034c06b87e511161f343be89b3037a10b44c380e50536066c08e49118c7e32ec48884af17b625b449f89930aa6190c3f78a110f42312c50b8cb497b732644a0854717b524464bc8967127225ec57783db01a61fbc44487a1122132ee31f8cbb197233044c5896d127e29562a88a54998332bc65fc54319322f6e25789370c861f943f787a1142e034c5ed4cbd81ae209265dc63f196225dc65cc0d7196f158c4124cb5911e0aac4ca4cb192f2150c6584a55862e2952659c9c514dd32c64b389390c861f9c4e280d3147a2222657c977193224f2402c805085516e62a583430b712c1e5838642995b0184196856506e52f6e4408bdb0a96025a655c98b0aca0dcc4a483310f4932662a58c98992f159c64b4ca9941a190a64dca0d0a61066e0cd827699330d0c25785b98c861f9404bc77d012e16e264bc3f706e9315614b88b29837034c06d887b11f611dc535c40114d6190a5f3c32d0ac20db25f1cacf1111286e1e684da8d6f286c31f897f1312325c222806112e6100406480d301ae225435b879497772a4c32e424b8f8e1762120c1d10482092c04c419b82c2066c1744a1b8222286c31e89831932018406480d70f9a06f454d81d5055e14fc2b381a90c862614146883b8fca17344728a150ca219ca16ec2dd1076015c02d87cd01320b7c54d4b7d80161c040db45b9942a16e250dca1b0c7e23f464b844500c223ec20080c901a6035c43d87bf0d6f11dc0de84150d6e07525aec54315252c1e3d087ee944b129c5f34a1b8c7a18fc64c8445143625b44bc84af160e23a40698b4b144a223a583c96d05362f8a50dc0610c7a18fc0228a1b095e2df458382b518aa25245ae4b7d888a259c03080d3111205fc23b829b12fa191432e87fd1002001c50887a10c86136c29f83cd06e20c3c20d4b5d8192035c3dc4a1b888a32a43218aef0a7e150c65580d316ba306c5be8a1b12de28b44b54a1b943628965128a1696fb2df428e888c943710045dd8a1a96bb326c4718b5d0f3532ae0698cab0536306e65689711836221a656c40102ae2eec4494cab92ce222464d84770f3a274c14d8b0f12f9)))) (q (q (ReplayFast.packedGroup 6 0x2fe44cc40a18a6a02d42a586430fca1fc43f387ef0efa273450a8733138a1d3431f8a1d02e2273c20085b9068612d425b866b073e2dac37883cb099a19cc2ea85d31442121c0bd82f3014e02841b149cf92fa0a6c471892d176a25ea0b8c54b0c861f944e681710b720d0c4e7866b8c4e19ac29649cf896e12d42a586430fca28543f389c50fe21ccc1e584cd0ce617542e98401090e1004521839f131e2e3c154817b115a245e11b82f282e3152c32187e50efa287450a86f10fce29fc3f8873312fa0a6c4bb891705560aa447184fd062e2ab44eb8889115219445cd81ad035607ec2ea86a702e20bca29ac281016a0f2c4e78535141a035c0648a97088e01842b289e51292010c5544a978a12281c4fe4a0d8c8a149c1e58a0d13fe2c042238061152e034c4484b01927a220456282a71141283629387fd1422190c29f8543134a24f41f9844700c2283257ec04512f629362b38a4c952f159c1f98a0d86ea18fc0224535816a0a044e78645081e0d4c29a80d30a96190c3f389d313fe32e444845358a4e0d4c1a786450502098c05a83cb0a96190c3f287e70fde1df450a8a7f13a61d343788adb0baa27fc2538a0d143a034c446887d11120c5c4eb8343096a12dc2cd84190a69283621e8b30939f191417843518a820d4242ec88d054e22b2184c305061214b241ac40112b90d462c7885c85032bf41a88871106a21bc1408bb510d50a061e58351106a21bc05a88710552214c140885f07e6159c2a1868f0c861f9450a89cf0b02186c2e3829b0ce6194442b49cf8a86190c3f38a7f138a1f9450a84fd10e20aa4429886110b6204405a85130a2206b40d5831d160219445cd82ab0ce61a9c4288b6d0ba61d4a140c543062e190c3f287e70e3e271453f8aad13ae07dc5808281009520d605a85471602273c496435186a22bf22dfc74f10d50d4605a835110de18fc32283cb10ce100441a885f0ace0fcc506886b151e120c4288299054e16fc0de851d03a606a42d28a78941b19142a186430fca1f9c50a89d30ce6196c56285c70b0231f4429483590ce191442d88110b72152c1a186430fca1f9c3f78a1513a61d3433985d50cba196c2e9847f0b022c6c20c830f062e2c2443543518c8a02d4178c54714250906236865c838715145f841278b72152c1a1866f1806190a088c81d038606fc1e28c7f0f8102f62cb838a816b0ae405e80b506a20a6c46840b5817a09040f982b5024e0abc59482b5079619a417682f111da035c0648a45037a2a6c31f811101f2043408781a903a2145453c821d04ae02d41c984cb09e6199427c42f1853607aa15dc643141a1c520f5c63f1652035c06487cb037a2a6c08880f9021a043c0d481d103d6145412b8699016a13e464084fa824f215c14d8870817b090454b883505e20ae445d88c11036191415e82bb0796133406980d7019221dc3e08483033a19743fb88030ffa285437b8007028604f4585806900d601945a786af0d4e1e642028127017a288425c8b6f140520d654b8657048207cc176883501a60ab241aca9704820a6441a82af1652035c06487a3037a2a6c07c810f03a2075428a853f164d20d654b824105e21914241865d0fee28545b187fd000e200c37b82bd0576035c0648143027a01a40358065161618fc31e87b9122e20d44bc819d169e1abc3538405024e02f43ac850314052c9e448863d0b2e21744474a978c8a0ad442b824105322144241865d0ffa001c40186f710c2204417882bd05760ad40a1813d00ca1b2c532845d0829290601680351759117622e8405025d090615a8241148223b4154889894830a6c62a424185720ad400f824114820d42120c2b5055e2a5c44c80c91652035c52281bd153603e40878240952f191414b829910ea120c31f8a971151007e00f885687970f2c176866903362c8613e886896032b0c14d827d10ad2b0e13e8870879719a417683ca954700e46394a7b8b6618921e5c3cb04fa066c438827902ae28b442a4a698c7e25ea52fc63f11510f2e13e819b10d209e442a82ab10a20f2c516c63f10cd1dae10b852e8d8b1b143b541fd83fa04ea096c403080a04b24f7c065027508d636582350ba217e21ebc64f095619d20cdc3d7033626c6469891d84f22422416c0c91053035c3ca47318e9a0d8a38dc8c904f223fa369c5cd139a28545e846338686151427e87570c661ed463443d787ae23fc0cd8ac287af036c1eb88fb03362b1a1ebc3d703361b4c411890708ea055c58788fd0ffa001c50886430a7e1c6c21f8061123a034c43d80c901ae2964554830f037e240c2908b268e3723d42a88553120232e448246d38dea1cc438d827900c211d458788010f421ff450880070c8614fc069887702fe1b4a398c6f502ae1c6c21f871d84f2231a38dc2790dea11d458787fd142222fc32185510aa6232c65c88ce8deb09e446846df8aa22a8c51e45f38b262d422a7c2390b262fea295c54f0b260f6c41443d787ae1bd447d43d78e6217cc37a8b77053611dc46a8651057e0f5c25789ef13ba2ffc07289b102de2c0447a43d78536235412c82bf0552226c5bb847711fa0f5c3f286430a7e14ac47a8061123a06c436f826f01ca04740b7882c8dbf194423b882111e223dc38c871d0e361c84405828700962464339812903ba078436f89010a9a150c3a88af300d6) (q (ReplayFast.packedGroup 6 0x219455283ca816b028443280b5079618244b58831128e09e446282a90c7e229c4b3829b11c2194431e896d008a153c4b7863312221f943f88937142a1ccc50286750baa121c381860c8a9f150c2a7460992d625c45548609114d22162b388848c131914489894704f2231431f869b12de18cc12687e50fce28544e986730ade305c5fa85c70b02166c3ac860907e6159c30f46098e12285433985c712ce231449b834d0c1225b4502829711c118263048958940b28544e685d5140a1c5412f81b6955325c44b58aa5958a1ff45088aa50c6709e4462872b0c6624da552c9710c8a1d3c4b74aa3802600343e140b5856a02d4050829b11c129de31e89a4816b02d41e5c66905da066c1e5886491c7160c4b5488580c229da1a8c63f11c502d615c80b510ca25ac46289710c7e18f44b3896d09fa0d442a1896f0c6624dc1a185b90c8619bc5e087e4852b0a54211832711091ec62a087b08093194409184b300920a1a2c6c5a10b1a1d6254bc46d08062a3a549caa715352a462d8851a8f9b038406787cc949b140c2964a418b06231251fc2951865287607080cf0039284e2b28a84941b159c28a81d88c67111c030863f0c7a18ca502c71f139a285414287150baa31424e7c0d9003926ce07080cf0f8526862a585431279244622385671482244201ec03d007614c24cfc97d01fa21c20a9c15301722a8a48bc559147d1d1620087449223018448b45778b0e15da486c55f12191bc63788910809b0c6c026492987862bca48bc0db196916b62a285ac8aef194c2bb46098aba1822486c43f1549242e01e890c90bb017c64b449d892a1272413c5af1761201e02d81d08fb7035c06487ca8f67156428e47b1921e13f45fe471d81a60a5c43a467791520a9c444464f803200443ed460d896e1ae22f9c94b08020efc1e183c1125117c63cc84b88b23165c450458384fa02821b5c7b3067d0d2631186250b4e17a2026c069035a013401587b086630ad430642358ace14540f581c103a507ae2b38515183e02620bdc1bd03a504465f280ac814302d405081eb14ba09e41e5840f02f60f1411a8111197108d60bd83c50796232c11a89b902230184223855d03aa035c08842358aa20c5c32187e7196618ec38e417b87960d244dc84470abe01840bd89e50a420cc4088417b869226e42f5840f1176230440d83cb1196268411a86f5053630ec45b86510be61c7456c836b0fca1fc42c18591142a1ccc339867516c217c458d817b05e517ce030855f088e0d2c06b89f286d719442008ad90fca1f9c38f8a15138a29fc3398675182a172c25a831d06421f8c1308125050d08d62f589a1152608d21a4c40f0a4e0d4c2a986430fce274c11a86f5053630ec45b83491196156465e43498aa6190c3f28a150ca219cc5b087ef0e9a1f9c53f89c50fe21ccc18b8cb3182a17c42f782f306be053c0bd8348846b191462989ff112e0a9c43b41eb814202d40f5823505bb09e4466423585da267c1e58235078a0b742f9836a8c67011452645f3878a2ed437a85630c8a152c32187e70a6b274c50242dd846a0f14176899f07960b741b5c36b13710f1613c88ce86d701842238a4d008a159c030844703aa076410f8515078a03ec08e42dd85ba1bd413c836a886b1004319436b9036230445d88cb053630ec2a5864309fa22dc3f287e70ca22e6c50a89c514fe19cc49089d70ba60aa444b81ab035a167c5b689c085bb09e4322854b0c861f9c4e980d313fe21da11ac2ed133e0f2c2f582dd1372111c030823513ca15940ec821f078a071c08e80170a3a082412b843307ea10d41ba42dd85ba15243228a12846b08d416ec6f504f20a6c45b82818ca20bc211ac645121e20244e9835113fe314c42e41eb814229720b8c2391779028614080b5014205c431e82ed079618fc49f804512f2111c03080c9149a32ac4d189930c861f9c3f689c513a61d740f58995055222bc61e8a6f0b260b742ff41eb8c8a27fc069888e82e3103c176835302e218fc06b80d3019218f44bc888f0f4a10044d981bd035226544128cb903b60aa414d853f132623a43218c3d0ca21f943f887e70e3e1ccc4e2828905e604e420a41718c7e18f44c58a5512f1028614080b50796103c2938535014205c431f80d7008a03240f5829b06d6236c328823486d7111c0308565196908d61788a9683d7250c3e581bd13c905c620783cb0a4e0bb431f804502e218a4326864f0ca207ac15582a901ae0dac2238061149a32d44d285f30c861f943f887e70fda1df450a8733138a1d7450e86f10cee0a6c46b889911d62fdc43c839f090e164c25b80ef046919de14d88e68be70a6c471436b8536236a0f5c6510a4e19a431f8045131e250c4768543088e01843218a4d0fca1f9c4cc89cd142a27142e68b470cee06c4253844700c2293434c80c91096103c06b8aa1196a1f2c232880706d62a440f541718a4e0f2c176804502e20aac1548827088e018452689a50be6100432187e50fe21f9c3be8a150e66271450e86f10ce6175433a890f0ba612d425b892711620e7c4488487144117ce293897715fa22a42e68c410be5209e4858827127a24e444088a10a86100432187e50fe21f9c50a8733138a19cc2ea86750ba6121c58d866b89020c74209448782f6245a0b8c527008a263c4a18543088e01843218a4d0fca) (ReplayFast.packedGroup 6 0x1e946518643136a20fa40ac48317751e96021803f0a7e28ca393c81d011e021c048881f0c72213c00a800d00261c9c16587bf002a1e9406d827d15451e9600a800d00261db62c187d88e4f2ca440e46d1949a2c6a35ac64b10651ab611685e88c93163c2facb0d15b114d623a8ab8895711f45724115830e045452444a388ee1e921ffc649152d0f661fb808b0ace188c61486b487a71544643439980ae076216ec40113590166575879c8047008c481805905b904de341866680bb1924234865880931944511402385220a7c150829d11d2223c4ca88af0c96008c4c985970092017409b865b0ffa001c5088425008a1d3c321898b160a111c65689f712d904de02e80490046264c14888e905422654325829d115e0a7c44789830eca1ff4003813708fa0f4c3a78b27088a262c29f896d080231bc2094137930601740248425008a008c4c9829111d20a844ca864b053e223c1e9874f164e262c29f806118f20ffa02ec8bd10d901264bc80490c6e265a024c29d115e0a844ca802313260a44474864b00b2233412c829f111e255c4918841057e0e643b287f70e3e2854024804b042a0a1c33981e1025224a432587650fee1c7c1438129142a19cc2a7804910021e84401871308fa165c5dd84db0bea05f409b85d100ba1aa21e9cb05164d0e664ab892310820c5615f85970c9609642b789ed0de61fdc401880102460494094871f142a1c4c25c804b0a9e08543c787930f32078435680ef0d9e01a4242823b07b2017636880290409008e14888e90542265402c88cd04b20a74457829f111e210c2f588bd10da008c4c1819500ba25e421e8315132e0afc1cc87f71576036c4b643998c961c7c50a804b16de08541438adb0ce60784094876c862b1314418405d8046260c45e886d052223a41508995053a22bc14f888f10860c544cb805d07a6110c4b68251090624fc34a81950c960c041cc853f0ac612aa1ccc84307310f4e421829f053a22f4436802313061a540ca88310992091c18083c707f22cdc40a405d8d2a06542238727106213241238301078e19fc02e8b2b16690c5621280450046260c34a88bd10da065414e88af0542265414f829111d2016446689f51316158c18a83f3088e1c9c57f8be709f21184251431580b2233414888e9053e223c1508995053a22bc011898313ea262c2b182bf0d2a192c12c83150a6a202218ac93f0bd6192c4ab892310822b6c33984b5096e171c18a871f0fee196c2c08a34862b192c339804b0a9e0a1c10a81e1024a1d442eb848500d616843e487d1161e1a9c35787ff062a0f4c36a49f5857e192c56287f70ffa285450882510ce61cac2e3893f0ace301a4d1c48318b512ae62d898a80470a844ca829f111e22f4436829d115e0a444748059119a2b4440087a10fee285438f847d0bd6192c12c89571246210c4208bbb0a7e008c4cb82bf0092012c56d82150ce6078425585d712521f4426d817d0d5d008e12883990d1627d43ba8301013205bc50d8022917b016413d88cc90631a5427c83f9078e2cfc18047a582e6135202cc83100b20a44474405980b220c41508994825f001c09740598c7e25e44188b7b0ffa001c50886430a7e22f439589a3127e09444ef81d9037a01645ce87a513ee2a8245ec63f12f220c44c5829f111e27dc4b680cf01c2036c3d281bd11792dee3258831053a22bc32d859d0b2e16044c58993167b158c28e4aa1819e25b2535cb3d0c8528e62ce8bee93d7035c1b5836e90c7119453548318c72265c48188310b0625b2418c83101b621b2418c27d12051f0616180488de70a1c379865a8763011c1b2438d80c2157c0ea433f8ca207841c6403380660ec419f476588fa2fb2354c651050e012c09181250d511cbe11c82f313e21cba0afc00f1715043608680c302bd0cbe197832710c51d8e31c87c08ddb2c5c371c8590b4709ec45c4395872a006c00880190616108a1cec6510b450d6e2418a390cb10c962ec852e825f1e7c505406f853221ea001c179090623dc4788ab70efe1b8c3ce84db13d60c943bd80070dee1ff4418814315762b3c12086610cba055404e839d0c52191c3ac80ef0d8e1bb43b1878f025e12f400180b900de042c216859706b50c96241841b02f22a8432e88030dee050c0138ab70f3a136c04e8b730fce190c13d835d117218f44818afd0a860f94192873b8e761d9255bc9c513a62ada050c0a110c92dbe161828702aa19d25b1c66108f21d4a526c5c914992d2e146822703dd2d1631c819a842b0b0414282150ce517061c383930b812d061c383930b892c9e23e8bba94f7158c53d4b1784fa2972588cc17180222b2584cbbb0c96190c44c88e70fce16745f04b018ac6076257ecb1715dd1bc61a1854b0a610f7e1e883df0de12bce1e18c850bb12aa6182830708592a964e98ad09523163c4b54335866a2a42452c1c511490d6e1ad83e4940b077414248bd950a02b21b0c74706c11ad61fb86b4906f20dc45e85a713190b9e0b082e68977056425d49bf84a6158c4df49138a8e14ba488c403082920c623b813c8dd70f04375476794862edc41a46eb877e2f2c4a546338a2a2c42306c7670dd5182623f8bf28483192412045d596c619144af454f84be077c02543cb8b8e2d1205ac0a1016a221c15580a1016a221c1e582a7114d0f2e050897112d6))) (q (q (ReplayFast.packedGroup 6 0x82275c4eb004106560ca802089c7138c01044398872008221ec43d004110ee21d8020888f111c01044ed89da0082273c4e7004113be277802087df0fbc01043f987f20082272c4e500410fd61fa802087e70fcc01044e189c2008226fc4df0041131e26380208993132401044c389860082260c4c100411316262802087db0fb401044938926008224cc49900410fa61f480208d131a240104497892e00820c6c18d0041126e24d802089bb137401046958d2a0082274c4e90041110e2218020892b1254010468f8d1e0082342c68500411a363468020831f063c01046938d260082220c44100411c162ed87049253006c00c80110e5124962ad88c09247154418b891b86be245e3a687ef0c85243e2a989f0921b11d45c948ff87820f0c1de8645143123963758946915f0f0c1df83bd09fa151418b8bc8915713f42a2871a914b1df44e68429111718b438d486980ee0c0241cc63911811f362c189468e370efc1e1852c893b30fc4b74479982e2d8a1f1c3cf08f2136a010c02107c5044e0c381c1022629221f1c3e3168a1272010c29d00411b663228814893b008414e871a87c721a4010827d053a23fa133c5430ab5066e2b38c0880430084434819b04fa23fa0cdc2670336156a133c0210939066e1f18969033622bc455883905220a7c472888b0c96120c3e682670e762a1c3fe87b50c5a001c523841b114a260436c85430a260c8449d81ab0df2159c4f048a5915e0f8c4b4829f1116120c3e682670ffa001c20d830f0336158c29047cd853e222c14888e503360f8c4b488ab115e16042ce89810ac614941878ba28e77274c4e284831831099e457829f1116120c13343e387c622bc455859d1302160459e819a87c7066c01088690f9a0f8c128856302f622921f1c7cd033626041f189890e7623260df855d13bd1cee64f88ae87c71f34010886907c606f445243e383360944010886903a2277c2b38119169222921cbc39706461cec1f1419b833622bc4c288ab0b2e0084434890d04f6232448787cd120625a2487c5470ab524365ca819b930a066c49d8553115e22ac2cb802110d209f447f829111ca1cb6325872c8337066c445802110d209f414f88fe833724344c08985115e0084434827d11fe1d3c325819a921b159409a800f002e008454280e283370a444724021915e22ac06980db111625a4241819b00422614419c5970ff21982010c0d70042260406d8833196d066e2ef819a8beb06fc1c64021915e034c44580db12d222ac2ce8483004217d44c24021804220ce48680610ace0764128871a804322bc455859d01b625a4069888b090624ec18b841b0042099a368c64b166620ca18ac5651451099e33088ae8337066c133829f1115099e4c4826712ea22bc32286d084cf15a445789890c8a243c32e87fd14221fdc50a89cd121a232448b83150aca159c4c082671309245e3bc893a862b22bc4c488ab084a2434464819b129e246c41c82911812239412883151309245612c8a02921f22bc24180db12d1243645786391312034c44586450c7e25d4368c0db0da1240e2418ae48da3319c4b44097868615242cb86450ade17341c587f7174e08cc11d89cd012e0f4436848e984361762133c90f04ce2d1a45ec3170fb922be457871b117a22bc5a248cd8aba14da45ec8af164223fa457c2a1130d229613d88c8893b232413d8868852b127414a488f8bb615fa436c84315f51aa62a786a8909f152c2ad484b87c20c0217dc2fb00ee211e07c8276908727342e6854706862f7c28c484186862ba462e89d6907f0a844cc47c58efa27343e24115849e2be2006c00d02290cbe006832e8c6700343194831801a28320f5c00d03d5208e0068a3e846b003411a4187801a061a28ac00d0a290c2e006830a871f00341c74391801a0e423fdc00d0ff50f8600683e0879300341e442e3801a0b8a1e3c00d078d091e00682468e23003438842cd801a0b3204cc00d013101de0068076903f09ec437476d837e14da1caca9112dd053e259814f09a90e1600682ed04fa1f0c334819b070a0e3c1c8876d099a110c24e83948a330d0c2a585cd18f6039428c86d28d5b178c16c86808a4f149c35643d98a4e0f623d9c5271249008e3d98022871b0e3401148198a4e2b7a387c8a500450d2629383488db7245c01146a38d46008a36cc5270db119064ac80228c7b2434011463b8a4e2efa31aca67004517a638780228bcb245401145398a72008a0dfc1bf00450d2e1a580228bc3178401145db8bb6008a0e2c1c5004514ee29d80228bbf18d401145698c76008a2aec55d004515662ac80228abf157c011455b8c7a008a2abc557004515562ad8022844b149c112453d8a4e17920e3c527038d14de29e802288db149c4d2434f8bbe008a04ac5370045011629380448123149c2f4408f8a4e15a2043c527069d010e2aa80228083149c320403f812a104a00ac2511645004e2368910801b021c048808f001a2064525400d802a00340098041104600fc14882a1053e1f9c522884b18421e8a020c279008100fe3218043007e1b6a40cc0db002a2064020481d868e29f40dc481984f62a8a3d2c58f0bed1c9e2d7852480832074048872704fe18e4047804105d22ca2020c81d0082010c13b82af0e4e18e442786510c7a008c01f8a5b10320a8442582f1108e) (ReplayFast.packedGroup 6 0x24321b1c7d30e1e254a19bc30f00b2157419b40598852257c074894708ea016448643378fa61ca407488a3066e3074452862306c6111c430827d13150d8e21480e9128e0f041df83750696252c5e5878110160d8a452c0e9128e10a44af834f12c619142b485f291471f4c4a9872901d2251c214895f075a0ebc30d8625069e17844b186450be6248c499843b09f61c4638884f0911710a44af80e9128e2c1c486485d89921a0241bc34b08760db23e9c7d3126603a42ad88c104f609e443088f70ab22094193839904a2256a3e9c7d313ca03240df893e8e5310a44af80e9128e20dc394895b10ba1a344b186450baa17cc4058a1115de15a242ec8370e5210a447b8699107318e44ab48378852257c0748947121a1e6c3be8a150dd61754393472981d2251c344869512d2258a193c55311490426084895a81d31ca44a9842912be03a41e083c3106e150c1938b930f36285441c432781d210a4193895e907331844bc41098a9a28ac08447298e5220dc29f8520906f10a44af80e907820ef432187ef0f420c9c2694729877e0ef4187832d12661ca44b1891b065a24cc2a585de8e5303a4214895f07820f0c1de8645144e0c9e23e80df110503a6214895f07820f0c1de80e912ea1a3434a896312b619144c48958821310a44af83c3077a163c2a685f681d3042439489530852257c074853f131215442a1895b12660fcc19385db0c46145412684c91146258c61285d4864f0c9c1f98441021220e43118515048a130c41b832f06ed20e619383f3088204242f0883706ee0cbc2618830906f1104084805f06ce026444581631252124c27d432787e61104084885d06da0dd4193875f0bc2176c04c84c312511d7e31181c90a6d03a6084872912a610a44af80e9098a258c2ea8809129e274c47b829d158a228a074c0e912951c3e4c9870e81d310a4394895307860efc41b84fd0a5a1eec3db875f101617544b1896d07820efc21780e9107120de06d87d390c209ec492472982121ca44ad8989114a24cc2f488ab129625d441b842912be0f0c1de85970fa617da455c32d0852257c2628963153a23fa452c3c3077e0ef432187ef0fda1d343ae835f153e17da394c109114a1ca449948a588820cb42b086bd11161294494488b88c2108a394c56306a60f0c1df83bd01c2036c06781110e5206c40df85210a9614cc1878bc706bd04264458109114a22ac4c089951252122c27a84f10232158c58086150a3926564558af711152606455888b021222941f9832d0ac213c435e848b125122ae4a988ab130224cc4c9c54309fa1c6c4e687e50e55260621488ab12a6150c27e871b0f6e202c2ea89631116042445283f309e2008424589290bba1a041e48c04915710a44af888b02122294455855507e613c40108465091624a453985db0792186c340858112c6191461c85d4915724cc3878952914b0fb424984f08e1f1cac21487e5142a0d8e2ea89788213222c21483c1077e10e4221844112962184499834d1302254c084872b0fca1df450a842f0baa03a44b1870f118104262a883c1077e0ef445288ab0e8e1eec1b1875f021126061df83bd1302152c452874706c6158c023827d03b2262e12888f6930310a41e083bf0bbe258c2ea880f0ebe10bc07489249117222c4bac94f11ed222e4ad8989111626044b1488b8bbe256c4ba894b1312222c3e9c8a50fa5222e4ad842912be0f0c1de888b0bed26264c4854d12a526262a385e90aa624ca4bac95b0852257c4a788f70ad218dc2a3897512c52606214895f12eb0f041e183bd0c8a256650c888b8b2e20de14e88a2816713d405984f0852b0a542d386668e4f18dc4b14429906e10a413c863f118110a64ba837d06f60de4041808100fe222c4a384290a7e152c2a385431266256c5c7832d0e4d10a621482a111ee252c4ba88a50f362dc40bf8958911720dc1df83c1129610a45e5877d0f36285c4ac44299296222c2148837854223da214c97507820efc4a7894704fa100443084290f061df43ad87e515de256c4c0893307e6190c5b4844709e200842468189106d261e24a84f107e616bc12e488b9116258c15087cd91ee253c3e6498389fa150c288488b89821324342894b111624cc41b8982914b0f041df88a493071a141e083bf13061ed43dd8a7f0ebe2f2c21489470c5a110424a89a70cce108c5eb8952906f25d429f85470a86256c41b8515130b0fcc312498392ea0df41bd83790106020403f83c3077e1c6c29984fd03622e3c15088f704fa2794430488b92ea252c2a5888b15f526064ba837d06f60de4041808100fe22ac5da8b8e91170f043be89cd111625724bcc5df12c5248e1df83bd124525d615088f70ab6255a4b6c0db10c1253e06d894e92d3160c47b49598556220a4abc2791181253e13e8860927f0c54394493b8132091c2f086228de7111c0ca84fa8d5b192c37942158ca2085234ec65116dd18ce01d8b7c866b0e1c19a429588820a520c8c0890c6504560c881148d2f1a2c356451f8ac6147a266c4cd0d2d11262668448893f133424f44f9899a1a721fdc4cd07f5128626684a0804313e401044f389e6008227bc4f7004113d627a802089e313c401044fb89f600820c9c1930041065e0cb802083130624010418b8316008225fc4bf0041123e2478020891b1234010448b8916)) (q (ReplayFast.packedGroup 6 0x25ca05cc64b04b216742f582bf158a1ab43fb87170e3e285410a854f050a01241ce869d03c2171c2eb86230f921b7438181b9184602e407883d3095e1902460c27b1181239615d897111ba0a8447d48dd84f223062ad88c4915f1dcc47d43cb8316131c01042bb857621941e5827b140122ae13d88c49107094c1ec43cb92e60aec432896b0a86190c3f389d3110625ac10488a705422b144b842bb820a0aec49b80ff079625cc05a88fb1147159c1288c0887970aec49b80ff033609441e588fa8e7708742bf42bb81fe082415d8967114623ec128873b0ee60a44455843d032a0c04157896b0a8622bc27a8465161122be25384c514d625ca455c8a311f61dcc14888e10c9625ac2a18b27053e221a39dc73b114b203c46248a3958e1cee15d863f12cd0aee15d873b107121a624c86668e7721a439d888384fa23ea39dc96b04121cec453486992d6082445380b510d10aee4b58209114e0aec4b987cd10d323ec39dc3d30ee50aee39d82ba90c306b418d85168e7706c4462896b0a8603fc13c827b11f62194128877305220a7c47088870c962c9c0ca8301100e0f1a15dc96b0a860aea07fc0ff11c21cec462829113911cee07f88e112d6082414d829112e212744b7855b188e20e2086c0fb021a21a232dc2af05ee0bd408e80e513d209ba07fc96b01fe23ec3e68a62879709e450040ff92de0a8407f8970872b049409486ca869f09f4432420990c20a7447d8395041216041a783950796147e0e2855d13c50eb60b484f4872b0e544b782a7110e0a5c47083cb0c9609f44328885126e152c1d68b2710ca22141f6863912e602d43c2851e875b093453d80b510710e561538887052e23841e5864b041216042f58883072a09f443280d701921f640de81a90a4627941038339155e0eb41d3811b02322c9c27d464187e624da1e5c73b11890d3e011839484130a5c47082a912e2192c14e88fb0cb61ff45088209114625ba104c29711c20aa44b8864b053a23ec32d87fd14221fdc50a8209049a09f44328885126e0d3c4b982b50ce60f2c05a434f8ef20d3c32048a384f22314445caef0ab5220e2a68547004625aa104c20910c30aa44b848378d62156a104c29711c220dc2d9896f0e762314430829d11f608240ec817b005a1f6413e80c910c92186325865b0ffa28445778558906f1cec4628837107318e44b94837853a1f3447d480f84f621923f1c43b09e11f860c5819701311f4e59d86708f9b09f405a46e98b6a1ba23b9c2a112e11d662ac89e513f220923a9c3f306e91d161fc80208e870fe4277884a8e7709e414e88fa8e73159c4c247318a2a188a394c5a50b621f7a393c48d0932027238ec695032e062c49d471b8916269a387c7430f9d1bf614c88b680a71ce402946eb8926122c54144798ab622e202cc05908f11aa602c86a88d9f01645af458d80b21632365c0591381054e02c81528d9301645f546b780b21ada164c0590591061602c81848d8f01643a2423f80b208fa35cc05917490f5602c83d48d5f01645a746ab80b22882350c0590fc50e0602c83808cef016435045f380b21aaa077c05901dd175602c87588853016435743c380b21b3a1e0c0590d95021602c8084877f016436443bd80b21d4a1bdc0590d7108f602c823c863301643f0403780b200da102c3ed09f506be15f82f0813b227c00c801b00220e12036cb0b14de11dc187844707ea0dba00bc00f06a6103c412855915de1fb43ae87e713a627143f887130aa6067400b850901c62adc241806d172e1c7443d88790b06192c44a865b0b02148c1878a6f0c6e19da036c0590b0a2dac00986090eb21bf436385970d6a196c43c86290522105c43d8319047206bc10285ff013a01b21bcc483138a1cec54f841a80ab0c9c1e3824f05a20b5c02a81d9008e02ac05782a105f20a7c2908825061e108420f84fb0cf626fc1bc837b133223ac448837d8c962c9a1bdc3db06ca1d343f78aee86f322fc13d8148864f0f1c127853f0a96151c63c81d9128202bc345867b0c4505261278c7913ce0762084c083080218e4148865717662a2a074c5cf046617f2041c6390c6e231a040c15d08c501fe23a87730c85016603f808101060de41bd837d021203a4445853f0a862e3c637805881d30c9c47b829111ba0c9c47b83bf078203a44a3814912962f2c3bf89d308521bac4af432788520efc1e080e9128e05244a58bcb0f02202c2ea883912c505262148149098a258c2ea880913a61f3407489470852257c14886eb11b905262f98933029223dc1be807f01060de41bd808101d2251c08488af171e152c1e183bf077a0c9c4ad8ca304a206c45808533008e1cc43dd4149821203a44a385f31266152c04387290852257c13e864310c21f943f3843d166227344e984370e36189c08689ff09ea052444145f38c7e23042f9827911ed17ce21d872901d2251c214895f066e17cc1e382cd12c623742ea880913a61bae55d829f110517ce394863f11820d8c13d886086c710ec0308195023a0c0407d8076866f0fd40cb802082131f4c4a98109077a1f4c4a98337126615440748947062e0efc1af87470efa15a407488e4866f0cdc07489470852257c1e083c307e624343cd877d142a1bac6308726866f03a44a3842912be0cdc2ae83631266177c4b186450baa17cc40788370f42) (ReplayFast.packedGroup 6 0x1e6c3ce879f0efa28544e98a11085e318432c86430ada17b429483470e1e175a0c2c47d0c8a12bc2e584d30d5a1df450a8b55170210ac2178c61077e101c4858761030a14a41f2864307362c92356c7f7161d0d66356815706b11ab62e88805057e0ae44554359921a174440282bf05721ab41ac88d511da191423e85f5164e234c18a853f11d609ec47388c910ae03243868a4486b324342e88805057212bc14889070c8a11f45678b270fee200413483588d5b1ab447d490d900a0afc15c806e91ff09ec438406f91fe0a4403748ff975623521acc77d0f4210bc1ac84d290ff090c0c3484d837e0e3a2e8c805057e0ae442e45cb909a13520c2c5cb0ba221fc04684d308f60612472c4d309b205f424448af8912135242ec29b05422352402c279115e201442e8c2b054223da42ec27b115e10043b888e5082a11d423b885d112523de32286511155239613c88af054220162008157120e2ddc14d847711aa194440248d38aa62c1c58c48af84f209ec457880913a6234c472886512e2034c65348e581b62164438829110ae2b4446ec0df10a1234e15088d311f522be6248b15115622bc469c0db00f922ae483829111d921760698870909b029426948398d2a0654180480f81b6214235fc27b0c86214429f85511812220233bc29f10ed15f633b86be8a770fb419c43a78ad20d3218ac5511775093e03089448083093c0208acc849f242414f8909159626741488909112a093c14e880711de14ec4cd83a70d2a22d418a864b101e094462f857d12e51d0e34a87428afb093c02080e1019e1e540de81d10352018c04583f903e215ec2be480f8d2a094412785670ab60fcc39c86230af202442f7c093046914ee14e88b50d6a1ff4508888b049d0e9e1d3853b053a22d21d3c99b0c96093c56887fd000e28441d385ee900f18fc4bf45f58a962c9a2f7c9450bcf213c32143a784a2093c2b3855b164e150c4c88b7902f61e5431f80cf074d14ee127876509af1ff4508888a874f25cc4fb897e862b16042ce8b3d132107ae0cc808b03d5093e469804104f621ca020c041100e2512036c34309fa0c5c3f287e70fde1df44e68a7f0e9a20d457487150a5a275c20c835f02b2086426b85ef15e5010618a899101b625cc0208447087e25fc036854301a6190c44a87e708ee310a036c5f51059010603080d7062a036c020855f13e614ec1c6404181b625cc1d3897f101e018406b8315008a01044f9824f0192190c2b387950fce06f44e280d303a206a444a8207043a01b412b43a7901e0d4c06b83151322036c4b9892f109a18fc2b488d309fa179c4cd80d3112a20e442e8511063a0c840648795033a0e9c4ce848304f2198448487f70522273447786c70c96245242ec63f11a6291c3fe827912120a8414e8291133a22d435a88ee90730c544c8858f0b2629c44ce45e78c7e234c2f3819a9053159c1f98376901f0c544c88543101e06fc416480f862a26442a1838c8b57167c2c585aa900f036c4b9831513220c5c40387e7138a29fc407899d05520aac45a8895191a16042c9899b0da6119423b868f0ccd203e3f389d314fe036c4b983151322154418b8aed090622541538a391169201e18a872b13211b4e4e2841a8b5706ac365449d938a29fc5d0424b81de092a18ac31501b625ca18ac0c9081e16ac24e899d0da6266c18a80d70f2a32244a446d38b56103c06480d70f2a2094030819b129209444d8449d8b5612722f3c27904a2242218ac8d3062a23bc148891c862b032432585e7116a1b444a289e501a622542418afd037e0c543ca45e791a60a7448e45ab819220a42b289450ac6266c207800f01a6005c4ce829b05520a84484827911a606f42d5449d8192036c24e80d70f2a2f540308948893b234c1d3c2a11239093e064824f01f201dc06b810f155e1e52127c0c901ae1e5454d81bd07c2093c403438b81a2031c3ca434f892a199a111c375074e0dca104c5cd139a2f0c36985e70a6506e628a8620817306e410487b3093a23ec45380b912e225bc2cb82230a8e0e2c53140b98f6623ec1a787b311f6082405c8ac701920a6c06b87d9037a27942d5c1a90ff20e2419c85aa8ff329e40f881d10116024c113810f11bd1ece3b981b912de088c10488a7052223843fc86b48c831ecc42e80768bcb165c64e4223837202e440789370c8215642908023107207541b385370bbe15e411185e4907321940e288aa901f15642908353006a20920dcc1b9107223120dcc1b913911ab614888e0837302e40dc86ad12e6203c460c56304a20c0416c805505b607aa407c0b9107223142b18ca304a2203c1cc8187019206ec3ec48398d5a20e23bcc6450c862eec59387e508ca0fe450a8b8709ed1ca623284f68d5b1ab405c82a112e206e42b1851d0b0215bc3fe8a110ef202e433485630d5a094428e8729054206e4604888316f2219413d829f01c6031446283e1046a0c040c581630942118a356c0b9167a06e405c85810b5e25c42b787fd14221ab43bcc779126d1ab605c88fb0ac609e413e88c510ca035c064806112921f62320c315071a032415dc1bf0fb106e646088650172010c3ac80c9038a06fc3ec88c5073209e412888fa81730aec05c88dd11f503fe12382f510b902e610488a712d603fc15d88e511821574128855b0522231447080b90bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x25fc00688fd01b6160c4b340d981b218e44a240d9801a23d42c18a8881a314fc2a3854b0a86250449e80c70192035c3c440c7837a06a40bd821d0a2a093407c827705be2bd40f8407f9112328444a4073899613ca038cb3709f5003631f800c8073151c127400d801a156c0638071007203f408b811d022606f449c897b01b2111c2a3896700fe0a844be400d81a2156c06380710072044c0de81b10c7200341a9854b0c7e25ec06c8643049e1f9415789cd060201cc0e5824081b3032c06c87b881a301c431c8806818f003401c811304a209cc1804071807203f408b811d022606c400686390ab601c4087844303920bd40ec80f504ea031c4a2899b03862afa063c0f5022606f406380c91075031e0638275022e003401c855b0c72044c07e811d00e2043c22181c905ea076429f83e1055e10940d8874315f200c406882a3038601e444082a50ef2250a068c117001a00e42ad8639022603f408e8071021e110c0e482f503b2158c06382c71119031e07a800d0072156c31c811301fa045c08e8071021e110c0e482f507c206f40688145018e04543a1801c858f045c00680390ab618e408980fd023a01c4087844303920bd40ec853f07c20abc21287430ac61de457c898f00620a9403c82a3876a0b1a13ac117001a00e407e811d00e2110c3d940f5822e003401c855b0c72044c07e811d00e2043c22181c905ea076429f82af036203d4127897281eb00e407e8071021e045c006855b0c72044c08e844303920bd40ec853f07c2026c16582af037a06c41278945071623bc44a83430802190c07a87e50fce1df44e689c512ba29342998b6d073e05642e78b98849f173417886430c4e283a0e4c1b1060209440e582410392093c49e899104e3151c436424f83921ecc2a081c319521afa0e4c94112de070c4c64117822600e4006805b0392212a087c061088e0472038c55b01fa003401c863900e2043c030811d088a045c1808251133625bc0ab883e822f0abc1f082cb05ea0f6463c899b11d614fc3218b3b13b9043e21280fd0072043c08b83e100b6112408e411781fa044c01c800d0eea0c0446f81c908923032087c10f022503f608981c1001a03f2089c00d080e01dc17a8846821f18e42ad81bd022d03f607c82710eea0262038c639001a156c07e8407036206f403840fd8c72156c03b82f501f22a6c13b81b100e3151c32187e5105a12bc504403990fe044a006c63f00e2003431c897e801b003417d81c1030e01c401c82750c72093c08e403980e2156c00682fb0382061c0de81b106a6152c07a803901ca18e408e8b39039a1e540658973104a190c036899081eb0d0c2a587c515f501c617d8275001a0bec0e08187037a047459c806100e203243c4407185f607040c3800d023a016c1f0806101ea19a42ad81bd0a960a8c64c86430d2a1f94038884306de25ba07ac0f5001a0bec0e0818701fa09d408e40fd80c22c0a07ac6690ab6003417d81c1030e06f40d883530a9603d408e8b39039a18fc3dc89650196222441289670c861f9436c89cd12fa1a4403940f58ab6152c1a982fb0382061c0de81b1020a03d407c80fd021e01dc04c87b912ca076406c8035006222244b387f50c86185c3f287e7011e1df44e685cb0c5a198c29142fb85f6074402d83e1021e09da151cc990d2509066388824822f036431f870e80e725ec039897e801b0bfc0068447033618e415084cc80e72d1c4bb400d85f218fc17f855b001a103c224868d10721a4c0388941128a250c49c854715de19143f287e715fa08244e98483173e15bc151859080e318fc2ad884f0c861f943f3877d0a52274c038856f161e120c039897b0b2e3162039c77d0ab60d0c4218ae91122039454d80d1018e0072038c24112fe266c4978835068618242c280ef15d21e3c25d400d85f218fc17f855b001a04142f685d101ea03e408b81d103b206c40e081bd0a7e10bc047809916921a4430b8af90d5a190c03880730fca1f9c3be89cd13a618b43b0879b127a251456288a08f371c5464c89908ec32f8c4bf45d185f218fc17f855b0ec2112441c86930ba11d8631c82f9153618fc2ad844301b21c3e06586ac8d7f250449e8b4712891ab63dc878919321e522f6c2ff0bda046c0ec45ed85f218fc2ad85630d5a17b42e885230d26107c22445ed85fe17b2316c0e5133e250c1a186f10c5a10b2356c56305f20bfc2ad86630ba217b608b827503a1174631f863904ee13340d8844312e625c449b896f12ce191409382f08a5314a44cc45cb89062ada294c99d1286210c4be442f9072111c047440783a2044c02d884a877f14c431e439b8326062404c438789ee13d422383fc86df032c4e7435989ee13d41f9844a868f11041f984fa858f0e1c1f684f702d6132a00bc017058b09ec4284017802e09e443d401785420614449864504f221ec0ca80db01ae03243d18017088e018408e80e5058a27942b2806f037e302415f825105e22242162c185111a0b1435f8ad904a22242162c88d110e1f943f387ed0efa27143ae8ae914de0d0418789f310520dbc29f855f11220f342e687a4802f221c440801714aa223200bc881110e005c58f882484d309445804185900a0afc15c818500dd099642b829910a1061613d880504d209941ac85d1058a0b1c15f82b9115612bc322847d030a) (q (ReplayFast.packedGroup 6 0x100c365421b81ea09920fdc21b0ed504ae27e85510c861f9c53f8511060a167c2c5859d0a2e07ec0d581ad0fca273401e87ef0f421d343f8873301f20bcc13c827d07fe0d0c224812b0e021f1c1928445061211dc23785f30f1a085c29788e90d9219bc1ee88e4842f085c0db4325856a0ac40db83248257154432187e714fe13f428b85110b3a09e43f289cd0fde1d340d681ab04fa0ffc1a18449060a167c2c581f7007a1c7c077800b08de111432a826102560a2a237c46b0611112656180f511a1111661d835185360d421ffc36f12c21b0c38343058b3a16042a886430fde1d343f38a7f0fe21ccc07c84fd060a0c0c493892b0a2e0d7c0fd83ff08ca134409b829b05e6010415a88d687ff16744958309055621f2184c5510c861fbc3d08c6b0b1613f43f289cd007a1f9c53f87f10dee1ccc07c817f09b613541ff830506060c244798517043207ec179815b0cde2bca1ffc59f0b1613f42a8828306aa145c0ff8142850713f401e88f30a5a086428285d915e61f1c25680ee84af1944143854f0729050618b841b0ef61ddc37b89c71242275c0d681ab0b3e07fc1ca814080e70fcc29d404787fe240433186650536036c06780e110b21efc28e85230a7e0c3c20f832d11ea09ec45c855b0c7218fc48488fd06861114347890510860a0c0de8747008e06a40e8835f043a095c0588a79079a02241c98072888b2ed427c442f84ce190a203c27b10b10ffe155885d10f6036c06780e110b21efc1ff89050d0e1a3c2d1855b10b205e42a186430fca1fc450a86bb080e011c08580e515360abc31f89dd11f9101e0de89490c3207421ffc3ff0fca1f9c3f689cd14fe1d742a680130b26216413d88b9106e156c0d684fd0a222cbc2c985eb0cd217345ec84f90bf217dc11d8355072d0ffe42c827b111622e21fbc23b0d490efe2bc853686c316642fb42818b2617da059c2bf0501004e05988a706c2004c459404984b20afc328828716a601221b0c3610542226a1d1c4410e350e862b985708703293436542c780c20b1a059c0b3112e036c1d140438a42148c02185c286c302cc13c8896802702cc44b8013070211d464187e70c8609ec13c853f10a6226c1d083610ffa001c637841a874322b42a68551116229840cd88a0814f17e405385f687030e0445880130742120c2e586610fce1ff45778007161615a445443a18166225c43a80d307450e061c088b50742160c44d43a1870222d432280130166225c44e82510d2a0e8418082af05222e5c2b783ff0b96226424187f70ffa202412c839d00922a1c5dd871f000e171c200853f00961a7420d86230aea12e41f9878f11420c4407743a181660efc44b43818166225c1d08381077f06541d1c27b10a50e061d08251070222a4200868900260c041688b9718ae22621d0c0b30742225a1c0c0b3112e0e041d0c27911350e0634484c50166225c12886970fc209ec1808853078e10f41fc807086c30a440698899157621d2009c0130b1e22b41b088530b02008c0698aef10ea0b2e2e587e68027160445880130b122cf445640138742191445885810166225c44e827911362984009823f0522228444c8b9707fe2aec24187fd1776001c2a882cb0701004e059889707420d84429889d102e06144548c3100260b2c6458ab1077a0e0418783170642142c20287410a1a228435383450c8618f40d98c9a874302cc44b83a10746001c3fe827911360a4429a889887470e8423a836110a6227440b80130596322c5588b0b077a0e04187831706421434285840511521d0445086430d4e0d143f289cd077e02cc44b81b30ad10e8645a88b10d120d8442985810166225c13c889b14c20a440ca823f060222641e382590c960fe44e5862500e222b4359855d087a1f744544361816609ec44b42cb88fe0e82059c361054222cc148889901662e5c540840114bd02ce453836105da156c15082911166226432582cb0fca1f9c4e980b314c218fc37388a9115a0384067878b142606f445086390a3222d2059c2cb0fce274c1b088a7054222cc14888990c96003405983a311621b9c45680e1019e1e2c5098a9b155e18fc553808900c50e8e1b088a7054222cc148889905961f9c4e980df10ea2b44059800d05f30a940498a490c7e2a9a165c8a70ab6179c45086430a86284c45640b386c2229c06f887505ae0b2c1f088b5113202cc1b0864305f2213c45042f98a7e31e41f040b3855e19443f28a150cea129c33987e713a6026c44e881705420bdc17c88b30ade1974568856d08ca0e8c27b80b307f210e445888a916c22c6a0ebc1c50abe075a11fc6950e71029e053823e813f06c404f81c487b313f42e68bd90a220d542fb438b8872108a1b7c52d0a6208640db436191360d8445380db04fa214a1b0c89b0b0618e445a425d8922097217dc49108450b7e034806504b21aa2163c56503b10a9634a87e106010a8e1f082f9110506461fb8190850715241a1820906c109d654686b484e705e43728ace83af0b541f0807703ad09062b382408327130424684f6828f0144237857c80e3064c02d80b700e2051c27d42718e121752127c2710ab5090603084470ea501b6036872a839304a409186aa828b0a0c3158288822f192c18a40f58c7e03d2089ca5914a62bba07ac63901e903f63f38aee81f32bbc56b852a81eb) (ReplayFast.packedGroup 6 0x215c37882b50092121c095423d83a606f44d9405d90de21c432285bf000b21bc408885b000a21c432282830fca1f9c3f6805d142a274c3ae8b0f0ade160401185cd0a8e0bc45ac82bd099e08f42fe428395de09d2002c00510de05fc154829b0026215c11c833104eb156c52e426590e609e442a842f0536215c15a827910aa1f9450a89dd1459092e2d98012842717fc10985f682430fcc09042378fa6190a096c483053e223205fc185057e09643258b0f17761fdc400854b0aa61c7c50a87a10a9e0a14143869d07ae19cc10a81e10ea2175c1f187c90f8e1f442838a65085227ec0be812d017e1b5a118c4610041086e1f986f284331c8440486788407006c00880190619080613e886a83fb276400941f984fa219a0d1c9a90d55068631183ab137a0fea0c1c5970bf10606281857682b32d745624155832a1a34180413b87e61a2427841218736008202ec7ef0f421f9c4e987e5142a11a464a805c81f3096415f804a81ab11d432c40bb89fa0c5c18e86c681530a84449864b0e9e223203dc2bf04e9014627e855100f61ea4028407b89fa154454a834309fa15440d580a900f61e0c3a5827904fa0ffa054c343001213f42a887b50f76273453f874d0fca14441af841915de167c13e83e70d8a258203dc3430aa201ec48b841880f71c542a884fd035609e41a1852d043200f41b7812b0e0e0c1c55480d501090166432843910cd01462a888608013154407c86430fca1f9c3f789cd14fe1e840288303062600240bf8059046208dc13c807b015202ec1bf825b06aa0a0a05dc4fd0aa200f41bd870308521e64355858b0d6206ac0db87150a5e174c25e40a989fa154432187e5139a00f41bd870306260c0c3f787a10fce29fc26a84d908d60d54355836f0b1606ac358407b801205fc2a886430fde1e8403d846b16e901ee2a886430fe20024054827900b208c40bf805106260c0c3f787a10fce29fc37b87e5139a1c7c27e807b0a5a14bc1a1835509b6136423e81550176162c35881f5028a060205dc0ef0e0206dc0d581fd0d6101ee2a88643001202a402c823102fe014418983030fde1e843f389d30fca1c7c07c80bb00f60d0c1aa84d90966055412582790ae615d4144818080f703e42a886430fce274c02883030626016411880bb0fe20024054827d04f205fc18d8a7f0dee1f9450a89cd0efa1c7c27e850911e604ec2c586b1035601ec0908632827703bc38087c706de17640ce87c118ca02d409d80f5136504ee0ba88d081530bbc02c407b83f204ea02cc00902fe154432187f10e66014427e87e5139a00f43f787a101f20bcc0fd805911e61c54297835506ae0adc26c80a902b619bc13240598aa213f432187e5139a00240bf87f10e660bcc0fd827900a20c6c1898303007a1fbc3d087e713a61c4c02c850f035606dc3818709063201ec1bd806501520c9410183570baa15d4296407b80f60acc0ac818188920d440bac29b116d01662a884fd0c861f944e6800902fe1fc439982f303f609e40288313060600f43f787a10fce29fc38980f90d62162c23780ef0e021f1c10b81a10402019435586c902b623a426c83550a590026028831700b20ae42a886430fe21ccc02c8009046213f43f289cd03f60bcc0c087e713a616744db821b04f21bf443b400980b2014418b84fd0aa2190c3f289cd0fce274c53f83650a5e002438082b90b3a1eac13c81ab036d00262a8864300a21f944e684fd06ca14b41aa805906260c5c181803d0fde1e8400487030e12068c2ea825b02ea060c1bd425b860a136a0d1c6430fce274c60082b88013154432187ef0f4213f43f289cd007a01441818317062601641b2852d06aa0b94297831b034627ec12d86d7001209e40db42e58e7a0e8407786470c9a122426d84d302ea1adc172425b88ae114426941a38346096c0db43a188b2114c269436581f2154432187e713a6014418183130176016418b82b984f209f422242b78aa2190c3f787a1064a0dfc27e87e5139a00f41b28703056e2bcc337866d0572135426c845106aa27ec47981a306dd0ade2a886430fde1e843f289cd09fa12b415b84d509b2114c228835513f6068c47943658f921abc2ec432598d60f74182c44f09b10ade0ad82b709b20d541b7426588520b9205dc1f30a121674562805d1622092a02cc051060613f42a886430fca27343f389d314fe1df41a18add0176167413c86b100b206ac381836e8177154432187e5139a1c5427e83430a5a08643be8add00a20c6c1898317060600f43f787a10fce29fc05d823702b2067c358858b0be61754254878d0d6e22ba0acc6430fca27343be827902570d0c2968219007a0dbc31987070812021421680d582b2257205dc5510c861f944e6871509fa0d0c29682190efa2b74028831b06260c5c181803d0fde1e843f38a7f0fe21ccc07c80d50b161ac40d582790c6610241d080bb0859035607785f30baa1f1c3c686b70bb212241798c6b0d91014627e85510c861f944e6803d0fce29fc4e2877d0a2e14440d681ab0b3a162c2cf8305025605fc0c0805101de002c205826501aa0d0c56e426588ce104a06ac32514ba236406a82ab12e101460c0818302fe190c3f289cd007a1fbc3a687e7138a1b044b0805106860d94268827904ca1116184832581ea2374432430998762342132c413080a))) (q (q (ReplayFast.packedGroup 6 0x9ec08440a986320b14141815511220a84449840f052221e405486d111020b1c2238077099203b20aac68d0542224c0aa82d1078e0b5c43c819710ee192c1418259064e230444683070c8505560aa83198c7221da0aac25102aa0b12183c7e713a629fc3f2854309fa167428889fb0822197a182c27b10ed0c0e20f852085fb27440e142fb81ea231a179c27d10bd0a2e00d828a806b108401a8bd285df0c3c18b88f500c2111c41482ef11fa0aa400e8541063a0c8423284fd11e2208432187e50fce27344e284150d8e06cc31b8b4712110bbe00e854110c50b962dd8868855b123444f42a78a8615340f7801c853b101420a412f825e2c2a149c8b904fa215205dc32101750a2e00c8011049b09f43e1424981b626ca100c2011201081e1d783b3084507ce0f985c0808f07cc023407183e601c2021c1f3008507c60f987f880270a4c00941ef8a3e004a0f4c1f31681079e442801283cb1b6c00941e383e629e20edc1e70025072e103801280f307cc03c419d83e6170a0b6c1f30b8904e60f48012824f0924009407583e601d208fc1f303dd04360f981f081e707cc15640f18b52004a052c5b70025025e126801280cf0a9c009404f8aa20c5c5a1404b8c8a2cb200ec04b10de0074148890504f2233c31c899b0b06036c4b7404b803a09f41488904803b0b9403388cf001a21bc00e88eb05de22444938845012e250431c899b0ca20a8414e8a1d1332004c0ce81bd022214fc3218bbb0fca1fc43f38471090a1c7c50a86bb13a615bc600858d0ab606a4370870903b6029434e821500960a2c35581b7024e049409c804f01e6042a052c01d00ce233c04b82e5128218e450e82a11332266c475800d037a044429f86430fce274c2b7829d00260bbc44886511776249c238858d0e12156c3f289cd033a18bc1b7834314d1025e03388cf0c72266c172801d05420a7450989990026025c4c64067803a036c40f4055887a13d200ec303103e0b9402a896f11d60a844cc864b0192035c00e81bf0eb20e3447c82f280ab23ac181825904c625bc17282ef112201544cd8651057e019c23b880512f609ec43782a1133217d45678bbb12821fdc29f8061087e1c5c38f8a1503b20a1c56d865b00ee0bf408f84a702da1334086406783ca072c475830300aa266c15f865104b225bc17282ef1122249c42286931332120c55d87f710061ffc38b871f142a1bdc07c82870d3a08541ce867504f615d4092812909721e443c787930dba295c07783c301e2019c61181b30d4e078c18f85a10286029436a41e58606207c17281cb12f601540f2853f0a96250460482f506c5079617288eb13361944182896e839723ac02a899b0ca225bc172840105de22441508c45133101564b782e511d60bbc4488055054226643258b2715a214fc23687fd000e31bc52c405585f60c0c13182e505de01542a589410c6e09ec437819500c2043c2238c7f01da132408140ed832a1a3419b83c702aa13d44d7864080ab0bbc4cc82e50d1a0c0c02a80ed04f621bc0ca81550eea01dc32084c9071226bc1c340ed878e0bd40e8805b103d0156172829d002625bc1778891090623ac325866906060964131884503620c1c4c681e51282072c15783c705b2015404d81c7039a24c41bc87190f6a09bc32d843d12f62c2c1a186f101da1dc429985030e3e281457941cb85de2244241863712f6100413d8a8710de16040aa81cb0a39079617788910906159431b897b080207945434307890613f42ce865f0fee1ff44e689fb000e291c64686b1035606b437c430585420bce17782f311210c0e4b788cf11d60bbc44882fb13322a042008a6885f70a8417242f3902a2662172c2f312de24142c182e512090bce48280db04fa21ba177c0d310de0a7c13e890485cb266c31c83c4857b0984092840901821e1c21642b980420ade27a83a907f90a5e14b8012856b31d45a341ed837607b40d4408f83a2074c030808e855303d445c42a38c861f9c4e28b56851317342a3823685070a740094275891a130409d415f8d1e17742bf829b0552057c0f78b4b043a1a0426f8c8e84cb0cac1b5423d800a216203ec2a90025007e00f805d10e5007e00f807c83af1a143498873003e2162095c3f30aaa1c72080c2a303ad02861f681b880bb2bc4150827910b100a62ab8a28800b00a4438801f0cd209944358bb5000901262d385b5013900a63228657003e028413c805d10aa00a4024801280530934153823d10a214fc593401f814219a4176802910e21914095801304f2215400f8297056a038406789b30ab606f4178886f049a074c0e8856700c6022c04482e904ee18fc080412b805221c4024c0a104f22154024886b012f05642ad40499022216c07089b3142606f442f855b0c7e02b44338563012e21ba014c0a1092a00a4435805910de012414d88570ca20ad41788022809301240508495005221ac02c886f0b0216f40098239134e217c2a986430fda1d742fc85cd04e901260508495005221ac02c886f0882217c2a986430fca2854024827480b31a3c5c2402984ea150c32187e5142a00a4437804996b60a6c42b40298a86190c3f38a7f0fe21ccc3f28a15139a1df438f84fd0142125420782ed10b61a3c1a785810b4e16dc2da86b10a22004c04e802903560c3c17d80df0882016414d885110be) (ReplayFast.packedGroup 6 0x7c024868f091a199c2c082ab053601640088041170a020c05a80b9013a23f4064819b11ea1544052855d03b2074c02b884c814b13f455e409d897e10f4064846309ea0574099408183be078436540598d1e012424680590cce185427b84c30a2901663478049091a016428a816309e2185433340598092123427180810a29012600880410d1e0a84024834f00b101d6049819880b3004402082a1014a1a3c02c809d07da01d42ae862480eb004402082a10156016404e87270d1e1f3409d801f055601f41f680d704a6091403a80ff0772111c19e413b8542029408fc55b0b4503fe1f6871104090166052855d0d1e029402c85db111e187410e81cb0536047c058c3a70ed902ae05285af0c6902965da868f0162029424a8294814b1a3c05883f30022010415085eb0f9a1bbc07f801100821a3c05c87cd104223c404184fd0a8601f42b5866708ca21745bb80a511fa10ec347866708ca0fcc00880410e72159c28a861b0296171c263826500420d040b7852d0f7a1ed439286f7138a050c20a891100d60194034863104ae0b0435540a58ca2208447884fd08022c2c3b8877713f6271c130825f015604dc09480a481571004328831d064202ac02e4137904223c427e8543156a14440d685aa81ff159c31d40b180220104150868f016202743938ad481630044020868f0ad6169c1a780b90f9a23d403e866708ca02845bb40ab872a029625a845e8107238c48040598d1e0162037c4810749017618b831d06421a8202cc3f30aaa1c12028c285050e07740e44011854200440288499026d014603780590022070444f85df00ba18dc1988051014a193a028c7df00fa2ed4028405d802204da02cc011091a04da008c05900de1a3c2da801101fe227c2608987027613c447d88f5079a017405540118b6a16bc02c806f0d1e09f413c801f01620044260848d04ba0fc427880ab010602e2008c01b002200643b140b180de09d4052c01b00220064145830d0481020e1e6805d8c72020a02cc06f0d1e17ac02c84c5098213745c2805d0b6a029437788c30516111c221864f0dd201442ef405d80b2137409b40598d1e01641e683f309ce18e402e844307e202ac05c80838d1e2e142ef867b0cce020c2c083430162232c13c8900816313f42a2895480a301444a640ab8d021814333405d80ba168c31b805907da01bc145868f09ce13bc1ac81c115921814340816505560ab202cc06f0d1e016434086390bc605840558099016213ac1cd815d15aa118c14540b18d1e01bc27b819305c902ae02c868f0d02058403780ab09ee064c24d849900220a2c1298af900f201f2055c0590d1e1a0427580b10156199c30081d8855b0a6c067813282c3178c31c868f00de03fc45c84f7073609ec02e405980b20a6c31c89c280b31a3c02c80b9092a110c27b81610556066202cc2e300de0164156848d05cb126413c8a82855b1a3c2ef805904fa007c22383f105c62e1427b83c90cf6188404180a500a20a3613c88ca80b30b8c34785df00de22e402c890101fe13dc1e486370cf6188447e858104f6007c22388f502bf210413585ac81ff123424c889e80b301bc347805905ca0ab2037c68f0bba169c0e083370cce01bc273870b0c4203fc05c83510ace0fc417988f480df177434783370d02057c03783c682bf1a3c2d385dd066e1a042bf828d171a18e40e082e700420fcc05c835707e20d7445c85dd0d1e18e404185a70cce177c0e0807d02be232c028c31700a10d7613c83370d1e177434085a70afe0a345c6863905ce00841f9835707e2070405c86670936005c23285df0ad601f40af80a086af18e402e835584f60a4a19bc5a70bba0cda1a8c68f0b4e188439d856b081e177c340863901fe15fc333828d0396047c232849b001e005c5c580a104f205d446588bb10360502050c8f1104221740a0890081071a3c31b80a10d02020c47e83c7032e0fe412a84f70c42169c19841f983f223f2050c4c109921a3c31b8351118616d405043518b4e0cde09b85a70d1e132426f81b8810709e40414331891a1264461432b948222e206fc0df002d0c9e187859d130509ce1a187c484cb0db41ba8265183900de01b8272864b1f3c3b78b0b09710c7e12388388637034c5858477002d0c6623b85cb0f3a1f9c26d864306ba106a183c5df00810c1627e855a831b063400b426980b631fc219418f892e005a054c18f002d01be0cb8744802f005c443880f01520bb45bb889300de09a413d8877060a224426b86b4860b09ec43b80a905da2ddc449806f04d20c1444682c50ab50c160548251002e221c2b180cf01c205ec3d142c58b3a150c3964269972e02a210dc5130a2206b40d5869e815321ec00b80a9110d0706342834e82ab036c13e89b28153036c13e885080ff049c1634017815221dc03f85df0ad2225400b88888213194c3f940a98ab601fe03f887b0b06225413c831880ff0a84449807f0152152c2a3810911022244232847501db1a5410d40a98542224c05480ed193901fe428830501da0a8444980a90cd215bc3fe8a110c862bbc29f854b1122277c440825102020704152863f00fd03b615088930506167444685971122160459e40a98542224c44a80a908ea03b4428810985da01bc3258afd177622442a5854311022234030826881db225405482a11126)) (q (ReplayFast.packedGroup 6 0x71a058c48b0dd609ec4a8403581a20ecc008839305f21bb414f8b13083a034417c86ed04a21a542d28035016215ec07883b3031e033c03c8391066a06a40f6860f039a0a943f080b7004205ac04c434988ca0cfe572833d8dea241a145c01105150cee16082bd01310a2e145829e85f30ecc1c9801105f10c6619681de85f3036c58980d2806b08d401a86ec846b159c1f98695145d00d62238061006a20a2058c0d1046a02c2145c0db162508d61c983b3002208d2100c87103af09ec468418980ae0742058c0d70dd9020e0c484ed0e61010e068855d0086075c04186950c26054c2748049047a080403080350631020e0eb83930086157406883b30b02004418380830c2a0fcc0588201046a0e4414f80cf162508d614f80e1162508060588049047a03241cc839081071574008862304a2091428a8049047a0e6c041802102d2131c087811d069a08d2041c049047a1194221844701061f3448388f50aa22b920ebc307008600441d9816d01a20a0c06580830f9a075c48340cb89160a2c3754043876615742d2830704960344008820103b2074c0df80cb0d2a0124021802f0616006424581df0b06032442c40cb8aba074c0df81d90022188c1f98043005e0cd441280cb061508062d2824b01a20ecc12882450c260c1c024820105cb2a0c145c279113d080600884610916077c2c18859008604843c240d18ab6004406882f901560ecc2c082010b4a0a2c24582e503be057432280b518be2b82100c01101a20be4055858108ca08042a1804b02b90cd631181d907f2018a193c46515c90be60688251066a0be416a832701a20be417b83e107f21a5401081010c7e107422543378a960eea17cc25105f10cd634a829906020a94270833184fe0102002c27d00090a2e145889e81a3036c006846503be156c07a8425001a16040088045048203440ae832d8b06190c48387e70c8a30da194c695032a0a641f082d507f20084193c4610c7e0b6a18cc3f30aaa0dda189c27b10bd0c3613d886a860b178429c8a3101310b8e2b487b883b7167c23d806b06261b52053c55d0ea90216131854d0c861fb43ae8a1516c2273432888f1104217344968289168e056c0db87070e0618fc04288fd096a1b3c053823b0bf104e60de800f01b623d409c89050aa60a5c03e80ad11aa241c328874f0c8624043f2855910862b8209cc097037a003c06d863f035204e40ed81d100c602241718a9285e7190c3f389d305e6012406d885885e72404409815c85df10fc0224207840e0cea175c0dd019a1efa174c2d9013104d628a8c0481e704d407942e7826a127a071c13501c504ce09a84a080f304d403c4067826a04ca00bc067002d0b96247801681bb037400b42ab8556005a14fc29f002d0336066801685c719a417442e18cd20baa048c66901210b6e33484ca80831a0402042d98992010216bc68d00810b46170804085830b6c02042bd85b20102156c2d100810a6616b8040852b19f4020427f8bc6010213ac67b0081099e33f804084cb1a2c020425d8d06010212bc6370081094e17688f6847f039c15e4047881e011a11ac55d0ebd000e13e800282c711dc0b141118ca60442090c4470241040616b810080a70094029421d8b0e0cfa063c563018d080e128823e83e31dcc0ef41eb84962cf205ac5830169077e05a88fa83af22e447d81d7080e19142418b0f009e1fdc3fe88f5142a291c0ef88fd03d62c9c2a1856883d707ac48285690c8a30b456941eb887e018412081e710520c9c1a541df80c219140c28401088e24d43a7830f105224120ebc27b10b2034e06980168393059448341c18aca0ca20ccc8fd1042240447a89a100d9064e27e846505de1eb20b2c0110039050e342804080d304f40a180690729058e0bc814282c30a6400b415d8c72010205aca630f9a09f45638005016a00742b180d70192031c3ec40b5816a195c33482ed0bd61a6405c40b5816a238414d8970816b09f417680b90cd225c40ae84f9176a02d20aec97104fa02d413f80b903ae09e446280c901ae01f41c286630a4614740de81a90aca07c41c4833882a71a24020414f8746110419683f30ac22f9c35e8335040500de2628040804f191423a865d10021e843fb8a15029e1ff400388030dee1c7c5d18c4502f218c418c813d028608540a98027006d052e041896b0c8a0a7c00b87eb188904ee008898f0c8a04b454741118b161bea086c521061e322a07fc1bd022102ae5618906814b23144fb88c680ab12fc02a409d897e1f8a008c2a1002101d6317826104be01343534011813a004402cc63f009304141aa4011813a04141aa8049091a027408280ab094e02943478359170a004402080b90f9a23f415580830cce160402c855b0a8613f455e8074815702943478049091a2e14008804101721f3447e809d0556020c082805904f622e405583590ab61d9c03ac8f507e6159c2ad8349110601d2055c01100921a3c2468b8500820294041826700220124347848d170a01043338581014a020c05c87cd11fa130c02c839301561dfc22a80e5060a156c55e88f507e6159c44186230a4e237a055c9c5148608d447a40a5813a04143478049091a0aac14d807d00b2033c05283f3068e110427884c303d5029613e810504f622e41c980e1071e06f40d481d10b2a043204ec01f01b6) (ReplayFast.packedGroup 6 0xfc62d413b8b1e2b92049c093027505b600f887081bb0374126414b8fce29fc4e98a3882770b6409040bf83660692035c48100d60c441cf83d1000e0e9202dc16d1202016c150898e80b705b4480805b131a02fc09d87e713a60a0c3b2829e8277016c4c6864315de29dc2b480bf119625dc0c28306817f04ec3f380be827706640a5886b01b625ac241805b131a05b4480812d93a62fb414140bf80b626340b68901163a24f41418199029621ac06d896b0906016c4c68bed0ffa001c585897701ae03243cb865702da00cc480405b82da240414f816d1202052c43580bf0522239c00688cb04b20a0c0c382af00b619142f588a301b625ac0968abb02762eec3fb87fd0806268438f8a15000e03e410a867518da1a740f083250bad02c605884fa817f05b4480829f02da2404141847d00b605b4480814b10d60034465891f107a228c49e80bf0522239a0c3c05b029621ac0b68901123e20f40c3883905060a4414f88e708fa003446580bf114624f20c3c16d146d016e0b6890104a2016c0a5886b031e05b448082650522239c14f8ad110021e8423e830102de061c13f882f0081016e0a5886b031e05b4480829111ce0a7c56887fd14220cec12a805b0c8614fc0ec418f82da24040e2818f053d07160b6890104a220e20c7c16d120206541418265067609541fc8af9006201e41db83b50c42062613384f6829705b4480814b031e1a540c488cb14ee05b4480814b031e0b5c34a828315ce32720ccc16d053e240205ec5470179052e0c488cb02ba063c0b68901033214fc2ad846d134209440a58739088205ec01a88228333232c0b689010522239c14f8283123e0eec32184710fce274c35a856f131a16042c682510e721c2449e8199055e0bdc3bc83e0833305b448082510c861f9438f88cb0ab60a941068a490c7e03944bb8273068616e40db8bc30cde153a0c7c27b119605740b68901053e09ec4658c270fd10626082830c82db020c0ae828c82d305540de817b039606a20b3c1950d2a0082081c2d7032a016c19d830104a201dc12181cf05b2010440c851c81ef190c3f287ef0fda1c7c50a87a10eba1f045b0838307aa0f042cc858701dd03c64be8195010e00342238061021e03940818ae902d20d0427984f506e60f3416b855f0b9a0a040784033803a10f40ca8061021e15a407d80f700ee023c0dd809907ea045403c8033076a10c42794127879e076a08dc6cb072a195414340f1931e284c4b880f101ef01fc50985650bd60b1c4f2821f00ee061c0e085210a3a0c3c0ce829f05fe0e4c5898113088e0eb408740f180c2263c2b2833d12921f6a04ac943131e02544f280d190e2032e2ad81d6812b263c4a181bf01960252043c54701e221c404380d081e3154c4a1854d131e151c4f281bf019503462a3854d131e14fc2a989430bd60704290851d0156074c0ea812706ce0efc0ce40cb819200a43e5409590e2021e0e281d681071f34176827d00e7036c11e40718842318a009c695006a094400980150ac60e6403880730a4901c6210851a802701c40438011131e1ed404a87490e3200d410189430aa2003446881950d2a0944180829101b6020c47689710026096418b83cd014f0ec432d40878022263c3da8095006a080c0434095802200d4101894304a21a54273843d0c42029c4be85c7068628ea038c011131e00d4101894308ca27140388443087a25c416e897c80e300444c78035040601c4043c083012901c60ca869504a20c0401a820300e205ac0b387fa80e3004400681950d2a094418080350406004c26f83f9013208b411482270c3a06242ae8087086e03dc0d487ca80270c7c12381950d2a00d40108621006e08b404c82e100e2004a04ac1950d2a091c18080110162025419488d0816300d4010862108c20b6c1334095848e00d434a819506020fe404c822d0c3a0cec00882cd11da194412c822912fa0d342b188cd131e250c06d843512e1020e0ca869504a20c04008800d11a200d4101894302d60b041678167004223b459c83ed04b2194414580db01920e3c4b887fb119222f44be40578fc20af434a84e106621f8201ac3b30022034401a86010c0615e4303860503a60764115805702da0a0c37680cb0736034c08d82311625015e0ec801100ae1bb405887e1053e2c4c23080210a4200bc29083691049015e0ec819b00ae29b2021c22b0122025201ac0350086034400880f101061a54309815303360662041c011076600d4078818f0336020c141816d0ac6036c1cc8824810703c400883b3006a063c0cd804301a2020c0cc804108c20b920ccc3b30b02119406581df0b0623d42a5832c831f00441d9803501e2025c122861102da035c064852101b60c2c19c801b08c20482041c08300220ecc01a80f1031e025c12286110a2a18540b6816b01ae048401084431049063e00880d10b0211940c7853f067d063e02180f100220ecc01a819b010e03442c084650c46074c0ec84df07f2139c11480570132071c0b3801b086e122c0ef882513420c640cc82791372231c17e88ca810703c401a80d107661604232801109c20654041839b0a7e18442b380cb06320104114811903a103c601a804301a20ecc00886ed0d2a094407884ed0c46158c0b6828281e308d4128869500220c04141816d0ac6328c19a8229001e)))) (q (q (ReplayFast.packedGroup 6 0x271453f87a10eba14444d483f7017e086c19180530e6e042c39a86ff04f6030205fc0bb149d02de4788821015215342c9847715de20ac3f287e7035627344e2849d0176105201fc00901b20c1c00480dd0006003c02d8543007e241c034c59d095500fe0ae80dd001e002400e80db03be11dc42e805b11e2208400188b9016e095c47e803f0b3e162c03481ab035a07fc287839514a22aac09f4069803a016c007800301ba002441088f110ba036c0ef88b9016e095c47e803f0b16167c23b81150ee21dec37b80bf00d1045623b8b0a807f100412c84770a8613f43d6831d022a06ac18d87710ef6042401f411589fa150c3d68321063a096435887a70f5e04244fd89d50caa0a7408a40b78012217445c81df01ba003c12e805b0a8601842b388f11042000c0b780fb11fa045c32184770fce02dc4e2829c822f100412c847704ba150c27e80610ace1eb4187831d064204d41f5882b0356066c0ea860b0c2a06c433382e708c20c6c0208771055e1c5c38f810904de03ac08d40fb80c210fc08e80fb1061045605f86ca816f05f40b98477081e1f9c3f285810b3e162c33386d3061e143c190813507d60b9c22686ab0d9606d40d24009830e016c0078003022a0c1c00480b6822b09f408b811501ba000c007830700b602a427e854d0b2605fc23b8aef0e5e20ac3f287e70fde06ac0d689cd138a1e8401e81fb17220a741c184d50d4e056c1bd4115822a016c00780dd003a159c0bf806101b6077c18384770a86190c3f387ef0f42136c36983cd061e04d61bb82ef06e1045e0ae8a5c81bb0374069811584f2057414940dd81a6036642c827b031903360ae88d0800701f400140c186de039c1a2406d829a12c422a4057863a1272001c00304fa015c43880db00ae21c4001800f00b6077c00b847700da00740f38943062e1cac3f389c514a203d437a406d83be003c02b88710006016c2a686430fce271413c88d1063603d202bc003001e016c02b806d003a033406086ed10be159c0b440cd852e036c06f885708fa045a036c01d03be01b40c380c183ce02de06c89b880db11d40274057801e016c0c3806d01a5000e007805b120e015c001801d016e150c0f785a2816f0a5c46a837d002d000e483805b001e015c001854d05e5000e00781df0006005a02bc85900ae02a606d81de80db11f43244057920e11d402b801d00bf079c0e2405788ea192201fc6f700d1007e06680dc801f007c150800e806f00340ca826909ce137401840218182016a007c15d00b6007c00788d1007e050c47f82d7032a1dd4180822f04a201dc00e82d9016e15342c9804112fa171c01b80db088e25c427a802108ca0f3458587d50bf500de42489430572110c01b8970807f016c00f800f04ae0b5c19d8283053e0b04468819704f605b40878135128625c414a8031007e0fe400e403f92fa212401bc06d060d00c60cb811509ee00c41da8078801f0574007801f05ae016c02f801d04a200dc1528839060209fc04980a900ae010427184e50c420a0c0a5827b007e22fa0a5c05b10be00fe01f82070171017e00f805b05220a0c02f81950e9e192c5d9814984f6215a02fc05b0a9a003c00f82d7060208bc03b82d90082171c5158182801f016c00f82d70676065c14a81430b3a003c00e803707f20c9c27b400f80be050c00f833b057a0b0414c82ad05ae095c007805a82870a0c00f405f853e007a007c00f0e9e09ec5d9400f8b3a065c03b8143017204d442b814b06a611041fa805f001e05220a5c6d110bd04d60cb8134828715344814135888609a2072c6d1116d02de0ca830104a21dd421e83cb06c60ada049c27f0469003e27d80b703a2157c24981c7001e01e201bc543060d007e01b827d003e2acc13c8036803f036c12b80930022007402d854d026a00dc11c859303be09f400f814304f20bec56c87e50fe21f9c3f6877d0e661d742ff8171079a171c0a580e5088e008422d80408297057445f89c5148504d603e8093830e077c09a82570126057419e4093806e016c0ae815f003a054c04989b90aa20c5c0a5864282bf063c069410f979e043a09ac05b006e04d40ae8b16813f171c04f413583be057419e80d30906013c0c7801d03ce26e201bc15d006e1b8a060c54d003900de06d815d026a111c02d8037120e004400e854d0332164c0a181df11e2208445c80d310ba095c47e8401060e064c33381f30182039427884f507d20e6c44f857900820884114808e818313f420082590a9a164c3c3877f0f02271453f8757030219ac28886b10caa0c840d586cb072a03ac060413582ba04d2036c54d00d904d647a805b006e241c008801d0332164c0ef88b904ae057a01bc1df0332016c01b8153026a00720c6c15d117104d62a6859d1206034a01bc15d03be016c01b80d304ae063c482809387e609040228093060a04d201bc1df0332016c47a8551006e00fe24189a30c5200fa01bc1df11ea22e402d81990b3a00dc0afc8fd02be0c1a01bc18d11ea016c2a881990b3a195c01b843d069213d2072c40100c2111c2538bcb08560d04072810f09ca27aa0e6c7e7138a29fc64641998332072e03e89068333066406d81868333061c0cc890514c2016c0ef80170906066c0e2c04f11e9066602d81df002e063e2a6813a830f0574376413b890604ea01fc59d062e) (q (ReplayFast.packedGroup 6 0x16740018013001215bc0ac87fd1422190c13d85510ab622fa004c05b001e000c008800902b200fa008c011002609f408f40138012004c34a8027007a02e4023885f0006016c1e9800e807b00240098291004e215c02d800f00062b143fe8a47000e1674646885f058a00fa013c05b001e000c00980090d2a094414f8ac50fee2854148800d10720abc63685c7046a0284001805b001e2b143fb8a1515b631b43fe80070e3e19140048483009e236c45f825901f20a1c34e821503c204a419282c50bad004e001823d002602a4007800300b6167420787cd11ea154464e40138022000c007864500b6167400480d301b6111c120806103be1f341a58829090623f4187840104150046036800f803a00240088027001e09ec00940278012004400180830392009c01e8013020a09ec468863f009a062c3f08aa714910136004869504a20044001830107c20b5416983f90162013416d841d09ed0136001839303d202440dc404780121a54008800307e608d41018035088207a42bc834709e20cbc0c5838b05b5009e00480110026009c065403f8522094434a83f3025608d4101855b060200d42f084f702d60b82013c0090006020c0e48251053e004c008829111da1944495884900b613f42a1827b11a2009c4a1804d007e18fc1f0897d054a0d0c45e81c3041a08fc12f8632807f016c18b854309fa1a5404d808b0112065c1fc82a5055e011c288803f0b16129c3948140808f000c02d87a70f5e1c7c4ea86a90c62302a01fc05b0a8613f400186510a222ab42c0859f0b1606ac0fb81b9072a171c10c8144804f094408085ef0549004e0048003010607240b6801301b600f2009c0030012020c0e4816d0006004414888ed0ca2016c00988c90fb5004e008801301da250c14888ed001a234412c8027086a25f2013c01301da00444a183170aa21a5414888ed001a234412c82511072065421e805509f6081427a83cd07f22e242638099004e1e9c3d787170e9a029a013c9d70b022e32004c01d00d20024013805b000600fc613827b02b2156c2b488c6807f00fc02d800308fa191418a804700da2324124404784a221940cd8936807f000c0ef807300b6000c13e8c2700e900f605c869112e1009e013800900d2011c13d803f04f605e4001805b09fa150c32187e50fe21fbc3f689cd142a1bdc3d0803d18260a84495897111a20a44476891900ca015c4a1406581c209442b3817b019e1f2a023c0270012000c041806903be241c03288b910ba011c2ad882111e205e4001805b09fa150c32187e50fe21fbc3f68a150dee1e8448c8c130102015c47a40818006016c2a186430fde1e843f38a7f0fca285427e8651104205e41a985670c7e23f42578ba909b202342e383cd0c36160410d8261024a039c20486cc80cb09ec013c00903e2009c15080db10e1009e001800900e607c2004c0690006016c23b808102f21b7c09780090b3a1914567835b1532287c53a827b10060c7425986f702c604f4032802707ca183422e400980d2000c040800902f211dc09782a112fa036613d863f11a10206001805b0102055c0ac80d90ad2219a06cc0810006016c0ac81570012232406b80c905c502060048081054221c2040c00900d2094402d82a10dbe066c4a140098006103c3e6805b0012241c0ab807582b201662b488fc801301a40048003081e1f340bc8477025e016447e4009800608f4001840f0f9a01a442e8003081e1f3402d86df11ea159c03080090ad223f40c284788013000c328840f0f9a016c47888210dbe23d423b84fd0a86190c3f287e70fde1c7c5b28a7f00122e6c3d08137061e0c8409a8081079a03e45dc82a880d30a7c03480df03bd01b602d8159000501a6001805b00d216743228c910a860a7c069811480d30a7c00180830556241a02bcc99024e015c0018651142a1c7c02d83bd00ea27ec10a840d0d5604944f740578ba6044201fc2a1001f156c468400988e6167c02b400380120a0c0014009860e016c01f8009000601a400740538b26150c27e884910e224ac0bc805315de20ac1ed804d0fca1fbc3f681ab0e3e1e843ae812705222f3412d83f70bee17fc10988ed0b9207d41ca86ab02b60512034c543053e01a40ae88d104f601b2060c25113be2dfc0d0406d853e150c0348870801706043db8a4c8013016c2a1803f0006003c005801d0b26002458e83db0fca1fb44e6875d0bfe08bc04781b10e2a0a7c034825712f90026007805b0a8600fc004894300d20a7c001400b8006016c2a1803f0012003c132829f052201b40348849125623b400580a181b602e2036c0691285002e23b80c10b160502004c35300b6000c007800d053e002400e8541007e002c03480db12e1002e2a0859309fa11dc577882b00d21f943f387ef035606b4424892b11a21df44e689c5093a1e844d5829d063a0e0c005873f0782128c03684ad068a0e0201fc2a1000500264518003801203640078009007e23d402d855101ba000c0348907060e02a4004803f11ea0374001800f00b611dc060858b014103064eb87af13aa28f201fc00901ba000c007805b018200fa08ac55b0dd9030605b8306817f11dc32187e7138a1274187863d161623f205bc35311e2208402980b710b1014e27e854d0b2605e4577882b0fca1fc43f387ef0fda06ac0d689cd0d76) (ReplayFast.packedGroup 6 0x640ae8a2508c501664198002807f00fc06c8870807f18fc03a8291001e0a7c017886510ae025c55d402f801e229413d88b701622e8a014cc350005009e2a385e48027004c101402388ee0a8c07b400989762ba2001c55b060e000c038830f00461604047800900b20a840ef81650b060cac47888210556217412c82bf005223d42a980268053000c150807100521bb41c680c90129007e00f82ea80070c1c02c8009007e02dc04088d112562124004897100e6013418780230b020a4401788ed0506007412c82bf0006021c013c6430fca284438f82df004d0206004829f016d00fe011858100b2002432280bb007e231424186590ffa001c2b480a4807f002405a827b007e08f404081bf169900fe32280230b0202fc24186590ffa284413d8073009a0ebc141802f003a067458e803f008f011c189403f80e601341878009005215a401f8081019206fc1c8403f90ce100449a402f80e60134004803f04a20194017806e817f01cc00481df0172229417f808101920e6415d40bb853e034c37640b1861e013202cc3070162002402c40b1854202c202cc1df0b0622e40c28058816f02d448340b1816201cc0048081019206fc02680d7061502c601185810012229410080730c8a035404bc7fd000e025a056c0e5117d02a6185804c814f004400e4095837e0c2a010c0e1019e0082000c1030001000e001809481432b8c000409f894a000204cc14f0001025e0868000802b0054000407f80fe0002047c1e5000102360f5800081170704000402980520002044c0c700010216163800081072bdc00040818eb2000203aca13000101ce2ac80008047008c00040718d460002037cb01000101b6651800080d3209c0004065904a000202fc9db000101765c1800080b72de40004057976a000202ac5230001014e0018a06809f2794000404d8a420002023c9fd000100f62b08000807716c400040338a3a0002015c1fd0001004e12580008023158c000400f8aca0002004c00901b600042f480010ab21c3405681bf0491002608280010ab21c3429085e9015a0ccc18181bf00e2208a001c50900030004041800280030004004800e8003036c0048001001f00440ef4001801e004400081cb0026000c015800100b6191407080cf164e1d3c3df853f14c205ea007c0110dd90026207800900061914207801300b6303c0074013802600ae000801680270044015801303be000c3e6800100b600cc00e81c90906017a019c01303be016c00187cd0002153409d81ca8057004c00187cd0002072c00981df00061f34000805b09061bb40c7804f054e007453088f50c86012c1f985670fca160430f81d3139a027a009c0030026016c34d80030022000404181ca8027036c00886ed0006004411e827d003a004c008802b0c7e098c2b3844107e6000404b88f111fa07bc001864500b613f42a180450c860db43f287e7061e273450a8a7f155a14442c085890b36187c2e38c6d0a5e19c40cf84b504e2085a015c0110dda0044001823d04fa000406780e1000604e43df402182aa1efa009c003010600440e4400f801e00460008282801f002400e800100061f34007823d08ea191402d827b11720a9c5dd400f88ea000402f805a8013000c3e680010506072c000c00100b6002434d80028003000400485eb0042004c007864300220342009c001009a036c0f8400f8542000400485eb0042190c008855b00b600242f580210002164c00786ec80231fb43ae87e714fe1f944e68009000617ac010805b0b260f62007c0a9039a190a000c0010076003c468855b0026016c27e8003001217342f580210b262b643f287e70fda20ac4e68a7f0eba06ac5a385110bf217dc63b81b7063a08ec3b440018076003c000897101b6011a000c00f1286000401d80090bd6008402d8047081e164c2f5819501a6111c03080d718fe1f6c019897d0c861f943f387ed0efa271453f875d182a2c2c187846501e1003e15080018006020c00088b90012016c56c87e50fce29fc2ad80030106241c004805b0b2630bc0d5808510b9000613186ed0152000c041890710ba0afc12c865111ea018401d844701a6208447880090bd6008402d840f001e157c2b488fd01ae10044f9864306821f943f887e70e3e1df450a8011021227142808287042a0b7c5e580eb0cd604a41ca8b1b00ba06b4000802a8077000c041800900b600ec01e890711a2156c0068053053d00f61508003010600242f5802100b6164c478882111ea015411e86430fca1fbc3f6871f142a1e843ae83f716ee21740bc87c1007a2d8460981a280ab164c06d81df16ee02dc05f403b80aa015c47f8003030a25f42b48291007623b202bc2a100ab000c0c280830012016c48388f511fa2ddc05b8568809b002402d8593039a1caa009c00300b600242f580210c861fb43ae87e714fe164c2e684fd105617e400985f6808f09ec0b6403d8012000c02d84ff043900ee00180090b9a17ac010805b0b26194415f82b516a206c4117808e804f1944391828503c2077414381230252202c3eb83df0bfe08ec0378050801f016c0048003057e0ad401d800e802714440d6823b072d004638b871f0efa308c07c854f085a077440e400f80b600242a084fd04b2000c3288593125a0ad43d88809101a06cc3ab875b0175002600e805b001e))) (q (q (ReplayFast.packedGroup 6 0xf240b5800d0c8a0014028803f0045002e02982570045000603e8001001a05740008279011a00740108017052e017c02a88b68003023400e8021002e0a5c000805500290026004800a800300040e5400581f6001202fc0010679017600080f280b7034c002405584da002a029c00b06360012028c1210009013e07a8004809702240024049810a0012023c0c90009000e1788002808b285c005404381ae0012003c00700c901060c08002807f2fa4005403d96ce002a01dcb6d001500e61cf800a806f00043df403595de000a018ca6f001500be0278004805b105c005402b88ee002a013c4010015009600088f08047000447e40218a8e000a00fc34300050066241800a802b000446a4013800222e2008c00111e9003600380b48017001c00081de800f036c002c0010dda0574000823d04fa00040018005120a151c2e6882111e208f4005800d0022077c0038aef01561f943f887e70fda284450a86bb138a1d740098049053623543288b6d16c224b4161818116b21aac077823b02ee1e3c01185fd0972028c1048427021500460018001047a00144828547009201d447a863f10da23f2006c001047a09f40008005120a002c11e800d03be004403e80aa8023000c1658aee801b0004024807502720082005c001047a09f40008005003a005c11e80df03be001c15580aa800f000400185470c861f9c4e987e5142a20842e68645003202f401d8c6d0d6a08dc017823b096e09ec16440058002001c00285eb001a0724322823d03be004462280490802002a008c001010617ac053823d0056012400f8161037a05ec0f181a8801b0004006805701550036000800703be08f40248107001718fc0fc40078002001c04c85eb047a029c02480ff0041001e000823d04fa00040038057120d001e000823d04fa000406f847d007a01d447a400180020034000815d0006004400080070542250c2a5800b13320054436897c8017002c0164011800200340128027003a0044013800b0d2a0072016c6950021002e005802582ba0002005c00b001a0002008c007010601b4128801100de010c0168623015e018a005c00b00060004150804b002a32644be40158c7e0002005c00700020a7c23e803d10be309c581400180020a84468804500a50006001804700a600d400a800100820bd40e8822504ea000c020829f05ae0a8406d825705060b0419d8037013603241488067055e23b401f8547009625f41a1800b017210044958849020a0a540188463079a0fbc5c4857f0b0201ac01c87470ee22f741af8b0b004a051a01cc2590e3e00e431380508083000c06d82d7032a00fc2f58007060201dc12182d90082206429e80550712318a029c03505ae005406d80b9053e0a0c01f848300b1011e00a804505420a0c01f829f0522001c4a1884911da000c1ed854701b607c423b86430fce1fbc3f68a11138a1e843ae81810706134c26d80e902a21ae2022c015007e0a7c23e80590505005600a805b008a00560018007008e22fc2a58657006a19dc14888b717662c9c14186d1002a233a023c05300062bbc3f389d300ba011c13d829110ad017602e86b50505014e01a801d00a600561328007014e0944037801502320c0200ac2f70029014e001801d00a6152c32187e5139a000c01a8265000e0a7c05380c10c4e2c9a029c007062500d6029803500be000c176806101662172030c0030522094c0d788ec80bf00d402d405d800e0a4446d4053807e00d4029805b85422342029c0350089012e00389ba808b0a8447f4035806a0a4401f8007008a02b4141404580060a4401f80070506314c03d87fd121e236a01ac035000e011445f8291116e011e3688282808b000c1488645035e052201ac035000e007434a80a7010601b4128806f008600b419a403f800e029c06b80db00c900d614f847d006a00f619b8002806b001c45f8007006a014c0234035853e001c14888db00522a94404400980122f2a00ac25105ae0cec1fc80150c4600d40c4403b8006165c32280bd05e20a2402582330476056c22784290be100e600183430efa2734216826b0de100be001820f042200e200cc0030a8e19142cb8c9080272dcc1b040078542000c00c801304ae011400382d7032a111c006800f00c20214087822305ea0b640198c4f0081004e001801300320a44476865100ea00bc00e800d035e2342017c0030032004c003802f0076011200cc019002621c413d80cc807700f434a83f308760f2c1238625006a027403440198006004c03a8971053e001c00782910032007447685cd0a8e194432182f10fca1f9c15782bf139a2714468805f122606c413b80a10186038a017c007088e0a7c07683f3007a2bfc0b384611625004e03a802f0006001c16b80b9002603f414f84830259004e001801d04ae01140038203006a004a017c02f003a009e0018027050500be00380198006020c036823504560242009c00707e6004c16b829f0126080c02e87e1007601e427b819105d1001e0018019000e01d44b8829f001e228c00e804d061e044a00cc29f08fa001c451807f00b20072003c29f003221c40bc803f12fa01d44b884771616001c3cf827b11a2282c0ae4019807e01d4148801910ca219c560885680330a7c03a8133052211f40bc802f0506016400e808304a2027c02d80e3018a) (ReplayFast.packedGroup 3 0xb401d8039061e03bc026878f001e002400f89b8800f0014001827902ea195c18488bb1036000402b801d004200ac0bf80350e5e1f9c3f78a1105660ac44e287a100820e0c02289a9007a1aaa001c003000e0014155885d004a015c00e80210002095c01180270c861f943f38a110efa27140208031007200ec18780ef009a1e3c0078009003e0042001c00510ba004c02b801d057e19440014007800a21740098057003a008432187e50fce28544e2802900150016000805f000a016c00c8058800b017c0238001003a029c041804300b6001c019804d005e012404586130616069c0dd851500360174098828f05a2)) (q (ReplayFast.packedGroup 1 0x2001c0010086007402380a7009602a2000c001000a195c02b801d0006003413c88bb061205d40038257118e009c01a87e50fce28443be89c50082) (ReplayFast.packedGroup 0 0x4001800d02b9000e0008043008e013c01b81bd005e00440ae8003049e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483658 : (runProg 6 (evenMask 217) (s2483658,get4 s2483658 0) p2483658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h30 h44 h58 h59 h60 h64 h82 h84 h90 h92 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u94 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u92 92) u122 122)
  have u74 := (R (R (R u90 (R (R Z1338 u82 82) u89 89) 90) u92 92) u122 122)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s2483658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1097 u30 30),(R u57 Z2067 57),Z2886⟩,⟨⟨(R u7 Z315 7),Z3968,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1461,Z2347,(R Z3261 u125 125)⟩,⟨⟨Z541,Z4073,Z541,Z541⟩,(R Z1657 u92 92),(R u57 Z2497 57),Z3500⟩,⟨⟨Z777,Z4147,Z777,Z777⟩,(R u37 (R Z1888 u5 5) 37),Z2753,Z3719⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3909,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1163 71),(R u74 Z2161 74),Z2909⟩,⟨⟨(R u7 Z340 7),Z4005,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u94 (R u90 Z1539 90) 94),Z2378,Z3318⟩,⟨⟨Z600,Z4092,Z600,Z600⟩,Z1732,(R (R (R Z2591 u82 82) u113 113) u122 122),Z3591⟩,⟨(R u1 Z823 1),(R u37 Z1911 37),Z2773,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3929,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1209 84),Z2260,(R (R u123 Z3050 123) u124 124)⟩,⟨⟨(R Z410 u10 10),Z4039,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1568,Z2411,Z3352⟩,⟨⟨(R (R Z677 u10 10) u30 30),Z4110,(R (R Z677 u10 10) u30 30),(R (R Z677 u10 10) u30 30)⟩,Z1765,Z2648,Z3645⟩,⟨(R u84 Z948 84),(R u37 (R u7 Z1973 7) 37),Z2802,Z3805⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3949,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u57 Z1254 57),(R u101 Z2304 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4056,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1595,Z2465,Z3430⟩,⟨⟨(R u71 Z739 71),Z4129,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1842 u44 44),Z2685,Z3689⟩,⟨Z1032,Z2031,Z2839,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u94 Z1117 94),(R u57 Z2080 57),Z2894⟩,⟨⟨(R u71 Z320 71),Z3972,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1471 u30 30),Z2354,Z3298⟩,⟨⟨(R u28 Z554 28),Z4078,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u37 (R u1 Z1678 1) 37),Z2541,Z3506⟩,⟨⟨Z791,Z4152,Z791,Z791⟩,(R u101 Z1892 101),Z2758,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3916,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1172 71),(R (R Z2191 u44 44) u59 59),(R u57 Z2924 57)⟩,⟨⟨Z360,Z4009,Z360,Z360⟩,(R u94 (R u90 Z1544 90) 94),Z2383,Z3322⟩,⟨⟨Z609,Z4096,Z609,Z609⟩,Z1750,Z2600,Z3613⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),(R u101 Z1933 101),Z2783,Z3776⟩⟩,⟨⟨⟨Z152,Z3935,Z152,Z152⟩,(R u84 Z1219 84),(R Z2270 u124 124),(R u57 Z3111 57)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4043,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1574,Z2418,Z3382⟩,⟨⟨(R u94 (R u74 Z697 74) 94),Z4115,(R u94 (R u74 Z697 74) 94),(R u94 (R u74 Z697 74) 94)⟩,Z1791,Z2653,Z3653⟩,⟨(R u84 Z1002 84),(R u101 (R u71 Z1999 71) 101),Z2807,Z3821⟩⟩,⟨⟨⟨Z264,Z3953,Z264,Z264⟩,(R u28 Z1347 28),Z2332,Z3211⟩,⟨⟨Z503,Z4060,Z503,Z503⟩,Z1603,Z2473,Z3443⟩,⟨⟨(R u71 Z749 71),Z4133,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1859,(R Z2694 u124 124),Z3694⟩,⟨Z1054,Z2048,Z2858,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3895,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1137 7),Z2122,Z2898⟩,⟨⟨(R u71 Z328 71),Z3976,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u94 (R u90 Z1527 90) 94),Z2361,Z3305⟩,⟨⟨(R u74 Z576 74),Z4084,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1723,(R Z2562 u58 58),Z3531⟩,⟨⟨Z801,Z4157,Z801,Z801⟩,(R u101 Z1899 101),Z2765,Z3753⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3921,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1184,Z2203,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z368 71),Z4013,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1555,Z2389,Z3331⟩,⟨⟨Z641,Z4102,Z641,Z641⟩,Z1754,(R Z2618 u59 59),Z3618⟩,⟨Z917,(R u101 Z1938 101),Z2791,Z3783⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3939,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1226 84),(R u37 Z2281 37),(R u57 Z3118 57)⟩,⟨⟨(R u74 Z477 74),Z4048,(R u74 Z477 74),(R u74 Z477 74)⟩,Z1583,Z2450,Z3388⟩,⟨⟨(R u7 Z714 7),Z4119,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1817,(R u60 Z2661 60),Z3663⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u92 92),Z2023,Z2815,Z3825⟩⟩,⟨⟨⟨Z284,Z3958,Z284,Z284⟩,Z1384,Z2339,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z515,Z4065,Z515,Z515⟩,(R u28 Z1612 28),Z2482,Z3454⟩,⟨⟨Z761,Z4138,Z761,Z761⟩,Z1867,(R u37 Z2712 37),Z3707⟩,⟨(R Z1073 u69 69),Z2053,Z2863,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3902,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1148 7),(R (R Z2142 u10 10) u58 58),Z2903⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4001,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u94 (R u90 Z1532 90) 94),Z2369,(R Z3312 u124 124)⟩,⟨⟨(R u74 Z583 74),Z4088,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1727,(R Z2567 u58 58),Z3574⟩,⟨⟨Z805,Z4163,Z805,Z805⟩,(R u37 Z1907 37),Z2769,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3925,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1197,Z2250,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u1 Z398 1),Z4035,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1560,Z2404,Z3338⟩,⟨⟨Z656,Z4106,Z656,Z656⟩,Z1760,Z2639,Z3633⟩,⟨(R Z940 u20 20),Z1957,Z2795,Z3789⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3945,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u57 Z1248 57),(R u37 Z2290 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u74 Z481 74),Z4052,(R u74 Z481 74),(R u74 Z481 74)⟩,Z1588,(R (R Z2460 u44 44) u64 64),Z3410⟩,⟨⟨(R u7 Z723 7),Z4123,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1824,(R u84 Z2677 84),Z3670⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u92 92),Z2027,Z2830,Z3829⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3964,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u60 (R u28 Z1401 28) 60),Z2343,(R Z3237 u59 59)⟩,⟨⟨Z525,Z4069,Z525,Z525⟩,(R u94 Z1636 94),Z2486,Z3469⟩,⟨⟨Z771,Z4142,Z771,Z771⟩,(R u37 Z1873 37),(R u101 Z2729 101),Z3713⟩,⟨Z1088,Z2057,(R Z2881 u64 64),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1100 u30 30),(R u57 Z2070 57),Z2887⟩,⟨⟨(R u7 Z316 7),Z3969,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1468 u30 30),Z2348,Z3292⟩,⟨⟨Z545,Z4074,Z545,Z545⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2499 57),Z3501⟩,⟨⟨Z778,Z4148,Z778,Z778⟩,(R u101 Z1889 101),Z2754,Z3721⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3910,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1165 71),(R (R Z2164 u105 105) u122 122),Z2910⟩,⟨⟨(R u7 Z341 7),Z4006,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u94 Z1540 94),Z2380,Z3319⟩,⟨⟨Z602,Z4093,Z602,Z602⟩,Z1734,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3593⟩,⟨(R u1 Z825 1),(R u37 Z1913 37),Z2776,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3930,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1213 84),Z2262,(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4040,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1569,Z2412,Z3357⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z4112,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,Z1773,(R u60 Z2649 60),Z3649⟩,⟨(R u84 Z950 84),(R u37 (R u7 Z1974 7) 37),Z2803,Z3806⟩⟩,⟨⟨⟨Z189,Z3950,Z189,Z189⟩,Z1341,(R (R Z2325 u105 105) u125 125),(R u94 Z3199 94)⟩,⟨⟨(R u74 Z488 74),Z4057,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1597,Z2468,Z3433⟩,⟨⟨(R u71 Z740 71),Z4130,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1843 u44 44),(R u84 Z2686 84),Z3690⟩,⟨(R Z1046 u5 5),Z2033,Z2841,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1125 u82 82),(R u57 Z2083 57),Z2895⟩,⟨⟨(R u71 Z321 71),Z3973,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1472 u30 30),Z2356,Z3299⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z4079,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,(R u101 (R u65 Z1692 65) 101),Z2547,Z3519⟩,⟨⟨Z794,Z4153,Z794,Z794⟩,(R u101 Z1895 101),Z2760,Z3743⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3918,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u71 Z1174 71),(R (R Z2193 u44 44) u59 59),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z365 71),Z4010,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u94 (R u90 Z1545 90) 94),Z2385,Z3324⟩,⟨⟨Z618,Z4099,Z618,Z618⟩,Z1751,Z2601,Z3614⟩,⟨Z871,(R u101 Z1934 101),Z2784,Z3778⟩⟩,⟨⟨⟨Z154,Z3936,Z154,Z154⟩,(R u84 Z1220 84),(R Z2273 u124 124),(R u57 Z3112 57)⟩,⟨⟨(R u74 Z470 74),Z4044,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1580,Z2434,Z3384⟩,⟨⟨Z705,Z4116,Z705,Z705⟩,Z1799,(R u60 Z2655 60),Z3656⟩,⟨(R u84 Z1003 84),(R u101 (R u71 Z2000 71) 101),Z2808,Z3822⟩⟩,⟨⟨⟨Z267,Z3954,Z267,Z267⟩,(R u28 Z1349 28),Z2333,Z3225⟩,⟨⟨Z509,Z4061,Z509,Z509⟩,Z1605,Z2474,Z3446⟩,⟨⟨(R u71 Z751 71),Z4134,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1861,Z2700,Z3696⟩,⟨Z1060,Z2049,Z2859,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3896,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1139 7),(R (R Z2138 u44 44) u58 58),Z2900⟩,⟨⟨(R u71 Z330 71),Z3978,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u94 Z1528 94),Z2366,Z3306⟩,⟨⟨Z577,Z4085,Z577,Z577⟩,Z1724,(R Z2563 u58 58),Z3534⟩,⟨⟨Z802,Z4158,Z802,Z802⟩,(R u101 Z1901 101),Z2766,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3922,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1186,Z2214,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z369 71),Z4015,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1556,Z2392,Z3333⟩,⟨⟨(R Z646 u69 69),Z4103,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1755,(R Z2619 u59 59),Z3619⟩,⟨Z932,(R u101 Z1939 101),Z2792,Z3784⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3941,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1227 84),(R u37 Z2284 37),(R u57 Z3123 57)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4049,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1584,(R (R Z2456 u44 44) u64 64),Z3390⟩,⟨⟨(R u7 Z716 7),Z4120,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1818,(R u60 Z2664 60),Z3665⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u92 92),Z2024,Z2817,Z3826⟩⟩,⟨⟨⟨Z285,Z3959,Z285,Z285⟩,(R u123 Z1385 123),Z2340,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z519,Z4066,Z519,Z519⟩,(R (R Z1630 u30 30) u64 64),Z2483,Z3455⟩,⟨⟨Z762,Z4139,Z762,Z762⟩,Z1868,(R u37 Z2714 37),Z3708⟩,⟨Z1076,Z2054,Z2865,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3905,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1149 7),(R (R (R Z2143 u10 10) u44 44) u58 58),Z2906⟩,⟨⟨Z334,Z4002,Z334,Z334⟩,(R u94 (R u90 Z1533 90) 94),Z2371,(R Z3313 u124 124)⟩,⟨⟨(R u74 Z587 74),Z4089,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1728,(R (R Z2588 u113 113) u122 122),Z3575⟩,⟨⟨Z808,Z4164,Z808,Z808⟩,(R u37 Z1908 37),Z2770,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3926,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1198,Z2254,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u1 Z401 1),Z4036,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1562,Z2406,Z3339⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z4107,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,Z1761,(R u123 Z2640 123),Z3635⟩,⟨(R u84 Z944 84),Z1958,Z2796,Z3791⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3946,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u57 Z1250 57),(R u37 Z2291 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4053,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1589,(R (R Z2461 u44 44) u64 64),Z3424⟩,⟨⟨(R u7 Z725 7),Z4124,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1825,Z2679,Z3674⟩,⟨Z1023,Z2028,Z2833,Z3830⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3965,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u60 (R u28 Z1404 28) 60),Z2344,(R u123 Z3255 123)⟩,⟨⟨Z526,Z4070,Z526,Z526⟩,Z1641,Z2487,Z3477⟩,⟨⟨Z772,Z4143,Z772,Z772⟩,(R u37 Z1879 37),(R u101 Z2736 101),Z3715⟩,⟨Z1089,Z2059,Z2882,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1102 u30 30),(R u57 Z2074 57),Z2888⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3970,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1469 u30 30),Z2349,Z3293⟩,⟨⟨Z546,Z4075,Z546,Z546⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2503 57),Z3503⟩,⟨⟨Z779,Z4149,Z779,Z779⟩,(R u101 Z1890 101),Z2755,Z3722⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3914,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1167 71),Z2170,Z2911⟩,⟨⟨(R u7 Z343 7),Z4007,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u94 Z1541 94),Z2381,Z3320⟩,⟨⟨Z605,Z4094,Z605,Z605⟩,Z1735,(R (R Z2593 u82 82) u122 122),Z3596⟩,⟨Z833,Z1931,Z2780,Z3769⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3931,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1215 84),Z2264,(R u57 Z3106 57)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4041,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1571,Z2414,Z3359⟩,⟨⟨(R u94 (R u74 Z695 74) 94),Z4113,(R u94 (R u74 Z695 74) 94),(R u94 (R u74 Z695 74) 94)⟩,Z1787,Z2650,Z3651⟩,⟨(R u84 Z952 84),(R u101 (R u71 Z1988 71) 101),Z2804,Z3816⟩⟩,⟨⟨⟨Z261,Z3951,Z261,Z261⟩,(R u28 Z1342 28),Z2329,(R u94 Z3200 94)⟩,⟨⟨Z493,Z4058,Z493,Z493⟩,Z1598,Z2470,Z3437⟩,⟨⟨(R u71 Z745 71),Z4131,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1844 u44 44),(R u84 Z2689 84),Z3691⟩,⟨(R Z1049 u5 5),Z2034,Z2855,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,Z2086,Z2896⟩,⟨⟨(R u71 Z322 71),Z3974,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u94 Z1475 94),Z2358,Z3300⟩,⟨⟨(R u74 Z573 74),Z4080,(R u74 Z573 74),(R u74 Z573 74)⟩,(R u101 (R u65 Z1698 65) 101),Z2553,Z3528⟩,⟨⟨Z797,Z4154,Z797,Z797⟩,(R u101 Z1896 101),Z2762,Z3746⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3919,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u71 Z1175 71),(R (R Z2194 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z366 71),Z4011,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u94 Z1550 94),Z2386,Z3327⟩,⟨⟨(R Z621 u5 5),Z4100,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1752,(R Z2615 u59 59),Z3615⟩,⟨Z883,(R u101 Z1936 101),Z2788,Z3780⟩⟩,⟨⟨⟨Z156,Z3937,Z156,Z156⟩,(R u84 Z1221 84),Z2276,(R u57 Z3116 57)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4045,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1581,Z2435,Z3385⟩,⟨⟨(R u7 Z710 7),Z4117,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1813,(R u60 Z2658 60),Z3658⟩,⟨(R u84 Z1006 84),Z2011,Z2811,Z3823⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3955,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1358,Z2335,Z3226⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,Z1606,Z2476,Z3449⟩,⟨⟨Z754,Z4135,Z754,Z754⟩,Z1865,(R u37 Z2703 37),Z3699⟩,⟨Z1062,Z2051,Z2860,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3898,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1145 7),(R (R (R Z2140 u10 10) u44 44) u58 58),Z2901⟩,⟨⟨(R u71 Z331 71),Z3979,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u94 Z1529 94),Z2367,Z3310⟩,⟨⟨Z579,Z4086,Z579,Z579⟩,Z1725,Z2564,Z3545⟩,⟨⟨Z803,Z4160,Z803,Z803⟩,(R u101 (R Z1904 u69 69) 101),Z2767,Z3755⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3923,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1191,(R u123 Z2216 123),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u71 Z370 71),Z4016,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1557,Z2394,Z3335⟩,⟨⟨Z652,Z4104,Z652,Z652⟩,Z1758,(R Z2620 u59 59),Z3620⟩,⟨Z935,(R u101 Z1940 101),Z2793,Z3786⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3943,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1228,(R u37 Z2285 37),(R u57 Z3124 57)⟩,⟨⟨(R u74 Z479 74),Z4050,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1585,(R (R Z2458 u44 44) u64 64),Z3397⟩,⟨⟨(R u7 Z720 7),Z4121,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1819,Z2674,Z3666⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z2025,Z2824,Z3827⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3961,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u123 Z1387 123),Z2341,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z522,Z4067,Z522,Z522⟩,(R u94 Z1634 94),Z2484,Z3456⟩,⟨⟨Z768,Z4140,Z768,Z768⟩,Z1869,(R u37 Z2716 37),Z3710⟩,⟨Z1077,Z2055,Z2866,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3906,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1158 71),(R u74 Z2156 74),Z2907⟩,⟨⟨(R u7 Z338 7),Z4003,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u94 (R u90 Z1537 90) 94),Z2372,(R Z3315 u124 124)⟩,⟨⟨(R Z597 u92 92),Z4090,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1729,(R (R (R Z2589 u82 82) u113 113) u122 122),Z3577⟩,⟨⟨Z811,Z4167,Z811,Z811⟩,(R u37 Z1909 37),Z2771,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3927,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1202,Z2256,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u1 Z404 1),Z4037,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1563,Z2408,Z3341⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z4108,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,Z1762,(R Z2643 u113 113),Z3642⟩,⟨(R u84 Z945 84),(R u37 (R u7 Z1962 7) 37),Z2797,Z3792⟩⟩,⟨⟨⟨Z185,Z3947,Z185,Z185⟩,(R u57 Z1251 57),(R u37 Z2294 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4054,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1590,Z2462,Z3425⟩,⟨⟨(R u71 Z733 71),Z4125,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1830,(R u84 Z2680 84),Z3675⟩,⟨Z1025,Z2029,Z2834,Z3833⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3966,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u60 (R u28 Z1413 28) 60),Z2345,(R u123 Z3256 123)⟩,⟨⟨Z529,Z4071,Z529,Z529⟩,(R u94 Z1646 94),(R u57 Z2490 57),Z3496⟩,⟨⟨Z773,Z4145,Z773,Z773⟩,(R u37 Z1880 37),(R u101 Z2742 101),Z3716⟩,⟨Z1092,Z2060,(R Z2884 u64 64),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u94 Z1104 94),(R u57 Z2076 57),Z2889⟩,⟨⟨(R u71 Z319 71),Z3971,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1470 u30 30),Z2353,Z3294⟩,⟨⟨(R u28 Z552 28),Z4077,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u37 (R u1 Z1677 1) 37),Z2511,Z3505⟩,⟨⟨Z790,Z4151,Z790,Z790⟩,(R u101 Z1891 101),Z2757,Z3724⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3915,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1169 71),Z2188,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z344 7),Z4008,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u94 (R u90 Z1543 90) 94),Z2382,Z3321⟩,⟨⟨Z606,Z4095,Z606,Z606⟩,Z1749,Z2594,Z3610⟩,⟨(R u65 Z849 65),(R u101 Z1932 101),Z2781,Z3775⟩⟩,⟨⟨⟨Z141,Z3932,Z141,Z141⟩,Z1217,Z2267,(R u57 Z3110 57)⟩,⟨⟨(R u74 Z467 74),Z4042,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1572,Z2415,Z3380⟩,⟨⟨(R u74 Z696 74),Z4114,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1788,(R u60 Z2652 60),Z3652⟩,⟨Z969,(R u101 (R u71 Z1997 71) 101),Z2806,Z3820⟩⟩,⟨⟨⟨Z262,Z3952,Z262,Z262⟩,(R u28 Z1346 28),Z2330,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z497,Z4059,Z497,Z497⟩,Z1600,Z2472,Z3439⟩,⟨⟨(R u71 Z748 71),Z4132,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1848,(R u84 Z2692 84),Z3692⟩,⟨Z1050,Z2035,Z2856,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1135 7),Z2117,Z2897⟩,⟨⟨(R u71 Z327 71),Z3975,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1499 u89 89) u125 125),Z2359,Z3304⟩,⟨⟨(R u74 Z574 74),Z4083,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1712,Z2560,Z3530⟩,⟨⟨Z800,Z4156,Z800,Z800⟩,(R u101 Z1898 101),Z2764,Z3752⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3920,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,(R (R Z2195 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z367 71),Z4012,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1553,Z2388,Z3328⟩,⟨⟨(R Z625 u5 5),Z4101,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1753,(R Z2616 u59 59),Z3616⟩,⟨(R (R Z888 u20 20) u26 26),(R u101 Z1937 101),Z2790,Z3782⟩⟩,⟨⟨⟨Z159,Z3938,Z159,Z159⟩,(R u84 Z1225 84),(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4046,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1582,Z2437,Z3386⟩,⟨⟨(R u7 Z713 7),Z4118,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1814,Z2659,Z3661⟩,⟨(R u84 Z1015 84),Z2022,Z2813,Z3824⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3956,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1367 u59 59),Z2336,Z3231⟩,⟨⟨Z514,Z4064,Z514,Z514⟩,(R u28 Z1611 28),Z2479,Z3452⟩,⟨⟨Z758,Z4136,Z758,Z758⟩,Z1866,(R u37 Z2710 37),Z3701⟩,⟨(R Z1070 u69 69),Z2052,Z2862,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3901,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1146 7),(R (R (R Z2141 u10 10) u44 44) u58 58),Z2902⟩,⟨⟨(R u71 Z332 71),Z4000,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u94 (R u90 Z1531 90) 94),Z2368,(R Z3311 u124 124)⟩,⟨⟨Z581,Z4087,Z581,Z581⟩,Z1726,(R Z2565 u58 58),Z3572⟩,⟨⟨Z804,Z4161,Z804,Z804⟩,(R u37 Z1906 37),Z2768,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3924,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1196,(R Z2218 u105 105),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z386,Z4034,Z386,Z386⟩,Z1559,Z2401,Z3337⟩,⟨⟨Z654,Z4105,Z654,Z654⟩,Z1759,(R u123 Z2638 123),Z3632⟩,⟨(R Z938 u20 20),(R u101 Z1941 101),Z2794,Z3787⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3944,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1232,(R u37 Z2287 37),Z3158⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4051,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1586,(R Z2459 u64 64),Z3403⟩,⟨⟨(R u7 Z722 7),Z4122,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1822,Z2676,Z3668⟩,⟨(R (R u84 Z1021 84) u92 92),Z2026,Z2829,Z3828⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3963,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1388 u89 89) u92 92),Z2342,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z523,Z4068,Z523,Z523⟩,(R u94 Z1635 94),Z2485,Z3458⟩,⟨⟨Z769,Z4141,Z769,Z769⟩,Z1870,Z2722,Z3712⟩,⟨Z1083,Z2056,(R Z2880 u64 64),Z3873⟩⟩⟩,⟨⟨⟨⟨Z35,Z3908,Z35,Z35⟩,(R u71 Z1161 71),(R u74 Z2158 74),Z2908⟩,⟨⟨(R u7 Z339 7),Z4004,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u94 (R u90 Z1538 90) 94),Z2377,Z3317⟩,⟨⟨Z599,Z4091,Z599,Z599⟩,Z1730,(R (R Z2590 u82 82) u113 113),Z3589⟩,⟨(R u1 Z814 1),(R u37 Z1910 37),Z2772,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3928,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1203 u20 20),Z2258,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u1 Z405 1),Z4038,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1566,Z2409,Z3351⟩,⟨⟨(R Z676 u30 30),Z4109,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1763,Z2647,Z3644⟩,⟨(R u84 Z947 84),(R u37 (R u7 Z1971 7) 37),Z2799,Z3801⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3948,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u57 Z1253 57),Z2299,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4055,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1591,Z2463,Z3427⟩,⟨⟨(R u71 Z736 71),Z4128,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1839 u44 44),(R u84 Z2683 84),Z3677⟩,⟨Z1028,Z2030,Z2837,Z3835⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3967,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1447,Z2346,Z3257⟩,⟨⟨Z540,Z4072,Z540,Z540⟩,(R u94 Z1647 94),(R u57 Z2493 57),Z3498⟩,⟨⟨Z774,Z4146,Z774,Z774⟩,(R u37 Z1885 37),(R (R Z2748 u113 113) u125 125),Z3718⟩,⟨Z1095,Z2061,(R Z2885 u64 64),Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483658 ok2483658)
