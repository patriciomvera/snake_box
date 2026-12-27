import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2479010 : Store4 := (node (node (node (node (node (lf 1204357) (lf 132503030833297) (lf 1843297) (lf 1490998)) (node (lf 118207768879251) (lf 1581121) (lf 7047258185) (lf 102266795671606)) (node (lf 53330676293657) (lf 1712209) (lf 132507192058031) (lf 53330676293657)) (node (lf 128104984289447) (lf 6510288969) (lf 16577781975) (lf 128104984289447))) (node (node (lf 92919001325701) (lf 3422855189) (lf 15772459235) (lf 102264782405656)) (node (lf 84122774184073) (lf 125907840344261) (lf 132506789159081) (lf 126456320278586)) (node (lf 11208532131) (lf 14430150867) (lf 1085498367919587504) (lf 11208532131)) (node (lf 102815948431523) (lf 977398781112287384) (lf 16846250171) (lf 102815948431523))) (node (node (lf 1433745) (lf 1107986675685179542) (lf 8707908163813707907236) (lf 116558702215196)) (node (lf 102814874558611) (lf 1646665) (lf 62129722662957) (lf 125357748158536)) (node (lf 95119098552453) (lf 16443449557) (lf 2056437) (lf 95119098552453)) (node (lf 130304007577765) (lf 15101239501) (lf 572024230804963390) (lf 130304007577765))) (node (node (lf 7748434236364146507923) (lf 9224218816401005428890) (lf 9076843046387410583718) (lf 125355600674856)) (node (lf 10805813389) (lf 8560262142083443753096) (lf 139104396091597) (lf 138552827412566)) (node (lf 127005875298467) (lf 9076770979996205891734) (lf 16980549845) (lf 127005875298467)) (node (lf 1450033) (lf 69825498701911) (lf 3195211) (lf 1450033)))) (node (node (node (lf 10000343173) (lf 132504104607889) (lf 53332220182560) (lf 1736788)) (node (lf 100615985488019) (lf 106115557171361) (lf 7584161833) (lf 117659958689846)) (node (lf 123705863954585) (lf 114912724066449) (lf 140203773452463) (lf 123705863954585)) (node (lf 97318121808009) (lf 123709622509781) (lf 8523849851) (lf 97318121808009))) (node (node (lf 110511187435657) (lf 3355738132) (lf 15772442787) (lf 117657945423896)) (node (lf 119307817394327) (lf 125907571875973) (lf 1080992019110232232) (lf 109964048269376)) (node (lf 12013854883) (lf 14430134419) (lf 1085497268139327664) (lf 12013854883)) (node (lf 129205167055019) (lf 1794203) (lf 8389607532) (lf 129205167055019))) (node (node (lf 10805715081) (lf 101717107875993) (lf 1892455) (lf 126454307012636)) (node (lf 120407194820755) (lf 468422745127460932) (lf 68726792429645) (lf 139651399532616)) (node (lf 774711505958748292) (lf 1761367) (lf 2056439) (lf 774711505958748292)) (node (lf 8707709976289488486564) (lf 15101173917) (lf 140204511772910) (lf 8707709976289488486564))) (node (node (lf 5704458261) (lf 139101174472891) (lf 62129454243941) (lf 139649252048936)) (node (lf 6936696433977169445004) (lf 1925339) (lf 139104127590573) (lf 131956428636256)) (node (lf 1035927981531652258) (lf 5973401685) (lf 1040503) (lf 1035927981531652258)) (node (lf 62126769446953) (lf 140202833862875) (lf 3342667) (lf 62126769446953)))) (node (node (node (lf 13221601413) (lf 450611) (lf 123710025113761) (lf 1884262)) (node (lf 963870386017198226) (lf 106115490054304) (lf 128108608659657) (lf 138550679928886)) (node (lf 123705863938201) (lf 132505178546321) (lf 1144045712696983726) (lf 123705863938201)) (node (lf 6789194545579406164104) (lf 123709622509721) (lf 8523833403) (lf 6789194545579406164104))) (node (node (lf 900803498022609028) (lf 64875347238962) (lf 59930162274341) (lf 138548666662936)) (node (lf 6789122479188201341064) (lf 1026937276964864197) (lf 15906726059) (lf 125357211287616)) (node (lf 3020234789) (lf 46734814781461) (lf 974899) (lf 3020234789)) (node (lf 1053944579064430763) (lf 14698569883) (lf 16980599021) (lf 1053944579064430763))) (node (node (lf 14027071633) (lf 105565532782744) (lf 64878568865895) (lf 94569274638376)) (node (lf 1286173) (lf 119311039013063) (lf 139104396091627) (lf 126458065109076)) (node (lf 1026915284316102788) (lf 64877494992983) (lf 2056419) (lf 1026915284316102788)) (node (lf 8707709976289488437388) (lf 16980287645) (lf 1148555360443678942) (lf 8707709976289488437388))) (node (node (lf 117108257235091) (lf 106115557073053) (lf 7584161895) (lf 109962706092076)) (node (lf 10671579287) (lf 7315497029) (lf 9298226494919463764140) (lf 138553766936676)) (node (lf 6979657764) (lf 5973401673) (lf 8523800679) (lf 6979657764)) (node (lf 106114751783081) (lf 140202833862815) (lf 3309933) (lf 106114751783081)))) (node (node (node (lf 7231862348606289805445) (lf 12282388643) (lf 1859683) (lf 85772107743256)) (node (lf 5905784852) (lf 1613893) (lf 128108608430249) (lf 116560715481146)) (node (lf 123705863905425) (lf 1080987069898653840) (lf 508967238281003056) (lf 123705863905425)) (node (lf 8560118009301034123400) (lf 119311307448473) (lf 16980598971) (lf 8560118009301034123400))) (node (node (lf 95118293049477) (lf 828762948696850582) (lf 486445941139210276) (lf 100066027552796)) (node (lf 7969822190145161576584) (lf 127008023060679) (lf 1941613) (lf 139650862661696)) (node (lf 1315106069726691365) (lf 48384216432660) (lf 811091) (lf 1315106069726691365)) (node (lf 97318390292645) (lf 15101288605) (lf 1139548161054703804) (lf 97318390292645))) (node (node (lf 10403094675) (lf 846779546229620890) (lf 135805189808295) (lf 109962437656616)) (node (lf 10537361557) (lf 7969930299079227113608) (lf 139104127639725) (lf 123159664394326)) (node (lf 100617059377319) (lf 135804116066455) (lf 1859763) (lf 100617059377319)) (node (lf 11745452199) (lf 1135030266031145116) (lf 3326257) (lf 11745452199))) (node (node (lf 117108525670533) (lf 1135011022429847708) (lf 7047274537) (lf 126455380754476)) (node (lf 1318945) (lf 1679557) (lf 132507192090855) (lf 138554572243056)) (node (lf 92919941079177) (lf 6510288981) (lf 7986798647) (lf 92919941079177)) (node (lf 97318390276241) (lf 140202699579551) (lf 1245208) (lf 97318390276241))))) (node (node (node (node (lf 1335429) (lf 106114751733905) (lf 53332622901328) (lf 1523770)) (node (lf 100615985504407) (lf 4362584112) (lf 7047258153) (lf 105565330604086)) (node (lf 88521357631641) (lf 62128917192781) (lf 140203907735727) (lf 88521357631641)) (node (lf 101716168335497) (lf 53332287234073) (lf 16577781943) (lf 101716168335497))) (node (node (lf 110511187370117) (lf 3355738132) (lf 15369789603) (lf 105563317338136)) (node (lf 101715094462613) (lf 112713432342661) (lf 1080992019110461640) (lf 131953878499386)) (node (lf 11476967587) (lf 14698586323) (lf 8892402629997261095088) (lf 11476967587)) (node (lf 129204227498147) (lf 1008925627771322520) (lf 16846119099) (lf 129204227498147))) (node (node (lf 1433759) (lf 1107986125593821334) (lf 9003056068993060733092) (lf 117658213859356)) (node (lf 120407060603027) (lf 468422745127460932) (lf 68727060930637) (lf 126457259802696)) (node (lf 125905692598437) (lf 119311307415701) (lf 2007267) (lf 125905692598437)) (node (lf 130304812884133) (lf 16980386005) (lf 572024230268092478) (lf 130304812884133))) (node (node (lf 1220629) (lf 1126002723126591642) (lf 9076870068535266164902) (lf 126455112319016)) (node (lf 12684894365) (lf 181426532859980) (lf 139104396091565) (lf 139652339056726)) (node (lf 127005875364007) (lf 9076798002144061472918) (lf 16443547861) (lf 127005875364007)) (node (lf 35737416605737) (lf 69825364451415) (lf 3244363) (lf 35737416605737)))) (node (node (node (lf 11074084997) (lf 7084346957107568115856) (lf 15101321433) (lf 1753174)) (node (lf 118209782145171) (lf 106115288670369) (lf 62129453998121) (lf 123157516910646)) (node (lf 123708011454623) (lf 132506252353741) (lf 1144046262788374758) (lf 123708011454623)) (node (lf 128104984289445) (lf 119311441764553) (lf 8389615723) (lf 128104984289445))) (node (node (lf 110512261177481) (lf 3355738132) (lf 1876069) (lf 123155503644696)) (node (lf 119309428007061) (lf 125908377247941) (lf 1080992018976014504) (lf 116561118134336)) (node (lf 15235080355) (lf 14698569875) (lf 1007735) (lf 15235080355)) (node (lf 129205167022243) (lf 14967070931) (lf 1024122) (lf 129205167022243))) (node (node (lf 11879456905) (lf 106115288604825) (lf 531485236149411938) (lf 131951865233436)) (node (lf 981871590655615122) (lf 114912455614661) (lf 68726792429613) (lf 117661971955796)) (node (lf 1026915284316102818) (lf 531476438982516818) (lf 2023651) (lf 1026915284316102818)) (node (lf 8707655931444491223180) (lf 16980385949) (lf 140204511772894) (lf 8707655931444491223180))) (node (node (lf 5704491029) (lf 103916399599773) (lf 7047274597) (lf 100067101294636)) (node (lf 10805829787) (lf 15705260236) (lf 130307497500845) (lf 138553498501216)) (node (lf 1384489) (lf 48934106603545) (lf 974951) (lf 1384489)) (node (lf 1369155862660481064) (lf 123710025195679) (lf 3211615) (lf 1369155862660481064)))) (node (node (node (lf 11074183301) (lf 483379) (lf 15101272273) (lf 1966192)) (node (lf 963870386419851410) (lf 106115489988768) (lf 128108608659625) (lf 139650191573046)) (node (lf 106113677893777) (lf 132506252353681) (lf 1974385) (lf 106113677893777)) (node (lf 8560118009301034123428) (lf 119311441666201) (lf 17114833147) (lf 8560118009301034123428))) (node (node (lf 900812294115631236) (lf 7919296562) (lf 486445941139456068) (lf 139648178307096)) (node (lf 7969714099905612644488) (lf 954875284611965060) (lf 16846282987) (lf 126456722931776)) (node (lf 55528357437477) (lf 48384216547396) (lf 1007715) (lf 55528357437477)) (node (lf 1417261) (lf 16846119067) (lf 16980549869) (lf 1417261))) (node (node (lf 14027202705) (lf 1531963) (lf 131407277777063) (lf 100066832859176)) (node (lf 18143888236565) (lf 119310502125705) (lf 132507057873069) (lf 131955623329876)) (node (lf 96218610196643) (lf 122609976631495) (lf 2056403) (lf 96218610196643)) (node (lf 11879702699) (lf 16980222109) (lf 3285391) (lf 11879702699))) (node (node (lf 86321931657349) (lf 139101174472877) (lf 62129454243913) (lf 116559775957036)) (node (lf 14966579355) (lf 14027432133) (lf 1957999) (lf 139653278580836)) (node (lf 6979715113) (lf 48934106505241) (lf 8523800663) (lf 6979715113)) (node (lf 132503030849705) (lf 140202699612375) (lf 3252619) (lf 132503030849705)))) (node (node (node (lf 84122371432581) (lf 12282388627) (lf 6913040483) (lf 92369177608216)) (node (lf 5905842201) (lf 55531042054213) (lf 132506789388489) (lf 117660227125306)) (node (lf 123708011454617) (lf 1728595) (lf 508967238012370992) (lf 123708011454617)) (node (lf 8560118009301034107016) (lf 123709622395033) (lf 17114816747) (lf 8560118009301034107016))) (node (node (lf 112711552966797) (lf 1107986675685277862) (lf 130307497435301) (lf 102265050841116)) (node (lf 7969822190145161560200) (lf 14362935495) (lf 68727060930667) (lf 116561655005256)) (node (lf 95119098552483) (lf 14564368595) (lf 811059) (lf 95119098552483)) (node (lf 97318390292621) (lf 16980336853) (lf 2089087) (lf 97318390292621))) (node (node (lf 12013707411) (lf 1126003273486450858) (lf 9076870068535266394310) (lf 116559507521576)) (node (lf 10537361549) (lf 8560226109437932765320) (lf 139104396091621) (lf 125358687682646)) (node (lf 127005338443943) (lf 9076798002144061571270) (lf 1728691) (lf 127005338443943)) (node (lf 16040452267) (lf 1135026967093543068) (lf 3350935) (lf 16040452267))) (node (node (lf 702645114753925252) (lf 69823350956091) (lf 7584161893) (lf 131952938975276)) (node (lf 35736342732825) (lf 15906480325) (lf 140203907735787) (lf 139654083887216)) (node (lf 128104447402149) (lf 53332287332377) (lf 17114783975) (lf 128104447402149)) (node (lf 132503030833321) (lf 1008928926708973726) (lf 1277980) (lf 132503030833321))))) (node (node (node (node (lf 1335443) (lf 132504104607913) (lf 53332622901280) (lf 1572928)) (node (lf 118208171548823) (lf 4362584096) (lf 57731139051561) (lf 109963377180726)) (node (lf 106113677910173) (lf 62128917192777) (lf 140203773485287) (lf 106113677910173)) (node (lf 128105521160359) (lf 6510288921) (lf 16577650871) (lf 128105521160359))) (node (node (lf 110512261111941) (lf 409636) (lf 15772475619) (lf 109961363914776)) (node (lf 88520954929289) (lf 125908377215173) (lf 1080992019110461608) (lf 138550948364346)) (node (lf 12013838499) (lf 14295916691) (lf 1085498367919390896) (lf 12013838499)) (node (lf 129205167038635) (lf 1827035) (lf 2072701) (lf 129205167038635))) (node (node (lf 11678236816) (lf 106115288719529) (lf 9003074083391570215076) (lf 123155772080156)) (node (lf 120409073885339) (lf 57180510822468) (lf 68727060930605) (lf 131954818023496)) (node (lf 125905424130181) (lf 14295802005) (lf 2007251) (lf 125905424130181)) (node (lf 130304812884109) (lf 15101239453) (lf 572022031244836926) (lf 130304812884109))) (node (node (lf 1946361877) (lf 106115557187757) (lf 9076870067985174806694) (lf 131952670539816)) (node (lf 10537312397) (lf 1794253) (lf 132507057627309) (lf 125359358771296)) (node (lf 819750800968704162) (lf 9076798001593970114710) (lf 138554908639444) (lf 819750800968704162)) (node (lf 62125695672361) (lf 1576312652513886294) (lf 3260747) (lf 62125695672361)))) (node (node (node (lf 13221568645) (lf 8855234388183685070992) (lf 15101321425) (lf 1835104)) (node (lf 118209782210711) (lf 869298094524989600) (lf 7047028777) (lf 125356540198966)) (node (lf 88521223381137) (lf 132506252353737) (lf 1080995317913796782) (lf 88521223381137)) (node (lf 128104447385737) (lf 119311441764505) (lf 8389615707) (lf 128104447385737))) (node (node (lf 110512261243017) (lf 294932) (lf 59930162520101) (lf 125354526933016)) (node (lf 119309428072601) (lf 125907840311429) (lf 1925227) (lf 117660629778496)) (node (lf 8338730055520019054755) (lf 981902380739747986) (lf 974947) (lf 8338730055520019054755)) (node (lf 837765199746654370) (lf 16846151899) (lf 8389607532) (lf 837765199746654370))) (node (node (lf 14026940553) (lf 105565532897448) (lf 531485236149411938) (lf 138548935098396)) (node (lf 981886983818403986) (lf 128106595147973) (lf 110016382146554406048989228) (lf 123159530176596)) (node (lf 1026913085091496068) (lf 531476438982516818) (lf 2023635) (lf 1026913085091496068)) (node (lf 8707709976289488486540) (lf 16980287693) (lf 140204511707358) (lf 8707709976289488486540))) (node (node (lf 1243039678521868309) (lf 139100906021037) (lf 57731273498697) (lf 102266124582956)) (node (lf 10805829783) (lf 5436448837) (lf 139104127393965) (lf 126459138850916)) (node (lf 3221561380) (lf 6510288983) (lf 974935) (lf 3221561380)) (node (lf 106114751783085) (lf 140202833862871) (lf 3277151) (lf 106114751783085)))) (node (node (node (lf 13221666949) (lf 3959873587) (lf 15101206689) (lf 2064508)) (node (lf 1253401) (lf 106115221553312) (lf 132506789404873) (lf 105565599039546)) (node (lf 123708011454621) (lf 1008921229187940496) (lf 62129856946225) (lf 123708011454621)) (node (lf 8560081976655523119240) (lf 123709622493385) (lf 16980599019) (lf 8560081976655523119240))) (node (node (lf 86321394720901) (lf 7919353911) (lf 486445941139456036) (lf 92369446043676)) (node (lf 7969822190145161576596) (lf 1026932878649892996) (lf 16040943787) (lf 131954281152576)) (node (lf 6778331173) (lf 48384216547348) (lf 1007699) (lf 6778331173)) (node (lf 26941055131685) (lf 15101288661) (lf 16980549821) (lf 26941055131685))) (node (node (lf 7674638256168252833928) (lf 549473243359494186) (lf 127008828350631) (lf 102265856147496)) (node (lf 88521223397517) (lf 128106595147913) (lf 139104127639781) (lf 138552693194836)) (node (lf 100616656707747) (lf 135804653068487) (lf 2056371) (lf 100616656707747)) (node (lf 11879702695) (lf 1135030266031145164) (lf 3227925) (lf 11879702695))) (node (node (lf 117108525703317) (lf 139101174472861) (lf 62129454243881) (lf 117659287601196)) (node (lf 14966579351) (lf 1712333) (lf 62129856929895) (lf 138553901154406)) (node (lf 57177826205732) (lf 5973401625) (lf 8523800631) (lf 57177826205732)) (node (lf 132504104607919) (lf 122610245099679) (lf 3187075) (lf 132504104607919)))) (node (node (node (lf 92918464454789) (lf 12550824099) (lf 7181492323) (lf 94568200896536)) (node (lf 48380659310612) (lf 1459221259950293061) (lf 132506789388457) (lf 123157785346106)) (node (lf 123708011454609) (lf 5839167571) (lf 508966138500743216) (lf 123708011454609)) (node (lf 102816082665643) (lf 1008925627905638600) (lf 17114816731) (lf 102816082665643))) (node (node (lf 918820095555379332) (lf 1107986675685277846) (lf 9003074085041039229124) (lf 105563585773596)) (node (lf 87421711769747) (lf 15436677319) (lf 68726792478821) (lf 117661166649416)) (node (lf 125905424130211) (lf 14295916741) (lf 679987) (lf 125905424130211)) (node (lf 103915460059301) (lf 14698586269) (lf 572024230805094494) (lf 103915460059301))) (node (node (lf 10403111059) (lf 1126003273486450842) (lf 9076870068535266394278) (lf 117659019165736)) (node (lf 10805813397) (lf 8560262138234951729288) (lf 132507057823949) (lf 126458199326806)) (node (lf 127005875314855) (lf 8191327264458147414166) (lf 9224480056518695862450) (lf 127005875314855)) (node (lf 16040452263) (lf 1135030265628426396) (lf 3178821) (lf 16040452263))) (node (node (lf 954848892909928580) (lf 69823350956087) (lf 62129454227529) (lf 138550008840236)) (node (lf 53328528777241) (lf 1941709) (lf 132507192090799) (lf 139654889193596)) (node (lf 101716705222823) (lf 5973385289) (lf 17114783959) (lf 101716705222823)) (node (lf 106114751766673) (lf 1144037465621479582) (lf 1376296) (lf 106114751766673))))) (node (node (node (node (lf 10872832132) (lf 132503030800529) (lf 436900846807679008) (lf 1638472)) (node (lf 118209782161559) (lf 4362469408) (lf 7584161865) (lf 116560447045686)) (node (lf 106113677910169) (lf 132505178579145) (lf 140203773485231) (lf 106113677910169)) (node (lf 101716705222821) (lf 5973286937) (lf 2056315) (lf 101716705222821))) (node (node (lf 92919001391241) (lf 409620) (lf 15504007331) (lf 116558433779736)) (node (lf 101715631349911) (lf 117111478853765) (lf 1049465172316979368) (lf 139650460008506)) (node (lf 11476983971) (lf 14698602707) (lf 1085498367650955440) (lf 11476983971)) (node (lf 102816082649251) (lf 2056411) (lf 8389607532) (lf 102816082649251))) (node (node (lf 10805715085) (lf 106115288719513) (lf 9003074085041038983332) (lf 125354795368476)) (node (lf 102815008776339) (lf 57180510879817) (lf 62129722466349) (lf 138551887888456)) (node (lf 125905692565637) (lf 9002984002601856041108) (lf 2007219) (lf 125905692565637)) (node (lf 6936768500368374268044) (lf 16980385997) (lf 1148555360443678942) (lf 6936768500368374268044))) (node (node (lf 46731190542357) (lf 106115557187741) (lf 1908841) (lf 138549740404776)) (node (lf 12684861589) (lf 1925325) (lf 139104127590605) (lf 126458870415456)) (node (lf 1035923583082487970) (lf 1777753) (lf 2023543) (lf 1035923583082487970)) (node (lf 62126769446957) (lf 123710025195735) (lf 3293515) (lf 62126769446957)))) (node (node (node (lf 11074117765) (lf 1466419) (lf 15101321377) (lf 1867876)) (node (lf 963857191877664914) (lf 106115490054320) (lf 132506789404901) (lf 131953610063926)) (node (lf 106113677893785) (lf 123709085524113) (lf 1144046262788374702) (lf 106113677893785)) (node (lf 128105521160329) (lf 123709622509769) (lf 8389615675) (lf 128105521160329))) (node (node (lf 756688309946753156) (lf 1499191) (lf 59930430971941) (lf 131951596797976)) (node (lf 119309428007049) (lf 125908377182341) (lf 16040960235) (lf 123158187999296)) (node (lf 1351717) (lf 1744981) (lf 974931) (lf 1351717)) (node (lf 1053937981860438178) (lf 14967070875) (lf 1024108) (lf 1053937981860438178))) (node (node (lf 11879587985) (lf 101717040758936) (lf 64878166204514) (lf 139648446742556)) (node (lf 981886983952621714) (lf 110514274869385) (lf 132507057873125) (lf 125358553464916)) (node (lf 1026915284114751620) (lf 64877092331602) (lf 2023603) (lf 1026915284114751620)) (node (lf 8707709974640019669132) (lf 14295867549) (lf 140204243271902) (lf 8707709974640019669132))) (node (node (lf 86321931657363) (lf 139100906021021) (lf 57731273498665) (lf 105564659515436)) (node (lf 14966595743) (lf 7315529805) (lf 8855504637150434525356) (lf 131956697071716)) (node (lf 57177826205732) (lf 53332287348761) (lf 974903) (lf 57177826205732)) (node (lf 132503030849709) (lf 123710025162911) (lf 3318163) (lf 132503030849709)))) (node (node (node (lf 13221798021) (lf 12550856883) (lf 1013431976446263456) (lf 2080894)) (node (lf 48380659310612) (lf 869298094524989600) (lf 132506789404841) (lf 109963645616186)) (node (lf 106113677861009) (lf 1080978823225868432) (lf 508967238281003088) (lf 106113677861009)) (node (lf 8560118005452542083208) (lf 123709622493337) (lf 16980599003) (lf 8560118005452542083208))) (node (node (lf 95118293082253) (lf 100617327796375) (lf 468429893160960036) (lf 94568469331996)) (node (lf 7969822186296669536392) (lf 1026937276964839556) (lf 9224444023324234498218) (lf 138551351017536)) (node (lf 6778363941) (lf 396363501956268052) (lf 1007667) (lf 6778363941)) (node (lf 59926672416805) (lf 16980386011) (lf 16980484285) (lf 59926672416805))) (node (node (lf 10134659219) (lf 549473243359494170) (lf 131407143297191) (lf 105564391079976)) (node (lf 10805813403) (lf 8560262142083443769540) (lf 130307900350637) (lf 139652204838996)) (node (lf 127004935774371) (lf 122609976533143) (lf 1859795) (lf 127004935774371)) (node (lf 16040468655) (lf 1008926177527169180) (lf 3227941) (lf 16040468655))) (node (node (lf 117108257235077) (lf 139100905906333) (lf 7047274569) (lf 125355869110316)) (node (lf 999887088878043286) (lf 15906513101) (lf 69826572574823) (lf 139653412798566)) (node (lf 97318121824421) (lf 53332287332425) (lf 7986798679) (lf 97318121824421)) (node (lf 106114751766697) (lf 140202699612319) (lf 3219847) (lf 106114751766697)))) (node (node (node (lf 110510650499205) (lf 12550824083) (lf 15504023779) (lf 100065759117336)) (node (lf 88520954929301) (lf 117111747322053) (lf 128108474212521) (lf 125356808634426)) (node (lf 8265006124671624773776) (lf 6107603027) (lf 1085498367919587536) (lf 8265006124671624773776)) (node (lf 129204361732267) (lf 1008925627905638552) (lf 17114816699) (lf 129204361732267))) (node (node (lf 1302673) (lf 9076626847213796245654) (lf 9003074085041039229092) (lf 109961632350236)) (node (lf 102815008792731) (lf 15436792007) (lf 68727060930661) (lf 123158724870216)) (node (lf 125905692565667) (lf 14564368581) (lf 2023669) (lf 125905692565667)) (node (lf 103915728511141) (lf 16980336797) (lf 572024230805094462) (lf 103915728511141))) (node (node (lf 14161240211) (lf 1126003273486385306) (lf 8781695141208057757862) (lf 123156577386536)) (node (lf 103914654638221) (lf 8560262142083443769480) (lf 132507057823917) (lf 131955757547606)) (node (lf 100617059360931) (lf 9076798002144061571222) (lf 16980549861) (lf 100617059360931)) (node (lf 1071953480082866342) (lf 1826911) (lf 3162443) (lf 1071953480082866342))) (node (node (lf 100615582834835) (lf 69823216705591) (lf 62129454227497) (lf 139649520484396)) (node (lf 53330676293661) (lf 1679501) (lf 140203907735783) (lf 53330676293661)) (node (lf 97318121824393) (lf 5973385241) (lf 17114783927) (lf 97318121824393)) (node (lf 132504104607917) (lf 1144036915530088606) (lf 1409068) (lf 132504104607917))))))
set_option maxRecDepth 524288 in
private def p2479010 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaac22245d385c6174c2f2483180760742417c0f1019d20b61c380989057108438f48298552110a413c2130e8920963fe8145032e10fc22182fb001a0aca411c0b5017200243ab48218916207e18282c6903b021c11f481b883e160415c849108c120662628714902f10d429985a8902b11bc0b748138b720be43d3481180d208b20a8c21704b9052e0a5800302a112c617e84b105d5016602c83a90195203e08b8203101b092c14a480b8b3e153c2bd825b04ba0694079850d0b99202625f85a8900f05140cb480581de200e02780449003051c09f80068fff107c152849108851ff62b18145055e110a3fdc4ff0af61c4422d85c707da0aea3fcc3e90216172c14983a90a9e15fc13c80f704c6024400281ae8feb13fc2bd85270bea0fc42e7443b89f605f6268851e829f19142338367029e05f432182b90b0210ec325830d05ae0b7c3c187f505d61fde27c842508b51fd614f82a10c82191c1bf84830c3200b431a478387ce1cc6193835a8877160415c836708ce11ec24486470c6a107c230815702b610ec320837f0c3200b416f82dd061e0aa4022800707de0ca41ad443b8e9e0a9420682d682fb053c233837506d21864320817d0c9611ec24486470c6a107c2b182a50f060514221417d86d219040a7864508ce10ec32384830c6a05f421287308fb3020c022417d8c8a0d9c1ba8619061a0da4320843b005a0b8415387310c8e0d9c27c87d900e21fd422e815b02fa149a11ac27d046905f6103817d008a042405d47f589f215ec32783c30c9a162438b851e8fb313e4003815708ba160c31c851f09a618dc3cbc2110e8110ee20f8563054a10f42678730829f0d9c32284670c9211c4235864b0c8e0c340a78643057e0da416b82a50c81053e32284710c960c34235864708f218d41b384670fea19041bf8619005a0b8415082a9029e15142ab832706520bac00384cf027a10fa0a7c4670c8a0c3401682e105520a843fa843b029e14fc2af879707ce0f6a3cbc30d06be021420b802d0232029c3cb443b8a96108c210800705d602041f3835e829f119c0a7435983e601120c3c27d0509053e322830d005a0b8415482a105be1fd40a784b909b610ec32683db074a0e9c1d48187000e1f641ac855d0252065c05384168fb30d7c2be87e30c9d061e040835f0a9e1614030863900c61c920a7c645061a00b417082a905421fd421f812f027a001c040814f0c9a0f6c1d283a90fb20d7c031854f00c1053e0168645061a16942948207030e053a3fac563054a1cc43f9c4cf0fe3108421e47ef82ba11823f6c077068d1fae01182a705b91e862c987a08beb08240fa80448bbf013c0eb80448bbb169c29a858d0b160ccc14ec2e3053a177c2fa85dc8fd3021c15c83608fcf106c21a47e5857e126415d47e38b1216a23f0c4af0a1e076c12d47df81e60ebc1fe45c5863a0d3219bc2270a7a0cda2e1c5c50a56170a3eec50303e6149a3edc10f02221aba3ecc7d5045508c62ba827f04611f5e10886528fab14dc2d547d387f201123e8c3ef00891f3e3e487cd808a1f2e05f825c8f93067412d47bd833a1ef23e3c2a508791f160d082588bc3178417147c387e2172a3e0c21304551efe1f6857d0b951d5e10c87568f7b02fc02247bb834209823dcc5990b3e1bf23dbc3e10b81053e0a780b88f4f16542cb82ea8f07127c3c1414f8c9a191418681090f4e1e5c0a780448f6b0664090819a8f670564022414f83e6053a3d8c21f043a001a3d7c13d032d1eb6274843e8f5715ac2b68663057219723d4c4db087d1e9e0fd84e30a511e962bf823c8f4705740cb47a189fe17223cfc57b0b951e5e02281f30332066c0ee87968f3b0ae42c083608f37162426585a88f070e6415285630f0604f40038071064a0d1a3c1c5630f051e660aa80068f2f0c34291843b05c11e562c785aa8f27115c2e847918a9209723c7c563054a110a3c6c155043208fa3c5c57f0b911cb62b7872c8f13056411cc2390a9e09023c3c155043208e23c2c1f102b206623c1c2a50ef6110a3c0c1f10089053e0cd81990242053a3bfc2df05ba0bcc15b477d8b721654391477b8ac6155c2118769068d1de626f81ff061a14a23bbc57d06bd1dd615c84608ee71dcc0fb81fb0d691dce33782050cf51dc62af84e90b711dbe1cc8071016d1db618682de8ed7106c23584368ed301c40034767864a01823b2c369066d1d8e1cd811b01711d8632b811b0cbd1d7e10285268ebb0c841b0475b81fe10123acc41f0926117207dc0fb050d1d5e10d80068eab0f241dc82ea8ea70dd435e4751826219c23a7c32106b51d36112812f03351d2e23c86c28e9315e4226853b04651d1e09782248e8b04c41124743806e01523a0c13704491cfe09381688e7b14cc226473b8216047402247398836113239bc299066d1cd609a82248e67084c1134731876a1cbe1e082ea8e5b0844118472b81fe0a12394c21304491c9e19383648e4b0844113472387760f341754721842208a238fc3b7078e0baa38ec13708691c6e0588063044d1c6617483da8e2f12e42d447158b1e16a2389c06b044d1c462cd859d05d51c3e138811505251c3624b815d03311c2e34b869f0d320a6c1994709877e1c1e1e982ea8e0b1c141b683810d791c1636c83710d7d1c0e1b683850c511c06365836d0d991bfe346847b0d1d) (ReplayFast.packedGroup 6 0x1f5a253c4a70b5a1fd4441868d09961fee44382248feb04dc09886608faf13fc46987f48b5b123c20f87f506161fea253c8cd119e0df429e806b0b5a129c45282110c3e046c3eb48a58e8a229426785cf081a0fc42fa85248faf194c31c87d7104e1d142cd8681041e099c12e8293017e17d22d6c8df0a6e16b425c88da91bf1d143a088a50cc2133c46dc51f11a710342e748cf8cb20e8434248cd89f61f5e466806b045a089c09887d6919b229409888270e8a220c340820f0c72167c133825d018a0f2417548a58eaa18d23a5c74b091a11dc331474b8e961962406c5f507e2173a3eec11b0736105c1f885f48c47039c0c286570d060e86098888281cf22ec1d080e70c4615fc2e585c907da0e9435688cf06d213ec17583c90c7a1e0603588608c47061432b859f104e1a52073c1b3065e169408d82470522039c0d985a511a5039e123811b05220a542bf85cb0b92103420583f103ae1f7402580bb0172039c02b82790e32016403e821704c6000c0d743a18afe061445d88b30c46186c1d085cb0b3e1d8e4138620874306cc2d2840f07da0e941f8862906d222e431785f50526234c2e484fb05d60f24430806b0c31061645d88b3036616940c2857f0742188c12287630b9615542cf871104760f240ac82790e760a423b1c40f07e213c614a841384061e021d0c2490742046c4078295040a07c4209840d08161f72209c57f0b9e172c2aa84b30476057428643a189e2092446783a1081e046445243a1901a09242bf87630826102c452820707420bfc464c7110b9522962bf85cf0b96140c2aa8045010608f2406c2490afe00843ab823d047601fc3cc4763817602e4031808710c21ab2278c2490afe0d9c1b486ad07da021c1af855b04790c5e04380b8830b061445d88b3065e13c446688cf081a104c20a876303661694467824b062e00fc01388a4862f092c17a880d062e07c401682910176039c4644763901e092c17a8415101a0c5c0f8802d0ec6021402244f1830a22cc46681851176233c08d824b09e2080c0f888bf0fba102c1c881b3065e169414885cf11920f241dc88db0a1a12cc2e585671172231436f48db8b9e235e28282ea9193173c13c87190b3e1e7e3cf850c917f0d9c3eec41707e201120c2c8bb116622fc102818509e3046c40643a1804e01520c2c8c9040a0cbc2d2861f0422235c30f8211040a06cc0c28041023a0a4c2e7841709fe13ec3ee852905fa1c4417584f10b960ee41d4854f0afa09e41d08263005606bc39f813d0329235e1d287dd0a52149c3fcc2fd09f60baa3eec49d044a04dc3164185840a1fe420783a507e20a5402285030fba14940c284b103bd1fe63fc85cf8b9e15242e647f9840a140c27d873b008a0a4c3fc88d38b3e1c441e482788ff31cec20b82050b9615f41d084a10a520bf417583b90ff12326102830d082a0c2c206880d0c4a1c442e685cb09f615f4175862907721864035837d10c122fe3418211117e1c4c31e471985ce1c6245fc8bb07920ee417584fb0e2208444418741025e1ac424e84cf0842147c21f840d0a7e171a45dc8b311760de445e88c911a622fc32b849d1182111c0978299112a110245fc5a5065e22f41ec88bf11b6235c46ec8bd0bf9236e30d82050526099c46cc7950c4122fe1ec8113020a043c30d8205008a22fc28184dd07aa1c441d285cc91a7232445988d311b2234431648d9917a169419783d9021e16bc265866111af092c46ac2050529234e35888d1826e2302467c8b90d69233645c862e9197085c133825c919316bc463c4c50c25111e2d585350665110622385430881231618e834e9187051400348c18faa089245ec7d50e8922ee45986af0c5622ec32f8131117a091c441868a917f011428185210a4a126c17a8314917b22ec32f85a5065e0f64087829104ce209c34e48bb8496169419783d9021e0a4413383dd8f2a1a721ecc3dd05ca0f62403c025100d22e626285ae916f14c411348b58b1216aa450c41f114122ce1bf88b180d214f2457c7d5044d22b625a81ae9157157c0a2843e915304ec0d081c6914f068409647ef8a7e150c3f748a5817202ec02b8092914700b40cc48a18af613fc22d489f8af6109c2ae489d848a1e2244dc36106c60c9c1fe489983ee0a3a44bc06b0a7b14f411345e98bd20b8a44ac4b90b5d224e1088232830708f40c1824285a714fc2a2835f05a60d92448c55b068d223e032809c911b01a404e488b8a9208ea444c07300de001a443c5370b59221601682dc910708441124881826a1c8243fc4b9088921f6114853d8a7a0cd243dc0bf04b121e60fe887783da011243ac3831091088e09a822290e7079c43148398b26165441c87230dad21c60f1828690df0a64162486d80ca1cca435c13510d301941144867826a1ca2432c15d0475218e07f828690c30c7419a485f83c605d242ec48f087d216e182840890b3022c11f48578ade1a4a2f1c5e305c521562a9854910a7021c1b04439853611f421c485186f6040404b482f80ba20ba427c06b109b0ddc14d83389097021c11e484981fa0272423c1370e511bde2b586f6908b021c124823c90870a6c219484180d61cca41fc7130c9d20e62c98595107201ac384864e907b03e4143483b826e08aa41cc5930b321ccc3534837840a14a241ac0a5032120ce0aa823a8bcb)) (q (ReplayFast.packedGroup 6 0x44c06e825e81cb1e540728602853b1744279851681cb18142d2832f07b203940fb829d049e07f40f68271008a0414148429d8b4a0cbc3fc81fd03da0f6413881ba81cb00ac1608605053a169419783d904e2039412f8113006e0a3446480e9049e0f5406088a905fa20c40a08006853b1814015829d05830df41bc86be853b169419783d904e203943fc87c5119200dc1ea80e905ea03043bc801b05fa001c0d081cc829f03a40e880c11001024626f8143088100ae07382c10c0a0244015814f0cf219ec30e837f00d21c4c3aa84ad066a0ce429a831f0b4e12fc14e46798cf21c4c1bf861f04221c3a389c8970bf51c3e1bf87130c311a4e2e6861e8cf31c3c0fb824f04e2045414845cd80d222ba0a7c32f0b4a1fe42e6814f112619aa0a7c5a5065e1fe40a785cd8e861d8442b414f8b4a0cbc3fc85cd0f2a053c3de836910ee20320a7c74d03fa17342d2832f0e3202443fc81ed0f8619e40a786928cf3167c45f840d0f3e173a0a7c21106d21c8441f8713008a190c1cd840107de053c32180850cf11f0e13285cd01221d340fe81ed112e18e402282110f8622d441f46798cf20d722e6c0910e9a07dc0fe81ed03c20344405839b0b4a0cbc3fc879511c61a8c32a8489008a22d4353859b07e2105c2e6830109e6146a405c74d03da07f413885a5065e1fe40dd47c38b3e202c3e1474d8b4a0cbc3fc870f0e9a09943de8369101a1e5443bc7610d351ef644b87950c751d362d2832f11d91a4e45a86928e431c4c3254679857219241b1c4f708a10d761ae854d06c517763ca86a28607160415c83628057039c3028091058219e4315802b0cd619ec30e80690e420cd419c8535063e169c21884bb053b130c14e40e180d20cd2015c5a5065e0f6401587bd020a21dc2d2832f07b21ef406e80e101f200ac160862b0f2a169419783d904e2097c31086a30d021a743a68069081221f4181812f11e617723dec5a5065e0f6413887bd119f07dc12782908f7b00ac31587950b4a0cbc1ec8271051a039412788f10f7a127c467402b8b4a0cbc1ec82710c56044c0fe803700560394074805507520bd41ea467981ce17fc2d2832f0c0a1fe41ec82710cf223a40f688f6837706ec02248f78f2a169419783d9008a180c0ddc0bf04b206840dd888901d123d63ca868091d3169419786050cf20f6413887f90b4a0cbc3e288fa8cf3169419783d904e21fe40fe829281230cbc2d2809107b223a447b81ff04e219e401585a5065e0f6413881ff11e2128447a402b822600ac47c48fb8f2a180a47cc24f052d23de315866b0c3a01a4390812f066a0ce429a82990b4e12e421886770936110233cc09111d2169419783d903fe09c433c88f5849e0a3a479c4b903a119e62d2832f07b219e40ff84a111e3169419783d904e218ac3ca80e504be188434080690e420cd419c812f0a6a0a642d384b90862110434f425f87b209c43de80d7020a01140ce825984be155412c40e580c6039443e8335025e14d438b81d08cf307fc089867890af15a442b462b86f20dfc31548ef826a19da476c7f9052520363ca880c91d323a433588eb8ade224a474c0910b4a0cbc3fc81ff07b2239e13882928f8b0f643de806f01b201cc00387b10f891ef61ec88c90f7a0bf41ea48df86f20da436c48cf8d3a1a043a6869e8f7b0f6446483d505fe03a43de81cc91930ea443d80e900721ec243dc3a7075209723a1c56d0ade1a2233cc3110e8516b609788c081230cbc2d68679012221ec12788c9022a233c45748c983fe0a5243dc1ff0b4a1fe43ca829304ca20362d585890d4d1de602a82ff006e0f6a048c1ff061a128429484d3012200b446f4091861a07fc25085290a4e1de4269880d119200040a0887b032a066c1d483a503ba092c39d8045082e0e3c04880f691930c34250852905fa0cbc464839b11bf22bc3aa88cf80d601a430c48c9856e0b82406c11d005601540e282928cf316b445a867e8b5b233c2d688c90cf21d8433a8369101a225c31b48cf91be08443ca8227061a07fc467806b1192238c472c2650525238e3aa863a91c3125427f852691bf0c340ff88cf0eaa232431c87610d12236e1b48896901b0c341dc875509f6203443d852508ce128424d84b90ca219dc09a87e691a703e414948cf89f6134c29248cd80d61c923b0c38f0ec12326207873b0a06173a45dc24b052d22e610887348faf12fc2d742618072036c3d882608e9b0de410885af088e10c411243318a720cc421b40e79166039c3eb874d114b22d435c474d916a1d3431986c911721a4c45e82470cd20df42d2832f0ff208142d587950a6a1a9c19a806b114a0a323d9c23d0476020c3d948b986fa0844223829905361bcc2d78745044a12e4334812f093a1102452c2670c9d1d363ea85ab0b5e162426586330de6126c3a28669049600b4102874c910f056411d487b8a4e14a417e84af05d51fe6087811b07b11f76009807c8faf039c45c86f7916a1bea311c26710f5129e2b486f6830b0be417a82d681cf061407384a70c460e8445c86648ec315f41f6841705ea2322311c8b90d1d129e45d862301ce061445984a7061a1d8411282110426187c340811b0736105c1f683f10d1217d41b48861052601ac13386388ec30c3420081310fea186c3b0849b07361f7420b85270a520e943fc45ad892a) (q (ReplayFast.packedGroup 6 0x249e1cc83468aeb098c12d826701950d660ec835887b308741ec40c1843e030412e42358aea08d21acc127035d081e1038358924b085c11e4229826a08a409a8436825304a40b24923848e08ec11e81630fb124862c280870eb9247e2b182a51236110a48ec3ed0e9d246e2a18557068d141e28385c8923315cc1f085bc88670a6c24284330a720cca430c4c50b511e7604583290f390dae1b5886086f70dec19a491789ba133c175491589fa1492489c539089d244627d859b0b8d1ba60ff86e88be31254266c583084e058422e42e3899a0b8c2f8490f870e1aea486c28d011a21e2485c2330c01242620f8491087d241e2118444920b126c159490389e612da12fc25f0c112406032822691ff1cd436748fd891205ba41fc83f11f3139c175483f907e1bba476c4e311d923de2b685c491eb19ec26d867691e707940f4866e84bf097c30148f180d223be09a822c84bf097c2fc433984f607a414142ed85da0ce2476c4e90ddd0f9618f83e491d307840b7431f863e0cd2473c2990031238e13d85c091bf09cc14848d989ee15c42de48cb8542124421e48c9826223ba45fc13104591ede2c8827b0f6d22b636d81330ce916fe2c885be91530a6421b48a583ae1432446c29b086d2216279851890f7107c28e84b9087a21de14c82c28f6f15cc3db45bf8ae216fa42dc41b089d122e2458174908719ec41fc4e105d513b627684d905d520c62ab835a901b078c14145ed8bda0f9217dc443087e0bec159480b807e08323ffc57b0a0a116a3fcc02700891fae0fb88ba8663068419882ea81bb087c06e82ea8fcf0c3c02a47db8a820972319c633070e1b223a9c7db0ea618923edc371070e18a23e8c385070218923e7c35d06be160415e47c98ac610842ae47c5818a168c46547c3842e1ef62cf825a8bef09940f681fd0bed1e462a787908f67158c22247938cc212fc33245f7808a17ce05f825888c718d409a864688bf117c2a584628bdf134c17545e784d61e4a2edc38110b517662ed85d885c717bc17145d78be6175a2eac5f30ba917862fb85e085c7179c171479f84921eca3c9c2170f9d1e161cc87ea8ef311ac3f34761842e1f22118c21504611d5612287848e9b158c3ff473f83b21cfa380c8df0e0103660ed88ac80b3036402c473b8602146a390c4f70e711ba613086e90bf51c662c082b908b51c4615c88848e1f01a445b401d803a06422dfc4f70b7d1ba647386048d7f120c24486ee8d271ccc301467984a208ea311c55108b9173629d84348963022c11e43db8f26090a114c53b0451080610081ef00890f660d0825a8663168412d41b9834604b2073c4eb09ae0baa06dc3df0b8100ae073802b01b619bc0dc82610c6d06e60dc85cd0c3906e619785a50ff2091c14882670f2a19b206dc02b01b606e425883310b4a0cbc1ec81ed03fa0f6c0858044811b1614046823c87b7169419783d9066207b40fe862304ca085c43d83db05ea1c4c1b3836906fe105c3e886288c470cbc2d283d9066207b43fc81fd048e01142ee8083101a15fc1f886218f4a15542e545dd848e099414843a7874e0e942e545a785fa0bfc0e64331866212c63ca82610c750cc62d2832f07b2099410b887b07b60bf417f81cd033a1cec14941b981b6098431e40db8056036c19881b88873021c1ae433184e21e5430181110ea906e601580db03721d5218ec02d017506e63ca8695042e09ac06e4111842e03762d081a504b5036e01580db022203740fe81ed008a06e40828271063a0a420dcc1ed03fa1694197804504e2085c3e7862310f615442a08587096206e41ea82f9088a0536404860e81bb036c13885a5065e00ac06e831d051a1fe40a6431d848e053212fc213029f01a4113414d8b9a2362088c0db005604440a681ff0bb9053601580db04e205341bc862b0fb60c720a6c11104e21694197814d029e16243ca86a30caa169c25c825f0ff20c76123828c84bf1694197862100d221f419a8339025e04d418d831d053220c434f869b07aa11042c283a50936123c15e83a306b5053e2d2832f05261fe40898105029e01142bf825f0a06172438882f505fa149212fc5cd0c5d053e2e68632829b09c419785a5048a0a3407c87f90f2a223431041118b4a0cbc138821710f60f5417f82fd05f203740ff81f703da07f43748665008a1f3c1bc8105017e188c2a8854101d206e4031844510fa04d437740dd8b4a0cbc138821710f60f5417e8831025e03741468245048e18ac088806310f9044606e827107aa0bfc17e81cd1062048c17a825f029e04440a640db81b61e5434a40db8b4a0cbc01588a504d6085c2cf825b04ba1f3c43d81a10962035c06c80db01820f5400382f905ea04440dc804b0031044608881d08377137c220411180161de2015c0e70bfe00ac475869281cb0df434b402b81ca00ac08888eb0d0a23d42d2832f0ff206ec31c826180d622ba0ddc26504c209940dd42618eaa16840d282610662071c25c84d309ae04bc34784390d1906ee0f681fd03750cc63aa81a50b4209840e6411181ca00ac354837d112e18f43aa81110f2a1a5413581a50b42098419881cf0972134c26b85a70d6a1ac4299848710850cc6135837d025e21f403180e901822004358848105360b06198833284c309ac13040e581ca0b02256c3df08050b0607385fe81bb) (ReplayFast.packedGroup 6 0xc06281a10076275c10e85f3014e1e4c13581a10be6029c10081e10006031401d89d7043a109c0b0812d025e094447e86ee84a309ac0d085f3014e08043e181cf0dee073c2d289d904d6000c06281a10076275c10e842702c204b42c180a70382159412885f3040207843e180050bca12fc198846505720cb43de855c84a309ac0d085f3014e080400180c50076275c3e18157095613340888330814f08740b085830bee055c05383d50576250c11d808704a10f5605381a1007609ac00180c5084e05840ab89d113ae160c2558460814f09ac00180c503420874213816102ae00ec4e881cd0b061f0c2fb80a7057211943f0855303f219e2053c3d5043a068413585f30b06058400289430476029c04743d5834200ec13581cd0b06058421381cf0b4a276400180c50b4e0f5417585a1095e179c266846513ba0b543f349dd84d6000c06281a10076275c0ab89d10b4e0bac0e684af095613324edc58302c2250c051823a910b00ac32d43d58b4e0f522fbc26b034217dc01d81cd0972073c1ec87bd8b0e16a22f2c47f097e168444284b68a1f012c017433183ae143a0e7c003018a073c19884ed0bde1be2198c1cf04d6068401d81cd06621be42f98200866316642f241cf84d6000c06281a10076073c19881cc839f1ef424481e1039e229e09781748f7b073c09d85fc839f09ac00180c5034200ec0e7833189da185201dc003018a09ac01d833082af055c453479384d608043c987e30f7a19a24ecc26b000603141e78330886b07340e384b9025e10d24ebc13f01ce073a2f2c21d034209ac12d42a7827e13ac2f24079854e01e41a347bb85fa16e23d8c52b0b51031613580c50b461ec43dd49d58aaa267a4e9c52705ee14824e8c5ef0399273e399868086970f841a549cd8ca6272e4138680835306a412d49c980c622ba482c445087e0be448249c7899e10fa4e2c4c90b5d270e2bd845f08b61544213878b12e605924e0c2470479229e10e84270276229a2f7c4e50bdd20962b1891b0879201e3e382a50732246a0fcc58503f117662bb85d8804b05140124775848a1dd2198c21d06611fa6403882483f30e4c3f44031848a00c200ec1f900391fc62b187f0846f153c11b49a3893e268a443c57f110d256e2be895a90a71614429485d883e21723d4c55f0f51232e20f88ca91ef0da447b484389da210a42cc58510b126ce2c289b292bf12544af496589b6259247ac8ed11e91ffe21287fe930f16844c347e7806e1f9a4dfc12702cd05be0f4816e88db106c236888c85f714fc2a582fa8093012401949bd809a00ba424c2a5068d15d626c85b886df0dbc4244093812602e2078c26301e215d249cc4730bb324e41a74025893e0aa401285d9088124a60ae8583125126ee10b823a803b050400e405d8b0a01723bac58302ba12644dd8774900f127c40349bb8ab2152c43247f1854a127c3f84929892624a239bc269052114e626a85b88833106429c8737088508de2ad823706c900c63aa815903e200c400581928063010401887549373085c44349b780ba08f244cc273113126d6239857389ee15ca4d9c32901160d924d8c46d10b526be29a834a8a2314a42888526935b167c2e4466f84ee19ba234c4c1026e11a24d5c3cf077a0baa15ac34705f20ad24d4c533089d269e0c9800b033126960a0819a90670864419491392260d3a012c02505520b6a4cdc4c50fc5017602e899a934700942f4c1450335176617b83188b7f17642f4427f84fe16fa4d0c3010805267e28185c888d3106c23484348113086c04480448a2312bc2884089811208f24cec02d0335266e078808e93330fa44cbc59d0b95265610c8161047d264e01980b8932302d400480b8931f000c0b344858432001a114c4850451263603580650c4d216610d88589317051428dc13d000d11f623e851a93131bcc364884f0dad15ce2b983e1089614cc2de480381d6200a1c1c3830139261e2d182ea930b19ac4c1c1310ca5260626581370b9925fe265897d826e11ec2e648b780ca03f41c2809c8483019445b42038496080c0f88045010609024bdc07f0edd25e60438585071a1d724bbc065115d25ce2bd89729247160c4914975897e1f8a4b9c5090b9125c61bc88968f4709243d1491d857224724b7c077000d25b61248083017125ae124870c81db02ec07680b6866f0a6c1be833692d305742c182490475259e11f855b0eed1e862bd87a0886f089429d843692cb123c4b1c41f12c3157c21e495f89f2109438c495d89f2109422e477d8ac21df2495c55f125522ee08788ba8c4315fc148828f0c42177a450c48f1141248615c892092b70fb42e347c78ac61f1a4acc4ff0af617224abc91306952556108890092a707ec29049518a9a0d1a4a7c58d0b552536032822c8b9b1734112462181da03bc3104229853608a24a5c12f045912ee25d858b0b5125260048013032d251e03180968e4311a42b88720928b11a439049438432160c0b08242880f0c14203494185f20ada49fc13102e924f61ef8406811b0d8444d855b011924be497843c927704d434f49398a72112a49bc4250ab924d603b8347001a02da499c2a70fd924c60328874925f005c159477d8efa24b6268872289170794245422980d208a2495c4db0b72204c2a8843c91f3135447c4929883e11823d4c49d0f51)))) (q (q (ReplayFast.packedGroup 6 0x1941e8864483b71d5c2ae41b18556110a070c26f04b901e62b4856d0dc60c842b384a7083e158c42b800902ba124c3fe87570aba20e437e845d0966022c4e88007131604b422181db0556168c0d840098ad214c42b380790cd215ac2b786630ca600244cc824105d60f0411380690cb500262b480790cd215bc329856b0cc6002412f865b01c219843f086650452167c2e8c7950ca9097e03c825f0cbd038603c85690cd215ac331856d0cba15bc329841f0ace158c19089bd0caa1e54004c0790cbe0e142b48669001215bc329856d0cba15ac331852f0ace199c2c982410b960fcc17585d101c2196a2e8c5930ac20f443dd863504d20dee4368602861315b430542418b36228203cc241061216742cd859f06f601e4004828100561cbc34c82eb079221b432044638e1e1b2a184c00900f209041bd828100561efc2b6846307821b2a120c0790ad20c242b48241078a193a1eec5690ada1b8c253841f10ae159c2b183210712157410d8219000e0abc4fa437b80f214c41bd814f07b9118e2b6856b0ace1d0c36e878b1332235a1eec3dd0b26166c2ce872f0da90f762b683dd0f7e1b821eec7bf0ada0f0c365437b8ad21bf41e183098e1e1b5a03cc70f00f1097e034852f06f5025e098848a80f302544f580790b3e097c4f580790b2615ac2988309012e0f742e8897708c608922e8c9eb00f2164c184859f0d4a21b43264097812e1bd21eec9eb00f20c242cf859307ba1744322886d0d390f7637588b70c990c2618489eb00f20f744f1859f0f2a1a7a35fc48d09061b021eec30913d601e42c989fa861327ac03c859f0b2615ac18486f50f2a1a82184c9eb00f2166c2cf859306120f742e8c717070a166c2ce82ab0b3e15042a885d10d7e1e543518697122e27fa35fc46713e210f426e82ea8ba30e1441086068613034437b407993d614c403c86cd0612240432043098a6223fc004856b0da215bc34382290da60e142b686cb012a0c2441086ba8613107c248881b05721c640b087ff04be099c06087c50f86001c175830901b10e0e15c8491083e0c9c194800705d60aa446582f70886002c16d409792ee192203cc3a913d601e404b89fa845313fc3c540978a620f4404b864510d61b9204bc3d1012e08a4032822310ea1b02114c9e30c8d025e1e8856b012e1bb41c18648812f0f442b385d107160ae4114874f0d7e0fcc1e885d1070a15bc04b80fd079a23822e8c56d0c861b6c1c1c065044501e64f5853100f20e0c480864c870715bc2b6856b0ace1b9c1c285d107051b9e1e686e70db21a2c3c585cb0a0a0fcc17543838ac615bc2b6856b0ace20b419083cd0776267c32480fd0705267e20f88e100ca21d44368685137a1a5a470c2eb0c722286282878a905b190c49886bc8ba315b42b585d10dce1b641dd89ee8ba315ac25685e50c9112b620f84910f8e1354273812987760baa03cc5630ada15ac04a856701a20f4437586f50dc201e419086c702521be418286f70a0a17441c284ac8253267c20f84ff091e157422e878b025108a615c84ff092a270a004c00904521c3c32d4229801227dc1e183a90ccd00264fb89eb001227942b686ad07da15ac359856707121d3c15c86a9105a01941e2863c80131c3c1d4807b0ada15ac4fb89eb012a159c00488e104521bd437086f90de213fc09a895b129a166c37b42298ad6159c2c988a10ada0f0c114491d90be19d2470c56d0ad6159c47086d50dea1b841ca891c91c315ac2b3859311c222861f688a091c315b42b586dd0f421b7a004c0090a1e0fb447086f50df213fc2e748e187da164c450c5c707861b4427f86d28a1f0aec36e88a10dbd0026287838f11c200241e186f891c327f4368450f8d961b7c1ca800880f707a424481728013158c152830d09360b8416b850f057e0c841f683c5068e1ddc004805700f5143e3a688e10016143a4ffc4ff091e147c18082c693fb1b2c36982b9114127ee29887350de127de30689f90c0926f62cf89f680f30c842b182a509220e2c15c82dd05ae01e44de41018202026a4fcc101070a026a155c2ab05d527de10b855c93eb27241a347178a56124420f87170f8d27ce394869693e3123424486c491531384183851e812f0c842b0852d012e018c03283d1068e191c23188a893df0ae424883cd0ffe0baa4f6c14f0dad27ae2b4861693d3172c2e483f90a0601124f3c53113b11886310878a93cb1c3c35549e38a621cd24f0c70f0d7519c636387710ce1275e09789d690bf04c442f49df84ee1dc21c1c6c30c9201941c148c98fea232432849dd8aae0cf422249d9829e1b524ebc4b9087d27462a88143087e12e43d843a98a5616aa067c0e90752033a4d5c7df06bd0c2627589aa803f007c151830905c126ae0a382ad08812146034885091fb01340298198911f1ccc32a43ad875a1572111c531044508a635e86cb04521b6a425c2e907761bda422c0150ead1f9e47a867d09be1be23f0c52b10111ef636d84e90ce91e4e1e886088def1b544d5864c8cf309ec14245f78b0a085c422458f8b1e2022261c4c30b5d017611d805d047117161f085c48be703f420245e581fa223a2d0c5851095159613e872a87b3132c3bc43d58a7e16e2198c135102d094609a817082af04dc3bc40c5839e09ac1ec85870b55029e36780690c5900ee0ab81cf04d6) (ReplayFast.packedGroup 6 0x2c42ac85470436001c2298393002a004c32c8443060a11f43304303810e0e3449a8006814f151c2ac815d014e1d5a14ec0530bf9007e4358309010e014c4f5838f0f42195c332865f003e198423d829d0cb20e0418282c305320a6c32d838d0f5d0a760438943071e014c4f585670f560e4c0fc89790f3a0c0c2ad865b000e0f7c1fc824306f2008c0b1804507061d6c31a401f80a627ac3d08087071e19942c985310ace107c2af83a70cb60de400f8659090e0c1411282c3025e0a64222840309720f7c14e401f8726007a00ec56d00a619740ae824913d614b42b3838f047620cc03f80830ab2151c00387bf014e007436d867508f6130438e4223876e0baa029c2230ade01e41ed822300a627ac2958567048e186404389c11286215c2ac85470aaa156c10d852f045207e44f886210daa1b4c30e88090d9d18862958531044e01ac3a2817303c20a342d5867d04e2193230ec52b0a621b5400386d3044e218403186730162051c2d4800d10fd18662b6822310dd14be043838d10450e9e1c683a687b7002411183a9875218c21d1c0150885088e2b785310746088c1ed866f13d6164c029816b0ade14c411289850a3b09cc3b843db93d6014c2c989730a62159c04382470fc220b438d422380a60024298822304e61d1430e4241848e129a111c3a313d6164c2b780090ace187c120869d05d61eec2b0855f0c5a088c4c683d30c310e8e4f580530b2615b400485310e8618a4123862104e61d1433a40538012014c18483a3072217e21d1c7690e6a157c20f842b13d61694184805306ce14bc298856707460e341c98663044a1d1409783db0fce111442e829906661b4a1edc531044a04bc306855f0c0e0c1428e887708890e8e2af841f00a6002429882250e8a04bc30e84e91212111419f83a280a715bc43580530c02159c4f5830907da021c3bb835d0ab6154c1ed47af8b260c842b0834700ee01c40038757113d0e0e039838280a7014c39ac5310e2f089409a860e8cdf1cd434640538a561c5c02985ab0d6d014e02983090e2e1abc4f5886b0ade1a0c00f86a90f5e14c4113806b0c7a1d1433747af8f5e1ad4247892a8f5f0de4410451d897213a4479851c8e2f014c38b87698752185200fc087057207e43ce849110360c0c3ff832702c605841fc8007008a007c17547178c1a157c2d2841f085614bc298837900f608943a2812f0fce1114366c2990665198e3d789f0895b01cc00d8383821a02ca029c86b13d615bc2b6856700a61ab434183a70d55014e43589eb0ade14ac2988567095a1c5c34386cd010e014c36a83830a8a07e41af86bb07f212341c087690da613fc24782250e8a16a40978673097206ec10082990f9e148a1c1c56f0d0e107c4f583830d761da4331848f0da5014e366855f07061aec3b480530da51da61c0882087070ae40fc849110361ffc0b083828e2f21ac2b7856713d60e9c03c856f0ace27ac1d3868b07a218e436c868f00a713fc26d80528db307a443143a78642143c2b1841f010e1d5c2ae859b074e250c3b4450f8ac61fb2256c9eb0ada15ac36586d90a1e12b438b86e08db315b436c886f87521b8236cc1e90ada1b641e888630c8521ae00485f890af091c3f0816304711fb615787ec9063057410142a189220ae415082dc8d3b167434e43a78ac60d1c1d382aa905b0a542e5804b0fa51fe610485288fd3057410181988fcb0abc0a387b28fc3045c08380448f9f0c0416447c9810e249238cc49712a5014e20f848f12ca1c6428f852105f2014c18a47ad8abe050c3d64085816a02ec04287f88f8b043402247c384da16e2386c2070e191efe0ae879f008a15643d8c5090c451ebe2c984ff091e136c4f4851f0f07014c290475980e6001a397c16108c11c3e0aa87ae8dfb051401a80188deb1f24155463389e60f7c2e744b3803602ea1eec02907b9118e014804487bb043405d438f8492057411c40a789261fa2004c531001215ac259814f0da100262988009014e15bc0a7868684bf164c2e340a78012097c2b783c300f30ea434840098dea01e4259800902ba097c298856708c60fb41c783dd09fe276405385310c66053c36946338012124c322853113c2121c11287b1025e12e4437844087bb159c004825f08c614c43ac83dd13ce029e31980a68c8b0dfc48746338a5614c4113880900d21b4a1eec49707b9029e04a80a7044d188e23287e508b912ce37a83a904be14c41138065078a19321eec62312b501e637a85690a621bf44f685690ada1b8c004815d04be02542b3838906421c3c36486330c8a124c20f83dd00f2117425987cf07ce1cba322c5310de6120411286450f611c3e1c48499057211843c184250e5d1bd638786f4871f0e3c24c82b910621182231c56d08c51c3e2b6825f0b2614c43df83c3029e1b2a37ac5690a6227b41e1825e894f164c310425f8a62053c304825f0ad6129c1d486f48dcb1354222425f8752097a331c52b0a6208944eb85a884bf15bc298825f0d220f44480863884bf159c00489eb04be198c30a824502ba08ec2aa82410dc91b9e0ae89a70ead1b961e682eb0d3b0fcc2e5466384be27ac00480950ace1d0c0ae8245047608e42aa821b011e03d42e5464588620b1212fc3a904be18120edc493083e1ff40ed44a78a620f44480864884bf14c44fc86eb044e)) (q (ReplayFast.packedGroup 6 0x16141b2878d0ab6222411140bd81b602ac05e848506ce1a7236ec47712ad1a761a8860a890b0e3432080ff0cf217dc34c40bd806a0af406d80ab049212141ce80750a561a7410d8767017a1a5234ec24900ea14ac36e869d01611b7612480210d731e1c003452b804e04340584485849216141c6878d1112088c10b852b0d3110ce08187c481b70d9c21980da858714bc36e40db865e0e740438585006a02ac1b384850586018c35c821701b609ec19ac9710c75036e15e8335063614d406d8364858700d4055832f073a021c2c282bd04920d9c35c855b043608641b283df05851ae60558249065e16841ce46af92e21922242c32f073a021c12486af00de01cc24285850f3208fa357c32f073a021c15e8223043608640038249004202c4086869d82061a563c480448a57164447142c3880a03e42954223810e1614124823f0586088c0aa852a8d1716643e14671842e096c11d866983b226fa2d9c599042e16ca311c1b50c1502ae30b83a70156181230ec10301d102ae306861701560a76043829c815702ac30645b3815a1872055c0ab0c2d0a86331861c815702ac14ec60b06ce06d61f083508357095430440cf8c8625c436540c385421952056c26f0b32096c0d58708815700d42c2838d07260af405580ad0ab6086410b83650cbe08e40b38043077e0ff2056c0ab0b0a08f2055c03507260af41c68585015602b4067855b0436086410b83650186197c3ef82770c4603a2067c5fd071a033c0da865f0b3216cc13685fb01fe21c414e86728b67161433141b5819e0d9c01a8393057a0e342c28669036a030c16086710a8615142af836507be1c242d981a3096e13cc2e185bd04f614d438546718b0a0b04121812b064f157419384ed0b7119be27489068cd316142cc826f0cc7090c093825a8ca314e438440cf815600d41c9838d019e194432fc65f0e5609ec14e86988cbf0a743204651857a088c2c285990486059c02181d904c61f7c39380ca8c431cac2fd40cf815600d41c982bd0446188405680ab0b0a06d406780c30c4700e400340cf819e090c02181668c4316142cc826f0c3b090c12d81d902cd14be1f088f68a5b1ab41f08257935e14ba01ac2570d5e1ae401a824904521ab429686950b2214ba296c52d006918660ae85678b0626ea12bc5670c19034e109859104f619e439980d304ad159e01a8617045214b4298c60b0f6e180a297c3e102ba160c2de84f304761564311452d8b06057412489ba8a5702c40108006806b181401a860c891b18244b885c50c85114e30488b50b8a1b8201ac0350732114c304447d8b8a1972229c36708670e4c12ac8c50c1500d601a8254866722d43264035806a0ccc14e86170c120e3419dc33b080703fc33c86028677190c3db863a866700d42c1821706650ce617c833886670a7430482b18ac20eec1e6833b05610a764b885fa806b00d414e83330c2e18241c68341916a1b843db86a4866700d410b85830c120d041e783bd0676261c49b82ea85431edc32e429d8f2600d601a81b504ab0e9c30b41b584ee09bc06186690cfe209c35340c38182195432882130b2209ec3948255036a0a0a060c60304f620342ff40358c2e0e9c01a80c10abe0fe42fe40c1865e0e7404380c3010e250c04385410182001c2af85410a8e0cbc150829d02960efc1e982ad82220baa01ac32f073a021c01a80c3815601bc039800700a7160c4ca4035874e0cbc1ce808712860cbc1ce80870b0600d410d832900a601840618706806b00d4197839d0b0617f416084030ab2083c00385a506ce0cbc1fc8745044a04bc1568339066619c2201c3db07f31afc38b853b04261a5c34f813511190f6e20f855d064e23e42dc42c18b2e16543834035865e0e7404383670b3203044a1803484430a6c160884c806b17f401a853d0442181c1d4c48d02e100d62cc8217065e0894097800705420a7420f8034874f22d430a43838036001a19cc96509b60acc00b885c866716e41df84b9086623e437783390d3d0c262cc85b8858702a411e42b180a60baa156c2ad05fa111201ac5830aba0a8418d801b006a239c19942a184be1f3214ec01b006a00641e982b084bf160c0b1824284470ca404580610fbe26ca03cc21b0652022c4d5806080a7165449b401f884e1cba00ec89b06ba03cc07780e8801300242b58610801315bc004856713d61d0c00f852b003a16ac348401d87da097c1e385050445002600f89eb0ace0a740ae801d07da002404382490722259a004c0090ace007c00e89eb0a56014c2d5863080a70fb42c985ca803f15bc029801f00f1014e14e801d00a608a6043838e80a7007c00483a8803b00242b6862900a6197412489eb0ace00741c786df01061efc013870c803f15bc00f856713d61d0c004861f00a6194c2c982290d0625cc120c80f0fa6172a114c01f0ade1a2c2b7856713d61d0c004861f00a6194c120868507021e84114868f0d1a1bfc18282a10d0e0a6c16142a187a218e407f85da84830e4c15c802d09321c443ff82df05e60bac1f9873084531e84347841f0926157c3d6866b03ce08a43428381090e0c1443d422989260e4c15c802d05421ffc34e82ea803f27ac2c980530ada159c435801f04521e2c123824112e613cc13987e1052a0784418820d0096197432f8665010e27044a182390172) (q (ReplayFast.packedGroup 6 0x741a48035007617ea00ec217015a006e2fe801b0806006c2fd801d068200741e887010355007600e83a680730e04303401d87a2182400d865f006a002c00e85550ab6214c30882b907f2277c060401d8036197c2c2803500f2021c00581030c2217fc13b82c1009e0ae400e8039008d013e1fc855f07b5006e005801b006a0e9c06f803b92e21844304860b0b06085c04382430eba0c8422a82228037037c2fd800b006a006c30580350b0a021c03c8611020622d410b825f0cfa00ec1358007007212b402280bf0c39006e305826f042e16643e58585010e01e4027825f008a0434059801b008f250c003400b80161832019c585010e02342d080b7039e0af2005c605008e00cc005812b00c601dc0b6815f018505b62c280870eae08f2095c0470066002c224803502560d0414e85470b4104ae0238033065e112401a8561053a0b3206fc36d0369011e00582170b42035400582170b42188a019c04702da00ca023c033008e196c23c80cf01be1902023c00b008e1c0412a40478b0a1f22019c00b008e00cc10b85a10e02114a023c00b008e00ce3048449006a0de409580330b8a182a019c0870066168405b81cf80461d5a023c047019f25c43044047808e1e4c3204047806a002c10b85a106f211f41bc82170b4216642d284790b8a033c02380b5017601fc48e85e7039e0e0a005c00b0c090a76043829c8147126c403400b8146002c0b6c06302da223a005c0a300160a842fe80350c120d040438449053a158c45a86a510ce1bc2150c0a300160a8404382cd8c120f4419d42a18146002c22480350c1215841e8833b053b16143ae8321057a0d7c1a383a5059e0ff407780b28147028c2fe42238b3215842ae41a18ac621220b6c06302bf11e408fc2270a76113a06fc0751112031442f86728147028c04380de81470e9c23c885f0146037e31180d586da182a051c4490b0a03542ff404f8b0a013a005c00b0146036e03186928147002c10b80a3116a25c433380ad0c69028e1bc800b0146018c22489710b8a036c32183330b0a035445f863681b722d410b800b01b602b6056888881b7018c44480c5117e19f2005c60506f2002a06ac59904da085c150404f84de16ca005c5c50016182a023c0f9021a21c433c86750d3616642f3400b810e161422480d5116a25c409580db0016193431a8217008616641218167089e198c29d826d0e8a18da005c00b01be021c2c2803500f222d44b8812b01b6193431a83630c96057c05980f9023e21c402780470c6e09b42e0415f8892021c2c280351136121415e40df8892021c2c2803511360af403c84850166047c020805105c2005c3ab80de81b725c423c86348017021c2c28449006a002c02180db057a0b5405980ef01d60d7c2ad8553048626fc131812b865e197a06dc0870b0a0cbc01a885310aa0d742ad87df048626fc131865e8017002c2c2803500f2021c224889b057a0b3416a80b301f2047c02780470032001c233832f116a25c4326863506c6197c3258871093618dc32381a104da106c21a400b8b0a00d403c8087089204ac021800b057a0b5405980ef06be156c06d400b8b0a01e4043835d0a5603bc00580b28257161401a8079010e112444d82bd05aa02cc07c811f0cf2010406f82170669037e2c280db894a1614224800302ce090a06ac0db006a112401980d500461d5c06f846f0892161404388b502be010c01a80330486059c095816d059e088c14e86770c1d0b4e235844e853b110422180e707ea0b4a111c29d064e232411143278abe110a14ec67d038f199c41386a482db161442988550a8a0c6c14e8223119205b433381350de105b613b832682bf010c10b824302ce073c056867d0cce040e0f1813102d9037e01a8449006603542c28079090903562378035089200cc2c28079010e02cc081810d008a057c2c2804501f222d433c8665048607540ec80d50caa1a9423c887106c6113c336841b007209dc47681d081ab03e406a80df007209ac0e340df81be198433bc46b10b5037e23c887110b619da06ac2a908820b8400c82f701be03544c3825c8ccb19e410b83a70caa11e443883630cda1a8c01c82770402170627181d088df00d422480330b0a01e4043846f00461d5c252452b810e1614429855b094b001c0908242890b008c043858502be118a237c4490066161403c8087016603e4081810d008a16140af801705c20d96180840884471ca4111865508de1a7a14ec6cd0885036e01a84490066161404380db05aa214c42a889b06ba156c02183df0fbe090c4df826308ce0d8c22785330836170413d86a309361a7a111c72902e2195206dc035089200cc2c28079010e02cc081810d008a036c0afc757000e057c12140db808a03e4233885b0b0a226c16680db003200e4111866110e219da111c46709360d8c11140db8892003c06d814b094a22d40d982010a261bc447a82770cf207340ce869e81b704bc233849b028e036c111c66510e219ea06dc4f7089614ec1124033810e161415e88531136156c021803f020602cc121898f006500d601a8616817b11a433f4035806a1832012c2a90dfa009410389a2806b00d430240ab804201cc29580b10206011201ac29d01b600d41cc8608806b036c05580bd006a0f84242860a806b02f41f083df006a0af4055860b0492) (ReplayFast.packedGroup 6 0x170e152894b088917061e482268b7f14ec11345bb86360d3a1b7c06506dd16ce2a085430cd2240c22645a3893624aa10ac215046514460258041062214421a8c5d90c660d422bcc4810b9913d639d82da861309a4184441d89ea10722a9c4bf0aa5145628a88148aa711ec40b447589ee11d43a442c1893a0b020adc15b0f6115163b5869e808f126c023400b82321f8400545318ada11dc227452d91d61802295c4dd0a5113b634583bb09d912c610d84b0895b0aac2564485827a064a21bc4ed1086134433d43c98422084c340435991f220fc26886ee866f01a419b42d589ba126c28f42cd85f2139c4b142ad88e2113213ec7250d2108a632683c90dd507ae2bf8832839f12d41ac41538b7e07aa096c153025904460e7846f00760e9c13e8111039e00d41144285925e10fa114c89704f60df43a84111855a09f40e783a7007608a41e381110cb20a0e1be88968223136c415811084fb08a401d83a7039e0ab42af84db093620ac21f812f04f5073e1d384850451044616a849d039d0316062866a818700843ab403b8c12183c2fc83a7022208a41568485007601ac13d8337026e030c303427b80d608b2061c30d07360a0c14281e101f2105c1db83df0b8613cc061852484df128429341118c1209f4300827b0c06183c11483a70bf209bc0888484855b00ec3094111842e00ec0358613059a08b4464826d02221c7a137c52d0a5608a421b813704de0ab221bc43705360f2c31f452d80d60cdc30342298ad216ec140800b0452189a135c5ff04d617ea295c21708d6120c24086c312d2196214fc29f05d512ce1928006895b137421e44a58b46157220ec41d0895123621089c684430a9424f878f0442247a19ac017000d0b361cd8249005a17dc16182cc80bf01dc259403b916600ea00dc05f003500ee2b4803b0e5a0cd4300427784ee17fa19ac229066a0e9c242c3cb0bf511f630c861084df09bc1368636866b0cd4237c06b0d25114e4208654818315e406044038b06100a0edc56303b510d62bf879e803b04fc00e43838b0a0e0a153c563054d09062be8240880709143f441db8b06076a181c32106050ff62bb893887f3160c41843f5873224ca1eec57713610f6e1c5892081c316640704383848e1f221b1c54513b90a9e21182a6806b157c01a42a18b0a0a82111c401044506d62af81b4869b15fc492401f8b06007a1a0c42b0fcd0cee197884a866b01ec12983350bf10ab61e583c7076e0ab431b403b807609ec30185f904f601ec19ac5f7066a0da4305433986920da412a43358bf209542fb86028667184c03dc07b0bf90c9e1bf809885c7161440e42cd857e0b3216ec02701750b562af849d09b620ac21e42cf8a9612da166c4a10ed90b0e2c18864845316ec140832f04510b0626f852885430ca4045835e853b0d9429242298452181212fc13502620b8a12bc33912c908a6306800b0c1221442fc4223870a18ac313422180ee1dea0e7c8ab056506d621086e482bf11ac39c412b86f21204110400b9126002a086c07112dd03b61f0836d080903561dd82aa8187134442140c188f21142005c00b0c0100ee13e8600806b13a43454033856a005c1a3402588da1bca005c00b0c2d00762af866e801718341d3800b0492007401282290d5a0db429640258016092401a86b300660afc35683e106da1b74354803b0c7a030429f854d11b61aac4998025005a09243b786b8818309241f0836d0dba1aa43c086ab0182009603f8083069a009429a88d90d6903060168249011b1e3405b876f12dd00ee1f088f707a21aaa019c6b3049200d42c2803b057a161401a80c10cee1ac200ec0330039013e249898b0f4500ce00582290c160db41f0800b049208a412b401d803a157c2b08033009e01e636789710c8d00ce00e85610a7e002c01a80330e02188a019c249006601bc0464025805a009200ec0df0039009625082070f0a01e200ec025003902b601682a5093e0b72012c5850c150076012801d0c220354235860b07c2255a03cc7b5000d00760058249003a021c03c802d004a1e34061804f8cee013a00ec00b00f200b40128249006a02b404683d1057e182c1f087b7003a23dc34c401d849200b4056842b042e26e42cc826f0f9601141ee80730efe007425088f70da61b4406dc4690ce500960058035004a01e406d82bf0c1e00b4124849f0e1e0b7415480070eae01fc11e40db805a092401a80870f1a030432380c312e21b3a061c08706421dbc18140c1849200b404380b9047a08e42ad875702b20d7c40289a280f3002c1248035057a00ec30583e10e0a1a72012c00b006a01e4012860e811b092404380330f1a1d62012c249005a02b424f870f000e023403982bf01da0092056c07f00de02da046c889006501e60058249006a0af401d80790db61bb436083e106da1b7203cc0350016092415e803b0a6216641378650808f0c4416f403b810e023200ec0c5000d002e306800b0c09006e1d8832c80170e9c00580db0035002e00e801b001600d4023807501be00ec3214047803a006c00580470e021232027c6af0da1011e023821713b62222023c2c30da1007600d800b006a0d242c2801d00ea01dc03883210eae001c023862104f6276c35040478446109c01d8648803b021c00d800b003a197c039806f000e250c308401d8016))))) (q (q (q (ReplayFast.packedGroup 6 0xace18582b2818f087c12e80c700891a9e39486a68f1f127c3c741d583aa05a23ccc4a1061a0b823c5c8b90d0d176627b85d8809f0e3c03f804e889711dc22542f3887a0bcc28f450787d21c72167c1d3059e141a256c37107c212b23c4c36d0d9506a61008524823b042c08e804481c309a426885b907ae151c0d480e085bf0c3416f46e989421ba23c2c265051d19ee1db83e7878e0baa1aec39b010e19ec15c835d02c60f9a30cc03f0c311e06123811b0c7216820d8c563091a06c21cac2a50fe619aa1adc3210b020ae41ad84950729133e27c84ce8e3b15ec38e466b87820ed417545b18e521a6a2cbc7a70b62165c09785990e5219ac116477f91061a1a3bbc001000a05223bac4870cb119ae1e9866a8e4f15242aa879e8cd71a64035863a8bd7010c40545978b2e16542a8855f05d6139c17c84448bc3044430445b18b32180c10985950b2e0aac2a8855f044a04bc2d8844487671c9c33543ad861e0b621d5c3ab07590ec61d883b30ab910762f5841d0bc110e61c8843887cf0e4c1f7804508c60c3c16f4395861a0e541f382b90d860a7c16b476f823602d23b6c491083e1f1a3a4c57d07da2442374c30d0a511b761f685c6895b15c436e437385021ba21a8c37306a10b9617284ac8e5b092c3a440ad873202b2393c2470e4d1c7e250872c85bb092c16e466387261c7a306c2470cc51006122829085ab0c1c16a400b8082002a048c49d01210e76200839c873f10041cf43d788020f5a18ac40106290c66200831887f710041fd4417882e183208cc1190c19047608e860c82130424306410b821618321f3c3e70c190ee61dc860c876f0edc30643b5876a183208dc11b0c190e261c4860c87230e44306439b8736183220ac4150c190c4e189860c88231044306430f861e1832186c30d0c19103e207860c881b103430643ef87de18321f8c3f10c190fae1f5860c87d30fa430643ed87da1832185c30b0c190f061e0860c878f0f1c30643c5878a18321e5c3cb0c19102e205860c872f0e5c30643c38786183208ac1150c190e561ca860c82fb13e40be476989aa1f1a34ec55f09ce1a7231bc269040a18da09cc13904491cb6102872c8ebb1bc435288670ccd170e21085c28ea30b441658346843b099410e474d854a0e643bd474b826a253223fc53f12a10cc625f847f06611d263f08159106a22721a6c24900fe0d323a1c4a113391cfe0b3823a8e73127c41442dd822e0b7224cc1170d41100e24c802d08051cd6265813708d6205a398c55513810886125810f052902b61528563044202b409e8145057e001c1908071068d1cbe21180068e5b092c451472b883e157230cc0830c311c9e14781070be91c7e15c83288e3b13fc2e3462b848a1664134862b02a20a440f88802884b165421284f9096d1c6e26a87f08e33125c10284d109f2148238bc54d0ab6045c3cf451b8732146a388c7e101711c3e213858304321572046c08d057a25e2386c57f13591c2e260897c8e0f09a431b45398abe14e2382c1e5127d10660418238845714ec115812f0831065e124815d032d0876148828f020e21e2096c21d034e04b2380c1d502c90dae033836a8c731d5c04382471321031634080c50c710d6e1c5835a8c2313dc1fe444988922292288c4490a21159e2b386108c3b1874308415b82b618422d9c4490b65065e0cb8610859b0b3430846ff92d6184237ec7f70c210b0e16186108ddb24a4308425784ae1842338c4490ce10ac61588610809f013c30843db87b61842029c0530c210fe61fc8610814f029c30846e78dce1842375c7190c211b9642b861083b7076c308401f803e1842201c4030c210e3e1c786108cd3112433446d18eea18420fcc1f90c211b364b186108d87257c30846b992ba184235ac85d0c211ace4b286108d5f256430846a19246184234ec8cb0c211a4e48486108be317c430844cd899a1842345c4490e9519fe3f786108cfb1d34308467b903618420b1c1630c21115e22b861082c3058430842b985721842280c5010c21142628486108a0b141430844f989f21842213c4270c2105760ae861088b31164308457b8af618422c0c5810c21125e24b86108927124c3084499893218422c1c5830c2112462488610892b1254308467988921cfa0b3c44902cd1436224850c82d311240b4446588ca184222fc45f0c21117622e861088c31184308445b88b61842285c4490a1513fe27f861088ab11543084425884a184220fc41f0c210afe22482be8947112425142bd88920af2247c48f0c2112a622484a8899f133c28f4675840a1274294466f919e0a4a088c8b3022119b612587368cd7091c148466582622532331c02d010e0c5c44e87e086970db41a5465f84e616642ee87610fc10cfe19f8345017519460a384448c93085c12d457584e615d2054c7e101522272056c39901590c5e1c9831681c3011405f80e08c830844434463784960a3a31ac275117518ce1228205052a15fc40787e113aa10d2315c269051d17a601085e8890b05542424093807e012c049462189061882311c0e7120d18862658133102d0d462b5847706a1187624a84f90a410d8609884c50ff5065e0168499032d0236016838d04921614043808c86530ca404083608c3326444c945e784e616e22e2c3c90449141e2cd85068a37088424f87fd0a35) (ReplayFast.packedGroup 6 0xe3c0468249047205642d085470ab200b418b84330eae1ce403c40a98152182c043838f049208e40ac85a1041e15642fb858509621e3430382bd046e0f7c06480ab000d03263ad863b000e191c3ca8021028a089c32680630f5202c430980f9080d02f600486768153005c30240a58ad6047a019c0211349002e00b824908ce11c423b846b0d8a1aa43608025014a002c00381450bd2078410381f3010602ac31f8033107a02c2019c07705f6005435d8033088225c4364891707d6265a005c4770492005c354821b00fe002c01987a50d91002e23b846b0d8201fc10d846708e21b14052856b049201c43b380b101d6081c0cd8199025e056439480450d2e0d3400540a5804a0924010800700fe05e40138021004a001c10d84350d92005c354803300fe086c013824900e21d9c0c186950a9603240d8403382221aea012c24902aa121420c8206802f092400b817f017a06240528294802f02f412480db002e021c2c288590481005e05e80a902f601fc0918221024602a40bd807f017a230c05482490176043c00b812101b6056c05e812f024a1c7c31980250dc6190c36d86bd00d600cc14d8637028104960548249017603e405e817b00fe048c19a80170242056c15f80db0832104c0cc84a305b20c041bc840882470484054815b057e036c12484190826066400b832f017a000c0918125027a04ec250818107460b7444381df0a160b9c15b831905b1060606d82490832104c054817b013e0a520bbc52f0dbd04ee06d82490832104c0cc80bd027a056c2518633002e0484054817b00fe04bc09d80bb021e009437186430db61af40358033053618ac0a0402582ee12b401241778a5e1b2209dc13d065e04bc03187dd115e18d4378846d0d8d048606d82490832104c3cf40a98152036c124841909e1036e12480bd02b21f840bb8294806722d446d86e0802f092400b87550fc200cc06d800700fe08e405e81770899036e00b8755017a004c3ac8180806702f412481210f4e1ed200bc15b017a0924019860d0942127c15f801701b60e6409d82d90316203c171418b8732046c325417b849208aa09dc24912f6127c25080bd02f6062c14c83350eae048c09d81eb049225ec306815b017a04bc19f81170fc21c9c44e81df09e6142c17480f10ed61bcc36d869f073b164448c433f8732192a0a0c7c10a8904ee124811b067d036e124815b017a00cc30684a1093e005c0bd86d30d9e02f4097815b04921de4260867302760e740034017857e005c009814101b60e641fc82dd05b20b8e17a831881b71b4c06d86ce806702f40bd818b02b6092430380330a9a0b8c0a280130946060431980870dae15cc36542e3817a05ec0c5815b0492001c092813d05c6128c36586330dae15ce256879e8a9b09241cec07f047100ce1ce80330ae6001c0ad80bd025e04f425186330d4e02f409e817b031609244dd8787052a14fc2a680a9013e0ad22b9c15b057a25e4303860b0ae602f40c582490f3d15ce256815a806702f40a28013002e05ec12485730e2e02a4019847f0a8e08ea2b9c0bd031611361248294880712b430543f982360e5c05d439d80fe01c40c042418f1a08840c0422b913a1c420c0c249113a1f84058417f817a09240bcc179047102f612480bd0b420e740ad856b0ae6090439687ad049205fc058806301720d9c3d581550c9e02f436f810d08e213dc3658295047a060429f83f9045611321cec64f0c2d090639687ad049205fc05880b906ce1eac32780bd02b60e742018397052a08f4102818105f61bbc12086c10c221bca120c3dd04811bbe36283dd0ddd0bee29f854b05f505fe3d5872d049205fc14a4403805a0e6c05c439d8f5a1eac0aa872d0492100c37d802d017202c41cc8295040a1b4c444839c8f5b1eac0ac87588f5709243d587a78832104a3acc083101e011237dc4030df61cb40ad8249095a235436246fb8c9e1bec2b9c2050f55100e3d5872d0c9e056c124841301061e1c11c817f01620434238857308051cb63d0872c8c97092432582948c9f02f440784348c9725b420944f586e211ce23b84438ad6244a1d1c7e104920b743ec80b485f70e8c17d44038dae222420143f98dbe0fe4371440391b6193a1fcc7210db50e7646d864a84831b1436087210d91080e1d283fa817b092405e87a6818725bc36a40bd8186086410d85550a9e151c107855902b609242098203020e020c0c0896d016202f442284430eb20434031807d002a07c4209820503c20a0420184710482172c2e482bf07e213cc27a839c817b104c08380c30492020c05880630a9e080c0c081f7040a151c2ac815b0eae005422180bd0ae20fe205ec6fb017a1bca1fcc205041e0a041fc84038ee620ec37743f98c1e25140ad419188e60dc42ec415b849205741fc815b03220084013818d8eae1a820adc3f90492056c013818d0dce1a820adc80f02b50886009800682b7160c35085590a8e156c10d8219071e0cd40418087008a056c1c78087009e0fe42018249052a088408d809f01520d1c3d689890c9d1eb6304852f0c861af442786da8f5709243d3c72d0529042608c810900891e8e1978110863b0e6c18e47a183e21f8239cc1450e7118be313862f125a0c223cfc11b05291e7612284010216104c14745ed848a081414745d38ba617b223ec24508f9)) (q (ReplayFast.packedGroup 6 0x5ec14182cf0bf20ecc3c586ce859f023404a898d117d0a0e141817b0786198432d82cf011a1fd42a283b3102217e2167c4d104990a0e2688205049b0a4c08e8415122908a626882e70842157c1a641d3840a1ba20bac37b0bf105a613a852b0e4904964368654802b19ec27d80150b9d024e304804b916617e200ac40b09f61344206852507e2164c16780450096201410385f50e9205d42bf824d012600540ba84fb078615ec3a483cb0bf617e409286cb06a21aea00ac1750afe0fc427d84d1081a14942fa82070b260b3c1e1843b008a012c205857b0e920afc12683cb0bf6201424d82d9002a05a20bac4fb0b2617220b4c0bb0bf205a4092878b0cb504961b58593050605d409286bc82eb164c141830d0cf6134421d852508ce126c25081e10cba173c1f881a9094605d2092c37d07961c4a088c32f0222185c441827b0bf60f2c114875d024a1a420d7c1d3035d15d6475868e83e3092c0f8828c8ae71a4406086668453034411445718d0e0e8432d456f8f2e183a2abc93f0ccd15364758690809301fc024438b86420e2c0d0454b8bea1e7a2a2c7970ca514e630b88390d5d141e28386168a5f1c2c309451b8856185c197803b0c09124e46886148127015c04943258cb226d432e429783ee09cc14b407580ea17ea138c2710bf5076e2b182a50a3601c4192892682471bb4249841f03b61ff409140b5878a17ea013c109017602d401387d88a5701942fd44a7894e26da08ac1150bf51476433860285930c141c082c88a330bf435a45178236113228ac0c10a2a1de2288c24704e602cc3f081ed051d142e2a387da8933113410b8498813703e404d438f827e0e3a278c2990f9d13be185852a89db081424e8245006203221cac49b0ac60e520aac5ab138a05520ddc2fd037610f441280130ef50fd61fa82ea89d701e434444e9800a086c39f419b8b36066a26cc6010c0a005c2fe44298bf2180403c85fc834710a40d184b6891b12742464015868a00544a0416982d21b3a15ac4b305690ade2ca84d88417082c2ff41ff83fe17fa019c0330bfd06ce0d982b6815706cc055422b845617fa054c0a90bfd0ace15985fe835306a42ff44e58f0a17fa271c7e50bfd137e0d985ea843b08742ff44dd83661dda26cc5750bfd135e32f85fe86e70dcc2ff44d38dd617fa263c66f0bfd06e60dc85fe85830b042ff44c589da17fa048c0910bfd073e0d981ce806b00d42ff401d803a17fa260c5ef0bfd039e07385fe854f0a9c2ff44b5913217fa258c8010bfd129e48685fe894706cc45640dd81ba17fa242c7eb0bfd11b643c85fe88d3169c2ff444d8bba17fa06cc1b301b1080610085fe886b1d842ff4037806e17fa0cfc19f0bfd07be0f785fe83db07b42ff41a5834a17fa0d1c1a30bfd07160e285fe838307042ff443389b217fa211c4d70bfd101e0d984ee83ef07dc2ff414983660522106c1b3041906be0d981ae835b06cc0d641cb839617fa0e6c1cd0bfd0ffe27585fe829706cc0a541c9839217fa0e8c1d10bfd09e60d9827887f3134c2ff43f589ca17fa1f7c4e30bfd0fae27485fe8387070c2ff426d84da17fa0a3c1470bfd06f60de85fe83f707ec2ff41fd83fa17fa138c2710bfd0a0e2be86dc837310a40dc4143828617fa105c5970a3906760ce85fe82db05b438340eb80f2196c32e820b01d5085634180790cad02e62b78214808f136c1e183cb008e1aac31e82830d51015e05c805701750ee62ff86e10db61ab43de855f0b2e179a1d7c30d093614a21d1c5630aae0fd43a6439d82f619ea1c7c6230bfd0e26127829486cb22e4307435789660d5610d855c86a72334313434d893a0a1214ec28703c20a7219fc48f05e71374179431987da1c72091c321064a12cc15d898b02450c5e0f083650a510bf626f85fe82bf15ac0af4265861a099217dc595095e12d42dc854704b507fe0ff88e484530ee411440d58d66157c06a825685d316e429f86b8827f04fc2ff42e383420c8c17e82ea82d322cc31641438b2e1dc2026c1430bfd010618a88fd008201343da816884530bac1e3822885bf131428c42dd8ad61cf2053c0a70585099608484168417021c29f8547138106ee0dd85fe837f19442ff40b391be17fa046c1ff0bfd016e13285fe808f126c2af8597073624ac18683c30a52147c1e583b7078e075c1758109091a13ec0be8421082e06fc023820b008a02341f782be808f126c01f851107fe011c1aa835706a602cc2ae805b0fb90ade06c81ad03b21172139c2730bfd0ace2b085750e4509062b8885a846f091425386168457099413986a484430e243a741eb80f225e432e41df8ad626c20cdc4fb0b91066618682b2816f1e0c18a4049816a012405b418b908e19520c4c4f70739060e23486128303131c28b417f904e1a620bdc5950a7105e63a285fc82db1e8433640f3875e03cc1fd415b8a261dcc2508520807722cc01d41558b1616342f141218b2e04820a0c7e108c60c5a09dc11b0521049627d870c8247108c3c741218abe1caa08fc1e1052903ae043838d064224d40b640db872e1dba064c11d0529017602e879081570a54147811504f102a60fd8742811b00b41cd82de80f3182c2c28087049216842ad807907221d5c1af899107de046434a407980f2182c04380bd071d01e603c8607070202a203cc60b010e) (q (ReplayFast.packedGroup 6 0x2be0958495000613e428082eb060e138404584cf05f202bc0c2414b800604ac24a85410b0e16642ca82eb060e13841e9808b1026133c294851f03ea008c16b80af85b600bc3f080af0521008e279812b002a0ae401140198efa04ac24a8015000e05d40e881d905d60c1c27083d30a52147c04681af09e600642c385990047095c48c868904621a6a00cc12b060e12542708529011a0bfc26782a307a6168c3be87bb0a8e052c12d8257059a008c00c82e780c61702166c3c9131a089a12bc015076622dc2fc41d98b2a134417441d1892a0744188830705d6165427c84d104be038429081d9035a02320e8c495002a05f417584e10546133c294851f0e02115c1d9839f05ad05d60958495002a1b0c15c82eb060e0f4c15182db05ae008c1b381338bca17e2095c12b026609cc3be413381aa04ac2b0832f0a2604cc35f8131045a209c1d081750d3e1a340348269076618ba0bac5610b9a12e41848602826704ac0ba81330c0d05d606a81750cc1035600a80d509b6123c16684f9016d05d638c80d50c1d04ce099813702ea09a402341758bfa15840e881750b7212e42bc41758b3205d20e8c16d002e1712099c2750ef904ae00a860702560e041df88970c1104ae303860904ae183c00a837709a20b9c27c8719025604bc2fe813304e602340e880d10a4a00dc18a44cf892e20da1bbc01506ee0bac35d8379099d0dde304801506ee0bac267c89707a513164588608897f0ec423244ab87a6129200dc55d00360972252c3bf05d501ce039806f000d09be103826e89470fe40d444698852112a1ebc4f302be1062068c0d107ad09e6068827880fb034403e403d81a200f2065c0d10195033606880cc81d303a42fd427784ee17ea1e5c3cb0bf5041608285fa806f00dc2fd40e381c617ea039c0730bf5044e08985fa821f043c2fd426784ce17ea13ac2750bf501be03785fa879f0f3c2fd43d387a617ea06bc0d70bf502fe05f85fa88cb171c30b44538b96185a225c5c90c2d111e2e7861687e30fc430b443b8a0a185a1fbc3f70c2d0fce1f986168867142430b44298a06185a212c4fb0c2d106627f8616882b15ec30b43ed8b3a185a1f4c59b0c2d0f462be8616878b15fc30b43b18b3e185a14ec29d0029038607080148273084409c406184360182075c24701d50e562b485bc8093000402441bb8ac606ea1c3c01709d90dd62bb844a855b15ac15642c9890e0b22013c249004d0cfe20f833e84cb0e6c1324141848e050209dc24702750d2e2b6834a86bb12441ae409d870e02721b5c5610989095e2af8256814f0914053400b80161a2a012c49d00490d661cd8780869b123c267431988421da2160c1fb058100c600b803085e310ac1ac42e5848e1062167c5810cc5097e268842483cf0e1c30341db8b7210cc33d41018746076a04cc0790dda0d2415d404980e20122007c00f0202003c4598609069a02620d2c065013103ee1f48616801f0e144598609001e0e1c30383950c26097c0f383c501f5003e007860f06321c2c30989f904d9003e4598609012a183c00781a484db005430a425f8ac60ed407383c5078217ec17580650b85069618c861481bb0f442fd400f8776003c1e882ce801f0f441e682eb078617ec07f81a5086609b414381e1001e096406e803f019507362b182e705c90726247842109f211720cdc52d046618244b885fb116607342fc800906f21c240cd81c90c25066e2bf819a8207040c2fe4233846618520e6c7a30c2d072603d88c500f1003e0e684690392003c01e4233801218241bc88b30b56253c2d784470a6e162c17882330bf2242c462822500f210a403d825e839719e40e5435b92ee189a1a1c1fb092e00ca07dc0fb0bf50c66459800913f20c641ba83870c0e0d6c25f86130cee0d0a1adc9f911660d6c30988090a6e0dac304435b817a16a42c38589069f1abc30b43438c120d6c30543198faa08942d585870a6614d42c486170b5e002425f842f0c26113c18c834f0c150a861f6861682331554445406980ca01a43c985fa80570a0401540b7816e147a05dc39b0052046405d408b86221fe2030c08b06420ec41d5806106860a821acc359122e1be2206c8270d450e76134839c859707d40ec85230596117a1dfc3bf0bf50ef610b84a482c700543634117877a17ea02fc013029100362c18017001a1f8408b81630d4215642ad846508c2143c28084aa801b01dc123805f01761a8400685471121102e0b1845c87cf21b434b436b869a089a1a8c19d023a131a0dfc2a9037d0d3603280b4833f067c25b42d98a021482167c1750bf5074e03281d3117e196a126c7250d0d074e3fa8810808f1ca43014015876e005201dc03b0c11005600a861703a609341e185e1079617ec1e186ab00d6011c19385f8849b074c1e18609002a185c1e182cf04990426084839101090b3e00a851a849b1ac401d86ce83a70f9c1e585fb049a09a40e98174850722fc32a42298fea08920e9c3e7049a09cc13483c303a6005c114817f07ce0f2c2fd81d3049a09a4139801705b208a61e585fb0786114c32d41d3849a09a41e585fb0786074c114868683a70f2c2fd824d04d209cc14181d3045301ac2e041d389a20f0c32d81d304521e5c36742838742272a126c4d1049a0a0c1e585fb011a0b3c16cc06b117d0b3e1e183cb0bf6) (ReplayFast.packedGroup 6 0x6a429381c5031e015216bc19d05ae1cd417b42d7840a0964125810b02af132c0ab421f8432011c30782d708f6087c4c082f685bf11ec0f082de85ef07dc272421f85ee11ec125898102170ec402d8351098e096c085854f06ca087a17bc47b05ee07840fb82df88260fc422384f305bd0bde4bf82ca85af163c301415782ae0672137c291051e042c2ef4259822a099c149412b885204aa10fc3b100b60d4412d8259043e032a10cc615008e183c10c84cb026e154c309826f088e1de420c426f87e217d42e6846708d60b5a10cc5fd04320d9c17b826f01c2183c1d8851c85ef183c023821907e211b43a582ca84df183c04a804704de111c17b811d0712023445c868e85ef13cc214843301821a3a137c09507e203ec2368389023a104413783770d1d09ee25183f484df0fc423682cb026a190210cc6150432183c13786210c3509be10c82f7008e0a04137865304c602d4442426f86fa086617b804704de09ec30a416781060b940b38219138109be329861b078a091c08d826e84f70bdc13d85f88597045415cc271052509ee023860f05960cc408d813504f60e7c22382b9048e038414a855507d207f40f6808d0a1a1a8215cc2b90d1d0e7e08d83f108da0a4c14a805b048e171213dc27b0d0e1b4c04682008597011c13882cb048e18021bec6210c1d0cf620a83e90876112a17bc60f117217f2131c11b048e0a5414883c5067a09e426f83b1042e249413182f900fe032a0fcc41503f103de1f880f684df0a5423683f101061cc4070426b87d21432114c24705a1011e13583c30c0a003c2fc80470c1e23ac17b870b0c2609bc34883d70452211c301426f8e16184c09b898107b2120413742f780121854023860f0fae184c0fd867702220df417b83f9024d09be20c8607061a09ba1bec419092e149a135c093008e09ac1a482af80f214b2135c609116617e4304852d00f20da42b6825483b309ac15781d9008909be132826e86cb03ec22941118832134a023c5fd0c1e1814088807b0c26005409a83650d220f5c11480468223044430783310c26183c28e88b90c0208a415cc4250cd50446307811106fa1822131c3c5076208a415c826284cb010c132437d80d623ba06bc0d700890dde21484a307ea06a21b3c3310c1d061e0c3861282230d9c088816f8796199a088c60f06ce0ddc241813502de184c00a80b502221b521bbc3cb0d6d0d9e2fe83578c1e08ee09a88c084530ec40ba4159876211a208cc49504510176122801700b60c4402e811c811f091400b83c5021604740ac889d0476046410d80e10542023a1a2c00b08850cf612383b30a9609e404189248403091c3cf41ef83de0804132c3f104c90b0e1e28115048a0a54102841307e2114c223855507d21124161419d840a125c16b40d7833a035c12c431183ee0914146430788a60a4c1f8846c85ff0fdc236829285f303ec07040e9821e02c407483bf105d0ba614984110a490b9e27980c1083103ce1d8844708960f4407942db82260a3216cc25d017e011216bc4190453274c11442d185220414236828e859b044c02242cb851e0a440f6811c847b0f1411e42b9839e08ea157c3b1055d07661d881d8855f09ac05f825c8547181414fc8b501a5097e212817484af0cf415787570de908c6210813f09c60d5c2584229882a077e06381de84430fc420941ad88b606b415d420984120a520fcc1df08960a54219820c83bf106422541d9833a096a0eac0170bca18c20e8c003129207542f440df81be08920d9c4870d8e1224333847b0de211c40d98631001e1adc053854c836700b4027854c80bb085c0ac805d1371037e10982110d4a11f434840d38c2a037c30781b30076034c30980dd007603fc49683cd07760bac303838103be13e414e40d38e160dac06941b3878600ea06fc03b01be0f0a0c3c70b0c1d037e06f800f0bf1037e01d860f01ba03fc2b480df030e1804190867703f1037e305856901bd034e30180d301b906be0c28520835b0a841e88464830b005444a861482fb0a841e8822082eb0f1422541658c8a0df4312414b882a112a095c4a1061a1d7a093c0c70a0e0baa070c3c508a5031e1f683e905d502be017853881170dec3b1861a805f00bc09584950b6e022c06380af02fa1c8a063c1f505b102be04583bb079a00bc1398269015e06b412f82ea815f02bc095808b07760f340178269092a109c17584f904be17c4093845f08ba0b44173847e815f022c1dd802f0b6a16dc13982690256125414f8345067a13e412f817d05961d440d6812708bd022e304802f04ea09a4237402f8a5a00661d980190efa00541df82230265008e1bc8788803304ac24a80af0032000401180c705d60c1c27088a90116133c28082f905b600bc1d9816501c216e42a8854908c103862a1853f08c1031e2ca84d107aa1bf2011c0af0efa04ac24a802308ae116422a88a905d61654268825f0116187407081b30119008e0578019025612540ec82eb060e13841e9851f018e161c2cc8022818f04ac183849509c2147c29481f5011a133c04583d30b46031c0118537045102be09585a3092a005405782b902960764175830709c20f4c26785290a3e02342798257045214dc10889190d11052e24a812708ae097c45482ea815f052c213812b092a02bc22f845b024e14fc12f87bb05d5)))) (q (q (ReplayFast.packedGroup 6 0x7e00f860f01bf120c12840c5818a001a054c1630d890256038807f01b5007e04a801f00120f0c33380a18b12053204ac01f0152183c05080948153007c30780a1005e1854139879d0a5902864ba8008803f17f400f80a1001208d430040a181be181200fc105072e00bc30981fb0492007c250802d015225ec0c78798803f041403c8349049200bc1cb861303f60aec08e84970b061bfc0ae83430cfe007c373823f01420ad208ec0790c1e0f74303411391d61a0a082c0df02ae17e206fc61301be092c01781fb0f3d037e30985f9005e041406f8600820b00242b4889281bf17b402e837b04e1035e30485fd001200ec47580d709b2183c19b85f881af23ac017800900761dcc1bc861301ae22c42fc40d7805e035c1258017096a1a4206bc0090c1e00bc35b86a90d0608541f7802d07c2056c37f84f308d60b741ca40bd89be0a52017c60f0e1600ba04dc8b5001100be004802f0f36183a017c02f0c26025405e809b001102f6307848304820022055c275076500be05e86130012183c2b780d7005e1804333847d0155035e1518008817f18ac1098698813700bc30a40958012034c302405583c20962023c29304ba02fc2fa4009826e00244bb8054801304dc307805501be002402380d7023a04ac04a81350e52154c09a811d0d4623a40e74095823a09c404a86130a5a0f1404d83b1042e05440ec8113094d026e2c7838504e2195404d831081af011c02a81370c1e037c00480d70662071400440d7812a07140b58135049e1ca40ed80f9020a044c02281f501ae1a8a0fac3850852111c1ef840483b70ae40fe808d0d46085c0ec41c58bfa0914296413780aa183c11d8136823b09c4046828e8087044408e804302ea07142234137826e17e402a80df0012087447d41cf84e2035c1464137826e17e206bc271020a044c06b4137801203d612585fc80ab015430a80df001220e4159405580aa1852079c13502bd015602a80f30c12011c111898d0a7903ce02a860f01e6002406f8511008e04d40af877e81e7002406f80f3008e25c432d40f3849612d202ac0550c2901b6138822880ab037c004883903b605ac0fa80f300da093c070833d00aa03d41e982ea81eb09c409b406d84e20a3c036846c81e7011c0fa82230c1e076c241816b1072002406f8271083615ac10481cf026a151c29f877909720f4c1df82eb0b660864079868701c2090c1ef80f5080a11b446942198da6097c3c542098c1e23c42fc41f58012037c288852c81e7011c30780c101721454279893b089603cc3c841db8012037c2fe8271046e14b20e7c271056e062e3dd84a4826f0bfc1fb82cc8233041416640df839e183c06f84831302185206fc1cf0c1e02f4004852f026e04644c080df0ccd046620c846709020d3c1d880c70232274c10286588233106408c82050315074e32d80170d0d073e30780bd001202bc29741c58aaa0fb42d083fa834f0fec0e784be80db0414036415984ce0ec41e282451372054410b80bf05b2104c16d40d98762099c0ac82930a9e1e44089825b01e60b640d380d8817b02f4307419d8762099c225845305220a3c07785de82b30ec413381590526114c07782cc830f07d414a4167907205d4309811d8852044612383c50fc208240b3804480db09d414840098c0a044403680470c1e21cc24986130c1e01b441c80090e8214ec169834e822318140c3806d0926183a036c11d0c1e01b40ce861307de02f4088419d8c0a01b4023860f0336067419e8722833b002423d885a832f0a6c164406d8c0a003c30a8605023a011c307819d00da16bc21788c082ab01e4300406d846617e40e285af099212f403680ff050e05ac0e9406d8b5e0cbc00481550baa01b4097842d0a5a181c227819680db01b411641c582d616bc25e84c9038a218c0e9c94f02a507162d7832f070205542ea82c500da10c4116419d8fae183a0c7c7b50669047608e85fc8297176c32c411d8c0a04740f1804710c618140a58187808e03740cd411d82960474304860f06d6147208ec32f0239060e13b85b9077e10da0afc37900d621f20abc00f0c09052e2fe83570c290476302819b008d042e119860481970384110829480ab10cc0a54047808e015406582690c06055c13940cb8196011c148826f081e111a065c0cb00aa00540c340cb808e032c12585f9048a0324085837a8197011c06582470239055e423860e823b01542fc83c30796074c0238055107209cc0af8115023a10d41bd40cb849e0154023811b02be20e430781570196114a0abc1570829032e07d83f1008e015400a811b02be20e42258183139a09a406583ca8307183c023811b0f2e057a065c2fb0306151c285825b0196001406c418386121eec203415f80aa20e40238273052611b41f884530a7e076a0abc015030504ae307847b0c2503260fb82ca8157211c35240558c2a0864023860f00aa0914047829503ee081416f861280ab0864023860f043e184c10282d700aa032414a80430852111c20880ab040a149422380fb04f5015630780470432087c3098157008e081402a811d051210a422382e901f6130202ac0470c1e0b5c0ce80550542111c279815e80ab01540c7844680ab011c0ce860f040a092c26382cb00aa04ac1bd862907ba189202ac3f1008e0814022831300aa063e1eb860e80ab) (q (ReplayFast.packedGroup 6 0x83c17587470369003605380df003e14b402582bb048e01a402983bb0b060ac409081db0092003418d821d000e04bc0b089bb069616c2078c8270d35034e1998604814f04a4029409f91d6194a030c053053614b42c1827b01be09440ad4053874e14b4029806100d21814199805f80d2105400f8251083208ec266845b013e0aec11f805f01a5027e00f838d0249018602983a70a5a0184017c61300d200ba030c41501be094420c823b039a04ac15584cd08b6031c148823100c2001a029c52d00d20e9c00f824700a60e5c08d8295016a098c00f824700d2027c0534053874e14b4034819700a6071c1d3852d032e014c078806902c503c620a8251047607340ef405381be007c0258247082a094410b80530762159c492807f0106069c07841978c2a14b400f849911f5027e00f824707320a1411f813f028e07040e184b3051a068404f86e482c7184c1b088190ca905761d8805b060d049611d8251039a01a42c1801f01be021c190835f043e1d5c1d581b105d605240b081c880d3007c0808098805f01ec302401f803e0f0c2968069003e17e413d858308a60f7c1c285f301b9007e2fc800f0c0a007c0174097812e1b1a017c52d00d2026c19e83c105d5007e06f852d005e049403488dd0cce04c40ae8285003e0b320aec1e509161b1a092c00f0c0a01a4296812501360cf4073858304a2086406f814d025e08dc14884b30e521d5c2ae83b10c0504962968069024a058c0e7815d032e1b1c17589310675065e4bb825c82bb073c0b1858301be094411f813f028e12cc175800707da0d52092c0df005e04942c1832f04a20a14148815d03ca1b1c1648299029a24c409f80070966086c2ae83e90ded05761288291050a160c06f875702ba15741f483ed076208640a68795025e06ca092c58301be0944333812505221d5c0ae855d076217420aec323096607d40b0813f03720baa092c4b902c6073c38a82eb00a61952034c52d074e17e4034828e824719940924069801e09ec0918605056e065c0ae80af0b06094409481d100d205c6098817080d30bac0348053111d0ade14281e7034a0372147c2510b060a6c13d80df02b70eec1e68257029a08c417540618b06037c128828502b6018415d425d822e0baa030c061043106ce1d48696803f06cc00f41298482095412e812883cb105412886f9083208ec14780c7016e119422d82b707e60aea00fc1e5003d0b3637c82b707da0d3a08ec11d0c250b1e1b085fc858b231c3f141d18c2627c43ba400983a2002212bc2570011035606a800885831cbc0044231846200220e6c1cd00110ae61ce8008837f06fc00442b785e200220e4c1c90011026604c8008856b19d400442b3891a0022155c5190011048e09180088203040400441bb83760022154c4ef00110a9e1c58008854b0e1c0044147828e0022026c04d00110a8e38d8008803300641dc429f8746002214dc3eb0011050e0a180088417082c0044297875e0022148c4e300110a3e19f8008806b00d4004413f827e0022144c2e3001106860d08008804b0094004412182420022142c76d001105ee0bd800884f7165c004427385e60022137c35d001106c60d8800884bf0d34004404f809e002212ec319001102b6056800884b71fcc0044139803204e212cc5a30011095634e800884a3107c004424f8d9a0022121c693001109062488008847f19f4004423b891e002211bc38f001108d64b0800881cf039c004423385820022114c2d500110246048800884430a1400440a3814600220dac1b50011007600e8008843f143c004421d86c6002210cc2ab001108561a080088413241400441f5854e00220f0c6b30011076e47c800883b31ecc00441cf884600220cbc4d5001104f609e8008828b0514004418f893600220b7c2a90011058e1ff800882bb139c004415b887a00220abc43f001105362228008826f1104004413588420022095c2fd0011047624e8008820b136c00440f58abe0022079c2a5001103b624f800881bf158c00440d38012123c2b182a50eda0e643f982e2814f1864236409b87da0be2029c0090ac60c8c1de402f814e002200fc009114e19f200cc42b0013006414f800880331814296801f005e144400c860f002e0024017860b116a199c28e844d01f2037a00cc0190c1e0d241c1851d01d5012e00b8247071a0f6c043804900a60c0a00fc01f00960e142fc404b8bf2007c2f280190c120374025809b01a5037e00f80ed0011034e00480d30d6d035e40f860681431974315869a8097183c06f852d0bfa00bc138824505a100ee1828381058d0066004832f0076181400f832f0136012c06b80a101e600242b4860f003e0cbc04d804b01ae120c01782710c2a184c42d801881e7180400f860f065e026c02588b901ad012e004832f020a14b402580090ad2183c00f83790bfa095439086d1032e181a050c60f01e6007a025c60f08f6094200fc01f0c12012c08e4067802a184a025c067009603d42fc802f00da14b2025c11d0096019c08a802f01420dcc30940a180120284025c06702de019c08a802f0096092c14b861480cf007c033860881eb23c4307406781ea17e4033832681eb03d4307811d023600bc035851d1102113430040f5823a00bc07a821d08dd02ce08d8017048e02cc333411d8012007c082c03b0c09) (ReplayFast.packedGroup 6 0xc430980470c6219940ea8036808f16ac45e85af0b0e00dc25c80e1056a0f7c4d04031805614b402080490df2011c01881c68093184c01888dc808f0f141d880d904ce085c023819c80630024122811d040a0a540188118808300240208049126217e2024c6c712ee1892020c02b00121f4430982710256023414980f9023210a42928447060224f201bc0990ccd00ae01583a712e200ba009c24b002500ae30483a70a5a00ac0068009057a25e400b8037064a012426b8403001a1af40c48696806f003400482bd12f203d401b84ad03d61b7c0828511061203c201bc01701ea00243628659020a1444184813113e500ae00683a70a5a00243e880370d1600ac07a80dd0c2604141058309011500de006802908e200ae40f8022805309140048613023a041410283cd0a520c54028829480470024303401d88e2035a009c00d0012184c08e8105040a14a417a804080130074044801302360e6c01483cb041600241178017048e04ec1348067004603bc03588bf0caa047c0154023801a004c00e8359057e091c00b811b0736022401483cb0416005413d83c502ea0a5401181d709d2083423180bb075a05bc03e402b801a11c42c884f711b20f7c39d84168013007404480290796082c00482b90ae223344e64009801a004c00e811b07360224014800907950076009802904f614b400b82470056144c00e820b02ea03840118203048e021c0a081dd0471008e08380bc803b00ac009852d002e08bc014801d0046014c02480370cb6094c1c188db0141014e10580288047003400e856b021e01bc01181aa803b00a419780f3073200740298049001a005c07581890ca9014e0068247002e09ec13481510ce2192423f866905ca016200ec029053e03cc07a829b003a06fc259810d124d00ae00680130a5a005c01481670056005c0148053041625c401486d30cb605fc134805680a700a4055810f0da601bc0bb402b80a6184a009c029002617e404a802b04f600fc1e5820b00bf0ae4091402b802617e404a800d0052082c1e5808900ca019c23884f7013e0dfc051805f0bb200aa051c2ed0301027e0328227017e029a04ac029002617e41e5806505721702044c3c30051004e2fc80890052004c017827b01fa025407083df0446101204ac029005e02240328971049902262fc808900520dbc01740898052004c017827b011203841ef83850be502261c280fd011225543444089928e0a9a02fc537029d004e2fc80130446131202bc2590051004e0148057002603743818132802703cc13d80f506420a9c2c283bb079a01a4175855d036a004c3ab405780a6015c2ba800d013e11d4300405381e600a40c7805280af00a4151872280a704141e68235077601a2014c0290c2900fe0478245019500ae006847106fe15ac46c831f083a0f92014c05f116a00a200dc11b002e091c13183c501360a5422681ed03fa11b4044801a805300a4029400981da092c0044029801a00fc01580ad076a14b408d8247012a098c14a844d00510026016831d0012015a029c053005502664bb861a807f00fc30a4093873203cc049403f807e00ac067829f01e616bc25c85ad03b1024e0c781ba807f00fc015805f0c621c0c2f2405f805625dc2fc403f807e00ac45b8630807f00fc02f802a81070b2c0f6846d07e20384135844680eb00341238017030e0442037c585010e0e4c31c89c0809f063c06f80f3073201d4051825b0511011e1458046805718540158609009e14b430a88dd01e6037c1e78117116a0f1403482eb039e0fa4118814c80d304d4175404f8a5a18543ca88b502b2180a01fc9c9054d00d62578220805311b400dc0cd010603da006c00d003614b4034804f007e0354069400d8052006c2968069009e00fc13d80f5001a090404c8605033617841cd826f01260edc070832d07e21c3c2318045000e0c3c0b782e08053003400d86090a5a01a401f802900de01ac01a873301ca14f2037c29b001a182413d80f50b0609441208255048606fc127813f05321d5c0038121059e0c6c19582eb00d601bc2f0843b028606f425b406f8c121d943564029807e0a6c13d80f504ee16e200dc52d00d2013c006803f045e00a400d820b01de01bc109817880df01ac141403792e203ba00dc27b01ea160c0068251042e0e0c134801a805300fc057852d00d2013c014803703a205c42fe4037807e09d40a14029815e00a43098049009e17f2014c24104ea091c07a82510536135c1278243037e063409f8335006e00a403780e8814f199432d409981ea160c10d84dd0242090c19581da80931224382403f807e14b4034800d014e007c02486130c0a013c03d403f814e00fa027c099005a013a053c0a70c2903be0bf81d2814f003401586088127160c12884330815017e4b8805e80d30034049406182de051c09b405f86b61b5202bc05700f9012620c823b00920c34114825f024d014e13086088097092c102879e809301242a08251083209cc0634049882a094420c81ac807f00342f08604805f09ec07a827502f6062a00fc19b0c09003602983c30a5a0184006805f005e014c1dd806900c209ec00f80df048e012c07083fb01de00fc0fc400d80a614b413d83bb0b06095c0f0800d0c26037405380690c0a1b6407f814a801b14b4029827b0776160c12b83cd001a))) (q (ReplayFast.packedGroup 6 0x2b447586070782008c175869100f20dc40c885bb07d20f1412b83468047003c006801b015a181c15e88b50b5605f4299853109d500762fe800f0036184c06f83b5072e047400e812f027a051425983470432220c4608691004e07cc27e81ae803b184c08e800f0036037c1da8397056606c410c891a8037003400d801d08f2004c0f481728037003400e80130036078c23c81728037003c00680130c26007423c856b0036024c10a802f01fe00e4011829d09e6114200ec5fd001a003c01880ad0072003c00680ad003900c601786130026008c08283bb079a17f4006800f01fe02b408e80b700620db417584250aca0552018c317050d00be06e80238c2a006e4e4801b004605ac03d80128047008c00d800d08e200c4006800f005e0af40f5852c805f003c15381010cb9006e4e4800d0ad6006c23c8029935216aa00dc01b00470db41c080230cb20a9c32e4023801a003c1c080ad0c0d006e009801b004616ac4318537044a06dc2d74023916a17f4007800d0c26013c08e80230c0e11dc0214023801a003c02782bd07a20c841c6821f0652045c1608029000d006e009801b01fe253c2d582870812162c2d782ef02a5006e45a800d0c26006c3058473001e184c0498606803700340078093057a04ac06f83d106420e3410f8329022e0d1c0038219084a0fa40d140198e8e0aca00bc0090225003e2fc800f00271814004c00d0026002400c8023023614b400b80750952006c006811b048e0a5403a809b001203d413d83c7078605d403480350891006e0178247002e0f1400d806d033a071a017c11b048e01d400b83c50b4a006c036819d02c500ae00680c109e6111c07d82a107e2039c01786c500561b7a017c1a906260c2c02280c705d604d40cf402b89ea0032011c0190026002401185f9005600bc2898033006e00ec02f83ca8077025c3334037878a0024105803d0d8e0194436809d00761a92019c03f0586023c200803704f61ee413c402f8056008c00980330c26005401786668057004c01185f90056019443687250d020ae4348402b8026008c1e586148047003401584710012004c00c802300820af4130860902fa010e018860a808314b401585130032004c16182c7007b020c006403783ee023c12282948057004c00c8037005500ee07c815c806f002401181a50bf100ae00980470c2622f404682ca8047003415e875302fa00ea00cc00d002600ac23c8037004600f4382800d007a13dc0b5856b00120af4140820b0d8e15cc28b86a50b2206442de801907be10e201ec03d00821be415c840c8083003400a813108f20e8434888e9040100f610586f9011a082c08d803d04021a4201ec0b904560a4a011c0370056004c006803d08f2008c0208371006100f6006847902e2184c04682010a5900ce00985f9006619940068013006605ac23c83cb104e1a9402a855680670024054820b0df20234165820b0bf20194436809d0d4a03e40ff403188860032015c00d00260024018802b007a13dc0198051007a0024021837106d21b1c1e186ba8087003400b84f70012010c0b683fd001a1a1413f8696808701240064033802600c4015803d133600ca01ec613009617f2019c00d0236082c0198043001a13dc004803d00a319641b883fc807b002401e83710c0d00f600680170b1213dc00488d907c612ec26185e30bae04e41fe86848067082c30980330cce184c019811b03fe1742019c00d011a04ac08e82330192005c125804d00660aa41898193007a072a015c0310026011c015800d00120d243a985f900a20f2c15c886d0c221a5a028c00d0012012630886c68057011c4cd802a808f184c2fe8013005e14b2015c5fd001a002401883490ea600ac10584f7008e0ff43634047801a00c40158009002613dc2c488d907c6011c25d84c30bc6175c09c8049001a00241a4875300ba18441f386248093003430f868500ca16fc1ba404783ee045413881c5051900ae009800900620d243a988b5005500c600680130062144c01b811b008e1974275827f0d360124162816d0dc1012602d8484808f011c2fe824b002e01444cd80490236014c0e9869100d60ae44e74053801a09fc46686990e6e1b52028c00d1336012400482bd12f20f0c348866704960e44190821f01be046c1088725044a018c0978085076a0d1c06d81f104320f0c0408279026a04b40034049801a046c1e58667002e092c348827f0d4a1c9413381f100c60422023c00d0236082c02080438166199c348827f04561212020c00d0b1223644a784bb0986174a01bc00d006213dc0098037008217e403282270a760ab2020c009079602d401d899b0c6222c436a403b83ce0594313403784160e9a018c0130c2622d4136402f80120a92015c00d0c26005400486c70cce11dc04884f1046500a609e81b08027004c011800d08e200ea009c00d006200ac0148013002e059a009c613006200a400980f5020a0c241e48179041500a6018802b005e082c13d80f50c26041418480370bf203841d28123020a00bc01482b505ea034201bc03104f600ac07a820b0c2604142dc8309079200dc1128131130605a430d403784f603d408285b9061200bc08e82050a42109401b861f10da1a0201bc1690e460d4a018c02b006214b4309800d048e005c0214031805600243e880410a5a) (q (ReplayFast.packedGroup 4 0x66c2dc8005095a1aa401688db001e038c0084017803600240058613002a066c3418211002d001e00e800b01ea09ec0038612802301cc058400b8036184c009819b0a5a002c2f08103001e003400e807900220da41a2400b803614b4009819b0c2617840054017803a03d400a8971003212aa001c0030a5a004c081800d003a003c2b5833900f100460078265040e061414b4003803a184c00886130006007c00980170017002c007812b03de0a5a005c615001e00340058022802f006c2f04003803a184c001801181ea09ec003c01506f2225c0c14003803a004400f80070006005c2fe80210d2209843ca80c48043184c09582e700560c340c7851e802f006c2f08016800f004400f8613074e001c01085fd00561802010c12b031e018200fc01b0012042a008c01b0c2604ac08e81fb0122007c008819904650046007800d009a008400881cb0329007e004801b003d0076304801b803a018c00d800d08f2029200dc00d003a018c00d8025002a009c3094025801a009400e8063004f11c405240258bfa003c309801d00e2018c19780270186009413e4027801e047400e807100ee0b0403180df044e14dc2d4822d097204bc0ab401d80360f0c30a800d003a11e4011c56b0051007600d83c30bfa003c006801d0ad6006c06f83b5072e) (ReplayFast.packedGroup 2 0x9800100f60074006856b06720abc007400180360074004861300060004002800b01ea0054082819b000e004432b8149026208240af8135095500460078003002e01fc10d8249047a006c006800f0012007400b80790492000c03f800b01ea09ec3098105002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479010 : (runProg 6 (evenMask 217) (s2479010,get4 s2479010 0) p2479010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h28 h30 h58 h60 h64 h90 h95 h110 h128 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2479010 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1224,Z2435,(R u3 Z3905 3)⟩,⟨Z523,Z1606,(R u60 Z2661 60),Z4034⟩,⟨Z777,Z2011,Z2839,Z777⟩,⟨Z1003,(R u60 Z2240 60),(R u121 Z3039 121),Z1003⟩⟩,⟨⟨Z181,(R u26 Z1296 26),(R u121 Z2519 121),Z3944⟩,⟨Z574,Z1750,Z2692,Z4060⟩,⟨(R u65 Z840 65),(R u121 Z2093 121),(R Z2907 u128 128),(R u65 Z840 65)⟩,⟨Z1054,(R Z2273 u124 124),(R u121 Z3149 121),Z1054⟩⟩,⟨⟨(R u71 Z321 71),(R Z1392 u95 95),Z2590,Z3971⟩,⟨Z631,Z1818,Z2766,Z4108⟩,⟨Z902,(R u110 Z2155 110),(R u121 Z2931 121),Z902⟩,⟨Z1115,(R u110 Z2366 110),(R (R Z3234 u64 64) u191 191),Z1115⟩⟩,⟨⟨Z436,Z1498,Z2644,Z3993⟩,⟨(R u110 Z693 110),Z1870,Z2793,Z4145⟩,⟨Z958,Z2220,(R u121 Z2978 121),Z958⟩,⟨Z1182,Z2388,Z3663,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1228,(R (R (R Z2461 u46 46) u64 64) u176 176),(R u3 Z3921 3)⟩,⟨Z531,Z1644,(R u60 Z2665 60),Z4042⟩,⟨Z791,Z2050,Z2850,Z791⟩,⟨Z1008,Z2250,(R u57 Z3106 57),Z1008⟩⟩,⟨⟨Z185,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u121 Z2532 121),Z3952⟩,⟨Z579,Z1754,(R Z2698 u124 124),Z4067⟩,⟨(R u65 Z851 65),(R u121 Z2106 121),(R Z2911 u128 128),(R u65 Z851 65)⟩,⟨Z1064,(R u110 (R u101 Z2311 101) 110),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1064⟩⟩,⟨⟨(R u71 Z365 71),Z1428,Z2594,Z3975⟩,⟨Z638,(R (R Z1844 u4 4) u164 164),Z2770,Z4113⟩,⟨(R Z911 u90 90),Z2170,(R u121 Z2935 121),(R Z911 u90 90)⟩,⟨Z1124,(R u110 Z2370 110),(R (R Z3259 u95 95) u128 128),Z1124⟩⟩,⟨⟨(R u26 Z456 26),Z1530,Z2648,Z3998⟩,⟨Z699,(R u101 Z1901 101),Z2797,Z4149⟩,⟨(R Z969 u67 67),(R u60 Z2226 60),(R u60 (R u57 Z3000 57) 60),(R Z969 u67 67)⟩,⟨Z1200,Z2411,Z3670,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 (R u26 Z1239 26) 57),Z2470,(R u3 Z3929 3)⟩,⟨(R Z543 u67 67),(R (R Z1655 u95 95) u128 128),Z2676,Z4048⟩,⟨Z797,Z2056,(R Z2858 u103 103),Z797⟩,⟨Z1017,Z2256,(R u57 Z3118 57),Z1017⟩⟩,⟨⟨(R Z189 u67 67),(R (R (R Z1364 u11 11) u28 28) u155 155),Z2560,Z3958⟩,⟨Z593,(R Z1759 u97 97),(R u101 Z2736 101),Z4073⟩,⟨(R u26 Z875 26),Z2126,(R u57 Z2922 57),(R u26 Z875 26)⟩,⟨(R Z1073 u69 69),(R u101 Z2320 101),(R u110 Z3192 110),(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1446 u90 90) u124 124),(R (R (R Z2619 u19 19) u35 35) u179 179),Z3980⟩,⟨Z652,Z1849,Z2781,Z4135⟩,⟨(R Z916 u90 90),(R (R (R Z2195 u11 11) u35 35) u171 171),(R u121 Z2939 121),(R Z916 u90 90)⟩,⟨Z1128,(R u110 Z2374 110),(R Z3263 u95 95),Z1128⟩⟩,⟨⟨Z470,Z1540,(R u60 Z2652 60),Z4005⟩,⟨(R u71 Z742 71),(R u37 Z1911 37),Z2804,Z4156⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),(R u60 Z2231 60),(R u57 Z3010 57),(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148)⟩,⟨Z1213,Z2418,Z3816,Z1213⟩⟩⟩,⟨⟨⟨Z87,(R u121 Z1276 121),Z2488,Z3939⟩,⟨(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140),Z1712,Z2683,Z4056⟩,⟨Z802,(R Z2061 u103 103),(R (R Z2881 u64 64) u184 184),Z802⟩,⟨Z1021,Z2264,(R u121 Z3138 121),Z1021⟩⟩,⟨⟨Z290,(R Z1388 u95 95),(R (R Z2567 u58 58) u178 178),Z3963⟩,⟨Z597,Z1799,Z2753,Z4078⟩,⟨(R (R Z887 u2 2) u17 17),(R (R (R Z2143 u46 46) u58 58) u170 170),(R u57 Z2926 57),(R (R Z887 u2 2) u17 17)⟩,⟨Z1103,(R u110 Z2359 110),(R Z3206 u128 128),Z1103⟩⟩,⟨⟨(R u65 Z418 65),(R Z1494 u95 95),Z2640,Z3987⟩,⟨(R u110 Z685 110),Z1866,Z2788,Z4140⟩,⟨Z948,Z2216,(R u121 Z2943 121),Z948⟩,⟨(R u71 Z1167 71),(R u110 Z2378 110),Z3551,(R u71 Z1167 71)⟩⟩,⟨⟨Z484,(R Z1551 u90 90),(R u60 Z2656 60),Z4012⟩,⟨Z758,(R u110 (R u101 Z1936 101) 110),Z2833,Z4163⟩,⟨Z999,(R u60 Z2235 60),(R u57 Z3014 57),Z999⟩,⟨Z1220,Z2427,(R u3 Z3895 3),Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1225,(R (R (R Z2456 u46 46) u64 64) u176 176),(R u3 Z3907 3)⟩,⟨Z525,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u60 Z2662 60),Z4035⟩,⟨Z785,Z2025,Z2841,Z785⟩,⟨Z1004,Z2241,(R u121 Z3040 121),Z1004⟩⟩,⟨⟨Z182,(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),(R u121 Z2523 121),Z3945⟩,⟨Z575,Z1751,(R Z2694 u124 124),Z4061⟩,⟨(R u65 Z843 65),(R u121 Z2096 121),Z2908,(R u65 Z843 65)⟩,⟨Z1056,(R Z2275 u124 124),(R u121 Z3150 121),Z1056⟩⟩,⟨⟨(R u71 Z330 71),(R Z1393 u95 95),Z2591,Z3972⟩,⟨Z632,(R (R Z1839 u35 35) u164 164),Z2767,Z4109⟩,⟨Z903,Z2158,(R u121 Z2932 121),Z903⟩,⟨Z1120,(R u110 Z2367 110),(R (R Z3235 u64 64) u191 191),Z1120⟩⟩,⟨⟨Z440,(R Z1499 u95 95),Z2645,Z3994⟩,⟨(R u110 Z694 110),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2794,Z4146⟩,⟨Z961,Z2221,(R u121 Z2980 121),Z961⟩,⟨Z1193,Z2394,Z3665,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1229,(R u110 Z2462 110),(R u3 Z3923 3)⟩,⟨Z535,Z1649,Z2666,Z4043⟩,⟨Z794,Z2051,(R Z2853 u103 103),Z794⟩,⟨Z1009,Z2251,(R u57 Z3110 57),Z1009⟩⟩,⟨⟨Z186,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2541,Z3953⟩,⟨Z588,Z1755,(R Z2699 u124 124),Z4070⟩,⟨(R u65 Z853 65),(R u121 Z2109 121),(R u57 Z2919 57),(R u65 Z853 65)⟩,⟨Z1067,(R u101 Z2313 101),(R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64) u190 190),Z1067⟩⟩,⟨⟨(R u71 Z366 71),Z1437,(R (R Z2615 u35 35) u179 179),Z3976⟩,⟨(R Z647 u69 69),Z1845,Z2771,Z4132⟩,⟨(R Z912 u90 90),(R (R Z2191 u35 35) u171 171),(R u121 Z2936 121),(R Z912 u90 90)⟩,⟨Z1125,(R u110 Z2371 110),(R (R Z3260 u95 95) u128 128),Z1125⟩⟩,⟨⟨(R u26 Z459 26),Z1534,(R u60 Z2649 60),Z4000⟩,⟨(R u71 Z733 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2798,Z4151⟩,⟨Z970,Z2227,(R u60 (R u57 Z3001 57) 60),Z970⟩,⟨(R (R Z1205 u8 8) u23 23),Z2412,Z3752,(R (R Z1205 u8 8) u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 (R u26 Z1242 26) 57),(R u110 Z2472 110),(R u3 Z3931 3)⟩,⟨(R Z545 u67 67),(R (R Z1656 u95 95) u128 128),Z2677,Z4049⟩,⟨Z798,Z2057,Z2859,Z798⟩,⟨Z1018,Z2258,(R u121 Z3132 121),Z1018⟩⟩,⟨⟨(R Z190 u67 67),(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),(R (R Z2562 u58 58) u178 178),Z3959⟩,⟨Z594,(R Z1760 u97 97),(R u101 Z2740 101),Z4074⟩,⟨Z877,(R (R (R Z2138 u46 46) u58 58) u170 170),(R u57 Z2923 57),Z877⟩,⟨Z1076,(R u101 Z2322 101),(R u110 Z3201 110),Z1076⟩⟩,⟨⟨(R u71 Z370 71),Z1447,Z2627,Z3982⟩,⟨Z653,Z1853,Z2783,Z4136⟩,⟨Z944,Z2207,(R u121 Z2940 121),Z944⟩,⟨(R u71 Z1158 71),(R u110 Z2375 110),Z3324,(R u71 Z1158 71)⟩⟩,⟨⟨Z477,Z1541,Z2653,Z4008⟩,⟨(R u71 Z746 71),(R u101 Z1932 101),Z2806,Z4157⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),Z2232,(R u57 Z3011 57),(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148)⟩,⟨Z1215,Z2420,Z3854,Z1215⟩⟩⟩,⟨⟨⟨Z178,(R u121 Z1277 121),(R u57 Z2490 57),Z3940⟩,⟨(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140),Z1726,Z2685,Z4057⟩,⟨Z803,Z2064,(R (R Z2884 u64 64) u184 184),Z803⟩,⟨Z1022,Z2267,(R u121 Z3142 121),Z1022⟩⟩,⟨⟨Z293,(R Z1389 u95 95),Z2586,Z3964⟩,⟨Z598,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2755,Z4105⟩,⟨Z891,(R u110 Z2144 110),(R u57 Z2927 57),Z891⟩,⟨Z1105,(R u110 Z2361 110),Z3211,Z1105⟩⟩,⟨⟨(R u65 Z421 65),(R Z1495 u95 95),Z2641,Z3990⟩,⟨(R u110 Z687 110),Z1867,Z2790,Z4141⟩,⟨Z950,Z2217,(R u121 Z2944 121),Z950⟩,⟨(R u71 Z1171 71),(R u110 Z2380 110),Z3613,(R u71 Z1171 71)⟩⟩,⟨⟨(R Z487 u90 90),Z1557,(R u60 Z2658 60),Z4013⟩,⟨Z770,(R u101 Z1937 101),Z2834,Z4164⟩,⟨Z1000,Z2236,(R u121 Z3036 121),Z1000⟩,⟨Z1221,(R Z2430 u103 103),(R u3 Z3897 3),Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1226,(R (R (R Z2458 u46 46) u64 64) u176 176),(R u3 Z3909 3)⟩,⟨Z526,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2663,Z4038⟩,⟨Z787,Z2028,Z2843,Z787⟩,⟨Z1005,(R u60 Z2242 60),(R u121 Z3041 121),Z1005⟩⟩,⟨⟨Z183,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u121 Z2525 121),Z3948⟩,⟨Z577,Z1752,(R Z2695 u124 124),Z4063⟩,⟨(R u65 Z845 65),(R u121 Z2100 121),(R Z2909 u128 128),(R u65 Z845 65)⟩,⟨Z1058,(R u110 (R u101 Z2304 101) 110),Z3158,Z1058⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1425,Z2592,Z3973⟩,⟨Z635,(R (R (R Z1842 u4 4) u35 35) u164 164),Z2768,Z4110⟩,⟨Z906,(R u110 Z2161 110),(R u121 Z2933 121),Z906⟩,⟨Z1122,(R u110 Z2368 110),(R (R Z3236 u64 64) u191 191),Z1122⟩⟩,⟨⟨(R u26 Z452 26),Z1528,Z2646,Z3995⟩,⟨(R u110 Z696 110),(R u101 Z1891 101),Z2795,Z4147⟩,⟨(R Z964 u67 67),Z2222,(R (R Z2998 u90 90) u124 124),(R Z964 u67 67)⟩,⟨Z1195,(R (R Z2404 u15 15) u39 39),Z3666,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1231,(R u110 Z2463 110),(R u3 Z3925 3)⟩,⟨Z538,(R Z1653 u95 95),(R u60 Z2667 60),Z4044⟩,⟨Z795,Z2054,(R Z2855 u103 103),Z795⟩,⟨Z1012,Z2253,(R u57 Z3111 57),Z1012⟩⟩,⟨⟨Z187,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2548,Z3954⟩,⟨Z591,Z1757,Z2700,Z4071⟩,⟨Z859,(R Z2112 u97 97),(R u57 Z2920 57),Z859⟩,⟨(R Z1070 u69 69),(R u101 Z2316 101),(R (R (R (R Z3183 u30 30) u46 46) u58 58) u190 190),(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1442 u90 90) u124 124),(R (R Z2616 u19 19) u179 179),Z3978⟩,⟨(R Z650 u69 69),Z1847,Z2776,Z4133⟩,⟨(R Z914 u90 90),(R (R Z2193 u11 11) u171 171),(R u121 Z2937 121),(R Z914 u90 90)⟩,⟨Z1126,(R u110 Z2372 110),(R (R Z3261 u95 95) u128 128),Z1126⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),Z1535,Z2650,Z4001⟩,⟨(R u71 Z736 71),(R u37 Z1906 37),Z2799,Z4153⟩,⟨(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148),(R u60 Z2229 60),(R u60 (R u57 Z3002 57) 60),(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148)⟩,⟨Z1210,Z2414,Z3754,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u57 Z1248 57),(R u110 Z2476 110),(R u3 Z3935 3)⟩,⟨Z546,(R (R Z1657 u95 95) u128 128),Z2679,Z4050⟩,⟨Z800,(R Z2059 u103 103),Z2863,Z800⟩,⟨Z1019,Z2260,(R u121 Z3136 121),Z1019⟩⟩,⟨⟨Z284,(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),(R (R Z2563 u58 58) u178 178),Z3960⟩,⟨Z595,(R Z1761 u97 97),(R u101 Z2742 101),Z4075⟩,⟨(R u26 Z879 26),(R (R (R Z2140 u46 46) u58 58) u170 170),(R u57 Z2924 57),(R u26 Z879 26)⟩,⟨Z1077,(R u110 Z2356 110),(R u110 Z3203 110),Z1077⟩⟩,⟨⟨Z386,(R (R Z1469 u30 30) u157 157),Z2636,Z3983⟩,⟨Z680,Z1854,Z2784,Z4138⟩,⟨Z945,Z2213,(R u121 Z2941 121),Z945⟩,⟨(R u71 Z1161 71),(R u110 Z2376 110),Z3415,(R u71 Z1161 71)⟩⟩,⟨⟨Z479,Z1542,Z2654,Z4009⟩,⟨(R u71 Z749 71),(R u110 (R u101 Z1933 101) 110),Z2807,Z4160⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),(R u60 Z2233 60),(R u57 Z3012 57),(R (R (R Z996 u4 4) u28 28) u148 148)⟩,⟨Z1217,Z2421,Z3866,Z1217⟩⟩⟩,⟨⟨⟨Z179,(R u121 Z1279 121),(R u57 Z2499 57),Z3941⟩,⟨(R (R (R Z572 u4 4) u28 28) u140 140),(R (R Z1735 u2 2) u33 33),Z2686,Z4058⟩,⟨Z804,(R u57 Z2067 57),(R (R Z2885 u64 64) u184 184),Z804⟩,⟨Z1051,(R Z2270 u124 124),(R u121 Z3143 121),Z1051⟩⟩,⟨⟨(R Z295 u69 69),(R Z1390 u95 95),Z2588,Z3965⟩,⟨Z626,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2758,Z4106⟩,⟨Z894,(R u110 Z2148 110),(R u57 Z2928 57),Z894⟩,⟨Z1107,(R u110 Z2362 110),(R (R Z3232 u64 64) u191 191),Z1107⟩⟩,⟨⟨(R u65 Z424 65),(R Z1496 u95 95),Z2642,Z3991⟩,⟨(R u110 Z691 110),Z1868,Z2791,Z4142⟩,⟨Z952,Z2218,(R u121 Z2945 121),Z952⟩,⟨(R u71 Z1174 71),(R u110 Z2381 110),Z3632,(R u71 Z1174 71)⟩⟩,⟨⟨(R Z491 u90 90),Z1560,Z2659,Z4015⟩,⟨Z771,(R u110 (R u101 Z1939 101) 110),Z2836,Z4167⟩,⟨Z1001,(R u60 Z2237 60),(R u121 Z3037 121),Z1001⟩,⟨Z1222,(R Z2432 u103 103),(R u3 Z3899 3),Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1227,(R (R Z2460 u64 64) u176 176),(R u3 Z3915 3)⟩,⟨Z529,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u60 Z2664 60),Z4041⟩,⟨Z790,Z2049,Z2847,Z790⟩,⟨Z1007,(R u60 Z2243 60),Z3105,Z1007⟩⟩,⟨⟨Z184,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u121 Z2529 121),Z3951⟩,⟨Z578,Z1753,(R Z2697 u124 124),Z4064⟩,⟨(R u65 Z849 65),(R u121 Z2102 121),(R Z2910 u128 128),(R u65 Z849 65)⟩,⟨Z1060,(R u110 (R u101 Z2310 101) 110),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z1060⟩⟩,⟨⟨(R u71 Z362 71),Z1426,Z2593,Z3974⟩,⟨Z637,(R (R (R Z1843 u4 4) u35 35) u164 164),Z2769,Z4112⟩,⟨Z909,Z2167,(R u121 Z2934 121),Z909⟩,⟨Z1123,(R u110 Z2369 110),(R Z3258 u128 128),Z1123⟩⟩,⟨⟨Z453,Z1529,Z2647,Z3997⟩,⟨(R u110 Z697 110),(R u101 Z1892 101),Z2796,Z4148⟩,⟨(R Z966 u67 67),Z2223,Z2999,(R Z966 u67 67)⟩,⟨Z1197,Z2409,Z3668,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1235,(R u110 Z2465 110),(R u3 Z3927 3)⟩,⟨(R Z541 u67 67),(R (R Z1654 u95 95) u128 128),Z2674,Z4046⟩,⟨Z796,Z2055,(R Z2856 u103 103),Z796⟩,⟨Z1016,Z2254,(R u57 Z3112 57),Z1016⟩⟩,⟨⟨(R Z188 u67 67),Z1341,Z2554,Z3956⟩,⟨Z592,Z1758,(R u101 Z2729 101),Z4072⟩,⟨Z864,Z2117,(R u57 Z2921 57),Z864⟩,⟨(R Z1072 u69 69),(R u101 Z2317 101),(R (R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64) u190 190),(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1444 u90 90) u124 124),(R (R (R Z2618 u19 19) u35 35) u179 179),Z3979⟩,⟨(R Z651 u69 69),Z1848,Z2780,Z4134⟩,⟨(R Z915 u90 90),(R (R (R Z2194 u11 11) u35 35) u171 171),(R u121 Z2938 121),(R Z915 u90 90)⟩,⟨Z1127,(R u110 Z2373 110),(R (R Z3262 u95 95) u128 128),Z1127⟩⟩,⟨⟨Z467,Z1536,Z2651,Z4002⟩,⟨(R u71 Z740 71),(R u37 Z1908 37),Z2802,Z4154⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),Z2230,(R u60 (R u57 Z3003 57) 60),(R (R (R Z992 u19 19) u28 28) u148 148)⟩,⟨Z1212,Z2415,Z3756,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z1274 121),(R Z2486 u128 128),(R u3 Z3937 3)⟩,⟨(R (R (R Z569 u11 11) u28 28) u140 140),(R Z1658 u128 128),Z2680,Z4053⟩,⟨Z801,(R Z2060 u103 103),(R (R Z2880 u64 64) u184 184),Z801⟩,⟨Z1020,Z2262,(R u121 Z3137 121),Z1020⟩⟩,⟨⟨Z287,Z1381,(R (R Z2565 u58 58) u178 178),Z3961⟩,⟨Z596,(R Z1763 u97 97),Z2748,Z4077⟩,⟨(R u26 Z882 26),(R (R Z2141 u58 58) u170 170),(R u57 Z2925 57),(R u26 Z882 26)⟩,⟨Z1089,(R u110 Z2358 110),(R u110 Z3204 110),Z1089⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1470 u30 30) u157 157),Z2639,Z3984⟩,⟨(R u110 Z682 110),Z1865,Z2786,Z4139⟩,⟨Z947,Z2214,(R u121 Z2942 121),Z947⟩,⟨(R u71 Z1165 71),(R u110 Z2377 110),Z3491,(R u71 Z1165 71)⟩⟩,⟨⟨Z481,Z1546,(R u60 Z2655 60),Z4011⟩,⟨(R Z754 u95 95),(R u101 Z1934 101),Z2811,Z4161⟩,⟨Z997,Z2234,(R u57 Z3013 57),Z997⟩,⟨Z1219,Z2424,Z3868,Z1219⟩⟩⟩,⟨⟨⟨Z180,(R u121 Z1280 121),(R u121 Z2516 121),Z3943⟩,⟨Z573,Z1749,Z2689,Z4059⟩,⟨Z808,(R u57 Z2070 57),(R Z2906 u128 128),Z808⟩,⟨Z1053,(R Z2272 u124 124),(R u121 Z3144 121),Z1053⟩⟩,⟨⟨(R u71 Z320 71),Z1391,Z2589,Z3968⟩,⟨Z628,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2764,Z4107⟩,⟨Z897,(R u110 Z2154 110),(R u121 Z2930 121),Z897⟩,⟨Z1113,(R u110 Z2365 110),(R (R Z3233 u64 64) u191 191),Z1113⟩⟩,⟨⟨(R u65 Z431 65),(R Z1497 u95 95),Z2643,Z3992⟩,⟨Z692,Z1869,Z2792,Z4143⟩,⟨Z954,Z2219,(R u121 Z2977 121),Z954⟩,⟨(R Z1177 u95 95),Z2382,Z3661,(R Z1177 u95 95)⟩⟩,⟨⟨Z522,Z1566,Z2660,Z4016⟩,⟨Z774,(R u110 (R u101 Z1940 101) 110),Z2837,Z774⟩,⟨Z1002,(R u60 Z2239 60),(R u121 Z3038 121),Z1002⟩,⟨Z1223,(R Z2434 u103 103),(R u3 Z3901 3),Z1223⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479010 ok2479010)
