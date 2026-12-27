import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2287748 : Store4 := (node (node (node (node (node (lf 10872832132) (lf 531476438982516758) (lf 10872832132) (lf 10872832132)) (node (lf 8117414155484147122316) (lf 130857454854342) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228259887) (lf 3227913) (lf 4228259887) (lf 4228259887)) (lf 69823350956087)) (node (node (lf 112711552966797) (lf 14564384921) (lf 112711552966797) (lf 112711552966797)) (node (lf 53330676293649) (lf 16040960235) (lf 53330676293649) (lf 53330676293649)) (node (lf 11879702697) (lf 92369177608216) (lf 11879702697) (lf 11879702697)) (lf 9371810785588483047582)) (node (node (lf 10268876947) (lf 15101304989) (lf 10268876947) (lf 10268876947)) (node (lf 1351717) (lf 1153051262549885104) (lf 1351717) (lf 1351717)) (node (lf 409636) (lf 1490998) (lf 409636) (lf 409636)) (lf 112163609419908)) (node (node (lf 6789122479188201341064) (lf 436899747296051232) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 128105521160329) (lf 999532) (lf 128105521160329) (lf 128105521160329)) (lf 106115288604825) (lf 14027432133))) (node (node (node (lf 13221798021) (lf 118761685827734) (lf 13221798021) (lf 13221798021)) (node (lf 6375858207) (lf 1908841) (lf 6375858207) (lf 6375858207)) (node (lf 12819226795) (lf 3260687) (lf 12819226795) (lf 12819226795)) (lf 106115691405471)) (node (node (lf 3288473609) (lf 15101272265) (lf 3288473609) (lf 3288473609)) (node (lf 123708011454623) (lf 15906726061) (lf 123708011454623) (lf 123708011454623)) (node (lf 11879686313) (lf 117657945423896) (lf 11879686313) (lf 11879686313)) (lf 106115691421881)) (node (node (lf 1237015) (lf 1576329145188270110) (lf 1237015) (lf 1237015)) (node (lf 368677) (lf 1040503) (lf 368677) (lf 368677)) (node (lf 34638307581975) (lf 109963645616186) (lf 34638307581975) (lf 34638307581975)) (lf 15436792007)) (node (node (lf 7969822190145161576584) (lf 9445746397716005191840) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8560118009301034107016) (lf 572024230805094494) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 104466222637226) (lf 53331750363153))) (node (node (node (lf 1188972293469110281) (lf 53332287348761) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12819095707) (lf 7047274569) (lf 12819095707) (lf 12819095707)) (node (lf 8781505959783715651750) (lf 3277119) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 140200686117047)) (node (node (lf 10805715081) (lf 14967087323) (lf 10805715081) (lf 10805715081)) (node (lf 123708011454621) (lf 16040943847) (lf 123708011454621) (lf 123708011454621)) (node (lf 106114751733905) (lf 100066832859176) (lf 106114751733905) (lf 106114751733905)) (lf 7121298999747529801888)) (node (node (lf 100615985504407) (lf 140202833862815) (lf 100615985504407) (lf 100615985504407)) (node (lf 1324087980348211239) (lf 8523800663) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 855785096552431766) (lf 1638472) (lf 855785096552431766) (lf 855785096552431766)) (lf 114912455598217)) (node (node (lf 102814874558611) (lf 7315726373) (lf 102814874558611) (lf 102814874558611)) (node (lf 129205167038635) (lf 140754603065534) (lf 129205167038635) (lf 129205167038635)) (lf 106115557187741) (lf 15101206729))) (node (node (node (lf 110512261243017) (lf 6510288921) (lf 110512261243017) (lf 110512261243017)) (node (lf 53330676293663) (lf 15638257833) (lf 53330676293663) (lf 53330676293663)) (node (lf 97318524526761) (lf 3285391) (lf 97318524526761) (lf 97318524526761)) (lf 105015911309471)) (node (node (lf 84672462880915) (lf 6510321693) (lf 84672462880915) (lf 84672462880915)) (node (lf 123708011454609) (lf 1153052362330144944) (lf 123708011454609) (lf 123708011454609)) (node (lf 450611) (lf 102266124582956) (lf 450611) (lf 450611)) (lf 9445602264933327044768)) (node (node (lf 1253401) (lf 1843297) (lf 1253401) (lf 1253401)) (node (lf 1384489) (lf 1040507) (lf 1384489) (lf 1384489)) (node (lf 104465886920854) (lf 2080894) (lf 104465886920854) (lf 104465886920854)) (lf 8560262142083443753096)) (node (node (lf 1286173) (lf 1892455) (lf 1286173) (lf 1286173)) (node (lf 130304812884109) (lf 17249067233) (lf 130304812884109) (lf 130304812884109)) (lf 1564735) (lf 1761367)))) (node (node (node (node (lf 10000343173) (lf 122060287959238) (lf 10000343173) (lf 10000343173)) (node (lf 8117414157133615890572) (lf 130857454854310) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7449468967) (lf 3293449) (lf 7449468967) (lf 7449468967)) (lf 96114251522628260181950494)) (node (node (lf 148437157003280) (lf 123709622509769) (lf 148437157003280) (lf 148437157003280)) (node (lf 106113677910173) (lf 130857723322538) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953460911) (lf 100065759117336) (lf 12953460911) (lf 12953460911)) (lf 4362584112)) (node (node (lf 86321931657349) (lf 14832738461) (lf 86321931657349) (lf 86321931657349)) (node (lf 3020234789) (lf 974899) (lf 3020234789) (lf 3020234789)) (node (lf 409620) (lf 117659958689846) (lf 409620) (lf 409620)) (lf 127008023060679)) (node (node (lf 7969714099905612644488) (lf 123710025212113) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 6789194545579406164104) (lf 999516) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 101717040758936) (lf 15906513101))) (node (node (node (lf 1122313) (lf 122060220711062) (lf 1122313) (lf 1122313)) (node (lf 10805829783) (lf 860263) (lf 10805829783) (lf 10805829783)) (node (lf 16040452267) (lf 3309863) (lf 16040452267) (lf 16040452267)) (lf 140200686117051)) (node (node (lf 5435957257) (lf 15101272217) (lf 5435957257) (lf 5435957257)) (node (lf 88521223381137) (lf 15906480301) (lf 88521223381137) (lf 88521223381137)) (node (lf 106114751766673) (lf 105563585773596) (lf 106114751766673) (lf 106114751766673)) (lf 106115691389089)) (node (node (lf 47832447000599) (lf 123710025195735) (lf 47832447000599) (lf 47832447000599)) (node (lf 95119098552483) (lf 974951) (lf 95119098552483) (lf 95119098552483)) (node (lf 531458844581576742) (lf 117660227125306) (lf 531458844581576742) (lf 531458844581576742)) (lf 57180510879817)) (node (node (lf 7969822190145161560200) (lf 9445746397716005126304) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1400875) (lf 572024230804963390) (lf 1400875) (lf 1400875)) (lf 104466222637210) (lf 14027432137))) (node (node (node (lf 92919001325701) (lf 5973401673) (lf 92919001325701) (lf 92919001325701)) (node (lf 14966579355) (lf 860233) (lf 14966579355) (lf 14966579355)) (node (lf 1450033) (lf 3350935) (lf 1450033) (lf 1450033)) (lf 140200686117039)) (node (node (lf 11879587985) (lf 14967070875) (lf 11879587985) (lf 11879587985)) (node (lf 106113677861009) (lf 17114718443) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953460905) (lf 102265856147496) (lf 12953460905) (lf 12953460905)) (lf 9445602264933595545776)) (node (node (lf 118209782161559) (lf 140202699612375) (lf 118209782161559) (lf 118209782161559)) (node (lf 100616656707747) (lf 8523800631) (lf 100616656707747) (lf 100616656707747)) (node (lf 104465954168998) (lf 1753174) (lf 104465954168998) (lf 104465954168998)) (lf 8560262142083443769540)) (node (node (lf 120409073885339) (lf 884840) (lf 120409073885339) (lf 120409073885339)) (node (lf 1053944579064422562) (lf 140754602934462) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 103916399599773) (lf 15101206673))) (node (node (node (lf 95118293082253) (lf 5973286937) (lf 95118293082253) (lf 95118293082253)) (node (lf 35736342732825) (lf 128108608430249) (lf 35736342732825) (lf 35736342732825)) (node (lf 106114751783085) (lf 3342703) (lf 106114751783085) (lf 106114751783085)) (lf 140200551866551)) (node (node (lf 1220629) (lf 15101305051) (lf 1220629) (lf 1220629)) (node (lf 11208532131) (lf 1071986469257216176) (lf 11208532131) (lf 11208532131)) (node (lf 483379) (lf 1409068) (lf 483379) (lf 483379)) (lf 9445602263833815416992)) (node (node (lf 396334361072549908) (lf 53332690051105) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 26940786663461) (lf 1007675) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115288719529) (lf 117661166649416) (lf 106115288719529) (lf 106115288719529)) (lf 1925325)) (node (node (lf 121506840682637) (lf 64878568865895) (lf 121506840682637) (lf 121506840682637)) (node (lf 8707709976289488486540) (lf 17249067201) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 69823350956091) (lf 64877494992983)))) (node (node (node (node (lf 13221568645) (lf 999917878962077846) (lf 13221568645) (lf 13221568645)) (node (lf 4228128799) (lf 127558852591782) (lf 4228128799) (lf 4228128799)) (node (lf 7449600047) (lf 3162383) (lf 7449600047) (lf 7449600047)) (lf 106115691405495)) (node (node (lf 1433759) (lf 123709622509721) (lf 1433759) (lf 1433759)) (node (lf 106113677910169) (lf 1941613) (lf 106113677910169) (lf 106113677910169)) (node (lf 106114751766697) (lf 1245208) (lf 106114751766697) (lf 106114751766697)) (lf 4362584096)) (node (node (lf 10537345173) (lf 1826911) (lf 10537345173) (lf 10537345173)) (node (lf 3020234789) (lf 1007667) (lf 3020234789) (lf 3020234789)) (node (lf 294932) (lf 123157516910646) (lf 294932) (lf 294932)) (lf 14362935495)) (node (node (lf 7969822190145161576596) (lf 123710025113761) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8560081976655523119240) (lf 884828) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 105565532782744) (lf 8707854109071898083468))) (node (node (node (lf 40133852274697) (lf 1777753) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819112095) (lf 7047274569) (lf 12819112095) (lf 12819112095)) (node (lf 12819226791) (lf 3326247) (lf 12819226791) (lf 12819226791)) (lf 106115691372719)) (node (node (lf 5436219409) (lf 14564270233) (lf 5436219409) (lf 5436219409)) (node (lf 106113677893785) (lf 1957999) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953460909) (lf 1277980) (lf 12953460909) (lf 12953460909)) (lf 106115557171361)) (node (node (lf 47832447049751) (lf 140202833862875) (lf 47832447049751) (lf 47832447049751)) (node (lf 95119098552453) (lf 974935) (lf 95119098552453) (lf 95119098552453)) (node (lf 531458844581576726) (lf 1572928) (lf 531458844581576726) (lf 531458844581576726)) (lf 57180510822408)) (node (node (lf 87421711769747) (lf 9445746397715736690848) (lf 87421711769747) (lf 87421711769747)) (node (lf 102816082665643) (lf 140203773386943) (lf 102816082665643) (lf 102816082665643)) (lf 103366643761306) (lf 15101206733))) (node (node (node (lf 110511187370117) (lf 5973401625) (lf 110511187370117) (lf 110511187370117)) (node (lf 14966841503) (lf 860201) (lf 14966841503) (lf 14966841503)) (node (lf 35737416605737) (lf 3277151) (lf 35737416605737) (lf 35737416605737)) (lf 140200686117023)) (node (node (lf 7674638256168252833928) (lf 122060556427418) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 123705863905425) (lf 17114718439) (lf 123705863905425) (lf 123705863905425)) (node (lf 11879653521) (lf 1376296) (lf 11879653521) (lf 11879653521)) (lf 9445602264933595545760)) (node (node (lf 100615985488019) (lf 1144037465621479582) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617059377319) (lf 7986798679) (lf 100617059377319) (lf 100617059377319)) (node (lf 104465954168982) (lf 1835104) (lf 104465954168982) (lf 104465954168982)) (lf 8560262138234951729288)) (node (node (lf 981886983952629915) (lf 7248609316) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1417261) (lf 1153061708313116862) (lf 1417261) (lf 1417261)) (lf 106115557073053) (lf 1810649))) (node (node (node (lf 112711552868493) (lf 15101272279) (lf 112711552868493) (lf 112711552868493)) (node (lf 53330676293661) (lf 15638012073) (lf 53330676293661) (lf 53330676293661)) (node (lf 11879702701) (lf 3252619) (lf 11879702701) (lf 11879702701)) (lf 140200551866543)) (node (node (lf 1946361877) (lf 14832853149) (lf 1946361877) (lf 1946361877)) (node (lf 11476967587) (lf 1153052362329948336) (lf 11476967587) (lf 11476967587)) (node (lf 3959873587) (lf 117659287601196) (lf 3959873587) (lf 3959873587)) (lf 13758963909)) (node (node (lf 396334361072549896) (lf 436900847076180000) (lf 396334361072549896) (lf 396334361072549896)) (node (lf 216195324652584968) (lf 8523833403) (lf 216195324652584968) (lf 216195324652584968)) (node (lf 106115288719513) (lf 123158724870216) (lf 106115288719513) (lf 106115288719513)) (lf 1925339)) (node (node (lf 8117414157133615939732) (lf 531485236149411878) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8707709976289488437388) (lf 141304358772929) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 35738356211759) (lf 531476438982516758)))) (node (node (node (node (lf 11074183301) (lf 122060287959190) (lf 11074183301) (lf 11074183301)) (node (lf 4228112407) (lf 130857387475110) (lf 4228112407) (lf 4228112407)) (node (lf 12819243183) (lf 3244303) (lf 12819243183) (lf 12819243183)) (lf 106115691405487)) (node (node (lf 11678236816) (lf 119311441666201) (lf 11678236816) (lf 11678236816)) (node (lf 123705863954585) (lf 892973) (lf 123705863954585) (lf 123705863954585)) (node (lf 97318390276241) (lf 109961363914776) (lf 97318390276241) (lf 97318390276241)) (lf 4362469408)) (node (node (lf 10268876933) (lf 69825498701911) (lf 10268876933) (lf 10268876933)) (node (lf 335909) (lf 8188248114) (lf 335909) (lf 335909)) (node (lf 1499191) (lf 1523770) (lf 1499191) (lf 1499191)) (lf 15436677319)) (node (node (lf 7969822186296669536392) (lf 9445746397716005191888) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8560118009301034123400) (lf 2089087) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 549473243359494186) (lf 1712209))) (node (node (node (lf 40134926082057) (lf 6510288983) (lf 40134926082057) (lf 40134926082057)) (node (lf 14966595743) (lf 7047274537) (lf 14966595743) (lf 14966595743)) (node (lf 16040583343) (lf 3178801) (lf 16040583343) (lf 16040583343)) (lf 106115691372703)) (node (node (lf 10805715085) (lf 123709622395033) (lf 10805715085) (lf 10805715085)) (node (lf 106113677893777) (lf 201219084509230) (lf 106113677893777) (lf 106113677893777)) (node (lf 11879686289) (lf 117658213859356) (lf 11879686289) (lf 11879686289)) (lf 141300197695649)) (node (node (lf 100615582834835) (lf 140202833862871) (lf 100615582834835) (lf 100615582834835)) (node (lf 1368103) (lf 974903) (lf 1368103) (lf 1368103)) (node (lf 531454995955236886) (lf 117660629778496) (lf 531454995955236886) (lf 531454995955236886)) (lf 114912455614601)) (node (node (lf 102815008792731) (lf 9445746396616225063072) (lf 102815008792731) (lf 102815008792731)) (node (lf 102815948431523) (lf 140754603065566) (lf 102815948431523) (lf 102815948431523)) (lf 106115557187757) (lf 14027432081))) (node (node (node (lf 92919001391241) (lf 6510288969) (lf 92919001391241) (lf 92919001391241)) (node (lf 1318945) (lf 15638257865) (lf 1318945) (lf 1318945)) (node (lf 11215841098488869093392) (lf 3318163) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 105015911309487)) (node (node (lf 10403094675) (lf 1810525) (lf 10403094675) (lf 10403094675)) (node (lf 123708011454617) (lf 17114718383) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953460881) (lf 117659019165736) (lf 12953460881) (lf 12953460881)) (lf 9445602264933595480224)) (node (node (lf 118209782145171) (lf 1144036915530088606) (lf 118209782145171) (lf 118209782145171)) (node (lf 127005875314855) (lf 7986667575) (lf 127005875314855) (lf 127005875314855)) (node (lf 101167352037526) (lf 1884262) (lf 101167352037526) (lf 101167352037526)) (lf 8560262142083443769480)) (node (node (lf 981886983952621714) (lf 852004) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 130303739076749) (lf 140203706269886) (lf 130303739076749) (lf 130303739076749)) (lf 103916332482716) (lf 120960776175764))) (node (node (node (lf 95118293049477) (lf 14564384969) (lf 95118293049477) (lf 95118293049477)) (node (lf 53330676293657) (lf 128108541313192) (lf 53330676293657) (lf 53330676293657)) (node (lf 106114751783081) (lf 3187075) (lf 106114751783081) (lf 106114751783081)) (lf 140200551866527)) (node (node (lf 86321931657363) (lf 15101305037) (lf 86321931657363) (lf 86321931657363)) (node (lf 93469629776035) (lf 1153052362061512880) (lf 93469629776035) (lf 93469629776035)) (node (lf 3422855189) (lf 102266795671606) (lf 3422855189) (lf 3422855189)) (lf 13490495621)) (node (node (lf 396334361072533512) (lf 436900846807679008) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 101716168335497) (lf 8255283293) (lf 101716168335497) (lf 101716168335497)) (node (lf 101717107875993) (lf 123159664394326) (lf 101717107875993) (lf 101717107875993)) (lf 15705260236)) (node (node (lf 8117414157133615939724) (lf 64878166204454) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 3288719399) (lf 17248821441) (lf 3288719399) (lf 3288719399)) (lf 35738356211743) (lf 64877092331542)))))
set_option maxRecDepth 65536 in
private def p2287748 : Prog := (q (q (q (q (q (q (q (q (w 0xd761af821306b9 0xd74107821706b5 0x12c10881fe86bb 0x35c073421185ae) (w 0xc7c187435f8532 0x45e0118117060a 0x502182c2db05c1 0x31413a430f8276)) (q (w 0xc7e04e81a4818b 0x3ca1b0c09f0349 0x2f607e80fb017a 0x502079c0c70281) (w 0x6c07e43638192 0xa9411b82e486cb 0xd6e10a835a86cf 0x9da1b4c133057d))) (q (q (w 0x104033436b8516 0x47c013436d845a 0xdbe0468026823f 0x6240134107820e) (w 0xb3c09c814a8313 0x34e069815686e3 0xb821b9c2db05c5 0x8221bac2d9054e)) (q (w 0xa9415d43778386 0xdee084802686f3 0x3a21bec18502a9 0x55205dc0e70176) (w 0x2341bd40e78336 0xbaa046c16b02da 0x61c0c4437b848e 0x626077816c830f)))) (q (q (q (w 0xdfe0ce819f004d 0xe06076819702d1 0x9c037819902d5 0xb1417141998702) (w 0xe0e00d81988703 0xae0e6802b0395 0x72e0e4829b0389 0x48e09b8123004d)) (q (w 0x75214dc0d70505 0xa1200ac015037e 0x48401341bf81ae 0xa1612582028243) (w 0x3f21c2c05302ad 0x57c0aa43878042 0x3c02f438980a6 0xe2e0bc8152801f))) (q (q (w 0x55a1c6c09b0349 0x35c0a9438f80ae 0x1de04980768723 0x9a049c115034d) (w 0x53208dc12b0236 0x5021c9c04b05ae 0x4341b743958272 0x5620abc15702aa)) (q (w 0xa8415f4159819e 0xdbe01e81428543 0xb6c1cbc23905c5 0xc0618e83008733) (w 0x6641c180ab0105 0xe0e16c82ea863b 0x81e0248245040d 0xb8a1cdc3810285))))) (q (q (q (q (w 0xe040a0439d85b2 0x47e098811e873f 0xe860c7818d004d 0xe721d1c0d502a5) (w 0x2c0eb43a5846e 0xea609c80f2874f 0x7fa1d5c2ab0579 0xc6418443ad8292)) (q (w 0xc6600580628613 0xbaa102c0530409 0x47401343af848a 0x49c013411d825e) (w 0x55602b8154824f 0x8a019c033020d 0x70c14041078612 0xec614582748613))) (q (q (w 0xc7200ac22d0029 0xc1c011431d82e6 0xc0e18b83028047 0x662183c3130619) (w 0xaa40ef419982e6 0xc4e09c814c861b 0xc5e109821b0651 0xc5e18b835b064d)) (q (w 0x1921adc17306c9 0x53c024806301be 0xb441bd4063819e 0x9f206fc2dd02f6) (w 0x5e40ac414f819e 0x16e043805a82b3 0xbaa043c2a70189 0xeaa062c18105a6)))) (q (q (q (w 0x4820f7c12f03de 0x7ac0f24121826a 0x5fc04c81a4826b 0x4c609881ba8133) (w 0x5120f2c2450405 0x36c0a041eb807a 0x36e09c81a30296 0x80a13ec1290571)) (q (w 0x4a41c342b9843e 0xc26158830885a7 0x22e035808b00cd 0xb821b2c239073d) (w 0x3241538141058a 0x8e401e839a86f7 0x14c1108208870f 0xe6e027836c8413))) (q (q (w 0x2fa1b1c13906c5 0xe5a05fc109021a 0xc034410d85b2 0x64074400380ca) (w 0xba616c82e881d3 0x9fa1cbc24703f5 0x284130428d851a 0x15c10540a183d2)) (q (w 0x3540cb815280af 0x7a60c28152832f 0xc22105c0f102d9 0x4ec1b74309852e) (w 0xb4e15582d2873f 0xa8a11ac0730469 0x3c607882a90562 0xa3c158c0c704ed)))))) (q (q (q (q (q (w 0x7e00f80fc851f 0xc3607d82ab0619 0x6260b980730311 0x2fc08780f70545) (w 0x5b404881990342 0x6c0ef818706fe 0x3bc0c481730042 0x62408e830c817f)) (q (w 0x5a40b68091017e 0x36a05fc0ef02e6 0x81c17540db859e 0x7e066801e81df) (w 0x70207bc17b0349 0xb0c0794005800a 0xa5415840f3866a 0x5b61648358821f))) (q (q (w 0xad407982990535 0xd5c167834102da 0x72c14140f38596 0x56406e416d850e) (w 0x1c07140dd8346 0x4c00180670066 0x1e14c827c8007 0x56605980a5004d)) (q (w 0x5460af80d702a1 0x460e6802b0021 0x34c00041898602 0x641b68067008e) (w 0x20d0c209038e 0x37c19c40438086 0x11418e40df867a 0x3dc12d83828383)))) (q (q (q (w 0x3de1ce834702f6 0xcb20e5c0c7061d 0x4341954207821a 0x9f61c581a48413) (w 0xd4a06fc37501bd 0x8841068283872e 0x692143c35506b2 0x2ac03041a584b6)) (q (w 0x7f41a54061802e 0x7f214dc2dd03fb 0x5ee14d82eb02f6 0x5ee0bd824706a5) (w 0x32c0718119024d 0x37404b83188197 0xcec08a80c30126 0x24c1d281c08127))) (q (q (w 0xd4a049c207050e 0x24c0298283041e 0x24c02282068127 0x24e1a680f7066a) (w 0x19c032803102ad 0x434197403180a6 0x24c1aa40c3841e 0x37610782828127)) (q (w 0xfc03340f783f2 0x34c021410d809e 0x10e0af80530062 0x48400a80bb0001) (w 0x10a00ac019053a 0x10e0af8031007e 0x54406980030001 0x35c0af8053071e))))) (q (q (q (q (w 0x11e02380008007 0x57c14380530341 0x1840ab41158126 0x196022815f00ca) (w 0x46407180cd0001 0x3540cb80df0196 0x57c03580ab004e 0x194028804f008a)) (q (w 0x9c0cb817a8197 0x12402880cb002e 0x24c0af828700ca 0x22c00a4065822a) (w 0xd740228019021a 0x24c0af828700ca 0xa0a00ac1150392 0x5608a80150186))) (q (q (w 0x96c17482ad02d9 0x57c06b839d04fa 0x24c14380150006 0x10c07b834e8007) (w 0xc1048093050e 0x77a001c35906aa 0x31200ac0710416 0xb640c0839d034a)) (q (w 0x19616c82c68087 0xd02038c0ef0625 0x10e1a680030086 0xb64045c139058d) (w 0x10c00183450127 0x4bc1ad400386b2 0x42c05e40438332 0x30e1568378817b)))) (q (q (q (w 0x15602a806d0071 0xa3200ac1730029 0xb44049406d85aa 0x1c60798070818b) (w 0x2065c3070635 0x12c0ff40098012 0x37e0b9833a819b 0x21402d40e3865a)) (q (w 0x4e409d833e80b7 0x204017807c810b 0x20614a8086805f 0xb8c16d80cd0305) (w 0x92416681070622 0x9740448107062a 0x802043c09f0432 0x6f40ef4089848a))) (q (q (w 0x3be0428140819b 0x6ec0d980b3030d 0x4ec16e82c68167 0x8cc03b40f781e6) (w 0xa14129800280ef 0x47a001c0f30406 0x41e0dd81b5031e 0x6ec0da812b030d)) (q (w 0xde01b80768217 0x6dc0da812502c5 0x4361af835680ef 0xd5a08ac279038d) (w 0xa041ab4119856a 0x4be14b8356824f 0xd5a0a8c279053d 0x35c1ab416d8532))))))) (q (q (q (q (q (q (w 0x5ce0e1835681af 0xd5a0bdc37706ad 0xc241ab4183837e 0x3c60788356831f) (w 0xd5a003c00706ad 0x5b40c141998722 0x68611c82e48307 0x46a0d2c0c90761)) (q (w 0x2ce08580b3014a 0xe820ccc15f0331 0x5740da81bb026e 0x6cc0c68158826f) (w 0x4641774159826e 0x6fe1108030831b 0x2960ac80a50245 0x3a2082c105055d))) (q (q (w 0x23403e40e9853a 0x3ac088402f805e 0x4f40a58167019e 0x23606381ea80fb) (w 0x2059c16f0165 0x2fc00a82a9003e 0x7740ed833b01c6 0x8a41aa4015865a)) (q (w 0x2c60588354803f 0xd5205fc2fd06a9 0xbfc1aa40eb8456 0x52e12083548223) (w 0xd520acc2f906a9 0x7b41aa4167847e 0x70e12783548383 0xd520e3c24d06a9)))) (q (q (q (w 0x98c1aa41c984a2 0x7760f8835483b7 0xd520f5c26506a9 0x8bc1aa41ed83e6) (w 0x7ce111835483e3 0xd520fec22506a9 0x2dc1aa41ff843a 0x81e11d8354816f)) (q (w 0xd52104c24b06a9 0x29c1aa40a98152 0x2e605c8354814f 0xd5205ac0b506a9) (w 0x99c1aa420b84de 0x88e1348354843b 0xd52112c26b06a9 0x96412a422984da))) (q (q (w 0x8be11e82348457 0x292083c15b020d 0x7840ef40a582ba 0xb020eac1d703aa) (w 0x5cc15c41d783ba 0x7040b3821c846b 0x63c06681d28477 0x77400f820902e6)) (q (w 0x296052813683a7 0x77a09bc1c10415 0x81e0b381c1840e 0x5cc15c812f03a5) (w 0x826119822a83a7 0x61a017c073005d 0x5bc08581b30172 0x42e14e81d680e7))))) (q (q (q (q (w 0x9a0c3c1ed0451 0xaf2054c0a90172 0x2f407d411d823a 0xe8405c8106817b) (w 0x41e0e3818c81f7 0x9a0c6c29104f5 0x13c01f806100aa 0xa740ee81d8807f)) (q (w 0x56c06b81e8809f 0x18608880fa80ab 0x4cc03081110365 0x2dc0dc406182b6) (w 0x77410540fb8222 0x3fc08b41d7803e 0x2d4053802681ff 0x640f88068814f))) (q (q (w 0x2dc075806a83b3 0x824073807480d7 0xe402b80910466 0xc40fe8053007e) (w 0x884033403982be 0x4e029815f0026 0x35c11381150071 0xe3c0aa803101aa)) (q (w 0x14c06980130002 0xd4c020800182be 0x14c0698001008e 0xd4a000c35302be) (w 0x2d403440138712 0x4541024017802e 0x55c01381d9012a 0xe1406a80d7002e)))) (q (q (q (w 0xd4c029815f03fa 0x4a407440138026 0x6cc0588176802f 0x2a40dc40318372) (w 0x40c06840398222 0x42a01fc27b04fe 0x46417b40418222 0x14e0bf814c808f)) (q (w 0xfc00883030615 0xd0400983248023 0x7fc1014013866a 0x15e1cf8346807f) (w 0xcea033c16f0675 0xeb40364069825a 0x2f203ac213059e 0x2460958035035a))) (q (q (w 0x256096816f036d 0xcea05ec1ef0675 0x5d419d40d381da 0x35e094833a81ab) (w 0xcea073c2ab0675 0x3d40bb40ed8552 0x3f607e833a8207 0xcea00ec01d0675)) (q (w 0x49419d40218042 0x3e607c833a824b 0xcea00dc01b0675 0xb4c19d411b8236) (w 0x10e021833a8253 0xcea03bc0770675 0x3c419d4007800e 0x2ce059833a81e3)))))) (q (q (q (q (q (w 0xcea039c0730675 0x5c19d411d823a 0xc607a8030802f 0xcea048c0910675) (w 0xcc15e4095812a 0x3d600083428067 0x14a095c0e703bd 0x4e41a0404d809a)) (q (w 0x16c006811680a7 0x36080800f00be 0x252007c0d70215 0xd1a096c1110152) (w 0x2c4196414d8396 0x52e0a5832c8163 0xcb206ac0d50659 0x8e40fb8045808a))) (q (q (w 0xc0ea4155846e 0x6414e818f02e6 0x41c1ac4003844e 0x3ee09180fa820f) (w 0x1da0abc39f0665 0x4d20b7c0d30152 0x860de82430042 0xd62041c0830659)) (q (w 0x71c11741358386 0x37c00a812903be 0xcb419a834701ae 0x304063835905b6) (w 0x50403282c7007a 0x56079837b0286 0x3c40ef802106a1 0x9dc1b5802f0526)))) (q (q (q (w 0xf409f832d01c6 0x8609d83470076 0x45a017c0430659 0x17c02d81010052) (w 0xbc04d838d034e 0x840a280c1018e 0xd041a38237054a 0x4e409d838105c2)) (q (w 0x561bd8015058a 0xa7413d80c304e5 0xdac063833501ae 0x74c0ee837b0516) (w 0x192010c0f306a6 0x841a8402981e6 0x5600a821b042a 0x97c02e81e7074d))) (q (q (w 0x5cc0bd82450092 0x8610f812f046a 0x79c0e781e504bd 0xcd414e82bb01ca) (w 0x30415680cf054a 0x9ec13f82730562 0x87c010828b06d6 0x342010c21901e6)) (q (w 0x9fc15881050196 0x11c079828b04f6 0x7ec1088359048a 0x86407983530506) (w 0xb7c043402f82f2 0x9cc09f8065058e 0xa4c006802b04ee 0xdec017802106a2))))) (q (q (q (q (w 0x8640d381130202 0x3cc00a8361013e 0xb6c09d82c6801b 0x5641ac401581e6) (w 0xbe0e383588043 0x13201dc1330081 0xb540c6403d85ae 0x10e17d83588083)) (q (w 0xd62023c19b06b1 0x4641ac404985da 0x16e1598358809b 0xd6202ec2b706b1) (w 0x62c1ac405f8322 0x21e129835880cb 0xd6204dc19306b1 0x67c1ac409f832a))) (q (q (w 0x32e0ce83588187 0xd6205fc0bf06b1 0xbd41ac40d18392 0x3c6178835881bf) (w 0xd62082c2f306b1 0xb9c12b411385de 0x1be037832c8233 0xcb2094c1710659)) (q (w 0x2ac19640ad815a 0x2be057832c8157 0xcb203dc07b0659 0x28c196401b8036) (w 0x1fe03f832c8147 0x33203cc0790205 0x23c01781210542 0x7740eb829d043a)))) (q (q (q (w 0x7b4019820a819b 0xa8c0788109004e 0x104026403380b6 0x1740784041855a) (w 0x426076811c8207 0x7da090c0470331 0x3c2097c0450296 0x6c03f413b808e)) (q (w 0x4fe02f810480ff 0xa740ee811106d1 0x27c04d80268287 0xfe09a803e8137) (w 0x122089c1350225 0x8a415e82310232 0x34c0b4411986ce 0x17c05f81b881a7))) (q (q (w 0x13402180f0828b 0x8409a810482b3 0x56604d815882e3 0x9a078c05f01e1) (w 0x3fc0d141738036 0x5aa06dc0db06e2 0x34a037c0e300de 0x30c03740d38196)) (q (w 0x30e05c813080df 0x56207fc0af004d 0x4c602682bf03da 0x5660db81eb0579) (w 0x5ae11283670579 0x6c208cc1190415 0x46a0bac12502b6 0x9a0bbc1b5013e)))))))) (q (q (q (q (q (q (q (w 0x2fc098417b81a6 0x5fe099816d0263 0x3ec03c805106f9 0x13a028c15d014a) (w 0x3c00c8367019a 0x56c1d180a8801f 0x34409f40a580be 0x2940a2811f019b)) (q (w 0x2a2052c15b017e 0x6140338175032e 0x32c08140fb82b6 0x20a081c0270197) (w 0x34e03780d302e6 0x174084812b0239 0x7b40688102823f 0x40e010820b0446))) (q (q (w 0x16c06881db0211 0x42405e81de82e7 0x44e02d81128317 0x29c02d82070205) (w 0xea41a0813b0196 0x29e010814d01d6 0x54c156814f0099 0xd040a680470276)) (q (w 0x5941d4802101e6 0x11e19a80a7052a 0x37a003c04d000d 0xe4c02581790112) (w 0x5ea025c0f30272 0x61a037c0e300de 0x5b415f4089816a 0xac06d40a7809a)))) (q (q (q (w 0xf41a8821300ea 0x49a015c1390516 0xd4c015804d02da 0x3ac007402b838a) (w 0xf608381de801f 0xfc089823b022a 0x11c007802b026a 0xd8c010834d01d6)) (q (w 0xd4410980108057 0x3b401e40758516 0x1d400380a703c6 0x8406b80d901ea) (w 0x1c0fc8012800f 0x11c06c8021001e 0xc941bd802b01e6 0xd32003c34d001a))) (q (q (w 0x744002400f801a 0x4bc105806b03c2 0x2c4075804502ba 0x33408d40058296) (w 0x17c0284013828a 0xbc0ef4021817e 0x7b405e810902d6 0x22409a81188057)) (q (w 0x2fc04f809b03da 0x59c09b403d816e 0x5cc0768032808f 0x11c068802f03be) (w 0x702019c007017e 0xcc06f822300b6 0x3ac034803d008e 0x2fc1d48321016e))))) (q (q (q (q (w 0xac04d4033800e 0x1a405f81b7013e 0xce1b180328057 0x19402f81cb067d) (w 0x19c0ae80ee807b 0x34408d81b70372 0x81a023c0b7017e 0x37c111805180b6)) (q (w 0x2fc06380eb008e 0xf6003803d016e 0x11e05880d5036d 0x2fc02f80950299) (w 0x174078405b800e 0xc8c02d80a900d7 0xcc00380bf007a 0x57405b8012807b))) (q (q (w 0xf405f83310642 0x204009c033000e 0xcc40108004807b 0xcc00380bf007a) (w 0x4d418b40058026 0x834105822303ba 0x1404083208043 0x1240c540058026)) (q (w 0x892009c1ed005e 0x7b4009816b00a2 0x27c04d811b0172 0x6e2009c007017e) (w 0x424095403382c6 0x2a40f5811e807b 0xbc08d803300a3 0x41402c80bf01a2)))) (q (q (q (w 0x4e00380bf0026 0x34408d808d008d 0x1400980bf00be 0x2fc009813f000e) (w 0x62a009c005000e 0x26c024803383da 0x16e01780d1017e 0xbc06880bf00a1)) (q (w 0x14404a805680a3 0x1a405f805b008e 0x7cc19b4051800e 0x13416081510726) (w 0x894114816b06ce 0xcc405c81ed027a 0x19402f809b0666 0x16e00380bf02f2))) (q (q (w 0x11c02e812d02ad 0x1a4028805b01be 0x1400380bf0026 0x4c2009c081000b) (w 0x48c13a82890516 0xec4026405181a2 0x17c064805101be 0xa9c00983630662)) (q (w 0x1600380bf000a 0xaa009c05d0285 0x26c05c832306c6 0x6a40b0805f0092) (w 0x1fc01b80828057 0xd0201bc14b0036 0x2e4032803706c6 0x1c0d4805f0136)))))) (q (q (q (q (q (w 0xdc042836e806f 0x17c00280650056 0x6940bf402b800e 0x30c06a8037854e) (w 0x26c05f80050056 0x2fc019404d800e 0xbc003809f0136 0x30c02680790092)) (q (w 0x1403280bf0056 0x892015c0070136 0x2fc0f6822903ea 0xac003809b0172) (w 0x19c0b781688057 0x4940394033817e 0x13615381a48093 0xce0b080370065))) (q (q (w 0x2fc019804d0091 0xfc18b403382fe 0x841b3803b022a 0x860b0817f017e) (w 0x384048801d03bd 0xd9c0b9811d0582 0x34409980bf0416 0xd200ec1ed005e)) (q (w 0x47415f80f901c2 0xca40208326806b 0xd400f803b80ae 0x2fc01381ed003a) (w 0x34400381610266 0x1b40a48200803b 0xca4191832700fa 0x7402e801300ae)))) (q (q (q (w 0x1dc0238347048a 0xb2c0998161017e 0x892009c00702fe 0xec08581dd06ce) (w 0x11c0b0801301be 0x5c40038133017e 0xcc1a382db0042 0x3b40954013800e)) (q (w 0x17406f8159005e 0x2fc00980a9035a 0xac01b80070266 0xf2009c007000a) (w 0x4cc15e80df005e 0x37c0f58031017e 0xe40dc802500ba 0x2fc09980330026))) (q (q (w 0x2940158005000e 0x1ba002c005000e 0x43c19a40078156 0x11400380d28027) (w 0x2ec004400781c6 0x3a41cd81550013 0x761168019053a 0x36c0be81890045)) (q (w 0x1ba00fc2170132 0x6e07180fd0036 0xd041a380110241 0x3640798373003e) (w 0x22a00fc2170142 0x8e16f802181e6 0x440af800b0219 0x7c0118341039a))))) (q (q (q (q (w 0x85c06b80d901e6 0x18a005c32504e6 0x3f400380e500f6 0x38c1168019053a) (w 0x11406b8351068e 0xe040a080c106e6 0x4613982a501e6 0xd2400fc15f002d)) (q (w 0x304008801b067e 0x35c1b983810282 0x72008c273054a 0x841a8834102be) (w 0x9cc06b801105be 0xd4c13f80028023 0x984072820f019e 0xd440168019053a))) (q (q (w 0x35c06c8099022e 0x2740d3831f0202 0x3cc1c081410182 0x7c1a040038472) (w 0x504060800306a2 0x2c00882390702 0x1c1a34003864a 0x2e18282e5046e)) (q (w 0xd42003c007067d 0x8dc003815f003a 0xe540a0830f0702 0xa4c06b800b04e2) (w 0xe041388140800f 0xc9400382390342 0xd3400980050006 0xe1bd834d001a)))) (q (q (q (w 0x6dc082808f01fd 0x10c03281290196 0x6ec057809a800f 0x14c0a0400b8366) (w 0x4605180fe801b 0x6e00580ad02ed 0x6c00581250641 0xcd200dc04301aa)) (q (w 0x76192800302c2 0x6e1bd80030036 0x10c0598399068d 0xc94002800306f6) (w 0x3200dc01b003a 0x6c001815d018e 0x1a4005400d864a 0xd94005c0d50086))) (q (q (w 0x1400d800d018e 0xd1a006c37b0006 0x10c06a81b700ca 0x12c1a5401b80d2) (w 0xd0400381df010e 0x39c08481ab01be 0x1740348043057a 0x1e05780a3004e)) (q (w 0x1c0ad813b0665 0x37c122825f03ce 0x2bc0d5802700ba 0x5400d80970146) (w 0x6da003c2190086 0x1a402f80d50086 0x6bc03580268037 0x58c00d80a3015e))))))) (q (q (q (q (w 0xc02c800701b2 0x2c002800d06f6 0x12001c37b0006 0xe0068003070e) (w 0xa002c1970021 0x15c06a4007873a 0x24a005c06101f6 0xd02006c0030592)) (q (w 0xc941bd800d0016 0x8dc1d782228017 0x3cc07582d905c6 0x35c05b81b902f2) (w 0x4440b0837b0006 0x3c192400b8016 0x1d2007c00b001b 0x51c02c80030592))) (q (q (w 0x7e40e281830002 0x13a008c00f0002 0x6400b839b0012 0x35c0af8011053a) (w 0x2600780eb06f6 0x1c2005c00b0699 0x3ac16c83410302 0x3141a940118006)) (q (w 0x2c00880030682 0x43c19a8009001e 0x61400281748013 0xd02002c15b01aa) (w 0x2e00182d90042 0x3dc1a380550025 0xd1a007c00b0006 0xdec0058005002a)))) (q (w 0x141478334800b 0x372002c00d001e 0xd040af8001037e 0x43c01483350272) (w 0xc1648005008a 0x8e400340018012 0x10012 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2287748 : (runProg 5 (evenMask 217) (s2287748,get4 s2287748 0) p2287748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  intro h3 h28 h30 h33 h56 h58 h60 h62 h64 h106 h122 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u67 := (R u33 Z3913 33)
  have u26 := (R (R u33 Z4020 33) u90 90)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u50 := (R (R u33 Z4091 33) u114 114)
  have u120 := (R (R u33 Z4095 33) u56 56)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2287748 := ⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z2195 u35 35) u171 171),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z703,(R (R Z2641 u113 113) u123 123),Z703,Z703⟩,⟨(R u7 Z1137 7),Z3353,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z1560⟩,⟨⟨Z293,(R u106 Z2253 106),Z293,Z293⟩,⟨Z778,(R u101 Z2729 101),Z778,Z778⟩,⟨(R u120 Z1215 120),Z3940,(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z1604⟩,⟨⟨(R u106 Z470 106),(R u106 Z2368 106),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z864,(R u120 Z2911 120),Z864,Z864⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u33 Z4036 33),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z1761 u97 97) u114 114)⟩,⟨⟨Z593,(R (R Z2461 u64 64) u176 176),Z593,Z593⟩,⟨Z1016,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z1016,Z1016⟩,Z1437,(R u101 Z1932 101)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z2220 u105 105) u123 123),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z725 7),Z2647,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z1169 71),Z3386,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z1582⟩,⟨⟨(R u7 Z340 7),(R u106 Z2260 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z794,(R u120 Z2783 120),Z794,Z794⟩,⟨(R u120 Z1221 120),Z3952,(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z1633⟩,⟨⟨Z493,(R (R Z2408 u39 39) u45 45),Z493,Z493⟩,⟨(R u50 (R u26 Z882 26) 50),(R u60 (R u57 Z3000 57) 60),(R u50 (R u26 Z882 26) 50),(R u50 (R u26 Z882 26) 50)⟩,⟨Z1358,Z4053,Z1358,Z1358⟩,(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨⟨Z597,Z2484,Z597,Z597⟩,⟨Z1022,(R (R Z3232 u64 64) u191 191),Z1022,Z1022⟩,(R (R Z1495 u89 89) u125 125),Z2029⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z2230,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u71 Z745 71),(R u60 Z2655 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1177,Z3610,Z1177,Z1177⟩,Z1586⟩,⟨⟨(R u71 Z365 71),(R u101 Z2304 101),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z800,(R u120 Z2833 120),Z800,Z800⟩,⟨Z1225,Z3982,Z1225,Z1225⟩,Z1653⟩,⟨⟨Z525,Z2418,Z525,Z525⟩,⟨(R (R Z938 u3 3) u17 17),(R u57 Z3011 57),(R (R Z938 u3 3) u17 17),(R (R Z938 u3 3) u17 17)⟩,⟨(R Z1388 u89 89),(R u33 Z4079 33),(R Z1388 u89 89),(R Z1388 u89 89)⟩,Z1857⟩,⟨⟨Z631,(R u50 Z2554 50),Z631,Z631⟩,⟨Z1058,(R (R Z3259 u123 123) u125 125),Z1058,Z1058⟩,Z1529,(R u120 Z2054 120)⟩⟩,⟨⟨⟨Z187,(R u60 Z2242 60),Z187,Z187⟩,⟨Z768,(R u120 Z2680 120),Z768,Z768⟩,⟨Z1209,Z3823,Z1209,Z1209⟩,Z1591⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R u62 Z2345 62),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z804,(R u120 Z2907 120),Z804,Z804⟩,⟨(R u57 (R u26 Z1239 26) 57),Z4001,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z1657⟩,⟨⟨Z546,Z2435,Z546,Z546⟩,⟨Z970,(R u62 (R u57 Z3106 57) 62),Z970,Z970⟩,⟨(R (R Z1393 u89 89) u123 123),(R u33 Z4101 33),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,Z1870⟩,⟨⟨Z652,Z2594,Z652,Z652⟩,⟨Z1122,(R u120 Z3298 120),Z1122,Z1122⟩,Z1553,Z2170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z2217 u105 105) u123 123),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z704,(R (R Z2642 u113 113) u123 123),Z704,Z704⟩,⟨(R u7 Z1148 7),Z3357,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z1579⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2254,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z787,(R (R Z2748 u113 113) u125 125),Z787,Z787⟩,⟨(R u120 Z1217 120),Z3943,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨⟨Z477,(R u106 Z2373 106),Z477,Z477⟩,⟨(R u26 Z875 26),(R u57 Z2922 57),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z4042,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,Z1799⟩,⟨⟨Z594,Z2463,Z594,Z594⟩,⟨Z1017,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z1017,Z1017⟩,(R (R Z1444 u90 90) u124 124),(R u101 Z1934 101)⟩⟩,⟨⟨⟨Z141,(R (R Z2222 u105 105) u123 123),Z141,Z141⟩,⟨(R u71 Z736 71),(R u60 (R u50 Z2649 50) 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z1171 71),Z3505,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z1583⟩,⟨⟨(R u7 Z341 7),(R u106 Z2262 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z795,(R u120 Z2795 120),Z795,Z795⟩,⟨Z1222,Z3965,Z1222,Z1222⟩,Z1638⟩,⟨⟨Z503,Z2409,Z503,Z503⟩,⟨Z891,(R u60 (R u57 Z3001 57) 60),Z891,Z891⟩,⟨(R (R Z1363 u28 28) u155 155),Z4057,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R (R (R Z1839 u34 34) u35 35) u164 164)⟩,⟨⟨Z598,Z2485,Z598,Z598⟩,⟨Z1023,(R (R Z3234 u64 64) u191 191),Z1023,Z1023⟩,(R (R Z1496 u89 89) u125 125),(R u120 Z2049 120)⟩⟩,⟨⟨⟨Z181,(R u60 Z2231 60),Z181,Z181⟩,⟨(R u71 Z746 71),(R u60 (R u50 Z2661 50) 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1182,Z3613,Z1182,Z1182⟩,Z1588⟩,⟨⟨(R u71 Z368 71),(R u101 Z2317 101),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z801,(R u120 Z2834 120),Z801,Z801⟩,⟨(R u120 Z1226 120),Z3983,(R u120 Z1226 120),(R u120 Z1226 120)⟩,Z1654⟩,⟨⟨Z529,Z2420,Z529,Z529⟩,⟨Z945,(R u57 Z3012 57),Z945,Z945⟩,⟨(R (R Z1389 u89 89) u123 123),(R u33 Z4087 33),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,Z1865⟩,⟨⟨Z635,(R (R (R u50 (R (R Z2562 u34 34) u49 49) 50) u58 58) u178 178),Z635,Z635⟩,⟨(R Z1075 u69 69),(R (R Z3260 u123 123) u125 125),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1534,(R u120 Z2057 120)⟩⟩,⟨⟨⟨Z287,(R u60 Z2243 60),Z287,Z287⟩,⟨Z770,Z2683,Z770,Z770⟩,⟨Z1210,Z3825,Z1210,Z1210⟩,Z1592⟩,⟨⟨Z440,(R u106 Z2356 106),Z440,Z440⟩,⟨(R u65 Z840 65),(R u120 Z2908 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u33 Z4003 33),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z1658⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z2439,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z971,(R u62 (R u57 Z3112 57) 62),Z971,Z971⟩,⟨Z1425,Z4106,Z1425,Z1425⟩,(R u101 Z1892 101)⟩,⟨⟨Z693,(R (R (R Z2615 u35 35) u49 49) u179 179),Z693,Z693⟩,⟨Z1126,(R u120 Z3299 120),Z1126,Z1126⟩,Z1557,(R (R (R Z2191 u35 35) u41 41) u171 171)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z2218 u105 105),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z713 7),(R (R Z2644 u113 113) u123 123),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1149 7),Z3382,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z1580⟩,⟨⟨(R u71 Z330 71),Z2256,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z790,Z2753,Z790,Z790⟩,⟨Z1219,(R u33 Z3946 33),Z1219,Z1219⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨⟨(R u106 Z479 106),Z2382,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u50 Z877 50),(R u57 Z2925 57),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z4043,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨⟨Z595,Z2470,Z595,Z595⟩,⟨Z1019,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z1019,Z1019⟩,(R (R Z1446 u90 90) u124 124),Z1957⟩⟩,⟨⟨⟨Z159,Z2223,Z159,Z159⟩,⟨(R u71 Z739 71),(R u50 Z2650 50),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z1172 71),Z3506,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z1584⟩,⟨⟨(R u7 Z344 7),(R u106 Z2264 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z796,Z2806,Z796,Z796⟩,⟨(R u120 Z1223 120),(R u33 Z3966 33),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z1644⟩,⟨⟨Z512,Z2411,Z512,Z512⟩,⟨Z902,(R u60 (R u57 Z3002 57) 60),Z902,Z902⟩,⟨(R (R Z1364 u28 28) u155 155),(R u33 Z4065 33),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R (R (R Z1842 u34 34) u35 35) u164 164)⟩,⟨⟨Z626,Z2486,Z626,Z626⟩,⟨Z1051,Z3257,Z1051,Z1051⟩,(R (R Z1498 u89 89) u125 125),(R u120 Z2051 120)⟩⟩,⟨⟨⟨Z182,(R u60 Z2233 60),Z182,Z182⟩,⟨(R u71 Z751 71),(R u60 (R u50 Z2662 50) 60),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1193,Z3754,Z1193,Z1193⟩,Z1589⟩,⟨⟨Z386,(R (R Z2325 u105 105) u125 125),Z386,Z386⟩,⟨Z802,(R u120 Z2837 120),Z802,Z802⟩,⟨(R u120 Z1227 120),(R u33 Z3985 33),(R u120 Z1227 120),(R u120 Z1227 120)⟩,Z1655⟩,⟨⟨Z531,(R Z2432 u103 103),Z531,Z531⟩,⟨Z948,(R u57 Z3013 57),Z948,Z948⟩,⟨(R (R Z1390 u89 89) u123 123),(R u33 Z4089 33),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,Z1868⟩,⟨⟨(R Z649 u69 69),(R (R (R u50 (R Z2563 u49 49) 50) u58 58) u178 178),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1076,(R Z3262 u123 123),Z1076,Z1076⟩,Z1540,(R u122 (R u106 Z2155 106) 122)⟩⟩,⟨⟨⟨Z289,(R u106 Z2250 106),Z289,Z289⟩,⟨Z774,(R u120 Z2692 120),Z774,Z774⟩,⟨(R u120 Z1212 120),Z3854,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z1594⟩,⟨⟨(R u26 Z452 26),(R u106 Z2362 106),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u65 Z843 65),(R u120 Z2909 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z1248 57),Z4009,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u106 Z1749 106)⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R (R Z2458 u64 64) u176 176),(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,⟨(R (R Z991 u28 28) u148 148),(R u57 Z3118 57),(R (R Z991 u28 28) u148 148),(R (R Z991 u28 28) u148 148)⟩,⟨Z1426,Z4107,Z1426,Z1426⟩,(R u101 Z1901 101)⟩,⟨⟨Z701,(R (R Z2616 u49 49) u179 179),Z701,Z701⟩,⟨Z1128,Z3300,Z1128,Z1128⟩,Z1558,(R (R Z2193 u41 41) u171 171)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R (R Z2219 u105 105) u123 123),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z722 7),(R (R Z2646 u113 113) u123 123),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z1163 71),Z3385,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z1581⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2258,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z791,(R u62 (R u50 Z2771 50) 62),Z791,Z791⟩,⟨Z1220,Z3948,Z1220,Z1220⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨⟨(R u106 Z481 106),Z2388,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u50 (R u26 Z879 26) 50),(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185),(R u50 (R u26 Z879 26) 50),(R u50 (R u26 Z879 26) 50)⟩,⟨Z1341,(R u33 Z4051 33),Z1341,Z1341⟩,(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨⟨Z596,Z2482,Z596,Z596⟩,⟨Z1021,Z3211,Z1021,Z1021⟩,(R (R Z1469 u30 30) u157 157),Z2011⟩⟩,⟨⟨⟨Z161,(R u60 Z2229 60),Z161,Z161⟩,⟨(R u71 Z740 71),(R u50 Z2651 50),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z1175 71),Z3545,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z1585⟩,⟨⟨(R u71 Z362 71),Z2267,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z798,(R (R (R Z2830 u39 39) u53 53) u56 56),Z798,Z798⟩,⟨(R u120 Z1224 120),Z3972,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z1651⟩,⟨⟨Z522,Z2414,Z522,Z522⟩,⟨Z917,(R u60 (R u57 Z3003 57) 60),Z917,Z917⟩,⟨(R (R Z1365 u28 28) u155 155),Z4071,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,Z1851⟩,⟨⟨Z628,Z2487,Z628,Z628⟩,⟨Z1054,(R (R Z3258 u123 123) u125 125),Z1054,Z1054⟩,Z1528,(R u120 Z2053 120)⟩⟩,⟨⟨⟨Z184,(R u60 Z2240 60),Z184,Z184⟩,⟨Z758,(R u120 Z2679 120),Z758,Z758⟩,⟨(R Z1205 u56 56),Z3756,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z1590⟩,⟨⟨(R u65 Z418 65),Z2329,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z803,(R u120 Z2841 120),Z803,Z803⟩,⟨(R u120 Z1228 120),Z3991,(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z1656⟩,⟨⟨Z535,(R Z2434 u103 103),Z535,Z535⟩,⟨Z952,(R u57 Z3015 57),Z952,Z952⟩,⟨(R (R Z1391 u89 89) u123 123),(R u33 Z4093 33),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,Z1869⟩,⟨⟨(R Z651 u69 69),(R (R (R u50 (R (R Z2565 u34 34) u49 49) 50) u58 58) u178 178),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1121,(R (R Z3263 u123 123) u125 125),Z1121,Z1121⟩,(R (R Z1551 u90 90) u126 126),(R u106 (R Z2165 u105 105) 106)⟩⟩,⟨⟨⟨Z290,(R u106 Z2251 106),Z290,Z290⟩,⟨Z777,(R (R Z2697 u114 114) u124 124),Z777,Z777⟩,⟨Z1213,Z3866,Z1213,Z1213⟩,Z1595⟩,⟨⟨Z467,(R u106 Z2366 106),Z467,Z467⟩,⟨(R (R Z859 u89 89) u113 113),(R u120 Z2910 120),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u26 Z1296 26),Z4034,(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u106 Z1753 106)⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R Z2460 u64 64) u176 176),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1004,(R u62 Z3166 62),Z1004,Z1004⟩,⟨Z1428,Z4140,Z1428,Z1428⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,⟨⟨Z702,(R (R (R Z2618 u35 35) u49 49) u179 179),Z702,Z702⟩,⟨(R u7 Z1135 7),(R u120 Z3310 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z1559,(R (R (R Z2194 u35 35) u41 41) u171 171)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2287748 ok2287748)
