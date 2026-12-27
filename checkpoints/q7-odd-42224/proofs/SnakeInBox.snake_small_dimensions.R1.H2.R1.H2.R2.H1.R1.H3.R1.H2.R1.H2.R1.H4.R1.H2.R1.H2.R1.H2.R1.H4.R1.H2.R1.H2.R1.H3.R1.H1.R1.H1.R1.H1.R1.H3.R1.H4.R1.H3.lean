import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2444000 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3959857181) (lf 16040943843) (lf 125354795368476)) (node (lf 117110136348821) (lf 7969930299079227113608) (lf 1007667) (lf 13423370312)) (node (lf 125906229436579) (lf 121510599237781) (lf 3252619) (lf 138553901154406)) (node (lf 8781505959783715651750) (lf 1826911) (lf 3285391) (lf 8781505959783715651750))) (node (node (lf 13221798021) (lf 17114325179) (lf 139104396091627) (lf 125355600674856)) (node (lf 6241394717) (lf 1794243) (lf 16711884985) (lf 16913031292)) (node (lf 11342766243) (lf 16711885001) (lf 3424537) (lf 11342766243)) (node (lf 16174686377) (lf 15772475619) (lf 3416479) (lf 16174686377))) (node (node (lf 95118293082253) (lf 811075) (lf 9298240007368016167084) (lf 126455380754476)) (node (lf 6375612447) (lf 15906480269) (lf 16846250171) (lf 15301640271)) (node (lf 102815948431523) (lf 53332555817045) (lf 3277119) (lf 102815948431523)) (node (lf 1387137825643986964) (lf 131407143526599) (lf 15435874311) (lf 1387137825643986964))) (node (node (lf 9731940489) (lf 125908377215173) (lf 9372026984762366017742) (lf 136351522422836)) (node (lf 8338730055520019054755) (lf 114912724066449) (lf 2089213) (lf 136353669906516)) (node (lf 792728653582860428) (lf 123709890928845) (lf 3424597) (lf 792728653582860428)) (node (lf 16711622837) (lf 7584129065) (lf 15435874328) (lf 16711622837)))) (node (node (node (lf 13020446852) (lf 8389091357) (lf 9224444023324234498218) (lf 138548935098396)) (node (lf 116560313417877) (lf 972891882211803272) (lf 2056419) (lf 14228676692)) (node (lf 99517145063557) (lf 990910679573217428) (lf 3416479) (lf 139654083887216)) (node (lf 97318524526761) (lf 1144037465621479630) (lf 3359091) (lf 97318524526761))) (node (node (lf 22541666164741) (lf 12819325103) (lf 139104127639725) (lf 138549740404776)) (node (lf 86322065875085) (lf 5436448837) (lf 8389615723) (lf 116561655005256)) (node (lf 15503532199) (lf 1794139) (lf 3244315) (lf 15503532199)) (node (lf 3959857203) (lf 1876069) (lf 3539325) (lf 3959857203))) (node (node (lf 253969) (lf 1859779) (lf 9298240007367613317292) (lf 139649520484396)) (node (lf 10625473221738958618640) (lf 909391) (lf 8389501021) (lf 16107044943)) (node (lf 129205167022243) (lf 68725987057749) (lf 3195205) (lf 129205167022243)) (node (lf 99517749035156) (lf 130857387475110) (lf 10469212184) (lf 99517749035156))) (node (node (lf 11879587985) (lf 117111747289221) (lf 1974385) (lf 13087752250)) (node (lf 55528894275619) (lf 6107603027) (lf 2089185) (lf 126458870415456)) (node (lf 1062946280693858444) (lf 123709890863261) (lf 3277149) (lf 1062946280693858444)) (node (lf 4228341787) (lf 8121098313) (lf 17046683672) (lf 4228341787)))) (node (node (node (lf 10000343173) (lf 8388976669) (lf 68727060930661) (lf 102265856147496)) (node (lf 153933775577096) (lf 876623) (lf 1859763) (lf 15302418532)) (node (lf 125906229502117) (lf 1777875) (lf 3326217) (lf 125906229502117)) (node (lf 16174686383) (lf 1585320401457348640) (lf 3424633) (lf 16174686383))) (node (node (lf 92918464454789) (lf 1564857) (lf 139104396091597) (lf 11543273516)) (node (lf 121506840682637) (lf 5167947789) (lf 8523833403) (lf 131954818023496)) (node (lf 1384489) (lf 16846135515) (lf 3277089) (lf 1384489)) (node (lf 12550840499) (lf 130307497435301) (lf 3441023) (lf 12550840499))) (node (node (lf 9961593105864873607174) (lf 55531042086981) (lf 69826572574767) (lf 109963242962996)) (node (lf 123156108116112) (lf 1958095) (lf 139105067180253) (lf 16912449615)) (node (lf 1417261) (lf 68725718556749) (lf 3195211) (lf 1417261)) (node (lf 104465954128038) (lf 8121098343) (lf 12482723864) (lf 104465954128038))) (node (node (lf 46730922074131) (lf 8412634141899923931268) (lf 132507192107217) (lf 116560715481146)) (node (lf 55528894308389) (lf 1794259) (lf 2072801) (lf 139653010145376)) (node (lf 11879702699) (lf 139103053717661) (lf 3440993) (lf 11879702699)) (node (lf 102816351084699) (lf 1925227) (lf 102265050841116) (lf 102816351084699)))) (node (node (node (lf 11074117765) (lf 69823216705567) (lf 68726792429645) (lf 11274936360)) (node (lf 14631010459) (lf 1794253) (lf 8121147495) (lf 16107724912)) (node (lf 8412526040113757855906) (lf 14564368585) (lf 3260687) (lf 8412526040113757855906)) (node (lf 11879686289) (lf 106993846205060452603936802) (lf 3187075) (lf 11879686289))) (node (node (lf 92368641532036) (lf 1450145) (lf 139104127590573) (lf 13892943916)) (node (lf 990879889489084556) (lf 15906480325) (lf 16980598971) (lf 14227767375)) (node (lf 828759099802173576) (lf 14967070875) (lf 3522869) (lf 828759099802173576)) (node (lf 12550824099) (lf 125909249589412) (lf 12080021511) (lf 12550824099))) (node (node (lf 1187857) (lf 97926681079912863791333380) (lf 132507192090855) (lf 123157382692916)) (node (lf 12013838499) (lf 62128917192721) (lf 14093884496544902529086) (lf 123159530176596)) (node (lf 95119232770189) (lf 123709890977949) (lf 3178833) (lf 95119232770189)) (node (lf 1515689) (lf 8121016361) (lf 1695768) (lf 1515689))) (node (node (lf 46732801155093) (lf 1646665) (lf 1007735) (lf 131953878499386)) (node (lf 99517145063587) (lf 1531270608053633044) (lf 1144052860462170336) (lf 138553766936676)) (node (lf 16040452267) (lf 9298167940976811344028) (lf 3391845) (lf 16040452267)) (node (lf 1126004372998078618) (lf 16040960235) (lf 10469629980) (lf 1126004372998078618))))) (node (node (node (node (lf 1335429) (lf 8389091381) (lf 16846282987) (lf 126454307012636)) (node (lf 117110136283269) (lf 936859236700815496) (lf 811091) (lf 1597519)) (node (lf 99517413531813) (lf 119311307415701) (lf 3285391) (lf 139653412798566)) (node (lf 1450033) (lf 69825498701915) (lf 3309935) (lf 1450033))) (node (node (lf 7231862348606289805445) (lf 1564847) (lf 132507057873069) (lf 126455112319016)) (node (lf 88521223397525) (lf 1925315) (lf 16711876792) (lf 17047249022)) (node (lf 127004935774371) (lf 123709622493385) (lf 3490073) (lf 127004935774371)) (node (lf 132503030800529) (lf 15504007331) (lf 3441021) (lf 132503030800529))) (node (node (lf 95118293049477) (lf 1614019) (lf 8855504637150434525356) (lf 131952938975276)) (node (lf 1318945) (lf 8707854109071898083468) (lf 16846119099) (lf 15302516836)) (node (lf 129204227498147) (lf 68725987057755) (lf 3350935) (lf 129204227498147)) (node (lf 99517816152213) (lf 130857387704518) (lf 16107044871) (lf 99517816152213))) (node (node (lf 10805715085) (lf 117111478853765) (lf 8855513644349823500462) (lf 138550545711156)) (node (lf 1351717) (lf 132505178546321) (lf 2089209) (lf 138552693194836)) (node (lf 1062946280693907620) (lf 139103322218709) (lf 3490133) (lf 1062946280693907620)) (node (lf 136901614280873) (lf 8121000009) (lf 16107044888) (lf 136901614280873)))) (node (node (node (lf 1089541) (lf 3557138461) (lf 1941613) (lf 139648446742556)) (node (lf 116560313360516) (lf 647245) (lf 2056403) (lf 15033172035)) (node (lf 125906229469349) (lf 972894631594852500) (lf 3449251) (lf 138555109113976)) (node (lf 11879702701) (lf 1843297) (lf 3252619) (lf 11879702701))) (node (node (lf 22541666230281) (lf 17114325179) (lf 139104396091621) (lf 139649252048936)) (node (lf 121506572230805) (lf 6241787981) (lf 8389615675) (lf 123158724870216)) (node (lf 11745419427) (lf 104576584825608357357961242) (lf 3277083) (lf 11745419427)) (node (lf 3959840803) (lf 6778560549) (lf 3359103) (lf 3959840803))) (node (node (lf 647185) (lf 1613893) (lf 1957999) (lf 102266661453876)) (node (lf 10625756950164884652048) (lf 1712335) (lf 1711436586065690716) (lf 16107823216)) (node (lf 1053937981860438178) (lf 53332555767837) (lf 3227973) (lf 1053937981860438178)) (node (lf 101167217803412) (lf 7584145509) (lf 11274616856) (lf 101167217803412))) (node (node (lf 14027071633) (lf 125907840311429) (lf 62129856946225) (lf 109963645616186)) (node (lf 29140078370853) (lf 5704933395) (lf 16980582641) (lf 131956428636256)) (node (lf 7449485359) (lf 139103322218653) (lf 3318163) (lf 7449485359)) (node (lf 94905178124557991190806554) (lf 8121098281) (lf 92369446043676) (lf 94905178124557991190806554)))) (node (node (node (lf 11074084997) (lf 1423205655460020252) (lf 62129722662957) (lf 11274838056)) (node (lf 1261025489527668744) (lf 12175328519692063703106) (lf 1728691) (lf 15435874371)) (node (lf 125905692565637) (lf 1777863) (lf 3162383) (lf 125905692565637)) (node (lf 11879686313) (lf 1585320401457250336) (lf 3449251) (lf 11879686313))) (node (node (lf 110510650499205) (lf 1564833) (lf 139104396091565) (lf 13087637548)) (node (lf 121506572181645) (lf 14832771277) (lf 17114833147) (lf 136352864600136)) (node (lf 6789194545579406164104) (lf 14832853147) (lf 3522861) (lf 6789194545579406164104)) (node (lf 12148170915) (lf 129757741859012) (lf 10469212167) (lf 12148170915))) (node (node (lf 1433745) (lf 46734412128261) (lf 69826438324271) (lf 12080242740)) (node (lf 1335331) (lf 1712209) (lf 139105000063196) (lf 16913129596)) (node (lf 90673421184014633310388236) (lf 68725718556701) (lf 3244363) (lf 90673421184014633310388236)) (node (lf 1515701) (lf 7584145481) (lf 548888) (lf 1515701))) (node (node (lf 46732801122323) (lf 8412670172895966150788) (lf 16175194289) (lf 123157785346106)) (node (lf 55528894341157) (lf 1744981) (lf 2040049) (lf 126459138850916)) (node (lf 12819243183) (lf 139103053652125) (lf 3490145) (lf 12819243183)) (node (lf 138001260044443) (lf 7449976939) (lf 10469531676) (lf 138001260044443)))) (node (node (node (lf 13221601413) (lf 1432179320012783646) (lf 68726792429613) (lf 13892911144)) (node (lf 14631256219) (lf 1925325) (lf 8523800679) (lf 16643981379)) (node (lf 8412490009117514285188) (lf 16711885013) (lf 3293455) (lf 8412490009117514285188)) (node (lf 16174686381) (lf 15504023779) (lf 3219847) (lf 16174686381))) (node (node (lf 109960827576452) (lf 104465954111648) (lf 130307497500845) (lf 116559775957036)) (node (lf 990878240020267148) (lf 13758931085) (lf 17114816747) (lf 14228774996)) (node (lf 828759099802157192) (lf 14698569883) (lf 3359035) (lf 828759099802157192)) (node (lf 1482805) (lf 1062975421309026468) (lf 12482723847) (lf 1482805))) (node (node (lf 2214731785) (lf 117111747322053) (lf 140203907735783) (lf 125356405981236)) (node (lf 15235063971) (lf 101553901283135817486237712) (lf 14093884496544902398014) (lf 125358553464916)) (node (lf 130303739125925) (lf 139103053766869) (lf 3244369) (lf 130303739125925)) (node (lf 2039993) (lf 6912811049) (lf 14227767320) (lf 2039993))) (node (node (lf 46732801187861) (lf 44535120437257) (lf 974931) (lf 136351925076026)) (node (lf 125905424130211) (lf 1531274456545656852) (lf 3187075) (lf 139653278580836)) (node (lf 12819226791) (lf 9298167940976811278492) (lf 3424613) (lf 12819226791)) (node (lf 1126004372998013082) (lf 15906726115) (lf 13892812828) (lf 1126004372998013082))))) (node (node (node (node (lf 1597573) (lf 3959791645) (lf 16040943787) (lf 131951865233436)) (node (lf 98966516703364) (lf 972888033719779464) (lf 679987) (lf 1695939)) (node (lf 95119098552453) (lf 121510330671253) (lf 3326211) (lf 136355548954736)) (node (lf 62125695688745) (lf 69825498701855) (lf 3457393) (lf 62125695688745))) (node (node (lf 73735) (lf 2089151) (lf 139104127639781) (lf 131952670539816)) (node (lf 88521223397517) (lf 1925339) (lf 2056315) (lf 13422420040)) (node (lf 11745435815) (lf 136903762026697) (lf 3522841) (lf 11745435815)) (node (lf 16174686353) (lf 15772442787) (lf 3473789) (lf 16174686353))) (node (node (lf 112711552966797) (lf 1630403) (lf 9298240007368015970476) (lf 136350985551916)) (node (lf 53328528777241) (lf 663631) (lf 9372081034554964132026) (lf 15435874383)) (node (lf 129205167038635) (lf 68725718605909) (lf 3547567) (lf 129205167038635)) (node (lf 101167217918116) (lf 130857387704486) (lf 16643981319) (lf 101167217918116))) (node (node (lf 11879456905) (lf 125907571875973) (lf 9372026984762365821102) (lf 139650057355316)) (node (lf 24741763391523) (lf 8855446076609906966672) (lf 17114734817) (lf 139652204838996)) (node (lf 1062946280693907596) (lf 123709890928797) (lf 3539285) (lf 1062946280693907596)) (node (lf 16711622825) (lf 8120999977) (lf 16643981336) (lf 16711622825)))) (node (node (node (lf 2483101701) (lf 8389042221) (lf 68727060930667) (lf 94569274638376)) (node (lf 153933775577108) (lf 876621) (lf 2056371) (lf 15033983072)) (node (lf 125905424130181) (lf 990909030104334484) (lf 3514795) (lf 139654620758136)) (node (lf 132503030849709) (lf 53332690051105) (lf 3375481) (lf 132503030849709))) (node (node (lf 40134926082057) (lf 140200551866543) (lf 132507057823949) (lf 98967589650476)) (node (lf 121506572230797) (lf 6241755205) (lf 8523833451) (lf 125357748158536)) (node (lf 15503515811) (lf 14967087323) (lf 3178785) (lf 15503515811)) (node (lf 3959840787) (lf 59930162274341) (lf 3383707) (lf 3959840787))) (node (node (lf 647199) (lf 55531042054213) (lf 69826572574827) (lf 12080144436)) (node (lf 10805813393) (lf 1695943) (lf 16980599021) (lf 16643981391)) (node (lf 1053944579064430763) (lf 68725987057741) (lf 3342661) (lf 1053944579064430763)) (node (lf 1515687) (lf 8121016421) (lf 11543085080) (lf 1515687))) (node (node (lf 7674638256168252833928) (lf 125908377182341) (lf 13577312605488510795824) (lf 12482895930)) (node (lf 55528357437477) (lf 1745107) (lf 2072825) (lf 136354475212896)) (node (lf 7449468971) (lf 139103053717709) (lf 3375457) (lf 7449468971)) (node (lf 105015911211163) (lf 7583899689) (lf 94568469331996) (lf 105015911211163)))) (node (node (node (lf 13221568645) (lf 1564735) (lf 68727060930637) (lf 13087604776)) (node (lf 10404368998033204142098) (lf 1695949) (lf 137454121795762) (lf 15436636262)) (node (lf 125906229436549) (lf 122060287918278) (lf 3211535) (lf 125906229436549)) (node (lf 97318390276241) (lf 1585320401323032608) (lf 3506553) (lf 97318390276241))) (node (node (lf 110512261111941) (lf 1515697) (lf 132507057627309) (lf 109962706092076)) (node (lf 720662262378037388) (lf 15906513101) (lf 16980599019) (lf 138551887888456)) (node (lf 828759099802173604) (lf 14967070931) (lf 3391797) (lf 828759099802173604)) (node (lf 1532083) (lf 129757741858980) (lf 11274616839) (lf 1532083))) (node (node (lf 1695889) (lf 55531042021381) (lf 69826438291503) (lf 13893009460)) (node (lf 11208532131) (lf 62128917192781) (lf 2089087) (lf 17046683727)) (node (lf 97318390292645) (lf 105181121531399715726917660) (lf 3260747) (lf 97318390292645)) (node (lf 12416622761) (lf 7584145449) (lf 1597464) (lf 12416622761))) (node (node (lf 29139004497941) (lf 15503794375) (lf 16175177905) (lf 125356808634426)) (node (lf 55528894275589) (lf 1531274456545771588) (lf 2040033) (lf 131956697071716)) (node (lf 11745452199) (lf 9298167940976811344076) (lf 3514795) (lf 11745452199)) (node (lf 855786745484361882) (lf 7449960547) (lf 13087506460) (lf 855786745484361882)))) (node (node (node (lf 11074183301) (lf 1564859) (lf 110016382146554406048989228) (lf 116559507521576)) (node (lf 1286173) (lf 1794255) (lf 2039929) (lf 16644595832)) (node (lf 8412526037914533249156) (lf 15101272265) (lf 3326223) (lf 8412526037914533249156)) (node (lf 132503030833297) (lf 15772459235) (lf 3375485) (lf 132503030833297))) (node (node (lf 86321394720901) (lf 565315) (lf 139104127393965) (lf 123156845821996)) (node (lf 990879889489035404) (lf 15906611405) (lf 17114816731) (lf 15033172047)) (node (lf 96218878664867) (lf 16846119067) (lf 3178813) (lf 96218878664867)) (node (lf 3557187621) (lf 129757741613220) (lf 15033171975) (lf 3557187621))) (node (node (lf 5435957257) (lf 125907840344261) (lf 132507192058031) (lf 126455917625396)) (node (lf 11476983971) (lf 123709085556937) (lf 17114718399) (lf 126458065109076)) (node (lf 130303739125901) (lf 121510733455517) (lf 3342673) (lf 130303739125901)) (node (lf 16711622825) (lf 8121098341) (lf 15033171992) (lf 16711622825))) (node (node (lf 99516339626117) (lf 114912455598217) (lf 974899) (lf 138550948364346)) (node (lf 99517413499043) (lf 121510330785989) (lf 3195139) (lf 131956831289446)) (node (lf 16040452263) (lf 9298154428528259072156) (lf 3309933) (lf 16040452263)) (node (lf 1126002723126591642) (lf 16846266603) (lf 116558702215196) (lf 1126002723126591642))))) (node (node (node (node (lf 1597603) (lf 8389091373) (lf 15772442795) (lf 136349911810076)) (node (lf 116558702747780) (lf 972891882211819656) (lf 13651140118577370775602) (lf 14227767363)) (node (lf 125905692598437) (lf 990910679573217476) (lf 3350935) (lf 138554572243056)) (node (lf 62125695639569) (lf 15101321435) (lf 3482023) (lf 62125695639569))) (node (node (lf 1122313) (lf 17114325167) (lf 130307900350637) (lf 136350717116456)) (node (lf 121506840682651) (lf 1053962173398220994) (lf 8523849851) (lf 13893173320)) (node (lf 127005338443943) (lf 1117015867454554312) (lf 3162395) (lf 127005338443943)) (node (lf 1466419) (lf 8634112179769926238370) (lf 3506557) (lf 1466419))) (node (node (lf 918828891648401540) (lf 1728707) (lf 9298226494919463764140) (lf 138550008840236)) (node (lf 53328528744465) (lf 778319) (lf 2072701) (lf 15436734566)) (node (lf 129205167055019) (lf 53332555767885) (lf 3178821) (lf 129205167055019)) (node (lf 101167217918100) (lf 127008761233574) (lf 16912449543) (lf 101167217918100))) (node (node (lf 14026940553) (lf 125908377247941) (lf 9372022478413690945710) (lf 12482797626)) (node (lf 29139809902627) (lf 1728595) (lf 2089201) (lf 125359358771296)) (node (lf 1062944631225090188) (lf 139103322218701) (lf 3359067) (lf 1062944631225090188)) (node (lf 1531963) (lf 6778593321) (lf 16912449560) (lf 1531963)))) (node (node (node (lf 4630683653) (lf 8389042205) (lf 68726792478821) (lf 98967321215016)) (node (lf 153933305774088) (lf 745551) (lf 1859795) (lf 15301640259)) (node (lf 99517413499013) (lf 990910679573102740) (lf 3547567) (lf 139654889193596)) (node (lf 11879702697) (lf 1585320401457348688) (lf 3408249) (lf 11879702697))) (node (node (lf 79791760605864921497911300) (lf 17114325167) (lf 132507057823917) (lf 102266124582956)) (node (lf 121506840682645) (lf 7315497029) (lf 8523833435) (lf 126457259802696)) (node (lf 15503581351) (lf 14832853203) (lf 3244321) (lf 15503581351)) (node (lf 1482931) (lf 13134568224772871192612) (lf 3408255) (lf 1482931))) (node (node (lf 647215) (lf 46734143692805) (lf 69826572574823) (lf 13087703092)) (node (lf 15100813469) (lf 1827023) (lf 16980599005) (lf 16644694136)) (node (lf 1053944579064422562) (lf 68725987057693) (lf 3162443) (lf 1053944579064422562)) (node (lf 1564839) (lf 6913040425) (lf 12080021528) (lf 1564839))) (node (node (lf 1220629) (lf 7822338331541218279556) (lf 16175194349) (lf 13893058618)) (node (lf 29139809902597) (lf 14698586323) (lf 2072817) (lf 138553498501216)) (node (lf 7449600047) (lf 121510330736797) (lf 3408225) (lf 7449600047)) (node (lf 138001528610971) (lf 8120770601) (lf 98966515908636) (lf 138001528610971)))) (node (node (node (lf 10000375941) (lf 69823216705583) (lf 68727060930605) (lf 109962437656616)) (node (lf 120409073885339) (lf 1679555) (lf 8523817079) (lf 16107044931)) (node (lf 6641602578041397330052) (lf 15101272277) (lf 3244303) (lf 6641602578041397330052)) (node (lf 132503030833321) (lf 7181475939) (lf 3539321) (lf 132503030833321))) (node (node (lf 110512261177481) (lf 1515681) (lf 139104127590605) (lf 11543371820)) (node (lf 990879889489084564) (lf 14832738501) (lf 16980599003) (lf 139651399532616)) (node (lf 828755251310133384) (lf 16846151899) (lf 3506485) (lf 828755251310133384)) (node (lf 1466531) (lf 1062975421309026468) (lf 11543085063) (lf 1466531))) (node (node (lf 13825851536) (lf 97926090784102505085681668) (lf 110620845065368920025317422) (lf 116560312827956)) (node (lf 11476967587) (lf 62128917192777) (lf 14093884496544902529118) (lf 17047347326)) (node (lf 130304007577771) (lf 123709890978005) (lf 3293515) (lf 130304007577771)) (node (lf 16711622837) (lf 8121016393) (lf 13422362648) (lf 16711622837))) (node (node (lf 46731190542357) (lf 1035941177416278210) (lf 1085498367919390896) (lf 126456320278586)) (node (lf 95119098552483) (lf 1531274456545771540) (lf 1974497) (lf 136354743648356)) (node (lf 12819226795) (lf 8265136760400524181660) (lf 3260771) (lf 12819226795)) (node (lf 1126004372998078634) (lf 7449960491) (lf 109961632350236) (lf 1126004372998078634)))) (node (node (node (lf 13221666949) (lf 12819325103) (lf 132507057873125) (lf 123156577386536)) (node (lf 2214830101) (lf 1925327) (lf 25233924214) (lf 16912449603)) (node (lf 8412526040113757855876) (lf 16711950553) (lf 3408153) (lf 8412526040113757855876)) (node (lf 11879653521) (lf 15369789603) (lf 3391869) (lf 11879653521))) (node (node (lf 95117487743109) (lf 680003) (lf 9298240007368016167116) (lf 125355869110316)) (node (lf 4228128799) (lf 14832738445) (lf 17114816699) (lf 15034081376)) (node (lf 102816082665643) (lf 1810525) (lf 3244351) (lf 102816082665643)) (node (lf 3557072917) (lf 1892455) (lf 15301640199) (lf 3557072917))) (node (node (lf 5436088337) (lf 112713432342661) (lf 140203773452463) (lf 131953475846196)) (node (lf 15235113123) (lf 132505178579145) (lf 1148555359906676926) (lf 131955623329876)) (node (lf 97318390243469) (lf 139103053766813) (lf 3391829) (lf 97318390243469)) (node (lf 12416622761) (lf 7584129097) (lf 15301640216) (lf 12416622761))) (node (node (lf 117108525670533) (lf 972891882211819716) (lf 1007699) (lf 139650460008506)) (node (lf 125905692565667) (lf 121510599237829) (lf 3227907) (lf 136354877866086)) (node (lf 16040583343) (lf 9298167940976408625308) (lf 3211631) (lf 16040583343)) (node (lf 3959857197) (lf 15906726059) (lf 123155772080156) (lf 3959857197))))))
set_option maxRecDepth 524288 in
private def p2444000 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa741be40b3898e0bcc1bc8053019a066402080b3016a0ccc1ba829b057a1c7439645418a82014228cc5810a3102ce059849e90bf132c071840b02d121661bc885510b2029c02b813f03f707ec24681f48167163c2d0855f0b22164c2d1833f00de02cc29a82f701c611fc0b4840b0995216e078863e90b320dc1bc885910b6217615e837490b7215441b837910b20dd415f87a502c921661998857016a010c3c2485786620ccc0fc4855852a0a741ba485380da0afc020837c84e7090c13948518cd21cec2f8484f89820a9a426c40b07790ede083839b076d212e16882cd0791212609281d0908f0854422c44b09b1210e197832d06291fae24b87ea90830adc159827e8e87112c3a1483f8446015a079c0f301d6188241ec6150e7617aa41dc83b07de0f5c311483b8c2e0f643574771833e1dc2392c29b0e4920e60cf8056906f0a5c1508374906b0a941ba437f87360f0a1bcc37f05320de23e3c0350f8d20ae1cd882a906710140a5483181ee05040b0482f828203820d1c1a3105b00dc09c458b894e136a2a5c58b0a95032603c807b019120ae22d83c29053004401c482783c6072a412c58905ed208e176830c9043077c0e5473580f20d2404987350a691c8e18c878e8b3f167c391849e903f130408f450b8a16164240ec571072915d603c80928a47049404685230aea14dc3f38134834f033436b8057034e06a433f881b824a206610e81d0902f0d2417b481588fe0bda29ac5350abe204e0e0848505ed204611d880f8332062c02b45218b2614823c4c4f10de11d1626684b30dae1a8c28486e50f1212e433f848904ce0eec3a286650f8a07fc324450f8a1e1492406c31b0611145628a8050901702040e34809808a059a403c0450fe1200640081c6900b0c84251480383aa1fd609481d08fbf040c3fa45098a12123425987df0c561c6e0ef86a30e351fbe0e981c48fbf12cc3ef87ef0df5200600e80868fdf12cc1f287ee8fbf142425987df0d6e1a8c36b8789091210dc12e874507751f7e25987ef09661f7a3ffc48d0ffb042c3fa47fb80ee1f723fcc1d703891fde16b83948aa7154c14947f583aa07123f9c7350abd1fc604d80ba8fc70d2c3f14509896614243f7c4ed0e191fb6062808c8fc7093417d47dd818a1d8a3edc10707691ed612582fa8ec700b404945098966199435186d70f1212e433f84890fb61f8c3da858f0a1214d426687dd01c61fb43b186fa8fbb06a43ee47ed81c603cc07886490c5601140c981688f6b12cc27787090966127c1f587b50c551fae24c87028f6b122424c87b50e051fa624483b48fcf038c0e047e580f20be23f1c4b30fc31adc3efc4ef07d21c223eec1c100f217a23edc4b30cca182c25c84b3040219fa3ecc12103a1155613383ba8a070a4c28185548faf01140b447d5811a16543e9c5750a451f4613283b88f9f1ef40868137076a0ee415c801504dd1f361cd87688f830d6c3e0411f836a08740fc41198232000c08f47cb857a0ffc15347c9836207122a0c5190b0215023e3c10d026d1f1608980ff00111f0e13383068f830bbc18647bf87361dda3dec10d04da0ee23ddc497093d1ee61c382f106291ede20f839d07651ece3db87b30c091ede1ee83eb07a20fa430085eb0c0617dc1cd87b584ea04a41e347b38f6617dc24f84970932182c301845b04ea0f0c1e4839b025218041f285ea8f670fbc1f183d70bd61804301849f0736125c30587b188b6153e09483c4832306940c8805689f713ec2a782928f5f090c12483ba8f5b121417c47ab8cc203c437b47a98b4615862c985608f27064c3c947a780ae08a609f82288f4b04fc02b477983be1de23d1c26107651e8624484d28f3f0e7c1da479d8aa20a4a114c22903ed1e6e0ae80b88f3312e425f84f88f2f06dc004479584ea19723c9c0f702651e460a081fc8f1f0dc417683088f1b12e425f870e8f17087c02b478383f21e0c0fe4789896a12dc153478786920e520cbc197020e04ea3c2c1b900111e0e0bb80568f030e6c1d9477f81fa07223bec0fd03891dee22e84768ef3064c081813a8eef09841dc47758a7207020b9c17300ad1dce0c7812502711dc60c780568af316842bc476f81f207123b6c22103f11dae0d981c48a170e5428585708ed309d41e3476786960bea3a7c3950e9e157a3b2c1930342190a3b1c25d07751d86394858e8ebf040c31f46898d1200222bdc5930af51d7633480088eb70bc424a475989ae16ac2b64757835e07123aac051052614542cd85508ea70d8c18445738aea15ca3a8c59f0e9f16842b7474d84da0c323a5c6810e8916ae2d685aa8e371c6c0e247498b2616423a3c39b07891d16080811500111d0e1c084d68e830bb424a473f86e2134a39ec31b09451cee1b48359054d14e628785388e730bb418a4737811e14d439ac5a10a3d16262868536890f162424347338102072228ec04102d1141e02885070a391cc602080568e5f033402b4563885e04441da450d8a1a158a396c16902ca035c0a7472b8b42167a280c00100a213f42cd851489ff000428084fe8e5316842af472780020a4c27f858b0aa51c96152837c8e4716842c747218b4214d238fc10303891c760f681648e3703e408480088e3304a409c4717849a0bd2151c2a300111c5613083068e271c4437983d10de91c461ee83cd0df9) (q (ReplayFast.packedGroup 6 0x10bc0038005023909de1668276800f001c1534005800a0a9a004c699001117d634680088bab1a8400445ad8baa00222cdc69d0011166632780088b0f1a5400445858bea00222c0c691001115de35180088ad7185400445678c6600222abc6810011152634280088a871a0c00442a185420022122c2450011091e1238008852f0a5c004424384860022124c249001100062a180008a23150c28842938ad60a4a028c56b00a10e662c083988a8b166c3ce44fd8b3613f2299c59b0a91144e2cc85128a4f1664293451b8a8a14ca28bc5870b090cae2d6832a873315dc1cc432b8ace0caa149c5570525014628d80508a27144c02845058a2e0142000c50500011cee1cd84948e4f00143e745a1836a1e9a057c2c9015d08a60da82288b2706cc3bf459183b21dca1ccc24107310b6e16282da84b308f412c44578592115a12bc23d04ad00be012802e8abf06cc3be426f848609ba172c2cb05c9118e168846287130b3c1c44271848609c2230c2d108c111961688464874f09241d3446785a2119a13bc24504ed07d60bc8832834f07d40d388668aa319dc1eb866a8a77087411d41a7841e087411d81d903ea1ecc2e485eb0b22163c03c85930b42168c0d3860b092e14ec1f586048a77129c3d9858f0b42157c2e4807909ee17fc1a481730afe0bec07180f10816092c1de8600834f17e42f985b309d2139c2ff81a70c09146613a83c2875b146402841a78692069a0fac1f5075a080c33743ad83ea176403c82cf05a2087411d81d9075a1b5c24b853b0d7e13dc3cb453b8e7605ca1d6c4bf09bd07d60dd82f3015a07d429d823b03b20eb427b82030e4e19e22a0c541043514ee111883f008202e405e808b0136000c00e82a5103d0eb60fa83ad092e2094112823b09ce080c4388678875b0eb4101886f10b2135424f858f0b42157c2e886730c2201e41a481730f4a0bec07180f1081621b21d6c1d90476089410183ac83eb02b417981bb043a07d40da823b000a17540ec808b00f2185405e80410f4e14ec27b83eb0d3114ee25f86a3092e1274346879902e6154429d483785061a9a39dc0e3093e163c2d0855f0d0a205c23f857f08161cea27ec4fd00010eb624f858f0b42157c2e8867300f20d243d2817305f6102c071824b075a21aa40fc14f02c1154620585510d1a1a8c253857e8f970f941f586f48287050c0b147a58692080c2cf867e8aff0d242bf453b81c61e940b145358b5a14ea0b9c3490a6901a603481728cd30e7c070459f894e125c2bfc59f099507d60da80b30afe1f2c0228159054e025c0fa457f8e7619a42bf47cb817a1e6e00e808a8cd30114334457f8afe02f405c8161012e0ffc04582a700221e1615a806c8e77058c0b4814100860022243c5ad090d1c960a081f68cd3010c0ae878503f607dc04b884e8aff1e940b04551886a108c15380970f3607ea291c4c103ed0df60a180e0815f0a4c22b85510b3615fa056c20d015e02b40dec20f0bd902b631c8633067e0df40de85cd00f21f1407182030c5e06d4291873b09d2207c2608649015602b40fb849702e2052424f80570012163c03285a10046157c3da4523837a0df4101862f036a215c31c86690e4906f619f837d0c72173403c87c5037a080c31781b510ae148c306866909ee1ebe1f586428a47076411d80c3019a148c02b47258ee21832334c33f0b9a1f14078863f01c60bcc2638375056e0af41de437d843a062e101862e815f0bcc26380af10c2203c0c542bf8a3e02320cec2bd057e05920c5c8670316131c179833f036a215c1be82bd057e05a407187c5041e17220c5c4c705e621843928379043a2142057c0af033a066c0c9818b03321e5c02b419d819e067411d84f703b21e5c10186688f2f1b2c1f5861a8cd30d6419f87970cd201e429a80e30f961c9c05680e3013a02cc0fd873b107a057407887af0d211f2e0b481610f960fac30a46698ba2175433447978d3219e4334c0b30e750676101821d06b20cfc3378669107e01042e880790a6a038c0b487cb02c102ce0da80b1898205140fb40af815e06640c584c705e6215402b40af833a11a426382f310aa20dc24e80af016621c411d80b1019a13e402b886f024a07442468797020a05a40b087cb02f20cb426f487183b221be101872787d618420d3c55f102e11fc2658415081a1c9a0cec4c705e62154407819d098e0bcc42a833f0166069c42c84a7092e127c10185910b1e18442c985a10b46157c265840b067e174403c853505f6038c078886d849621ae1de867490b320942738525840619e20d3c1d90476030c066805710b2139c0d38497093e080c2cb85d10a8a01e4292808c90b3076433c85e3035221620d3c0c303b2069c2f4885980f2148a059c4c705e62154112883f0166125c412c2030cfd1f1603c8534833b131c1798855101e02be26382f3043a06d442b8375057a0cfc0dd87d701c602bc11d81d9033a01bc29a419d815e0dd415f82bd02ca1f5c06b82b3106e21643e2819d023914d629a85a10b1e127c23e847b104a0702429c189032a015a0cec85302d106360ce818d00ad21a621783bc90a7004c4294867841e080c2f84865813207e2393c55f0a6a0bdc07780e705d60ba439340af819a02bc42c452d80a2144c2cc852c8f8b1f140b44863885e041c1de48518406083c4284861852a) (ReplayFast.packedGroup 6 0x19fc2bec3490b3d144e1d1812d0789140e0e281cb0366032a229c2030b9d1076281823a8657080c32b428d881616ac24b88870692080c10485ef0caa194c103862d09560a3420784530cb60cac03780bd0082010c2cc805701fe04f40b1432b85f6207c289415f80de057a149c41d052615f20f4c5ab09560e0c19581e90b15144e1f7851290e3010c2fa415f82be02f2229c21708a613620afc04103a620fc0af47ef8bfe01f42fa415f8396057c11d47b586a2105426547a783a606bc3c4c1c50ad30454088853d8202159a29ac2c5058e0e3a297c23f047a0bd2295c40b09921ed41dd45298d821a3c2df87548a4f04042b5451b805221fc31484e109de18941f483dd07a2185c310862310f614561cd87cd04ea0f0c09784648a07147441f4219873e0eea014c87f0052179c371867d07ca0fbc1ec83eb0df21ad438087070736139c3878497093e16342cb858f0b56143c29c87290a060864273870f0d6a1be41cd84f70dde16ac28182170da21a7c2e3851b0a2a198a28dc0790352207c0e080ef01ce0e6228ac4e70e1e1ad41cd85ab0a2a140e25885028a2b0aa423a83b3076a008444a45018da6001c00285d4805321fc01483e507de0f641f586db0d521b7436f842b07362204280450389b2112c28c450190f6134c25b848489fb13bc36f42a9842a0aa2242c6bb0f4d0fd622a83f4886710cc21e843088ab10ac21b84318d96001c002800887eb1bd43618431000e00142c0438d8cbe10ac32d416b886605aa1aac45b0a310bae321842b0c7d0ac6302842b0c010ab625a84b707ed00a643f8029055713bc1f586788553074c11d40d3835e1fba065c07d0eb900a643f802909de0fac2f1409581a60252014c0cb049e00a212ac10f0be9094e31e81110dcd093e03781ac8427010c2bb41ad835e074c0e34029819621fc014889e835713843c4416d85560aa417d416b88721bd20a9c24704921252072c2af05f5034e17b82ad05f10256281856906a900a60148497093e165c287852e80530fac014805189e213bc3754029892e127c2cb850f011a125c24f858f0e522224451858d0b56165c287850110e212c4450851b0a6a06ec0628029042e136c26c838d08aa05b4229816b05f60bdc24282eb00a20254294852b0a4e140c29e825305620abc10984ff01ca054a014c497093e163c39488a30b1a16ac2cb850f0a0221c425888a10a2a00a424281ab035a0bdc17c84fd068e093c12a85128053125c24f858d0b56165c28785010962228443885150b1e1ca445183f505d6023c01484ef09fa034c0d781d3038a071c2a2c01d00110fd644488a30b56228417b8487068e0e342a283f509ad028605082f6914708fc11e82f8819721fc065889e8a2721c4289854704b200a4047489f87d6227627084ef0e1114ce21c84d28a0312c4060808c819721fc065889c86570ba41a083830655032e24b849f0b2e14e4287858d00f206a40e0820101ce03bc0788501019614be015808e819721c4065808c8733144c28a854709fa0bac17b82f9055a0962065c4b1113e16ac45080c1019614b42978531042e13fc26c82eb08aa114c1cc8486818302fc06084da8a5b14b40654501892e127c2cb850f00f2023403c8497093e165c287881f0b1a16ac4438871035214e40e080f101de039c07181ff096222842c787290a02227c1f7853291430b2416384d6913f08fc1208486910f12c41c28886913b13bc1f5865e913712c410b845109b11fa621c87e88a03085c27785008fd31fa426945338a2a14cc27e82eb05ee0be41a382588a03136c26c82c7071a0bec17b824b047a0bac44d87a10872190c2db85008f431e841dd489b8dea16fc280c4510a0121fe43f862909da189a449c61b1125226603e810f0395224e00280070ad521fe43f870b1126225e2798706912b04042ea489383b62014442c3ed0d6921fe276867b10fe2214445c4ef0e0922163678885091212d425b84cd0f4a222c43e48918402181a447c11301fe166a437c86f0381223604580bc91170fb444086b291130ba41a082f6910b134c442887c910f086426d48858cc210e4441c1ff0c8921fe0e984ef10fe1c12440c25d076521fe0d781c5038e007404381eb020221f61f086f690f712d421284d290f31bfc1cd83b510ef0454080859a8f4f00143d3487586421ac23e7c0050f9d216e075885a90e714dc28687e490e30094047486f8a6e1f4e3e9808c8ab30b6c27d855890db10dc21283f78caa0fda435c389062921861cd83b490b304543e8485183ae128a427c4b1089d1d5e0eb8756907b04440e2483387860f1c0be8464889f126c22784d8903b001440e47a5800a1e92412c383070a1d5240fc02b018e024a2c1c005103d115e17582f687ef001c002859883d701f42cd4051896213640f5816d07ee01442c18456903f001c2b3479d818a0d2c3ce87fa850309d4140481d800e1d723e7c0070b091e9e00386888f4b001c2cd479d85ae148440e479787361dfe1dc83b5057209ba3bec1e1038d1dce37383e50c3d1db602081608d47122c18446a184da008421f81688d3b050429180068d330e7424a469583720a82348c0970986047a346c685033a059415d830c8d0b0af415c830c8d0706d411584bf03ed1a0625f876c8c9f06e40fe463389260c3230ac24306190a9e0b281610846))) (q (ReplayFast.packedGroup 6 0x912032c13500ca04da239c09903f90f0603d80750bb505fe09483c109ba05fc23981388bf7234426ec4910742074426e84648b4f04a418983c88b4b0e6c08680fb048a0f1a0bfc12910960f241e3848909220e8c0e8815302fe00c402b45518bf61f3a28bc6cf084a10dc3d2417b8972130c280417782ee05ec0704503897a1d6a237c1010ed511b640a84ca869f122c18642d380ea1fb2155c7d5093d03a607484fe84fb11641d08518829f06840ef8134824f044433d81270932125c33b867f029e19e422d827d073619d41f183e50cd6184413a8129079109f6088867b0a320f14335812903930fbc308414f822219ec1f588d3029d049e093867d022219ec155861104fa19dc1e881c885570444155867a84fb04a4093867d09de053c33c41c989de19e20c2c1d90269053e088867b07d20f7444f4127830a19e4088867b07ba19d41e886770aa20fac308854f0c5e041c0c9839b10c211b421387cd024e048c0a781610392192c1a787fc839319bc3988866830b154428b81110cf6072433a83cd07ca19dc30881850c5e0834108864b0be2077c45f8502830b16342d5866f04fa061417182750792049c02b4185834213dc33981110cf611dc273840b0cfe21fc2cf86710a320c641d1818484fb0684088867b0896116422e845b0cfe129c26b84d907020854237872d04ea09f411d81df0c96069c33883190e7109f6337806300ad07262a885170b2a15cc2c78729022219ec0e4867707b218440d0854f0c5e10bc083827d02c610140bc84e708cd09f60d0842f020e11dc434827d03b2065a0e4c1110cf619bc1cd81c9033613dc21785630ce61e8c325867110ce069c1a480c3019a0e5402b82d30ef50726317820d0422192c2f8854f116e18441cd81110cf61efc1dc8671049609941a781c900de0bec19f83490196033c3394551822219ec335855107c60fa41f786750cf218442d2854f0c5d16961cd842f0fb5153e10682110c9617c40ef810b0a05145e088849f0cf511b6088867b07d20ee4132866a8727017402d839288d70bb4406434f83661d720c2c33f069e17c40c2830f04c61d72228c32509451136228844d0ea9105e00a8021026d0a4e082804302d2061e0b083ff029d061603f875c8223044427986788223060c08886708307076c39e411183b60444402866a822313b433e84f50ce60d24271867f094e076c2e885bb0cce19b413c82d708da0f7c33a81830f6a132c205840d082e11ac31781110c96219c03c88db0c22061c0c2882507e60e3c23d88c70add060e27a867309da19f4271867f094e0f7c33a846d03060b5c1a481db0b3a169c46c85ab0ae618441ca80c3047608542278677025204d408581070526192a236c46d07be19d2236c4f50ce60b5c276867d0692138c33f84a703b6233c26585a511b2145c308854f08d9236e0c98107027614741de80150075233e276867d082e18bc20583ed07a6184446786768a9f0f4c22586770736153a46cc4a306420fb433548d791ae18ba3a8c4cb0ea20e3a46bc0ff02261d7246ac861119323241d948d382521842468c313078d233e0838860919b0e8424a448389060eba465c0750fb92326010826e800300042a648c78e520bda462c26d003a0ef2461c3190e29230600f8248916719bc1ad88b2917f042407c875c8efb06bc3be48bd81fe044c15148bb8cde109421b881c91730e6c1e348b7822a04043ae48b5896a1252459c36d103922c618c830a915f0c341d884d2915b042c1dc48ab86361ce2452c1e3114922a616f82c281bb05d406e472583721c9206ec0dd0295229608187c8900306bc3f9c8010ead1e1e1838309003e09c23acc1b7048515c613083b9091e0c2a088c1e1107a04440e5849103660eec00f875c8a4314842b8453d85f214563f9808e87e71d641c74355822a14f216cc4f50dd1021e08a8086855f180c03e858684a70d2412984ca851b06cc2cd41e985b2031c3c3415f8eae043c07e80088197146c1f283ef07b20fac0af86710ba219d433586770cf2032c3258079115219fc24b849f0b1e1ca414681e885270834317428d869205cc10682fb01c6092c434862e819719ac065834903d313dc33940cb8736158c31788a90cfe167c108840b0be20ed408080cb0359057e28d815f0656114c1f583f307d60f641f783e503d2080c27b865883d3080c328865d0406196c1cd8355093e163c39485970a1e1634255857f041217bc329864d0692081c316819b09ce199414681e905260abc17d806f017a1f34021812d0b310d5624b83550cc90fce101865e8553099412142538b46158417d415f8a360fac1ec83e502be1b6c36e86df0736158c103863a82bf146c1f283ef07b20fac28a815f04a6081c3d34253840e18fa0afc4f702a2057c3b986e904a610bc430415f8336057c0888563085e21a40b4839b073e006c2c3415f8692066c0a884e70d821b0c34786fb092e167c24f82090b1a163c30085ab03d21ca415483f305260abc0af82fa8553125c25582a909b114562558515040e190a28ac6f50dfa0e6c3588111114a0ee42058427049622ac37584e90a2922ae1a4857f099611ec2d1856105e922a613a882a914f0e6c2b148a58dea1bf408888608a3b066428e489f8cea1f3433545f380fa1a222d9c5b30be61d5244ac19b034d21fe27b84e70ce6) (q (ReplayFast.packedGroup 6 0x13bc365492f89ee1b2a223c92f0d9e111c499893587ca1b0a499c6cb053a10bc17586d3125618e23a4c749093d24ae106865503a606b4069846f125524c610e81b5097207da497c4f30d9520ae12384948a931d5c08780fd0a91111e365844709e61b3a223c6cb088e20ac42586c7085e0f34361482b8d96111c21786c30c3604a41e686c6888f111c30d454f859a125c24c86d710561b1a223c6cb0c720a7c14a84ef0da6111c49786550216077c3e4854e925f13bc10686d286ff0b34168837e925700742a448bf8132047a451c0bd00fa1522446c1df0edd214e40d805683c7078c3b7418182ce06023c8c6250f961c1234ec65b0c1e0f943304181828224ac34e818d0301118636d80790bbd06360c6843502c906060a086830d3a0a6c230821d028224ac407816101fa035434e819d00d2000c0c0872f11191a760018791043a1a72417c6f301e219720b3c069125605040018791101e058407e8167043a1a74045819d0179087e0b380030f220504407892b02c203f40348853098e087c44642818c3a1b6c1f286e084e719640d386ec843f06741ba416780061e440a0880f105e24ac0b080fd054e038c0b3806902ca09cc42980cf0e5e033445f8039043e1c94252828111461b9c1f0861e9147058407181650816228c30e860f0b52172a451c16101c6059420588a307c2177a451c8a307c2196a451c5a907c21b6a2d4c0790692132c2d485a30a72158440942818dea1b7c32f86250dd6178c03c83e702e61ac4140870490a724ac0a080030f22214c451818d02c924a606a892783b623b2429c0030f2205044958167124e24a442986f907c21c1a140c321050124b603c85e4914724a44514927828224ac493485390a618a2470c3e50c5120be091882e80d3000c3c8821d0d3a0114034885390a620c2034c14103f6000c3c8869d008a1c942458069037223844078165054e1e6415c83170155059e07f873102cd05de0dc814103ee24ac0018791031a05dc153455581fe10ec2aa406985da0c6c0344731884e1cc2495c0030f2201140208007098216820bbc14100061e440dc80f710621db40228007074a05dc02b4929887a10a400342a782ca10d415348e181fa1cca398c43b000d01a60018791037201a44918007074a193e2608494856f0adc32786f307aa1bd2327c3cf07c21bf215bc6210c4a0f2c31140ab860e02ac18540698282000c3c881b9125201a407f839f02ee0adc1338007084e1cc40b342b7873e03fc18383bb06de109c003406992520504001879111c201a4183836f0156193c0034069828206e4001827105720adc15d880902ca036c03480b903de1252494c14100061e4434e836f008a0c1c15c8927901e0592492c92507c20fb435649258dea0f9c358492384b60dbc183492184c601fc185491f876624760108242808f02dc05d8063008d20d614d8834923706c40e34919887212dc2694791812e130c34a8790922f01e417b407180e2115a48ac46d0b1d244e10f81fa8eeb1dd42cb4911802e011a487c34905f52436021816882df136c0b784d6828f130410f814703ed11b6394872b08d9242e39488128c9f13043274909883e0ed2483c13f02c12416261809703f1148e1ff8522807b033401e80bc9207054c15182a10989240607780e709fd23fe216841f0a0120be0dc83a301ee20ba451c4350846140241cc145084611642044825891e0eca350c2690d411d4e1768752889312fc25d84bd0cdd1106220829b08910e6645183988d43006c350444d859211323f1c2c7104900de0ec80368f8f123c3f145f983b220e2149c003052516ce2fc85b2805304c4014469d83721a72393c7c70e4d169e0ee85a6831f07640c7454f840e153a0a1c427028522061cd8880903b10b444047b589ea1ed22f9c42b0f01115604085f2886710a421942eb884a11520b5c16b05d5160e31c85828cdf19bc40e47a58d9e1e920bdc4c102f519ee088867a828703fc0a148fd842602f247cc6d7000a23e247dc067007123e636b80070aed23de0ee880491eb0bb437048f3807e0084009815502b607e403682c3014e0262478c20311e2087433d48f1841a08ec0c986448ef7067c3bd48db887205a220bc6cf02520e6c01b88db031e0f142cd85a508ca105c1fc83bc91df01fc2cd42f980f2093417c48ed843a06d40e840378ee200da3b4c8dd026a03dc2cd4037825200dc3b448db91b603ec032883e806f124409480368b230d6c17788c2831f1644092818f11da004c09a48d587360f0c419829b07f22352476c0530076164209bc065007604da40dc1b51035230603f85988fc70c1c46083088063067c018813a8e9f03141a5874f00ee1f8a475c1090be9169e2d384a291d3129c26b48e78c0201f42c048e582121752471c0f90212091a470c30b06120adc13848df81f20424004422f824a08bc0e848dd826a004c09c4195832a00c4082813a91b706dc3ec48d991a6198c0ff864691a7080c103862c806f074409c8037107d20e60da821d03a2049441c88b68e8709d428c87430629233e01a810d0275231e18984a2917f0ad4172476f83661dba413c07d0212209a139c2b904e522de397823a913f13cc43fc4ed0e0d203627686e28ffb13b437747db870a136a3e7c4e309e61c223dac4f30dd51dee01b813a8ea70c5c3a944dd836e) (ReplayFast.packedGroup 6 0x15445b45f980aa17e2397c0550e5d1cde02a8810800b0154002400780aa001a36bc055107d064602a81908d9f01543c145a180aa168229ec0550f15015e02a8056882f0e6c21787a2853b11ec23c834905390c86324820d0e1d0be60228161033a007405e426b887609aa134c07f04d20c3a135c11304d60ef214ac20311da19ea0e6c4970642073438582f90d7d073624b832109361bfc0e6862702521b3c14a870505f219ec0d0876911050be636786d6852b125c190849b0dfe073431386cf052a135423484170dee015403c84970642126c37f81cd0c4e04a423d847d006e1dc4359824d05f214f42b280270a721f9c09946d7892e0c8424d86ff039a189c09488ec8d9f125c19081cd03b2189a14ac4970642222c24b83210dc2073431381d909aa126c26382950dfe11a420b83df0ded17ee183801f0611153e02a87708643073424d83210c4614dc02a849b092e083c10186030bf219ea190c6cf03ba186c24b83210b4e153c33d85fb08d2080c44f45fb8252063c2fd46cf80aa13b40e68629041e080c10685eb0c2218340ed8927043a04bc39788108a9f04a40ee85a7103605fc4684137873616943938136888f0e6c43d8832866f10dc26942e783ba1cf212fc4ed0c51073624b81cd04be0cdc18c82e6866f0cdc12f8497088e1c140e6849b0dfe1b4c173c6b3066e1b3c24b82e704be06ec3d581cd0a9e01d4101820d0c0e19ec322835d06de087405987a48da709f413a873910820cb43d24337892e0b9c12f86f7039a126c37f82f311ea111c382833707ce1aca2a7c02d0a9d0cde18c827d04ea1ce41848307003e096c3ac859b0f4a0e8c19b84948d9f097c24b84470d971c14363c4ef0e15111e24b82e704be21f214ac70b05e623d437f86b306320a541b18447060d1b0e1d084c110711afe101867a8d4f076c22845d989da1ad2173c4970bb219ec10184970bb219ec12f81cd05e61c2c353820105cd1aee25a84b70f491a9e24b85d90cf6126c12f86ff0736073417988f5110610e4299887b096e1e941338555061a1e8432ac01d0b35176624d849704be1bfc1cd81cd05e623d40da849509721304261870b0f4a17641b7820f0c0d1766133839b061a083c303807f0b361554106864484bf060c0e6c49b04be073436e81db100a0b6435783030a6f13b438041cd84be07340ed85d9100a14561f686a88a1b0c4c46a41cd8bb211a426a847b08fa01e40e6839b0a1a09d441983c307f221841d980e3049621cc0e0450d839a097c2ec846909aa23540ed88c6839b176412f850d0a2a0f840e686e68a2b097c28a83e709ea1aaa28ac25f09ea1b9a286c07904be11f428681c101e2076c40286ad060613b437c450d871601e412f847b0a6e143440b863909da145437c46398642186e0ed84a28bb3097c27681db0bb21b7c2518707063e0c8437586b106070d2418145d989e6097a2a7c47d0e6e070228ac0f108f611f403c83e703821ad435585370a1a205a200c5890381097e24d849709aa11ec23e86ff0dc201e412f870b0802191407581c10a6e143448b87e5067e092c28a86f70a930f844454515873621ec2f9870507da1acc13a88328803125c370825f0e16126c37f81bb0802125c370825f0e1601e423d847d038214dc28689170fca0cfc12584ef0e0a0f8437b8439111e1e82200c0e30f560e6c21c83b484bf125c101820f041a19ec303864504be0f2602a880e84bf125c1e4821d01661a443d2804500f211ec23c847d04be1bb440b85650ac214e42d1885f0381097e02a821d01661a443d280450302033c1b480bd0172166c00e801104bd0f2602a821d01661a443d2804503020cfc1a486ed019e02f405c859b003a0044407825f82c205a40f982b500da16820e6c31f0946073402a831f04ea1ee41e483c708020e8c124800504be0b7413f44478ea6007c13a825b0b361ee43d281b7074622d21bfc4b90a650c0e016847b00f2145448b42958dfe23d437086b304ea0a5439c886b066e0cb424a83070612007c3ac416b82d6191c217870685cf1b8430383710e150b3e371860906de0d7428042cd86e20d6c1b68550852b0e8c247827506321ce4435832d0f8d02860da81f680ab02843678055052a0f44363429f8326069a050c0a103ca128c14f805506420f4c353429f8142079402a86c706fe1b0c251832107be1a9a050c0a10c350a56050861b0252212a050c055052a0fac367409f813e028214ac295053e19542ec82cd059e22ac35d807909da076c369834905ce11b428f808f100a24f2173c4ed0da6015420886c306fe0f5436342d19202154a165c101022a091a14fc4ed0da612740988757035a00742a486391256081c08d89290cf50a76126841105ea1ea4265429589ea1afa02ac6cb09e624cc36982d10596111c36584770d9e24bc35f819b00aa068411a861b0a9e163c39482e70c71015635f86d3053a015414f82950c72068411c823509ce186c36b84970f76165c287820d0caa129c108855106061aec42a80cb0afe06c420d86c308de228c48881c68607176430d82cd053a015414f82cb052a06bc0e3893b00de0c0c41485510fba20da173c2cd059e1ce418a86bb09260b9c40b820d00de071c32a454f893e153c49a490d820a243249fc103104124f601686a6927702040d649398a1e24de061808c9267)))) (q (q (ReplayFast.packedGroup 6 0x862057c16f015e135a32ac76f038e19540e2461b915e21ec3ee45a187461faa167c01300420a0a14ec0810f1d01a60418152807b01a414e8499007a178210fc49102521c9c167403d8c3613a4497829d0c3601a42f382250406083c10685d10b92173425f8691043e02cc11489230b5a168439783c9034e00f42ed492f89c2186a491c005000e16b2033c06708ed23c610185e68c370a7424b80690bd10a76034829d0bc91436136849b82260eea14ec06909c6126c03481db09da13cc27a850d0c360c6c2f185e70bbe17742ed8805053a175a286c4e303b613cc25188050e7a143245cc645086a108c3d2487d885a107c3d2486b8876109c3d2485b800a001c2c0484b88720eea3f5c12d078d1a6634c82668e2f11ec38b47dd896e099a24dc5e90936178214ac4290f49059e1d187c680d301a40b3829509321f7414a816700d204a40ec84e7006e04dc28447dd89c21c0449785f9122d1e0e1058640860710941dd42958606059c03484e10e16076410788f1052a181c092872e8ec3124409483c711ba137223ec39b0f7a11f23adc36d04e5142628486f507c61ac2372c09704e514261f483dd0d5911f624a82cf8252137445c423585e60b3416741cd84ce0ee20b3c1cd06061c343f58069006e1adc09481d9026e0f8c37d40ab85da0c644914069839a01a431584e9039a01a418186270156083c2f5823502ce187222fc2030c21059e31582250932188c10682030c1a184405984bf0d22059c114856b1126015c01ec07f06de00f211ac0690606189c30f80ab041e17ac0e6862b08f611e403c81730692205c0718561040608342d186110c1a132c25f885a815701a40e6862b09c218a2034c06909d20734181870d0156217a0bbc3e50e1902ae03484e9015601a40e683030e1a131c0bb86e5041e182c1018321019e19fc0d3821d046a1cda0bbc1cd06061c34107860b0f0621aa055c06909d201a40e684f10e1d01a623d8069015605dc23e88b500f2083c40b87610f6509ce00280070be905de0bb8069015611f443e850882ef01a4055847d02ee1424273880e82ef01a4055847d0a1212640bb827309ce11261f586ea84e712fc03c8173040603ac22486770c5e10ec440417780d202ac23e850909320c0c0dd81770dd20e6c28c845f0e5e083431e83c904e505de03480ab08fa142403c8499037611ec23c81730692205c10180e301d615842d184cb08160fac09383bd04ca1d6c32086fd02ee161a3adc4e70f9a04b40044509898e01e40e6847b08f21bc40b98349102e0c8410183e501c6158433f86fb0b46087434880b309960fbc47c840b0fba1ada23ec47d00d2138427383eb0e0d11f603481cd0e1e217c05581cd00d221ac3f581cd0a121d6c3dc40ab88fa02ac25984bf1096234646886e2925f230c380484b88fa02ac42584bf096624cc49749358bfe08043394933897e219a497c67d04021822425c84b08fa21f4034492b87de0f943564921840619d2425c47d015612fc25980690932212c3808917840619da488c005022d02ae23e80690156139c1f586de91a3080c33848c3841e180a45bc3e50de502ae03480ab08fa21f627387ca906f0b6c1c740ab90fa11f403480ab106d22d610785fe906f1264107860305da0e6c41b886684cf09b413388ab800e090a055c06910fa126442582ed07de1abc13083190156080c08f8676909701a443e847d0736212c17683ef106e080c335487d88fa01a443e84e107ca1be2451c007000a161a43ec47d00d2126443e84e10e0218241cd82ed106e223e100867c8b230e6c3d1859105d521f624c84e10e02212c439c3ef0d6911f603481cd0dca11f4439885f039a1c3c107860b0dca1fac425886a90e71d1442f447d839a01a423e886b87de1ada23ec1cd00d211f4387820f0c161fac425885e88fb073423e885f87ca1bea23ec1cd0fd60bb41cd8495036a19fc0ff82010c92182c1b8853280d30c0c0e6870d0dda01a423e84b3097e159635f870a88fb01e40e683030e1a11ec23e84e10e160d2440b85650ac2083429c85a30c8a0704071830308f2080c107867b0c0e132c42dc40b10ab14742d0406980d2073418188538e1a139c3824069860601a4134c3ed0d6501a60e683030e1a0894370831904d201a43854269839a0c0c270870c80d3083c101820d0c0e19ec32280690d2202cc3d2859b06de09a241bc4bf106d212e1768261063209d4142827f124223ea41fc0070aad20e603f830c906f06d424a4829836e166a408c2670619203e1f783eb0d611ee61f587088eb709f42f9839b103a099447c87590eb50c0e27187b9060612740e682030cf6083c2fc860a8fcf0e6c08383b88607138c18181cd0fcd0c0e271830288a309b43ac43038f7211440e6862b0d6e060c18186e488a3073422884e30fcf13d43784451893a073423d847908a201e43dc84c70692205c2b285610406083c29c85a30f9e19ec265840b0822138c0e6847d0642182c37d821d0d22070405988f901c61f7612e83bc88a3076c0e6845109c61b923dcc4e3039a1eae276870e8f53116c1e240f381e6216c306478b800e091a3c1c3650ee30bb4461405580aa214a0c0c0550301063602a818c82cf01540b3421f80aa087a01bc055006d1cc602a8730854f0154153417780aa05da20ec055083901a602a80688ea7) (q (ReplayFast.packedGroup 6 0x1bfc157865d040614da3ecc39f030b06dc24a4093855e19743888677035201bc01e849f0b2e080410181ff0a72180c3808641038201fc2c381850c4620bc43d88ff04ce024a0c2c2af0cba00f424f81a90b2e14e40e080e303fe19040c9812103091c46157865d0e2219043ec820d0e011f662f088090dfa13b437f8963018a180c03f85870fb20fac3114963855e19742f0806f09da1bfc01e82aa8fb306e410e87d88e23258c30189a70e020dfc379880909da1c4437f496380fe258a4d1c18106de0d742c388a30086261a404c9a31012188c27983e50dfd26ce1018700936301e42f049af855e080c32e480983420abc32e81d909e613bc37f8701041e083430186410406202433b821d04521d4a4d1c9a30de525ce09089729347268c277870093470abc32e820f041a080c30186410cee06044d189ad8086161a4d1c42f033606044d1816893571cbc489813f014a05924d4c03d093d269e157820f0cb923ce24581f6916f004c036480b896e12d4451474f87be1aba28ec083039509ee263827a82ab05540b8814a855f06b406982af003a161a157c2af0dfe074c3b7846f116e188a157c1d7035e071c279851d11e60abc098846f056d147604e874f03ae06bc0e281c7003a202c30189a70b0e190406a88ed040a19da0c3c3c900ae01040c3851c934f043c07e8586934b1c04106820f040619043018677019e0d944d0c1810b0e2536021894c8fb307643ec499d922602e2404c8090c46083410782030c82180c33b8181133a26840828586934301140c987d70312058415e872f03e602e24cec4c30982228a404c8b7041a083c10186410c0619dc4ce84c30982228c4d286dd133e268439780e3027e20224d2c181091225441dd89a38226161a4d0c20f0c060834320899f019e178437483490f89267e1e481a6933b0ff421d88a30986245a4cdc87b04da1f04002490d820e064c0ec8439121a10740b1872f027a161a4ccc7310431265e0d980f90e65003e0078258916309844584487807a06a425884868063043401849958ec21fd212dc26304b5264e00380051323090c1238306931f05443b2890c92a313044a844a98952103c265445588aa17f24c6c1810b99262e1368822931306040218614849b106c1264987828a0f240b249138e5e04fc489498586e21dc20a4c14903ed260e00e808493030a64152844292ff13b4322497d8f3e034a4bdc2ed0d0925e63df8101022a0912466c4bb119925de06a80d903a125d60d781d303a11a8600e8019016902fe05f80908047010c01186a1028a058214ac43d0529255e133895692e703ec09a497186de0d7413940f5867e1dc2074c0f501d125be013808e92db02ec03180b68cab198432a86268af71b9c35583e70c3d10861a3857a85d70bac1fa84210de925ae0ea85d30ede1f7a38dc1af0e35118e03c808c880b1cb4020805682f310140bc846280530cfc01442f785d20bda4b4c60906d21bba4b3c0bf011921ae435864486730ce404c496580fa15da06fc0df0929228620280dc8577228425386d082f7122440e817a80370aec00d48c991920ed24afc25d12bd0a7618c829c89af135c37f48ab84c2042c1dc8571091222aa22bc48310ee115c2cd48ab873e01a212dc25b1155258e0c0858692c3002407e8642803f007c0e5495f885a0ef24aec1b10e65256e041859a92b306d405989050f49255e21683b292ab020c2fa4953898612524a8c4c304cd253e1e983d50c2d253603f80bc907301fc2fa411d823a008441c494b8b0e06043204949810616124a3c3070bf6090a4a2c0830011250e0e581c5036611520afc15f0c8524261ce890892330e6c43083b30b4224723b6c1a90cf516b603f85ac83db07b4045801d0ed9101e24b82aa874f101c06f83a68a0f141c31348f38c46078c15746d3800a001c0a941dd853223ca0bfc1dd02fd135e18c86d2812703fc26b402b8a6a024a012c02500550256253809491fb060447e40cb8262032a47fc35f123115561cf8554915f04c4457475b86c61d6a0b5c3a902d512be21588fe84e30aec13844ad87d6172a04ac4ad095e11fc04a49418876109c1fb483f800a20fa49ec4b5096e1542499c51f011d242e0e281c708de151232ac1af0ca923ae090813491cb043c07e859a90cb040408a8008906f0374400c2a5098221923f1c5eb02121612293c10b0a4d1e7e3cf810301f204242b3479f8c1a043c3f1448382021e7a137c4830c11006e00d826e8fcb07ac30347e381fa15aa241c07d0ba90936126848309951d3e0eb8800866f0dcc19b4095812a205216bc2d70e9d1f7e03e80088e6b01bc3be45d3835e07540e34507835e141a2d1c1b103ed15760d787de8a0f075432a44cf82f2119a13dc4cf005105b603c8349073215bc06388eb0e69024e28387e30aba20da02ec2fb072a024c02e816d04f60b6c01785110ab90e4e1c980908af7094417d42d5868e0b541ca43998e42242a015c00d00f203c4015802d01ce0e6211ec23f047a1a1c3f285d286070e74181456183961dbc47244838b4615ec2b0848305e924be40285f68b13162417d41898312241a22bc265077901ce039845691d701741ca475b86b61d6a138c01b04e122be41d86ff07b61aca293c1150a4d1fae07c88ea8f1f03e408486888c2b091c30a4727822a04042fa44d78872) (ReplayFast.packedGroup 6 0x7643fe86ed0bba00f424f858f0e52165c287858d0b5601e4046808f013e016c06084450ce608740da83d10d89111601e85bd0d7a080444d852c813f1a2c35e847f013e0252220c84703a110fe10185f90cf5005e101843f0cf1000e38886790046000c00b844103a6197a220c4410e0d0b060a0818108e5005e3838003002e0b0432f8441801210fe107820d0c0a060432142c1838a21944b081510881008e33c87110006008c16084ed00121c141fec3cd07450b0637a839f0011008e38886790006005c25c8740802f06e400440038006005c1fe80a0802f000c498821d0046005c00e82c10532098c22242c1800624c410e81fb004601fc04c402383f610fc01184930c661a141998430804707dc245802284c70f240b040038e120ffc00184b90e2613b43828051036a087408f82c108620bbc34886050e3a266c18682630a111c76276870500de178c062840685830ffc14c82c1087a037404c807f017a08dc0e8471386da0d6c218400387fe1c1c00181b5043a1c74389865f041e08343028643027e1cbc4a6443f84da0ae421f471d83a625140e3471983621fe2388c7110cf1008e3428431087e215c3a6402180fe09b4010801508820f24011471184421c42389c2bd10ae10c2388c71109c21c1a388c4d50d061c440ab87cf0e0a12fc114811f036a148c26387130cbe074c41e8753087e0a6404c47138d061c440ab84bf0e4a08a40da8523041e1814348872f086200240d382bd129a1b7a388c683036a148c32180dd12ea197c270820d0e0d07ce17b83b883e301f43ef81e112c21daa0eec2b3057a010c05383c905f205a438e813f03e607c40ee8056870b0e1406083908e0713cc2f944cf86320c521dfc3bf099d0e9e1df83a682f30efc0bc4047932a011a380c979008d1bfe3d880468dfb233402346f38f52011a0b3c167008d1ba648c80468dbb200c02346c58fea011a361c3bf115d1abe46a80468d271d1c023421f843e011a2c8c591008d1a063b0804688fb11f402346778fce011a2d0c5a1008d111e2238046882f105c0234137826e011a01bc037008d1976361804682ff05fc02346418e86011a2d3c5a7008d16962d280468c471e5c0234603914e011a28cc519008d17ce41980468bc31e04023427d84fa011a2e0c5f3008d161e44080468a6f218402345138a26011a233c3bf1075117639d8046876f0edc023445b8f7e011a22cc7cd008d04be09780468247048c023412d825a011a13ac275008d0f1e22e8046878b116402343a38746011a094c129008d0f0e1e2804687430f1c023439b8786011a1c9c45b008d0d161d0804685ef0e6c02342d9877e119a13bc3bf04ed0ade38c8046855f06c4340411d868a0bda063c0c70725011e15b86dd023a1bfc157865d008e1ba416c8701041e180c067820d133e190216cc04709e21ba215bc2af0cba011c37484f11349047616c80478bc2011c19f88090dfa0abc32e803d056e047427686ff093e163c39485370dba1f1417d80e30496161c301835f06e6228c18183dd0de5161e02382b709da1bfc157865d007a127c08e80c50fa914de02382b709da1bfc157865d007a127c2cb850f023a0dc42e042b7808e2024157865d0e02083c101820d0c0619dc32086930a6e0af42c386dd06ba228c4a583ff084e0f240b08105056d161e0238537057a102c157865d0e02080c33b820f0c0620241c582f3015a01e442e88350dfe10fc2718703094e16a412980e304961abc4028231077212444824537808e0abc32e8701040619dc1068641041e180c1c589a30dba02b437f84e30a6e161c34883748b0f1c04157865d041a19041078603040619dc0c0826b0b0d14de40485370df917063f6860281430874050411d855e197403a80790dba0dc43014089814e244a023c8090dfa170438080470dfe178404482af0cba138c1078203041a180c33b8641023a1b7434986230a6f1bcc29b874e8d2706044d64623830202f42c382390e5e044c483411d83020abc4d08989046608e4397813f0b0e05840898105123a047431988f28b83011c27686fe812704140c44047808e20243894047855e197402387011186011c38080930dba0abc32e8089041a190448b81811316161a1a7c1071095011e04480930dba17040238603069e14cc32045c189162044405434f855e082c32e4047855e197404986dd011221ec1a7864103fe19dc25c83371146266c04b8046869f21ec47f853304ce0d3a049c2af0cba024c30180890b8219dc0ff8641136621ec47f88071145170638886230126180c2e0870110f612e419b86911145170640486fd055e197436286930b8226c4168c03d093e163c394834900e622242368173082a10341684711855e197404986030bf219dc0ff89af0c822434380437f8a9e08ea049c2af0cba1e0c157865d040219dc107837e81130abc04980890e221bfc40486fd07d6188c3cc8713020e024c36e82af0cba1fa4380829f135e20bc33b437f86fe1c023ccc641055e19743cc81ff0ced1e6638886ff10121c4c157865d0c820e2c3cc89630e0221ec26984371146082c348860292c70abc106865c905f028c4894711855e024c32e808909da1c0410186770c721abe35788090dfa0fb42fc86228a6f0abc32e8703094e202437e86f3082216a441788f70c45024e38886770126))) (q (ReplayFast.packedGroup 6 0x6ac06080bf0d9a1a941f583dd0c3214a417b840489f30bb406080bf0d4a13ae13a84ce84ab095405f865309d622342a18255017e194c275810901a513ae30c825507b20f5436684eb0d9109562bd82550a7613e41f2861889f313e435280c10ca6042407c85428a7713e435280c10ca60a44147828b009e013402585290a7615ec08a8101054115ee27c86a50182034c329453b8522012c027828b051e013429482f709f21a9406086530a76186408583b90a6e0ae4212857a8a7713e435284ef07da1b2227cc25509de1b2427c865305220a3c145804f009a012c1f583dd0c3214a4085888d05ee1f442a144f9835614ec366861909de0fac364438b89c61c0a14cc29912ad0e261c584f8864f0e2c19340d1871603421bdc38b06f50dde1c5837686eb0e2c1ba42e587160b921c3c38b07110de61c5837880430e1c010435986b200821abc35700410c5e18b8020863b0c74010436186c200821b4c36900410d9e1b3802085bb0b7401044e589ca00821b2c36500410dae1b5802089ef13dc010436386c6008227ac4f5004113a62748020819f033c0104323864600822eec4370b0d101622d87bd080915ee00380050a8514ee05f80c1006e1a92281c275074113c62788020863f041c29b40c183561b3401e831f07d21b243dd858d0b560302239c2f70dfd0c7e18f86d4880b03ec2a1431f83561b3418f83e30d810c7e05f82f703561b3418f8619017e0fa437f86c887e70fa4364431f83560b261f786cc856f0d2429a41ab83b600f427681ab0da109ce18f802083571cf435c849d035600842638157869214d4271856d0daa16ac15d40bf84e6055c1648619017e0f6c35240bf82ae09cc01080bf0d9a1a9c15b86b8859302fc36682c905ce1ae2164c021017e1b3415bc2c705920b1401e834909c61b5425383f284e702fc0d5425589da1b320f6c021035713d43664157817e1b3427686d0829f083431b40bf817e0f4436440bf807a26a42c685ab017e030627782ba817f139c36a402f805e02fa058c39b0be60fe42f0408f8f76165c28782d280a3259c3ed40218162053c028847300421bac0cd80c1011e083c10185ff0ce60604355865d12e225342fa40c18042140a058c0b1011e11cc028820f040617fc06086728043008432c81ad004202c632c808f08e6255407e80d2804311a4047847300a2131c10782030bfe19cc0c0883901620f240f685f50792253439789ab004204fc31988f3061902c62398051040619cc10785ff011e25c4049c14509820282047c08f00a2024c2ff820f0cb1024e12a867301261bc425f84730162215412a867308e6024c37884bf04421c942fa80430162098c09f8145020601442638157080a1a4442e41038e5e0f2448340b184aa19cc04986f1097e11cc11087250bea02c40ad8682816311cc00e83c9008626ac05e86a103ba1af2049c2550ce611cc29d8093016217fc10e83c9135608ea058c1ab0dda0adc0818658812706ac37682b70cb2014445a82550ce606d412a867308e6087404980b1120a09cc21d857b03561bb4402853b8356076c376440588e6010c05e899d0022025c02b878504e506ae0d5805109aa131c24e84f884ab014412a808f8126187c0d586eb056e023a0d5c469080a1b9423986d90bba024c30f81ab0186139c3788497093e165c287808d00f20f9432c86030dcd06ae0d5853a8dcb11a4281c503080b1ed43764255840619620d5c6d900a2095423981ab033617fc049861f098e032c44a833f106a19642cf840b03a608ec111840484ab11cc0d5819b0bfe1b6402884c703021aac44a86590fde095437280b5017a025c1ba46e588e6060443846bd88e602d44c386e484ab11cc0c0843504aa1f5a29dc4e70de106ae0818659056e1bb4049861f07b206aa281c09307b2187a0d5c1030cb20adc376809308e6180c3b94103841e0142049c0930bfe014408182090ce5040e23981ab0cb2040c28141ab80a222d4049c473032602740d586730302024c37786590d7a1bb40f2853a8ddf11cc3f7893e812711cc0c0872f1226029404985f48d7b014423981810326069c36c85f5020a010c4a68161028a25c2355c4731356244c21a84230dc906ae0d5820300a11a2e0ec823a8d0b010436b463d92da1b3a2dec2f70f4514b608080d2829f06b432c412381f2048c0a7447388e6196415b86ed0a5a1c9c3f587728a5b11cc06986588a07077c3e4447f906e0282239c051041a18f2224c3130d5d068e09481d90342068c36b8046888b140c13341ed8bfe14f40208181019a02f44ce87ef107207b215bc4450dce078423781ad056e034a222c1e1100a1aac27983df0dd5016e18d885080a301443fe86ec80a31bbc028805b07d6187a15bc01d0be9016e02d81ab8cb21fac069405b80b606ac31e81ff041619cc34885fe8357016c3fe86ef0c7a0adc30f84450bfe17e40d54445813a080433984b9117d0ade0478050835707fc33940f7886e03ec10c405b80b61bbc3fe81ab0eb613bc37586ed01ee0adc21c87a10fba14ca214c3cb0d890ade1ee86e6830b0e8c0c240f78ffa1bbc27782b701ee187a0d5c4b5035610a425a873f12690ade22486ec8357051405040f7820a03dc2fa40c1830220e204fc96f056d023e1f586ec80b71ff437686ef00b60fac028405b8dde01440d586d90c3e) (q (ReplayFast.packedGroup 6 0xe4647885ce871f0f2432143218ba217244c685ac85f3068411d42b58106266a109c4ef0cbd017e1c8805f071d06362af8585021e14720acc1d9025223b2049c4c70406083c190867f0126182a08ac46f12ca15dc08a81ca8207066401f81688127024c0ac83c9020620bc0c688f90986025c4ce804100861a54367418d830201142bb801d05f200440b4813f056a01b402b410382b2060447e89130e5e029404b813f020615dc47c818d0226041438486fb07c218aa0acc159057a1a4447c415982b20f241094159843a0ed40fd815907590ed604b83b511f10eb61e489ab07590ed60c081dd0aed0eb60c080b5003a15da109c181042605a21c9c34900f216a4240840110290e0636b884900ad0d5e10886e2869f24742f0433d8a7a07da19dc345078a04a41e143398f1e250a19ac27510850c2e0ff867085a3130c04b863c85930bdc1e289090f6e107c260840901ae2472163c2f704c20aec22d853b082e20743db80f4858b1eec42f87bb07b20bdc24f803d07de199435b8459025a21642bb42bf8dae015c0978974839b24240e642bb85de0d5c38a42b7835e1252030c06102650a2e1c082ed09d503de27680f68097012c168427b8096156204ac04b01290096025802484ab012c2a0423780961d520f6c04b09f506ae02583ac82af012c2a9414f8096141207bc255029e03dc1ec86ba81ef053c12a80f703da055c07184f1035608dc13d83c10b9201e42fe427b87b21b842f28607069603141cc82be846f038c25b84b904f6030c11b83d90cf617940d4886e846f08cc11b8373026201bc4bb828b0136045c00c80ba852324b437041ab83da19840a783d904a9053e12a81ed0356053c2c382910cc20abe1f78650852306ac0a7858704aa03dc0f6815701c612dc25c82910cf6224425b84b90f3619ec145888285230a441f786a8852300f424f85970a720a441f7866a852306a410081ff038201bc03c85cd0b920a2e1b98806829f09540ab84b7096a001c35d891d0b82053a12ac25505150a3e0948692851706ac0ab84b7096a1224003891e84ab055c12a810d01f60a5a12ac1ed0c1e189c3a2815701c603dc30e84b90c2206a412a427f87d2185a12ac5cb03e301e43ba87ba83db055c08081ab0912247a0d5c4b3096e12d41d4843708560fd42688007000a091422384ed07a2145a0abc0d302ae12dc244886d0769055e2448157086e0ed20abc4b7096a12e42448007000a19bc12181ff077610e42c1414f87d610c207bc0f7096a12dc13384b309120ea41d983b9029e10dc21583f509a2055c0808893048a0f542234157896e12d4245801d000a0db418640f7896a12dc133848b0912055c1dd843709a2001418687ff01ee21b20abc10d01f6042c25a84b902ae0db445982cd04020ab20abc4b5096e099c245830d0b3203de07b8085813a021207bc4b5096e099c0dd814f096a12dc133848b059a0c342448157127a10dc07b83bb003a16120abc4b5096e099c24582cd061a12241a784b903560eec21b8157117506ae03f80fb0eba07fc2b3415783fe160a0a7c4b7096a12241d983b9086e10e407ac007122103063d3863f09e60f840f8406986760cf424a404f82161d7a026c275063a09fa025c0f50d9a0954027804b09d20132025c255009e03d436680690d721b4415b856d0b560aec36a804b0d4a139c36483d107d600dc30c404f84aa1b4403486b908f600f4329804f056e15bc394824f102d013e07a80c10d99012e07a86cd0096013c060c49709d21b52027c04b01ea1b341f980f50d9a0954272804d8b621b52025c0f50d9a095436880690d720a44147828b009e013402582b70ada16ac0a7861901820f8c15d83e907ae14a436a84730d9103060a7861901ea1b3403486b904aa1b4415b856f0e520d24060865305220a3c145804f009a012c16382c508f2126438b87510a52102c17b810b0769053e16480f580d21ae412a86d1093a03d40ab81ec81eb12740f6847b0356194c12a86d100d21ae41a485350ade1ca439a881680d301a4366831b00d21b340d588510ca502fe0f0880480d309543688291051e0a2c027804d009601a401e84970932194c36a82ed127616cc05f86a504ea133c19c8209055e19b205fc1af044a1b741f7861880d303d43608393029e1244247848901ea1b0418c8405061602fc32983fd00d102fe18c848f060e124424480bf09f20d1413a833510821b4a202c14f01ea1b041ee86c9079a0c640b3827504fa210c12d414f81ea1b040a7839387c61a920a7c0f50d820f7436483cd0bfe1b541c9851881eb111432980c10d4a03d42228653029e03043528261017e0bdc1d9840b04aa1b4420282c7058a1d442528740829f030435280bf08b603642a180c10d4a02fc22d82550da2044c0a74445888a15c424885f3022a0ee22b8c61f0d4a17d40418115063215c22fac61f0d4a17d41ec8619063222aa2fac5f508b5187e1eb83ef05ee22b430c444584da17fc36a85f304c21a941eb84448bff09542d845f38366150a202c4f7080a1b22222c2ed0dfa0bdc222440583da0a44147828b009e013402583dd0a52101432981ed07a20fa42f94335865a0cd418345f58202150a2d8c2bb0e9216c22f9c53b0d4915ee17687868a770c8c380826108b60a1413f810b022a23ea202c291051e0a2c027804d0096) (ReplayFast.packedGroup 6 0x1fc2ab800703fe1a4433541578d5a055c49d865082af13bc35883e10c2e07fc0ab866a815705d4055809b0e4600644c2818b097212d425b82ad03fe19ba0c5c4ef00fe1cfc22183fb054606dc3a04175853a026a055c0ab013713f400c84ed0dc2026c1ee86da82af12e402c409b8136055c07b865700b20c2a04dc4ed0dc20fac30e4023804613b404d415783be0ce204dc6e109de0fa436f405983b205d410e837e804713b401184ef00b2026c08c814987d2197a08cc0f70e7e0dc419b8081056a02ec1d887330366185204dc0f70e7e0cdc1b886610a2e020415a82ef0f820a3430d873280b3026c02c893b0cc203ce1f5860e80b309e4277837100b21424330409b89de026a02cc05901e5026e49d865e80470dc413c802301361cfc24584b901ee12dc223409b86e225ec04d899b10f602ec133861505de13343ec40bb86e2266c43d87c10f160c3204dc4ef13020dc4221882307fe09e4266837104e202ec050809a804713b403f8019004609240ff875d097206d43a04023803204640ff81570e7e13bc01183e90291055e25c80f70ce9052637b867b01ee0e7c0dc8740823304640ff83e30cf504660f384b909de1cfc1ef802281e70204186863311c61cca074c4c103720522060c2ed062e0c22046c323057501660408997123a208200cc0c10c6216dc0c5801903b2074c306862d0b9a00f403c849f0b1e1ca402c8647023a0234205807101ca055c206864309ee05cc48780e301e6092c1de40e586a20392038c03d093e163c39484c90f8a01c4480408d8182062c00c81d30c5a173403c803d093e163c02c864703b21834236834909ee1eba02cc01903b2183406084ef0f5d013e071852a8033006402c804f0c9208944bb808d035618b2046c5cd009e192402c80e30316030403c81730855013e046862f11da01640748977009e18d4060856707de183416a812881d30874317808d811a016407181310b9a03a4060818b035207c2046c0c1009e18d41f7860c809f013c00c8059031625dc2b3891d003a004c2e68347006e02340d680c104ea038c316811900f205cc142864706220d5607b845c811b013c24681af01190d1e06083d90182013c02c89770ace183416ac10d079a18fa074c79f0c59013e119821d0c5e030402c80e907a2190c27784450c5a013c16a40e9843a03040c582f3052a183406583f101d10b5606083d90c19006602c80c10032087431784f109ee1114321862d06aa11ca00cc05912ee159c00c801d03160bcc278864705aa18b4074820f0bda0fd405e42d580b225dc0d5c567019300740d6405988c61004112821d0c5e1b5c02c8215019213bc20240c98c9212c40608497031618c42db864307a2034c31681a9093e16342cb858f0b2a16ac29c87290ae6136c26c889b110e0e0c225844d029e06ac1a382d50a6201cc06481c10842240431f828f0c19118e200821d0c5e13c4202c44501a618b2200c0d30c5a0fd411d837f0c1a03041f583e507b2190c31f84750a6d0fd6060818b007a127c2cb850f0186118c2e6408d8c5a02342f682010c5e06d423f88ec811b02343178175047606442024175814206d439781751031023646981e70c5a00f4060818b05e603a424f85970a1e173403c808d01860dfc28d4289818615d2027c6d703a60a543bd83cd009d062e0c5862d018218ec06982890c1a0fc61aa83e50c7d062e0c583f10c6a0874317844507ea13bc32143f587d203021f8c21d0c5e03041fa860d07d60fc21fac21d0c5e030414a83d107e3190c27782030c8d0a560948400831711e4321818b09de191a0dec3190529062e23c863b031606f41fa863f036a190c06089050bf218341ec83f087eb03041f283cd07e90fc617b82c907e111e606083eb07a20f7430681290c7e076410f81d088e70f7431f4447861a09c43f8444583762362202c4050c8510ae2708646880b03041f583d107eb056430643f18532160a12dc25b06c20c1a1a2c12d0746140a144c1d50ede0a242e940e98c5a18ec06080ad0c8e0cfc01e83450bda0d7c1b9836b0b06127c2c787290b9a030403983f10c6216dc03c87c511120bec071824b060618fc21080e902ad0d1631d80c1007a0d1424f85970a1e0b4c2e64345818202b42788646852b09d41c3873885270d1432741f984962132060c1f90c8625fc323864503b6030431688d3041e19ec2f685f90c1a20141f68634818319140ed81af038a1df414980c10f3d0a4e0d786450526076c3f9429383061912144c0830acd07e62798644839f141c030406386320a22030c62707ea101403180608243080c11d821d0cf5018e0e780630e16198409281d9041e08ec397860680c713bc090812503b21c14149867b043a06d425c87530476015c05081f900c60ff40a5842b11b605a41d38069052910ae08383cb0ded0ff610e81b510010a4e3308121024a166c0f381ff0c8a0a4c44840618c4e10140ec83f50a0e111421586d7088e087433d84ef08e61bdc03083fd0c890186083806111b511ce1e58704888f198410e8564888b189c20281d911ba20a2215c1d903a1102610e86be880b153c313440183b21b5c2a7882c87fb07fc33043f58c4e0fd432281590cf607640ff865487eb064c0ec81290ed10fce1ec86f30f950f0615182a1052e0dec4c943b589ee1c121d6c5650cc1))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec04984470cc905de277870f02ee1124315417789e605da224c71b08910dfe07f837e889b091c18b89468893024c332409f8342076404f444581261c3a127c4f3088a199438d862b0e1a0b142ca824f0fa5111e0e98114888b024c277870e8883084410784408887080c1038441821e04ea21fc0590c490b562b481750775043e0eb84ed05aa13cc0af8367035e034c0d58789021e20142c083df07c2185a1d1c4f302bd0c6e3fb85210ec50b56276875701fa0e8c16a831b128d020e04189028747043c07e824685730ae415e830680330e8c00c4341868200620cdc19b00310b5616a8018802b005400c415192820062011c151004507c60f88018887b054446c418d831a006221dc50d0031040e081801885830b0400c40f582a203d218fc31f00310ede1db8018887326ac00c44358cba0062219c6030031105e20b80188113022400c418983120062217c863003110ae4ac8018884f0544450442391ca00620c0c1810031108649f801884d709ac00c441d8e620062153c2a70031050e0a18018880b1c9400c44018aaa00620cac19500310ffe45e801887931cdc00c43c1879200620cec19d00310e963468018834f069c00c437d906200620fac15103e902ce0598018845308a400c42f18b2600620cbc197003108be3bc80188083010400c403f807e00620aec15d003104f609e8018828b051400c4227884e00620adc15b0031010e02180188283050400c41938326006208dc1510235045e0a88116829705440a5414d82a20532102c72d003105960b28018808b011400c4201887600620f3c43d0031058e0b1801882d305a400c4199884600620c3c435003105d621c8018820b041400c40fd81fa0062087c10f0031044e089801882e7066400c415f81be1b7c383813302e61c240af870503c2061c33d81e1035e20f40ba415f8e0a057c37a4187843a1f2448d89770a89057e428887500b21894076815e82e7037c27187048267037c27a870481bf016431287cb035e074c485405980b21814099870702e6037c0ef88df0f9105ce107865e82c31dec1c041338132037e33c80590c0a037c0d782010cbd037e0ec867900b21814102820100321c7c32f4089874a0df202cc05912d6197a02cc0890e0e016404c867880b306a42f183c10e0a016438487bb0b2e143c29c80890e0e07640ff80190eca037c0e0806f00f21b7c1b8817301861cbc09282ed061a024401381330f26247206fc5e307821c1402c87090f76165c044870703fe1d9400c81e70a1e076407181bf126e08ec20e86d7044613342198041030e05840db82f101bd05ce00c876504761a1405e408981121b7c106801907fe1492044c3c10e0a01642638389019e0fd202ec1ff0cf1016602e8679097e016202ec4e10e0e081c02e81d90eca089411d405d8bc60f04382813101861004383822f0cbe1cbc0678227001a1b7c1068088801b00f424f85950ae6163c39485970a1e01e40b983490aea003402e408983b20224292422f83b208bc397440189aa22721ffc1e7000606044c7800887eb083414fc29f003108be0d7822e878312741e0865f07fe0fd430243c188020f041078706878312741e044018c0a21fc24e843e811300643b2808904750ffe0f2876f104e00221fac705113e0fd432f82090cf60844452801887eb083c1f8c707078313b4382413f827e00621d8c16100310e9e1b585e68747109c21d843086ff266400c437b8d6a1dc4371437981ee0bac269436b85ea13b42f242f586d613bc2f183d105e90dae27784ad0bc5087e14a821e85eb0fa417a43678abe00621b1c53300310d46176847c868f10bc00c426386c6134a044c181011203343978913105e04fc0528263123a18cc186848b06790d062bf83c9081626ac0d3425b8646096c42d42b586b20ad20d2c1a508ed077648d867a8337066c3eb80450302166c48e801d1152077405a433987460c6426b87c6866f145436f40ff81fe0062188c5d707da178a185c5f707da1812002c007000a0912184c5630031041e083801886030bcc26a81e50602201427984a30bae178c1e984488603177c27985e307be0f2c17ac0370bad0b560f0855f09ea0bd416a810f052e0a8449d837a85ab0bcc0e5894305a90bd62af837911320aea16ac08306020f0215dc29705420dd215ac2b506ce25a215ac50106d6154210fc21f0d890a3e1478129043e1102156c65b07c6194209dc13b09e6197a14ec0e3051b21a400c42498936006209dc24904f204ec30783df0cb607941e98137825204da09dc3ed049102c617b80b0802b07940c98677020e04ec00a8622850b0d24265424d83360062124c6390ca107e646085ee80bf017c0b7802a83e3124c24582f103ee1c940a9814504d60012076c4a7069203b412641ab8aba00620abc1570356181a08cc1310ede04620d5c60103ca0f7c497418b89da18220bac2070031055e1ee860082331f8c28e858481bb13bc2708709026213b41e881ce813307640da821d097202840e88157023203741ce809882af12e40508159074e02660da84b9023e01640348098823314cc0da821d023e016442b809881770c5c39c40ab86820bd204dc03d0692127c0b9858f01c61ca423681f9121d008e04d837100460064055815701ee046443d83370ca205d405d899b04ce0bbc3ec861482eb) (q (ReplayFast.packedGroup 6 0x179c15b808f0cc5020e13085c108b6020c1a28116810704040e1808282cf1644383414d85d612bc38340cf82620f641f581bd00f60bdc067814d0f4614ec0468323058e197c1068018829b033c27b880e819f033c40783ef07b206f403d82f7029a19441078015040619ac16482990d2220fa0a6c0cf101e0fbc1ec81bd00f60bdc184814d0422081c00a895d0cd5053606781bd07de1d2a093c2f7103a09843db845b01ea0bbc103824f0c95033e1ec807b00c2129c24b849f0b1a16ac0b3407b87d6053403d80cf09ee197a067c3eb00f6049c14e80cf09e21c1a067c20d019e0b161e081a6819f033c1078014853b01ec27b412789ee1b7a03dc14d07d6049c0d9807b09fa1b8a0d9c2130cc501ee0938061037a0fac1f283d9036613bc24b849f0b2e14e42c7872905ce01ec162831f053a03ac3e285e6863f092c17d80790bcd0a7614680ff02260aea03dc07b0ece082c409824b05390b161f786b507b20bdc00a831f07de0b1435a42e787b20fbc19f834b09de005435a82e705ee0c7e28c83c70e5e032a173c3ef09de1ad41a582c587b20bdc0f2827d103a14020d9c70701ee06cc19f834b06c600540ff86790d220de20d9c2c502ea03ac0d942c58a6e038c0d9c7c50bc5049e0a681bd07d60f641f781b3037a0f641f78061024e19443ca84a7092e15fc20586e8824f01842538497041e083409380148367195c354834503661b7c263820d11a210d4242826b052d06ce1078015098e1a44468414d87b206f41f583ef01be0b14173831f054a0fac06f83d905ee0c2419981b30202074c289812d0f920f1c0a6866886670bdc42c82a0863f0bdc40e831f0816107c24284af0afa0182196c4970afd0c7e17b88590906090c2f041a585c60692173c4ef00c21ad4173842d09060d3c29b42e7894e1aa417b84971192102c2bf42c587d613dc06f41bd87d60f9437a84f7037a1274098869d07ca0fbc35683d9068a06b4069801d0b01086e29f8203043506f6162806107ca0b3437c84a707de1ab424b83d9093a04c42c685ab041e00540b38281041a049a0b3c06105da0c640de8641066a059a093c2030682049a166c3eb07ca13bc37a42b586be0052158c2ef096e0ada0c4c1890029093e0da895284930d7400a422183b20e0210fc3610f850866132824883cb1a4400a41d180ee01d432b418d89e6073a0b8c13b0cc1052e0b8814a8313027415a4105820a06220c5c97d0c1d05e6313817789e610fa040c081002904ae29e81fa8243075c087849d025619ec2768120827b081c33d412b92361c6400e856b12521c62090c2070c51046617688b081bb0984046837e8127048410683c0810f03dc1b140238416008c00a40618232024c31580870cca018404c81d90cfe0374094829503fe07440c9868080c3131c04980870fc21eac03040dd81260374315411b83b2087a08cc087088a199208ac365002903ee095813d0cd1024e07d80930e1903ee043866509da1112043c0870e3618ac049c5e901261ee2068c0cf0029021e386810f010e08443d540878e1a078438d862b09e61c2400a811507c21bea035c211021d005607d80150c0e180403583dd0c0901ae08d824d09ce04640bb85f102f217ac04385ef031613dc0ac81d901660be4476812501a20b64035818d08ed062e0bb821d0be105e607d84430c01046e08c81770be203ec10685ef010e08740e980d3035a25dc00e811a82ef05dc08cc4ef0c11021e04381190bf905de10185ef010e17f4103817681f7086407d86090316021c2fe817901f6182407b82cd09a60ea417382b082f305e40f285ef03fe0ff42f842198be2093c0ff8179878203ec3048175010e17f407b8363046a0e7421d81430b0903ee07d85f7002a181c2198179068e0fa43024179886605e42f580fb0bee0c7c00a83d70c0d065610c81410372254419e817302c505e607d85f7002a0fbc30340fb886603ec04385fd086605e413083bc82f3005430387b30b1e1cac04385fd08160d1c10082270aa2065419f832d06660cc42cf84cb0c1612ac2f8822103f6137c0ad817908b510ce106824f8bde07960d6852d010e25242fe411983aa04620cac0870ee217f20abc3470a6d026e24b889a810f055c043400d801a030c0d34087810e17ac30281a103ca056409481a303b217c42fb8135002a181c0ca860904060f8c12785ee810f026c2f78605088618040f28433032a182417981d3040e17c43e480871235110e00a83e50c0d0c2e09f80568137181400a860707ca18042e480150c0e06543048079013613da0cac19502af079417385eb03b2055c10fc21f026d0b9e00a83eb0c0d0b2e17b80f701a60b2c15b424f821618020f2c1e50bde0bcc1278601035a021c069424f802a0f3430341e5849e182410681e5002a181c1278609053e172403c87b31272165a0f2c01503ca181a127c0150c0e13bc1e8860483cb0f642f5419589de18120c5c0990bd500560ed84f3002a17ac402830a821b080c08840fb822603fc2c24015802a13cc0ab8604802b062c07d82e7088617c438c813b041a06540868014832b13cc302810d07a617da086c1e504f224ba07dc0fb021a16120c6c867041a066410781870aa2130c20283470c0213cc30382290542015c1f285eb03b206520bbc1d30319024e12784ef0e1e13dc062860b02ee) (ReplayFast.packedGroup 6 0x4c32d892100f714f403d81ef068100a60688029004e1be400982c50cb5020e06a801e80f701041a0801f012e01fc1498580805313d437b4027804e004c27686f709e20b1c03d865a804f004c32d8027010613b437b84ef0155009e27686f709de1bd416385df0f7616342cb85ab0a1e02d433a81e90c42064c0ec8029029e08ec06180cd00ae04940488027027107a627682cd0ded053e10a884f052900a627686f709de1422012c07905e6207c07780e7004a053c2ba84ff018600a403940b5897206d40508229023e07f40a280570782160442d8041019a0bac05a801d003d079e1fd83f90a3104760dc81fc816b079c05a40fd812e0d0405c853d02ba07ea07cc04100ad004e07c83730dee02ac00984ef0df103e60d781df045a071206dc309008a007a06ac0430b01004e06981ad003a004c07e858080270dcc0d686f7023a036c07c80d50026188208ec21111cd02ae3e58620801f07a411b80ab001e04721bbc0cd00ad0dce1b9862109e61bd40f083ed100a1ab21b9c757045b042407c858083ef0a6c11681f685fb025c42d8581028a010c0b242e185de0fda02fc58d0b5616542b9838500bd0ace17e826d0eb21a6201fc03f057a0acc45b816880db044c1008102806700cc170806c83ef04fc0fb437187d21ad21b7c3e90d6a0f7437c83d105ee140c1f5862907a204a219ac31706690da62ea80f911d50d96056848486c7245424f4361855a0aa442d435f8cf607fc0b8435d892e142c24f4359841605c208fc097023d011e0ec81a1008d0d3e177824e8683010405c433d8e421ca43d681c08673010400f433780fe091a0fec1410526025c0fe41dd840e084404081dc866b0bb415c857a809f1ca4236804f07310cce04b80b6816b01140b4409d813a0dda00ac0b5002902e605c8014816f02dc00a433186d2005218fc3590029010602080148087010c00a407f80fe005203ec07d0029028e0518014819b033400a431186e20052022c04500290c261b7801485d70dcc00a4097812e0052053c0a7002902a60548014814b029400a42e989aa0e22173c4d509890b8e26a838685b3135416c42d189aa1192030c4e900c108b61168060844b089403042cf89ce0182163c4e100c10b062718060855b12f403042a98976018214dc4bf00c1065607f819481570ba40554299849a0e3a07dc0ff01f50a4e0dc82c0850f0bdc42c401387e6004a141c1b50525059e1ce816684fb13cc45c414d87520532118c2ad02e108ae087842280330d1c00c41eb80b21e42067c92b019d055606b81548387037c32f41bd8b8a13cc2e141b183fe19f20cdc69b09e61a5a05ec0bd00c1060614d8298827b083c32b40bd845602ca04cc22b00c1020e0ff80990ce901ee04785de807300f4253820f0682005200fc0bd0029004e03d80830bca020c03d81310072033c37b83cf07c21e44009813d02e2074c476812f025a09d402b859b05c600cc167801f050504f603d801302e204c401c80830dee0f843c883cf019e19ec3638209016300541a281eb0359004e0988039010601ec37b83e10f22004c27b408d8406083404684350cf5004e03d801301061b8401c86f702620f843c883cf019e09f4363808d8dee03c4101820d041e0e4c33d824d002a102c21c819b0d221e92041c07b007218e406740538bbe0f842f14039802600e404184f3011a1abc27a831100a604ec0f088c680a7004c01c808309e60cdc03c808d00f6018405884a70406083410780530cf60054125818104a6102c48e8536816300e404185d907da227a041c07b007204f436180b1010605c2058c4ef0e1608341a381570bc203fc48e408390ee034a01cc07b0072020c13a85a10b360bdc28c827504ca02c42f083b908e20b3a041c03909e609d405885a10551014e17b85e10772102c07185a8807318e403d83d50e0a00e4277870b00a60d1c43e88770422081c00a867b03621f24118890480a701ec22b803980f60f5438286c700f60f543828171040619ec10e820d041e0d1c1268015016610ac16f804508ee0efc0b2401380f6020c0de81c3079e0f5437b8705050e1b1c1308063058e04c4029803904c2004c0b5828c80a70b1c13087b700a60b640d2816b068d0a1e0de807b03860f3c37b808307aa1c1414382c78202256c08c4101873e04043bb428784c21edc16f87a502e213bc385816b068e0a343d180ff0922083c10180150cf60d7447782d08387070c0de808300f609d418c83390a320f1c02b82e3050e00cc1a2859a856f24ec00a429d82e2083c00a86910d7d070e0de807b01061c141f086f704c209d405840d981b223bc0e18982837b1a9c041c07b0106060c09e4167844e10ea09ec6b307da1c12041c07b019e020c27986c305ee04f42f08167037a0f1413382ef049e19ec1018170837b1784136853705ee0f0c06a824282cf01ec06784f30d8621e409ec07b019e13cc43e82ef068e1b0c17b808302ce1254261813c82cf01ec06786c305ee020c0b383b910ee05ae106817082cf01ec22880cf924a13cc35983e70ded023609883db129e1ac2041c08300f60fc41f685d90d65020e03d84f30d8d01ee1f783d907ca0fac0de807b019e020c40784ef0d69020e09882f70f4605ac0a6816704c21704177808d08b60bdc030824f053a0074041429d85de0a9418682350662))) (q (ReplayFast.packedGroup 6 0xe94491403f801a176a019c03301b602dc04b892280670c241248922801b033c006803f0066227a01fc00d0e16222c019c00d033206c2015c4b903ba047410e811f00ae02cc2cd83c10082033401987a4801b04ac00880b10026129c1a4800d011a1274087813b007a03c4029820307c201e41f3816d072619ec1cc819b037a078c207856f0b5e00ac0b7838304f60e54061803e80a7003404684f300a50236006801307ca0232067c01307ca0032046c0b1011a083c0e58170811b004409584c705d2003400980cf079e02340b883450fca02340a78170811b004c00683cf019e1794046801083c7004409584a7002610641288252829f074c058814e801b0bcc008801302ee0f74006401189ea00440e7801309ee07ba0c5c01f016e011402180970f4a062c2cd41df825e0f1c1e141dd897208a20d5c48b05de0a4a0d1c10f035a074c1b3895a83171304149401180260f9400841458d4604740a2401189ea00440e74145803e0c3c0218242824701fc2ea4055816206aa008c13309ee10fa006c011087e05dc058824d00aa172c006818a80ab05dc00983e302ee004402a843f0162048c0d58650824705140d14055887e02c4126829f001a07641078203019a01542e84011887e004409141b3908605e61718314802310fc0bc81b301621d9421f84ef0cc610840ef822f00220da20bcc1790c5213bc21f4179825605dc21f8013074e01e43dd85970a1e0f3404f41778256004c0d884a702ee05e4090861d0b9610440ee817082ef06c405881cf021e05dc0b881e307be004a0f1c1e311ee1aa20f1c013082204ac253830103bb01e41c983ab04a500ae1a484a702da0e6428f856f0b5e014401541b1839e05dc13781cf0362073c0bb83cb002505fe10e881b01230ddc048410980ae04fc0fd40b181620424099c46901a90426058801307c204cc27a8109052a04cc0f081dd0162004c1ef80b1025604242538295024204cc0f082370026104c35482850b3a16ac0d78429042a088c22784a30252169c189817f0741042609984f5052a04cc0f0873d052a04840998237101a078c44687570212155a0f1c0b1052a048409981e1002613b42f382d703c6096a14ac16b052907a60f4873c852b02c411b813304df004c1ef85d8846f04cc11b80bf02d5079e278870a82fb14640f3850302fa0b4212dc26f0ac108e61ea81ce846f004c05883cb02660f840d8c4ed006e18a2099c013016203b61f081ce816303b40d880b1026503b627b80b1816203b400983e5087d08c61458616836713bc314412389de1b8a076c123042202c400980ed09de2382076c01301620f8c07684ef031b068c35a41238362048c0c681ad016206c4009808100fa1a241e682070ce2074c09688ec831b04ac09184a70026106c19680b08247063407684ef016206c413781230c520fbc1a286b4831b06b40d840ed828a02c6076821101620fc2076c1b101620fc426382b702bd02c60d9821109e606c405882b70dc102c60c681b1025606cc00984f301da1acc1e780b0836713bc0b141b1836208440d9408f811e179a115c013079a068c11841b18456004c1f281b10366081c325865f0c1e08740ec8236836706cc0d8c20d045607f411c843f09de18a40ac81b084730514115423790360ddc17c422b82e20834115422d80fe0022115c89f0d9507f61f28012839708ac069414f8456072a095c14f0255029605281fa83ef0b3c21f412b802604ac16782c103df0f8438241eb80fe166a0f4c1db039d06e61248430833f0334041419d808a0b0a0ccc3e10025061e10882b682c7225c385414f859e03520a2c3cd0025026603e82a280f702640ec807a82730b3c383412b8582073a090c1210c4d035624e801307ba07aa05ac43d0cf902ae14d85a2814f083c0b840a3841a1c2a041c1f700ad00a627885e6804f031403a831a8027009c37c80130cb6083c014407b9036015c066819f047500a601480130cb6009c10686f88053009c37c80130cb6248405580b50052009c009807b046608e40668057027e07ec04b80a7014a028c06a82a708d60ba203dc0ab016a00a4013807b05d20934095807f0b0206e40a081fd0986020c0c3804502c904ae05a80db010609241994083849a216c260814503320a4c0b282fd008204aa03dc0b500f6020c124830910b604162608145014101ee05a81b9028207f424584c30982216c022830900f60f0411d816509420ae206ac10506fa1602055c0b50026196c01386f9015608cc11c80cd00ae248414d8405027e07dc0fd80a7014a028c319891d076102ae01386f90026196c49080b50536026420280ab016a036c1b08099080a020c12480b310b502d601486db016a035401386f90026196c01c892081ab009c37c80290db6004c32d86f70bbe080c33d803f046608e40668057027e07ec05283b101aa059201fc21d03b60f2200ac041003e005404b8375033a00fc0a082ba81ab102c0718392816b009c37c80130cb60b3c37a89210052009c37c82c10dee1b6c1a480130cb600f434785bf0bbe11843e283630096038c2058621053e064c066830b02c500a601386f90026196c01489208123064c3454029812200a436d811501a2020c0a0840501d2122c261885b04b60f04022833502c9020e04180ab80fe1602048c0290db6045401386f901a2) (q (ReplayFast.packedGroup 6 0x4a02dc0f70622134a009c01101ee07a400980b101da016c07081af05621b4a070c3eb0239016e07680b101ee08fc0f4860f0562224a009c1f9046e13bc02d400381ee05d4131801301ee08fc0f4817503f21eec2cb850f01c2021c0ba80f706b60db4188800311960294118883e81c305d40fc861709de0fa421f401383d204dc07b801302de06dc09680ff01120b840c2401383d205d411581370b31004601f80110e160834008803f0e1607a405c801103d208ac00980c181fe166a009c0110e16004c01f40b9845e0d3c35f40138d7e07a4052822b1052004a008c03f002208340178629037607a41f5818080230524008806989ee0402008c03f029207a4008840b0b3e0cfc10780c101a201fc2268227036e04b407f80e100d2057405c401183d20044115802f0406055c0ca81c90cd5055e017856b07de155a0a4c03f029206ec0f4802f02ae083431486b507da06060ff87070cfa06041a781f301ea0732129c8730c5108ce07f85d482af00bc01f814902ae023402a41d5815e01fc411415783d20ba40ab80a9029f03fc48e414d8eb206d40528203027d052600881f903d208340ff867d069e0dbc0a640d980be07e40e5814f05de1f0406c81fa826f05d4115823302ea03dc2698243060a0bc202dc1490ca10156407843f101e09fa01fc03f00b604ea029c1d5026d00fe01f805500a61c2a080c36f0e0d014e0298873020208542ea421b835e074c108821a80ab015401f406d83d20e841cd812f08060b42001c2b30005003e0368002801b0034007404f809e000a128c95f000506060c08002843f087c001416782ce000a10cc219000505360a68002820304040014195832a000a120c9090005055e0ab8002847f0d4400142378596000a08cc1190005037606e800284670b5400140fb81f6000a089c1130005041e083800284630ffc001417582ea000a117c86b000508b61db8002845710ec00140198032000a113c41d000503fe07f800284470dec0014087810e000a10dc789000504de09b8002842b0a1c0014201851e000a0a8c151000507f63ec800283e307c400141fb86aa000a0fcc5bd000503de07b8002839b073400141f38592000a0f7c5dd000507a617b800283c7178400141dd8a6e000a0e5c45b000506fe22c8002837b25cc00141b986fe000a0d8c1f3000506ae2c38002806300c400141a3885e000a0bdc17b0005066e43b800283331dfc00141978606000a0c6c2670005061e3b8800282ff09ac0014177895e000a0a1c143000505be200800282db2094001416588de000a0a7c517000505162d280028283233c001413f91ae000a099c8c5000504ae43d8002824f2074001411d801a0e3208dc28d0005042e3de800281e7065c00140f1844e000a076c4250005036e1dc800281ab099400140cf801a0962063c42d000502de1008002816310dc00140af84da000a054c3b3000502961dd8002813f0ef40014093873a000a046c34700050206085800280df0974001405f84c2000a02ac003035e074c0c3878880a7034c028c527000500fe331802f02e200fc023c0f30cbd00fe017860f02e200fc02382ae8093081c3254047824e000a01fc00302e2105c157402f8236000a009c00305ee10ec0ca89511055004600182f70b7a105c0be400d8752000e006801100061b8440680b1001a004400186e1021e00bc09d4003808e13b400980110162068c0b8803f0006083c1f08162808f004400980b1034605c401f8003041e1524385403f8022060c0e7402f841e000a008c02f007e0bd4008812b092e127c2cb850f05a6000a01fc00302560044019c20f011d00be01981fd0119000e001802f0d36076c006873d0d0d00be00983cd0006003434382b70c9a004c120823f02561eec2c684870cce05641f286128007004c001803f005e13b40764043819a0afa01fc003006713bc06a402f89da222a005c08103f1000e00580030e16076c006873d0dc5000e009802f079e002c019802f0026002c05881a302e2080c1f0867b0162068c01f8003053a09f201fc0b1043a02cc020804309e6249c01f812d0459010e0208705008609340f5814103f602a40b24033801a02c4370810f0276076c101867b124e04bc1bb8092805f002c0e7801103d205da005c01307ca04ac008800b093a004c31482e9079a0f8c0c6400b893a00340058281001a002c05880530ce20154195400b80260f9400983cd011a02c400585b500a6080c2dd400b825600cc04687bb0b1e1cac25384970026080c0058133099612a421f8419005e0f8c008812b0462017a017c0b100a6011c19d8309049219ba005c033011a0cfc02380130256004401987bb04060d341a185950ae6163c2bc85970a1e16342d584a7092e00341ee83e30c2e132414588e90b1605bc057844b072e144c005802f04ae0ebc0df8051018e0952017c54d0a96144410d8049005d002e005856a808f04ac00887bb0b2e143c24e80b105d2011c04f86d7046601bc19c408d816225f40958011093a183c11582e880a707640bf40438316036c12487a4808303341e0853d00ae04fc0528164807f13cc058803f01b606e201fc0b1028a007c192804304e218540d5830c80670dac01f85e7016200cc0408391064100ce05881ad0b9e080c2e8821d016600cc06683c100ae08a409f848b0986) (ReplayFast.packedGroup 6 0x342778705005b09a40e7402783d2077405480e3049616240e0401b801a1c2c0b8820d001a05c43858409001a05c4385820f001a1c2c001817100361afc011c0d103ca02cc11787a5066201141e080230315006e00681710e16073c00d86b30bca00b400182910dc20d240f4804f1265003e114800f00ad006e006870b001a05c4106801b0916003435f800d03d2093c141822f03561e9200dc00d02e2006c101867b004b08740f48495014214640df842703e1006e0da86be801b006c11b800c803f07bc00181e902ea13c404381e3043202743ac81fa8037003400d802f09de015200dc00d058e0d14006802f003e13bc0f4802501aa006a012c1170486036a00fc17503c6053c0ee400d803e0034012821b0c5221cc10d8215037e04b42ea401f803e003400181d30086089406981ad02ca08ec064809900c2055402882bb0156032a00fc01f0019009609481bf00a5007e0d781e903a6010c0e381c502ca01f448e809900a20a840a982e7043a08ec1f785570322006e02d80a8801b006c00680268037003400d820f003e00da00dc00d0036018401b820d000600dc01e849f0b1e1ca411e8025059e012c1018046809700dc00188d1002b06d40f280bd01061214066800f82e6003c0458014806f009404b401b801a089400d8061006e0b3c001801f007a127c2c78729047a080c1068047816200a42e886110b7601e40254029836a067c162401f806e0b3c023401b8006195c46881e50205003600d800d004a094c012820f012d003600d800d003e198c447821d03d2082c27b80b3037e04bc1688518803f083c001865706a6167c205811c80370034068801b003e013401486b5004a0422014c00300ca0fd4014406580062342026c4970cc6194425387bb0b1a16ac07683ef0c1d007e0018159003e019412980d1009901960ac8096803f1b8c32b820d0cae079410e80d1011202cc24280e1008a0f0400f80238f3605a200dc00d01a200dc00d806d0046000c0348029815a032c22f402381a200dc00d80030cc6183c32580cb067e167c103840b026e04f200dc01b0046198c0f2821d027200dc31480eb005201e434f8497093e16342c785ab0e520cf404a824b00ca05dc02d4065892e05b406c402381a2008c026c20d0589008e0f2821d036a047429183f700de0b74026401b80061b8c32b820d03ca087404480b3090a038403782dd03390036001800d0036008c012c129031e076403280568047125c24f85970a1e008c107808e8037125c006849f0b1e1ca42cb850f0a7216342d58071017204ac06185c70d3e198c2f3867d00f206a444381ff0382001c071801b01e218a4383809b004904ae05c806c81db076410040b9801a056405c80ed04a504261f7862881db04ac04b40b9843a01c4001800d0dc6195c10680b3090a000c0bf80b90d1101c624b800d093e165c29c81e500e2030c33185e70cfa01e40d481ff0382038c07882e880cb051403240c38692000c24b849f0212165c076850f018602b4101866b0c22174401682890195030e1a4810901da025e157860e80e30794036c00301f9003624b8003006e127c2c787290b2e143c006827900da03f404b8349094e15fc084852f081604dc09e80ad040618442dd85d100e2032c03c855b0186012c40f80e505b60d7209ec7950b42166209bc0d50226027a036c1e9043a040c09b81390a3206fc13a8427014205ec0364139800e02cc280806f02fe08cc04f4137892e129c2bf840b023a04ae1068038823b07a43ca85a10b320354054410380061b8c32b820d0166121403780b702fe027c07f8688801b000c006811b011e0824081820f0c95023e04786628207129c261821d092e08442bf8405081608a415080570226040a08dc13d0dc50036001803703ca03f404b800d0213081c106864a812f125c0f485c70d3e198c2f386290cfa1eec03c81a9096216342cb858f0b5614e42878729110e07040128519042e2112006c0030652079407e82a504f2125c1a484a70212127c2bf858d0b1e1654205840d082a16ac39485730a5e07b42a3800d07221742006c349012e0d242978497094e0e142dc864b01360032084c109094e0d2424b849f0afe163c20587290236025e3e2807901c6025c487411b83d2070c0ef824d01f20812084c4530ba103f6468865681e3000c126803f811a00fa076c59f0816006a070c31f06620d940c440b9800607a405c4089816e03c4044848481b307a418e864081130c7c044409d865e027205cc0ff033102c605686790532069c02080890031025e125809e8037000c0838193003608b2044c09701fa033429e810880b707a40be403f8236006e00d81688047195c2e786510ff6183a008c0f709a604ac05886d2800f02dc07885008007060c00182c7007e0044385820d000607a405c81e9045620a4003849505361afa008c02f002200fc001820d004618a2013c36f0271008e1f58138802300fc01780030022023402a81cb01fe044c01182030ba9008e0ad80f1016e008c156829b0cdd008e050813e802307e40088371027100460f4822b029a001c24a82a9055a0a6c0c681b904061d72003c2ef048e05bc09680ff0112001a001c2f300220dac00181cf01b208dc27786b302e21c140118013898e05d404381e700b60cfc013400380220dac17980030046)))) (q (q (ReplayFast.packedGroup 5 0x1c2c0148027004900a600085e70cc601d4062802900050056000821b0029009e0d781d30102058200ac001004e00540008131039e046c10785cf0006031403b802989320aaa00ac001002a009e107800a802b04640c3805f03b202140998035028200c415e806303420b92005c003004e05c2000c6390002002c00f8003037613dc1e881c280170004005870b02e208340b8801500471afc10e8022801700a4005402b87a2000a014c3d90005005602f8323022a03741878337060d002e001800109ee0f4421f40018002007c001800781a60f6402840018002001c05a8001041a0004003843d0c95000600383ad00060054003800b004a000c24c801504f20d2424f858f0e5214bc01480730406174430885bb00f21f14236890f01ca03bc0738001019d00a60018015004f0f6430740158326041c0ec81350ef6049436b8090800f001c00a816b0e1500560018007001a0054012c3d90c5100560f2820d0c1e0fac0e18015004a03d406382df004e028406b81f5029611da013c489024d009610e81b501d213040a385230142015c0fa81a4802b079410e81b504a20fdc07485230b32035404f400d843a01ec0ec881b06ee0be4174400780160bcc003821d03ca02cc11787a5008201bc0078489043206e42cd400780160bcc10e81e50166003400385010082003c3c6817b05d1003600680390051003610e80b303ca0bcc0a883f7008201bc00784890151002e005800d03a606b40b28454801b002c32b88d100161b8c32b820d043a00540f280b3090a02dc020800f0912049c174400b856e09e40058663001a07fc33e821d0232048c07482350445003602f8279001a06e412482228017002c013820d0049009e0128049043a079407483f70612061a012c05f037209240c3400b804a083400540258016080c08c807f048e0a5c150875d048a009418c8178804b06d405e829b0da5002e00581188037122424880930da500360918118800700342768027001a00940f084a304e613cc001815f021e006c24e8357069601ac2f386b500ee03143fb856f0e520bec12581b101020fb40904027801a02fc012401b804a00340eb81e90eae06b40b280c90132006a012c025001a00bc09d849d004e08340154027804a0034017813b093a009c015c163110a097a013c00d021a00340ed84a303d2087405983130715009631c800c803709141c5400d8036003400fc19b01a5006e00681cf003613bc38282690036003400f835f01ee06d4012401f803613c400d800d09de1c140e780030dc21794013801f0f3a1aca013c003001a1b840b882910036021c19f8175006e00ac3b68026806f) (q (ReplayFast.packedGroup 4 0x41078277064e083407e821d03ca02cc24280b70082003c245817880130044006800b0012005c051401583d6005200bc00d000200741068108801300340058001004a1c1c1078017000609dc1768009061209240d9801900360bfc054400983aa0022012c00d001600bc385820f004e07ac00a8309049200943d2402f800600340008466805300043358105107d009e046824d036e03fc07d80f902d100960b382a2802b075430a400d8002004402c800d03421b8c32b820d0009004623482e8801b04c40e780110066000400881d900b206840c78015001a10f4106867c803b083435a40158006041c0d180f3011a0904057803b05b2019a008c1d900b206840de85990062042c2488220800b041c01f805880030004276800109e2001400f80050006000427783d101bd001600082c7000a000c0e7801507aa1c12002c02b000a00041b58011018a07442034011800203dc10987bb0b1e1ca400e80150dbe10fc02e80eb036a047c3e2833f0021007627e807902ea021c19f82b505d61f1417d80e30496006c05240058002017c07b82ed030e046418c835b06da06cc00d8005092a065c00e84dc802b13bc000c01509ea00043858101002a13da000c02504360002012c001014e00ac00a83b5002a000427b820f0385005631c8003002a) (ReplayFast.packedGroup 3 0x2ea004c43f09ee0016001800904720012004c00307a20016004800510a50026001800507b207da002c0050002002401640058012222c002400980560014277800f07de10fa002c011000a1c2c0b8820d000a1c14126808d0e1605c410782030cf608740f280b30f4a01140b481130181001600880030002003400283d700390016001800905e60004233800100b2068400240098006000400486a907ae1b82004c00901ee000400585e502e21acc0e7888b002623d41ac81fd06220052005c003001200040058466801f000427786b08017000c1e8800a801b000c00083d70ca1002e27780588013000c00486e30cae))) (q (ReplayFast.packedGroup 2 0x40ed813b09da1ad41078203022208740f283c9005202dc0204009800a04ec24e84ed02c6083c101820d0222076c10e81e5003201041e44005801200140f3800902e20014106800b041e008a005c20f00020f04005400980060f6400183d10011002e0018277062e0bb408a821f0bf626440a189930042) (q (ReplayFast.packedGroup 1 0x110400184c7000a074c00082b707461d5c0b280c907a6155a003c007003e0012003c003000e0016001800907a6001409d8001001608342ec400b800a) (ReplayFast.packedGroup 0 0x6001400380010bb20f4c44f4005800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444000 : (runProg 6 (evenMask 217) (s2444000,get4 s2444000 0) p2444000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h44 h52 h58 h64 h75 h91 h96 h107 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2444000 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u30 Z1506 30),(R u101 Z2738 101),Z3974⟩,⟨Z485,Z1866,(R u57 Z2925 57),Z4080⟩,⟨Z899,Z2156,Z3322,Z4160⟩,⟨Z1177,Z2382,Z3823,Z1177⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1583 96),Z2781,Z3993⟩,⟨(R u30 Z668 30),(R u101 Z1898 101),(R u128 Z3097 128),Z4100⟩,⟨(R u91 Z945 91),(R u107 Z2257 107),Z3434,(R u91 Z945 91)⟩,⟨(R u96 Z1226 96),(R u121 Z2525 121),Z3875,(R u96 Z1226 96)⟩⟩,⟨⟨Z287,(R u37 (R u1 Z1678 1) 37),Z2801,Z4012⟩,⟨(R u7 Z714 7),(R u101 Z1941 101),(R u121 Z3149 121),Z4120⟩,⟨Z1054,Z2330,Z3610,Z1054⟩,⟨(R (R Z1312 u28 28) u58 58),Z2632,Z3929,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),Z1752,Z2853,Z4031⟩,⟨Z859,Z2050,(R u128 (R u96 Z3294 96) 128),Z4137⟩,⟨(R Z1123 u94 94),Z2366,Z3710,(R Z1123 u94 94)⟩,⟨(R u96 Z1433 96),(R u52 Z2660 52),(R Z3955 u76 76),(R u96 Z1433 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u30 Z1510 30),Z2748,Z3978⟩,⟨(R (R Z489 u73 73) u76 76),(R Z1870 u116 116),(R u121 Z2939 121),Z4086⟩,⟨Z904,(R Z2166 u122 122),Z3331,Z4164⟩,⟨Z1209,(R Z2432 u79 79),Z3833,Z1209⟩⟩,⟨⟨Z155,(R u91 Z1590 91),Z2788,Z3997⟩,⟨Z683,(R u37 Z1906 37),(R u57 Z3110 57),Z4105⟩,⟨(R u91 Z952 91),Z2276,Z3445,(R u91 Z952 91)⟩,⟨(R u57 Z1242 57),Z2541,Z3879,(R u57 Z1242 57)⟩⟩,⟨⟨(R u7 Z304 7),(R u101 (R u65 Z1704 65) 101),Z2805,Z4016⟩,⟨(R Z779 u32 32),(R u37 (R u7 Z1974 7) 37),(R u30 Z3178 30),Z4124⟩,⟨Z1067,Z2341,Z3633,Z1067⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z2645 u116 116) u123 123),(R Z3939 u76 76),(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),Z1756,Z2859,Z4052⟩,⟨Z873,(R u57 Z2070 57),(R u128 (R u96 Z3300 96) 128),Z4148⟩,⟨(R Z1128 u94 94),Z2370,Z3746,(R Z1128 u94 94)⟩,⟨(R u30 Z1450 30),(R u52 Z2664 52),(R Z3959 u76 76),(R u30 Z1450 30)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u30 Z1520 30),Z2764,Z3983⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R u37 Z1880 37),(R u121 Z2943 121),Z4092⟩,⟨Z908,(R u107 (R u75 Z2200 75) 107),Z3359,Z908⟩,⟨(R u96 Z1217 96),(R (R Z2458 u44 44) u64 64),Z3860,(R u96 Z1217 96)⟩⟩,⟨⟨Z179,(R u128 (R u96 Z1639 96) 128),Z2793,Z4003⟩,⟨Z693,(R u37 Z1912 37),(R u57 Z3118 57),Z4110⟩,⟨Z970,(R u101 Z2310 101),Z3472,Z970⟩,⟨(R u121 Z1268 121),Z2586,Z3883,(R u121 Z1268 121)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1729,Z2815,Z4022⟩,⟨(R (R Z806 u76 76) u79 79),(R u101 (R u71 Z2000 71) 101),Z3192,Z4128⟩,⟨Z1076,Z2346,Z3663,Z1076⟩,⟨(R (R u91 Z1389 91) u123 123),(R u52 Z2652 52),(R Z3944 u76 76),(R (R u91 Z1389 91) u123 123)⟩⟩,⟨⟨Z444,Z1761,Z2888,Z4056⟩,⟨Z879,(R u121 (R u107 Z2102 107) 121),(R u128 (R u96 Z3306 96) 128),Z4152⟩,⟨(R u71 Z1158 71),Z2374,Z3760,(R u71 Z1158 71)⟩,⟨Z1490,Z2700,Z3964,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1569,Z2770,Z3988⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u101 Z1891 101),(R u57 Z3001 57),Z4096⟩,⟨Z912,(R u107 Z2251 107),Z3386,Z912⟩,⟨(R u96 Z1222 96),Z2511,Z3866,(R u96 Z1222 96)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u128 (R u96 Z1652 96) 128),Z2797,Z4007⟩,⟨(R Z702 u94 94),(R u101 Z1937 101),(R u121 Z3138 121),Z4114⟩,⟨(R Z1021 u116 116),(R u101 Z2317 101),Z3570,(R Z1021 u116 116)⟩,⟨(R u121 Z1279 121),(R (R Z2591 u116 116) u122 122),Z3903,(R u121 Z1279 121)⟩⟩,⟨⟨Z334,Z1735,Z2833,Z4027⟩,⟨(R u65 Z845 65),Z2031,(R Z3233 u64 64),Z4133⟩,⟨Z1108,Z2359,Z3689,Z1108⟩,⟨(R u96 (R u91 Z1425 91) 96),(R u52 Z2656 52),(R Z3950 u76 76),(R u96 (R u91 Z1425 91) 96)⟩⟩,⟨⟨Z456,Z1818,(R u57 Z2919 57),Z4061⟩,⟨Z892,(R (R Z2141 u44 44) u58 58),(R u128 Z3311 128),Z4156⟩,⟨(R u71 Z1171 71),Z2378,Z3776,(R u71 Z1171 71)⟩,⟨(R Z1496 u94 94),(R u101 Z2729 101),Z3969,(R Z1496 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u30 Z1507 30),(R u101 Z2740 101),Z3975⟩,⟨Z486,(R Z1867 u116 116),(R u57 Z2926 57),Z4083⟩,⟨Z901,Z2158,Z3324,Z4161⟩,⟨Z1182,Z2385,Z3824,Z1182⟩⟩,⟨⟨Z87,(R u96 (R u91 Z1584 91) 96),Z2783,Z3994⟩,⟨Z679,(R u101 Z1899 101),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4102⟩,⟨Z947,Z2260,Z3437,Z947⟩,⟨Z1227,(R u121 Z2529 121),Z3876,Z1227⟩⟩,⟨⟨Z290,(R u101 (R u65 Z1692 65) 101),Z2802,Z4013⟩,⟨Z758,Z1957,(R u121 Z3150 121),Z4121⟩,⟨Z1056,Z2332,Z3613,Z1056⟩,⟨Z1322,(R (R Z2641 u116 116) u123 123),Z3931,Z1322⟩⟩,⟨⟨(R u71 Z362 71),Z1753,Z2855,Z4032⟩,⟨Z864,Z2056,(R u128 (R u96 Z3297 96) 128),Z4138⟩,⟨(R Z1124 u94 94),Z2367,Z3713,(R Z1124 u94 94)⟩,⟨Z1435,(R u52 Z2661 52),(R Z3956 u76 76),Z1435⟩⟩⟩,⟨⟨⟨Z35,(R u30 Z1517 30),Z2753,Z3979⟩,⟨(R (R Z490 u73 73) u76 76),(R u37 Z1873 37),(R u121 Z2940 121),Z4089⟩,⟨Z905,(R Z2167 u122 122),Z3333,Z4165⟩,⟨(R u96 Z1210 96),Z2435,Z3854,(R u96 Z1210 96)⟩⟩,⟨⟨Z158,(R u91 Z1592 91),Z2790,Z3998⟩,⟨Z685,(R u37 Z1907 37),(R u57 Z3112 57),Z4107⟩,⟨(R u91 Z954 91),Z2299,Z3446,(R u91 Z954 91)⟩,⟨(R u57 Z1253 57),(R u52 Z2557 52),Z3880,(R u57 Z1253 57)⟩⟩,⟨⟨(R u7 Z306 7),Z1712,Z2806,Z4018⟩,⟨(R Z782 u32 32),(R u101 (R u71 Z1988 71) 101),(R (R Z3179 u58 58) u64 64),Z4125⟩,⟨(R Z1072 u69 69),Z2342,Z3635,(R Z1072 u69 69)⟩,⟨(R (R Z1340 u94 94) u122 122),(R u52 Z2648 52),(R Z3940 u76 76),(R (R Z1340 u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z369 71),Z1757,Z2863,Z4053⟩,⟨Z875,(R u57 Z2074 57),(R u128 Z3301 128),Z4149⟩,⟨(R u7 Z1139 7),Z2371,Z3756,(R u7 Z1139 7)⟩,⟨Z1473,(R u52 Z2665 52),Z3960,Z1473⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u30 Z1526 30) u32 32),Z2766,Z3985⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121),Z4093⟩,⟨Z909,(R u107 (R u75 Z2205 75) 107),Z3382,Z909⟩,⟨(R u96 Z1219 96),(R (R Z2460 u44 44) u64 64),Z3861,(R u96 Z1219 96)⟩⟩,⟨⟨Z180,(R u128 (R u96 Z1642 96) 128),Z2794,Z4004⟩,⟨Z696,(R u101 Z1933 101),(R u121 Z3132 121),Z4111⟩,⟨Z1017,(R u101 Z2311 101),Z3534,Z1017⟩,⟨(R u121 Z1270 121),(R (R Z2588 u116 116) u122 122),Z3897,(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 Z321 71),Z1730,Z2821,Z4023⟩,⟨Z811,Z2011,(R (R Z3209 u94 94) u122 122),Z4129⟩,⟨Z1099,Z2348,Z3665,Z1099⟩,⟨(R u96 (R u91 Z1421 91) 96),(R u52 Z2653 52),(R Z3946 u76 76),(R u96 (R u91 Z1421 91) 96)⟩⟩,⟨⟨Z450,Z1763,(R u128 Z2894 128),Z4058⟩,⟨Z882,Z2117,(R u128 (R u96 Z3308 96) 128),Z4153⟩,⟨(R u71 Z1163 71),Z2375,Z3762,(R u71 Z1163 71)⟩,⟨Z1493,(R u37 Z2703 37),Z3966,Z1493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1574 u27 27) u32 32),Z2771,Z3989⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u101 Z1892 101),(R u57 Z3010 57),Z4097⟩,⟨Z913,(R u107 Z2252 107),Z3388,Z913⟩,⟨(R u96 Z1223 96),(R u121 Z2516 121),Z3868,(R u96 Z1223 96)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u96 (R Z1653 u94 94) 96),Z2798,Z4008⟩,⟨(R Z703 u94 94),(R u101 Z1938 101),(R u121 Z3142 121),Z4115⟩,⟨(R Z1022 u116 116),(R u101 Z2320 101),Z3589,(R Z1022 u116 116)⟩,⟨Z1288,(R Z2592 u122 122),Z3907,Z1288⟩⟩,⟨⟨(R u7 Z339 7),Z1749,Z2837,Z4028⟩,⟨(R u65 Z847 65),Z2034,(R Z3234 u64 64),Z4134⟩,⟨Z1109,Z2361,Z3691,Z1109⟩,⟨(R u96 (R u91 Z1427 91) 96),(R u52 Z2657 52),(R Z3951 u76 76),(R u96 (R u91 Z1427 91) 96)⟩⟩,⟨⟨Z459,Z1831,(R u57 Z2921 57),Z4062⟩,⟨Z894,(R (R Z2143 u44 44) u58 58),Z3318,Z4157⟩,⟨(R u71 Z1172 71),Z2379,Z3778,(R u71 Z1172 71)⟩,⟨(R Z1497 u94 94),(R u101 Z2732 101),Z3970,(R Z1497 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u30 Z1508 30),(R u101 Z2742 101),Z3976⟩,⟨(R (R Z487 u73 73) u76 76),(R Z1868 u116 116),(R u57 Z2928 57),Z4084⟩,⟨Z902,Z2161,Z3327,Z4162⟩,⟨Z1189,Z2392,Z3829,Z1189⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 (R u91 Z1586 91) 96),Z2784,Z3995⟩,⟨Z680,(R u101 Z1901 101),Z3105,Z4103⟩,⟨(R u91 Z948 91),Z2263,Z3439,(R u91 Z948 91)⟩,⟨(R u96 Z1228 96),(R u121 Z2532 121),Z3877,(R u96 Z1228 96)⟩⟩,⟨⟨Z293,(R u101 (R u65 Z1698 65) 101),Z2803,Z4014⟩,⟨Z771,(R u37 (R u7 Z1962 7) 37),Z3155,Z4122⟩,⟨Z1058,Z2335,Z3620,Z1058⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z2642 u116 116) u123 123),Z3933,(R (R Z1336 u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z1754,Z2856,Z4033⟩,⟨Z865,Z2061,(R u128 Z3298 128),Z4139⟩,⟨(R Z1126 u94 94),Z2368,Z3715,(R Z1126 u94 94)⟩,⟨(R u96 Z1438 96),(R u52 Z2662 52),(R Z3957 u76 76),(R u96 Z1438 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u30 Z1518 30),Z2755,Z3980⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R u37 Z1876 37),(R u121 Z2941 121),Z4090⟩,⟨Z906,(R Z2168 u122 122),Z3337,Z4166⟩,⟨Z1212,Z2439,Z3858,Z1212⟩⟩,⟨⟨Z161,Z1594,Z2791,Z3999⟩,⟨Z687,(R u37 Z1910 37),(R u57 Z3116 57),Z4108⟩,⟨(R u91 Z958 91),(R u101 Z2304 101),Z3469,(R u91 Z958 91)⟩,⟨(R u57 Z1254 57),Z2560,Z3881,(R u57 Z1254 57)⟩⟩,⟨⟨(R u7 Z315 7),Z1726,Z2808,Z4020⟩,⟨(R u96 Z798 96),(R u101 (R u71 Z1997 71) 101),(R u128 Z3186 128),Z4126⟩,⟨(R Z1073 u69 69),Z2343,Z3641,(R Z1073 u69 69)⟩,⟨(R u91 (R u75 Z1375 75) 91),(R u52 Z2649 52),(R Z3941 u76 76),(R u91 (R u75 Z1375 75) 91)⟩⟩,⟨⟨Z386,Z1758,(R Z2883 u64 64),Z4054⟩,⟨Z877,(R u121 (R u107 Z2093 107) 121),(R u128 (R u96 Z3303 96) 128),Z4150⟩,⟨(R u7 Z1145 7),Z2372,Z3758,(R u7 Z1145 7)⟩,⟨Z1487,(R u52 Z2666 52),Z3961,Z1487⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1553,Z2767,Z3986⟩,⟨(R Z621 u5 5),(R u101 Z1889 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4094⟩,⟨Z910,(R (R u107 Z2217 107) u123 123),Z3384,Z910⟩,⟨Z1220,(R (R Z2461 u44 44) u64 64),Z3863,Z1220⟩⟩,⟨⟨Z183,(R u128 (R u96 Z1650 96) 128),Z2795,Z4005⟩,⟨(R Z699 u94 94),(R u101 Z1934 101),(R u121 Z3136 121),Z4112⟩,⟨(R Z1018 u116 116),(R u101 Z2313 101),Z3564,(R Z1018 u116 116)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z2589 u116 116) u122 122),Z3899,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z1732,Z2824,Z4024⟩,⟨(R u65 Z840 65),Z2025,Z3211,Z4130⟩,⟨Z1103,Z2353,Z3666,Z1103⟩,⟨(R u91 Z1422 91),(R u52 Z2654 52),(R Z3947 u76 76),(R u91 Z1422 91)⟩⟩,⟨⟨Z452,(R u107 Z1799 107),(R u128 Z2900 128),Z4059⟩,⟨Z884,(R (R Z2138 u44 44) u58 58),(R u128 (R u96 Z3309 96) 128),Z4154⟩,⟨(R u71 Z1167 71),Z2376,Z3763,(R u71 Z1167 71)⟩,⟨(R Z1494 u94 94),(R u37 Z2712 37),Z3967,(R Z1494 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u96 (R u91 Z1580 91) 96),Z2776,Z3990⟩,⟨Z652,(R u101 Z1895 101),Z3052,Z4098⟩,⟨Z914,(R u107 Z2254 107),Z3390,Z914⟩,⟨Z1224,(R u121 Z2519 121),Z3873,Z1224⟩⟩,⟨⟨Z284,(R u37 (R u1 Z1666 1) 37),Z2799,Z4010⟩,⟨(R Z704 u94 94),(R u101 Z1939 101),(R u121 Z3143 121),Z4118⟩,⟨Z1050,(R u101 Z2322 101),Z3598,Z1050⟩,⟨(R u30 Z1293 30),(R (R Z2593 u116 116) u122 122),Z3925,(R u30 Z1293 30)⟩⟩,⟨⟨(R u7 Z341 7),Z1750,Z2839,Z4029⟩,⟨(R u65 Z849 65),Z2048,(R u128 Z3246 128),Z4135⟩,⟨Z1112,Z2362,Z3696,Z1112⟩,⟨(R u91 Z1429 91),(R u52 Z2658 52),(R Z3953 u76 76),(R u91 Z1429 91)⟩⟩,⟨⟨Z483,Z1857,(R u57 Z2922 57),Z4063⟩,⟨Z895,Z2148,Z3319,Z4158⟩,⟨(R u71 Z1174 71),Z2380,Z3816,(R u71 Z1174 71)⟩,⟨(R Z1498 u94 94),(R u101 Z2734 101),Z3971,(R Z1498 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u30 Z1509 30),(R u101 Z2745 101),Z3977⟩,⟨(R (R Z488 u73 73) u76 76),(R Z1869 u116 116),(R (R u57 Z2929 57) u58 58),Z4085⟩,⟨Z903,(R Z2164 u122 122),Z3328,Z4163⟩,⟨Z1201,(R u107 Z2409 107),Z3830,Z1201⟩⟩,⟨⟨Z141,(R u96 Z1588 96),Z2786,Z3996⟩,⟨Z682,(R u101 (R Z1904 u69 69) 101),(R u57 Z3106 57),Z4104⟩,⟨Z950,(R Z2275 u76 76),Z3441,Z950⟩,⟨Z1235,Z2537,Z3878,Z1235⟩⟩,⟨⟨(R Z296 u69 69),(R u101 (R u65 Z1703 65) 101),Z2804,Z4015⟩,⟨Z776,(R u37 (R u7 Z1973 7) 37),Z3158,Z4123⟩,⟨Z1064,Z2340,Z3632,Z1064⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z2644 u116 116) u123 123),Z3935,(R (R Z1337 u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z1755,Z2858,Z4051⟩,⟨Z866,Z2064,(R u128 (R u96 Z3299 96) 128),Z4147⟩,⟨(R Z1127 u94 94),Z2369,Z3733,(R Z1127 u94 94)⟩,⟨Z1447,(R u52 Z2663 52),(R Z3958 u76 76),Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u30 Z1519 30),Z2758,Z3981⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R u37 Z1879 37),(R u121 Z2942 121),Z4091⟩,⟨Z907,(R Z2169 u122 122),Z3339,Z4167⟩,⟨(R u96 Z1213 96),(R (R Z2456 u44 44) u64 64),Z3859,(R u96 Z1213 96)⟩⟩,⟨⟨Z164,(R u91 Z1597 91),Z2792,Z4001⟩,⟨Z691,(R u37 Z1911 37),(R u57 Z3117 57),Z4109⟩,⟨(R u91 Z961 91),(R u101 Z2307 101),Z3471,(R u91 Z961 91)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z2566 u58 58),Z3882,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z1727,Z2811,Z4021⟩,⟨(R u96 Z800 96),(R u101 (R u71 Z1999 71) 101),(R u128 Z3187 128),Z4127⟩,⟨(R Z1075 u69 69),Z2345,Z3661,(R Z1075 u69 69)⟩,⟨(R u91 (R u75 Z1384 75) 91),(R u52 Z2651 52),(R Z3942 u76 76),(R u91 (R u75 Z1384 75) 91)⟩⟩,⟨⟨Z440,Z1760,(R u128 Z2887 128),Z4055⟩,⟨Z878,(R u121 Z2096 121),(R u128 (R u96 Z3305 96) 128),Z4151⟩,⟨(R u7 Z1149 7),Z2373,Z3759,(R u7 Z1149 7)⟩,⟨Z1489,(R u52 Z2667 52),Z3962,Z1489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1568,Z2768,Z3987⟩,⟨Z635,(R u101 Z1890 101),(R u57 Z3000 57),Z4095⟩,⟨Z911,(R u107 Z2250 107),Z3385,Z911⟩,⟨Z1221,(R u57 Z2493 57),Z3864,Z1221⟩⟩,⟨⟨Z186,(R u128 (R u96 Z1651 96) 128),Z2796,Z4006⟩,⟨(R Z701 u94 94),(R u101 Z1936 101),(R u121 Z3137 121),Z4113⟩,⟨(R Z1020 u116 116),(R u101 Z2316 101),Z3569,(R Z1020 u116 116)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z2590 u116 116),Z3901,(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1734,Z2829,Z4025⟩,⟨(R u65 Z843 65),Z2028,(R Z3232 u64 64),Z4131⟩,⟨Z1106,Z2356,Z3668,Z1106⟩,⟨(R u91 Z1424 91),(R u52 Z2655 52),(R Z3948 u76 76),(R u91 Z1424 91)⟩⟩,⟨⟨Z453,(R Z1814 u67 67),(R Z2908 u116 116),Z4060⟩,⟨Z891,(R (R Z2140 u44 44) u58 58),(R u128 (R u96 Z3310 96) 128),Z4155⟩,⟨(R u71 Z1169 71),Z2377,Z3771,(R u71 Z1169 71)⟩,⟨(R Z1495 u94 94),(R u37 Z2716 37),Z3968,(R Z1495 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u96 Z1581 96),Z2780,Z3992⟩,⟨(R u30 Z664 30),(R u101 Z1896 101),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4099⟩,⟨Z916,(R u107 Z2255 107),Z3433,Z916⟩,⟨(R u96 Z1225 96),(R u121 Z2523 121),Z3874,(R u96 Z1225 96)⟩⟩,⟨⟨Z285,(R u37 (R u1 Z1677 1) 37),Z2800,Z4011⟩,⟨(R u7 Z713 7),(R u101 Z1940 101),(R u121 Z3144 121),Z4119⟩,⟨Z1051,Z2329,Z3609,Z1051⟩,⟨(R u30 Z1305 30),Z2594,Z3927,(R u30 Z1305 30)⟩⟩,⟨⟨(R u7 Z343 7),Z1751,Z2850,Z4030⟩,⟨(R u65 Z856 65),Z2049,(R Z3263 u123 123),Z4136⟩,⟨Z1114,Z2365,Z3708,Z1114⟩,⟨(R u96 Z1431 96),(R u52 Z2659 52),(R Z3954 u76 76),(R u96 Z1431 96)⟩⟩,⟨⟨Z484,(R Z1865 u116 116),(R u57 Z2924 57),Z4064⟩,⟨Z897,Z2154,Z3321,Z4159⟩,⟨(R u71 Z1175 71),Z2381,Z3820,(R u71 Z1175 71)⟩,⟨(R u30 Z1505 30),(R u101 Z2736 101),Z3973,(R u30 Z1505 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444000 ok2444000)
